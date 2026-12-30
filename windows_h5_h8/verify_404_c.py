#!/usr/bin/env python3
"""Replay Track C disjoint lifts, parity covers and obstructions, using integer arithmetic."""
import argparse
import hashlib
import json
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
P = 53
DIGEST = "eb3c262084a4e1f6e65f4da4a62de6a6564392d9d61bf335f25bf61e744d4ab3"
FAULTS = ("three-lifts", "cost-11", "cutoff-400", "thin-anchor", "offset",
          "overlap", "drop-carries", "full-parity", "flip-bit")


class Violation(Exception):
    pass


def check(ok, description):
    if not ok:
        raise Violation(description)


def products(j, n, modulus):
    # At position E-jp+i, take the normalized rising factorial as a polynomial in E.
    x, y = 1, 0
    for i in range(n):
        yield x, y
        a = i + 1 - P*j
        x, y = x*a % modulus, (y*a+x) % modulus


def coverage(j, positions, digits):
    m = P**digits
    w = list(products(j, P, m))
    full = (1 << m) - 1
    bits = 1
    for i in positions:
        x = w[i][0]
        bits |= ((bits << x) & full) | (bits >> (m-x))
    return m if bits == full else bin(bits).count("1")


def vfact(n):
    total = 0
    while n:
        n //= P
        total += n
    return total


def barriers(fault, constants):
    sites = (0, 5, 16, 18, 35, 41, 48)
    vals = list(products(1, P, P**2))
    sums = [0]
    for i in sites:
        sums += [(v+vals[i][0]) % (P**2) for v in sums]
    fibers = defaultdict(set)
    for x in sums:
        fibers[x % P].add(x//P)
    profile = [sum(len(s)==i for s in fibers.values()) for i in (1, 2)]
    check(len(sums)>2*P and profile == [21, 30], "bad obstruction profile")
    check(max(map(len, fibers.values())) == (3 if fault=="three-lifts" else 2),
          "counting did not produce three lifts")
    constants.update(singletons=profile[0], doubles=profile[1])
    d = 400 if fault=="cutoff-400" else 600
    length = d*P
    width = length//(d//2)
    check(length**width < P**(d//2), "short-span obstruction insufficient")
    constants.update(span_d=d, span_width=width, span_length=length)
    check(2**57 < P**10 and P**4 < 2**23, "log bounds")
    cost = 11 if fault=="cost-11" else 12
    ratio = 1/(1-Fraction(57*54, 10*53*(P-cost)))
    check(ratio**26>P, "fixed anchor growth rate is not above p")
    constants.update(fixed_ratio=str(ratio), fixed_factor=f"{float(ratio**26):.6f}")
    r = Fraction(51, P)
    loss = (Fraction(19, P)+Fraction(45*6, P**4)
            + Fraction(45, P**7)*(r/(1-r)**2+22*r/(1-r)))
    check(loss < Fraction(2, 5), "prior allocations too costly")
    grow = Fraction(50, 43)**26
    check(grow < 51 and Fraction(59, 10) > Fraction(23*53, 4*52), "schedule constants")
    constants.update(loss=str(loss), growth=f"{float(grow):.6f}")
    for h in range(9, 41):
        a = 6
        for t in range(8, h):
            for _ in range(26):
                A = (50*a + 7*(h+1) + 42)//43
                k = t + vfact(P*A-1)
                check(4*(45*(A-a)-2*A//5)>4+23*k, "interval entropy")
                a = A
        check(a <= (h+14)*51**(h-8) < P**(h-1)-1, "packing")
    constants.update(layout_max=40)
    for q in (2, 4, 8, 13, 30):
        h = q+2
        exponent = h+vfact(P*h-1)
        w = list(products(h, P*h, P**exponent))
        total = 0
        for i, (x, _) in enumerate(w):
            level = vfact(P*h-1)-vfact(P*h-1-i)
            # Reduce each normalized site to its first q unit digits.
            truncated = x % P**(q+level)
            check(truncated % P**(level+1) != 0, "site valuation")
            total += truncated
        check(total*(P-1) < P**exponent, "truncated model upper bound")
    return profile


def groups():
    masks = defaultdict(list)
    raw = (HERE / "witnesses.txt").read_bytes()
    check(hashlib.sha256(raw).hexdigest()==DIGEST, "witness digest")
    for line in raw.splitlines():
        h, j, mask = map(int, line.split())
        masks[h, j].append(mask)
    expected = {(6,0),(6,1)} | {(h,j) for h in (7,8) for j in range(2,h-2)}
    check(set(masks)==expected, "missing or extraneous group")
    for key, rows in masks.items():
        check(rows==sorted(set(rows)), f"mask ordering {key}")
    return masks


def jets(j, positions, masks, h):
    m = P**h
    w = list(products(j, max(positions)+1, m*P**2))
    weights = [w[i] for i in positions]
    out = []
    for mask in masks:
        check(0<=mask<1<<len(weights), "mask out of range")
        a = b = 0
        while mask:
            i = (mask & -mask).bit_length()-1
            x, y = weights[i]
            a += x
            b += y
            mask &= mask-1
        check(a%m==0, f"nonzero low digits at h={h}, j={j}")
        out.append((a//m % (P*P), b % (P*P)))
    return out


def anchors(fault, constants):
    for k in range(P):
        for start in (0,16):
            size = 14 if fault=="thin-anchor" and start==16 else 16
            check(coverage(-k, range(start,start+size),2)==P**2, f"anchor {k} {start}")
        for start in (0,12):
            check(2*coverage(-k,range(start,start+12),2)>P**2, f"half cover {k}")
    check(coverage(1, range(45,53),1)==P, "prefix")
    for d, n in enumerate((8,16,21,27),1):
        check(coverage(1,range(n),d)==P**d, f"one-row depth {d}")
    for j in (5,6):
        check(coverage(j,range(27),4)==P**4, f"low anchor {j}")
    check(coverage(2,range(45,53),1)==P, "additional low digit")
    for j in (4,5,6):
        for parity in (0,1):
            d = 3 if j==4 else 1
            check(coverage(j,range(parity,P,2),d)==P**d, f"parity low {j}")
    last = [coverage(1, range(r,P,2),4) for r in (0,1)]
    check(min(last) >= (P**4 if fault=="full-parity" else 7888659), "last parity bound")
    constants.update(last_even=last[0], last_odd=last[1])
    return last


def project(pairs, mod):
    return [len({(a+u*b)%mod for a,b in pairs}) for u in range(P)]


def snapshot(fault, constants):
    raw = (HERE / "masks5.txt").read_bytes()
    check(hashlib.sha256(raw).hexdigest() ==
          "29a9b0e5fbd5723f3ba34f01081a4476abb919992b5c5a884f94b17317f3a718",
          "depth-five snapshot digest")
    seen = [set(),set()]
    for line in raw.splitlines():
        r, digit, mask = map(int,line.split())
        check(r in (0,1) and 0<=digit<P and digit not in seen[r], "snapshot label")
        if fault=="flip-bit" and r==0 and digit==1:
            mask ^= 1
        (a,b), = jets(3,range(r,2*P,2),[mask],6)
        check(a%P==digit and b==0, "snapshot digit or derivative")
        seen[r].add(digit)
    check(list(map(len,seen))==[50,47], "snapshot cardinalities")
    constants.update(snapshot_even=len(seen[0]),snapshot_odd=len(seen[1]))


def parity(masks, last, fault, constants, records):
    for r in (0, 1):
        j = 2 if fault=="offset" else 3
        points = jets(j, range(r,2*P,2), masks[6,r],6)
        check(all(b%P==0 for a,b in points), "derivative residue")
        five = project([(a,b//P) for a,b in points],P)
        six = project(points,P**2)
        for h, counts in ((5,five),(6,six)):
            check(2*last[r]*min(counts)>P**h, f"parity majority {h} {r}")
            constants[f"min{h}_{r}"] = min(counts)
            records.append([h,r,len(points),*counts])
    constants["mask_count"] = len(masks[6,0])
    check(len(masks[6,1])==constants["mask_count"], "unequal group sizes")


def digit_sites(h,j):
    if h==7:
        return list(range(50))
    tail = range(27,38) if j==2 else range(38+3*(j-3),41+3*(j-3))
    return list(range(45 if j==2 else P)) + [(j-1)*P+i for i in tail]


def disjoint(masks, fault, records):
    for h in (7,8):
        rows = h-2
        taken = set()
        def allocate(j, sites):
            actual = [(rows-j)*P+i for i in sites]
            check(all(0<=x<rows*P for x in actual), "site outside window")
            check(len(set(actual))==len(actual) and taken.isdisjoint(actual), "overlap")
            taken.update(actual)
        allocate(rows, range(27))
        allocate(1, range(27))
        if h==8:
            allocate(2, range(44 if fault=="overlap" else 45,53))
        for j in range(2,h-2):
            sites = digit_sites(h,j)
            allocate(j, sites)
            block = masks[h,j]
            if fault=="drop-carries" and h==7 and j==2:
                block = block[:52]
            pairs = jets(j,sites,block,h)
            counts = project(pairs,P)
            check(min(counts)==P, f"incomplete digit {h} {j}")
            records.append([h,j,len(pairs),*counts])


def verify(fault=None):
    c = {}
    records = [barriers(fault,c)]
    snapshot(fault,c)
    last = anchors(fault,c)
    records.append(last)
    masks = groups()
    parity(masks,last,fault,c,records)
    disjoint(masks,fault,records)
    end = P**9-P
    bound = vfact(end)
    check(bound==sum(P**i-1 for i in range(1,9)), "final precision")
    c.update(bound=bound,end=end,masks=sum(map(len,masks.values())))
    return c, records


def self_test():
    for name in (*FAULTS, None):
        args = ["--mutation",name] if name else ["--control"]
        result = subprocess.run([sys.executable,__file__,"--self-test",*args],
                                text=True,capture_output=True,timeout=10)
        token = f"VIOLATION: {name} " if name else "CONTROL_OK"
        check(result.returncode==(10 if name else 0) and token in result.stdout,
              f"invalid self-test result {name}: {result.stderr}")
        print(result.returncode, result.stdout.strip())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test",action="store_true")
    parser.add_argument("--control",action="store_true")
    parser.add_argument("--mutation",choices=FAULTS)
    parser.add_argument("--write-constants",type=Path)
    parser.add_argument("--records",action="store_true")
    args = parser.parse_args()
    if args.control and args.mutation or (args.control or args.mutation) and not args.self_test:
        parser.error("select either a control or a mutation in self-test mode only")
    try:
        if args.self_test and not args.control and not args.mutation:
            self_test()
            return 0
        c, records = verify(args.mutation)
        if args.self_test:
            print("CONTROL_OK" if not args.mutation else "mutation survived")
            return 0
        if args.records:
            for row in records:
                print(*row)
            return 0
        if args.write_constants:
            header = dict(script=Path(__file__).name,
                          script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
            args.write_constants.write_text(json.dumps({**header,**c},indent=2)+"\n")
        print("Track C witnesses",DIGEST)
        print("fixed factor",c["fixed_ratio"],"to power 26 =",c["fixed_factor"])
        print("adaptive factor",c["growth"],"loss",c["loss"],float(Fraction(c["loss"])))
        print(json.dumps(c,sort_keys=True))
    except Violation as err:
        print(f"VIOLATION: {args.mutation or 'verification'} {err}")
        return 10
    return 0


if __name__=="__main__":
    sys.exit(main())
