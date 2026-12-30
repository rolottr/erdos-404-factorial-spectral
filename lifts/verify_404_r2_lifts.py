#!/usr/bin/env python3
"""Check disjoint factorial covers at 9 and 10 and the numerical parts of the bounds."""
import argparse
import hashlib
import json
import math
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = 53
DIGEST = "72e77b3551bbd4528b39f7885a91d71cbdc2adceaa5b226a425276d3e9b41de8"
# Row, first offset, exclusive stop. Masks use the concatenation in this order.
SITES = {
    (9,4): [(6,27,53),(5,0,23),(4,0,20),(3,0,11)],
    (9,5): [(5,23,53),(4,20,53),(3,11,33)],
    (9,7): [(3,33,53),(2,8,53),(1,27,47)],
    (10,4): [(7,27,53),(6,0,53),(5,0,21)],
    (10,6): [(5,21,53),(4,0,53),(3,8,23)],
    (10,8): [(3,23,53),(2,8,53),(1,27,52)]
}
FAULTS = ("factorial-bound","separation","packing","sparse-count","thin-anchor",
          "overlap","origin","carry-bit","missing-digit","wrong-slope","outside")


class Violation(Exception):
    pass


def require(ok, detail):
    if not ok:
        raise Violation(detail)


def valuation(n):
    v = 0
    while n:
        n //= P
        v += n
    return v


def last_interval(h, start, first):
    a = start
    for t in range(first,h):
        for _ in range(26 if first==8 else 29):
            old = a
            a = ((50*a + 7*(h+1) + 42)//43 if first==8
                 else (180*a + 23*(h+1) + 156)//157)
    return old, a


def bounds(fault, c):
    B = 41 if fault == "factorial-bound" else 42
    require(P**B <= math.factorial(55) < P**(B+1), "truncation bound")
    for K in range(3,3+P):
        r = 3+(K-3)%P
        x = 1
        total = 1
        for i in range(1,r+1):
            x *= i-r
            total += abs(x)
            require(x % (r-1) == 0, "truncation divisibility")
        require(x == 0 and total <= math.factorial(55), "truncation size")
    for L in (1,2,9,20,100,10000,10**20):
        for x in (B*(L-1)+1, B*L):
            precision = L + (fault == "separation")
            require(x+B-B*(precision-1)>=B+1, "interpolation valuation")
    sparse = 5000 if fault == "sparse-count" else 10000
    margin = Fraction(5,53*B)-Fraction(17,sparse)
    require(20000 < 2**15 and (sparse+1)**sparse < 4*sparse**sparse
            and margin > Fraction(1,2000), "sparse union bound")
    for h in (9,10,53,1000,10**20):
        require(4000 < 2**12 and 23-4*h < 0 and 2**5<P<2**6, "tail estimate")
        for offset in range(P*B):
            K = 20000*h+offset
            x = (K-1)//P
            L = (x+B-1)//B
            require(L>h and (L+1)*P*B >= K, "valuation floor")
    c.update(B=B, sparse=sparse, slack=str(margin), slack_float=f"{float(margin):.9f}")
    for h, start, first in [(9,6,8),(10,6,8),(11,7,10)]:
        a,A = last_interval(h,start,first)
        exponent = (a+h-1+B-1)//B-h-1
        require(exponent>0 and A*P < P**h, "last interval bound")
        c["a"+str(h)] = a
        c["exp"+str(h)] = exponent
    c["min_menu"] = (52*P**c["exp9"]+B-1)//B
    ratio = Fraction(211,4*P)
    tail = (ratio/(1-ratio)**2 + 26*ratio/(1-ratio))/P**9
    loss = (Fraction(8,P)+Fraction(7,P**2)+Fraction(6,P**3)
            +Fraction(47*7,P**4)+47*tail)
    require(loss < Fraction(4,25) and tail < Fraction(1,1000), "reserve loss")
    factor = Fraction(180,157)**29
    require(factor < (52 if fault=="packing" else Fraction(211,4)), "growth rate")
    margin = Fraction(47*23,180)-Fraction(4,25)-Fraction(573*53,5200)
    require(P**100 < 2**573 and margin>0, "entropy")
    c.update(entropy=str(margin),entropy_float=f"{float(margin):.9f}",tail=str(tail))
    for h in range(11,41):
        a = 7
        for t in range(10,h):
            for _ in range(29):
                A = (180*a+23*(h+1)+156)//157
                k = t+valuation(P*A-1)
                require(100*(47*(A-a)-4*A//25)>100+573*k, "interval capacity")
                a = A
        require(a<=(h+16)*Fraction(211,4)**(h-10)<P**(h-1)-1, "width")
    c.update(loss=str(loss),loss_float=f"{float(loss):.9f}",factor=f"{float(factor):.6f}")
    end = P**11-P
    base = valuation(end)
    require(base == sum(P**i-1 for i in range(1,11)), "Legendre endpoint")
    c.update(end=end,precision=base+10)


def anchor(row,n,d,sites=None):
    q = P**d
    all_bits = (1<<q)-1
    bits = w = 1
    if sites is None:
        sites = range(n)
    require(len(set(sites))==n and min(sites)>=0 and max(sites)<P, "anchor sites")
    for i in range(max(sites)+1):
        if i in sites:
            bits |= ((bits<<w)&all_bits) | (bits>>(q-w))
        w = w*(i+1-row*P)%q
    require(bits == all_bits, f"anchor row {row} size {n}")


def layout(h,fault):
    rows = h-3
    occupied = set()
    def assign(row,lo,hi):
        part = [(rows-row)*P+i for i in range(lo,hi)]
        require(1<=row<=rows and 0<=lo<hi<=P and occupied.isdisjoint(part), "site collision")
        occupied.update(part)
        return part
    digits = set()
    for row in [rows,1,*range(2,rows-3)]:
        d = 4 if row in (rows,1) else 1
        n = 27 if d==4 else 8
        if fault=="thin-anchor" and row==rows:
            n -= 1
        anchor(row,n,d)
        assign(row,0,n)
        digits.update(range(1-row,1-row+d))
    groups = {}
    for (height,t),runs in SITES.items():
        if height!=h:
            continue
        length = 1 if (h,t)==(9,4) else 2
        j = runs[0][0]
        if fault=="origin" and t==4:
            j -= 1
        require(h-j+1==t, "valuation shift")
        sites = []
        for r,a,b in runs:
            if fault=="overlap" and a==27 and r==rows:
                a -= 1
            sites.extend(i-(rows-j)*P for i in assign(r,a,b))
        require(min(sites)>=0 and max(sites)<j*P, "relative range")
        groups[t] = j,sites,P**length
        require(digits.isdisjoint(range(t,t+length)), "duplicate digit")
        digits.update(range(t,t+length))
    require(digits==set(range(1-rows,h)), "digit gap")
    return groups


def points(h,j,sites,q,masks):
    m = P**h
    a,b = 1,0
    jets = []
    for i in range(j*P):
        if i in sites:
            jets.append((a,b))
        k = i+1-j*P
        a,b = (a*k)%(m*q),(b*k+a)%q
    require(sites==sorted(sites) and len(jets)==len(sites), "mask order")
    tables = []
    for i in range(0,len(jets),10):
        table = [(0,0)]
        for x,y in jets[i:i+10]:
            table += [(r+x,s+y) for r,s in table]
        tables.append(table)
    out = []
    for mask in masks:
        require(0<=mask<1<<len(sites), "high mask bit")
        f = c = 0
        for table in tables:
            x,y = table[mask&1023]
            mask >>= 10
            f += x
            c += y
        require(f%m==0, "nonzero low digits")
        out.append((f//m%q,c%q))
    return out


def lines():
    # A line b + cw in F_p, simultaneously for w = 0,...,p-1.
    return [[sum(1<<(P*w+(b+c*w)%P) for w in range(P))
             for b in range(P)] for c in range(P)]


def project(pairs,q,packed):
    if q==P:
        for u in range(P):
            require(len({(a+c*u)%P for a,c in pairs})==P, "one-digit gap")
        return
    full = (1<<q)-1
    data = [(a,c,packed[c%P]) for a,c in pairs]
    for v in range(P):
        covered = [0]*P
        for a,c,line in data:
            value = a+c*v
            covered[value%P] |= line[value//P%P]
        require(all(bits==full for bits in covered), f"two-digit gap at u mod p = {v}")


def verify(fault=None,records=False):
    c = {}
    bounds(fault,c)
    anchor(1,6,1,(5,39,41,44,50,52))
    anchor(1,14,2,(*range(13),14))
    anchor(1,21,3)
    anchor(1,27,4)
    anchor(1,8,1,range(45,53))
    groups = {h:layout(h,fault) for h in (9,10)}
    raw = (HERE/"masks.txt").read_bytes()
    require(hashlib.sha256(raw).hexdigest()==DIGEST, "witness digest")
    masks = defaultdict(list)
    for line in raw.splitlines():
        h,t,s = line.split()
        masks[int(h),int(t)].append(int(s,16))
    require(set(masks)==set(SITES), "missing group")
    packed = lines()
    for h,t in SITES:
        j,sites,q = groups[h][t]
        block = masks[h,t]
        if (h,t)==(9,4):
            if fault=="carry-bit":
                block[0] ^= 1
            if fault=="outside":
                block[0] |= 1<<len(sites)
            if fault=="missing-digit":
                block = block[:P-1]
        pairs = points(h,j,sites,q,block)
        if fault=="wrong-slope" and (h,t)==(9,5):
            pairs = [(a,(1-a)%q) for a,b in pairs]
        project(pairs,q,packed)
        c[f"m{h}_{t}"] = len(block)
        if records:
            for mask,(a,b) in zip(block,pairs):
                print(h,t,format(mask,"x"),a,b)
            print("full",h,t,len(sites),q,q)
    c.update(total=sum(map(len,masks.values())), pairs=P**2)
    return c


def self_test():
    for name in (*FAULTS,None):
        option = ["--mutation",name] if name else ["--control"]
        child = subprocess.run([sys.executable,__file__,"--self-test",*option],
                               capture_output=True,text=True,timeout=10)
        token = f"VIOLATION: {name} " if name else "CONTROL_OK"
        require(child.returncode==(10 if name else 0) and token in child.stdout,
                f"calibration failed {name}: {child.stderr}")
        print(child.returncode,child.stdout.strip())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test",action="store_true")
    parser.add_argument("--control",action="store_true")
    parser.add_argument("--mutation",choices=FAULTS)
    parser.add_argument("--records",action="store_true")
    parser.add_argument("--write-constants",type=Path)
    args = parser.parse_args()
    if args.control and args.mutation or (args.control or args.mutation) and not args.self_test:
        parser.error("use one calibration option with --self-test")
    try:
        if args.self_test and not args.control and not args.mutation:
            self_test()
            return 0
        c = verify(args.mutation,args.records)
        if args.self_test:
            print("CONTROL_OK" if not args.mutation else "mutation survived")
        elif not args.records:
            if args.write_constants:
                meta = dict(script=Path(__file__).name,
                            script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
                args.write_constants.write_text(json.dumps({**meta,**c},indent=2)+"\n")
            print("Witness SHA-256",DIGEST)
            print("All projected digits covered",json.dumps(c,sort_keys=True))
    except Violation as err:
        print(f"VIOLATION: {args.mutation or 'verification'} {err}")
        return 10
    return 0


if __name__=="__main__":
    sys.exit(main())
