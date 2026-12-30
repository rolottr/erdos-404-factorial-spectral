#!/usr/bin/env python3
"""Replay the two-cover certificate, separation checks and finite-scale budgets."""
import argparse
import hashlib
import json
from fractions import Fraction as F
from math import factorial, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = 53
R = 416_000_000
DIGEST = "3985c4248cc951d049b619910924ef834f5adba85f71b571422b984c00fb9ecd"
FAULTS = ("short", "missing-pair", "four", "mask", "reuse", "drop",
          "separation", "quiet", "entropy", "horizon", "damping", "offset")


class Violation(Exception):
    pass


def check(ok, label):
    if not ok:
        raise Violation(label)


def products(j, n, modulus, endpoint=0):
    x, y = 1, 0
    for i in range(n):
        yield x, y
        b = endpoint-j*P+i+1
        x, y = x*b % modulus, (y*b+x) % modulus


def wheel(j, offsets, power):
    q = P**power
    full = (1 << q)-1
    bits = 1
    for i in offsets:
        a = (-1)**i * factorial(P*j-1)//factorial(P*j-1-i) % q
        bits |= ((bits << a) & full) | (bits >> (q-a))
    return bits


def covers(fault, out, replay=False):
    p = P
    for d, length, starts in ((2, 16, (2,18)), (3, 21, (2,23))):
        for start in starts:
            size = length - int(fault == "short" and d == 3 and start == 2)
            check(wheel(1,range(start,start+size),d)==(1 << p**d)-1, "singleton anchor")
    for parity in (0,1):
        check(wheel(4,range(parity,p,2),3)==(1 << p**3)-1, "first row")
    q = p**4
    full = (1 << q)-1
    check(wheel(1,range(0,p,2),4)==full, "last even")
    odd = wheel(1,range(1,p,2),4)
    missing = {8*i+b for i,x in enumerate((full ^ odd).to_bytes((q+7)//8,"little"))
               if x for b in range(8) if x >> b & 1}
    check(len(missing)==1822, "last odd")
    gaps = []
    for u in range(p):
        w = [x for x,y in products(2,p+1,p*q,q*u)]
        check(w[p] % p == 0 and w[p] % (p*p), "transition unit")
        left = missing.copy()
        for i,j in ((0,52),(10,28)):
            if (i==10 and (u==0 or fault=="four")) or (i==0 and fault=="missing-pair"):
                continue
            check((w[i]+w[j]) % p == 0, "pair divisibility")
            t = ((w[i]+w[j])//p)*pow(w[p]//p,-1,q) % q
            if u==0:
                out["shift"] = t
            left = {g for g in left if (g-t)%q in missing}
            if i==0:
                gaps.append(len(left))
        check(not left, f"translated odd gaps at u={u}")
        if replay:
            print("shift", u, gaps[-1])
    out.update(odd_missing=len(missing), second_needed=sum(bool(x) for x in gaps))


def masks(fault, out, replay=False):
    p = P
    data = (HERE / "masks.txt").read_bytes()
    check(hashlib.sha256(data).hexdigest()==DIGEST, "mask file")
    entries = [tuple(map(int,line.split())) for line in data.splitlines()]
    check(entries==sorted(set(entries)), "mask ordering")
    weights = list(products(3,2*p,p**7))
    records = [[],[]]
    for b,m in entries:
        check(b in (0,1) and 0<=m<1<<p, "mask range")
        if b and fault=="reuse":
            m |= 1<<26
        check(not b or not (m & ((1<<26)|(1<<52))), "pair conflict")
        if fault=="mask":
            m ^= 1
        sites = [b+2*i for i in range(p) if m>>i&1]
        a = sum(weights[i][0] for i in sites)
        c = sum(weights[i][1] for i in sites)
        check(a%p**6==0 and c%p==0, "jet divisibility")
        records[b].append((a//p**6%p,c//p%p,sites))
        if replay:
            prefix = list(products(4,p+1,p*p))[-1][0]//p
            for u in range(p):
                print("mask", b, m, u, (prefix*(a//p**6+u*(c//p)))%p)
    for b,rows in enumerate(records):
        for u in range(p):
            check(len({(a+c*u)%p for a,c,_ in rows if fault!="drop" or a})==p,
                  "missing fifth digit")
            # Directly re-evaluate the polynomials, with a nonzero next digit.
            w = [x for x,y in products(3,2*p,p**7,p**5*(u+p*(u+1)))]
            for a,c,sites in rows:
                check(sum(w[i] for i in sites)%p**7 == ((a+c*u)%p)*p**6, "Taylor check")
        out[f"masks{b}"] = len(rows)
    out["projections"] = 2*p*p


def separation(fault, out):
    p = P
    q = p*p
    sites = [pow((-1)**i * factorial(i),-1,q) for i in range(9)]
    energy, b = min((sum(((a*t+q//2)%q-q//2)**2 for t in sites),a)
                    for a in range(1,q))
    check(energy*9 > q*q and energy == 879843 + int(fault=="separation"),
          "R1 separation")
    check(F(1,64)<(F(1,6)*F(5,6))**2 and 4*F(1,64)*F(6,5)**2 < F(1,9),
          "R1 quiet row")
    check(F(1,600 if fault=="quiet" else 640)<(F(1,24)*F(23,24))**2 and
          factorial(11)>p**4, "R2 quiet row")
    out.update(separation_num=energy, separation_den=q*q, minimizer=b)
    for h in (1,2,3,4,5,6,27,53,107):
        for ell in (1,h):
            for e in ((1,) if h==1 else (1,2)):
                a = 17*p if h==1 else p**h
                b = e*a
                m = (2*h+4)*p+2
                n, k = m, ell
                while n:
                    n //= p
                    k += n
                q = p**k
                x, y = 1, 2
                z = [0]*(m+1)
                for t in range(m,-1,-1):
                    z[t] = (x-y)%q
                    x,y = x*(a-t)%q, y*(b-t)%q
                check(z[0] and x==y==0, "terminal separation")
                check(all((z[t-1]+t*z[t])%q==0 for t in range(1,p)), "reverse orbit")
                first = next((t for t in range(1,m+1) if (z[t-1]+t*z[t])%q),None)
                check(first and first%p==0 and first<=2*h*p, "first companion signal")
                if h>=2:
                    for delay in range(5):
                        t = first+delay*p
                        if any((first//p+i)%p==0 for i in range(1,delay+1)):
                            continue
                        delta = max(min(z[i],q-z[i]) for i in range(t,t+3))
                        check(delta*p**8*(m+1)**4>=q, "delayed detector")



def budgets(fault, out):
    p = P
    check(all(p%i for i in range(2,isqrt(p)+1)), "prime")
    check(sum(F(4**i,factorial(i)) for i in range(12))>p and (p+1)**p<3*p**p,
          "exponential comparisons")
    check(F(1,4*p)+3*F(1,p**6)*F(p,p-1)<F(1,p), "global budget")
    c1 = F(2,p)+F(2,p-1)
    c2 = F(4,p*p)+F(2,p*(p-1))+F(6,p**3)
    check(17**60<p*16**60 and 16**7<p**5 and
          c1+F(1,60)+F(1,20)*(2+F(5,7))<F(1,4), "R1 list exponent")
    check(c2+F(1,800)<F(1,300 if fault=="entropy" else 250), "R2 list exponent")
    for r in (3,4,5,6,7,8,10,26,52,53,54,100,1000,10000):
        s1 = p**3 if r==3 else 2*p**3 if r==4 else p**(r-1)
        check(20*64*3*r*(r-1)*(r+2)<=s1, "R1 mark count")
        check(p**(r-1)>2*r+4 and 2*r*p<p**r, "detector space")
        if r<5:
            continue
        s2 = p**5 if r==5 else 2*p**5 if r==6 else p**(r-1)
        count = 480*r*r*(r-1)
        check(800*(1+(r+4)*count)<=s2, "R2 mark count")
        check(2*r+4-5-3*r==-r-1, "high shell exponent")
        damp = F(16,r*(r-1))
        cutoff = F(3*r*r*(r-1),4) - int(fault=="damping")
        check(damp*cutoff>=12*r and 640*cutoff==count, "high shell damping")
        for value in (F(0),F(1,16),F(1,53**2)):
            ratio = (1-4*(1-F(4,r))*value)/(1-4*(1-F(4,r-1))*value)
            check(0<ratio<=1-damp*value, "kernel ratio")
        q = p**(r-1)
        for s in (q+p**5,2*q,3*q,p*q-p**5,p*q):
            if s<=q or s>p*q or s%p**5:
                continue
            blocks,rest = divmod(s-4,q)
            check(blocks<p and rest%p**3==p**3-4 and rest>0, "aligned cut")
    # Base of s <= p^(s/1000) in consecutive blocks of 1000.
    check(p**4 > 2000 and p**5//1000>=6 and p**6>1000*7, "shell count absorption")
    horizon = R+(p**4 if fault=="horizon" else 0)
    check(199*p**5>200*(horizon+100002), "finite simultaneous bound")
    out.update(scale=R, first=p**5, safety=199*p**5-200*(R+100002),
               denominator=250, marks5=480*25*4, marks6=480*36*5)


def averaging(fault, out):
    tests = 0
    for p,r,h,k in ((3,1,3,3),(3,1,3,5),(3,2,3,6),(5,1,3,5)):
        for end in (1,p**r):
            q = p**k
            counts = dict.fromkeys(range(0,q,p**(r+1)),0)
            for root in range(0,p**max(k,h+1),p**(h+1)):
                for b in range(0,p**h,p**r):
                    # An omitted offset is a violation of the uniform average.
                    if fault=="offset" and b==0:
                        continue
                    a = (root+p*b)%q
                    counts[a] += 1
            check(len(set(counts.values()))==1 and min(counts.values())>0,
                  "origin multiplicity")
            tests += 1
            if end==p**r and k>=r+2:
                for a in counts:
                    if (a+p*end)%p**(r+2)==0:
                        continue
                    for root in (0,p**k,2*p**k):
                        start = (a-root)%q
                        check(start+p*end<=q, "repeated child in root")
    out["averages"] = tests


def run(fault=""):
    result = {"prime":P}
    for fn, choices in ((covers,FAULTS[:3]),(masks,FAULTS[3:6]),(separation,FAULTS[6:8]),
                        (budgets,FAULTS[8:11]),(averaging,FAULTS[11:])):
        if not fault or fault in choices:
            fn(fault,result)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test",nargs="?",const="all",choices=("all","control")+FAULTS)
    parser.add_argument("--emit",action="store_true")
    parser.add_argument("--records",action="store_true")
    args = parser.parse_args()
    if args.records:
        covers("", {}, True)
        masks("", {}, True)
        return 0
    if args.self_test and args.self_test!="control":
        for fault in FAULTS if args.self_test=="all" else (args.self_test,):
            try:
                run(fault)
            except Violation as exc:
                print("VIOLATION:",fault,exc)
            else:
                raise RuntimeError("missed mutation "+fault)
        return 10
    result = run()
    record = {"script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "constants":result}
    path = HERE / "constants.json"
    if args.emit:
        path.write_text(json.dumps(record,indent=2,sort_keys=True)+"\n")
    else:
        check(record==json.loads(path.read_text()), "manifest binding")
    print(json.dumps(result,sort_keys=True))
    def decimal(x,y):
        return f"{x//y}.{10**8*(x%y)//y:08d}"
    print("R1 minimum",decimal(result["separation_num"],result["separation_den"]),
          "R2 exponent margin",decimal(result["safety"],200))
    print("Finite checks only. The uniform weight bound is unproved.")
    if args.self_test=="control":
        print("CONTROL_OK")
    return 0


if __name__=="__main__":
    try:
        raise SystemExit(main())
    except Violation as exc:
        print("VIOLATION:",exc)
        raise SystemExit(10)
