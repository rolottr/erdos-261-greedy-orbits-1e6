"""Finite tests for terminal masks. Python 3. No external data."""
import sys

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def moment(x):
    return sum(i << i for i in range(x.bit_length()) if (x >> i) & 1)

def extend(b, t, carry):
    T = b.bit_length()-1
    w = moment(b)
    c = b + (b << t)
    need(t % 4 == 2 and c.bit_length() == T+t+1, "shift")
    need(moment(c) == w + ((w+b*t) << t) + (carry << (T+1)), "carry")
    return c

def mask(y, k):
    e = 1 if y%4 == 1 else 3
    b = e
    h = (y+1 & -(y+1)).bit_length()-1
    # y = 2^k-1 is extended by a zero bit.
    for r in range(4097):
        T = b.bit_length()-1
        t = T-h+1
        if b % (1 << (k+1)) == y and t > k+h+2 and t%4 == 2 and b >> t == 1 << (h-1):
            break
        b *= 5
    else:
        raise ValueError("finite seed cap")
    if e == 3 and moment(b)%3:
        b = extend(b,t,1)
        if moment(b)%3:
            s = 4*b.bit_length()+2
            b = extend(b,s,0)
            b = extend(b,2*t+s,1)
    need(b%(1 << k)==y and (e==1 or moment(b)%3==0), "mask")
    return r

def witness(n, m, offsets, y, k):
    need(n>0 and m>=k and len(offsets)>=2 and offsets[-1]==m,"size")
    need(all(1<=i<=m for i in offsets) and offsets==sorted(set(offsets)), "indices")
    need(sum((n+i) << (m-i) for i in offsets) == n << m, "cleared sum")
    need((1 << m)-sum(1 << (m-i) for i in offsets) == y, "mask value")
    need(all(((y>>i)&1)==int(m-i not in offsets) for i in range(1,k)), "suffix")

def test():
    for k in range(2,7):
        need({pow(5,r,1<<k) for r in range(1<<(k-2))}==set(range(1,1<<k,4)), "powers")
    seeds = [mask(y,k) for k in range(2,5) for y in range(1,1<<k,2)]
    for m in range(2,10):
        for D in range(1,1<<m,2):
            for n in (1,2,7):
                s = sum((n+m-i)<<i for i in range(m) if not (D-1)>>i&1)
                need(s-(n<<m)==(2<<(m))-2+moment(D)-D*(n+m), "identity")
    for t in (2,6,10):
        for a in (1,3,5):
            need((pow(2,t*(1+(1<<t))**(a-1),(1+(1<<t))**a)+1) % (1+(1<<t))**a==0,"lift")
    for b in range(1,101,2):
        for x in range(b-1,4*b,b):
            for q in range(2,14,2):
                v, rem = divmod(x**q-1,x+1)
                need(rem==0 and (v+q)%b==0, "quotient")
    for b in (3,15,75,195):
        for x in range(1,20,3):
            for q in range(2,14,2):
                v, rem = divmod(x**q-1,x+1)
                need(rem==0 and (2*v+b)%3==0, "factor three")
    for y in range(1,32,2):
        for u in range(1,16,2):
            d = 1
            while pow(2,d,y*u)!=1%(y*u):
                d += 1
                need(d<=y*u, "order")
            j, rem = divmod((2<<d)-2,y)
            need(rem==0 and j%4==2 and j%(2*u)==0,"spacing")
    count = 0
    for b,d in ((1,3),(1,4),(1,5),(5,5),(5,9)):
        j, rem = divmod((1<<d)-2,b)
        X = 1<<j
        need(rem==0 and (X+1)%b==0 and j>=b.bit_length(), "block")
        D = b*(X+1)
        need(moment(D)==moment(b)*(X+1)+j*X*b, "double")
        prev = 0
        for q in range(4,45,2):
            if (2*q-moment(b))%b:
                continue
            m = q*j+d-1
            A, rem = divmod((1<<(m+1))-2+moment(D),D)
            n = A-m
            need(rem==0 and n>prev and n>=m+2, "growth")
            prev = n
            offsets = [m-i for i in reversed(range(m)) if not (D-1)>>i&1]
            witness(n,m,offsets,D,j)
            count += 1
    return len(seeds),max(seeds),count

def main():
    if sys.argv[1:]==["--self-test"]:
        witness(4,2,[1,2],1,2)
        try:
            witness(5,2,[1,2],1,2)
        except ValueError as exc:
            need(str(exc)=="cleared sum","wrong rejection")
            print("PASS planted n=5 rejected")
            return
        raise ValueError("missed planted error")
    need(not sys.argv[1:], "usage: check.py [--self-test]")
    print("PASS seeds, max r, complete witnesses", *test())

if __name__=="__main__":
    try:
        main()
    except ValueError as exc:
        raise SystemExit("FAIL "+str(exc))
