"""Independent weighted word enumeration by a finite prefix automaton.

The symbol weights are permuted and the coefficient of each occurrence
count is compared without using cluster identities or gap tests. Unequal
values prove failure of symmetry, while agreement at finitely many
weights cannot establish symmetry. Integer arithmetic only. Python 3.9+.
"""
from collections import Counter
from itertools import combinations


def automaton(p, q):
    m = len(p)
    exact = {tuple(vals[i-1] for i in p)
             for vals in combinations(range(q),m)}
    prefix = sorted({w[:i] for w in exact for i in range(m)})
    index = {w:i for i,w in enumerate(prefix)}
    edges = []
    for w in prefix:
        out = []
        for a in range(q):
            u = w+(a,)
            hit = int(u in exact)
            while u not in index:
                u = u[1:]
            out.append((index[u],hit))
        edges.append(out)
    return edges


def evaluate(edges, weights, nmax, cap):
    # Pack the polynomial in base 2**width. Coefficients are nonnegative
    # and bounded by the total weight of all words, so carries cannot occur.
    width = pow(sum(weights),nmax).bit_length()
    mask = (1 << (width*(cap+1))) - 1
    digit = (1 << width)-1
    dp = [1]+[0]*(len(edges)-1)
    out = []
    for n in range(1,nmax+1):
        new = [0]*len(dp)
        for value,steps in zip(dp,edges):
            if not value:
                continue
            for (j,hit),w in zip(steps,weights):
                new[j] += (value*w) << (hit*width)
        dp = [x & mask for x in new]
        tot = sum(dp)
        row = [(tot>>(k*width)) & digit for k in range(cap+1)]
        if n <= cap and sum(row) != sum(weights)**n:
            raise ArithmeticError("coefficient sum mismatch")
        out.append(row)
    return out


def check_direct():
    from itertools import product
    p = (1,3,2)
    wts = (2,1,4,3)
    rows = evaluate(automaton(p,4),wts,7,7)
    for n in range(1,8):
        hist = Counter()
        for w in product(range(4),repeat=n):
            c = sum(w[i]<w[i+2]<w[i+1] for i in range(n-2))
            value = 1
            for a in w:
                value *= wts[a]
            hist[c] += value
        if [hist[i] for i in range(8)] != rows[n-1]:
            raise ArithmeticError((n,hist,rows[n-1]))


def test(p,q,control=False,cap=12,nmax=72):
    edges = automaton(p,q)
    weights = tuple(range(1,q+1))
    ref = evaluate(edges,weights,nmax,cap)
    first = [None]*(cap+1)
    for i in range(q-1):
        other = list(weights)
        other[i],other[i+1]=other[i+1],other[i]
        result = evaluate(edges,other,nmax,cap)
        for s in range(cap+1):
            for n,(u,v) in enumerate(zip(ref,result),1):
                if u[s]!=v[s]:
                    if first[s] is None or n < first[s][0]:
                        first[s] = (n,i+1)
                    break
    ok = all(x is None for x in first) if control else all(first)
    print(''.join(map(str,p)), 'q =',q,'states =',len(edges),
          'first differences (length, swap lower rank), s = 0..12:',first)
    if not ok:
        raise AssertionError((p,first))


if __name__ == '__main__':
    check_direct()
    test((1,3,2),4)
    test((1,3,2,4),5)
    test((2,1,4,3,5),8)
    test((1,3,2,5,4,6),9)
    test((1,2,4,3,5),8,control=True)
    print('PASS')
