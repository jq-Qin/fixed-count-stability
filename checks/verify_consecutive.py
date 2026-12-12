"""Finite checks for the consecutive-pattern arguments. Python 3.9+, no packages.

(1) Compare a gap test with reachability in the two-window partial order.
(2) Construct actual words with a single repeated letter. Evaluate the signed
    cluster coefficient by enumerating subsets of actual occurrence starts.
(3) Directly enumerate short words and compare their counts by content.
None of these finite checks proves the general statements about formal series.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial


def check(ok, data):
    if not ok:
        raise AssertionError(data)


def order(w):
    return tuple(sorted(range(len(w)), key=w.__getitem__))


def occurrences(p, w):
    m = len(p)
    return tuple(i for i in range(len(w)-m+1)
                 if len(set(w[i:i+m])) == m and order(w[i:i+m]) == order(p))


def rank(w):
    r = {x: j for j, x in enumerate(sorted(set(w)), 1)}
    return tuple(r[x] for x in w)


def gaps(p, d):
    # Windows begin at 0 and d. Sort the shared positions by value.
    m = len(p)
    if order(p[d:]) != order(p[:-d]):
        return None
    fixed = sorted(range(d, m), key=p.__getitem__)
    left = [[] for _ in range(m-d+1)]
    right = [[] for _ in range(m-d+1)]
    for j in order(p):
        if j < d:
            left[sum(p[k] < p[j] for k in fixed)].append(j)
        if j >= m-d:
            right[sum(p[k-d] < p[j] for k in fixed)].append(j+d)
    return fixed, left, right


def graph_result(p, d):
    # Build the two chains directly. Warshall closure detects incompatibility
    # and identifies incomparable pairs, independently of the gap calculation.
    n = len(p)+d
    R = [0]*n
    a = order(p)
    for shift in (0, d):
        for i, j in zip(a, a[1:]):
            R[i+shift] |= 1 << (j+shift)
    for k in range(n):
        for i in range(n):
            if (R[i] >> k) & 1:
                R[i] |= R[k]
    if any((R[i] >> i) & 1 for i in range(n)):
        return None
    return {(i, j) for i in range(n) for j in range(i+1, n)
            if not ((R[i] >> j) & 1 or (R[j] >> i) & 1)}


def tie_word(p, d, pair):
    fixed, left, right = gaps(p, d)
    u, v = pair
    levels = []
    for i, (a, b) in enumerate(zip(left, right)):
        if u in a:
            check(v in b, (p, d, pair))
            j, k = a.index(u), b.index(v)
            levels.extend((x,) for x in a[:j]+b[:k])
            levels.append((u, v))
            levels.extend((x,) for x in a[j+1:]+b[k+1:])
        else:
            levels.extend((x,) for x in a+b)
        if i < len(fixed):
            levels.append((fixed[i],))
    w = [0]*(len(p)+d)
    for r, positions in enumerate(levels, 1):
        for t in positions:
            w[t] = r
    return tuple(w)


def extend(p, w, h):
    # Insert h fresh values in the prescribed rank gaps of the last m-h.
    # Even spacing avoids collisions with all old letters, including the tie.
    m = len(p)
    y = [a*(h+1) for a in w]
    tail = sorted(y[-(m-h):])
    lower = [0]+tail
    z = [0]*h
    for j in order(p):
        if j >= m-h:
            g = sum(a < p[j] for a in p[:m-h])
            lower[g] += 1
            z[j-(m-h)] = lower[g]
    return rank(y+z)


def signed_sum(starts, m):
    mids = starts[1:-1]
    return sum((-1)**r for r in range(len(mids)+1)
               for subset in combinations(mids, r)
               if all(b-a < m for a, b in
                      zip((starts[0],)+subset, subset+(starts[-1],))))


def window_checks(limit=7):
    checked = 0
    for m in range(2, limit+1):
        c = Counter()
        for p in permutations(range(1, m+1)):
            ties = {}
            admissible = []
            for d in range(1, m):
                tab = gaps(p, d)
                graph = graph_result(p, d)
                checked += 1
                if tab is None:
                    check(graph is None, (p, d, graph))
                    continue
                admissible.append(d)
                _, L, R = tab
                pairs = {(i, j) for a,b in zip(L,R) for i in a for j in b}
                check(graph == pairs, (p, d, pairs, graph))
                if pairs:
                    ties[d] = sorted(pairs)
            if not ties:
                c['chain'] += 1
                continue
            if {p[0], p[-1]} != {1, m}:
                d, pair = min((d, ab) for d in ties for ab in ties[d]
                              if ab[1]-ab[0] < m)
                w = tie_word(p, d, pair)
                starts = occurrences(p, w)
                check(starts == (0, d) and signed_sum(starts, m) == 1,
                      (p, d, pair, w, starts))
                c['interior_extreme'] += 1
            else:
                d = min(ties)
                h = min(admissible)
                w = tie_word(p, d, ties[d][0])
                while len(w) < 2*m:
                    w = extend(p, w, h)
                starts = occurrences(p, w)
                check(2*m <= len(w) < 2*m+h and starts[0] == 0
                      and starts[-1] == len(w)-m and len(starts) >= 3
                      and signed_sum(starts, m) == -1, (p, w, h, starts))
                check(w.count(min(w)) == w.count(max(w)) == 1, (p,w))
                c['opposite_extremes_nonchain'] += 1
            check(len(set(w)) == len(w)-1, (p, w))
        check(sum(c.values()) == factorial(m), (m,c))
        print("m =", m, dict(c))
    print("Shift comparisons with an independent partial order:", checked)


def direct_small():
    # Ternary words for length two and all quaternary words up to length 8
    # for length three. Zero counts must be included when comparing orbits.
    for m, q, nmax in [(2, 3, 7), (3, 4, 8)]:
        pats = list(permutations(range(1, m+1)))
        failures = {p: set() for p in pats}
        for n in range(m, nmax+1):
            orbits = defaultdict(set)
            hist = defaultdict(Counter)
            for w in product(range(q), repeat=n):
                content = tuple(w.count(i) for i in range(q))
                orbits[tuple(sorted(content))].add(content)
                hits = Counter(rank(w[i:i+m]) for i in range(n-m+1)
                               if len(set(w[i:i+m])) == m)
                for p in pats:
                    hist[p,content][hits[p]] += 1
            for p in pats:
                for group in orbits.values():
                    for s in range(n-m+2):
                        if len({hist[p,c][s] for c in group}) > 1:
                            failures[p].add(s)
        for p in pats:
            if p == tuple(sorted(p)) or p == tuple(sorted(p,reverse=True)):
                check(not failures[p], (p,failures[p]))
            else:
                check({0,1,2} <= failures[p], (p,failures[p]))
        print("Direct enumeration (m, q, maximum length):", (m,q,nmax))
        print("Asymmetric layers actually seen:", {p:sorted(v) for p,v in failures.items()})


if __name__ == '__main__':
    window_checks()
    direct_small()
    print("PASS")
