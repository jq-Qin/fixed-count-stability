"""Independent, integer-only checks for the classical fixed-count theorem.

Run with Python 3.9+ and no third-party packages. The dynamic program scans
actual words and their prefix-subsequence counts. It never calls the formulas
being tested. In a word on exactly m symbols a match must use them all, so
we may rename the letters in pattern order. This is an equality of literal
subsequence problems and does not assume stability.
"""
from functools import lru_cache
from itertools import permutations, product
from math import comb, isqrt
from collections import Counter


def require(ok, details):
    if not ok:
        raise AssertionError(details)


def count_exact(counts, s):
    m = len(counts)

    @lru_cache(maxsize=None)
    def visit(rem, prefix):
        if prefix[m] > s:
            return 0
        if not any(rem):
            return int(prefix[m] == s)
        total = 0
        for i, n in enumerate(rem):
            if not n:
                continue
            new = list(prefix)
            new[i+1] = min(s+1, prefix[i+1] + prefix[i])
            total += visit(rem[:i]+(n-1,)+rem[i+1:], tuple(new))
        return total

    result = visit(tuple(counts), (1,)+(0,)*m)
    visit.cache_clear()
    return result


def pair(m, a, b, s):
    return (count_exact((a, b, 1)+(1,)*(m-3), s),
            count_exact((a, 1, b)+(1,)*(m-3), s))


def part(d):
    p = [1] + [0]*d
    for j in range(1, d+1):
        for i in range(j, d+1):
            p[i] += p[i-j]
    return p[d]


def construction(s):
    if s == 1:
        return 2, 2
    if s == 4:
        return 4, 2
    # ceil(2 sqrt(s+1)) computed without floating-point arithmetic
    t = isqrt(4*(s+1)-1)+1
    a, b = t//2, (t+1)//2
    if a*b-s == a:
        if b == a+1:
            a, b = a-1, b+1
        elif a >= 5:
            a, b = a-2, b+2
    return a, b


def predicted(m, a, b, s):
    if (a, b, s) == (4, 2, 4):
        return comb(m+1, 2)+m-2, comb(m+1, 2)+m+2
    d = a*b-s
    if 0 < d < min(a,b):
        return part(d), 0
    if d == a and b >= a >= 2:
        r = 1 + int(a == b)
        return part(a) + r*(m-2), r*(a+m-2)
    if s == 1 and a == b == 2:
        return m*m-m-1, m*m-m-2
    raise ValueError((m, a, b, s))


def verify_constructions():
    total = 0
    for m, stop in [(3, 100), (4, 50), (5, 30), (6, 16), (7, 9)]:
        for s in range(1, stop+1):
            a, b = construction(s)
            result = pair(m, a, b, s)
            expected = predicted(m, a, b, s)
            require(result == expected and result[0] != result[1],
                    (m, s, a, b, result, expected))
            t = isqrt(4*(s+1)-1)+1
            require(a+b == t+int(s in (1,4)), (m, a, b, s, t))
            total += 1
    print("Sharp construction, independently counted cases:", total)


def verify_simple():
    total = 0
    for m in range(3, 7):
        for s in range(1, 15):
            if s == 1:
                a = 2
                expected = (m*m-m-1, m*m-m-2)
            elif s % 2:
                a = (s+1)//2
                expected = (1, 0)
            else:
                a = s
                base = comb(s//2+m-1, m-1)
                expected = (base+m-2, base+s+m-2)
            result = pair(m, a, 2, s)
            require(result == expected, (m, s, a, result, expected))
            total += 1
    print("Simple two-letter construction, cases:", total)


def verify_exception():
    total = 0
    for m in range(3, 9):
        for i in range(m):
            for j in range(m):
                if i == j:
                    continue
                counts = [1]*m
                counts[i], counts[j] = 2, 3
                got = count_exact(counts, 4)
                require(got == m, (m, i, j, got))
                total += 1
    print("s=4, all placements of 2 and 3 tested for m=3..8:", total)


def literal_check():
    # No renaming here. For small alphabets, aggregate literal counts for
    # every pattern, including nonmonotone ones, by enumerating all words.
    from itertools import combinations
    total = 0
    for m, largest_n in [(3, 7), (4, 7)]:
        letters = tuple(range(m))
        for n in range(m, largest_n+1):
            table = Counter()
            for w in product(letters, repeat=n):
                mult = tuple(w.count(c) for c in letters)
                if not all(mult) or sum(x > 1 for x in mult) > 2:
                    continue
                raw = Counter()
                for idx in combinations(range(n), m):
                    subseq = tuple(w[i] for i in idx)
                    if len(set(subseq)) == m:
                        raw[subseq] += 1
                for p, hits in raw.items():
                    table[(p, mult, hits)] += 1
            for s in range(1, 10):
                a, b = construction(s)
                if a+b+m-2 != n:
                    continue
                for p in permutations(letters):
                    results = []
                    for j in (1, 2):
                        c = [1]*m
                        c[p[0]], c[p[j]] = a, b
                        results.append(table[(p, tuple(c), s)])
                    require(tuple(results) == predicted(m, a, b, s),
                            (m, p, s, results))
                    total += 1
    print("Literal (pattern, s) checks without relabeling:", total)


if __name__ == "__main__":
    verify_constructions()
    verify_simple()
    verify_exception()
    literal_check()
    print("PASS")
