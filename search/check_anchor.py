"""Two small examples for the single-speed square test."""
from itertools import combinations
from verify import pieces


def paths(C, n, a, b, i):
    def step(x, v):
        return (C[x+v] - C[x]) % n
    return (step(i, a) + step(i+a, b), step(i, b) + step(i+b, a))


def winding(C, a, b, k=0):
    def desc(v, length):
        return sum(C[i] > C[i+v] for i in range(k, k+length))
    return desc(a, b) - desc(b, a)


def test(C, n, V, c):
    h = max(V)
    assert len(C) >= 2*h+c-1 and c in V
    for v in V:
        assert all(C[i] != C[i+v] for i in range(len(C)-v))
        for i in range(h-1):
            x, y = paths(C, n, c, v, i)
            assert x == y
    Z = {v: winding(C, c, v) for v in V}
    for a, b in combinations(V, 2):
        shifted = [winding(C, a, b, k) for k in range(c)]
        assert sum(shifted) == a*Z[b] - b*Z[a]
        assert all(a+b <= n*(z+a) for z in shifted)
    return [p for p in range(c) if all((Z[v]+p*v) % c == 0 for v in V)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks need assertions enabled")
    C = [0, 1, 2, 0, 1, 2, 0, 3]
    assert test(C, 4, (1, 2, 4), 1) == [0]
    assert paths(C, 4, 2, 4, 1) == (6, 2)
    assert pieces((1, 2, 4), 4)
    print("An unchecked square has unequal path sums.")
    C = [0, 1, 0, 1, 2, 3, 2, 3] * 3
    V = (1, 3, 4, 5)
    assert not test(C, 4, V, 4)
    assert (winding(C, 4, 1), winding(C, 4, 3)) == (-1, 0)
    for v in V:
        for i in range(8):
            x, y = paths(C, 4, 4, v, i)
            assert x == y
    assert not pieces(V, 4)
    print("The periodic example fails the congruence. No time clears at 1/4.")
