"""Independent small checks of the search and the two-deletion obstruction."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
from verify import pieces, restored


@lru_cache(maxsize=200000)
def chain(cells):
    """Try every next deletion, without selecting a hardest pair."""
    n = len(cells) + 1
    if n <= 2:
        return True
    if any(x + y > n * (x * (j + 1) - y * i)
           for x, i in cells for y, j in cells):
        return False
    return any(chain(cells[:k] + cells[k+1:]) for k in range(n - 1))


def has_chain(speeds):
    """Try each possible left endpoint for the complete race."""
    n = len(speeds) + 1
    for v in speeds:
        for p in range(1, v * n, n):
            if all(v <= w * p % (n * v) <= (n - 1) * v for w in speeds):
                if chain(tuple((w, w * p // (n * v)) for w in speeds)):
                    return True
    return False


def main():
    if not __debug__:
        raise RuntimeError("Checks need assertions enabled")
    v = sorted(set(range(1, 74)) - {70, 72} | {140, 144})
    expected = [(Q(j, 74), Q(j, 74)) for j in range(1, 74) if gcd(j, 74) == 1]
    assert pieces(v, 74) == expected
    assert not restored(v, 144)
    assert not restored(v, 140)
    assert restored(v, 73)
    print("74 runners: 36 isolated solutions. Deleting 73 works, 140 and 144 fail.")
    data = Path(__file__).resolve().parents[1] / "data"
    failures = {tuple(map(int, line.split()[1:]))
                for line in (data / "largest.txt").read_text().splitlines()}
    for w in sorted(failures):
        assert pieces(w, len(w) + 1)
        assert not restored(w, w[-1])
        assert restored(w, w[-2])
    print(f"Verified {len(failures)} obstructions to deleting the largest.")
    for size in range(2, 14):
        for w in combinations(range(1, 14), size):
            assert (not restored(w, w[-1])) == (w in failures), w
    print("Exhaustive comparison with the interval search through height 13 passed.")
    for size in range(2, 19):
        for w in combinations(range(1, 19), size):
            assert has_chain(w), w
    print("Exhaustive chain test through height 18 passed.")


if __name__ == "__main__":
    main()
