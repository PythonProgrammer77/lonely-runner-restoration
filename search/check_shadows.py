"""Independent verification of the shadow length records with fractions."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from verify import pieces


def length(speeds, x):
    n = len(speeds)+1
    parts = pieces([v for v in speeds if v != x], n)
    segs = []
    for a, b in parts:
        c, d = a*x, b*x
        for k in range(int(c), int(d)+1):
            segs.append((max(0, c-k), min(1, d-k)))
    mass, tail = Q(), Q()
    for a, b in sorted(segs):
        mass += max(0, b-max(a, tail))
        tail = max(b, tail)
    return mass


def main():
    if not __debug__:
        raise RuntimeError("Checks need assertions enabled")
    data = Path(__file__).resolve().parents[1] / "data"
    missed = set()
    for line in (data/"shadows.txt").read_text().splitlines():
        tag, alternative, *record = line.split()
        speeds = tuple(map(int, record))
        target = Q(2, len(speeds)+1)
        assert tag == "largest-fails" and speeds not in missed
        assert length(speeds, speeds[-1]) < target
        assert int(alternative) in speeds[:-1]
        assert length(speeds, int(alternative)) >= target
        missed.add(speeds)
    print("Verified shadow exceptions and alternatives", len(missed))
    for m in range(2, 14):
        for speeds in combinations(range(1, 14), m):
            fails = length(speeds, speeds[-1]) < Q(2, m+1)
            assert fails == (speeds in missed), speeds
    print("Exhaustive comparison through height 13 passed.")
    v = sorted(set(range(1, 74)) - {70, 72} | {140, 144})
    lengths = [length(v, x) for x in v[-3:]]
    assert lengths == [Q(1, 37), Q(8, 333), Q(4, 185)]
    print("Lengths for 73, 140 and 144", *lengths)


if __name__ == "__main__":
    main()
