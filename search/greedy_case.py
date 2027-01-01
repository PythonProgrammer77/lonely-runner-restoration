"""An independent check of the greedy failure using rational arithmetic."""
from fractions import Fraction as Q
from itertools import combinations
from math import floor


V = (2, 5, 8, 18, 27, 28, 29)


def peak(speeds, laps):
    """Lowest intersection radius of rising and falling affine bounds."""
    return min((Q(a*(laps[b]+1) - b*laps[a], a+b), (min(a, b), max(a, b)))
               for a in speeds for b in speeds)


def optimize(speeds):
    cells = {Q(i, v) for v in speeds for i in range(1+v//2)}
    maxima = {}
    for start in cells:
        laps = {v: floor(v*start) for v in speeds}
        radius, (a, b) = peak(speeds, laps)
        t = Q(laps[a]+laps[b]+1, a+b)
        if t <= Q(1, 2):
            assert min(min((t*v) % 1, (-t*v) % 1) for v in speeds) == radius
            maxima[t] = radius
    best = max(maxima.values())
    return {t: r for t, r in maxima.items() if r == best}


def greedy(speeds, t):
    laps = {v: floor(v*t) for v in speeds}
    remaining = set(speeds)
    deleted = []
    while len(remaining) > 1:
        r, (a, b) = peak(remaining, laps)
        if r*(len(remaining)+1) < 1:
            return deleted, remaining, r
        u = max((a, b), key=lambda v: peak(remaining-{v}, laps)[0])
        deleted.append(u)
        remaining.remove(u)
    return deleted, remaining, Q(1, 2)


def validate(speeds, t, order):
    laps = {v: floor(v*t) for v in speeds}
    remaining = set(speeds)
    for i in order:
        assert peak(remaining, laps)[0]*(len(remaining)+1) >= 1
        remaining.remove(i)
    assert not remaining


if __name__ == "__main__":
    t = Q(7, 45)
    assert optimize(V) == {t: Q(1, 5)}
    assert greedy(V, t) == ([27, 8, 28, 5, 18], {2, 29}, Q(10, 31))
    validate(V, t, [18, 5, 8, 2, 27, 28, 29])
    assert len(greedy(V, Q(3, 31))[1]) == 1
    print("Greedy fails at the unique optimum up to reflection.")
    print("A different order passes there. Greedy passes at 3/31.")
