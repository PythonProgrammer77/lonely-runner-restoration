"""Independently search all optimum lap cells using exact fractions."""
from fractions import Fraction as Q
from itertools import combinations
from math import floor
import sys

from crosscheck import chain
from greedy_case import peak


def check(speeds):
    # All breakpoints in the first half period, including zero.
    cuts = {Q(i, v) for v in speeds for i in range(1+v//2)}
    events = []
    for left in cuts:
        labels = {v: floor(left*v) for v in speeds}
        radius, (a, b) = peak(speeds, labels)
        t = Q(labels[a]+labels[b]+1, a+b)
        if t <= Q(1, 2):
            events.append((radius, tuple(labels.items())))
    best = max(r for r, _ in events)
    assert best >= Q(1, len(speeds)+1)
    for r, labels in events:
        if r == best:
            assert chain(labels), (speeds, labels)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks need assertions enabled")
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    for size in range(2, limit+1):
        for v in combinations(range(1, limit+1), size):
            check(v)
    print("All maximizing cells passed through height", limit)
