"""Verify the greedy failure in COLORING.md with exact arithmetic."""
from fractions import Fraction
from math import floor


def greedy(speeds, base):
    n = len(speeds) + 1
    lift = [0]
    for i in range(1, 2 * max(speeds)):
        forbidden = {lift[i-v] % n for v in speeds if i >= v}
        for step in (base, base+1):
            color = lift[-1] + step
            if color % n not in forbidden:
                lift.append(color)
                break
        else:
            break
    return lift


def valid(speeds, lift):
    n = len(speeds) + 1
    steps = [y-x for x, y in zip(lift, lift[1:])]
    return (len(lift) == 2 * max(speeds)
            and max(steps) - min(steps) <= 1
            and all((lift[i+v] - lift[i]) % n != 0 for v in speeds
                    for i in range(len(lift)-v)))


if __name__ == "__main__":
    V = (1, 4, 16)
    lengths = [len(greedy(V, b))-1 for b in range(4)]
    assert lengths == [3, 15, 15, 3]
    witness = [floor(4*i*Fraction(1, 3)) for i in range(32)]
    assert valid(V, witness)
    print("Greedy prefix lengths", lengths)
    print("Valid steps", [y-x for x, y in zip(witness, witness[1:])])
