"""Check the one-deletion criterion with exact integers."""
from itertools import product
from crosscheck import chain, has_chain


def test(speeds):
    # speeds[j-1] = j mod n, so time 1/n gives the desired grid.
    n = len(speeds) + 1
    assert all(v % n == j for j, v in enumerate(speeds, start=1))
    labels = tuple((v, v // n) for v in speeds)
    plus = all(v <= ((n-1)*(n-j)-n)*speeds[0]
               for j, v in enumerate(speeds[:-1], start=1))
    minus = all(v <= ((n-1)*j-n)*speeds[-1]
                for j, v in enumerate(speeds[1:], start=2))
    assert chain(labels) == (plus or minus), speeds
    if max(speeds[:-1]) <= (n-2)*speeds[0]:
        assert plus
    return plus or minus


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks need assertions enabled")
    assert not test((1, 10, 3))
    assert has_chain((1, 3, 10))
    checked = passed = 0
    for n in range(3, 10):
        for speeds in product(*(range(j, 3*n, n) for j in range(1, n))):
            checked += 1
            passed += test(speeds)
    print("Grid tests agreed on", checked, "races.")
    print(passed, "had a chain in the original laps.")
