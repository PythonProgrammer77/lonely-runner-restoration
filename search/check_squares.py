"""Check small traps for extension of proper square-compatible colorings."""
from itertools import combinations


def choices(speeds, colors):
    n = len(speeds)+1
    i = len(colors)
    active = [v for v in speeds if v <= i]
    result = []
    for y in range(n):
        if any(colors[-v] == y for v in active):
            continue
        if all((colors[-a]-colors[-a-b]) % n + (y-colors[-a]) % n ==
               (colors[-b]-colors[-a-b]) % n + (y-colors[-b]) % n
               for a, b in combinations(active, 2) if a+b <= i):
            result.append(y)
    return result


def greedy(speeds, base=None):
    n = len(speeds)+1
    colors = [0]
    for _ in range(1, 3*max(speeds)):
        allowed = choices(speeds, colors)
        if not allowed:
            break
        if base is None:
            colors.append(min(allowed))
        else:
            colors.append(min(allowed, key=lambda y: (y-colors[-1]-base) % n))
    return colors


def verify_time(speeds, p, q):
    n = len(speeds)+1
    colors = []
    for i in range(3*max(speeds)):
        c = (n*p*i//q) % n
        assert c in choices(speeds, colors)
        colors.append(c)


if __name__ == "__main__":
    speeds = (1, 3, 4)
    assert greedy(speeds) == [0, 1, 0, 1, 2]
    assert not choices(speeds, greedy(speeds))
    verify_time(speeds, 3, 7)
    speeds = (1, 5, 8, 9)
    lengths = [len(greedy(speeds, b)) for b in range(5)]
    assert lengths == [9, 9, 10, 13, 13]
    verify_time(speeds, 2, 7)
    print("Greedy lengths", lengths)
    print("Verified floor colorings at 3/7 and 2/7")
