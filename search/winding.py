"""Greedy periodic coloring and the aggregate winding test in COLORING.md."""
from itertools import permutations, product


def mex_period(speeds):
    """Store the last H values, which determine the entire future."""
    n, h = len(speeds)+1, max(speeds)
    colors, seen = [], {}
    while True:
        if len(colors) >= h:
            state = tuple(colors[-h:])
            if state in seen:
                return colors[seen[state]:]
            seen[state] = len(colors)
        forbidden = {colors[-a] for a in speeds if a <= len(colors)}
        colors.append(next(i for i in range(n) if i not in forbidden))


def winding(colors, a, b):
    def descents(v, length):
        return sum(colors[i] > colors[i+v] for i in range(length))
    return descents(a, b) - descents(b, a)


def consistent(speeds, colors):
    assert len(colors) == 2*max(speeds)
    assert all(colors[i] != colors[i+v] for v in speeds
               for i in range(len(colors)-v))
    z = {(a, b): winding(colors, a, b) for a, b in product(speeds, repeat=2)}
    return all(a*z[b, c] - b*z[a, c] == c*z[b, a]
               for a, b, c in product(speeds, repeat=3))


if __name__ == "__main__":
    V = (1, 4, 5)
    C = mex_period(V)
    assert C == [3, 2, 3, 0, 1, 0, 1, 2]
    N, H = len(V)+1, max(V)
    cases = 0
    for offset in range(len(C)):
        for p in permutations(range(N)):
            sample = [p[C[(offset+i) % len(C)]] for i in range(2*H)]
            assert not consistent(V, sample)
            cases += 1
    assert consistent(V, [(N*i//3) % N for i in range(2*H)])
    print("Period", C)
    print("Failed shifts and permutations", cases)
    print("Floor coloring at 1/3 passes")
