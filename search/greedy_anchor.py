"""Check the delay in greedy coloring for every anchor, base and residue."""
from check_anchor import paths, winding, test


def greedy(speeds, c, base, p=None):
    n, h = len(speeds)+1, max(speeds)
    colors = [0]
    residues = set(range(c)) if p is None else {p}
    for k in range(1, 2*h+c-1):
        for offset in range(n):
            y = (colors[-1]+base+offset) % n
            if any(k >= v and colors[k-v] == y for v in speeds):
                continue
            trial = colors + [y]
            viable = residues.copy()
            for v in speeds:
                # Both sums defining the winding are now fully known.
                if k == c+v-1:
                    z = winding(trial, c, v)
                    viable = {r for r in viable if (z+v*r) % c == 0}
                i = k-c-v
                if 0 <= i < h-1:
                    x, y2 = paths(trial, n, c, v, i)
                    if x != y2:
                        viable.clear()
                if not viable:
                    break
            if viable:
                colors, residues = trial, viable
                break
        else:
            return colors
    assert residues <= set(test(colors, n, speeds, c))
    return colors


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks need assertions enabled")
    speeds = (2, 9, 10, 11)
    n, h = len(speeds)+1, max(speeds)
    for c in speeds:
        maxima = [max(len(greedy(speeds, c, b, p)) for p in [None, *range(c)])
                  for b in range(n)]
        assert max(maxima) == 20 < 2*h+c-1
        colors = [(n*2*i//15) % n for i in range(2*h+c-1)]
        assert test(colors, n, speeds, c)
        print("Anchor", c, "best lengths by base", maxima,
              "floor coloring passed on", len(colors), "vertices")
