"""Find the 20 rational samples used in Certificate.lean.

The search is outside the trusted proof. Lean checks the resulting list
directly and does not use this program or an external list of triples.
"""
from itertools import combinations


def main():
    remaining = set(combinations(range(1, 37), 3))
    assert len(remaining) == 7140
    times = {}
    for q in range(2, 73):
        for p in range(1, q//2+1):
            good = tuple(v for v in range(1, 37)
                         if 4*min(v*p % q, -v*p % q) >= q)
            times.setdefault(good, (p, q))
    cover = {a: set(combinations(a, 3)) for a in times}
    samples = []
    while remaining:
        a = max(cover, key=lambda speeds: len(remaining & cover[speeds]))
        if not remaining & cover[a]:
            raise ValueError("Sample pool did not cover all triples")
        remaining -= cover[a]
        samples.append(times[a])
    print(f"{len(samples)} samples")
    print(samples)


if __name__ == "__main__":
    main()
