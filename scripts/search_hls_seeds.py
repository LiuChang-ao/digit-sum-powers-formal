"""Find and verify ternary pairs for the separated-square construction."""

import argparse
from collections import defaultdict
from itertools import product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
BLOCK = 3**8
TABLE = [0] * BLOCK
for i in range(1, BLOCK):
    TABLE[i] = TABLE[i // 3] + i % 3


def weight(n):
    total = 0
    while n:
        n, digit = divmod(n, BLOCK)
        total += TABLE[digit]
    return total


def reference(n):
    total = 0
    while n:
        n, d = divmod(n, 3)
        total += d
    return total


def search():
    pairs = {17: (3788, 421), 21: (1403, 3788), 24: (3788, 18940),
             26: (17468, 3788)}
    pool = set()
    powers = [3**j for j in range(97)]
    for length in range(2, 97):
        for leading, defect, units in product((1, 2), repeat=3):
            for pos in range(1, length):
                u = leading * powers[length] - defect * powers[pos] - units
                if u > 0:
                    pool.add(u)
    pool.update(range(1, 400001))
    groups = defaultdict(list)
    for u in pool:
        if u % 3:
            w = weight(u)
            groups[w].append((w - weight(u*u), u))
    for group in groups.values():
        group.sort(key=lambda row: (-row[0], row[1]))
    for k in range(9, 188):
        if k in pairs:
            continue
        # Test near-balanced and unbalanced weight splits in a fixed order.
        for left in range(k//2, 0, -1):
            right = k - left
            found = False
            for d, u in groups[left]:
                if not groups[right] or d + groups[right][0][0] <= 0:
                    break
                for e, v in groups[right]:
                    if d + e <= 0:
                        break
                    if weight(2*u*v) == d+e:
                        pairs[k] = u, v
                        found = True
                        break
                if found:
                    break
            if found:
                break
    return [{"k": k, "u": u, "v": v} for k, (u, v) in sorted(pairs.items())]


def verify(rows):
    keys = []
    for row in rows:
        k, u, v = (row[x] for x in ("k", "u", "v"))
        assert u > 0 and v % 3 and reference(u) + reference(v) == k
        assert reference(u*u) + reference(2*u*v) + reference(v*v) == k
        gap = 1
        while gap <= max(v*v, 2*u*v):
            gap *= 3
        for shift in (gap, 3*gap):
            n = u*shift + v
            assert n % 3 and reference(n) == reference(n*n) == k
        keys.append(k)
    assert keys == sorted(set(keys))
    missing = ({17, 21, 24, 26} | set(range(28, 188))) - set(keys)
    if missing:
        raise ValueError(f"Missing required weights: {sorted(missing)}")


def probe_three(weights):
    """Search n=u*X^2+v*X+w at unfilled small weights, with X a large power of 3."""
    missing = set(range(9, 28)) - set(weights)
    groups = defaultdict(list)
    for w in range(1, 22000):
        if w % 3:
            size = weight(w)
            groups[size].append((size-weight(w*w), w))
    for group in groups.values():
        group.sort(reverse=True)
    found = {}
    checks = 0
    for u in (3788, 421, 1403, 148, 17468, 2, 1, 52082, 18940, 108215):
        size = weight(u)
        deficit = size - weight(u*u)
        for v in range(1, 8000):
            middle = weight(v)
            available = deficit + middle - weight(2*u*v)
            for k in sorted(missing - found.keys()):
                for dw, w in groups[k-size-middle]:
                    if dw+available < 2:
                        break
                    checks += 1
                    if weight(2*v*w) + weight(v*v+2*u*w) == dw+available:
                        found[k] = u, v, w
                        break
    print(f"Three-block candidates tested after pruning: {checks}; additional weights: {found}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT/"outputs/hls_q3_seeds.json")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--probe-three", action="store_true", help="Also test a bounded three-block search")
    args = parser.parse_args()
    if args.verify_only:
        rows = json.loads(args.output.read_text(encoding="utf-8"))["seeds"]
    else:
        rows = search()
    verify(rows)
    if not args.verify_only:
        args.output.write_text(json.dumps({"base": 3, "seeds": rows}, indent=2)+"\n",
                               encoding="utf-8")
    if args.probe_three:
        probe_three(row["k"] for row in rows)
    print(f"{len(rows)} certified weights; below 28: {[r['k'] for r in rows if r['k'] < 28]}")


if __name__ == "__main__":
    main()
