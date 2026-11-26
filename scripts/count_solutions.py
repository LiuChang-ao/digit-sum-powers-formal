"""Exact finite enumeration of S(n**k) = n + k, using only integers."""

import argparse
import json
import sys
from pathlib import Path


def root_bound(k: int) -> int:
    """If n has d digits, 10**(d-1) <= n <= k*(9*d-1).

    The ratio 10**(d-1)/(9*d-1) increases with d >= 1, so after
    the first failed inequality no larger digit length is possible.
    """
    if k < 1:
        raise ValueError("k must be a positive integer")
    d = 1
    while 10 ** (d - 1) <= k * (9 * d - 1):
        d += 1
    return k * (9 * (d - 1) - 1)


def allowed_residues(k: int) -> list[int]:
    return [r for r in range(9) if (pow(r, k, 9) - r - k) % 9 == 0]


def digit_sum(value: int) -> int:
    digits = str(value).encode("ascii")
    return sum(digits) - 48 * len(digits)


def solve(k: int) -> dict:
    bound = root_bound(k)
    residues = allowed_residues(k)
    roots = []
    checked = 0
    nearest_gap = None
    for r in residues:
        for n in range(r or 9, bound + 1, 9):
            gap = digit_sum(n**k) - n - k
            checked += 1
            nearest_gap = min(nearest_gap, abs(gap)) if nearest_gap is not None else abs(gap)
            if gap == 0:
                roots.append(n)
    return {
        "k": k,
        "N": len(roots),
        "roots": sorted(roots),
        "certified_root_bound": bound,
        "allowed_residues_mod_9": residues,
        "candidates_checked": checked,
        "minimum_absolute_gap": nearest_gap,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, default=100, help="Enumerate every 1 <= k <= this value")
    parser.add_argument("--k", type=int, nargs="+", help="Instead enumerate only these exponents")
    parser.add_argument("--output", type=Path, help="Write exact roots and bounds as JSON")
    args = parser.parse_args()
    exponents = args.k if args.k else range(1, args.max_k + 1)
    if args.max_k < 1 or any(k < 1 for k in exponents):
        parser.error("Exponents must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    results = []
    for k in exponents:
        row = solve(k)
        results.append(row)
        print(f"k={k}: N={row['N']}; roots={row['roots']}", flush=True)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
