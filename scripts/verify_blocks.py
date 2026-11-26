"""Reproduce the two finite tables in the proof of the separated-block classification."""

import argparse
from collections import Counter
from itertools import product
from math import comb


def digit_sum(n, b):
    total = 0
    while n:
        n, d = divmod(n, b)
        total += d
    return total


def bounds_pass(b, r, k, degree):
    return (comb(k, k//2) < b**r and
            b**(r*degree) + 1 <= r*(b-1)*(k*degree+1))


def polynomial_power(coefficients, k):
    row = [1]
    for _ in range(k):
        new = [0]*(len(row)+len(coefficients)-1)
        for i, x in enumerate(row):
            for j, y in enumerate(coefficients):
                new[i+j] += x*y
        row = new
    return row


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    triples = [(b,r,k) for b,r,k in product(range(2,33),range(2,11),range(2,16))
               if bounds_pass(b,r,k,1)]
    distribution = Counter(r for _,r,_ in triples)
    assert distribution == {2:59,3:7,4:2,5:1}
    found = []
    for b,r,k in triples:
        block = b**r
        for a,c in product(range(1,33), repeat=2):
            n = a*block+c
            if n > r*(b-1)*(k+1) or max(a,c)**k >= block:
                continue
            row = polynomial_power((c,a),k)
            if max(row) < block and digit_sum(n**k,b) >= n:
                found.append((b,r,k,a,c,digit_sum(n**k,b)))
    assert found == [(2,2,3,1,1,6),(6,2,7,1,1,38)]
    assert all(not bounds_pass(b,r,k,2) for b,r,k in triples)

    higher = {}
    for b,k,d in product(range(2,13),range(2,7),range(2,10)):
        if not bounds_pass(b,1,k,d):
            continue
        rows = []
        for coeff in product(range(b), repeat=d+1):
            if not coeff[-1] or sum(x>0 for x in coeff)<2:
                continue
            n = sum(x*b**j for j,x in enumerate(coeff))
            if n>(b-1)*(d*k+1) or max(polynomial_power(coeff,k))>=b:
                continue
            rows.append((n,digit_sum(n**k,b)))
        higher[(b,k,d)] = sorted(rows)
    assert higher == {(3,2,2):[(10,4)],(4,3,2):[(17,8),(20,8)],
                      (5,3,2):[(26,8)],(7,4,2):[(50,16)]}
    print(f"{len(triples)} candidate triples; width distribution {dict(sorted(distribution.items()))}")
    print("Separated binomial survivors:", found)
    print("Higher-degree candidate rows:", higher)


if __name__ == "__main__":
    main()
