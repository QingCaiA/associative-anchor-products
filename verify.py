"""Exhaust the theorem over F_3 using the actual partial product.

No packages, random choices, generated input or network access are used.
Run 'python verify.py' for the four original numerators, or add --all
for all nonsingular symmetric 3-by-3 numerator matrices over F_3.
"""

from argparse import ArgumentParser
from itertools import product

P = 3
V = list(product(range(P), repeat=3))
ZERO = (0, 0, 0)
I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
J = ((2, 0, 0), (0, 1, 0), (0, 0, 1))  # first cross component negated


def add(x, y):
    return tuple((a + b) % P for a, b in zip(x, y))


def scale(t, x):
    return tuple(t * a % P for a in x)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y)) % P


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return ((b*f - c*e) % P, (c*d - a*f) % P, (a*e - b*d) % P)


def apply(matrix, v):
    return tuple(dot(row, v) for row in matrix)


def symmetric_matrices():
    for a, b, c, d, e, f in product(range(P), repeat=6):
        matrix = ((a, b, c), (b, d, e), (c, e, f))
        if dot(matrix[0], cross(matrix[1], matrix[2])):
            yield matrix


def predicted(matrix):
    # The cross products of pairs of rows give the columns of adj(A).
    a, b, c = matrix
    columns = cross(b, c), cross(c, a), cross(a, b)
    return tuple(scale(-1, row) for row in zip(*columns))


def table_for(matrix, form):
    """Evaluate the original quotient. None means undefined."""
    table = {}
    for x, y in product(V, repeat=2):
        denominator = (1 + dot(x, apply(form, y))) % P
        numerator = add(add(x, y), apply(matrix, cross(x, y)))
        table[x, y] = (scale(pow(denominator, -1, P), numerator)
                       if denominator else None)
    return table


def test_all_triples(matrix, form):
    table = table_for(matrix, form)
    defined = 0
    for x, y, z in product(V, repeat=3):
        xy, yz = table[x, y], table[y, z]
        if xy is None or yz is None:
            continue
        left, right = table[xy, z], table[x, yz]
        if left is None or right is None:
            continue
        defined += 1
        if left != right:
            raise AssertionError((matrix, form, x, y, z, left, right))
    return defined


def passes_cancellation(matrix, x, row):
    """Check (x * -x) * z = x * (-x * z) directly for this row x^T D.

    Only x^T D is needed. The first arguments are x, -x and 0.
    When defined, x * -x is zero and the left side is z.
    """
    if (1 - dot(row, x)) % P == 0:
        return True  # left side undefined for all z

    def multiply(first, linear, y):
        denom = (1 + dot(linear, y)) % P
        if not denom:
            return None
        num = add(add(first, y), apply(matrix, cross(first, y)))
        return scale(pow(denom, -1, P), num)

    neg_x, neg_row = scale(-1, x), scale(-1, row)
    for z in V:
        inner = multiply(neg_x, neg_row, z)
        if inner is not None:
            right = multiply(x, row, inner)
            if right is not None and right != z:
                return False
    return True


def row_masks():
    """Bit i stands for the i-th of 27^3 matrices D, with no symmetry assumed."""
    # Testing one from {x,-x} would suffice to reject many matrices.
    # Use both signs, and order the basis vectors first for early exits.
    order = list(I) + [x for x in V if x != ZERO and x not in I]
    forms = list(product(V, repeat=3))
    nbytes = (len(forms) + 7) // 8
    masks = {}
    # For a fixed x, each D belongs to exactly one bucket indexed by x^T D.
    for x in order:
        buckets = {row: bytearray(nbytes) for row in V}
        for i, (r, s, t) in enumerate(forms):
            a, b, c = x
            row = tuple((a*u + b*v + c*w) % P for u, v, w in zip(r, s, t))
            buckets[row][i // 8] |= 1 << (i % 8)
        masks[x] = {r: int.from_bytes(buf, "little") for r, buf in buckets.items()}
    return forms, masks


def run(matrices):
    forms, masks = row_masks()
    tested = defined = 0
    for matrix in matrices:
        survivors = (1 << len(forms)) - 1
        for x, partition in masks.items():
            for row, bits in partition.items():
                if survivors & bits and not passes_cancellation(matrix, x, row):
                    survivors &= ~bits
        if survivors.bit_count() != 1:
            raise AssertionError((matrix, "survivor count", survivors.bit_count()))
        unique = forms[survivors.bit_length() - 1]
        if unique != predicted(matrix):
            raise AssertionError((matrix, unique, predicted(matrix)))
        defined += test_all_triples(matrix, unique)
        tested += 1
    print(f"PASS: {tested:,} numerators x {len(forms):,} denominators "
          f"= {tested*len(forms):,} pairs over F_3.")
    print("Exactly one denominator per numerator, D = -adj(A).")
    print(f"Survivors: {tested*len(V)**3:,} triples visited, "
          f"{defined:,} defined on both sides, 0 disagreements.")
    return tested


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true",
                        help="test every nonsingular symmetric A over F_3")
    args = parser.parse_args()
    if args.all:
        count = run(symmetric_matrices())
        if count != 468:
            raise AssertionError(count)
    else:
        run(tuple(scale(g, row) for row in base)
            for base in (I, J) for g in (1, 2))
