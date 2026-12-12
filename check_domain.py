"""Optional variant: every input AND result must satisfy 1 + g(u,u) != 0.

Used only for the last section of the note. This is a different domain
from the vector products in the two problems.
"""

from itertools import product
from verify import I, J, P, V, add, apply, cross, dot, scale


def counts(base, gamma, delta):
    def metric(x, y):
        signs = (1, 1, 1) if base == I else (1, -1, -1)
        return dot(x, tuple(s * t for s, t in zip(signs, y)))

    chart = {x for x in V if (1 + metric(x, x)) % P}

    def star(x, y):
        denom = (1 + delta * metric(x, y)) % P
        if denom == 0:
            return None
        num = add(add(x, y), scale(gamma, apply(base, cross(x, y))))
        value = scale(pow(denom, -1, P), num)
        return value if value in chart else None

    table = {(x, y): star(x, y) for x, y in product(chart, repeat=2)}
    valid = failures = 0
    for x, y, z in product(chart, repeat=3):
        xy, yz = table[x, y], table[y, z]
        if xy is None or yz is None:
            continue
        left, right = table[xy, z], table[x, yz]
        if left is not None and right is not None:
            valid += 1
            failures += left != right
    return len(chart), valid, failures


if __name__ == "__main__":
    print("metric     gamma  delta  size  comparable  failures")
    for base, gamma, delta in product((I, J), (1, 2), range(P)):
        name = "Euclidean" if base == I else "Minkowski"
        n, valid, bad = counts(base, gamma, delta)
        print(f"{name} {gamma:6d} {delta:6d} {n:5d} {valid:11d} {bad:9d}")
        if not valid or (bad == 0) != (delta in (1, 2)):
            raise AssertionError((base, gamma, delta, valid, bad))
