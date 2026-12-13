"""Finite consistency tests for four rank-bound notes. Python 3.10+, stdlib only.

The tests use integer or rational arithmetic. The general inequalities are
argued in the notes and do not follow from passing these examples.
"""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod

N = 6
VERTICES = tuple(range(N))
EDGES = tuple(product(range(3), range(3, 6)))
M = len(EDGES)
INC = tuple(tuple(i for i, e in enumerate(EDGES) if v in e) for v in VERTICES)
DEG = max(map(len, INC))
FULL = (1 << N) - 1


def check(condition, case):
    if not condition:
        raise AssertionError(case)


def members(mask):
    return tuple(v for v in VERTICES if mask >> v & 1)


def edge_cut(mask):
    return sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in EDGES)


ALPHA = min(Fraction(edge_cut(b), b.bit_count()) for b in range(1, FULL) if b.bit_count() <= N // 2)


def partitions(mask):
    """Choose the block containing the smallest remaining vertex."""
    if not mask:
        yield ()
        return
    anchor = mask & -mask
    block = mask
    while block:
        if block & anchor and block.bit_count() <= N // 2:
            for rest in partitions(mask ^ block):
                yield (block,) + rest
        block = (block - 1) & mask


def decision_checks():
    # A vertex tuple excludes exactly seven local triples using seven 3-clauses.
    # Build actual satisfying assignment sets as bit vectors before intersecting.
    local = {}
    for v in VERTICES:
        for record in range(8):
            forbidden = [r for r in range(8) if r != record]
            allowed = 0
            for assignment in range(1 << M):
                word = sum(((assignment >> e) & 1) << j for j, e in enumerate(INC[v]))
                if all(any((word ^ r) >> i & 1 for i in range(3)) for r in forbidden):
                    allowed |= 1 << assignment
            local[v, record] = allowed
    sides = [[], []]
    for side, verts in enumerate((range(3), range(3, 6))):
        for x in range(1 << M):
            possible = (1 << (1 << M)) - 1
            for v in verts:
                record = sum(((x >> e) & 1) << j for j, e in enumerate(INC[v]))
                possible &= local[v, record]
            sides[side].append(possible)
    yes = 0
    for x, a in enumerate(sides[0]):
        for y, b in enumerate(sides[1]):
            direct = all(((x ^ y) >> e & 1) == 0 for e in range(M))
            check((a & b).bit_count() == int(direct), ("pin", x, y))
            yes += int(direct)
    check(yes == 1 << M, "diagonal size")
    print(f"Pin comparison vs 3-CNF solution sets: {1 << (2 * M):,} inputs, {yes} YES.")

    # Rows get one end of each edge. Delta(B) uses the signed degree after orientation.
    signs = []
    for mask in range(1 << M):
        a = [0] * N
        for i, (u, v) in enumerate(EDGES):
            sign = 1 if mask >> i & 1 else -1
            a[u] += sign
            a[v] -= sign
        signs.append(a)
    all_parts = list(partitions(FULL))
    # The central-mass and Cauchy inequalities are checked without floating point.
    for part in all_parts:
        denom = 1 << (2 * M)
        total = 0
        for a in signs:
            twice = sum(abs(sum(a[v] for v in members(b))) for b in part)
            check(twice % 2 == 0, ("odd", part, a))
            total += 1 << (M - twice // 2)
        check(
            total**24 * prod(1 + edge_cut(b) for b in part) <= denom**24,
            ("orientation bound", part),
        )
        s = max(b.bit_count() for b in part)
        check(Fraction(total, denom) ** (24 * s) * (1 + ALPHA * s) ** N <= 1, ("cut", part))
    print(f"K3,3: alpha={ALPHA}, {len(all_parts)} partitions x {len(signs)} orientations.")
    for d in range(257):
        p = sum(Fraction(comb(d, k), 1 << (d + abs(d - 2 * k))) for k in range(d + 1))
        check(p**12 * (1 + d) <= 1, ("binomial", d))
    print("Binomial moment estimate: d=0..256.")


def delta(groups, targets, subset):
    flow = [0] * (1 + max(groups))
    for v in members(subset):
        flow[groups[v]] += 1
        flow[targets[v]] -= 1
    return sum(abs(z) for z in flow) // 2


def sampling_checks():
    plans = [
        ((0, 0, 0, 1, 1, 1), (0,) * M),
        ((0, 1, 2, 2, 0, 1), tuple(i % 3 for i in range(M))),
        ((0, 1, 2, 0, 1, 2), tuple((i + 1) % 3 for i in range(M))),
        ((0, 1, 1, 2, 2, 2), tuple(2 if i % 2 else 1 for i in range(M))),
        (VERTICES, tuple((2 * i + 1) % N for i in range(M))),
    ]
    runs = 0
    for groups, plan in plans:
        s = max(groups.count(g) for g in set(groups))
        acc = 0
        times = 0
        for choices in product(*INC):
            targets = [plan[e] for e in choices]
            moves = sum(g != t for g, t in zip(groups, targets))
            subtotal = sum(delta(groups, targets, z) for z in range(1 << N))
            check(48 * s * subtotal**2 >= (moves * (1 << N)) ** 2, ("subset", choices))
            acc += subtotal
            times += 1 << N
        mean = Fraction(acc, times)
        check(192 * DEG**2 * s * mean**2 >= (ALPHA * N) ** 2, ("expander", groups))
        check(48 * DEG**2 * s**2 * mean**2 >= N**2, ("connected", groups))
        runs += times
    print(f"Occurrence and subset sampling: {len(plans)} plans, {runs:,} combinations.")


def add(a, b):
    return [
        (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
        for i in range(max(len(a), len(b)))
    ]


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def determinant(matrix, rows, cols):
    if not rows:
        return [1]
    out = [0]
    for i, c in enumerate(cols):
        term = mul(matrix[rows[0]][c], determinant(matrix, rows[1:], cols[:i] + cols[i + 1 :]))
        out = add(out, term if i % 2 == 0 else [-x for x in term])
    return out


def multiplicity(coeff, t):
    check(any(coeff), "zero determinant polynomial")
    order = 0
    while sum(a * t**i for i, a in enumerate(coeff)) == 0:
        # Synthetic division by T - t, coefficients low to high.
        reduced = [0] * (len(coeff) - 1)
        for i in range(len(coeff) - 1, 0, -1):
            reduced[i - 1] = coeff[i] + (t * reduced[i] if i < len(reduced) else 0)
        check(coeff[0] == -t * reduced[0], "synthetic division")
        coeff = reduced
        order += 1
    return order


def minor_checks():
    # Each vertex selected edge (i,i+3) for i=v mod 3. Both endpoints share a target.
    nodes = {
        1: ((0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 0, 0)),
        -1: ((0, 1, 2, 2, 0, 1), (1, 1, 0, 1, 1, 0)),
    }
    positive = sensitive = 0
    for h in (0, 1):

        def entry(i, j):
            def point(t):
                source, target = nodes[t]
                local = (source[j] == target[i]) * (2 + i + 3 * j + i * j + i**2 * j**2)
                return local + h * (i + 1) * (2 * j + 1)

            # (1-T^2)I + T(T+1)A_+ + T(T-1)A_-
            unit = int(i == j)
            return [unit, point(1) - point(-1), point(1) + point(-1) - unit]

        matrix = [[entry(i, j) for j in VERTICES] for i in VERTICES]
        for subset in range(1 << N):
            rows = members(subset)
            p = determinant(matrix, rows, rows)
            check(p[0] == 1 and len(p) <= 2 * len(rows) + 1, ("restore", h, subset))
            orders = []
            for t, (groups, target) in nodes.items():
                loss = delta(groups, target, subset)
                order = multiplicity(p, t)
                check(order >= max(0, loss - h), ("minor", h, subset, t))
                orders.append(order)
                positive += int(loss > h)
                sensitive += int(h and order < loss)
            check(sum(orders) <= 2 * len(rows), ("degree", h, subset))
    check(positive and sensitive, "checks must see the rank correction")
    print(
        f"128 determinant polynomials at two points: {positive} positive lower bounds, "
        f"{sensitive} counterexamples to omitting the rank correction."
    )


def coordinate_checks():
    cases = 0
    for u in range(1, 8):
        words = tuple(product((-1, 1), repeat=u))
        pairs = list(product(words, repeat=2))
        size = len(pairs)
        # Move mass toward adversarial pairs, preserving the L1 hypothesis.
        moved = max(i for i in range(size + 1) if 192 * u * i * i <= size * size)
        for k in {0, moved}:
            mod = sorted(pairs, key=lambda w: (1 if sum(w[0]) >= 0 else -1) * (w[0][0] - w[1][0]))
            mod = mod[: size - k] + [mod[0]] * k
            for i in range(u):
                diff = sum((1 if sum(a) >= 0 else -1) * (a[i] - b[i]) for a, b in mod)
                check(diff >= 0 and 12 * u * diff * diff >= size**2, ("coordinate", u, k, i))
                cases += 1
    print(f"Majority orientation: {cases} coordinate checks on uniform and perturbed labels.")


def sign_checks():
    # Cube, with eight variables x_v numbered 0..7 and auxiliary bits 8..10.
    vertices = range(8)
    edges = [(i, i ^ j) for i in vertices for j in (1, 2, 4) if i < (i ^ j)]
    check(
        len(edges) == 12 and all(sum(v in e for e in edges) == 3 for v in vertices),
        "cubic instance",
    )
    # Truth tables as exact bit sets over all 2048 assignments, including b,c0,d.
    one = (1 << (1 << 11)) - 1
    lit = [sum(1 << w for w in range(1 << 11) if (w >> k) & 1) for k in range(11)]
    fixed = one
    for a in range(1, 8):
        clause = 0
        for i in range(3):
            clause |= lit[8 + i] ^ (one if (a >> i) & 1 else 0)
        fixed &= clause
    check(fixed == (1 << 256) - 1, "three pins")
    for u, v in edges:
        fixed &= (one ^ lit[u]) | (one ^ lit[v]) | lit[8]
    result = []
    for z in range(256):
        answers = fixed
        for i in vertices:
            answers &= lit[i] | lit[8] | (lit[9] if (z >> i) & 1 else one ^ lit[9])
        direct = prod(1 - ((z >> u) & 1) * ((z >> v) & 1) for u, v in edges)
        check(bool(answers) == bool(direct), ("read-three", z))
        result.append(bool(answers))
    print(
        f"Cube 3-CNF: 256 sign inputs x 2048 assignments, {sum(result)} YES, "
        "all agree with the read-three product."
    )

    # Keep edges whose closed radius-two neighbourhood contains only one marked edge.
    around = [set(e) | {w for a, b in edges for v, w in ((a, b), (b, a)) if v in e} for e in edges]
    conflicts = [
        sum(1 << j for j, other in enumerate(edges) if j != i and nb.intersection(other))
        for i, nb in enumerate(around)
    ]
    matchings = set()
    for marks in range(1 << len(edges)):
        kept = tuple(
            e for i, e in enumerate(edges) if marks >> i & 1 and not (marks & conflicts[i])
        )
        endpoints = {v for e in kept for v in e}
        check(
            len(endpoints) == 2 * len(kept)
            and {e for e in edges if set(e) <= endpoints} == set(kept),
            ("induced", marks),
        )
        matchings.add(kept)
    check(max(map(len, matchings)) >= 2, "need a nontrivial induced matching")
    cases = 0
    for h in matchings:
        for directions in product((0, 1), repeat=len(h)):
            pairs = [(edge[s], edge[1 - s]) for edge, s in zip(h, directions)]
            for a, b in product(range(1 << len(h)), repeat=2):
                z = sum(
                    (((a >> i) & 1) << u) + ((1 - ((b >> i) & 1)) << v)
                    for i, (u, v) in enumerate(pairs)
                )
                check(result[z] == (a & ~b == 0), ("triangular", h, directions, a, b))
            cases += 1
    # The matching (0,1),(2,3) has the extra edge (0,2). Diagonal a=b=3 fails.
    check(not result[(1 << 0) | (1 << 2)], "non-induced negative control")
    print(
        f"Cube: 4096 edge markings, {len(matchings)} induced matchings, "
        f"{cases} triangular restrictions, non-induced control rejected."
    )


def overlap_checks():
    # m=2, d=3. First verify the template on all 64 masks and all 2^15 assignments.
    groups = ((0, 1, 2), (3, 4, 5))
    aux = 12
    one = (1 << (1 << 15)) - 1
    lit = [one // ((1 << (1 << i)) + 1) << (1 << i) for i in range(15)]
    fixed = one
    for a in range(1, 8):
        clause = 0
        for i in range(3):
            clause |= lit[aux + i] ^ (one if (a >> i) & 1 else 0)
        fixed &= clause
    check(fixed == (1 << (1 << aux)) - 1, "overlap template pins")
    for group in groups:
        for i in group:
            fixed &= (one ^ lit[i]) | lit[i + N] | lit[aux]
            if i != group[0]:
                fixed &= (one ^ lit[i + N - 1]) | lit[i + N] | lit[aux]
                fixed &= (one ^ lit[i + N - 1]) | (one ^ lit[i]) | lit[aux]
    accepted = []
    for z in range(1 << N):
        answers = fixed
        for i in VERTICES:
            answers &= lit[i] | lit[aux] | (lit[aux + 1] if z >> i & 1 else one ^ lit[aux + 1])
        direct = prod(
            1 - ((z >> u) & 1) * ((z >> v) & 1)
            for group in groups
            for u, v in combinations(group, 2)
        )
        check(bool(answers) == bool(direct), ("overlap template", z))
        accepted.append(bool(answers))
    check(sum(accepted) == 16, "YES count")
    print("Overlap template: 64 sign inputs x 32768 assignments, 16 YES, product agrees.")

    # Enumerate all possible interaction graphs on the six input bits.
    ids = {e: i for i, e in enumerate(combinations(VERTICES, 2))}

    def pos(x, y):
        return ids[tuple(sorted((x, y)))]

    draws = []
    for pairs in product(*(permutations(g, 2) for g in groups)):
        draws.append(tuple(pos(r[0], c[1]) for r in pairs for c in pairs))
        for a, b in product(range(4), repeat=2):
            z = sum(
                (((a >> i) & 1) << r) + ((1 - ((b >> i) & 1)) << c)
                for i, (r, c) in enumerate(pairs)
            )
            check(accepted[z] == (a & ~b == 0), ("overlap triangular", pairs, a, b))
    small = []
    for cross in range(16):
        perfect = int(cross & 9 == 9) + int(cross & 6 == 6)
        matching = 2 if perfect else int(bool(cross))
        cover = min(
            z.bit_count()
            for z in range(16)
            if all(
                (z >> (i // 2)) & 1 or (z >> (2 + i % 2)) & 1 for i in range(4) if (cross >> i) & 1
            )
        )
        check(matching == cover, ("cover", cross))
        small.append((1 << matching, 1 + cross.bit_count() + perfect))
    tight = 0
    clique = sum(1 << pos(u, v) for group in groups for u, v in combinations(group, 2))
    for mask in range(1 << len(ids)):
        rank_sum = count_sum = 0
        for e00, e01, e10, e11 in draws:
            cross = (
                ((mask >> e00) & 1)
                + ((mask >> e01) & 1) * 2
                + ((mask >> e10) & 1) * 4
                + ((mask >> e11) & 1) * 8
            )
            rank, count = small[cross]
            rank_sum += rank
            count_sum += count
        # 36*(1+lambda/2)^2 = (6 + number_of_edges)^2.
        upper = (6 + mask.bit_count()) ** 2
        check(rank_sum <= count_sum <= upper, ("matching expectation", mask))
        tight += int(rank_sum == upper)
        if mask == clique:
            check(rank_sum == upper == 4 * len(draws), "one-product equality case")
    print(
        f"Overlap bound: 32768 interaction graphs x {len(draws)} ordered samples, "
        f"{tight} equality cases for the matching-based bound, including two disjoint cliques."
    )


def example_checks():
    """Check the README example independently of the two-group template."""
    groups = [range(i, i + 3) for i in range(0, 9, 3)]
    pairs = [pair for group in groups for pair in combinations(group, 2)]
    check(2 * len(pairs) == 2 * 9, "average degree of the one-term example")
    accepted = 0
    for bits in product((0, 1), repeat=9):
        expect = all(sum(bits[i] for i in group) <= 1 for group in groups)
        value = prod(1 - bits[i] * bits[j] for i, j in pairs)
        check(value == int(expect), ("README example", bits))
        accepted += value
    check(accepted == 4**3, "nine-switch count")
    per_term = (1 + Fraction(1, 3 - 1)) ** 3
    check(2 * per_term < 2**3 <= 3 * per_term, "rounding the lower bound")
    print(f"README example: 512 inputs, {accepted} YES, one-term product agrees.")


if __name__ == "__main__":
    example_checks()
    decision_checks()
    sampling_checks()
    minor_checks()
    coordinate_checks()
    sign_checks()
    overlap_checks()
    print("PASS (finite checks only)")
