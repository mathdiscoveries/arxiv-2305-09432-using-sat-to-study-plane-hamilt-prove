"""Hermetic finite checks for the generalized twisted drawings paper.

Every number printed in the manuscript that comes from a computation is
emitted here. The script reads no manuscript file. It covers four blocks.

1. The twisted drawing T_5: consistent rotation systems and the surviving
   linear cuts at a pole vertex (Section 4, Table 2).
2. The five-point check of the cut laws behind the acyclic digraph
   (Section 5).
3. The six-vertex enumeration of normalized locally twisted tables
   (Section 8).
4. An exact polar drawing of K_n with linear radial edges, used for the
   figures and as a sanity instance of every main statement (Section 9).
"""

# Standard Library
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial

# First Party
from ouropen_emit import Emitter

FIVE = 5
SIX = FIVE + 1
GEO_MIN = 3
GEO_MAX = 8
HERO_N = 7


def edge(a, b):
    return (a, b) if a < b else (b, a)


def pair(a, b, c, d):
    return frozenset((edge(a, b), edge(c, d)))


def twisted(order):
    """Nested crossing table: on a < b < c < d (in `order`) ad crosses bc."""
    return {
        tuple(sorted((a, b, c, d))): pair(a, d, b, c)
        for a, b, c, d in combinations(order, 4)
    }


def after(order, v):
    i = order.index(v)
    return order[i + 1:] + order[:i]


# ---------------------------------------------------------------------------
# Block 1: rotations of T_5 and surviving cuts.


def t5_rotations(v, signs):
    """Rotations at v compatible with every four-set rim orientation."""
    total = sum(range(FIVE))
    for p in permutations(sorted(set(range(FIVE)) - {v})):
        for t in combinations(p, 3):
            a, b, c, d = sorted((v, *t))
            rim = (a, b, d, c)
            if signs[total - sum(rim)]:
                rim = rim[::-1]
            if after(after(rim, v), t[0]) != t[1:]:
                break
        else:
            yield p


def cut_rows():
    pattern = twisted(range(FIVE))
    rows = set()
    feasible = []
    rotation_lists = []
    for signs in product((0, 1), repeat=FIVE):
        orders = [list(t5_rotations(v, signs)) for v in range(FIVE)]
        if not all(orders):
            continue
        feasible.append(signs)
        rotation_lists.append(orders)
        for v, choices in enumerate(orders):
            for p in choices:
                word = ''
                for t in combinations(p, 3):
                    x = pattern[tuple(sorted((v, *t)))]
                    hits = [w for w in t if edge(v, w) in x]
                    assert len(hits) == 1, (v, t)
                    word += 'LMR'[t.index(hits[0])]
                if 'M' in word:
                    continue
                a, b, c, d = p
                x = pattern[tuple(sorted(p))]
                kind = 'N' if x == pair(a, d, b, c) else 'S'
                assert kind == 'N' or x == pair(a, b, c, d), (p, x)
                rows.add((v, ''.join(map(str, p)), word, kind))
    return feasible, rotation_lists, rows


def same_cyclic(p, q):
    """Equality of cyclic orders of the same elements."""
    k = q.index(p[0])
    return tuple(q[k:] + q[:k]) == tuple(p)


# ---------------------------------------------------------------------------
# Block 2: the cut laws on five ordered neighbors.


def cut_law_check(words):
    pairs = [(a, b) for a, b in combinations(range(FIVE), 2) if b - a >= 2]
    allowed = [twisted(p) for p in permutations(range(FIVE))]
    local = 0
    realized = 0
    bad_triangle = 0
    for bits in product('LR', repeat=len(pairs)):
        f = dict(zip(pairs, bits))
        pattern = {}
        for a, b, c, d in combinations(range(FIVE), 4):
            word = f[a, c] + 2 * f[a, d] + f[b, d]
            if word not in words:
                break
            if f[a, c] == f[b, d]:
                pattern[a, b, c, d] = pair(a, d, b, c)
            else:
                pattern[a, b, c, d] = pair(a, b, c, d)
        else:
            local += 1
            if pattern not in allowed:
                continue
            realized += 1
            if f[0, 2] == f[2, 4] != f[0, 4]:
                bad_triangle += 1
    return len(pairs), local, realized, bad_triangle


# ---------------------------------------------------------------------------
# Block 3: six-vertex tables.


def extensions(base, choices):
    if not choices:
        yield base
        return
    for block in choices[0]:
        if all(base.get(k, v) == v for k, v in block.items()):
            yield from extensions(base | block, choices[1:])


def six_witness(pattern, n):
    """A Hamiltonian cycle from 0 (up to reversal) plus three edges, plane."""
    edges = set(combinations(range(n), 2))
    crossing = list(pattern.values())

    def plane(chosen):
        return not any(x <= chosen for x in crossing)

    for tail in permutations(range(1, n)):
        if tail[0] > tail[-1]:
            continue
        order = (0, *tail)
        cycle = {edge(v, order[i - 1]) for i, v in enumerate(order)}
        if not plane(cycle):
            continue
        for extra in combinations(sorted(edges - cycle), n - 3):
            chosen = cycle.union(extra)
            if plane(chosen):
                return order, chosen
    return None


def six_tables():
    choices = []
    orderings = None
    for omit in range(FIVE):
        block = sorted(set(range(SIX)) - {omit})
        options = [twisted(p) for p in permutations(block) if p[0] < p[-1]]
        orderings = len(options)
        choices.append(options)
    seen = set()
    witnessed = 0
    for pattern in extensions(twisted(range(FIVE)), choices):
        assert set(pattern) == set(combinations(range(SIX), 4))
        key = frozenset(pattern.items())
        if key in seen:
            continue
        seen.add(key)
        if six_witness(pattern, SIX) is not None:
            witnessed += 1
    return orderings, len(seen), witnessed


# ---------------------------------------------------------------------------
# Block 4: an exact polar drawing with linear radial edges.


class LinearPolarDrawing:
    """Vertices at angles theta (in turns) and radii r, both increasing.

    Edge {i, j} with i < j is the radial graph that runs linearly in the
    lifted angle t from (theta_j, r_j) to (theta_i + 1, r_i). It crosses the
    ray at angle 0 once and meets every other ray at most once.
    """

    def __init__(self, n):
        self.n = n
        cube = n * n * n
        self.theta = [Fraction(2 * i + 1, 2 * n) + Fraction(i * i, 4 * cube)
                      for i in range(n)]
        self.r = [1 + i + Fraction(i * (i + 1), 3 * cube) for i in range(n)]
        self.edges = list(combinations(range(n), 2))

    def span(self, e):
        i, j = e
        return self.theta[j], self.theta[i] + 1

    def rad(self, e, t):
        i, j = e
        lo, hi = self.span(e)
        return self.r[j] + (self.r[i] - self.r[j]) * (t - lo) / (hi - lo)

    def meetings(self, e, f):
        """Common points of e and f as (angle mod 1, radius) pairs."""
        out = set()
        for shift in (-1, 0, 1):
            lo = max(self.span(e)[0], self.span(f)[0] + shift)
            hi = min(self.span(e)[1], self.span(f)[1] + shift)
            if lo > hi:
                continue
            d_lo = self.rad(e, lo) - self.rad(f, lo - shift)
            d_hi = self.rad(e, hi) - self.rad(f, hi - shift)
            if d_lo == d_hi:
                # Parallel pieces never meet; equal pieces of positive
                # length would overlap, which the drawing must avoid.
                assert d_lo != 0 or lo == hi, (e, f)
                if d_lo == 0:
                    out.add((lo % 1, self.rad(e, lo)))
                continue
            t = lo + (hi - lo) * d_lo / (d_lo - d_hi)
            if lo <= t <= hi:
                out.add((t % 1, self.rad(e, t)))
        return out

    def vertex_points(self, e):
        i, j = e
        return {(self.theta[i], self.r[i]), (self.theta[j], self.r[j])}

    def crossing_table(self):
        """Crossing pairs, after checking the simplicity axioms exactly."""
        crosses = set()
        points = {}
        for e, f in combinations(self.edges, 2):
            meet = self.meetings(e, f)
            shared = set(e) & set(f)
            if shared:
                common = self.vertex_points(e) & self.vertex_points(f)
                assert meet == common, (e, f, meet)
                continue
            assert len(meet) <= 1, (e, f)
            if meet:
                (pt,) = meet
                crosses.add(frozenset((e, f)))
                points.setdefault(pt, []).append((e, f))
        # No triple crossings: every crossing point carries one pair.
        assert all(len(v) == 1 for v in points.values())
        # Vertex avoidance on lifted arcs.
        for e in self.edges:
            lo, hi = self.span(e)
            for k in set(range(self.n)) - set(e):
                for shift in (0, 1):
                    t = self.theta[k] + shift
                    if lo <= t <= hi:
                        assert self.rad(e, t) != self.r[k]
        return crosses

    def free_ray(self, v, inward):
        """The radial segment from v toward O (inward) or Z meets no edge."""
        t0 = self.theta[v]
        for e in self.edges:
            if v in e:
                continue
            lo, hi = self.span(e)
            for t in (t0, t0 + 1):
                if lo <= t <= hi:
                    rho = self.rad(e, t)
                    if inward and rho < self.r[v]:
                        return False
                    if not inward and rho > self.r[v]:
                        return False
        return True


def is_plane(chosen, crosses):
    return not any(frozenset(p) in crosses for p in combinations(chosen, 2))


def max_plane(edges, crosses):
    """Maximum number of pairwise noncrossing edges (exact search)."""
    nbr = {e: {f for f in edges if frozenset((e, f)) in crosses}
           for e in edges}
    best = 0

    def grow(size, rest):
        nonlocal best
        if size + len(rest) <= best:
            return
        if not rest:
            best = size
            return
        e = max(rest, key=lambda x: len(nbr[x] & rest))
        if not nbr[e] & rest:
            best = max(best, size + len(rest))
            return
        grow(size + 1, rest - nbr[e] - {e})
        grow(size, rest - {e})

    grow(0, frozenset(edges))
    return best


def polygon_triangulations(cyc):
    """All diagonal sets triangulating the convex polygon with order cyc."""
    k = len(cyc)
    if k < 4:
        yield frozenset()
        return

    def tri(i, j):
        # triangulations of the sub-polygon cyc[i..j] (chord ij present)
        if j - i < 2:
            yield frozenset()
            return
        for m in range(i + 1, j):
            for left in tri(i, m):
                for right in tri(m, j):
                    extra = set()
                    if m - i > 1:
                        extra.add(edge(cyc[i], cyc[m]))
                    if j - m > 1:
                        extra.add(edge(cyc[m], cyc[j]))
                    yield left | right | frozenset(extra)

    yield from tri(0, k - 1)


def pole_vertex_check(n, crosses):
    """Every uncrossed edge at vertex 0 extends to a plane polygon
    triangulation with that edge on the cycle and vertex 0 of degree two."""
    crossed = {e for p in crosses for e in p}
    uncrossed = [w for w in range(1, n) if edge(0, w) not in crossed]
    ok = {w: False for w in uncrossed}
    for tail in permutations(range(1, n)):
        if tail[0] > tail[-1]:
            continue
        cyc = (0, *tail)
        sides = {edge(v, cyc[i - 1]) for i, v in enumerate(cyc)}
        if not is_plane(sides, crosses):
            continue
        for diag in polygon_triangulations(cyc):
            chosen = sides | diag
            if not is_plane(chosen, crosses):
                continue
            if sum(1 for e in chosen if 0 in e) != 2:
                continue
            for w in (cyc[1], cyc[-1]):
                if w in ok:
                    ok[w] = True
    return uncrossed, all(ok.values())


def box1_square_path_witness(n):
    """Check the cycle and chords in T_n."""
    E = {(i, i + k) for k in (1, 2) for i in range(n - k)}
    cyc = list(range(0, n, 2)) + list(range(1, n, 2))[::-1]
    pairs = zip(cyc, cyc[1:] + cyc[:1])
    sides = {tuple(sorted(p)) for p in pairs}
    nested = any(a < b < c < d
                 for (a, d), (b, c) in permutations(E, 2))
    return sides <= E and len(E) == 2 * n - 3 and not nested


def main():
    e = Emitter()

    # Block 1.
    feasible, rotation_lists, rows = cut_rows()
    e.emit('t5_four_sets', comb(FIVE, 4), note='four-sets of T_5')
    e.emit('t5_sign_vectors', 2**FIVE, note='rim orientation assignments')
    e.emit('t5_consistent', len(feasible), note='consistent assignments')
    e.check('t5_consistent_are_constant',
            sorted(feasible) == [(0,) * FIVE, (1,) * FIVE])
    # Each orientation leaves one cyclic order at each vertex, listed as
    # its four linear shifts.
    unique = all(
        len(x) == 4 and all(same_cyclic(list(x[0]), list(p)) for p in x)
        for orders in rotation_lists for x in orders)
    e.check('t5_rotation_unique_per_orientation', unique)
    rot = [orders[0] for orders in rotation_lists[0]]
    rev = [orders[0] for orders in rotation_lists[1]]
    e.check('t5_reversal_pair',
            all(same_cyclic(list(p), list(q)[::-1])
                for p, q in zip(rot, rev)))
    canon = []
    for v, p in enumerate(rot):
        q = list(p)
        k = q.index(min(q))
        canon.append(''.join(map(str, q[k:] + q[:k])))
    e.emit_table(
        't5_rotations',
        r',\quad '.join(r'\texttt{' + w + '}' for w in canon))
    e.emit('t5_cut_rows', len(rows), note='surviving linear cuts')
    candidates = sum(len(x) for orders in rotation_lists for x in orders)
    e.emit('t5_cut_candidates', candidates,
           note='cyclic shifts of both orientations at five vertices')
    centers = sorted({v for v, _, _, _ in rows})
    e.check('t5_no_cut_at_middle_label', 2 not in centers)
    e.emit('t5_cut_centers', len(centers), note='labels with a cut')
    for v, p, word, kind in sorted(rows):
        x, y, z, w = word
        valid = y == z and (x != w or x == y) and (kind == 'N') == (x == w)
        e.check(f'cut_row_{v}_{p}_{word}{kind}', valid)
    n_rows = sum(1 for r in rows if r[3] == 'N')
    e.emit('t5_cut_rows_n', n_rows, note='rows with crossing N')
    e.emit('t5_cut_rows_s', len(rows) - n_rows, note='rows with crossing S')
    body = []
    for v, p, word, kind in sorted(rows, key=lambda r: (r[0], r[1])):
        body.append(rf'{v} & \texttt{{{p}}} & \texttt{{{word}}} & {kind} \\')
    e.emit_table('t5_cut_table', '\n'.join(body))

    # Block 2.
    words = {word for _, _, word, _ in rows}
    e.emit('cut_words', len(words), note='distinct surviving words')
    n_pairs, local, realized, bad = cut_law_check(words)
    e.emit('law_pairs', n_pairs, note='nonconsecutive pairs among five')
    e.emit('law_assignments', 2**n_pairs, note='L/R assignments')
    e.emit('law_local', local, note='assignments allowed by the table')
    e.emit('law_realized', realized, note='assignments giving T_5')
    e.check('law_no_directed_triangle', bad == 0)

    # Block 3.
    orderings, tables, witnessed = six_tables()
    e.check('six_orderings', orderings == factorial(FIVE) // 2)
    e.emit('six_orderings', orderings, note='orderings up to reversal')
    e.emit('six_five_sets', comb(SIX, FIVE) - 1,
           note='five-sets besides the normalized one')
    e.emit('six_tables', tables, note='normalized six-vertex tables')
    e.emit('six_witnessed', witnessed, note='tables with a witness')
    e.check('six_all_witnessed', witnessed == tables)
    e.emit('six_cycles', factorial(SIX - 1) // 2,
           note='Hamiltonian cycles from 0 up to reversal')
    outside = comb(SIX, 2) - SIX
    e.emit('six_outside_edges', outside, note='edges off a 6-cycle')
    e.emit('six_extra_triples', comb(outside, SIX - 3),
           note='three-edge subsets of the outside edges')
    e.emit('six_target_edges', 2 * SIX - 3, note='2n-3 at n = 6')

    # Block 4.
    e.emit('geo_min', GEO_MIN, note='smallest order of the polar check')
    e.emit('geo_max', GEO_MAX, note='largest order of the polar check')
    geo_ok = True
    for n in range(GEO_MIN, GEO_MAX + 1):
        draw = LinearPolarDrawing(n)
        crosses = draw.crossing_table()
        pattern = twisted(range(n))
        want = set(pattern.values())
        geo_ok &= crosses == want
        geo_ok &= draw.free_ray(0, True) and draw.free_ray(n - 1, False)
        geo_ok &= max_plane(draw.edges, crosses) == 2 * n - 3
        geo_ok &= box1_square_path_witness(n)
        E = {(i, i + k) for k in (1, 2) for i in range(n - k)}
        geo_ok &= is_plane(E, crosses)
        if n <= HERO_N:
            uncrossed, extend_ok = pole_vertex_check(n, crosses)
            geo_ok &= 1 <= len(uncrossed) <= 2 and extend_ok
        if n == HERO_N:
            e.emit('hero_n', n, note='order of the K_7 example in Section 9, drawn in '
                   'panel (a) of the graphical abstract')
            e.emit('hero_edges', len(draw.edges), note='edges of K_7')
            e.emit('hero_crossings', len(crosses), note='crossings of T_7')
            e.emit('hero_plane', 2 * n - 3, note='2n-3 at n = 7')
    e.check('geo_polar_drawings', geo_ok)
    box1_ok = [n for n in range(GEO_MIN, 4 * GEO_MAX)
               if box1_square_path_witness(n)]
    e.check('box1_square_path_witness',
            box1_ok == list(range(GEO_MIN, 4 * GEO_MAX)))
    e.emit('box1_max_n', max(box1_ok), note='largest n tested by Box 1')
    e.save()


if __name__ == '__main__':
    main()
