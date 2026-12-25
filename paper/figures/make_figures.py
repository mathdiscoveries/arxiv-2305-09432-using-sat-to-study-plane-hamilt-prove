"""Standalone figure script for the generalized twisted drawings paper.

Writes two PNG files next to this script.

- hero_graphic.png: the polar twisted drawing of K_7 with linear radial
  edges and a plane Hamiltonian subdrawing on 2n - 3 edges, the same edges
  as a polygon triangulation, and the exact maximum plane edge count.
- discovery_architecture.png: the proof architecture of the paper.
"""

# Standard Library
from fractions import Fraction
from itertools import combinations
import math
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch  # noqa: E402

HERE = Path(__file__).resolve().parent
DPI = 300
NAVY = '#1f3a5f'
ORANGE = '#d9822b'
GRAY = '#b8bec6'
TEAL = '#2a7f7a'
RED = '#a33b3b'
plt.rcParams.update({
    'font.size': 8,
    'font.family': 'DejaVu Sans',
    'axes.linewidth': 0.6,
})


class LinearPolarDrawing:
    """Same construction as compute.py, Block 4 (angles in turns)."""

    def __init__(self, n):
        self.n = n
        cube = n * n * n
        self.theta = [Fraction(2 * i + 1, 2 * n) + Fraction(i * i, 4 * cube)
                      for i in range(n)]
        self.r = [1 + i + Fraction(i * (i + 1), 3 * cube) for i in range(n)]

    def curve(self, i, j, steps=240):
        lo, hi = self.theta[j], self.theta[i] + 1
        out = []
        for s in range(steps + 1):
            t = float(lo) + (float(hi) - float(lo)) * s / steps
            rho = float(self.r[j]) + (float(self.r[i]) - float(self.r[j])) * (
                t - float(lo)) / (float(hi) - float(lo))
            out.append((rho * math.cos(2 * math.pi * t),
                        rho * math.sin(2 * math.pi * t)))
        return out

    def point(self, v):
        t, rho = float(self.theta[v]), float(self.r[v])
        return rho * math.cos(2 * math.pi * t), rho * math.sin(2 * math.pi * t)


def square_path(n):
    E = {(i, i + k) for k in (1, 2) for i in range(n - k)}
    cyc = list(range(0, n, 2)) + list(range(1, n, 2))[::-1]
    return E, cyc


def nested_crossings(n):
    return {frozenset(((a, d), (b, c)))
            for a, b, c, d in combinations(range(n), 4)}


def max_plane(n):
    edges = list(combinations(range(n), 2))
    crosses = nested_crossings(n)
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


def hero():
    n = 7
    draw = LinearPolarDrawing(n)
    E, cyc = square_path(n)
    sides = {tuple(sorted(p)) for p in zip(cyc, cyc[1:] + cyc[:1])}
    fig = plt.figure(figsize=(6.51, 1.60), dpi=DPI)
    ax1 = fig.add_axes([0.005, 0.01, 0.245, 0.86])
    ax2 = fig.add_axes([0.275, 0.01, 0.245, 0.86])
    ax3 = fig.add_axes([0.605, 0.25, 0.385, 0.66])

    # Panel (a): the drawing.
    for i, j in combinations(range(n), 2):
        pts = draw.curve(i, j)
        xs, ys = zip(*pts)
        if (i, j) in sides:
            ax1.plot(xs, ys, color=NAVY, lw=1.3, zorder=3)
        elif (i, j) in E:
            ax1.plot(xs, ys, color=ORANGE, lw=1.1, zorder=2)
        else:
            ax1.plot(xs, ys, color=GRAY, lw=0.4, zorder=1)
    rmax = float(draw.r[-1]) * 1.08
    ax1.plot([0, rmax], [0, 0], color=RED, lw=0.7, ls=(0, (2, 1.5)),
             zorder=0)
    ax1.text(rmax, 0.15, '$r$', color=RED, ha='left', va='bottom',
             fontsize=8)
    ax1.plot([0], [0], marker='o', ms=2.5, color=RED, zorder=4)
    ax1.text(-0.2, -0.25, '$O$', color=RED, fontsize=8, ha='right',
             va='top')
    offsets = [(-5, 3.5), (-4, 5), (-1.5, 5), (-5, 0), (-3, -5),
               (3.5, -5), (6, 0)]
    for v in range(n):
        x, y = draw.point(v)
        ax1.plot([x], [y], marker='o', ms=3.2, color='black', zorder=5)
        ax1.annotate(str(v), (x, y), xytext=offsets[v], fontsize=8,
                     textcoords='offset points', ha='center', va='center')
    ax1.set_aspect('equal')
    ax1.axis('off')
    ax1.set_title('(a) twisted $K_7$', fontsize=8, pad=1, loc='left')

    # Panel (b): polygon triangulation in cycle order.
    pos = {}
    for k, v in enumerate(cyc):
        ang = math.pi / 2 + 2 * math.pi * k / n
        pos[v] = (math.cos(ang), math.sin(ang))
    for i, j in E:
        (x1, y1), (x2, y2) = pos[i], pos[j]
        on_cycle = (i, j) in sides
        ax2.plot([x1, x2], [y1, y2], color=NAVY if on_cycle else ORANGE,
                 lw=1.3 if on_cycle else 1.1)
    for v, (x, y) in pos.items():
        ax2.plot([x], [y], marker='o', ms=3.2, color='black')
        ax2.text(x * 1.2, y * 1.2, str(v), ha='center', va='center',
                 fontsize=8)
    ax2.set_xlim(-1.35, 1.35)
    ax2.set_ylim(-1.35, 1.3)
    ax2.set_aspect('equal')
    ax2.axis('off')
    ax2.set_title('(b) polygon triangulation', fontsize=8, pad=1,
                  loc='left')

    # Panel (c): exact maximum plane edge counts.
    ns = list(range(3, 9))
    best = [max_plane(m) for m in ns]
    total = [m * (m - 1) // 2 for m in ns]
    ax3.bar(ns, total, color=GRAY, width=0.6, label='edges of $K_n$')
    ax3.bar(ns, best, color=NAVY, width=0.6,
            label='max plane (exact)')
    ax3.plot(ns, [2 * m - 3 for m in ns], color=ORANGE, lw=1.2,
             marker='o', ms=2.5, label='$2n-3$')
    ax3.set_xticks(ns)
    ax3.set_xlabel('$n$', fontsize=8, labelpad=1)
    ax3.tick_params(labelsize=8, length=2, pad=1)
    ax3.spines['top'].set_visible(False)
    ax3.spines['right'].set_visible(False)
    ax3.legend(fontsize=8, frameon=False, loc='upper left',
               handlelength=1.2, borderaxespad=0.1)
    ax3.set_title('(c) plane subdrawings of $T_n$', fontsize=8, pad=2,
                  loc='left')
    fig.savefig(HERE / 'hero_graphic.png', dpi=DPI)
    plt.close(fig)


def box(ax, x, y, w, h, text, color, dashed=False, fs=7):
    patch = FancyBboxPatch((x, y), w, h,
                           boxstyle='round,pad=0.002,rounding_size=0.012',
                           fc='white', ec=color, lw=1.1,
                           ls=(0, (3, 2)) if dashed else '-')
    ax.add_patch(patch)
    ax.text(x + w / 2, y + h / 2, text, ha='center', va='center',
            fontsize=fs, color='black')


def arrow(ax, p, q, color=NAVY):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle='-|>', mutation_scale=8,
                                 lw=0.9, color=color,
                                 shrinkA=1.3, shrinkB=1.3))


def architecture():
    fig = plt.figure(figsize=(7.0, 2.75), dpi=DPI)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(-0.008, 1.0)
    ax.set_ylim(0, 1)
    ax.axis('off')
    w, h = 0.175, 0.22
    top, mid, low = 0.73, 0.41, 0.07
    xs = [0.01, 0.21, 0.41, 0.61, 0.81]
    box(ax, xs[0], top, w, h,
        'Ray drawing to\npolar graphs and\npole access\n[Lean, W1]', NAVY)
    box(ax, xs[1], top, w, h,
        'Pole cells and\nseparation. One\ncrossing per 4-set\n'
        '[Lean, A2]', NAVY)
    box(ax, xs[2], top, w, h,
        '$T_5$ rotations up\nto reflection and\nthe surviving cuts\n[Lean, A1, A1b]', NAVY)
    box(ax, xs[3], top, w, h,
        'Acyclic cut graph.\nOne or two\nuncrossed spokes\n'
        '[Lean, A5, A3]', NAVY)
    box(ax, xs[4], top, w, h,
        'Theorem 2\nTriangulation by\nvertex insertion\n'
        '[Lean, C1]', NAVY)
    box(ax, xs[4], mid, w, h,
        'Theorem 3\nSharp bound of\n$2n-3$ plane edges\n[Lean, C2]',
        NAVY)
    box(ax, xs[0], mid, w, h,
        'Six-vertex tables\nand Hamiltonian\nwitnesses\n[Lean, A4]',
        NAVY)
    box(ax, xs[1], mid, w, h,
        'Theorem 4, $n=5,6$\nFive-locally twisted\ncrossing systems\n'
        '[Lean, C3a]', NAVY)
    box(ax, xs[2], low, w + 0.05, h,
        'For simple drawings:\nrotation equivalence and\nTheorem 1 of Aichholzer\n'
        'et al. (2025)', RED, dashed=True)
    box(ax, xs[4], low, w, h,
        'Corollary 5, $n\\geq 7$\nFive-locally twisted\ncrossing systems\n'
        '[C3b, conditional]', NAVY)
    box(ax, xs[2] + 0.05, mid, w + 0.075, h,
        'Independent checks in\ncompute.py of the finite\ntables and examples of\npolar drawings', TEAL, dashed=True)
    y_top = top + h / 2
    for a, b in zip(xs[:-1], xs[1:]):
        arrow(ax, (a + w, y_top), (b, y_top))
    arrow(ax, (xs[4] + w / 2, top), (xs[4] + w / 2, mid + h))
    arrow(ax, (xs[0] + w, mid + h / 2), (xs[1], mid + h / 2))
    arrow(ax, (xs[2] + w + 0.05, low + h / 2), (xs[4], low + h / 2), RED)
    arrow(ax, (xs[4] + w / 2, mid), (xs[4] + w / 2, low + h))
    fig.savefig(HERE / 'discovery_architecture.png', dpi=DPI)
    plt.close(fig)


def main():
    hero()
    architecture()


if __name__ == '__main__':
    main()
