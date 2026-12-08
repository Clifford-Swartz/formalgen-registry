"""Drawing helpers for the diagrams: a page in millimetres, text, lines, ports, readouts, and the verification mark."""
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle

INK, GREY = '#171717', '#929090'
GOLD, GOLD_DARK = '#F5BD19', '#B7860B'
LW = 0.7  # default line width, pt
PT = 25.4 / 72  # mm per point

plt.rcParams.update({'font.family': 'Arial', 'font.size': 6.5, 'mathtext.fontset': 'custom',
                     'mathtext.rm': 'Arial', 'mathtext.it': 'Arial:italic', 'mathtext.bf': 'Arial:bold',
                     'svg.fonttype': 'none', 'pdf.fonttype': 42})


def page(w, h):
    """A figure w by h millimetres whose single axes uses millimetre coordinates, origin top left."""
    fig = plt.figure(figsize=(w / 25.4, h / 25.4), facecolor='white')
    ax = fig.add_axes([0, 0, 1, 1]); ax.set_xlim(0, w); ax.set_ylim(h, 0); ax.axis('off')
    return fig, ax


def text(ax, x, y, s, size=6.5, color=INK, ha='center', va='center', **kw):
    return ax.text(x, y, s, fontsize=size, color=color, ha=ha, va=va, **kw)


def line(ax, pts, color=INK, lw=LW, ls='-', z=1, **kw):
    pts = np.array(pts, float)
    ax.plot(pts[:, 0], pts[:, 1], color=color, lw=lw, ls=ls, solid_capstyle='round', solid_joinstyle='round', zorder=z, **kw)


def port(ax, x, y, color=INK, r=0.55, fill='white'):
    ax.add_patch(Circle((x, y), r, fc=fill, ec=color, lw=LW, zorder=5))


def terminal(ax, x, y, r=1.0):
    """An observable readout: a gold disc at the end of a gold wire."""
    ax.add_patch(Circle((x, y), r, fc=GOLD, ec=GOLD_DARK, lw=LW, zorder=5))


def check(ax, x, y, r=1.6, status='ok'):
    """A verification mark: gold disc with a check, white disc with a cross, or a dashed open circle."""
    if status == 'ok':
        ax.add_patch(Circle((x, y), r, fc=GOLD, ec=GOLD_DARK, lw=LW, zorder=5))
        line(ax, [(x - 0.5*r, y + 0.02*r), (x - 0.12*r, y + 0.4*r), (x + 0.55*r, y - 0.42*r)], INK, 1.0, z=6)
    elif status == 'failed':
        ax.add_patch(Circle((x, y), r, fc='white', ec=INK, lw=LW, zorder=5))
        for s in (1, -1):
            line(ax, [(x - 0.42*r, y - 0.42*r*s), (x + 0.42*r, y + 0.42*r*s)], INK, 1.0, z=6)
    else:
        ax.add_patch(Circle((x, y), r, fc='white', ec=GREY, lw=LW, ls=(0, (2, 1.5)), zorder=5))


def mark(ax, x, y, s=6):
    """Draw the FormalGen mark as a commuting square with matching routes in gold."""
    c = 0.3 * s
    pts = [(x - c, y - c), (x + c, y - c), (x + c, y + c), (x - c, y + c)]
    for (a, b) in [(0, 1), (1, 2), (0, 3), (3, 2)]:
        line(ax, [pts[a], pts[b]], INK, 0.9, z=2)
    for p in pts:
        ax.add_patch(Circle(p, 0.08 * s, fc='white', ec=INK, lw=LW, zorder=3))
    ax.add_patch(Circle((x, y), 0.11 * s, fc=GOLD, ec=GOLD_DARK, lw=LW, zorder=3))
