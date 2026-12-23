#!/usr/bin/env python3
"""Writes the figures of the README as SVG files, beside this script.

    python3 figures/make.py

The figures carry their own dark background, so they read the same on a light and on a dark page.
Every number in them is taken from the README, from prototype/README.md or from check.log and kernels.log.
"""
import os
import random
import re
from xml.sax.saxutils import escape

HERE = os.path.dirname(os.path.abspath(__file__))

W = 880
BG, PANEL, EDGE = '#0f141c', '#171e2a', '#2c3648'
TEXT, MUTED, FAINT = '#efefef', '#a3abb8', '#5d687b'
BLUE, ORANGE, AQUA, YELLOW, VIOLET, RED = '#338ced', '#e76624', '#00a888', '#d28e05', '#9887ef', '#eb6263'
SANS = "-apple-system, BlinkMacSystemFont, 'Segoe UI', 'Noto Sans', Helvetica, Arial, sans-serif"
MONO = "ui-monospace, SFMono-Regular, 'SF Mono', Menlo, Consolas, 'Liberation Mono', monospace"

STYLE = f"""
text {{ font-family: {SANS}; }}
.mono {{ font-family: {MONO}; }}
.flow {{ fill: none; stroke-linecap: round; stroke-dasharray: 3 15; animation: flow 1.4s linear infinite; }}
.slow {{ animation-duration: 2.4s; }}
.tw1 {{ animation: twinkle 5s ease-in-out infinite; }}
.tw2 {{ animation: twinkle 7s ease-in-out -2s infinite; }}
.tw3 {{ animation: twinkle 9s ease-in-out -5s infinite; }}
@keyframes flow {{ from {{ stroke-dashoffset: 18; }} to {{ stroke-dashoffset: 0; }} }}
@keyframes twinkle {{ 0%, 100% {{ opacity: 0.25; }} 50% {{ opacity: 1; }} }}
@media (prefers-reduced-motion: reduce) {{ .flow, .tw1, .tw2, .tw3 {{ animation: none; }} }}
"""


def n(v):
    return f'{v:.1f}'.rstrip('0').rstrip('.')


def rich(s, size):
    """Text with _{subscripts} and ^{superscripts}, as tspans that every browser places alike."""
    out, back = [], 0
    for tok in re.split(r'(_\{[^}]*\}|\^\{[^}]*\})', s):
        if not tok:
            continue
        if tok[:2] in ('_{', '^{'):
            d = 0.26 * size if tok[0] == '_' else -0.40 * size
            out.append(f'<tspan dy="{n(d + back)}" font-size="{n(0.72 * size)}">{escape(tok[2:-1])}</tspan>')
            back = -d
        elif back:
            out.append(f'<tspan dy="{n(back)}">{escape(tok)}</tspan>')
            back = 0
        else:
            out.append(escape(tok))
    return ''.join(out)


def text(x, y, s, size=14, fill=TEXT, anchor='start', weight=400, mono=False, italic=False, spacing=None, cls=''):
    a = [f'x="{n(x)}" y="{n(y)}" font-size="{size}" fill="{fill}"']
    if anchor != 'start':
        a.append(f'text-anchor="{anchor}"')
    if weight != 400:
        a.append(f'font-weight="{weight}"')
    if italic:
        a.append('font-style="italic"')
    if spacing:
        a.append(f'letter-spacing="{spacing}"')
    c = ' '.join(k for k in ('mono' if mono else '', cls) if k)
    if c:
        a.append(f'class="{c}"')
    return f'<text {" ".join(a)}>{rich(s, size)}</text>'


def box(x, y, w, h, fill=PANEL, stroke=EDGE, rx=10, sw=1, extra=''):
    return (f'<rect x="{n(x)}" y="{n(y)}" width="{n(w)}" height="{n(h)}" rx="{rx}" fill="{fill}" '
            f'stroke="{stroke}" stroke-width="{sw}" {extra}/>')


def wire(points, r=7):
    """A path through the points with rounded corners."""
    d = [f'M{n(points[0][0])},{n(points[0][1])}']
    for i in range(1, len(points) - 1):
        (x0, y0), (x1, y1), (x2, y2) = points[i - 1], points[i], points[i + 1]
        a = min(r, (abs(x1 - x0) + abs(y1 - y0)) / 2)
        b = min(r, (abs(x2 - x1) + abs(y2 - y1)) / 2)
        ax = x1 - a * (1 if x1 > x0 else -1 if x1 < x0 else 0)
        ay = y1 - a * (1 if y1 > y0 else -1 if y1 < y0 else 0)
        bx = x1 + b * (1 if x2 > x1 else -1 if x2 < x1 else 0)
        by = y1 + b * (1 if y2 > y1 else -1 if y2 < y1 else 0)
        d.append(f'L{n(ax)},{n(ay)} Q{n(x1)},{n(y1)} {n(bx)},{n(by)}')
    d.append(f'L{n(points[-1][0])},{n(points[-1][1])}')
    return ' '.join(d)


def wired(points, color, slow=False):
    d = wire(points)
    return (f'<path d="{d}" fill="none" stroke="{FAINT}" stroke-width="1.6"/>'
            f'<path d="{d}" class="flow{" slow" if slow else ""}" stroke="{color}" stroke-width="2.4"/>')


class Gate:
    """A logic gate that points down: two inputs on top, the output at the bottom."""

    def __init__(self, kind, cx, cy, w=44):
        self.kind, self.cx, self.cy, self.w = kind, cx, cy, w
        self.top = cy - 0.4 * w
        self.left, self.right = (cx - w / 4, self.top), (cx + w / 4, self.top)
        self.out = (cx, cy + (0.5 if kind == 'AND' else 0.56) * w)
        if kind == 'XOR':
            self.left, self.right = (cx - w / 4, self.top - 3), (cx + w / 4, self.top - 3)

    def draw(self):
        cx, cy, w, t = self.cx, self.cy, self.w, self.top
        if self.kind == 'AND':
            color = ORANGE
            d = f'M{n(cx - w / 2)},{n(t)} H{n(cx + w / 2)} V{n(cy)} A{n(w / 2)},{n(w / 2)} 0 0 1 {n(cx - w / 2)},{n(cy)} Z'
            more = ''
        else:
            color = BLUE
            b = self.out[1]
            d = (f'M{n(cx - w / 2)},{n(t)} Q{n(cx)},{n(t + 0.2 * w)} {n(cx + w / 2)},{n(t)} '
                 f'C{n(cx + w / 2)},{n(cy + 0.16 * w)} {n(cx + w / 4)},{n(b - 0.16 * w)} {n(cx)},{n(b)} '
                 f'C{n(cx - w / 4)},{n(b - 0.16 * w)} {n(cx - w / 2)},{n(cy + 0.16 * w)} {n(cx - w / 2)},{n(t)} Z')
            more = (f'<path d="M{n(cx - w / 2)},{n(t - 0.14 * w)} Q{n(cx)},{n(t + 0.06 * w)} '
                    f'{n(cx + w / 2)},{n(t - 0.14 * w)}" fill="none" stroke="{color}" stroke-width="2" '
                    f'stroke-linecap="round"/>')
        return (f'<path d="{d}" fill="{color}" fill-opacity="0.2" stroke="{color}" stroke-width="2" '
                f'stroke-linejoin="round"/>{more}'
                + text(cx, cy + 0.14 * w, self.kind, size=round(0.24 * w), anchor='middle', weight=700))


def cell(x, y, size, bit, color=None, opacity=1.0):
    stroke = color or EDGE
    fill = color or PANEL
    return (f'<g opacity="{opacity}">'
            f'<rect x="{n(x)}" y="{n(y)}" width="{size}" height="{size}" rx="{n(size / 5)}" fill="{fill}" '
            f'fill-opacity="{0.22 if color else 1}" stroke="{stroke}" stroke-width="{1.8 if color else 1}"/>'
            + text(x + size / 2, y + size * 0.69, str(bit), size=round(size * 0.56), anchor='middle',
                   fill=TEXT if color else MUTED, mono=True, weight=600 if color else 400) + '</g>')


def circuit(xs, y0, rows, w, out_y):
    """Five wires from the points (xs[i], y0) through three XOR gates and an AND gate, down to out_y.

    rows = (y of the first row of gates, y of the second XOR, y of the last XOR).
    Returns the drawing and the x of the output."""
    i, j, k, l, m = xs
    g_and = Gate('AND', (l + m) / 2, rows[0], w)
    g1 = Gate('XOR', (i + j) / 2, rows[0], w)
    g2 = Gate('XOR', (k + g_and.cx) / 2, rows[1], w)
    g3 = Gate('XOR', (g1.cx + g2.cx) / 2, rows[2], w)

    def into(src, dst, color, level):
        return wired([src, (src[0], level), (dst[0], level), dst], color)

    a = y0 + (g1.top - y0) * 0.5
    b = g_and.out[1] + (g2.top - g_and.out[1]) * 0.45
    c = g2.out[1] + (g3.top - g2.out[1]) * 0.45
    parts = [
        into((i, y0), g1.left, BLUE, a), into((j, y0), g1.right, BLUE, a),
        into((l, y0), g_and.left, ORANGE, a), into((m, y0), g_and.right, ORANGE, a),
        into((k, y0), g2.left, BLUE, b), into(g_and.out, g2.right, ORANGE, b),
        into(g1.out, g3.left, BLUE, c), into(g2.out, g3.right, BLUE, c),
        wired([g3.out, (g3.cx, out_y)], YELLOW),
    ]
    parts += [g.draw() for g in (g_and, g1, g2, g3)]
    parts += [f'<circle cx="{n(x)}" cy="{n(y0)}" r="3" fill="{col}"/>'
              for x, col in zip(xs, (BLUE, BLUE, BLUE, ORANGE, ORANGE))]
    return ''.join(parts), g3.cx


def chip(x, y, label, color):
    w = 6.7 * len(label) + 36
    s = (box(x, y, w, 28, fill=PANEL, stroke=EDGE, rx=14)
         + f'<circle cx="{n(x + 15)}" cy="{n(y + 14)}" r="4" fill="{color}"/>'
         + text(x + 26, y + 18.5, label, size=12.5, fill=TEXT))
    return s, w


def arrow(x1, x2, y, color, slow=True):
    s = 1 if x2 > x1 else -1
    tip = x2 - s * 2
    return (f'<path d="M{n(x1)},{n(y)} H{n(tip - s * 8)}" stroke="{color}" stroke-width="2" fill="none"/>'
            f'<path d="M{n(x1)},{n(y)} H{n(tip - s * 8)}" class="flow{" slow" if slow else ""}" stroke="{TEXT}" '
            f'stroke-width="2.4"/>'
            f'<path d="M{n(tip)},{n(y)} l{-s * 11},-6 v12 Z" fill="{color}"/>')


def badge(x, y, k, color):
    return (f'<circle cx="{n(x)}" cy="{n(y)}" r="10" fill="{color}"/>'
            + text(x, y + 4.5, str(k), size=12.5, anchor='middle', weight=700, fill=BG))


def avatar(x, y, letter, name, color, note=None):
    s = (f'<circle cx="{n(x)}" cy="{n(y)}" r="20" fill="{color}" fill-opacity="0.2" stroke="{color}" stroke-width="2"/>'
         + text(x, y + 6, letter, size=17, anchor='middle', weight=700)
         + text(x, y + 42, name, size=15, anchor='middle', weight=600))
    if note:
        s += text(x, y + 60, note, size=12, anchor='middle', fill=MUTED)
    return s


def key_icon(x, y, color=YELLOW):
    return (f'<g fill="none" stroke="{color}" stroke-width="2.2" stroke-linecap="round">'
            f'<circle cx="{n(x)}" cy="{n(y)}" r="6"/><path d="M{n(x + 6)},{n(y)} h15 m-4,0 v5 m-5,-5 v4"/></g>')


def svg(h, title, desc, body, defs=''):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {h}" width="{W}" height="{h}" role="img" '
            f'aria-labelledby="t d">\n<title id="t">{escape(title)}</title>\n<desc id="d">{escape(desc)}</desc>\n'
            f'<style>{STYLE}</style>\n<defs>{defs}</defs>\n'
            f'<rect x="0.5" y="0.5" width="{W - 1}" height="{h - 1}" rx="14" fill="{BG}" stroke="{EDGE}"/>\n'
            + '\n'.join(body) + '\n</svg>\n')


# ---------------------------------------------------------------------------------------------------------------------

def banner():
    h = 264
    rnd = random.Random(5)
    defs = (f'<linearGradient id="fade" x1="0" x2="1"><stop offset="0.3" stop-color="#fff" stop-opacity="0"/>'
            f'<stop offset="0.75" stop-color="#fff" stop-opacity="1"/></linearGradient>'
            f'<mask id="m"><rect width="{W}" height="{h}" fill="url(#fade)"/></mask>'
            f'<clipPath id="c"><rect x="1" y="1" width="{W - 2}" height="{h - 2}" rx="13"/></clipPath>')
    bits = []
    for row in range(15):
        for col in range(48):
            x, y = 300 + col * 12.2, 18 + row * 17
            if 572 < x < 860 and y < 250:
                continue
            cls = rnd.choice(['', '', '', 'tw1', 'tw2', 'tw3'])
            bits.append(text(x, y, str(rnd.randint(0, 1)), size=11, fill=FAINT, mono=True, cls=cls))
    body = [f'<g clip-path="url(#c)"><g mask="url(#m)" opacity="0.55">{"".join(bits)}</g></g>']

    body.append(text(40, 50, 'PROVED IN LEAN 4 WITH MATHLIB', size=11.5, fill=MUTED, weight=600, spacing='1.4'))
    body.append(text(40, 92, "If Goldreich's function is hard to invert,", size=25, weight=650))
    body.append(text(40, 126, 'two strangers can agree on a secret bit.', size=25, weight=650))
    body.append(text(40, 166, 's_{i} ⊕ s_{j} ⊕ s_{k} ⊕ (s_{l} ∧ s_{m})', size=18, fill=MUTED, italic=True))
    body.append(text(292, 166, 'three XORs and an AND', size=13, fill=MUTED))
    x = 40
    for label, color in (('two messages', YELLOW), ('three kernels', AQUA), ('no extra axioms', VIOLET),
                         ('quantum eavesdroppers too', RED)):
        s, w = chip(x, 204, label, color)
        body.append(s)
        x += w + 10

    xs = [612 + 52 * i for i in range(5)]
    s_bits = [1, 0, 1, 1, 1]
    out = s_bits[0] ^ s_bits[1] ^ s_bits[2] ^ (s_bits[3] & s_bits[4])
    for cx, b, col in zip(xs, s_bits, (BLUE, BLUE, BLUE, ORANGE, ORANGE)):
        body.append(cell(cx - 12, 22, 24, b, col))
    drawing, ox = circuit(xs, 46, (88, 138, 188), 38, 222)
    body.append(drawing)
    body.append(cell(ox - 12, 222, 24, out, YELLOW))
    return svg(h, "If Goldreich's function is hard to invert, two strangers can agree on a secret bit",
               'Five bits of a secret string pass through three XOR gates and one AND gate and give one public bit. '
               'Key exchange in two messages, proved in Lean 4 with Mathlib, checked by three kernels, with no '
               'axioms beyond the standard three, also against quantum eavesdroppers.', body, defs)


def function():
    h = 462
    rnd = random.Random(11)
    body = []
    count, size, pitch, x0, y = 26, 24, 28, 76, 62
    chosen = {3: 'i', 7: 'j', 12: 'k', 17: 'l', 21: 'm'}
    s = [rnd.randint(0, 1) for _ in range(count)]
    s[17] = s[21] = 1
    body.append(text(40, 32, 'The secret string s of n bits', size=13.5, fill=MUTED))
    xs = []
    for idx in range(count):
        col = None
        if idx in chosen:
            col = ORANGE if chosen[idx] in 'lm' else BLUE
            xs.append(x0 + idx * pitch + size / 2)
            body.append(text(x0 + idx * pitch + size / 2, y - 8, f's_{{{chosen[idx]}}}', size=13, anchor='middle',
                             italic=True))
        fade = 1.0 if idx < count - 3 else (0.7, 0.45, 0.22)[idx - (count - 3)]
        body.append(cell(x0 + idx * pitch, y, size, s[idx], col, fade))
    body.append(text(x0 + count * pitch + 8, y + 16, '…', size=16, fill=FAINT))

    out_y = 394
    drawing, ox = circuit(xs, y + size, (182, 262, 336), 46, out_y)
    body.append(drawing)

    osize, opitch, ocount = 18, 21, 36
    hit = 14
    ox0 = ox - hit * opitch - osize / 2
    bit = s[3] ^ s[7] ^ s[12] ^ (s[17] & s[21])
    for idx in range(ocount):
        fade = 1.0 if idx < ocount - 3 else (0.7, 0.45, 0.22)[idx - (ocount - 3)]
        body.append(cell(ox0 + idx * opitch, out_y, osize, bit if idx == hit else rnd.randint(0, 1),
                         YELLOW if idx == hit else None, fade))
    body.append(text(ox0 + ocount * opitch + 6, out_y + 13, '…', size=16, fill=FAINT))
    body.append(text(40, out_y + 46, 'The n^{1.4} output bits. Each has its own five positions, which are public. '
                                     'The string s is not.', size=13.5, fill=MUTED))

    body.append(text(40, 318, 'one output bit', size=12.5, fill=MUTED))
    body.append(text(40, 344, 's_{i} ⊕ s_{j} ⊕ s_{k} ⊕ (s_{l} ∧ s_{m})', size=19, italic=True))

    lx, ly = 672, 286
    body.append(box(lx, ly, 168, 66))
    body.append(f'<rect x="{lx + 16}" y="{ly + 15}" width="14" height="14" rx="3" fill="{BLUE}"/>')
    body.append(text(lx + 40, ly + 27, 'three XOR gates', size=13))
    body.append(f'<rect x="{lx + 16}" y="{ly + 39}" width="14" height="14" rx="3" fill="{ORANGE}"/>')
    body.append(text(lx + 40, ly + 51, 'one AND gate', size=13))
    return svg(h, "Goldreich's function with three XORs and an AND gate",
               'A row of secret bits. Five of them are picked: three go into XOR gates, two into an AND gate, and '
               'the results are added. The outcome is one bit in a longer row of public output bits.', body)


def protocol():
    h = 520
    A, E, B = 150, 440, 730
    body = [avatar(A, 46, 'A', 'Alice', BLUE), avatar(E, 46, 'E', 'Eve', RED, 'listens to the line'),
            avatar(B, 46, 'B', 'Bob', AQUA)]
    for x in (A, B):
        body.append(f'<path d="M{x},104 V440" stroke="{EDGE}" stroke-width="1.5" stroke-dasharray="4 6"/>')
    body.append(f'<path d="M{E},118 V352" stroke="{RED}" stroke-width="1.5" stroke-dasharray="2 5" opacity="0.8"/>')

    def step(cx, y, lines, color, hgt=None):
        hgt = hgt or 22 + 22 * len(lines)
        s = box(cx - 112, y, 224, hgt) + f'<rect x="{cx - 112}" y="{y + 10}" width="3" height="{hgt - 20}" rx="1.5" fill="{color}"/>'
        for k, (t, mono) in enumerate(lines):
            s += text(cx - 96, y + 28 + 22 * k, t, size=13.5 if mono else 12.5, mono=mono,
                      fill=TEXT if mono else MUTED)
        return s

    body.append(step(A, 122, [('(pk, sk) ← Gen', True), ('draws a pair of keys', False)], BLUE))
    y1 = 218
    body.append(arrow(A, B, y1, BLUE))
    body.append(badge(A + 26, y1 - 18, 1, BLUE) + text(A + 44, y1 - 13, 'the public key pk', size=13.5))
    body.append(step(B, 238, [('b ← a coin toss', True), ('c ← Enc(pk, b)', True)], AQUA))
    y2 = 334
    body.append(arrow(B, A, y2, AQUA))
    body.append(badge(B - 152, y2 - 18, 2, AQUA) + text(B - 134, y2 - 13, 'the ciphertext c', size=13.5))
    for yy in (y1, y2):
        body.append(f'<circle cx="{E}" cy="{yy}" r="5.5" fill="{BG}" stroke="{RED}" stroke-width="2"/>')
    body.append(box(E - 76, 252, 152, 44, stroke=RED) + text(E, 279, 'reads pk and c', size=13.5, anchor='middle'))

    body.append(step(A, 366, [('key = Dec(sk, c)', True)], BLUE, 50) + key_icon(A + 76, 391))
    body.append(step(B, 366, [('key = b', True)], AQUA, 50) + key_icon(B + 76, 391))
    body.append(box(E - 138, 366, 276, 50, stroke=RED)
                + text(E, 388, 'cannot tell the key', size=13, anchor='middle')
                + text(E, 406, 'from a coin toss', size=13, anchor='middle'))

    body.append(f'<path d="M40,452 H{W - 40}" stroke="{EDGE}"/>')
    body.append(text(W / 2, 478, 'If the encryption scheme errs with probability δ and hides a bit up to advantage ε,',
                     size=13, anchor='middle', fill=MUTED))
    body.append(text(W / 2, 499, 'the two keys differ with probability at most δ, and Eve has advantage at most δ + ε.',
                     size=13, anchor='middle'))
    return svg(h, 'The key exchange in two messages',
               'Alice draws a pair of keys and sends the public key. Bob tosses a coin, encrypts the outcome under '
               'the public key and sends the ciphertext; the outcome is his key. Alice decrypts the ciphertext to '
               'get her key. Eve reads both messages and cannot tell the key from a coin toss.', body)


def proof():
    h = 318
    body = []
    cards = [
        (30, YELLOW, 'ASSUMPTION', ["Goldreich's function with", 'n^{1.4} outputs is hard', 'to invert']),
        (320, VIOLET, 'ENCRYPTION', ['Public-key encryption,', 'secure against chosen-', 'ciphertext attacks']),
        (610, AQUA, 'KEY EXCHANGE', ['Two parties agree on a', 'secret bit in two', 'messages']),
    ]
    for x, color, head, lines in cards:
        body.append(box(x, 34, 240, 128))
        body.append(f'<rect x="{x + 18}" y="{34}" width="44" height="4" rx="2" fill="{color}"/>')
        body.append(text(x + 18, 66, head, size=11.5, fill=MUTED, weight=600, spacing='1.3'))
        for k, line in enumerate(lines):
            body.append(text(x + 18, 94 + 22 * k, line, size=15.5, weight=500))
    for x in (281, 571):
        body.append(f'<path d="M{x},98 h20" stroke="{MUTED}" stroke-width="2"/>'
                    f'<path d="M{x + 28},98 l-10,-6 v12 Z" fill="{MUTED}"/>')

    def brace(x1, x2, y, lines, color):
        s = (f'<path d="M{x1},{y} v8 H{x2} v-8" fill="none" stroke="{color}" stroke-width="1.6" stroke-linejoin="round"/>'
             f'<path d="M{(x1 + x2) / 2},{y + 8} v8" stroke="{color}" stroke-width="1.6"/>')
        for k, (t, c) in enumerate(lines):
            s += text((x1 + x2) / 2, y + 36 + 19 * k, t, size=13, anchor='middle', fill=c)
        return s

    body.append(brace(150, 432, 176, [('note 000018 of crypto-notes', TEXT), ('about 100,000 lines of Lean', MUTED)],
                      VIOLET))
    body.append(brace(448, 730, 176, [('this folder', TEXT), ('the protocol and the proof that it is secure', MUTED)], AQUA))
    body.append(f'<path d="M40,258 H{W - 40}" stroke="{EDGE}"/>')
    body.append(text(W / 2, 288, 'The chain holds for Boolean circuits and for quantum circuits, '
                                 'at polynomial and at subexponential size.', size=13, anchor='middle', fill=MUTED))
    return svg(h, 'From the assumption to key exchange',
               'The assumption that the function with n to the 1.4 outputs is hard to invert gives public-key '
               'encryption, by note 000018 of crypto-notes, and encryption gives key exchange in two messages, '
               'by this folder.', body)


def stretch():
    h = 364
    L, R, T, Bm = 96, 832, 70, 292

    def X(v):
        return L + (v - 1.0) * (R - L)

    def Y(v):
        return Bm - v * (Bm - T)

    body = [text(40, 36, 'How long the known attacks take', size=15.5, weight=600),
            text(40, 56, 'time exp(n^{δ}), up to logarithmic factors in the exponent', size=12.5, fill=MUTED)]
    body.append(f'<rect x="{n(X(1.5))}" y="{T}" width="{n(R - X(1.5))}" height="{Bm - T}" fill="{RED}" fill-opacity="0.09"/>')
    for v, lab in ((0, 'polynomial'), (0.25, 'δ = 0.25'), (0.5, 'δ = 0.5'), (0.75, 'δ = 0.75'), (1, 'δ = 1')):
        body.append(f'<path d="M{L},{n(Y(v))} H{R}" stroke="{EDGE}" stroke-width="1"/>')
        body.append(text(L - 10, Y(v) + 4, lab, size=11.5, fill=MUTED, anchor='end'))
    for v in (1.0, 1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 2.0):
        body.append(f'<path d="M{n(X(v))},{Bm} v5" stroke="{FAINT}"/>')
        body.append(text(X(v), Bm + 21, f'n^{{{v:.1f}}}', size=12, fill=TEXT if v == 1.4 else MUTED, anchor='middle',
                         weight=700 if v == 1.4 else 400))
    body.append(text((L + R) / 2, Bm + 48, 'number of outputs', size=12.5, fill=MUTED, anchor='middle'))
    body.append(f'<path d="M{n(X(1.5))},{T} V{Bm}" stroke="{RED}" stroke-width="1.2" stroke-dasharray="4 5"/>')
    body.append(text(X(1.5) + 14, T + 24, 'attacks in polynomial time are known', size=13))
    body.append(text(X(1.5) + 14, T + 43, 'the assumption is likely false here', size=12.5, fill=MUTED))
    body.append(text(X(1.5) - 14, T + 24, 'only subexponential attacks are known', size=13, anchor='end'))
    body.append(f'<path d="M{n(X(1.0))},{n(Y(1))} L{n(X(1.5))},{n(Y(0))} H{n(X(2.0))}" fill="none" stroke="{BLUE}" '
                f'stroke-width="2.5" stroke-linejoin="round" stroke-linecap="round"/>')
    px, py = X(1.4), Y(0.2)
    body.append(f'<path d="M{n(px)},{n(py)} V{Bm}" stroke="{FAINT}" stroke-dasharray="2 4"/>')
    body.append(f'<circle cx="{n(px)}" cy="{n(py)}" r="6.5" fill="{BLUE}" stroke="{BG}" stroke-width="2"/>')
    body.append(text(px - 22, py + 16, 'n^{1.4} outputs, the case of the theorem', size=13, anchor='end', weight=600))
    body.append(text(px - 22, py + 35, 'about exp(n^{0.2})', size=13, anchor='end', fill=MUTED))
    return svg(h, 'How long the known attacks take, by the number of outputs',
               'With n to the sigma outputs the known attacks take time about exp(n to the 3 minus 2 sigma): '
               'exp(n to the 0.2) at n to the 1.4 outputs, and polynomial time from n to the 1.5 outputs on.', body)


def checks():
    h = 150
    tiles = [('3', 'kernels agree', 'Lean, con-leche, nanoda'),
             ('3', 'standard axioms', 'no other assumption'),
             ('12', 'theorems, 5 tests', 'of the conclusions'),
             ('1,190', 'modules compiled', 'none failed'),
             ('90,443', 'declarations exported', 'to con-leche and nanoda')]
    body = []
    tw, gap = 156, 10
    for k, (big, label, sub) in enumerate(tiles):
        x = 30 + k * (tw + gap)
        body.append(box(x, 24, tw, 102))
        body.append(text(x + 14, 68, big, size=30, weight=650))
        body.append(text(x + 14, 92, label, size=12.5, fill=TEXT))
        body.append(text(x + 14, 110, sub, size=11.5, fill=MUTED))
    return svg(h, 'The last check in numbers',
               'Three kernels accept the proofs. Three standard axioms. Twelve theorems and five tests. 1,190 modules '
               'compiled. 90,443 declarations exported for the two other kernels.', body)


def prototype():
    h = 520
    C, E, S = 150, 440, 730
    body = [avatar(C, 46, 'C', 'client', BLUE), avatar(E, 46, 'E', 'eavesdropper', RED, 'relays every byte unchanged'),
            avatar(S, 46, 'S', 'server', AQUA)]
    for x in (C, S):
        body.append(f'<path d="M{x},104 V416" stroke="{EDGE}" stroke-width="1.5" stroke-dasharray="4 6"/>')
    body.append(f'<path d="M{E},118 V416" stroke="{RED}" stroke-width="1.5" stroke-dasharray="2 5" opacity="0.8"/>')

    def message(y, k, frm, to, color, title, sub):
        s = arrow(frm, to, y, color)
        if frm < to:
            s += badge(frm + 26, y - 18, k, color) + text(frm + 44, y - 13, title, size=13.5)
            s += text(to - 20, y - 13, sub, size=12, fill=MUTED, anchor='end', mono=True)
        else:
            s += badge(frm - 26, y - 18, k, color) + text(frm - 44, y - 13, title, size=13.5, anchor='end')
            s += text(to + 20, y - 13, sub, size=12, fill=MUTED, mono=True)
        s += f'<circle cx="{E}" cy="{y}" r="5.5" fill="{BG}" stroke="{RED}" stroke-width="2"/>'
        return s

    def note(x, y, t, anchor):
        return text(x, y, t, size=12, fill=MUTED, anchor=anchor, italic=True)

    body.append(message(156, 1, C, S, BLUE, 'a public key', '4,460 bytes'))
    body.append(note(S - 14, 182, 'tosses 128 coins', 'end'))
    body.append(message(226, 2, S, C, AQUA, '128 ciphertexts and a confirmation', '7.3 MB'))
    body.append(note(C + 14, 252, 'decrypts 128 bits, checks the confirmation', 'start'))
    body.append(message(300, 3, C, S, BLUE, 'an encrypted record: the message', 'ChaCha20-Poly1305'))
    body.append(message(366, 4, S, C, AQUA, 'an encrypted record: the answer', 'ChaCha20-Poly1305'))

    body.append(box(40, 432, W - 80, 64, stroke=RED))
    body.append(f'<path d="M72,452 l14,25 h-28 Z" fill="none" stroke="{RED}" stroke-width="2" stroke-linejoin="round"/>'
                f'<path d="M72,461 v8" stroke="{RED}" stroke-width="2" stroke-linecap="round"/>'
                f'<circle cx="72" cy="473" r="1.3" fill="{RED}"/>')

    body.append(text(100, 459, 'Not secure.', size=14, weight=700)
                + text(186, 459, 'The eavesdropper finds the four planted outputs in the public key in under a second,',
                       size=13))
    body.append(text(100, 480, 'recovers the 128 bits and reads both records. The scheme of the theorems cannot be run.',
                     size=13, fill=MUTED))
    return svg(h, 'A session of the prototype',
               'The client sends a public key of 4,460 bytes. The server tosses 128 coins and answers with 128 '
               'ciphertexts and a confirmation, 7.3 MB in all. Each side then sends one encrypted record. The '
               'prototype is not secure: an eavesdropper that relays the session finds the four planted outputs in '
               'the public key in under a second and reads both records.', body)


if __name__ == '__main__':
    for name, make in (('banner', banner), ('function', function), ('protocol', protocol), ('proof', proof),
                       ('stretch', stretch), ('checks', checks), ('prototype', prototype)):
        with open(os.path.join(HERE, name + '.svg'), 'w', encoding='utf-8') as f:
            f.write(make())
        print('wrote', name + '.svg')
