"""Exact checks for When Does Touch Change the Decision to Replan?
Run with Python 3.9+ in normal mode. Uses the standard library only.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement as repeated, product

if not __debug__:
    raise SystemExit("Run without -O to retain assertions.")


def mean(x, w):
    return F(sum(a*b for a, b in zip(x, w)), sum(w))


def hinges(x, w, c):
    return mean([max(y-c, 0) for y in x], w)


def pava(y, w):
    blocks = []
    for a, b in zip(y, w):
        blocks.append((a*b, b, 1))
        while len(blocks) >= 2:
            s, t, u = blocks[-2]
            g, h, k = blocks[-1]
            if s*h <= g*t:
                break
            blocks[-2:] = [(s+g, t+h, u+k)]
    return [s/t for s, t, u in blocks for _ in range(u)]


def integrate(x, y):
    return sum((v-u)*(a+b)/2 for u, v, a, b in zip(x, x[1:], y, y[1:]))


def price_check(d, w, cuts, verbose=False):
    """cuts are the numbers of fine cells left of each possible cut."""
    assert cuts[0] == 0 and cuts[-1] == len(d)
    groups = list(zip(cuts, cuts[1:]))
    m = [mean(d[i:j], w[i:j]) for i, j in groups]
    weights = [sum(w[i:j]) for i, j in groups]
    q = pava(m, weights)
    mu = mean(d, w)
    fine_m = [a for a, (i, j) in zip(m, groups) for _ in range(j-i)]
    fine_q = [a for a, (i, j) in zip(q, groups) for _ in range(j-i)]
    levels = [d, fine_m, fine_q, [mu]*len(d)]
    knots = sorted(set(d+m+q+[mu, F(0)]))
    curves = []
    if verbose:
        print("Figure 2. Price, full, lookup, threshold (each above fixed)")
    for c in knots:
        f, a, h, b = [hinges(level, w, c) for level in levels]
        z = [t*(v-c)/sum(w) for t, v in zip(w, d)]
        suffixes = [sum(z[k:]) for k in cuts]
        assert f >= a >= h >= b and max(suffixes) == h
        assert suffixes[sum(v <= c for v in q)] == h
        losses = [min(sum(max(t, 0) for t in z[i:j]),
                      sum(max(-t, 0) for t in z[i:j])) for i, j in groups]
        assert sum(losses) == f-a
        margins = [sum(z[i:j]) for i, j in groups]
        assert a-h == min(sum(max(t, 0) for t in margins[:k]) +
                          sum(max(-t, 0) for t in margins[k:])
                          for k in range(len(cuts)))
        curves.append((f-a, a-h, h-b))
        if verbose:
            print(c, f-b, a-b, h-b)
            if c == 0:
                assert [f, a, h, b] == [F(i, 100) for i in (32, 24, 20, 12)]
    areas = []
    for u, v, y in zip(levels, levels[1:], zip(*curves)):
        area = integrate(knots, y)
        positive = integrate(knots[knots.index(0):], y[knots.index(0):])
        assert 2*area == mean([(a-b)**2 for a,b in zip(u,v)], w)
        assert 2*positive == mean([max(a, 0)**2-max(b, 0)**2 for a,b in zip(u,v)], w)
        areas.append((area, positive))
    return areas


def regret(x, k):
    return sum(max(a, 0) for a in x[:k])+sum(max(-a, 0) for a in x[k:])


def box_bounds(box, cuts):
    lo, hi = zip(*box)
    near = tuple(max(l, min(0, u)) for l, u in box)
    lower = [regret(lo[:k]+hi[k:], k) for k in cuts]
    upper = [regret(hi[:k]+lo[k:], k) for k in cuts]
    assert lower == [regret(near, k) for k in cuts]
    return lower, upper


def mixed_check(box, cuts, lower, upper):
    # Compare the derivative scan to direct enumeration on the vertex grid.
    uw = [(max(0, u), max(-l, 0)) for l, u in box]
    grid = sorted({F(0), F(1)} | {F(u, u+w) for u,w in uw if u*w > 0})
    value = sum(u for u,w in uw)
    drawn = []
    for left, right in zip(grid, grid[1:]):
        v = (left+right)/2
        slopes = [w if v*w >= (1-v)*u else -u for u,w in uw]
        cost, neg_k = min((sum(slopes[k:]), -k) for k in cuts)
        value += (right-left)*cost
        drawn.append((-neg_k, right-left))
    assert drawn == sorted(drawn, key=lambda pair: pair[0])
    prob = [sum(p for k,p in drawn if i >= k) for i in range(len(box))]
    assert min(lower) <= value <= min(upper)
    worst = max(sum((1-t)*max(a, 0)+t*max(-a, 0) for t,a in zip(prob,x))
                for x in product(*box))
    assert worst == value
    def score(ts):
        return sum(max((1-t)*u, t*w)
                   for t,i,j in zip(ts, cuts, cuts[1:]) for u,w in uw[i:j])
    assert value == min(score(ts) for ts in repeated(grid, len(cuts)-1))
    return value


def check_packet():
    # Enumerate every gate on missing, reported positive, reported negative.
    # The possible corrections are fixed before the gate sees its symbol.
    count = 0
    for d,r,b in product((1,2,3),(0,1,2),(0,1,2,3)):
        if d <= r:
            continue
        w = min(b,d)
        for eta, eps, c in product((F(0),F(1,2),F(1)),
                                   (F(0),F(1,5),F(1,2)),
                                   (F(0),F(1,10),F(3,5),F(1),F(2))):
            gaps = [F(0)]*3
            for v in (d,-d):
                gain = int(abs(v+w) <= r) - int(abs(v-w) <= r) - c
                gaps[0] += eta*gain/2
                correct = 1 if v > 0 else 2
                gaps[correct] += (1-eta)*(1-eps)*gain/2
                gaps[3-correct] += (1-eta)*eps*gain/2
            best = max(sum(g*t for g,t in zip(gaps,a))
                       for a in product((0,1), repeat=3))
            predicted = (1-eta)*max(0,1-2*eps-c)/2 if d <= r+b else F(0)
            assert best-max(0,sum(gaps)) == predicted
            count += 1
    print("PASS   packet and correction settings checked", count)


def check_all():
    k = [F(i, 10) for i in (2,7,8,4,1)]
    r = [F(i, 10) for i in (8,3,2,6,9)]
    d = [b-a for a,b in zip(k,r)]
    assert sum(k)/5 == F(44,100) and sum(r)/5 == F(56,100)
    cuts = [0,2,3,4,5]
    areas = price_check(d, [1]*5, cuts, True)
    assert areas == [(F(1,20),F(17,500)), (F(49,1500),F(1,500)),
                     (F(124,1875),F(38,625))]
    print("Areas (all prices, nonnegative prices)", areas)
    box = [((v-F(1,20))/5, (v+F(1,20))/5) for v in d]
    lo, hi = box_bounds(box, cuts)
    assert min(lo) == lo[2] == F(11,100) and min(hi) == hi[2] == F(13,100)
    assert mixed_check(box, cuts, lo, hi) == min(hi)
    print("Regret lower and upper bounds by cut", lo, hi)
    utility = [F(sum(d[t:]),5) for t in cuts]
    rates = [F(5-t,5) for t in cuts]
    budget = F(3,10)
    assert (rates[2]+rates[3])/2 == budget
    assert (utility[2]+utility[3])/2 == F(18,100)
    assert max(g for f,g in zip(rates,utility) if f <= budget) == F(16,100)
    assert max(g+F(1,5)*(budget-f) for f,g in zip(rates,utility)) == F(18,100)
    n = 0
    for size in range(1,6):
        for x in product([F(j,2) for j in range(-2,3)], repeat=size):
            price_check(list(x), [1+i%2 for i in range(size)], list(range(size+1)))
            n += 1
    assert n == 3905
    print("PASS   ordered tables checked", n)
    cuts = [0,2,3,4]
    n = 0
    for box in product(list(repeated([-1,0,1],2)), repeat=4):
        lo,hi = box_bounds(box, cuts)
        payoffs = [[regret(x,k) for k in cuts]
                   for x in product(*(range(l,u+1) for l,u in box))]
        assert [min(v) for v in zip(*payoffs)] == lo
        assert [max(v) for v in zip(*payoffs)] == hi
        mixed_check(box, cuts, lo, hi)
        n += 1
    assert n == 1296
    print("PASS   interval boxes checked, including robust mixtures", n)


if __name__ == "__main__":
    check_all()
    check_packet()
