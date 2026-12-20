"""Exact finite carrier partitions. Requires Python 3.10 or later.

Use q=4 and k=3. These small examples omit the large gaps needed in
the infinite construction. No real-valued samples or floating point
comparisons enter the tests.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict, Counter
import json

Q, K = 4, 3
U = 2**K
ALPHA = F(1, U-1)
BETA = F(1, U)
A = 0


def forests(n, prefix=(), stack=(), opens=0):
    if len(prefix) == 2*n:
        yield prefix
    if opens < n:
        yield from forests(n, prefix+(opens,), stack+(opens,), opens+1)
    if stack:
        yield from forests(n, prefix+(-1-stack[-1],), stack[:-1], opens)


def choice(i):
    return 1+i%(Q-1)


def forward(t, u, b):
    assert 0 <= u < 1
    if t == A and u < ALPHA:
        return b, u/(1+ALPHA)
    if t == A:
        return A, (u-ALPHA)/(1-ALPHA)
    if t == b:
        return b, (u+ALPHA)/(1+ALPHA)
    return t, u

def setup(schedule):
    order = []
    stack = []
    for t in schedule:
        if t >= 0:
            stack.append(t)
        else:
            i = stack.pop()
            assert i == -1-t
            order.append((i, tuple(stack)))
    return order


def test(schedule, stats):
    order = setup(schedule)
    n = len(order)
    units = U**n
    intervals = defaultdict(list)
    yy = list(product(range(Q), repeat=n))
    for y in yy:
        for cell in range(units):
            x = list(y)
            lo, hi = F(cell), F(cell+1)
            volume = F(1)
            span = U
            for i, older in reversed(order):
                b = choice(i)
                if all(x[h] != A for h in older) and x[i] in (A, b):
                    start = cell // span * span
                    assert start <= lo < hi <= start + span
                    if x[i] == A:
                        factor = 1-ALPHA
                        jump = ALPHA

                    else:
                        factor = 1+ALPHA
                        assert hi <= start + span//U or lo >= start + span//U
                        if hi <= start + span//U:
                            x[i] = A
                            jump = F(0)
                        else:
                            jump = -ALPHA
                    offset = start*(1-factor) + span*jump
                    lo, hi = lo*factor+offset, hi*factor+offset
                    volume *= factor
                span *= U
            assert hi-lo == volume
            intervals[tuple(x)].append((lo, hi, y, cell))
            stats['cells'] += 1

    assert set(intervals) == set(yy)
    for z, blocks in intervals.items():
        prev = F(0)
        for lo, hi, y, cell in sorted(blocks):
            assert lo == prev and hi > lo
            prev = hi
            # A direct pass at the left endpoint and an interior point.
            for x0 in (lo, (lo+hi)/2):
                u, z1 = x0/units, list(z)
                scale = 1

                for i, older in order:
                    if all(z1[h] != A for h in older):
                        a = (scale*u)//1
                        z1[i], r = forward(z1[i], scale*u-a, choice(i))
                        u = (a+r)/scale
                    scale *= U
                assert tuple(z1) == y and cell <= u*units < cell+1
                stats['direct'] += 1
                if x0 == lo:
                    assert u*units == cell
        assert prev == units
        stats['input_partitions'] += 1
    stats['forests'] += 1


def ambiguity(schedule, stats):
    """Check both list sizes apart from arithmetic rounding."""
    n = len(schedule)//2
    order = setup(schedule)
    data = list(product(range(Q), repeat=n))
    status = [dict() for _ in schedule]
    ancestors = dict(order)
    for y in data:
        for marks in product((0, 1), repeat=n):
            z = list(y)
            for i in range(n):
                if y[i] == choice(i) and marks[i] and all(
                        z[h] != A for h in ancestors[i]):
                    z[i] = A
            z = tuple(z)
            pending = []
            opened = 0
            observed = []
            for k, event in enumerate(schedule):
                if event >= 0:
                    pending.append(event)
                    opened += 1
                else:
                    i = pending.pop()
                    observed.append(marks[i])
                changes = [i for i in pending if z[i] != y[i]]
                assert len(changes) <= 1
                if changes:
                    assert next(i for i in pending if z[i] == A) == changes[0]
                key = (tuple(y[:opened]), tuple(observed))
                v = status[k].setdefault(key, set())
                v.add(z[:opened])
                assert len(v) <= 1+len(pending)
                stats['cuts'] += 1
    # A nested stack ending in all targeted letters really has n+1 candidates.
    if schedule[:n] == tuple(range(n)):
        targets = tuple(choice(i) for i in range(n))
        assert len(status[n-1][(targets, ())]) == n+1
        stats['sharp_stacks'] += 1


if __name__ == '__main__':
    data = Counter()
    for m in range(1, 5):
        for forest in forests(m):
            if m <= 3:
                test(forest, data)
            ambiguity(forest, data)
    print(json.dumps(dict(data), sort_keys=True))
