"""Exhaustive finite checks for the two auxiliary tracks. Python 3.10+."""

from collections import Counter, defaultdict
from itertools import product, combinations
import json


def g(q, x, y):
    if not x:
        return y, 0
    if y < x:
        return (x+1) % q, y+1
    return x, y


def inverse(q, v, w):
    if w == 0:
        return 0, v
    if v == 0:
        return q-1, w-1
    if w < v:
        return v-1, w-1
    return v, w


def test_blocks(m, report):
    q = 1 << m
    outputs = set()
    lists = defaultdict(set)
    for x, y in product(range(q), repeat=2):
        v, w = g(q, x, y)
        assert inverse(q, v, w) == (x, y)
        assert (w == 0) == (x == 0)
        outputs.add((v, w))
        word = (x << m) + y
        image = (v << m) + w
        for k in range(2*m+1):
            prefix = image >> (2*m-k)
            before = word >> (2*m-k)
            lists[k, prefix].add(before)
            if k <= m:
                assert before in (0, prefix, (prefix-1) % (1 << k))
            else:
                a = k-m
                d = 1 << (m-a)
                W = w // d
                assert before == v // d or (
                    x in (v, (v-1)%q) and y//d in (W, max(0, W-1)))
            report['partial_prefixes'] += 1
    assert len(outputs) == q*q
    assert max(map(len, lists.values())) <= 5
    assert all(len(t) <= 3 for (k, _), t in lists.items() if k <= m)
    report['block_inputs'] += q*q

def swap(x, y, mask):
    t = (x ^ y) & mask
    return x ^ t, y ^ t


def test_swaps(s, report):
    q = 1 << s
    for mask in range(q):
        choices = defaultdict(set)
        zeros = Counter()
        for x, y in product(range(q), repeat=2):
            v, w = swap(x, y, mask)
            assert swap(v, w, mask) == (x, y)
            assert v & mask == y & mask
            assert v & ~mask == x & ~mask
            if v & mask == 0:
                zeros[x] += 1
            for j in range(2*s+1):
                src = (q*x+y) >> j
                tgt = (q*v+w) >> j
                choices[j, src].add(tgt)
                report['swap_prefixes'] += 1
            report['swap_inputs'] += 1
        assert max(map(len, choices.values())) == (1 << mask.bit_count())
        assert all(zeros[x] == q >> mask.bit_count() for x in range(q))


def partitions(n, prefix=()):
    if len(prefix) == n:
        yield prefix
        return
    for a in range(max(prefix, default=-1)+2):
        yield from partitions(n, prefix+(a,))


def diagrams(n, report):
    elements = range(n)
    pairs = tuple(product(elements, repeat=2))
    edges = tuple(combinations(elements, 2))
    parts = tuple(partitions(n))
    for bits in range(1 << len(edges)):
        order = {(i, i) for i in elements}
        order.update(edge for k, edge in enumerate(edges) if bits & (1 << k))
        if any((i, j) in order and (j, k) in order and (i, k) not in order
               for i, j, k in combinations(elements, 3)):
            continue
        join = {}
        for x, y in pairs:
            above = [i for i in elements if (x, i) in order and (y, i) in order]
            if not above or any((above[0], i) not in order for i in above):
                break
            join[x, y] = above[0]
        if len(join) < n*n:
            continue
        report['ordered_join_tables'] += 1
        all_ideals = [{x for x in elements if (x, t) in order} for t in elements]
        for cls in parts:
            quotient = {(cls[x], cls[y], cls[join[x, y]]) for x, y in pairs}
            if len(quotient) != len(set(cls))**2:
                continue
            report['congruences'] += 1
            mandatory = set()
            for x, y in order:
                if cls[x] != cls[y]:
                    continue
                available = [I for I in all_ideals if x in I and y not in I]
                mandatory.update(frozenset(I) for I in available
                                 if all(not I < J for J in available))

            # The second coordinate stands for infinitely many identical copies.
            fin = [{k for k,I in enumerate(mandatory) if x not in I} for x in elements]
            inf = [{j for i,j,k in quotient if i == cls[x] and k != j} for x in elements]
            for x,y in pairs:
                z = join[x,y]
                assert fin[z] == fin[x] | fin[y]
                assert inf[z] == inf[x] | inf[y]
                assert ((x, y) in order) == (fin[x] <= fin[y] and inf[x] <= inf[y])
                assert (cls[x] == cls[y]) == (inf[x] == inf[y])
                report['diagram_pairs'] += 1
            for i in range(len(mandatory)):
                assert any((x,y) not in order and inf[x] <= inf[y]
                           and fin[x] - fin[y] == {i} for x,y in pairs)
                report['forced_positions'] += 1


if __name__ == '__main__':
    data = Counter()
    for m in range(1, 9):
        test_blocks(m, data)
    for s in range(1, 7):
        test_swaps(s, data)
    for n in range(1, 7):
        diagrams(n, data)
    print(json.dumps(dict(data),sort_keys=True))
