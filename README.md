# One-way injections on Cantor space and the degrees of random reals

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0 · 21 December 2026

[Paper page](https://ghoulrabbit.github.io/one-way-injections/) · [Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Citation file](CITATION.cff) · [All preprints](https://ghoulrabbit.github.io/)

## Initial segment complexity at distinct Turing degrees

How close can initial segments be at strictly different Turing degrees?

For every computable nondecreasing unbounded h, two 2-randoms Y <T Z can satisfy Y ≤rK Z while K(Z↾n | Y↾n) is unbounded and o(h(n)). Either Y or Z can be any prescribed 2-random. Reversing the conditional comparison with a constant bound would imply a reverse Turing reduction. The question of a constant gap for ordinary, unconditional prefix-free complexities in Tianyuan Problem 1.4(2) remains open here.

## Simultaneous realization of orders

Which orders can be realized at once?

For each 2-random U, order h and computable S, Theorem 10.2 realizes all computable sets P by 2-randoms X_P with X_S = U. The Turing comparison is inclusion and joins are unions. Each of the rK, K and plain complexity comparisons means inclusion with finite difference. The two directions of conditional prefix complexity are o(h(n)) for every pair. A single computably enumerable K-trivial set C gives X_P ⊕ C ≡T U ⊕ C for every member, with one LR-degree and one jump.

## Distributive lattices in a truth-table degree

Can every countable distributive lattice occur in one truth-table degree?

Yes. Starting at any 2-random and any designated element, Theorem 10.4 gives 2-random representatives preserving full joins and meets simultaneously for conditional rK, prefix-free K and plain complexity. Computing n bits from any other member needs at most n + h(n) bits, with excess o(h(n)). We use Liu’s finite permutation and a selection argument at cuts. The pointwise lattice method goes back to Merkle and Stephan. Wang gave a related construction using a common random source.

## Injective one-way functions and random Turing ideals

Is there an injective one-way function on Cantor space? Can random columns generate every random Turing ideal?

In Levin’s setting of infinite sequences, the first answer is yes. For each computably enumerable A a partial computable bijection onto Cantor space preserves the normalized fair law. Positive inversion success with oracle W is equivalent to A ≤LR W, and almost sure success to A ≤T W. The halting set case attains the Barmpalias–Zhang upper bound. A second injection admits inversion by a K-trivial oracle yet defeats every computable randomized inverse. For the ideal question every conull class contains a chain of 2-randoms with one jump and one LR-degree whose ideal has no presentation by the columns of a Martin-Löf random real. The first version addresses Tianyuan Problems 1.1(2), 1.2, 1.3, 1.4(1) and 1.5.

[Tianyuan open problems](https://arxiv.org/pdf/2608.26628v2#page=2) · [Levin](https://arxiv.org/abs/2209.07497v15) · [Barmpalias and Zhang](https://arxiv.org/abs/2501.02604) · [Downey, Hirschfeldt and LaForte](https://doi.org/10.1016/j.jcss.2003.07.004) · [Nies](https://doi.org/10.1016/j.aim.2004.10.006) · [Liu](https://arxiv.org/abs/2609.11054v2) · [Merkle and Stephan](https://doi.org/10.1109/CCC.2007.17) · [Wang](https://arxiv.org/abs/2611.38265v1)

## 不同图灵度下随机实数的初段复杂度

图灵度严格不同的两个 2-随机实数，初段复杂度可以多接近？

给定任意可计算、非减、无界的 h，可让较低一侧的等长初段由较高一侧加常数位指示得到。反向所需的条件复杂度无界，却是 o(h(n))。还可事先指定任一端。天元问题 1.4(2) 另问普通前缀自由复杂度的数值差能否始终有常数界，这一步仍留待解决。

## 单射单向函数与随机图灵理想

实数上存在单射单向函数吗？随机实数生成的图灵理想能由一个随机实数的各列生成吗？

在无限二进制序列的可计算性定义下，第一问答有，第二问答否。新版还把任意可数并半格嵌入同一图灵跳跃、同一 LR 度的 2-随机实数的图灵度中。任给一个 2-随机实数，它所在的真值表度内还能用 2-随机代表同时实现任意可数分配格在三种初段复杂度下的并与交。

## Main results

- [Page 2 — Inversion oracles and ideal questions](paper.pdf#page=2)
- [Page 4 — Conditional advice and a strict Turing comparison](paper.pdf#page=4)
- [Page 19 — The cost of changing a rare letter](paper.pdf#page=19)
- [Page 24 — Predicting the missing letter](paper.pdf#page=24)
- [Page 27 — One common K-trivial supplement](paper.pdf#page=27)
- [Page 31 — An inverse computable from a low oracle](paper.pdf#page=31)
- [Page 33 — Exact orders of initial segment complexity](paper.pdf#page=33)
- [Page 36 — A lattice of 2-randoms](paper.pdf#page=36)
- [Page 37 — A criterion for finite differences](paper.pdf#page=37)
- [Page 38 — Scope of the formal checks](paper.pdf#page=38)

## Proofs and reproduction

Lean 4.19.0 rebuilt 18 local modules and audited 68 theorems. They verify the finite rearrangement, entropy and slope inequalities, prediction estimates, Kraft accounting, guarded prefix lists, marker permutations, and order and ideal arguments under their stated hypotheses. The infinite schedules, measure limits, randomness arguments and the main theorems on infinite sequences are proved in the text.

[Lean scope and instructions](lean/README.md) · [Schedule](lean/CarrierSchedule.lean) · [Guard](lean/CarrierGuard.lean) · [Entropy](lean/CarrierDensity.lean) · [Prediction](lean/CarrierPredict.lean) · [Marker lists](lean/MarkList.lean) · [Full lattice operations](lean/MarkLattice.lean) · [Finite differences](lean/MarkFibre.lean) · [Axiom report](lean/verification.txt)

Exact finite checks include 165,920 carrier cells, 474,640 cuts, 87,380 directed block inputs and 9,772 congruences on 370 finite join tables. The first edition’s separate verification program and its output are retained.

Compile the paper with XeLaTeX, Times New Roman and TeX Gyre Termes Math. Run the scripts at the repository root with Python 3.10 or later.

```sh
python -B verify.py
python -B checks/carrier.py
python -B checks/markers.py
```

[Carrier code](checks/carrier.py) · [Carrier counts](checks/carrier.json) · [Marker code](checks/markers.py) · [Marker counts](checks/markers.json) · [Original checks](verify.py) · [Original counts](verification.txt)

Astra, an AI assistant from OpenAI, developed the constructions and proofs, checked the sources, wrote the manuscript and programs and formalized the indicated parts in Lean. The model belonged to the GPT-6 family. This is a preprint.

PDF SHA-256 `9d135832c4565a5ac16c859ee4c1b9f2b841beb9dc84c81600dc99e827c8b71a`

## Citation and versions

Zirun Nie. One-way injections on Cantor space and the degrees of random reals. Preprint, version 2.0, 21 December 2026. https://github.com/GhoulRabbit/one-way-injections/tree/v2.0

- [v2.0, 21 December 2026](https://github.com/GhoulRabbit/one-way-injections/tree/v2.0) adds Sections 8–11 and their finite and formal checks.
- [Typeset v1, 18 December 2026](https://github.com/GhoulRabbit/one-way-injections/tree/f84ba4a73d901655ef7395483cc54df8c132bfc8) retains the common-layout revision.
- [v1.0, 12 December 2026](https://github.com/GhoulRabbit/one-way-injections/tree/1f1044eeef58e8073bba68f6720e148cc72d4813) is the original public preprint.

```bibtex
@misc{Nie2026Cantor,
  author = {Nie, Zirun},
  title = {One-way injections on Cantor space and the degrees of random reals},
  year = {2026},
  note = {Preprint, version 2.0, 21 December 2026},
  url = {https://github.com/GhoulRabbit/one-way-injections/tree/v2.0}
}
```
