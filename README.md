# Sharp observation exponents for bounded signed Dold sequences

How few entries determine an infinite sequence? If we skip entries to save readings, how far out must we look?

Suppose a known integer $D\ge 1$ bounds the absolute value of every entry. A reading at any positive integer $n$ returns the exact value

$$
w(n)=\sum_{d\mid n}d\,b_d,\qquad b_d\in\mathbb Z,\qquad |w(n)|\le D.
$$

The coefficients stay fixed. Their contributions can cancel. For example, at $D=6$ the sequence $6\mathbf 1_{2\mid n}-6\mathbf 1_{3\mid n}$ differs from zero at 2 and 3 but agrees with zero at every multiple of 6.

Reading the first $2D$ positions always works. If two sequences first differ at $d$, successive subtraction shows their earlier coefficients agree. Their values at $d$ then differ by a nonzero multiple of $d$ of magnitude at most $2D$. The results below show how much skipping positions saves.

## Three statements in Lean

[Challenge.lean](Challenge.lean) gives the definitions and statements in `DoldSampling`. [Solution.lean](Solution.lean) supplies the proofs.

**One set achieves both rates (`simultaneous`).** For each $D$ there is a finite set $A_D$ of positive indices, chosen before any answers arrive, on which agreement implies equality everywhere. For the **same sets**, as $D\to\infty$,

$$
|A_D|=D^{2/3+o(1)},\qquad \log H_D=D^{1/3+o(1)},\qquad H_D=\max A_D.
$$

Lean states the limits of $\log |A_D|/\log D$ and $\log\log H_D/\log D$. Logarithms are natural. The second exponent describes the number of digits needed to write the largest index. The index itself can be exponentially large.

A deterministic adaptive plan may stop early or choose its next positive index from earlier integer answers. Repetitions are allowed. Its budget $q$ bounds the number of readings on every input. It is exact if distinct sequences give distinct lists of replies. For each $\varepsilon>0$, the following hold for all sufficiently large $D$, uniformly over exact plans.

- **Count (`adaptive_count`).** Every such plan needs $q\ge D^{2/3-\varepsilon}$, even with unrestricted indices.
- **Horizon (`adaptive_horizon`).** Suppose $q\le D^{2/3+\varepsilon/2}$. Let $H$ be any positive integer bounding the indices used when every answer is $-D$. Then $\log H\ge D^{1/3-\varepsilon}$. This one branch is realized by taking $b_1=-D$ and all other coefficients zero.

The formalization also includes $D=0$, where only the zero sequence is possible. Every input has value zero at index zero, which cannot be queried. Lean takes the maximum of the empty set of naturals and the real logarithm of zero to be zero. These conventions leave the limits unchanged.

## Where the bounds come from

The [fixed construction](Observation/ShortDesign.lean) bounds the possible indices of differing coefficients, then splits them by prime factors. A cutoff above the cube root of that bound leaves at most two large prime factors, counting multiplicity. The proof combines tests on divisors formed from small primes with [additional tests](Observation/ShortStages.lean) for the remaining cases. [Minimizing](Observation/ShortSharp.lean) $\max\{|A|,(\log H)^2\}$ produces one family that works for every positive slack.

For the count, [many distinct bounded inputs](Observation/Lower.lean) arise from signs on products of primes. [Counting possible replies](Observation/Main.lean) gives the lower bound because a query has at most $2D+1$ outcomes. For the [horizon](Observation/Horizon.lean), compare the constant input $-D$ with $-D+d\mathbf 1_{d\mid n}$ for each $1\le d\le 2D$. The product of indices on the constant branch must be divisible by every such $d$. Each prime power in the factorization of $\binom{2D}{D}$ is at most $2D$, so $H^q\ge\binom{2D}{D}\ge 2^D$. The solution proves that encoding replies in a finite alphabet and padding early stops preserves the required distinctions and branch bound.

## Context and scope

[Byszewski, Graff and Ward](https://doi.org/10.1112/blms.12531), Proposition 2.7 and Lemma 2.8, give the classical divisor representation and bounded periodicity. The observer receives neither a period nor a support bound. [Bshouty and Mazzawi](https://doi.org/10.4230/LIPIcs.STACS.2010.2496), Theorem 3.1, treat additive queries on hypergraphs of constant rank. Encoding divisibility by sets of prime powers here gives growing rank and a cost for including large primes. [Erginbas et al.](https://arxiv.org/abs/2602.06246), Assumption 1, exclude cancellations like the example above. [CONTEXT.md](CONTEXT.md) explains the comparisons. Historical priority is unknown.

The source is Cassandra Gustafson's private preprint *Sharp Simultaneous Bounds for Observation Complexity and Query Horizon in Bounded Dold Sequences* (19 December 2026). The first two statements select parts of Theorem 1. The third gives the horizon consequence of Theorem 2. The three claims omit the full entropy result and the sharper bound on the sum over distinct indices with its series constant. They address exact identification only. Running time, efficient decoding, randomization and noisy observations remain outside their scope.

This repository ports the relevant Lean 4.19 supplement and presents the adaptive plans directly with positive indices and integer answers. [formalization.yaml](formalization.yaml) identifies the earlier private sources by commit. Readers without access cannot independently check those sources. All project proof modules needed to check these three statements are included here.

## Reproduce the checks

Use Linux with Git, elan, Bash, Python 3 and bubblewrap with working user namespaces. The project pins Lean and Mathlib 4.37.1. From the repository root run

```sh
bash scripts/verify-comparator.sh
```

The script first fetches the relevant Mathlib cache. For a build alone, run `lake build`.

The three deliberate `sorry` placeholders in the statement file are excluded from the proof counts. [Comparator](comparator.json) compares the three solution declarations against those statements and permits only `propext`, `Quot.sound` and `Classical.choice`.

## Authorship and review

Cassandra Gustafson directed the research in natural language and chose the questions to pursue. ChatGPT and Codex developed the mathematical arguments, generated the Lean proofs, searched the literature and wrote the exposition. Codex adapted the proofs and prepared this repository. No independent human mathematical verification or peer review is reported.

The repository uses the [Apache License 2.0](LICENSE). Cited works and dependencies retain their own licenses.
