# How far apart should the observations be?

Consider a permutation. A cycle of length $d$ contributes all $d$ of its points to the fixed points of the $n$th iterate exactly when $d$ divides $n$. Subtracting the fixed-point counts of two permutations allows positive and negative contributions to cancel. This gives a concrete way to picture the observations in this problem.

## From periodicity to identification

Fix a positive integer $D$. A reading at position $n\ge 1$ returns the exact integer

$$
w(n)=\sum_{d\mid n}d\,b_d,\qquad b_d\in\mathbb Z,\qquad |w(n)|\le D.
$$

The coefficients stay fixed across readings. The bound applies to every value of the sequence. Byszewski, Graff and Ward [1, Proposition 2.7] give the divisor expansion that characterizes integer Dold sequences. Their Lemma 2.8, attributed to Babenko and Bogatyĭ, establishes that bounded Dold sequences are periodic and have only finitely many nonzero coefficients. Here the observer knows $D$ but receives neither a period nor a list of those coefficients.

There is a simple benchmark. If two sequences first differ at $d$, their coefficients agree at all smaller positive indices by successive subtraction. Their values at $d$ therefore differ by a nonzero multiple of $d$, of magnitude at most $2D$. Reading the first $2D$ positions always suffices. The constant sequence $-D$ and the sequence $-D+2D\,\mathbf 1_{2D\mid n}$ agree up to position $2D-1$, so that initial segment cannot be shortened.

What if the observer may skip positions? The simultaneous result gives a single set of positions for each $D$ that separates **every pair** in the class. As $D$ grows, the number of readings has exponent $2/3$ and the logarithm of the largest position has exponent $1/3$. Even choosing the next position in response to previous readings cannot improve the worst-case count exponent for deterministic exact identification.

The two costs matter together. A single integer can be divisible by many candidate cycle lengths, but its representation can be long. The second exponent measures the growth of that representation length. These results concern information obtained from exact observations. They give no running-time guarantee for obtaining a value at a distant index or decoding the answers.

## Connections to additive queries

Write $S(d)$ for the pairs $(p,j)$ with $p$ prime and $1\le j\le v_p(d)$, where $v_p(d)$ counts powers of $p$ in $d$. Then $d\mid n$ exactly when $S(d)\subseteq S(n)$. Each reading adds the weights $d\,b_d$ of the sets contained in the query.

Bshouty and Mazzawi [2, Theorem 3.1] give nonadaptive reconstruction bounds for weighted hypergraphs of constant rank. Here $S(2^k)$ alone has size $k$, which can grow with $D$. Query sets also have to contain all earlier levels of each prime they include. A level for prime $p$ costs $\log p$ in the logarithm of the index. These restrictions explain why a bound on the number of unrestricted subset queries would leave the horizon question unresolved.

Erginbas and coauthors [3, Assumption 1] study a sparse Möbius recovery setting in which no nonempty subset of nonzero coefficients sums to zero. Compare two permutations of six points, one with three 2-cycles and the other with two 3-cycles. The difference of their fixed-point counts is

$$
6\,\mathbf 1_{2\mid n}-6\,\mathbf 1_{3\mid n}.
$$

It is admissible at $D=6$. The two nonzero weights cancel at every multiple of six. Reading at index 2 or 3 distinguishes this sequence from zero, while reading at 6 misses the difference entirely. Such cancellations are part of the uniform identification requirement.

These comparisons locate the question in periodic-point theory and combinatorial reconstruction. They do not establish historical priority.

## References

1. Jakub Byszewski, Grzegorz Graff and Thomas Ward. [Dold sequences, periodic points, and dynamics](https://doi.org/10.1112/blms.12531). *Bulletin of the London Mathematical Society* **53** (2021), 1263–1298. [Open manuscript](https://arxiv.org/abs/2007.04031).
2. Nader H. Bshouty and Hanna Mazzawi. [Optimal Query Complexity for Reconstructing Hypergraphs](https://doi.org/10.4230/LIPIcs.STACS.2010.2496). *STACS 2010*, LIPIcs **5** (2010), 143–154.
3. Yigit Efe Erginbas, Justin Singh Kang, Elizabeth Polito and Kannan Ramchandran. [Adaptive Sparse Möbius Transforms for Learning Polynomials](https://arxiv.org/abs/2602.06246). Preprint, arXiv:2602.06246 (2026).
