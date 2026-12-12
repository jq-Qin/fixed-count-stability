# Fixed occurrence counts in multiset words

Lean 4 formalization of results on Problem 6.3 in Chen, Fang and Kitaev,
[Stable patterns on permutations of multisets](https://arxiv.org/abs/2602.13566v2).
The pattern has distinct letters. The project is maintained by Jiaqian Qin.

## Manuscript

**[Stability at fixed occurrence counts in multiset permutations](paper/FixedCounts.pdf)**
is a ten-page working manuscript for review.
[LaTeX source](paper/FixedCounts.tex) · [Lean-only snapshot](https://github.com/jq-Qin/fixed-count-stability/tree/2cf9b302e1549ba66c680ccd2c9ebc98285c1e7c) · [Finite checks](checks/)

Theorem 1.1 gives the consecutive classification for one prescribed count,
including avoidance, and for any nonzero finitely supported rational weight.
Theorem 1.2 treats positive classical counts. Its minimum-length formula requires
exactly as many distinct letters as the pattern length and at most two
letters of multiplicity greater than one. Section 7 identifies the
parts checked by Lean. The manuscript has no author byline pending review.

## What the kernel checks

The principal theorem is
[`FixedCounts.Classical.classical_instability`](FixedCounts/Instability.lean).
For **every** list of distinct natural numbers of length at least three and
every positive target count, it produces a bag on the pattern alphabet
and a permutation of letter names fixing the complement for which the two
counts differ. Here a bag represents content and permutations of a bag are
deduplicated before counting. A match on the pattern's own alphabet must
use every distinct letter, so a classical match there is literally the pattern
as a subsequence. A witness on this alphabet also disproves stability when
larger alphabets are permitted.

The proof removes a fresh initial letter by partitioning words by their first
letter. It reduces the problem to 012 by a bijective renaming. For targets
other than 1, 2, 4, 6 and 12, a near-product construction distinguishes
adjacent and separated repeated letters. A duplicate-free enumeration
proved equivalent to the permutation count resolves the five remaining
targets via kernel reduction. The reduction works for arbitrarily long
patterns and arbitrarily large positive target counts.

| File | Additional checked content |
| --- | --- |
| [Classical](FixedCounts/Classical.lean) | Subsequence count, distinct arrangements, first-letter decomposition, symmetry descent, renaming |
| [Enumeration](FixedCounts/Enumeration.lean) | Soundness and uniqueness of the enumerator, five positive exceptions |
| [Transfer](FixedCounts/Transfer.lean) | Coefficientwise reciprocal, denominator clearing and common-root implication in commutative rings, including finite weights |
| [Clusters](FixedCounts/Clusters.lean) | Signed sums over connected subsets of actual starts under stated spacing conditions, the extension length and the short-tie argument |
| [Example132](FixedCounts/Example132.lean) | The exact counts 2 and 0 for three consecutive occurrences of 132 after swapping two multiplicities |

## Scope

This is a **partial formalization**. The general consecutive-pattern classification
is a mathematical argument with separately checked components. In particular,
the specialization from the word enumerator to the rings and homomorphisms in
`Transfer`, the existence of the formal root, and the full construction of
the obstructing clusters have not been connected in Lean. The length-one
and length-two positive results, the general witness length bound and the
sharp restricted minimum are outside this build. No claim is made to settle
general classical avoidance. The chain criterion for full stability and
the example 12435 are prior work of [Alex Chengyu Li](https://doi.org/10.5281/zenodo.22568329).

## Reproduce

Use Lean 4.36.0 and Lake with the pinned Mathlib revision in the manifest.
From the repository root, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the dependencies of the main declarations.
The checked declarations use at most `propext`, `Classical.choice` and
`Quot.sound`. The small cases use `decide +kernel`. There are no project
axioms, admitted proofs, or native decision oracles in the sources.
The initial local build used preinstalled dependency checkouts matching
the pinned revisions, with Lake package path overrides.

### Manuscript and finite tests

From the repository root, compile the self-contained AMS article with
Tectonic and run the independent Python 3.9+ checks with the standard library.

```sh
tectonic -X compile paper/FixedCounts.tex
python checks/verify_classical.py
python checks/verify_consecutive.py
python checks/verify_weighted.py
```

The scripts compare exact integer counts, overlap orders and signed
markings, and numerical evaluations of word generating functions.
The last script tests occurrence counts 0 to 12 through word length 72.
The finite checks supplement the proofs and cannot establish universal symmetry.

## Provenance

OpenAI Codex was used for problem selection, mathematical reasoning,
implementation, manuscript preparation and checks. The project is public for review.
The formalization and its mathematical interpretation await independent
peer review. No priority claim is made.
