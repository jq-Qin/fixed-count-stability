# Fixed occurrence counts in multiset words

Lean 4 formalization of results on Problem 6.3 in Chen, Fang and Kitaev,
[Stable patterns on permutations of multisets](https://arxiv.org/abs/2602.13566v2).
The pattern has distinct letters. The project is maintained by Jiaqian Qin.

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

## Provenance

OpenAI Codex was used for problem selection, mathematical reasoning,
implementation and checks. The project is public for review. Neither the
formalization nor its mathematical interpretation has received independent
peer review. No priority claim is made.
