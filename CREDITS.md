# Credits and scope

## The question

- Paul Erdős, András Hajnal and Richard Rado posed the positive
  partition relation in [*Partition relations for cardinal numbers* (1965), Problem 2, p. 131](https://users.renyi.hu/~p_erdos/1965-14.pdf#page=39).
  The colouring here proves their conjecture for the stated instance.
- Erdős and Hajnal asked for the negative relation in [*Unsolved problems in set theory* (1971), Problem 1, p. 20](https://users.renyi.hu/~p_erdos/1971-28.pdf#page=4).
  This is the direction of [Erdős problem 1218](https://www.erdosproblems.com/1218).
  [Eric Li](https://erdosproblems.ai/wiki/problems/set_theory/E1218/claims/2026_09_02_li)
  drew attention to the larger first target in another version. See the
  [discussion of the correction](https://www.erdosproblems.com/forum/thread/1218).
  The [registered variants](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000069&version=1)
  concern a first target of $\lambda^+$ or the case where $\lambda$
  fails to be a strong limit. Here the first target is $\lambda$,
  a strong limit.

## Ingredients

- **The pair colouring.** The negative relation on pairs at
  $\aleph_{\omega+1}$ goes back to Erdős, Hajnal and Rado. See
  [Garti, Hayut and Shelah, Theorem 0.1](https://arxiv.org/pdf/2502.16625#page=2)
  for a modern statement. [Ian Qvist's argument for 1168](https://github.com/lefttosolve2/open-math-agents/pull/3357)
  and [Svyable's development](https://github.com/Svyable/erdos-1168/blob/19215ff4855a5f19d3471f49394da6b198b1f026/Erdos1218/EHR1168.lean)
  give the free transversal construction. [Section 4](PROOF.md#4-scheduling-and-the-pair-colouring)
  uses the sampling method in [Svyable's whole-list notes, §1](https://github.com/Svyable/erdos-1218-palomar/blob/5c9206a6beba3cfcb5aa749a6cde6359222a909f/research/WHOLE-LIST-TRANSVERSALS.md).
  This is the reference intended by the comment at
  [line 439](Erdos1218Proof.lean#L439) of the reviewed source.
- **The local tests.** Svyable's [separated-list reduction](https://github.com/Svyable/erdos-1218-palomar/blob/5c9206a6beba3cfcb5aa749a6cde6359222a909f/research/SEPARATED-LIST-COMPACTNESS.md)
  supplies the row and column tests. **Svyable's [PR 11](https://github.com/Svyable/erdos-1218-palomar/pull/11)**
  of 6 December 2026 already gives the defect test
  $d(x,y)=d(y,z)\ne d(x,z)$ and the three-face exclusion. Compare
  [the earlier Lean lemma](https://github.com/Svyable/erdos-1218-palomar/blob/936ff157af8ae6d99e99284b35b599560f03a559/Erdos1218/PairDefect.lean#L16-L32)
  and [§§1 and 5 of the note](https://github.com/Svyable/erdos-1218-palomar/blob/936ff157af8ae6d99e99284b35b599560f03a559/research/PAIR-TRANSITIVITY-DEFECTS.md)
  with [the test here](Erdos1218Proof.lean#L1234-L1243).
- **Comparisons at a cut.** [DotCSV's conditional construction](https://github.com/dotcsv/ErdosProblems/blob/25dab13992a2500ec096c476571ef355b28b9029/problems/1218/paper.tex)
  and [Stevo Todorčević's *Walks on Ordinals and Their Characteristics*](https://doi.org/10.1007/978-3-7643-8529-3)
  inspired the comparison near a cut. DotCSV obtains the conclusion
  with additional square or trace hypotheses and studies the limits
  of that approach. The construction here chooses ordered trees
  separately on bounded intervals. It requires no coherence of club
  sequences on $\lambda^+$.

The step that makes the tests work together is [simultaneous separation](TREE.md).
At a cut of high cofinality the tree costs decrease throughout a
common interval. A bound on possible starts is fixed before the old
functions are known. [Section 5](PROOF.md#5-covering-a-whole-interval)
turns this into a comparison on two labels, and [Section 3](PROOF.md#3-why-a-zero-set-cannot-have-size-λ)
applies it after the first differences stabilize.

## Formalization and review

The Formal Conjectures Authors supplied the [Lean statement, target
function and tests](https://github.com/google-deepmind/formal-conjectures/blob/4bcb7e30d5b49d8d753a7b5048cf07170bf4c728/FormalConjectures/ErdosProblems/1218.lean#L1-L94),
copyright 2026, under the [Apache License 2.0](LICENSES/Apache-2.0.txt). The file
retains their notice. This version inserts the construction, supplies
the proof of the main theorem and omits the separate variant. It uses
Lean, Mathlib and the pinned Formal Conjectures utility library.

AI under human direction developed the construction, wrote the Lean
proof and prepared these notes. A separate AI review checked the source
against the historical question, replayed it in Lean and verified an
extraction to a colouring by natural numbers. The proof also passed a
separate rebuild. These are computational and mathematical checks,
with no claim of human peer review. See [formalization.yaml](formalization.yaml).

As of 30 December 2026, we found no earlier proof of this instance
from the stated hypothesis alone in the sources searched. These included the
literature cited above, indexed papers and arXiv, public GitHub code
and pull requests, the problem discussion and [Palomar](https://data.palomar-registry.org/api/v1/results?q=1218).

This project is licensed under the [GNU General Public License, version 3](LICENSE), and the Formal Conjectures statement, target function, definitions and tests remain under the [Apache License 2.0](LICENSES/Apache-2.0.txt).
Upstream material retains its notices. No endorsement is implied.
