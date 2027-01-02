# Erdős problem 1218 in Lean

[Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-02-000040) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1218.lean) · [Erdős problem 1218](https://www.erdosproblems.com/1218)

**Solved. The answer is yes.**
Put $\beta=\omega_{\omega+1}$ and $\lambda=\aleph_\beta$.
The [theorem below](#what-lean-checked) gives a colouring of unordered
triples of $\lambda^+$ points by natural numbers with both properties.

- Every set of $\lambda$ points contains a triple of nonzero colour.
- On any four points the four triples cannot all have the same nonzero colour.

Equivalently, with countably many copies of $4$,

$$
\lambda^+\nrightarrow(\lambda,4,4,\ldots)^3.
$$

This answers [the corrected question](https://www.erdosproblems.com/1218)
affirmatively. It refutes the positive arrow in [Erdős, Hajnal and Rado,
Problem 2 (1965), p. 131](https://users.renyi.hu/~p_erdos/1965-14.pdf#page=39).
The first target is **$\lambda$**. A first target of $\lambda^+$ gives a
[weaker question](https://www.erdosproblems.com/forum/thread/1218).

## Argument

The [proof](PROOF.md) and its [ordered-tree appendix](TREE.md) go together.
Two labels on each pair record a position in a column and a first
difference between binary records. On a hypothetical all-zero set,
[Svyable's defect test](https://github.com/Svyable/erdos-1218-palomar/pull/11)
makes the first differences satisfy a minimum law. The rows eventually
settle on a common first difference, each in its own time.

The other label can still range over an interval of size $\aleph_\omega$.
We assign ordinal costs to ordered trees. Cutting several trees at
one point lowers their costs throughout a common interval. The new
pointwise minimum then differs from every old record there. All the
costs are below $\omega^\omega$, so countably many colours suffice.
This forces a positive triple while preserving the four-point exclusion.

## What Lean checked

[`Erdos1218Proof.lean`](Erdos1218Proof.lean#L2915-L2921) proves
`Erdos1218.erdos_1218` with the [official type and targets](https://github.com/google-deepmind/formal-conjectures/blob/4bcb7e30d5b49d8d753a7b5048cf07170bf4c728/FormalConjectures/ErdosProblems/1218.lean#L37-L94).

```lean
theorem erdos_1218 :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4)
```

The file has no `sorry` and imports only
`FormalConjecturesUtil`. The upstream `research open` attribute is kept
verbatim as catalogue metadata. The proof replaces the placeholder, and
the separate variant is omitted. Lean checked the 2,921-line file and
its kernel replay. The theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## Palomar comparison

The [Lake project](lakefile.toml) uses Lean 4.36.0 and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/6c5ff785790fdba597e7f74f8eab32addf9e77c1/lakefile.toml).
It builds the [reviewed proof](https://github.com/tokengr1nder/Erdos1218/blob/75031a0c31ad96045de1eed8d2a62eadde6c14ff/Erdos1218Proof.lean#L2915-L2921)
unchanged. Lean 4.36.0 reports deprecation warnings for some names.
[Challenge.lean](Challenge.lean) imports only Mathlib and states the theorem
with the same hypothesis, partition relation and targets.
Its single placeholder marks the comparison target. The proof has no
placeholder and does not import the challenge. See [NOTICE](NOTICE).

```sh
sha256sum -c SHA256SUMS
lake build Erdos1218Proof Challenge
lake env leanchecker -v Erdos1218Proof
```

The [preflight workflow](.github/workflows/preflight.yml) runs the full
mechanical comparison specified in [comparator.json](comparator.json).

## Repeat the original check

On Linux, install [Elan](https://github.com/leanprover/elan), with `lean`
and `lake` on `PATH`, plus Git, Bash 4 or later, `jq` and the usual GNU
command-line tools. In a fresh checkout run

```sh
sha256sum -c SHA256SUMS
bash verify.sh
```

[The script](verify.sh) checks the source checksum, fetches the pinned
Formal Conjectures commit and compares the statement, definition and
five tests byte for byte. Elan selects [Lean 4.33.1](https://github.com/tokengr1nder/Erdos1218/blob/75031a0c31ad96045de1eed8d2a62eadde6c14ff/lean-toolchain).
Lake retrieves the prebuilt dependencies for [Mathlib `0df444a3`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
Allow space for that download and a temporary build. The script builds
the 281 utility modules from source, checks the proof with warnings as
errors, checks it again at the type extracted from upstream, prints its
axioms and runs `leanchecker -v Erdos1218Proof`. Successful output includes

```text
'Erdos1218.erdos_1218' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS  Erdos1218.erdos_1218  (statement, axioms and kernel replay)
```

The replay uses Lean's own kernel and trusts the pinned imports.
[SHA256SUMS](SHA256SUMS) records the SHA-256 of the Lean source in this checkout.

<details>
<summary>Reusing local dependencies</summary>

To reuse a matching prebuilt Mathlib archive, export its location
before running the two commands above. Substitute the actual directory.

```sh
export MATHLIB_BUILD=/absolute/path/to/archive
```

The directory must contain `.lake/build/lib/lean/Mathlib.olean`,
the dependency builds under `.lake/packages`, and `pins`, a JSON array
of `[name, revision]` pairs for all packages in the [pinned manifest](https://github.com/google-deepmind/formal-conjectures/blob/4bcb7e30d5b49d8d753a7b5048cf07170bf4c728/lake-manifest.json).
The script checks these pins and skips the Mathlib download.

Independently, to fetch Formal Conjectures from an existing Git mirror,
use `export FC_REPOSITORY=/absolute/path/to/mirror`. Both options keep
the fresh build of the utility modules and the proof.

</details>

## Attribution and licence

AI under human direction developed and checked this proof. See the
[credits](CREDITS.md) for the earlier mathematics, related Lean proofs,
search scope and independent checks, and [formalization.yaml](formalization.yaml)
for a structured account. The Formal Conjectures Authors' original notice
is retained.
This project is licensed under the [GNU General Public License, version 3](LICENSE), and the Formal Conjectures statement, target function, definitions and tests remain under the [Apache License 2.0](LICENSES/Apache-2.0.txt).
