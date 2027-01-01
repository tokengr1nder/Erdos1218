/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Standalone comparison adapted from Formal Conjectures. See NOTICE.
/-
The Apache notice above covers the Formal Conjectures statement, targets and definitions.
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Erdős 1218 on a countable colouring of triples

Erdős, Hajnal and Rado asked about a partition relation for triples.
Write β = ω_(ω+1) and λ = ℵ_β. The question asks for a colouring
of the triples of λ⁺ points by natural numbers
such that every set of size λ contains a triple of nonzero colour and
no four points have all four triples in the same nonzero colour.

The definitions and statement follow Formal Conjectures. The comparison
target below is separate from the proof in `Erdos1218Proof.lean`.
-/

@[expose] public section

namespace Cardinal

/-- The assertion that the power set of each infinite cardinal has the successor cardinality. -/
def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

end Cardinal

namespace Combinatorics

open Cardinal

universe u

/-- Every colouring of the `r`-element subsets of a set of size `μ` by colours
indexed by `γ` has, for some colour `i`, a homogeneous set of size `ν i` in that colour. -/
def cardinalPartitionRel (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
    (ν : γ.ToType → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ →
    ∀ col : {s : Finset A // s.card = r} → γ.ToType,
      ∃ (i : γ.ToType) (H : Set A),
        #H = ν i ∧
        ∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → col ⟨s, hs⟩ = i

end Combinatorics

open Cardinal Ordinal Combinatorics

namespace Erdos1218

/-- Among the countably many colours, zero has target `κ₀` and all others have target `κ`. -/
noncomputable def targets (κ₀ κ : Cardinal.{0}) : (ω : Ordinal.{0}).ToType → Cardinal.{0} :=
  fun i ↦ if typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0 then κ₀ else κ

/-- The negative partition relation $\aleph_{\beta+1}\nrightarrow(\aleph_\beta,4,4,\ldots)^3$
for $\beta=\omega_{\omega+1}$. -/
theorem erdos_1218 :
    GCH → ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) := by
  sorry

end Erdos1218
