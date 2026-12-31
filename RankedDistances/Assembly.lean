/-
Copyright 2026 Brandon Barker.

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
module

public import RankedDistances.Construction
public import RankedDistances.Four
public import RankedDistances.Step
public import RankedDistances.Two
public import RankedDistances.Three

/-!
# Every order is realizable

The cases are combined in `realizable_all`, and `exists_matrix` turns a strict total order into a
matrix of ranks.
-/

@[expose] public section

namespace RankedDistances.Proof

open Finset

lemma SameOrd.inj {ι κ : Type*} {M N : ι → κ → ℝ} (h : SameOrd M N) (hM : Inj M) : Inj N := fun x y e => by
  by_contra hne
  rcases lt_or_gt_of_ne (hM.ne hne) with h1 | h1
  · exact ((h _ _ _ _).1 h1).ne e
  · exact ((h _ _ _ _).1 h1).ne' e

lemma Inj.tr {ι κ : Type*} {M : ι → κ → ℝ} (hM : Inj M) : Inj (tr M) := fun x y e => by
  have := hM (a₁ := (x.2, x.1)) (a₂ := (y.2, y.1)) e
  simp only [Prod.ext_iff] at this ⊢; exact this.symm

lemma Realizable.of_sameOrd {ι κ : Type*} {d : ℕ} {M N : ι → κ → ℝ} (h : SameOrd M N) : Realizable d N → Realizable d M
  | ⟨p, q, hpq⟩ => ⟨p, q, fun i j k l => (hpq i j k l).trans (h i j k l).symm⟩

lemma Realizable.of_tr {ι κ : Type*} {d : ℕ} {M : ι → κ → ℝ} : Realizable d (tr M) → Realizable d M
  | ⟨p, q, hpq⟩ => ⟨q, p, fun i j k l => by rw [dist_comm (q i), dist_comm (q k)]; exact hpq j i l k⟩

/-- Every `n × n` order with `n ≥ 4` is good. -/
theorem good_all (n : ℕ) (hn : 4 ≤ n) : ∀ M : Fin n → Fin n → ℝ, Inj M → Good M := by
  induction n, hn using Nat.le_induction with
  | base => exact good_four
  | succ n _ ih => exact good_succ ih

/-- Every `(d + 1) × (d + 1)` order is realizable in dimension `d`, for `d ≥ 1`. -/
theorem realizable_all (d : ℕ) (hd : 1 ≤ d) (M : Fin (d + 1) → Fin (d + 1) → ℝ) (hM : Inj M) : Realizable d M := by
  obtain rfl | rfl | h : d = 1 ∨ d = 2 ∨ 4 ≤ d + 1 := by omega
  · exact realizable_two M hM
  · exact realizable_three M hM
  · obtain ⟨N, hN, h | h⟩ := good_all _ h M hM
    · exact .of_sameOrd hN (realizable_of_G2 (by simp) (hN.inj hM) h)
    · exact .of_sameOrd hN (.of_tr (realizable_of_G2 (by simp) (hN.inj hM).tr h))

/-- Every linear order is the order of the entries of a matrix. -/
lemma exists_matrix {ι κ : Type*} [Finite ι] [Finite κ] (r : ι × κ → ι × κ → Prop) [IsStrictTotalOrder (ι × κ) r] :
    ∃ M : ι → κ → ℝ, Inj M ∧ ∀ i j k l, M i j < M k l ↔ r (i, j) (k, l) := by
  classical
  have := Fintype.ofFinite (ι × κ)
  let _ := linearOrderOfSTO r
  let e := Fintype.orderIsoFinOfCardEq (ι × κ) rfl
  refine ⟨fun i j => ((e.symm (i, j) : ℕ) : ℝ), fun x y h => e.symm.injective (Fin.ext (Nat.cast_injective h)), fun i j k l => ?_⟩
  rw [Nat.cast_lt, Fin.val_fin_lt, OrderIso.lt_iff_lt]; rfl

end RankedDistances.Proof
