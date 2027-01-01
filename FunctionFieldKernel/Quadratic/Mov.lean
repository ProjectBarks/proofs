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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Quadratic.Sel

/-! Lemma 6 from centrality over a Frobenius class. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

namespace Inputs.Quadratic

open ClassField
open KernelCore.Embed (IsNorm Rep nrms mem_nrms isNorm_sq isNorm_of_isSquare isNorm_neg_self)

noncomputable section

open KernelCore (FFld OInt Place ResSq RatF Setup Fixed Frob)
set_option linter.style.openClassical false
open Classical

/-- If `b` lies in the square class of a unit `p` at `v` and `SqAt v b`, then `p` is a
square modulo `v`. -/
theorem resSq_of_sqAt {k : Type} [Field k] [FFld k] {v : Place k} {b : k} {p : OInt k}
    (hp : p ∉ v.asIdeal) (hbp : IsSquare (b * p)) (h : KernelCore.SqAt v b) : ResSq v p := by
  obtain ⟨hb, h⟩ := (sqAt_iff v b).1 h
  have h1 := (locSq_iff v (Units.mk0 b hb)).1 h
  have h2 : Units.mk0 b hb * ju p hp ∈ lsq (pl v) := pws_le_lpow (mem_pws_two.2 hbp)
  exact (resSq_iff hp).2 ((Subgroup.mul_mem_cancel_left _ h1).1 h2)

variable {Z : Setup}

/-- **Lemma 6.** -/
theorem movingSet (hC : CentralOfZ Z) (B : Fixed Z) : KernelCore.MovingSet B := by
  intro X N hN hnc Mov hMov m hm V₀
  have hS : ∀ v, v ∉ B.T₀ → v ∉ Z.S ∧ ¬ Z.Ram v := fun v hv =>
    ⟨fun h => hv (B.S_sub h), fun h => hv (B.q₀_sub v (B.ram_sub v h)).1⟩
  have hinf : ∀ F : Frob Z.k, (F.places ∩ (Mov \ ((B.T₀ : Set (Place Z.k)) ∪ V₀))).Infinite := by
    intro F hfin
    let W : Set (Place Z.k) := F.places \ (Mov ∪ B.T₀)
    have hadm : Z.Admits F W := ⟨fun _ h => h.1,
      (hfin.union (B.T₀ ∪ V₀).finite_toSet).subset fun v ⟨hv, hn⟩ => by
        by_cases hvV : v ∈ B.T₀ ∪ V₀
        · exact Or.inr hvV
        · rw [Finset.mem_union, not_or] at hvV
          exact Or.inl ⟨hv, (not_not.1 fun h => hn ⟨hv, h⟩ : v ∈ Mov ∪ B.T₀).resolve_right
            hvV.1, fun h => h.elim hvV.1 hvV.2⟩,
      fun v hv => hS v fun h => hv.2 (Or.inr h)⟩
    exact hnc (hC X N hN F W hadm fun v hv =>
      hMov v ⟨fun h => hv.2 (Or.inr h), hv.1.2.1⟩ fun h => hv.2 (Or.inl h))
  obtain ⟨Q, hcard, hQ, hdet⟩ := exists_detecting_set (b := B.basis)
    (fun i => (B.basis_supp i).1) (m := m)
    (fun ε hε => hinf ⟨B.r, B.basis, ε, fun i => (B.basis_supp i).1, hε⟩)
    (by
      have : 0 < (Finset.univ.filter (Triv B.basis)).card :=
        Finset.card_pos.2 ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, triv_empty⟩⟩
      exact (Nat.pow_le_pow_right two_pos hm).trans (Nat.le_mul_of_pos_right _ this))
  refine ⟨Q, ⟨hcard, fun v hv => ?_, fun b hb h1 h2 => ?_⟩, fun v hv =>
    ⟨(hQ v hv).1.1, fun h => (hQ v hv).1.2 (Or.inr h)⟩⟩
  · obtain ⟨⟨_, hn⟩, ε, _, hε⟩ := hQ v hv
    exact ⟨fun h => hn (Or.inl h), hε.2.1⟩
  obtain ⟨I, hI⟩ := B.basis_span b hb
  have h0 : ((∏ i ∈ I, B.basis i : OInt Z.k) : Z.k) ≠ 0 := by
    rw [Ne, KernelCore.OInt.coe_eq_zero_iff]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (B.basis_supp i).1
  obtain ⟨v, hv, hns⟩ := hdet I fun h => h.elim
    (fun h => h1 (isSquare_of_mul h0 h hI))
    fun h => h2 (isSquare_of_mul (neg_ne_zero.2 h0) h (by rwa [neg_mul_neg]))
  obtain ⟨-, ε, _, hε⟩ := hQ v hv
  exact ⟨v, hv, fun h => hns (resSq_of_sqAt (fun hm => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.isPrime)).1 hm
    exact (hε.2.2 i).1 hi) hI h)⟩

end

end Inputs.Quadratic
