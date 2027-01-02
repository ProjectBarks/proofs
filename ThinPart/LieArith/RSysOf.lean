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

public import ThinPart.LieArith.RSys

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix

noncomputable section

theorem sum_single_zsmul {κ V : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup V] (v : κ → V)
    (j : κ) : ∑ l, (Pi.single j 1 : κ → ℤ) l • v l = v j := by
  simp [Pi.single_apply]

theorem sum_neg_zsmul {κ V : Type} [Fintype κ] [AddCommGroup V] (v : κ → V) (a : κ → ℤ) :
    ∑ l, (-a) l • v l = -∑ l, a l • v l := by simp

theorem sum_add_zsmul {κ V : Type} [Fintype κ] [AddCommGroup V] (v : κ → V) (a a' : κ → ℤ) :
    ∑ l, (a + a') l • v l = ∑ l, a l • v l + ∑ l, a' l • v l := by
  simp [add_smul, sum_add_distrib]

section
variable {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Integer coordinates of a root. -/
def rco (i : ι) (j : b.support) : ℤ := (b.exists_root_eq_sum_int i).choose j

theorem sum_rco (i : ι) : ∑ j : b.support, rco b i j • P.root j = P.root i := by
  rw [(b.exists_root_eq_sum_int i).choose_spec.2.2]
  exact sum_coe_sort b.support fun j => (b.exists_root_eq_sum_int i).choose j • P.root j

theorem rco_eq {i : ι} {a : b.support → ℤ} (h : ∑ j : b.support, a j • P.root j = P.root i) :
    rco b i = a := by
  have := (sum_rco b i).trans h.symm
  have h2 := Fintype.linearIndependent_iffₛ.1 b.toWeightBasis.linearIndependent
    (fun j => (rco b i j : K)) (fun j => (a j : K)) (by simpa [Int.cast_smul_eq_zsmul] using this)
  exact funext fun j => by exact_mod_cast h2 j

/-- Integer coordinates of a coroot. -/
def cco (i : ι) (j : b.support) : ℤ := (b.flip.exists_root_eq_sum_int i).choose j

theorem sum_cco (i : ι) : ∑ j : b.support, cco b i j • P.coroot j = P.coroot i := by
  have := (b.flip.exists_root_eq_sum_int i).choose_spec.2.2
  change P.coroot i = _ at this
  rw [this]
  exact sum_coe_sort b.support fun j => (b.flip.exists_root_eq_sum_int i).choose j • P.coroot j

theorem cco_eq {i : ι} {a : b.support → ℤ} (h : ∑ j : b.support, a j • P.coroot j = P.coroot i) :
    cco b i = a := by
  have := (sum_cco b i).trans h.symm
  have h2 := Fintype.linearIndependent_iffₛ.1 b.toCoweightBasis.linearIndependent
    (fun j => (cco b i j : K)) (fun j => (a j : K)) (by simpa [Int.cast_smul_eq_zsmul] using this)
  exact funext fun j => by exact_mod_cast h2 j

theorem pairing_rco (i l : ι) : P.pairing i l = ∑ j, (rco b i j : K) * P.pairing j l := by
  simp only [RootPairing.pairing, RootPairing.root']
  rw [← sum_rco b i]
  simp

theorem pairing_cco (l i : ι) : P.pairing l i = ∑ j, (cco b i j : K) * P.pairing l j := by
  simp only [RootPairing.pairing]
  rw [← sum_cco b i]
  simp

/-- Enumeration of the roots. -/
abbrev rEnum (ι : Type) [Fintype ι] : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι

/-- The root system of a base in coordinates. -/
def rsysOf : RSys := by
  classical
  let e := rEnum ι
  let f := rEnum b.support
  refine
    { r := Fintype.card b.support
      m := Fintype.card ι
      s := fun j => e (f.symm j)
      A := Matrix.of fun i j => rco b (e.symm i) (f.symm j)
      C := Matrix.of fun i j => b.cartanMatrix (f.symm i) (f.symm j)
      neg := fun i => e (P.reflectionPerm (e.symm i) (e.symm i))
      co := fun i j => cco b (e.symm i) (f.symm j)
      A_s := fun j => ?_
      co_s := fun j => ?_
      A_neg := fun i => ?_
      inj := fun i i' h => ?_
      ne := fun i h => ?_
      two := fun i => ?_
      det := ?_
      ind := fun p h1 h2 h3 i => ?_ }
  · ext l
    rw [of_apply, Equiv.symm_apply_apply, rco_eq b (sum_single_zsmul (fun l : b.support => P.root l) (f.symm j))]
    simp [Pi.single_apply]
  · ext l
    rw [Equiv.symm_apply_apply, cco_eq b (sum_single_zsmul (fun l : b.support => P.coroot l) (f.symm j))]
    simp [Pi.single_apply]
  · ext l
    simp only [of_apply, Pi.neg_apply, Equiv.symm_apply_apply]
    rw [rco_eq b (a := -rco b (e.symm i)) (by rw [sum_neg_zsmul, sum_rco]; simp)]
    rfl
  · refine e.symm.injective (P.root.injective ?_)
    rw [← sum_rco b (e.symm i), ← sum_rco b (e.symm i')]
    refine sum_congr rfl fun j _ => ?_
    have := congrFun h (f j)
    simp only [of_apply, Equiv.symm_apply_apply] at this
    rw [this]
  · refine P.ne_zero (e.symm i) ?_
    rw [← sum_rco b (e.symm i)]
    refine sum_eq_zero fun j _ => ?_
    have := congrFun h (f j)
    simp only [of_apply, Equiv.symm_apply_apply, Pi.zero_apply] at this
    rw [this, zero_smul]
  · have h : P.pairing (e.symm i) (e.symm i) = 2 := by simp
    rw [pairing_rco] at h
    simp only [pairing_cco b _ (e.symm i)] at h
    apply Int.cast_injective (α := K)
    rw [Int.cast_ofNat, ← h, ← Equiv.sum_comp f.symm]
    simp only [dotProduct, mulVec, of_apply, Int.cast_sum, Int.cast_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp f.symm]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    congr 1
    exact b.algebraMap_cartanMatrixIn_apply ℤ _ _
  · have : (Matrix.of fun i j => b.cartanMatrix (f.symm i) (f.symm j)) =
        reindex f f b.cartanMatrix := rfl
    rw [this, det_reindex_self]
    exact b.cartanMatrix_nondegenerate.det_ne_zero
  · rw [← e.apply_symm_apply i]
    refine b.induction_add (p := fun i => p (e i)) _ (fun i hi => ?_) (fun i hi => ?_)
      (fun i j l hl hi hj => ?_)
    · simpa using h2 _ hi
    · simpa using h1 (f ⟨i, hi⟩)
    · refine h3 (e i) (f ⟨j, hj⟩) (e l) ?_ hi
      ext a
      simp only [of_apply, Pi.add_apply, Equiv.symm_apply_apply]
      rw [rco_eq b (i := l) (a := rco b i + rco b j) (by rw [sum_add_zsmul, sum_rco, sum_rco, hl])]
      rfl

/-- The roots of `rsysOf b`. -/
def rIx : ι ≃ Fin (rsysOf b).m := rEnum ι

/-- The simple roots of `rsysOf b`. -/
def sIx : b.support ≃ Fin (rsysOf b).r := rEnum b.support

theorem rsysOf_A (i : Fin (rsysOf b).m) (j : Fin (rsysOf b).r) :
    (rsysOf b).A i j = rco b ((rIx b).symm i) ((sIx b).symm j) := rfl

theorem rsysOf_neg (i : Fin (rsysOf b).m) :
    (rIx b).symm ((rsysOf b).neg i) =
      P.reflectionPerm ((rIx b).symm i) ((rIx b).symm i) := (rIx b).symm_apply_apply _

theorem rsysOf_cor (i : Fin (rsysOf b).m) (j : Fin (rsysOf b).r) :
    (rsysOf b).cor i j = ∑ l, b.cartanMatrix ((sIx b).symm j) l * cco b ((rIx b).symm i) l :=
  Equiv.sum_comp (sIx b).symm fun l => b.cartanMatrix ((sIx b).symm j) l * cco b ((rIx b).symm i) l

theorem card_rsysOf : (rsysOf b).r + (rsysOf b).m = Fintype.card b.support + Fintype.card ι := rfl

end

end

end LieArith
