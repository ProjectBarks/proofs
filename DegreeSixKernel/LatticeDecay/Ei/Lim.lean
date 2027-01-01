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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.Nrd
public import DegreeSixKernel.KernelCore.DT.Fld
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Limits of elements of a subgroup of finite index in SL₃. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore.DT KernelCore.DT.Flt
open scoped Quaternion

noncomputable section
abbrev SL3 (K : Type) [Field K] : Type := Matrix.SpecialLinearGroup (Fin 3) K

/-- The correction `(det M)⁻¹ • M ^ 3` to determinant one. -/
def cubM {K : Type} [Field K] (M : M3 K) : M3 K := M.det⁻¹ • M ^ 3

theorem cubM_coe {K : Type} [Field K] (Y : SL3 K) : cubM (Y : M3 K) = (Y : M3 K) ^ 3 := by
  rw [cubM, Y.det_coe, inv_one, one_smul]

theorem sl_mul_inv {K : Type} [Field K] (Y : SL3 K) : (Y : M3 K) * ((Y⁻¹ : SL3 K) : M3 K) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl

theorem sl_inv_mul {K : Type} [Field K] (Y : SL3 K) : ((Y⁻¹ : SL3 K) : M3 K) * (Y : M3 K) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl

/-- A submonoid of `SL₃(K)` containing all `e`-th powers is everything. -/
theorem mem_of_pow_mem {K : Type} [Field K] [CharZero K] (S : Submonoid (SL3 K)) {e : ℕ}
    (he : e ≠ 0) (h : ∀ Y : SL3 K, Y ^ e ∈ S) (X : SL3 K) : X ∈ S := by
  have ht : ∀ (i j : Fin 3) (hij : i ≠ j) (c : K),
      Matrix.SpecialLinearGroup.transvection hij c ∈ S := fun i j hij c ↦ by
    have := h (Matrix.SpecialLinearGroup.transvection hij (c / e))
    rwa [Matrix.SpecialLinearGroup.transvection_pow, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 he)] at this
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' (· ∈ S) X
    (fun i j hij c hc ↦ ?_) ht fun _ _ ↦ S.mul_mem
  rw [Matrix.SpecialLinearGroup.diag2n_decompose hij c hc]
  exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (ht _ _ _ _) (ht _ _ _ _))
    (ht _ _ _ _)) (ht _ _ _ _)) (ht _ _ _ _)) (ht _ _ _ _)

section One
variable {K : Type} [Field K] (Φ : Flt K)

/-- `P` holds near `Y`. -/
def Nb (Y : M3 K) (P : M3 K → Prop) : Prop := ∃ j, ∀ M, Φ.msm j (M - Y) → P M

/-- `f` is continuous at `Y`. -/
def CM (Y : M3 K) (f : M3 K → M3 K) : Prop := ∀ k, Nb Φ Y fun M ↦ Φ.msm k (f M - f Y)

variable {Φ} {Y : M3 K} {P P' : M3 K → Prop} {f g : M3 K → M3 K}

theorem msm_self (k : ℕ) (X : M3 K) : Φ.msm k (X - X) := fun _ _ ↦ by simpa using Φ.zero k

theorem Nb.imp (h : Nb Φ Y P) (h' : ∀ M, P M → P' M) : Nb Φ Y P' :=
  Exists.imp (fun _ h M hM ↦ h' M (h M hM)) h

theorem Nb.and (h : Nb Φ Y P) (h' : Nb Φ Y P') : Nb Φ Y fun M ↦ P M ∧ P' M :=
  let ⟨j, h⟩ := h; let ⟨j', h'⟩ := h'
  ⟨j + j', fun M hM ↦ ⟨h M (hM.mono (by omega)), h' M (hM.mono (by omega))⟩⟩

/-- Continuity of multiplication. -/
theorem exists_mul_near (X X' : M3 K) (k : ℕ) : ∃ j, ∀ M M' : M3 K, Φ.msm j (M - X) →
    Φ.msm j (M' - X') → Φ.msm k (M * M' - X * X') := by
  obtain ⟨b, hb⟩ := exists_mbd (F := Φ) X
  obtain ⟨b', hb'⟩ := exists_mbd (F := Φ) X'
  refine ⟨k + b + b', fun M M' h h' ↦ ?_⟩
  have := (((h.mono (Nat.zero_le _)).mulL (h'.mono (show k ≤ _ by omega))).add
    ((hb' k _ (h.mono (by omega))).2)).add ((hb k _ (h'.mono (by omega))).1)
  convert this using 1
  noncomm_ring

theorem cm_id : CM Φ Y fun M ↦ M := fun k ↦ ⟨k, fun _ h ↦ h⟩

theorem cm_const (X : M3 K) : CM Φ Y fun _ ↦ X := fun k ↦ ⟨0, fun _ _ ↦ msm_self k X⟩

theorem CM.mul (hf : CM Φ Y f) (hg : CM Φ Y g) : CM Φ Y fun M ↦ f M * g M := fun k ↦
  let ⟨j, hj⟩ := exists_mul_near (Φ := Φ) (f Y) (g Y) k
  ((hf j).and (hg j)).imp fun _ h ↦ hj _ _ h.1 h.2

theorem CM.pow (hf : CM Φ Y f) (n : ℕ) : CM Φ Y fun M ↦ f M ^ n := by
  induction n with
  | zero => simpa using cm_const (Φ := Φ) (Y := Y) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem nb_det (Y : SL3 K) (k : ℕ) : Nb Φ Y fun M ↦ Φ.nr (k + 1) M.det := by
  obtain ⟨j, hj⟩ := (cm_const (Φ := Φ) (Y := (Y : M3 K)) ((Y⁻¹ : SL3 K) : M3 K)).mul cm_id (k + 1)
  refine ⟨j, fun M hM ↦ ?_⟩
  have h1 : Φ.mnr k (((Y⁻¹ : SL3 K) : M3 K) * M) := by
    have := hj M hM
    simp only [sl_inv_mul] at this
    exact this
  have := h1.piv
  rwa [piv_eq_det h1, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, one_mul] at this

theorem cm_cubM (Y : SL3 K) : CM Φ Y cubM := fun k ↦ by
  obtain ⟨b, hb⟩ := exists_mbd (F := Φ) ((Y : M3 K) ^ 3)
  refine ((nb_det Y (k + b)).and ((cm_id.pow 3) k)).imp fun M ⟨h1, h2⟩ ↦ ?_
  rw [cubM_coe, cubM]
  have h3 := Φ.nr_inv h1
  have e : M.det⁻¹ • M ^ 3 - (Y : M3 K) ^ 3 =
      M.det⁻¹ • (M ^ 3 - (Y : M3 K) ^ 3) + (Y : M3 K) ^ 3 * ((M.det⁻¹ - 1) • (1 : M3 K)) := by
    rw [Matrix.mul_smul, Matrix.mul_one, smul_sub, sub_smul, one_smul]; abel
  rw [e]
  refine msm.add (fun i j ↦ Φ.mulL (Φ.sm_of_nr h3) (h2 i j)) ((hb k _ fun i j ↦ ?_).1)
  exact Φ.mulR (Φ.mono (Nat.le_succ _) h3) (msm_one i j)

/-- `X` is a limit of elements of `H` satisfying the side condition `Q`. -/
def Lim {G : Type} [Group G] (Φ : Flt K) (ρ : G →* M3 K) (H : Subgroup G) (Q : ℕ → G → Prop)
    (X : M3 K) : Prop := ∀ n, ∃ g ∈ H, Q n g ∧ Φ.msm n (ρ g - X)

/-- Every element of `SL₃(K)` is a limit of elements of `H`. -/
theorem lim_all [CharZero K] {G : Type} [Group G] (ρ : G →* M3 K) (H : Subgroup G)
    (Q : ℕ → G → Prop) (hQ1 : ∀ n, Q n 1) (hQm : ∀ n g h, Q n g → Q n h → Q n (g * h))
    (hQa : ∀ {j n g}, j ≤ n → Q n g → Q j g)
    {r : ℕ} (hr : r ≠ 0) (hH : ∀ g, g ^ r ∈ H)
    (happ : ∀ (Y : SL3 K) (j n : ℕ), ∃ g : G, Q n (g ^ r) ∧
      ∃ M, Φ.msm j (M - (Y : M3 K)) ∧ ρ g = cubM M) (X : SL3 K) : Lim Φ ρ H Q X := by
  let S : Submonoid (SL3 K) :=
    { carrier := {X | Lim Φ ρ H Q X}
      one_mem' := fun n ↦ ⟨1, H.one_mem, hQ1 n, by rw [map_one]; exact msm_self n 1⟩
      mul_mem' := fun {X X'} hX hX' n ↦ by
        obtain ⟨j, hj⟩ := exists_mul_near (Φ := Φ) X X' n
        obtain ⟨g, hg, hgQ, hgX⟩ := hX (j + n)
        obtain ⟨g', hg', hgQ', hgX'⟩ := hX' (j + n)
        refine ⟨g * g', H.mul_mem hg hg', hQm n _ _ (hQa (by omega) hgQ) (hQa (by omega) hgQ'), ?_⟩
        rw [map_mul]
        exact hj _ _ (hgX.mono (by omega)) (hgX'.mono (by omega)) }
  refine mem_of_pow_mem S (e := 3 * r) (mul_ne_zero three_ne_zero hr) (fun Y n ↦ ?_) X
  obtain ⟨j, hj⟩ := (cm_cubM (Φ := Φ) Y).pow r n
  obtain ⟨g, hgQ, M, hM, hg⟩ := happ Y j n
  refine ⟨g ^ r, hH g, hgQ, ?_⟩
  have := hj M hM
  simp only [cubM_coe, ← pow_mul] at this
  rwa [map_pow, hg, Matrix.SpecialLinearGroup.coe_pow]

end One

/-- Some fixed power of every element lies in a subgroup of finite index. -/
theorem exists_pow_mem_sub {G : Type} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃ r : ℕ, r ≠ 0 ∧ ∀ g : G, g ^ r ∈ H :=
  ⟨H.normalCore.index, Subgroup.index_ne_zero_of_finite,
    fun g ↦ H.normalCore_le (H.normalCore.pow_index_mem g)⟩

/-- Combining approximations at finitely many places. -/
theorem combine {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] (H : Subgroup G)
    (C : ι → ℕ → G → G → Prop) (hrefl : ∀ i k x, C i k x x)
    (hmono : ∀ i {j k} x g, j ≤ k → C i k x g → C i j x g)
    (hmul : ∀ i x y k, ∃ j, ∀ g h, C i j x g → C i j y h → C i k (x * y) (g * h))
    (hone : ∀ i x n, ∃ g ∈ H, C i n x g ∧ ∀ l, l ≠ i → C l n 1 g) (x : G) (n : ℕ) :
    ∃ g ∈ H, ∀ i, C i n x g := by
  have key : ∀ (S : Finset ι) (n : ℕ), ∃ g ∈ H, ∀ i, C i n (if i ∈ S then x else 1) g := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun n ↦ ⟨1, H.one_mem, fun i ↦ by simpa using hrefl i n 1⟩
    | insert a S ha ih =>
      intro n
      choose j hj using fun i ↦ hmul i (if i ∈ S then x else 1) (if i = a then x else 1) n
      obtain ⟨g, hg, hgC⟩ := ih (Finset.univ.sup j)
      obtain ⟨h, hh, hha, hhl⟩ := hone a x (Finset.univ.sup j)
      refine ⟨g * h, H.mul_mem hg hh, fun i ↦ ?_⟩
      have hi : j i ≤ Finset.univ.sup j := Finset.le_sup (Finset.mem_univ i)
      have h2 : C i (Finset.univ.sup j) (if i = a then x else 1) h := by
        split_ifs with e
        · exact e ▸ hha
        · exact hhl i e
      have h3 := hj i g h (hmono i _ _ hi (hgC i)) (hmono i _ _ hi h2)
      by_cases e : i = a
      · subst e; simpa [ha] using h3
      · simpa [e] using h3
  obtain ⟨g, hg, h⟩ := key Finset.univ n
  exact ⟨g, hg, fun i ↦ by simpa using h i⟩

end

end LatticeDecay.Ei
end
