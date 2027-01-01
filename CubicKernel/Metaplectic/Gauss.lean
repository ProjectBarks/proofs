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

public import CubicKernel.Base
public import CubicKernel.Metaplectic.Split
public import CubicKernel.Metaplectic.Tame
public import CubicKernel.Algebra.Orders

@[expose] public section

/-!
# Generation of deep congruence subgroups of `SL₃(ℚ_v)`

By Gaussian elimination, the transvections of depth `n` generate the congruence subgroup
of depth `2 n`. Consequently a splitting of a
central extension of `SL₃(ℚ_v)` agrees near `1` with any other splitting.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CubicKernel.Layers.NC

open WithZero CubicKernel.Defs CubicKernel.Core CubicKernel.Arith

variable {v : Place}

/-! ### Congruence subgroups -/

theorem mdp_int {n : ℕ} {g : SL3 (Kv v)} (h : MDp v n (mat g - 1)) : MDp v 0 (mat g) := by
  simpa using (h.mono (Int.natCast_nonneg n)).add mdp_one

theorem mdp_inv {g : SL3 (Kv v)} (h : MDp v 0 (mat g)) : MDp v 0 (mat g⁻¹) := by
  have : mat g⁻¹ = (mat g).adjugate := rfl
  rw [this]
  generalize mat g = M at h
  have k : ∀ a b c d : Fin 3, VDeep v 0 (M a b * M c d) := fun a b c d =>
    VDeep.mul' (h a b) (h c d)
  rw [Matrix.adjugate_fin_three]
  intro i j
  fin_cases i <;> fin_cases j
  exacts [VDeep.sub (k _ _ _ _) (k _ _ _ _), VDeep.add (VDeep.neg (k _ _ _ _)) (k _ _ _ _),
    VDeep.sub (k _ _ _ _) (k _ _ _ _), VDeep.add (VDeep.neg (k _ _ _ _)) (k _ _ _ _),
    VDeep.sub (k _ _ _ _) (k _ _ _ _), VDeep.add (VDeep.neg (k _ _ _ _)) (k _ _ _ _),
    VDeep.sub (k _ _ _ _) (k _ _ _ _), VDeep.add (VDeep.neg (k _ _ _ _)) (k _ _ _ _),
    VDeep.sub (k _ _ _ _) (k _ _ _ _)]

theorem cong_mul {n : ℕ} {g h : SL3 (Kv v)} (hg : MDp v n (mat g - 1))
    (hh : MDp v n (mat h - 1)) : MDp v n (mat (g * h) - 1) := by
  rw [mat_mul, show mat g * mat h - 1 = mat g * (mat h - 1) + (mat g - 1) by noncomm_ring]
  exact (by simpa using (mdp_int hg).mul hh : MDp v n _).add hg

theorem cong_inv {n : ℕ} {g : SL3 (Kv v)} (hg : MDp v n (mat g - 1)) :
    MDp v n (mat g⁻¹ - 1) := by
  rw [show mat g⁻¹ - 1 = mat g⁻¹ * -(mat g - 1) by rw [neg_sub, mul_sub, mul_one, mat_inv_mul]]
  simpa using (mdp_inv (mdp_int hg)).mul hg.neg

variable (v) in
/-- The congruence subgroup of level `n` in `SL₃(ℚ_v)`. -/
def KS (n : ℕ) : Subgroup (SL3 (Kv v)) where
  carrier := {g | MDp v n (mat g - 1)}
  one_mem' := by simpa using mdp_zero (v := v) n
  mul_mem' := cong_mul
  inv_mem' := cong_inv

theorem mem_KS {n : ℕ} {g : SL3 (Kv v)} : g ∈ KS v n ↔ MDp v n (mat g - 1) := Iff.rfl

theorem KS_anti {m n : ℕ} (h : m ≤ n) : KS v n ≤ KS v m := fun _ hg =>
  mem_KS.2 ((mem_KS.1 hg).mono (Int.ofNat_le.2 h))

theorem tv_mem_KS {n : ℕ} {i j : Fin 3} (h : i ≠ j) {c : Kv v} (hc : VDeep v n c) :
    tv h c ∈ KS v n := fun a b => by
  rw [mat_tv, add_sub_cancel_left, Matrix.single_apply]
  split_ifs
  exacts [hc, vdeep_zero _]

theorem ks_diag {n : ℕ} {g : SL3 (Kv v)} (hg : g ∈ KS v n) (i : Fin 3) :
    VDeep v n (mat g i i - 1) := by simpa using mem_KS.1 hg i i

theorem ks_off {n : ℕ} {g : SL3 (Kv v)} (hg : g ∈ KS v n) {i j : Fin 3} (h : i ≠ j) :
    VDeep v n (mat g i j) := by simpa [Matrix.one_apply_ne h] using mem_KS.1 hg i j

theorem unit_of_prin {n : ℕ} (hn : 1 ≤ n) {x : Kv v} (h : VDeep v n (x - 1)) :
    Valued.v x = 1 ∧ x ≠ 0 := by
  have h1 : VDeep v 1 (x - 1) := VDeep.mono h (by exact_mod_cast hn)
  have hu : Valued.v x = 1 := by
    rw [← add_sub_cancel 1 x]; exact Valuation.map_one_add_of_lt _ (vdeep_one_iff.1 h1)
  exact ⟨hu, by rintro rfl; simp at hu⟩

theorem vdeep_div_unit {n : ℤ} {x y : Kv v} (hx : VDeep v n x) (hy : Valued.v y = 1) :
    VDeep v n (x / y) := by rwa [VDeep, map_div₀, hy, div_one]

/-! ### Elimination -/

section Elim

variable {n : ℕ} (hn : 1 ≤ n) {H : Subgroup (SL3 (Kv v))}
  (hH : ∀ (i j : Fin 3) (h : i ≠ j) (c : Kv v), VDeep v n c → tv h c ∈ H)
include hn hH

/-- Clear the entry `(i, j)` by a row operation. -/
theorem clear_row {i j : Fin 3} (h : i ≠ j) {g : SL3 (Kv v)} (hg : g ∈ KS v n)
    (H' : ∀ g' ∈ KS v n, mat g' i j = 0 → (∀ a b, a ≠ i → mat g' a b = mat g a b) →
      (∀ b, mat g j b = 0 → mat g' i b = mat g i b) → g' ∈ H) : g ∈ H := by
  obtain ⟨hu, h0⟩ := unit_of_prin hn (ks_diag hg j)
  have hc : VDeep v n (-(mat g i j / mat g j j)) :=
    VDeep.neg (vdeep_div_unit (ks_off hg h) hu)
  rw [← mul_mem_cancel_left (hH i j h _ hc)]
  refine H' _ (mul_mem (tv_mem_KS h hc) hg) ?_ (fun a b ha => ?_) (fun b hb => ?_)
  · rw [mat_mul, tv_mul_apply, ite_eq_left rfl]; field_simp; ring
  · rw [mat_mul, tv_mul_apply, ite_eq_right ha, add_zero]
  · rw [mat_mul, tv_mul_apply, hb]; simp

/-- Clear the entry `(i, j)` by a column operation. -/
theorem clear_col {i j : Fin 3} (h : i ≠ j) {g : SL3 (Kv v)} (hg : g ∈ KS v n)
    (H' : ∀ g' ∈ KS v n, mat g' i j = 0 → (∀ a b, b ≠ j → mat g' a b = mat g a b) →
      (∀ a, mat g a i = 0 → mat g' a j = mat g a j) → g' ∈ H) : g ∈ H := by
  obtain ⟨hu, h0⟩ := unit_of_prin hn (ks_diag hg i)
  have hc : VDeep v n (-(mat g i j / mat g i i)) :=
    VDeep.neg (vdeep_div_unit (ks_off hg h) hu)
  rw [← mul_mem_cancel_right (hH i j h _ hc)]
  refine H' _ (mul_mem hg (tv_mem_KS h hc)) ?_ (fun a b hb => ?_) (fun a ha => ?_)
  · rw [mat_mul, mul_tv_apply, ite_eq_left rfl]; field_simp; ring
  · rw [mat_mul, mul_tv_apply, ite_eq_right hb, add_zero]
  · rw [mat_mul, mul_tv_apply, ha]; simp

/-- A subgroup containing the deep transvections and the deep diagonal elements contains
the congruence subgroup. -/
theorem KS_le (hD : ∀ a b : (Kv v)ˣ, VDeep v n ((a : Kv v) - 1) → VDeep v n ((b : Kv v) - 1) →
    d3 a b ∈ H) : KS v n ≤ H := by
  intro g hg
  refine clear_row hn hH n01.symm hg fun g1 h1 e10 _ _ => ?_
  refine clear_row hn hH n02.symm h1 fun g2 h2 e20 r2 _ => ?_
  rw [← r2 1 0 (by decide)] at e10
  refine clear_col hn hH n01 h2 fun g3 h3 e01 c3 _ => ?_
  rw [← c3 2 0 (by decide)] at e20
  rw [← c3 1 0 (by decide)] at e10
  refine clear_col hn hH n02 h3 fun g4 h4 e02 c4 _ => ?_
  rw [← c4 2 0 (by decide)] at e20
  rw [← c4 1 0 (by decide)] at e10
  rw [← c4 0 1 (by decide)] at e01
  refine clear_row hn hH n12.symm h4 fun g5 h5 e21 r5 k5 => ?_
  rw [← k5 0 e10] at e20
  rw [← r5 1 0 (by decide)] at e10
  rw [← r5 0 1 (by decide)] at e01
  rw [← r5 0 2 (by decide)] at e02
  refine clear_col hn hH n12 h5 fun g6 h6 e12 c6 k6 => ?_
  rw [← k6 0 e01] at e02
  rw [← c6 2 0 (by decide)] at e20
  rw [← c6 1 0 (by decide)] at e10
  rw [← c6 0 1 (by decide)] at e01
  rw [← c6 2 1 (by decide)] at e21
  have hd : mat g6 = Matrix.diagonal (mat g6).diag := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [e10, e20, e01, e02, e21, e12]
  obtain ⟨a, b, rfl, -⟩ := exists_d3 hd
  exact hD a b (ks_diag h6 0) (ks_diag h6 1)

end Elim

theorem h1_eq_four {F : Type} [Field F] (a : Fˣ) {t u : F} (ha : (a : F) = 1 + t * u) :
    h1 a = x01 t * x10 u * x01 (-(t / a)) * x10 (-(u * a)) := by
  have h0 := a.ne_zero
  apply sl_ext
  ext r c
  simp only [h1, mat_d3, mat_mul, mul_assoc, tv_mul_apply, tv_apply, Matrix.diagonal_apply,
    Units.val_inv_eq_inv_val, mul_inv_cancel, inv_one, Units.val_one]
  generalize (a : F) = A at *
  fin_cases r <;> fin_cases c <;> simp <;> field_simp <;> subst ha <;> ring

theorem h2_eq_four {F : Type} [Field F] (a : Fˣ) {t u : F} (ha : (a : F) = 1 + t * u) :
    h2 a = x12 t * x21 u * x12 (-(t / a)) * x21 (-(u * a)) := by
  have h0 := a.ne_zero
  apply sl_ext
  ext r c
  simp only [h2, mat_d3, mat_mul, mul_assoc, tv_mul_apply, tv_apply, Matrix.diagonal_apply,
    Units.val_inv_eq_inv_val, one_mul]
  generalize (a : F) = A at *
  fin_cases r <;> fin_cases c <;> simp <;> field_simp <;> subst ha <;> ring

/-- Transvections of depth `n` generate the congruence subgroup of depth `2 n`. -/
theorem KS_le_of_tv {n : ℕ} (hn : 1 ≤ n) {H : Subgroup (SL3 (Kv v))}
    (hH : ∀ (i j : Fin 3) (h : i ≠ j) (c : Kv v), VDeep v n c → tv h c ∈ H) :
    KS v (n + n) ≤ H := by
  have hle : ((n : ℕ) : ℤ) ≤ ((n + n : ℕ) : ℤ) := by omega
  have hD : ∀ {i j : Fin 3} (h : i ≠ j) (a : (Kv v)ˣ) (g : SL3 (Kv v)),
      VDeep v (n + n : ℕ) ((a : Kv v) - 1) →
      (∀ t u, (a : Kv v) = 1 + t * u →
        g = tv h t * tv h.symm u * tv h (-(t / a)) * tv h.symm (-(u * a))) → g ∈ H :=
    fun {i j} h a g ha hg => by
    obtain ⟨hu, -⟩ := unit_of_prin hn (VDeep.mono ha hle)
    set t : Kv v := (v.prime : Kv v) ^ (n : ℤ) with ht
    have t0 : t ≠ 0 := zpow_ne_zero _ prime_ne_zero'
    have htd : VDeep v n t := by rw [VDeep, ht, valued_pow_prime]
    have hud : VDeep v n (((a : Kv v) - 1) / t) := by
      rw [← vdeep_zpow_mul (m := n), ← ht, mul_div_cancel₀ _ t0]; exact_mod_cast ha
    rw [hg t (((a : Kv v) - 1) / t) (by field_simp; ring)]
    exact mul_mem (mul_mem (mul_mem (hH _ _ _ _ htd) (hH _ _ _ _ hud))
      (hH _ _ _ _ (VDeep.neg (vdeep_div_unit htd hu))))
      (hH _ _ _ _ (VDeep.neg (VDeep.mul0' hud (vdeep_zero_iff.2 hu.le))))
  refine KS_le (by omega) (fun i j h c hc => hH i j h c (VDeep.mono hc hle)) fun a b ha hb => ?_
  rw [d3_eq]
  refine mul_mem (hD n01 _ _ ha fun _ _ => h1_eq_four a) (hD n12 _ _ ?_ fun _ _ => h2_eq_four _)
  rw [Units.val_mul, show (a : Kv v) * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact VDeep.add (VDeep.mul0 (vdeep_zero_iff.2 (unit_of_prin hn (VDeep.mono ha hle)).1.le) hb) ha

/-- A splitting of a central extension over `SL₃(ℚ_v)` lands, near `1`, in any subgroup
`S` lying over a neighbourhood of `1`. -/
theorem exists_near_mem {A E : Type} [Group A] [Group E] {q : ℕ} [NeZero q]
    (C : Cov A E q) (j : SL3 (Kv v) →* A) (s : SL3 (Kv v) →* E) (hs : ∀ g, C.θ (s g) = j g)
    (S : Subgroup E) (m : ℕ) (hS : ∀ g ∈ KS v m, ∃ e ∈ S, C.θ e = j g) :
    ∃ n : ℕ, ∀ g ∈ KS v n, s g ∈ S := by
  refine ⟨_, fun g hg => KS_le_of_tv (H := S.comap s) (n := m + q + 1) (by omega)
    (fun i l h c hc => ?_) hg⟩
  have hq0 : (q : Kv v) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hc' : VDeep v m (c / q) := by
    refine (vdeep_mul_of_eq (valued_natCast (NeZero.ne q))).1 ?_
    rw [mul_div_cancel₀ _ hq0]
    refine VDeep.mono hc ?_
    have := Nat.factorization_lt v.prime (NeZero.ne q)
    omega
  obtain ⟨e, he, he'⟩ := hS _ (tv_mem_KS h hc')
  change s _ ∈ S
  rw [← mul_div_cancel₀ c hq0, tv_nsmul, map_pow, Cov.pow_eq_pow ((hs _).trans he'.symm)]
  exact pow_mem he q

end CubicKernel.Layers.NC

end
