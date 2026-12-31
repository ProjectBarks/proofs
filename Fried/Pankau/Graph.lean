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

public import Fried.Contracts

@[expose] public section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option linter.all false

namespace Fried.Pankau

open Finset Matrix

/-! ### Walks -/

section Walk
variable {W : Type} [Fintype W] [DecidableEq W] (A : Matrix W W ℕ)

/-- `w` can be reached from `u` in at most `k` steps. -/
def Reach (k : ℕ) (u w : W) : Prop := 0 < ((1 + A) ^ k) u w

variable {A}

lemma reach_zero (u : W) : Reach A 0 u u := by simp [Reach]

lemma one_add_pos {u w : W} (h : u = w ∨ 0 < A u w) : 0 < (1 + A) u w := by
  rcases h with rfl | h
  · simp
  · simp; omega

lemma reach_step {k : ℕ} {u v w : W} (h : Reach A k u v) (h' : v = w ∨ 0 < A v w) :
    Reach A (k + 1) u w := by
  unfold Reach at *
  rw [pow_succ, Matrix.mul_apply]
  exact lt_of_lt_of_le (Nat.mul_pos h (one_add_pos h'))
    (Finset.single_le_sum (f := fun v => ((1 + A) ^ k) u v * (1 + A) v w) (fun _ _ => Nat.zero_le _)
      (mem_univ v))

lemma reach_mono {k l : ℕ} {u w : W} (hkl : k ≤ l) (h : Reach A k u w) : Reach A l u w := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact reach_step ih (Or.inl rfl)

lemma reach_trans {k l : ℕ} {u v w : W} (h : Reach A k u v) (h' : Reach A l v w) :
    Reach A (k + l) u w := by
  unfold Reach at *
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (Nat.mul_pos h h')
    (Finset.single_le_sum (f := fun v => ((1 + A) ^ k) u v * ((1 + A) ^ l) v w)
      (fun _ _ => Nat.zero_le _) (mem_univ v))

lemma reach_one {u w : W} (h : 0 < A u w) : Reach A 1 u w := reach_step (reach_zero u) (Or.inr h)

lemma exists_reach_all (h : ∀ u w, ∃ k, Reach A k u w) : ∃ k, ∀ u w, Reach A k u w := by
  choose f hf using h
  exact ⟨∑ u, ∑ w, f u w, fun u w => reach_mono
    ((Finset.single_le_sum (f := f u) (fun _ _ => Nat.zero_le _) (mem_univ w)).trans
      (Finset.single_le_sum (f := fun u => ∑ w, f u w) (fun _ _ => Nat.zero_le _) (mem_univ u)))
    (hf u w)⟩

end Walk

/-! ### The word -/

lemma word_eq (r : ℝ) : thurstonWord r [true, false] = !![1 - r ^ 2, r; -r, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thurstonWord, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma word_spec {μ : ℝ} (hμ : 1 < μ) :
    (∃ (s : ℝ) (u : Fin 2 → ℝ), (s = μ ^ 2 ∨ s = -(μ ^ 2)) ∧ u ≠ 0 ∧
      (thurstonWord (μ + μ⁻¹) [true, false]).mulVec u = s • u) ∧
    ∀ (z : ℂ) (y : Fin 2 → ℂ), y ≠ 0 →
      ((thurstonWord (μ + μ⁻¹) [true, false]).map (fun x : ℝ => (x : ℂ))).mulVec y = z • y →
        ‖z‖ ≤ μ ^ 2 := by
  have h0 : μ ≠ 0 := by positivity
  have htr : (μ + μ⁻¹) ^ 2 = μ ^ 2 + (μ ^ 2)⁻¹ + 2 := by field_simp; ring
  have hρ : 1 < μ ^ 2 := one_lt_pow₀ hμ two_ne_zero
  have hr : 0 < μ + μ⁻¹ := by positivity
  rw [word_eq]
  generalize μ + μ⁻¹ = r at *
  generalize μ ^ 2 = ρ at *
  have hρ0 : ρ ≠ 0 := by positivity
  have hprod : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0
  have hinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hinv0 : 0 < ρ⁻¹ := by positivity
  generalize ρ⁻¹ = q at *
  constructor
  · refine ⟨-ρ, ![r, 1 + q], Or.inr rfl, fun e => hr.ne' (by simpa using congrFun e 0), ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination (-r) * htr
    · linear_combination hprod - htr
  · intro z y hy hz
    have e0 := congrFun hz 0
    have e1 := congrFun hz 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have htr' : (r : ℂ) ^ 2 = ρ + q + 2 := by exact_mod_cast htr
    have hprod' : (ρ : ℂ) * q = 1 := by exact_mod_cast hprod
    have key : (z + ρ) * (z + q) = 0 := by
      by_contra hne
      apply hy
      have k0 : (z + ρ) * (z + q) * y 0 = 0 := by
        linear_combination (1 - z) * e0 - r * e1 - z * y 0 * htr' + y 0 * hprod'
      have k1 : (z + ρ) * (z + q) * y 1 = 0 := by
        linear_combination r * e0 - (z - (1 - r ^ 2)) * e1 - z * y 1 * htr' + y 1 * hprod'
      ext i
      fin_cases i
      · exact (mul_eq_zero.1 k0).resolve_left hne
      · exact (mul_eq_zero.1 k1).resolve_left hne
    rcases mul_eq_zero.1 key with e | e
    · rw [eq_neg_of_add_eq_zero_left e, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · rw [eq_neg_of_add_eq_zero_left e, norm_neg, Complex.norm_real, Real.norm_of_nonneg hinv0.le]
      linarith

/-! ### Packaging a graph on arbitrary index types -/

lemma package {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] [Nonempty P]
    [Nonempty Q] (E : P → Q → Prop) [∀ i j, Decidable (E i j)] (x : P → ℝ) (y : Q → ℝ) {μ : ℝ}
    (hμ : 1 < μ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hxy : ∀ i, ∑ j, (if E i j then y j else 0) = (μ + μ⁻¹) * x i)
    (hyx : ∀ j, ∑ i, (if E i j then x i else 0) = (μ + μ⁻¹) * y j)
    (hc : ∀ u w, ∃ k, Reach (bipartiteAdj (Matrix.of fun i j => if E i j then 1 else 0)) k u w) :
    ThurstonRealizes (μ ^ 2) := by
  let eP := (Fintype.equivFin P).symm
  let eQ := (Fintype.equivFin Q).symm
  let e := Equiv.sumCongr eP eQ
  let Ω0 : Matrix P Q ℕ := Matrix.of fun i j => if E i j then 1 else 0
  let Ω : Matrix (Fin (Fintype.card P)) (Fin (Fintype.card Q)) ℕ := Ω0.submatrix eP eQ
  have hadj : bipartiteAdj Ω = (bipartiteAdj Ω0).submatrix e e := by
    ext (i | i) (j | j) <;> rfl
  have hr : 2 < μ + μ⁻¹ := by
    have : 0 < (μ - 1) ^ 2 / μ := by have : 0 < μ - 1 := by linarith
                                     positivity
    have e : μ + μ⁻¹ - 2 = (μ - 1) ^ 2 / μ := by field_simp; ring
    linarith
  obtain ⟨w1, w2⟩ := word_spec hμ
  refine ⟨_, _, Ω, μ + μ⁻¹, fun u => Sum.elim x y (e u), [true, false], Fintype.card_pos,
    Fintype.card_pos, fun i j => by simp only [Ω, Ω0, submatrix_apply, of_apply]; split_ifs <;> simp,
    hr, one_lt_pow₀ hμ two_ne_zero, fun u => ?_, ?_, ?_, w1, w2⟩
  · show 0 < Sum.elim x y (e u)
    rcases e u with i | j
    exacts [hx i, hy j]
  · rw [hadj]
    ext u
    change ∑ w, _ * Sum.elim x y (e w) = _
    rw [show (∑ w, ((bipartiteAdj Ω0).submatrix e e |>.map fun k : ℕ => (k : ℝ)) u w *
        Sum.elim x y (e w)) = ∑ w, ((bipartiteAdj Ω0 (e u) w : ℕ) : ℝ) * Sum.elim x y w from
      e.sum_comp fun w => ((bipartiteAdj Ω0 (e u) w : ℕ) : ℝ) * Sum.elim x y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases e u with i | j
    · simp [Fintype.sum_sum_type, bipartiteAdj, Ω0, ← hxy]
    · simp [Fintype.sum_sum_type, bipartiteAdj, Ω0, ← hyx]
  · obtain ⟨k, hk⟩ := exists_reach_all hc
    refine ⟨k, fun u w => ?_⟩
    have : (1 + bipartiteAdj Ω) ^ k = ((1 + bipartiteAdj Ω0) ^ k).submatrix e e := by
      have h1 : (1 + bipartiteAdj Ω) = (1 + bipartiteAdj Ω0).submatrix e e := by
        rw [hadj, ← Matrix.submatrix_one_equiv e]; rfl
      rw [h1]
      clear hk
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
      | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]
    rw [this]
    exact hk _ _

/-! ### Blow-up of a symmetric integer matrix -/

lemma card_val_lt {N m : ℕ} [NeZero N] (hm : m ≤ N) (g : ZMod N ≃ ZMod N) (c : ℝ) :
    ∑ t : ZMod N, (if (g t).val < m then c else 0) = m * c := by
  rw [g.sum_comp fun t => if t.val < m then c else 0, ← Finset.sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  change (univ.filter fun t : Fin (N + 1) => t.val < m).card = m
  rw [Fin.card_filter_val_lt, min_eq_right hm]

theorem realize_of_matrix {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Matrix V V ℕ) (hM : ∀ i j, M i j = M j i) (h2 : ∀ i j, 2 ≤ M i j)
    (v : V → ℝ) (hv : ∀ i, 0 < v i) {μ : ℝ} (hμ : 1 < μ)
    (heig : ∀ i, ∑ j, (M i j : ℝ) * v j = (μ + μ⁻¹) * v i) : ThurstonRealizes (μ ^ 2) := by
  obtain ⟨N, hN, hle⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ i j, M i j ≤ N := ⟨(∑ i, ∑ j, M i j) + 1, Nat.succ_ne_zero _, fun i j =>
    ((Finset.single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, M i j) (fun _ _ => Nat.zero_le _)
        (mem_univ i))).trans (Nat.le_succ _)⟩
  have : NeZero N := ⟨hN⟩
  let E : V × ZMod N → V × ZMod N → Prop := fun a b => (b.2 - a.2).val < M a.1 b.1
  let A := bipartiteAdj (Matrix.of fun i j => if E i j then 1 else 0)
  have e0 : ∀ (i j : V) (s : ZMod N), E (i, s) (j, s) := fun i j s => by
    simp only [E, sub_self, ZMod.val_zero]; have := h2 i j; omega
  have e1 : ∀ (i j : V) (s : ZMod N), E (i, s) (j, s + 1) := fun i j s => by
    simp only [E, add_sub_cancel_left]
    have := h2 i j; have := hle i j
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have fwd : ∀ a b, E a b → Reach A 1 (.inl a) (.inr b) := fun a b h =>
    reach_one (by simp [A, bipartiteAdj, h, Function.swap])
  have bwd : ∀ a b, E a b → Reach A 1 (.inr b) (.inl a) := fun a b h =>
    reach_one (by simp [A, bipartiteAdj, h, Function.swap])
  obtain ⟨i0⟩ := ‹Nonempty V›
  have up : ∀ n : ℕ, ∃ k, Reach A k (.inl (i0, 0)) (.inl (i0, (n : ZMod N))) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simpa using reach_zero _⟩
    | succ n ih =>
      rw [Nat.cast_succ]
      obtain ⟨k, hk⟩ := ih
      refine ⟨_, reach_trans (reach_trans hk (fwd _ _ (e1 i0 i0 _))) (bwd _ _ (e0 i0 i0 _))⟩
  have down : ∀ n : ℕ, ∃ k, Reach A k (.inl (i0, (n : ZMod N))) (.inl (i0, 0)) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simpa using reach_zero _⟩
    | succ n ih =>
      rw [Nat.cast_succ]
      obtain ⟨k, hk⟩ := ih
      refine ⟨_, reach_trans (reach_trans (fwd _ _ (e0 i0 i0 _)) (bwd _ _ (e1 i0 i0 _))) hk⟩
  have from0 : ∀ u, ∃ k, Reach A k (.inl (i0, 0)) u := by
    rintro (⟨i, s⟩ | ⟨i, s⟩)
    · obtain ⟨k, hk⟩ := up s.val
      rw [ZMod.natCast_zmod_val] at hk
      exact ⟨_, reach_trans (reach_trans hk (fwd _ _ (e0 i0 i0 s))) (bwd _ _ (e0 i i0 s))⟩
    · obtain ⟨k, hk⟩ := up s.val
      rw [ZMod.natCast_zmod_val] at hk
      exact ⟨_, reach_trans hk (fwd _ _ (e0 i0 i s))⟩
  have to0 : ∀ u, ∃ k, Reach A k u (.inl (i0, 0)) := by
    rintro (⟨i, s⟩ | ⟨i, s⟩)
    · obtain ⟨k, hk⟩ := down s.val
      rw [ZMod.natCast_zmod_val] at hk
      exact ⟨_, reach_trans (reach_trans (fwd _ _ (e0 i i0 s)) (bwd _ _ (e0 i0 i0 s))) hk⟩
    · obtain ⟨k, hk⟩ := down s.val
      rw [ZMod.natCast_zmod_val] at hk
      exact ⟨_, reach_trans (bwd _ _ (e0 i0 i s)) hk⟩
  refine package E (fun a => v a.1) (fun b => v b.1) hμ (fun _ => hv _) (fun _ => hv _) ?_ ?_ ?_
  · rintro ⟨i, s⟩
    rw [Fintype.sum_prod_type, ← heig]
    exact sum_congr rfl fun j _ => card_val_lt (hle i j) (Equiv.subRight s) (v j)
  · rintro ⟨j, t⟩
    rw [Fintype.sum_prod_type, ← heig]
    refine sum_congr rfl fun i _ => ?_
    rw [hM j i]
    exact card_val_lt (hle i j) (Equiv.subLeft t) (v i)
  · intro u w
    obtain ⟨k, hk⟩ := to0 u
    obtain ⟨l, hl⟩ := from0 w
    exact ⟨_, reach_trans hk hl⟩

end Fried.Pankau
