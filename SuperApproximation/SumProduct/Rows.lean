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

public import SuperApproximation.SumProduct.Loop

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Real (exp log)
open VF (red rep)

/-! # Choosing realizable forms -/

/-- Counting over tuples by varying one coordinate. -/
theorem cnt_pi_le {X : Type*} [Fintype X] [Nonempty X] {k : ℕ} (l : Fin k)
    (Q : (Fin k → X) → Prop) (c : ℝ)
    (h : ∀ t, cnt (fun ω => Q (Function.update t l ω)) ≤ c * Fintype.card X) :
    cnt Q ≤ c * Fintype.card (Fin k → X) := by
  let e : (Fin k → X) × X ≃ (Fin k → X) × X :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 l p.2, p.1 l)) fun p => by simp
  have h1 : ∑ t : Fin k → X, cnt (fun ω => Q (Function.update t l ω)) =
      Fintype.card X * cnt Q := by
    have : cnt (fun p : (Fin k → X) × X => Q p.1) = Fintype.card X * cnt Q := by
      rw [cnt, Fintype.sum_prod_type, cnt, mul_sum]; simp
    rw [← this, ← cnt_equiv e]
    unfold cnt; rw [Fintype.sum_prod_type]; rfl
  have h2 := sum_le_sum fun t (_ : t ∈ univ) => h t
  rw [h1, sum_const, card_univ, nsmul_eq_mul] at h2
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hX
  linarith

theorem exists_keep'' {X κ : Type*} [Fintype X] [Nonempty X] (J : Finset κ) (w : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (Q : X → κ → Prop) (c : ℝ)
    (h : ∀ i ∈ J, c * Fintype.card X ≤ cnt (Q · i)) :
    ∃ x, ∃ J' ⊆ J, c * ∑ i ∈ J, w i ≤ ∑ i ∈ J', w i ∧ ∀ i ∈ J', Q x i :=
  let ⟨x, hx⟩ := exists_keep' J w hw Q c h
  ⟨x, _, filter_subset _ _, hx, fun _ hi => (mem_filter.1 hi).2⟩

theorem cnt_add_not {X : Type*} [Fintype X] (Q : X → Prop) :
    cnt Q + cnt (fun x => ¬ Q x) = Fintype.card X := by
  rw [cnt, cnt, ← sum_add_distrib]
  have : ∀ x, ind (Q x) + ind (¬ Q x) = 1 := fun x => by unfold ind; split_ifs <;> simp_all
  simp [this]

namespace VF
variable {L : Type} [Field L] (V : VF L) {k r : ℕ}

theorem d_vol0 {C Y : Fin r → Fin k → L} (hC : ∀ j, V.DV 0 (C j)) (hY : ∀ j, V.DV 0 (Y j)) :
    V.D 0 (vol C Y) := by simpa using V.d_vol hC 0 hY

theorem dv_update {C : Fin r → Fin k → L} (hC : ∀ j, V.DV 0 (C j)) (j : Fin r)
    {c : Fin k → L} (hc : V.DV 0 c) : ∀ j', V.DV 0 (Function.update C j c j') := fun j' => by
  by_cases e : j' = j
  · subst e; simpa using hc
  · rw [Function.update_of_ne e]; exact hC j'

theorem dv_cons {Y : Fin r → Fin k → L} (hY : ∀ j, V.DV 0 (Y j)) {c : Fin k → L}
    (hc : V.DV 0 c) : ∀ j, V.DV 0 ((Fin.cons c Y : Fin (r + 1) → Fin k → L) j) :=
  fun j => Fin.cases hc hY j

theorem dv_cofV {C : Fin (r + 1) → Fin k → L} {Y : Fin r → Fin k → L}
    (hC : ∀ j, V.DV 0 (C j)) (hY : ∀ j, V.DV 0 (Y j)) : V.DV 0 (cofV C Y) :=
  fun l => V.d_vol0 hC (V.dv_cons hY (V.dv_single l V.one))

theorem dv_cofC {C Y : Fin (r + 1) → Fin k → L}
    (hC : ∀ j, V.DV 0 (C j)) (hY : ∀ j, V.DV 0 (Y j)) (j : Fin (r + 1)) : V.DV 0 (cofC C Y j) :=
  fun l => V.d_vol0 (V.dv_update hC j (V.dv_single l V.one)) hY

end VF

theorem cofC_self {R : Type*} [CommRing R] {k r : ℕ} (C Y : Fin (r + 1) → Fin k → R)
    (j : Fin (r + 1)) : cofC C Y j ⬝ᵥ C j = vol C Y := by
  rw [← vol_update, Function.update_eq_self]

theorem dot_update {R : Type*} [CommRing R] {k : ℕ} (w : Fin k → R) (c : Fin k → R) (l : Fin k)
    (z : R) : w ⬝ᵥ Function.update c l z = w ⬝ᵥ Function.update c l 0 + w l * z := by
  rw [dotProduct, dotProduct, ← add_sum_erase _ _ (mem_univ l),
    ← add_sum_erase _ (fun j => w j * Function.update c l 0 j) (mem_univ l)]
  have : ∑ j ∈ univ.erase l, w j * Function.update c l z j =
      ∑ j ∈ univ.erase l, w j * Function.update c l 0 j :=
    sum_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
  rw [this]; simp; ring

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] {S : Sys ι Ω E} {k : ℕ}

/-- A random realizable vector. -/
def rv (ω₀ : Ω) (t : Fin k → Ω) : S.GV k := S.tv k t - S.tv k fun _ => ω₀

theorem rv_int (ω₀ : Ω) (t : Fin k → Ω) (i : ι) : (S.V i).DV 0 (rv (S := S) ω₀ t i) :=
  (S.V i).dv_sub (tv_int _ i) (tv_int _ i)

theorem rv_rl (ω₀ : Ω) (t : Fin k → Ω) : S.RlV 1 1 (rv ω₀ t) := fun j => Rl.diff _ _

theorem rv_update (ω₀ : Ω) (t : Fin k → Ω) (l : Fin k) (ω : Ω) (i : ι) :
    rv (S := S) ω₀ (Function.update t l ω) i =
      Function.update (rv (S := S) ω₀ t i) l (S.y ω i - S.y ω₀ i) := by
  funext j
  by_cases e : j = l
  · subst e; simp [rv, tv]
  · simp [rv, tv, e]

/-- One selection step. -/
theorem select [Nonempty Ω] {β ε : ℝ} {N : ι → ℕ} (h : S.NC β N) (s : ι → ℕ)
    (hs : ∀ i, s i ≤ N i) (J : Finset ι) (hε : ∀ i ∈ J, exp (-β * (s i * (S.P i).lp)) ≤ ε)
    (w : S.GV k) (v : ι → ℤ) (hw : ∀ i ∈ J, ¬ (S.V i).DV (v i) (w i)) :
    ∃ c : S.GV k, (∀ i, (S.V i).DV 0 (c i)) ∧ S.RlV 1 1 c ∧
      ∃ J' ⊆ J, (1 - ε) * S.wt J ≤ S.wt J' ∧
        ∀ i ∈ J', ¬ (S.V i).D (v i + s i) (w i ⬝ᵥ c i) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  obtain ⟨t, J', hJ', ht, hQ⟩ := exists_keep'' J S.w S.w_nonneg
    (fun t i => ¬ (S.V i).D (v i + s i) (w i ⬝ᵥ rv (S := S) ω₀ t i)) (1 - ε) fun i hi => by
    obtain ⟨l, hl⟩ := (S.V i).exists_not_dv (hw i hi)
    obtain ⟨v', hv'⟩ := (S.V i).exists_ex ((S.V i).ne_zero hl)
    have hle : v' < v i := lt_of_not_ge fun h => hl ((S.V i).mono hv'.1 h)
    have hc := cnt_pi_le l (fun t => (S.V i).D (v i + s i) (w i ⬝ᵥ rv (S := S) ω₀ t i)) ε
      fun t => by
        set o := w i ⬝ᵥ Function.update (rv (S := S) ω₀ t i) l 0
        refine le_trans (cnt_mono (Q' := fun ω => (S.V i).D (s i)
          (S.y ω i - (S.y ω₀ i - (w i l)⁻¹ * o))) fun ω hω => ?_) ?_
        · rw [rv_update, dot_update] at hω
          have h1 : (S.V i).D (v' + s i) (w i l * (S.y ω i - (S.y ω₀ i - (w i l)⁻¹ * o))) := by
            convert (S.V i).mono hω (show v' + s i ≤ v i + s i by omega) using 1
            rw [show S.y ω i - (S.y ω₀ i - (w i l)⁻¹ * o) = (S.y ω i - S.y ω₀ i) + (w i l)⁻¹ * o
              by ring, mul_add, mul_inv_cancel_left₀ ((S.V i).ne_zero hl), add_comm]
          exact ((S.V i).ex_mul_iff hv').1 h1
        · rw [cnt_eq]
          exact (h.one i (hs i) _).trans
            (mul_le_mul_of_nonneg_right (hε i hi) (Nat.cast_nonneg _))
    have := cnt_add_not (fun t => (S.V i).D (v i + s i) (w i ⬝ᵥ rv (S := S) ω₀ t i))
    linarith
  exact ⟨rv ω₀ t, rv_int ω₀ t, rv_rl ω₀ t, J', hJ', ht, hQ⟩

end Sys


theorem geom_step {ε w₀ w₁ w₂ : ℝ} {t : ℕ} (hε : ε ≤ 1) (hε0 : 0 ≤ ε) (h0 : 0 ≤ w₀)
    (h1 : (1 - t * ε) * w₀ ≤ w₁) (h2 : (1 - ε) * w₁ ≤ w₂) :
    (1 - (t + 1 : ℕ) * ε) * w₀ ≤ w₂ := by
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - ε by linarith)
  have : 0 ≤ (t : ℝ) * ε * ε * w₀ := by positivity
  push_cast; nlinarith

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] {S : Sys ι Ω E} {k r : ℕ}
  [Nonempty Ω] {β ε : ℝ} {N : ι → ℕ}

/-- The hypotheses of the selection. -/
structure SelH (S : Sys ι Ω E) (β ε : ℝ) (N s : ι → ℕ) (J : Finset ι) : Prop where
  nc : S.NC β N
  hs : ∀ i, s i ≤ N i
  hε : ∀ i ∈ J, exp (-β * (s i * (S.P i).lp)) ≤ ε
  ε0 : 0 ≤ ε
  ε1 : ε ≤ 1

variable {s : ι → ℕ} {J : Finset ι}

theorem SelH.mono {J' : Finset ι} (H : S.SelH β ε N s J) (h : J' ⊆ J) : S.SelH β ε N s J' :=
  ⟨H.nc, H.hs, fun i hi => H.hε i (h hi), H.ε0, H.ε1⟩

/-- The rows chosen so far, completed by `C₀`. -/
def mix (t : ℕ) (Cg : Fin (r + 1) → S.GV k) (C₀ : ∀ i, Fin (r + 1) → Fin k → (S.P i).L) (i : ι) :
    Fin (r + 1) → Fin k → (S.P i).L := fun j => if (j : ℕ) < t then Cg j i else C₀ i j

theorem mix_update (t : ℕ) (ht : t < r + 1) (Cg : Fin (r + 1) → S.GV k)
    (C₀ : ∀ i, Fin (r + 1) → Fin k → (S.P i).L) (c : S.GV k) (i : ι) :
    mix (t + 1) (Function.update Cg ⟨t, ht⟩ c) C₀ i =
      Function.update (mix t Cg C₀ i) ⟨t, ht⟩ (c i) := by
  funext j
  by_cases e : j = ⟨t, ht⟩
  · subst e; simp [mix]
  · have : (j : ℕ) ≠ t := fun h => e (Fin.ext h)
    rw [Function.update_of_ne e]
    simp only [mix, Function.update_of_ne e]
    by_cases h : (j : ℕ) < t
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- Replacing the rows one by one. -/
theorem select_rows (H : S.SelH β ε N s J) (Y : ∀ i, Fin (r + 1) → Fin k → (S.P i).L)
    (C₀ : ∀ i, Fin (r + 1) → Fin k → (S.P i).L) (v : ι → ℤ)
    (hY : ∀ i, ∀ j, (S.V i).DV 0 (Y i j)) (hC : ∀ i, ∀ j, (S.V i).DV 0 (C₀ i j))
    (hv : ∀ i ∈ J, ¬ (S.V i).D (v i) (vol (C₀ i) (Y i))) (t : ℕ) (ht : t ≤ r + 1) :
    ∃ (Cg : Fin (r + 1) → S.GV k), (∀ j : Fin (r + 1), (j : ℕ) < t → S.RlV 1 1 (Cg j)) ∧
      (∀ i j, (S.V i).DV 0 (mix t Cg C₀ i j)) ∧
      ∃ J' ⊆ J, (1 - t * ε) * S.wt J ≤ S.wt J' ∧
        ∀ i ∈ J', ¬ (S.V i).D (v i + t * s i) (vol (mix t Cg C₀ i) (Y i)) := by
  induction t with
  | zero => exact ⟨0, fun j h => absurd h (Nat.not_lt_zero _), fun i => by
      rw [show mix 0 0 C₀ i = C₀ i from funext fun j => by simp [mix]]; exact hC i, J,
      subset_rfl, by simp, fun i hi => by
        rw [show mix 0 0 C₀ i = C₀ i from funext fun j => by simp [mix]]; simpa using hv i hi⟩
  | succ t ih =>
    obtain ⟨Cg, h1, h2, J', hJ', h3, h4⟩ := ih (by omega)
    let j : Fin (r + 1) := ⟨t, ht⟩
    obtain ⟨c, hc0, hc1, J'', hJ'', h5, h6⟩ := select H.nc s H.hs J' (H.mono hJ').hε
      (fun i => cofC (mix t Cg C₀ i) (Y i) j) (fun i => v i + t * s i) fun i hi h =>
        h4 i hi (by rw [← cofC_self _ _ j]; exact (S.V i).dot h (h2 i j) (by simp))
    refine ⟨Function.update Cg j c, fun j' hj' => ?_, fun i => ?_, J'', hJ''.trans hJ',
      geom_step H.ε1 H.ε0 (S.wt_nonneg J) h3 h5, fun i hi => ?_⟩
    · by_cases e : j' = j
      · subst e; simpa using hc1
      · rw [Function.update_of_ne e]
        exact h1 j' (lt_of_le_of_ne (by omega) fun h => e (Fin.ext h))
    · rw [mix_update]; exact (S.V i).dv_update (h2 i) j (hc0 i)
    · rw [mix_update, vol_update]
      convert h6 i hi using 2; push_cast; ring

/-- A padding factor of degree `t + 1`. -/
theorem select_pad (H : S.SelH β ε N s J) (l : Fin k) (t : ℕ) :
    ∃ pad : S.Gl, (∀ i, (S.V i).D 0 (pad i)) ∧ S.Rl (t + 1) (2 ^ t) pad ∧
      ∃ J' ⊆ J, (1 - (t + 1 : ℕ) * ε) * S.wt J ≤ S.wt J' ∧
        ∀ i ∈ J', ¬ (S.V i).D (1 + (t + 1 : ℕ) * s i) (pad i) := by
  have one : ∀ J' ⊆ J, ∃ c : S.Gl, (∀ i, (S.V i).D 0 (c i)) ∧ S.Rl 1 1 c ∧
      ∃ J'' ⊆ J', (1 - ε) * S.wt J' ≤ S.wt J'' ∧ ∀ i ∈ J'', ¬ (S.V i).D (1 + s i) (c i) := by
    intro J' hJ'
    obtain ⟨c, hc0, hc1, J'', h1, h2, h3⟩ := select H.nc s H.hs J' (H.mono hJ').hε
      (fun _ => Pi.single l 1) (fun _ => 1) fun i _ h => (S.V i).not_one (by simpa using h l)
    exact ⟨fun i => c i l, fun i => hc0 i l, hc1 l, J'', h1, h2, fun i hi => by
      simpa using h3 i hi⟩
  induction t with
  | zero =>
    obtain ⟨c, h1, h2, J', h3, h4, h5⟩ := one J subset_rfl
    exact ⟨c, h1, by simpa using h2, J', h3, by simpa using h4, by simpa using h5⟩
  | succ t ih =>
    obtain ⟨pad, h1, h2, J', hJ', h3, h4⟩ := ih
    obtain ⟨c, c1, c2, J'', hJ'', h5, h6⟩ := one J' hJ'
    refine ⟨pad * c, fun i => (S.V i).mul' (h1 i) (c1 i) le_rfl,
      (h2.mul c2).cast rfl (le_of_eq (by ring)), J'', hJ''.trans hJ',
      geom_step H.ε1 H.ε0 (S.wt_nonneg J) h3 h5, fun i hi hd => ?_⟩
    obtain ⟨v₁, -, e₁, x₁⟩ := (S.V i).exists_ex_of (h1 i) (h4 i (hJ'' hi))
    obtain ⟨v₂, -, e₂, x₂⟩ := (S.V i).exists_ex_of (c1 i) (h6 i hi)
    refine ((S.V i).ex_mul x₁ x₂).2 ((S.V i).mono hd ?_)
    push_cast at e₁ ⊢
    linarith

end Sys


/-- The size of the form. -/
def formW (k m M : ℕ) : ℕ :=
  2 * 2 ^ (2 * k) * ((k + 1).factorial * (2 ^ k * (k * (2 * 1 * (m + M))) ^ (k + 1)))

theorem volW_le {k r M : ℕ} (hr : r ≤ k) (w : Fin (r + 1) → ℕ) (hw : ∀ j, w j ≤ M) :
    Sys.Rl.volW k w ≤ (k + 1).factorial * (2 ^ k * (k * (2 * 1 * M)) ^ (k + 1)) := by
  unfold Sys.Rl.volW Ex.detW
  have h1 : ∏ j, k * (2 * 1 * w j) ≤ (k * (2 * 1 * M)) ^ (r + 1) := by
    simpa using prod_le_pow_card univ (fun j => k * (2 * 1 * w j)) (k * (2 * 1 * M))
      fun j _ => by gcongr; exact hw j
  rcases Nat.eq_zero_or_pos (k * (2 * 1 * M)) with h0 | h0
  · rw [h0, zero_pow (by omega)] at h1
    rw [Nat.le_zero.1 h1]; simp
  exact Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by norm_num) hr) (h1.trans (Nat.pow_le_pow_right h0 (by omega))))

theorem lin_step {ε A B w₀ w₁ w₂ : ℝ} (hB : 0 ≤ B * ε) (hA : 0 ≤ A * ε) (h0 : 0 ≤ w₀)
    (h2' : 0 ≤ w₂) (h1 : (1 - A * ε) * w₀ ≤ w₁) (h2 : (1 - B * ε) * w₁ ≤ w₂) :
    (1 - (A + B) * ε) * w₀ ≤ w₂ := by
  rcases le_total (B * ε) 1 with h | h
  · have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - B * ε by linarith)
    have : 0 ≤ B * ε * (A * ε) * w₀ := by positivity
    nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ (A + B) * ε - 1 by nlinarith) h0]

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] {S : Sys ι Ω E} {k r : ℕ}
  [Nonempty Ω] {β ε : ℝ} {N s : ι → ℕ} {J : Finset ι}

/-- **The form.** A global linear form `lam`, realizable on realizable vectors with fixed
degree `2k+3`. -/
theorem exists_form (H : S.SelH β ε N s J) (l₀ : Fin k) (hr : r ≤ k) {M : ℕ}
    (Y : Fin r → S.GV k) (hY : ∀ j, S.RlV 1 M (Y j)) (hY0 : ∀ j i, (S.V i).DV 0 (Y j i))
    (x : S.GV k) (hx0 : ∀ i, (S.V i).DV 0 (x i)) (g : ι → ℤ)
    (C₀ : ∀ i, Fin (r + 1) → Fin k → (S.P i).L) (hC₀ : ∀ i j, (S.V i).DV 0 (C₀ i j))
    (hv₀ : ∀ i ∈ J, ¬ (S.V i).D (g i + 1) (vol (C₀ i) (Fin.cons (x i) fun j => Y j i))) :
    ∃ lam : S.GV k,
      (∀ m z, S.RlV 1 m z → S.Rl (2 * k + 3) (formW k m M) fun i => lam i ⬝ᵥ z i) ∧
      ∃ J' ⊆ J, (1 - (2 * k + 2 : ℕ) * ε) * S.wt J ≤ S.wt J' ∧
        ∀ i ∈ J', (∀ (b : ℤ) z, (∀ C, (∀ j, (S.V i).DV 0 (C j)) →
            (S.V i).D b (vol C (Fin.cons z fun j => Y j i))) → (S.V i).D b (lam i ⬝ᵥ z)) ∧
          ¬ (S.V i).D (g i + 1 + (2 * k + 2 : ℕ) * s i) (lam i ⬝ᵥ x i) := by
  obtain ⟨Cg, hCg, hmix, J₁, hJ₁, hw₁, hv₁⟩ := select_rows H
    (fun i => Fin.cons (x i) fun j => Y j i) C₀ (fun i => g i + 1)
    (fun i => (S.V i).dv_cons (fun j => hY0 j i) (hx0 i)) hC₀ hv₀ (r + 1) le_rfl
  have emix : ∀ i, mix (r + 1) Cg C₀ i = fun j => Cg j i := fun i =>
    funext fun j => ite_eq_left j.2
  simp only [emix] at hmix hv₁
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨pad, hp0, hp1, J₂, hJ₂, hw₂, hv₂⟩ := select_pad (H.mono hJ₁) l₀ (2 * q)
  have e : (r + 1) + (2 * q + 1) ≤ 2 * (r + q) + 2 := by omega
  refine ⟨fun i => pad i • cofV (fun j => Cg j i) fun j => Y j i, fun m z hz => ?_, J₂,
    hJ₂.trans hJ₁, ?_, fun i hi => ⟨fun b z hz => ?_, fun hd => ?_⟩⟩
  · have hvol := Rl.gvol Cg (Fin.cons z Y) (fun _ => 1) (Fin.cons m fun _ => M)
      (fun j => hCg j j.2) fun j => Fin.cases hz hY j
    have := hp1.mul hvol
    have e' : (fun i => (pad i • cofV (fun j => Cg j i) fun j => Y j i) ⬝ᵥ z i) =
        pad * fun i => vol (fun j => Cg j i) fun j => (Fin.cons z Y : Fin (r + 1) → S.GV (r + q)) j i :=
      funext fun i => by
        rw [Pi.mul_apply, cons_apply, vol_cons, smul_dotProduct]; rfl
    beta_reduce
    rw [e']
    refine this.cast (by simp; omega) ?_
    unfold formW
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (n := 2) (by norm_num)
      (show 2 * q ≤ 2 * (r + q) by omega))) (volW_le hr _ fun j => Fin.cases (by simp) (fun _ => by simp) j)
  · have hε0 := H.ε0
    refine le_trans ?_ (lin_step (by positivity) (by positivity) (S.wt_nonneg J)
      (S.wt_nonneg J₂) hw₁ hw₂)
    rw [← Nat.cast_add]
    have := S.wt_nonneg J
    gcongr
  · rw [smul_dotProduct, smul_eq_mul, ← vol_cons]
    exact (S.V i).mul' (hp0 i) (hz _ (hmix i)) (by simp)
  · rw [smul_dotProduct, smul_eq_mul, ← vol_cons] at hd
    obtain ⟨v₁, -, e₁, x₁⟩ := (S.V i).exists_ex_of (hp0 i) (hv₂ i hi)
    obtain ⟨v₂, -, e₂, x₂⟩ := (S.V i).exists_ex_of
      ((S.V i).d_vol0 (hmix i) ((S.V i).dv_cons (fun j => hY0 j i) (hx0 i))) (hv₁ i (hJ₂ hi))
    refine ((S.V i).ex_mul x₁ x₂).2 ((S.V i).mono hd ?_)
    have e3 : (((r + 1) + (2 * q + 1) : ℕ) : ℤ) * s i ≤ ((2 * (r + q) + 2 : ℕ) : ℤ) * s i := by
      exact_mod_cast Nat.mul_le_mul_right (s i) e
    push_cast at e₁ e₂ e3 ⊢; linarith

end Sys

end

end SumProduct
