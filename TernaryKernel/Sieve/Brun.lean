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

public import TernaryKernel.Sieve.Mertens
public import TernaryKernel.Sieve.Weights

/-!
# The Brun sieve (Lemma 9) in abstract form
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib.Sv

open Finset Real

/-- All values of `f` on `P` lie in `[0, 1]`. -/
def InUnit (P : Finset ℕ) (f : ℕ → ℝ) : Prop := ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1

/-- `U` and `U - X` bracket the survival product, the excess `X` at `g` is at most a fraction
`δ` of `U`, and the total error is at most `E`. -/
structure Brackets (P : Finset ℕ) (g : ℕ → ℝ) (δ E : ℝ) (U X : Finset ℕ → ℝ) : Prop where
  upper : ∀ f, InUnit P f → surv P f ≤ ev P U f
  lower : ∀ f, InUnit P f → ev P U f - ev P X f ≤ surv P f
  excess : ev P X g ≤ δ * ev P U g
  error : err P U + err P X ≤ E

theorem Brackets.mono {P : Finset ℕ} {g : ℕ → ℝ} {δ E δ' E' : ℝ} {U X : Finset ℕ → ℝ}
    (h : Brackets P g δ E U X) (hg : InUnit P g) (hδ : δ ≤ δ') (hE : E ≤ E') :
    Brackets P g δ' E' U X :=
  ⟨h.upper, h.lower, h.excess.trans (mul_le_mul_of_nonneg_right hδ
    ((surv_nonneg fun p hp => (hg p hp).2).trans (h.upper g hg))), h.error.trans hE⟩

theorem brackets_empty (g : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) :
    Brackets ∅ g δ 1 (fun _ => 1) (fun _ => 0) where
  upper f _ := by simp [surv, ev_empty]
  lower f _ := by simp [surv, ev_empty]
  excess := by simpa [ev_empty]
  error := by simp [err, ev_empty]

theorem brackets_comb {B R : Finset ℕ} (hBR : Disjoint B R) {g : ℕ → ℝ} (hg : InUnit (B ∪ R) g)
    {δ₁ δ₂ E₁ E₂ : ℝ} {U₁ X₁ U₂ X₂ : Finset ℕ → ℝ}
    (h₁ : Brackets B g δ₁ E₁ U₁ X₁) (h₂ : Brackets R g δ₂ E₂ U₂ X₂) :
    Brackets (B ∪ R) g (δ₁ + δ₂) (E₁ * E₂) (comb B U₁ U₂)
      (fun J => comb B X₁ U₂ J + comb B U₁ X₂ J) := by
  have s₁ : ∀ f, InUnit (B ∪ R) f → InUnit B f := fun f hf p hp => hf p (mem_union_left _ hp)
  have s₂ : ∀ f, InUnit (B ∪ R) f → InUnit R f := fun f hf p hp => hf p (mem_union_right _ hp)
  have v₁ : ∀ f, InUnit B f → 0 ≤ surv B f := fun f hf => surv_nonneg fun p hp => (hf p hp).2
  have v₂ : ∀ f, InUnit R f → 0 ≤ surv R f := fun f hf => surv_nonneg fun p hp => (hf p hp).2
  have hs : ∀ f, surv (B ∪ R) f = surv B f * surv R f := fun f => prod_union hBR
  refine ⟨fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩
  · rw [ev_comb hBR, hs]
    exact mul_le_mul (h₁.upper f (s₁ f hf)) (h₂.upper f (s₂ f hf)) (v₂ f (s₂ f hf))
      ((v₁ f (s₁ f hf)).trans (h₁.upper f (s₁ f hf)))
  · rw [ev_comb hBR, ev_add, ev_comb hBR, ev_comb hBR, hs]
    have a1 := h₁.upper f (s₁ f hf)
    have a2 := h₂.upper f (s₂ f hf)
    have b1 := h₁.lower f (s₁ f hf)
    have b2 := h₂.lower f (s₂ f hf)
    have c1 := v₁ f (s₁ f hf)
    have c2 := v₂ f (s₂ f hf)
    set u1 := ev B U₁ f
    set u2 := ev R U₂ f
    set x1 := ev B X₁ f
    set x2 := ev R X₂ f
    set w1 := surv B f
    set w2 := surv R f
    have d1 : (u1 - w1) * u2 ≤ x1 * u2 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have d2 : w1 * (u2 - w2) ≤ u1 * x2 :=
      (mul_le_mul_of_nonneg_right a1 (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    linarith
  · rw [ev_comb hBR, ev_add, ev_comb hBR, ev_comb hBR]
    have a1 := (v₁ g (s₁ g hg)).trans (h₁.upper g (s₁ g hg))
    have a2 := (v₂ g (s₂ g hg)).trans (h₂.upper g (s₂ g hg))
    have d1 := mul_le_mul_of_nonneg_right h₁.excess a2
    have d2 := mul_le_mul_of_nonneg_left h₂.excess a1
    linarith
  · rw [err_comb hBR]
    have e := err_add_le (B ∪ R) (comb B X₁ U₂) (comb B U₁ X₂)
    rw [err_comb hBR, err_comb hBR] at e
    have n1 := err_nonneg B U₁
    have n2 := err_nonneg B X₁
    have n3 := err_nonneg R U₂
    have n4 := err_nonneg R X₂
    have m := mul_le_mul h₁.error h₂.error (by linarith) (by linarith [h₁.error])
    nlinarith [mul_nonneg n2 n4]

/-- Admissible sieve data below `z`. -/
def Admissible (z : ℝ) (P : Finset ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ (p : ℝ) < z ∧ 0 ≤ g p ∧ g p ≤ 2 / p

theorem Admissible.half {z : ℝ} {P : Finset ℕ} {g : ℕ → ℝ} (h : Admissible z P g) :
    ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2 := fun p hp => by
  obtain ⟨-, h5, -, h0, h2⟩ := h p hp
  have : (5 : ℝ) ≤ p := by exact_mod_cast h5
  exact ⟨h0, h2.trans (by rw [div_le_iff₀ (by linarith)]; linarith)⟩

theorem Admissible.unit {z : ℝ} {P : Finset ℕ} {g : ℕ → ℝ} (h : Admissible z P g) :
    InUnit P g := fun p hp => ⟨(h.half p hp).1, by linarith [(h.half p hp).2]⟩

/-- Choice of the initial truncation parameter. -/
theorem exists_truncation : ∃ t₀ : ℕ, ∀ i : ℕ,
    (90 : ℝ) ^ (2 * (t₀ + i) + 1) / (2 * (t₀ + i) + 1).factorial ≤
      1 / 8 * (1 / 2) ^ i * exp (-(2 * 90)) := by
  obtain ⟨t₀, ht⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1 / 8 * exp (-(2 * 90)) / exp 180 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (exp_pos _)] at ht
  refine ⟨t₀, fun i => ?_⟩
  set m := 2 * (t₀ + i) + 1 with hm
  have h1 := pow_div_factorial_le_exp (180 : ℝ) (by norm_num) m
  have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ (t₀ + i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc (90 : ℝ) ^ m / m.factorial = (180 : ℝ) ^ m / m.factorial * (1 / 2) ^ m := by
        rw [div_mul_eq_mul_div, ← mul_pow]; norm_num
    _ ≤ exp 180 * (1 / 2) ^ (t₀ + i) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (1 / 2) ^ t₀ * exp 180 * (1 / 2) ^ i := by rw [pow_add]; ring
    _ ≤ 1 / 8 * exp (-(2 * 90)) * (1 / 2) ^ i :=
        mul_le_mul_of_nonneg_right ht.le (by positivity)
    _ = _ := by ring

theorem one_add_sum_le_sq {z : ℝ} (hz : 5 ≤ z) {B : Finset ℕ}
    (hB : ∀ p ∈ B, 5 ≤ p ∧ (p : ℝ) < z) : 1 + ∑ p ∈ B, (p : ℝ) ≤ z ^ 2 := by
  have hcard : B.card ≤ ⌈z⌉₊ - 5 := by
    rw [← Nat.card_Ico 5 ⌈z⌉₊]
    exact card_le_card fun p hp => mem_Ico.mpr ⟨(hB p hp).1, Nat.lt_ceil.mpr (hB p hp).2⟩
  have h5 : 5 ≤ ⌈z⌉₊ := by exact_mod_cast hz.trans (Nat.le_ceil z)
  have hc : (B.card : ℝ) ≤ z - 4 := by
    have : (B.card : ℝ) + 5 ≤ ⌈z⌉₊ := by exact_mod_cast (by omega : B.card + 5 ≤ ⌈z⌉₊)
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ z)]
  have hs : ∑ p ∈ B, (p : ℝ) ≤ B.card * z := by
    simpa using sum_le_card_nsmul B (fun p => (p : ℝ)) z fun p hp => (hB p hp).2.le
  nlinarith

theorem brackets_block {t₀ : ℕ} (ht : ∀ i : ℕ,
    (90 : ℝ) ^ (2 * (t₀ + i) + 1) / (2 * (t₀ + i) + 1).factorial ≤
      1 / 8 * (1 / 2) ^ i * exp (-(2 * 90)))
    (i : ℕ) {z : ℝ} (hz : 5 < z) {B : Finset ℕ} {g : ℕ → ℝ} (hB : Admissible z B g)
    (hlo : ∀ p ∈ B, √z ≤ p) :
    Brackets B g (1 / 8 * (1 / 2) ^ i) (z ^ (4 * (t₀ + i) + 2))
      (bonfC (2 * (t₀ + i))) (symC (2 * (t₀ + i) + 1)) where
  upper f hf := bonf_upper hf _
  lower f hf := bonf_lower hf _
  excess := by
    have hs2 : √z ^ 2 = z := sq_sqrt (by linarith)
    have hs : 2 ≤ √z := le_sqrt_of_sq_le (by linarith)
    have hmass : ∑ p ∈ B, g p ≤ 90 :=
      (sum_le_sum fun p hp => (hB p hp).2.2.2.2).trans
        (sum_two_div_primes_le hs B fun p hp => ⟨(hB p hp).1, hlo p hp, by
          rw [hs2]; exact (hB p hp).2.2.1.le⟩)
    have h0 : ∀ p ∈ B, 0 ≤ g p := fun p hp => (hB p hp).2.2.2.1
    have hv : exp (-(2 * 90)) ≤ ev B (bonfC (2 * (t₀ + i))) g :=
      ((exp_le_exp.mpr (by linarith)).trans (exp_le_prod_one_sub B g hB.half)).trans
        (bonf_upper hB.unit _)
    have hx : ev B (symC (2 * (t₀ + i) + 1)) g ≤
        (90 : ℝ) ^ (2 * (t₀ + i) + 1) / (2 * (t₀ + i) + 1).factorial := by
      rw [le_div_iff₀' (by positivity)]
      exact (factorial_mul_sym_le h0 _).trans (pow_le_pow_left₀ (sum_nonneg h0) hmass _)
    exact (hx.trans (ht i)).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  error := by
    refine (err_block_le B _).trans ?_
    rw [show 4 * (t₀ + i) + 2 = 2 * (2 * (t₀ + i) + 1) by ring, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (one_add_sum_le_sq hz.le fun p hp => ⟨(hB p hp).2.1, (hB p hp).2.2.1⟩) _

theorem exists_brackets {t₀ : ℕ} (ht : ∀ i : ℕ,
    (90 : ℝ) ^ (2 * (t₀ + i) + 1) / (2 * (t₀ + i) + 1).factorial ≤
      1 / 8 * (1 / 2) ^ i * exp (-(2 * 90)))
    (g : ℕ → ℝ) (n : ℕ) : ∀ (i : ℕ) (z : ℝ) (P : Finset ℕ), 1 ≤ z → log z ≤ 2 ^ n →
      Admissible z P g →
      ∃ U X, Brackets P g (1 / 4 * (1 / 2) ^ i) (z ^ (8 * (t₀ + i) + 12)) U X := by
  have base : ∀ (i : ℕ) (z : ℝ) (P : Finset ℕ), 1 ≤ z → z ≤ 5 → Admissible z P g →
      ∃ U X, Brackets P g (1 / 4 * (1 / 2) ^ i) (z ^ (8 * (t₀ + i) + 12)) U X := by
    intro i z P hz hz5 hP
    have : P = ∅ := eq_empty_of_forall_notMem fun p hp => by
      have : (5 : ℝ) ≤ p := by exact_mod_cast (hP p hp).2.1
      linarith [(hP p hp).2.2.1]
    subst this
    exact ⟨_, _, (brackets_empty g _ (by positivity)).mono hP.unit le_rfl (one_le_pow₀ hz)⟩
  induction n with
  | zero =>
    intro i z P hz hl hP
    refine base i z P hz ?_ hP
    rw [pow_zero, log_le_iff_le_exp (by linarith)] at hl
    linarith [exp_one_lt_d9]
  | succ n ih =>
    intro i z P hz hl hP
    rcases le_or_gt z 5 with h5 | h5
    · exact base i z P hz h5 hP
    have hs2 : √z ^ 2 = z := sq_sqrt (by linarith)
    have hs : 2 ≤ √z := le_sqrt_of_sq_le (by linarith)
    have hls : log √z ≤ 2 ^ n := by
      rw [log_sqrt (by linarith)]; rw [pow_succ] at hl; linarith
    set B := P.filter fun p : ℕ => √z ≤ (p : ℝ) with hBdef
    set R := P.filter fun p : ℕ => ¬ √z ≤ (p : ℝ) with hRdef
    have hU : B ∪ R = P := filter_union_filter_not_eq _ _
    have hD : Disjoint B R := disjoint_filter.mpr fun _ _ h h' => h' h
    have hB : Admissible z B g := fun p hp => hP p (mem_filter.mp hp).1
    have hR : Admissible √z R g := fun p hp => by
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨a, b, -, c, d⟩ := hP p hp1
      exact ⟨a, b, not_le.mp hp2, c, d⟩
    obtain ⟨U, X, hRX⟩ := ih (i + 1) √z R (by linarith) hls hR
    have hblk := brackets_block ht i h5 hB fun p hp => (mem_filter.mp hp).2
    rw [← hU] at hP ⊢
    refine ⟨_, _, (brackets_comb hD hP.unit hblk hRX).mono hP.unit (le_of_eq ?_) (le_of_eq ?_)⟩
    · rw [pow_succ]; ring
    · rw [show 8 * (t₀ + (i + 1)) + 12 = 2 * (4 * (t₀ + i) + 10) by ring, pow_mul, hs2,
        ← pow_add]
      congr 1; ring

/-- The indicator of `bad p x`. -/
noncomputable def ind {α : Type*} (bad : ℕ → α → Prop) (x : α) (p : ℕ) : ℝ :=
  open Classical in if bad p x then 1 else 0

theorem ind_unit {α : Type*} (bad : ℕ → α → Prop) (x : α) (P : Finset ℕ) : InUnit P (ind bad x) :=
  fun p _ => by unfold ind; split_ifs <;> norm_num

theorem prod_ind {α : Type*} (bad : ℕ → α → Prop) (x : α) (J : Finset ℕ)
    [Decidable (∀ p ∈ J, bad p x)] :
    ∏ p ∈ J, ind bad x p = if ∀ p ∈ J, bad p x then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun p hp => by simp [ind, h p hp]
  · push Not at h
    obtain ⟨p, hp, hn⟩ := h
    exact prod_eq_zero hp (by simp [ind, hn])

theorem surv_ind {α : Type*} (bad : ℕ → α → Prop) (x : α) (J : Finset ℕ)
    [Decidable (∀ p ∈ J, ¬ bad p x)] :
    surv J (ind bad x) = if ∀ p ∈ J, ¬ bad p x then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun p hp => by simp [ind, h p hp]
  · push Not at h
    obtain ⟨p, hp, hn⟩ := h
    exact prod_eq_zero hp (by simp [ind, hn])

/-- Comparing the total of a weight over a finite set with its expected value. -/
theorem abs_sum_ev_sub_le {α : Type*} (S : Finset α) (P : Finset ℕ) (bad : ℕ → α → Prop)
    [∀ p x, Decidable (bad p x)] (g : ℕ → ℝ) (Y E : ℝ)
    (hcount : ∀ J ⊆ P, |((S.filter fun x => ∀ p ∈ J, bad p x).card : ℝ) - Y * ∏ p ∈ J, g p| ≤
      E * ∏ p ∈ J, (p : ℝ))
    (c : Finset ℕ → ℝ) :
    |(∑ x ∈ S, ev P c (ind bad x)) - Y * ev P c g| ≤ E * err P c := by
  have : (∑ x ∈ S, ev P c (ind bad x)) - Y * ev P c g = ∑ J ∈ P.powerset,
      c J * (((S.filter fun x => ∀ p ∈ J, bad p x).card : ℝ) - Y * ∏ p ∈ J, g p) := by
    unfold ev
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun J _ => ?_
    rw [← mul_sum, natCast_card_filter]
    simp only [prod_ind]
    ring
  rw [this, err, ev, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J hJ => ?_)
  rw [abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hcount J (mem_powerset.mp hJ)) (abs_nonneg _)

/-- **Brun's sieve** (Lemma 9), in abstract form. The elements of `S` are sifted by the
conditions `bad p`, of density `g p ≤ 2 / p`, for primes `p ∈ [5, w)`. If the number of elements
satisfying all conditions in `J ⊆ P` is `Y ∏_J g` up to an error `E ∏_J p`, then the number of
survivors is `Y V` up to `Y V / 2 + E w ^ κ`, where `V = ∏_P (1 - g p)`. -/
theorem brun_sieve : ∃ κ : ℕ, 1 ≤ κ ∧
    ∀ {α : Type} (w : ℝ) (S : Finset α) (Y E : ℝ) (P : Finset ℕ) (bad : ℕ → α → Prop)
      [∀ p x, Decidable (bad p x)] (g : ℕ → ℝ),
      5 ≤ w → 0 ≤ Y → 0 ≤ E → (∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ (p : ℝ) < w) →
      (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 2 / p) →
      (∀ J ⊆ P, |((S.filter fun x => ∀ p ∈ J, bad p x).card : ℝ) - Y * ∏ p ∈ J, g p| ≤
        E * ∏ p ∈ J, (p : ℝ)) →
      |((S.filter fun x => ∀ p ∈ P, ¬ bad p x).card : ℝ) - Y * ∏ p ∈ P, (1 - g p)| ≤
        Y * (∏ p ∈ P, (1 - g p)) / 2 + E * w ^ κ := by
  obtain ⟨t₀, ht⟩ := exists_truncation
  refine ⟨8 * t₀ + 13, by omega, ?_⟩
  intro α w S Y E P bad _ g hw hY hE0 hP hg hcount
  have hadm : Admissible w P g := fun p hp =>
    ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2, hg p hp⟩
  have hl : log w ≤ 2 ^ ⌈w⌉₊ := by
    have : (⌈w⌉₊ : ℝ) ≤ 2 ^ ⌈w⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith [log_le_self (by linarith : 0 ≤ w), Nat.le_ceil w]
  obtain ⟨U, X, h⟩ := exists_brackets ht g ⌈w⌉₊ 0 w P (by linarith) hl hadm
  simp only [pow_zero, mul_one, add_zero] at h
  have hu := hadm.unit
  have hV0 : 0 ≤ surv P g := surv_nonneg fun p hp => (hu p hp).2
  have h1 := h.upper g hu
  have h2 := h.lower g hu
  have h3 := h.excess
  have hE := mul_le_mul_of_nonneg_left h.error hE0
  have e1 := mul_nonneg hE0 (err_nonneg P U)
  have e2 := mul_nonneg hE0 (err_nonneg P X)
  have e3 := mul_le_mul_of_nonneg_left (err_sub_le P U X) hE0
  have a1 := abs_le.mp (abs_sum_ev_sub_le S P bad g Y E hcount U)
  have a2 := abs_le.mp (abs_sum_ev_sub_le S P bad g Y E hcount fun J => U J - X J)
  simp only [ev_sub, sum_sub_distrib] at a2
  have hcountS : ((S.filter fun x => ∀ p ∈ P, ¬ bad p x).card : ℝ) =
      ∑ x ∈ S, surv P (ind bad x) := by
    rw [natCast_card_filter]; simp only [surv_ind]
  have s1 : ∑ x ∈ S, surv P (ind bad x) ≤ ∑ x ∈ S, ev P U (ind bad x) :=
    sum_le_sum fun x _ => h.upper _ (ind_unit bad x P)
  have s2 : (∑ x ∈ S, ev P U (ind bad x)) - ∑ x ∈ S, ev P X (ind bad x) ≤
      ∑ x ∈ S, surv P (ind bad x) := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun x _ => h.lower _ (ind_unit bad x P)
  have hpow : 2 * w ^ (8 * t₀ + 12) ≤ w ^ (8 * t₀ + 13) := by
    rw [pow_succ w (8 * t₀ + 12)]
    have : 0 ≤ w ^ (8 * t₀ + 12) := by positivity
    nlinarith
  have hpow' := mul_le_mul_of_nonneg_left hpow hE0
  have m1 : Y * ev P U g ≤ Y * (3 / 2 * surv P g) :=
    mul_le_mul_of_nonneg_left (by linarith) hY
  have m2 : Y * (1 / 2 * surv P g) ≤ Y * (ev P U g - ev P X g) :=
    mul_le_mul_of_nonneg_left (by linarith) hY
  rw [hcountS]
  change |_ - Y * surv P g| ≤ Y * surv P g / 2 + _
  rw [abs_le]
  constructor <;> linarith

end PlaneLib.Sv
