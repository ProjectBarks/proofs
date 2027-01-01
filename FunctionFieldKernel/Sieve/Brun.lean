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

public import FunctionFieldKernel.Sieve.Weights

/-!
# Brun's sieve in abstract form

The sifting primes have an arbitrary type and real norms,
the mass of a block is bounded by a parameter, and the error for each set `J` of primes is
`E * ∏ q ∈ J, e q`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace BrunSieve

open Finset Real

set_option linter.unusedSectionVars false

variable {ι : Type*} [DecidableEq ι]

/-- All values of `f` on `P` lie in `[0, 1]`. -/
def InUnit (P : Finset ι) (f : ι → ℝ) : Prop := ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1

/-- `U` and `U - X` bracket the survival product, the excess `X` at `g` is at most a fraction
`δ` of `U`, and the total error is at most `E`. -/
structure Brackets (P : Finset ι) (g e : ι → ℝ) (δ E : ℝ) (U X : Finset ι → ℝ) : Prop where
  upper : ∀ f, InUnit P f → surv P f ≤ ev P U f
  lower : ∀ f, InUnit P f → ev P U f - ev P X f ≤ surv P f
  excess : ev P X g ≤ δ * ev P U g
  error : err P e U + err P e X ≤ E

theorem Brackets.mono {P : Finset ι} {g e : ι → ℝ} {δ E δ' E' : ℝ} {U X : Finset ι → ℝ}
    (h : Brackets P g e δ E U X) (hg : InUnit P g) (hδ : δ ≤ δ') (hE : E ≤ E') :
    Brackets P g e δ' E' U X :=
  ⟨h.upper, h.lower, h.excess.trans (mul_le_mul_of_nonneg_right hδ
    ((surv_nonneg fun p hp => (hg p hp).2).trans (h.upper g hg))), h.error.trans hE⟩

theorem brackets_empty (g e : ι → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) :
    Brackets ∅ g e δ 1 (fun _ => 1) (fun _ => 0) where
  upper f _ := by simp [surv, ev_empty]
  lower f _ := by simp [surv, ev_empty]
  excess := by simpa [ev_empty]
  error := by simp [err, ev_empty]

theorem brackets_comb {B R : Finset ι} (hBR : Disjoint B R) {g e : ι → ℝ}
    (hg : InUnit (B ∪ R) g) (he : ∀ p ∈ B ∪ R, 0 ≤ e p)
    {δ₁ δ₂ E₁ E₂ : ℝ} {U₁ X₁ U₂ X₂ : Finset ι → ℝ}
    (h₁ : Brackets B g e δ₁ E₁ U₁ X₁) (h₂ : Brackets R g e δ₂ E₂ U₂ X₂) :
    Brackets (B ∪ R) g e (δ₁ + δ₂) (E₁ * E₂) (comb B U₁ U₂)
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
    have er := err_add_le he (comb B X₁ U₂) (comb B U₁ X₂)
    rw [err_comb hBR, err_comb hBR] at er
    have n1 := err_nonneg (fun p hp => he p (mem_union_left _ hp)) U₁
    have n2 := err_nonneg (fun p hp => he p (mem_union_left _ hp)) X₁
    have n3 := err_nonneg (fun p hp => he p (mem_union_right _ hp)) U₂
    have n4 := err_nonneg (fun p hp => he p (mem_union_right _ hp)) X₂
    have m := mul_le_mul h₁.error h₂.error (by linarith) (by linarith [h₁.error])
    linarith [mul_nonneg n2 n4]

/-- Products of `(1 - g p)` are bounded below exponentially in the mass of `g`. -/
theorem exp_le_surv (P : Finset ι) (g : ι → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2) :
    exp (-(2 * ∑ p ∈ P, g p)) ≤ surv P g := by
  rw [exp_neg, mul_sum, exp_sum, surv,
    inv_le_iff_one_le_mul₀ (prod_pos fun _ _ => exp_pos _), ← prod_mul_distrib]
  refine one_le_prod₀ fun p hp => ?_
  obtain ⟨h0, h1⟩ := hg p hp
  have hpos : 0 < 1 - g p := by linarith
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2 * g p)) hpos.le
  have : 1 ≤ (2 * g p + 1) * (1 - g p) := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  linarith

/-- Choice of the initial truncation parameter. -/
theorem exists_truncation {L : ℝ} (hL : 0 ≤ L) : ∃ t₀ : ℕ, ∀ i : ℕ,
    L ^ (2 * (t₀ + i) + 1) / (2 * (t₀ + i) + 1).factorial ≤
      1 / 8 * (1 / 2) ^ i * exp (-(2 * L)) := by
  obtain ⟨t₀, ht⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1 / 8 * exp (-(2 * L)) / exp (2 * L) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (exp_pos _)] at ht
  refine ⟨t₀, fun i => ?_⟩
  set m := 2 * (t₀ + i) + 1 with hm
  have h1 := pow_div_factorial_le_exp (2 * L) (by positivity) m
  have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ (t₀ + i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc L ^ m / m.factorial = (2 * L) ^ m / m.factorial * (1 / 2) ^ m := by
        rw [div_mul_eq_mul_div, ← mul_pow]; ring_nf
    _ ≤ exp (2 * L) * (1 / 2) ^ (t₀ + i) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (1 / 2) ^ t₀ * exp (2 * L) * (1 / 2) ^ i := by rw [pow_add]; ring
    _ ≤ 1 / 8 * exp (-(2 * L)) * (1 / 2) ^ i :=
        mul_le_mul_of_nonneg_right ht.le (by positivity)
    _ = _ := by ring

/-- The exponent of the total error. -/
def errExpo (c t : ℕ) : ℕ := 4 * c * t + 6 * c

/-- Parameters of the sieve: the bound `L` on the mass of a block, the exponent `c` bounding
the sum of error weights in a block, and the initial truncation `t₀`. -/
structure Params where
  L : ℝ
  c : ℕ
  t₀ : ℕ
  L_nonneg : 0 ≤ L
  trunc : ∀ i : ℕ, L ^ (2 * (t₀ + i) + 1) / (2 * (t₀ + i) + 1).factorial ≤
      1 / 8 * (1 / 2) ^ i * exp (-(2 * L))

/-- Sieve data on the set `P` of primes below `z`. -/
structure Data (A : Params) (N g e : ι → ℝ) (z : ℝ) (P : Finset ι) : Prop where
  norm : ∀ p ∈ P, 5 ≤ N p ∧ N p < z
  dens : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2
  wt : ∀ p ∈ P, 0 ≤ e p
  block : ∀ z' : ℝ, 5 < z' → ∀ B ⊆ P, (∀ p ∈ B, √z' ≤ N p ∧ N p < z') →
    ∑ p ∈ B, g p ≤ A.L ∧ 1 + ∑ p ∈ B, e p ≤ z' ^ A.c

theorem Data.unit {A : Params} {N g e : ι → ℝ} {z : ℝ} {P : Finset ι} (h : Data A N g e z P) :
    InUnit P g := fun p hp => ⟨(h.dens p hp).1, by linarith [(h.dens p hp).2]⟩

theorem Data.mono {A : Params} {N g e : ι → ℝ} {z z' : ℝ} {P Q : Finset ι}
    (h : Data A N g e z P) (hQ : Q ⊆ P) (hz : ∀ p ∈ Q, N p < z') : Data A N g e z' Q :=
  ⟨fun p hp => ⟨(h.norm p (hQ hp)).1, hz p hp⟩, fun p hp => h.dens p (hQ hp),
    fun p hp => h.wt p (hQ hp), fun y hy B hB => h.block y hy B (hB.trans hQ)⟩

theorem brackets_block (A : Params) {N g e : ι → ℝ} (i : ℕ) {z : ℝ} (hz : 5 < z)
    {B : Finset ι} (hB : Data A N g e z B) (hlo : ∀ p ∈ B, √z ≤ N p) :
    Brackets B g e (1 / 8 * (1 / 2) ^ i) (z ^ (A.c * (2 * (A.t₀ + i) + 1)))
      (bonfC (2 * (A.t₀ + i))) (symC (2 * (A.t₀ + i) + 1)) where
  upper f hf := bonf_upper hf _
  lower f hf := bonf_lower hf _
  excess := by
    have hmass := (hB.block z hz B subset_rfl fun p hp => ⟨hlo p hp, (hB.norm p hp).2⟩).1
    have h0 : ∀ p ∈ B, 0 ≤ g p := fun p hp => (hB.dens p hp).1
    have hv : exp (-(2 * A.L)) ≤ ev B (bonfC (2 * (A.t₀ + i))) g :=
      ((exp_le_exp.mpr (by linarith)).trans (exp_le_surv B g hB.dens)).trans
        (bonf_upper hB.unit _)
    have hx : ev B (symC (2 * (A.t₀ + i) + 1)) g ≤
        A.L ^ (2 * (A.t₀ + i) + 1) / (2 * (A.t₀ + i) + 1).factorial := by
      rw [le_div_iff₀' (by positivity)]
      exact (factorial_mul_sym_le h0 _).trans (pow_le_pow_left₀ (sum_nonneg h0) hmass _)
    exact (hx.trans (A.trunc i)).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  error := by
    refine (err_block_le hB.wt _).trans ?_
    rw [pow_mul]
    have := sum_nonneg hB.wt
    exact pow_le_pow_left₀ (by linarith)
      (hB.block z hz B subset_rfl fun p hp => ⟨hlo p hp, (hB.norm p hp).2⟩).2 _

theorem exists_brackets (A : Params) (N g e : ι → ℝ) (n : ℕ) :
    ∀ (i : ℕ) (z : ℝ) (P : Finset ι), 1 ≤ z → log z ≤ 2 ^ n → Data A N g e z P →
      ∃ U X, Brackets P g e (1 / 4 * (1 / 2) ^ i) (z ^ errExpo A.c (A.t₀ + i)) U X := by
  have base : ∀ (i : ℕ) (z : ℝ) (P : Finset ι), 1 ≤ z → z ≤ 5 → Data A N g e z P →
      ∃ U X, Brackets P g e (1 / 4 * (1 / 2) ^ i) (z ^ errExpo A.c (A.t₀ + i)) U X := by
    intro i z P hz hz5 hP
    have : P = ∅ := eq_empty_of_forall_notMem fun p hp => by
      linarith [(hP.norm p hp).1, (hP.norm p hp).2]
    subst this
    exact ⟨_, _, (brackets_empty g e _ (by positivity)).mono hP.unit le_rfl (one_le_pow₀ hz)⟩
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
    set B := P.filter fun p => √z ≤ N p with hBdef
    set R := P.filter fun p => ¬ √z ≤ N p with hRdef
    have hU : B ∪ R = P := filter_union_filter_not_eq _ _
    have hD : Disjoint B R := disjoint_filter.mpr fun _ _ h h' => h' h
    have hB : Data A N g e z B := hP.mono (filter_subset _ _) fun p hp =>
      (hP.norm p (mem_filter.mp hp).1).2
    have hR : Data A N g e √z R := hP.mono (filter_subset _ _) fun p hp =>
      not_le.mp (mem_filter.mp hp).2
    obtain ⟨U, X, hRX⟩ := ih (i + 1) √z R (by linarith) hls hR
    have hblk := brackets_block A i h5 hB fun p hp => (mem_filter.mp hp).2
    rw [← hU] at hP ⊢
    refine ⟨_, _, (brackets_comb hD hP.unit hP.wt hblk hRX).mono hP.unit (le_of_eq ?_)
      (le_of_eq ?_)⟩
    · rw [pow_succ]; ring
    · rw [show errExpo A.c (A.t₀ + (i + 1)) = 2 * (2 * A.c * (A.t₀ + i) + 5 * A.c) by
        unfold errExpo; ring, pow_mul √z, hs2, ← pow_add]
      congr 1; unfold errExpo; ring
/-- The indicator of `bad p x`. -/
noncomputable def ind {α : Type*} (bad : ι → α → Prop) (x : α) (p : ι) : ℝ :=
  open Classical in if bad p x then 1 else 0

theorem ind_unit {α : Type*} (bad : ι → α → Prop) (x : α) (P : Finset ι) : InUnit P (ind bad x) :=
  fun p _ => by unfold ind; split_ifs <;> norm_num

theorem prod_ind {α : Type*} (bad : ι → α → Prop) (x : α) (J : Finset ι)
    [Decidable (∀ p ∈ J, bad p x)] :
    ∏ p ∈ J, ind bad x p = if ∀ p ∈ J, bad p x then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun p hp => by simp [ind, h p hp]
  · push Not at h
    obtain ⟨p, hp, hn⟩ := h
    exact prod_eq_zero hp (by simp [ind, hn])

theorem surv_ind {α : Type*} (bad : ι → α → Prop) (x : α) (J : Finset ι)
    [Decidable (∀ p ∈ J, ¬ bad p x)] :
    surv J (ind bad x) = if ∀ p ∈ J, ¬ bad p x then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun p hp => by simp [ind, h p hp]
  · push Not at h
    obtain ⟨p, hp, hn⟩ := h
    exact prod_eq_zero hp (by simp [ind, hn])

/-- Comparing the total of a weight over a finite set with its expected value. -/
theorem abs_sum_ev_sub_le {α : Type*} (S : Finset α) (P : Finset ι) (bad : ι → α → Prop)
    [∀ p x, Decidable (bad p x)] (g e : ι → ℝ) (Y E : ℝ)
    (hcount : ∀ J ⊆ P, |((S.filter fun x => ∀ p ∈ J, bad p x).card : ℝ) - Y * ∏ p ∈ J, g p| ≤
      E * ∏ p ∈ J, e p)
    (c : Finset ι → ℝ) :
    |(∑ x ∈ S, ev P c (ind bad x)) - Y * ev P c g| ≤ E * err P e c := by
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
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hcount J (mem_powerset.mp hJ)) (abs_nonneg _)).trans
    (le_of_eq ?_)
  ring

/-- The core of the sieve, for given parameters. -/
theorem sieve_core {α : Type*} (A : Params) {N g e : ι → ℝ} {w Y E : ℝ} {P : Finset ι}
    (S : Finset α) (bad : ι → α → Prop) [∀ p x, Decidable (bad p x)]
    (hw : 5 ≤ w) (hY : 0 ≤ Y) (hE0 : 0 ≤ E) (hD : Data A N g e w P)
    (hcount : ∀ J ⊆ P, |((S.filter fun x => ∀ p ∈ J, bad p x).card : ℝ) - Y * ∏ p ∈ J, g p| ≤
      E * ∏ p ∈ J, e p) :
    |((S.filter fun x => ∀ p ∈ P, ¬ bad p x).card : ℝ) - Y * surv P g| ≤
      Y * surv P g / 2 + E * w ^ (errExpo A.c A.t₀ + 1) := by
  have hl : log w ≤ 2 ^ ⌈w⌉₊ := by
    have : (⌈w⌉₊ : ℝ) ≤ 2 ^ ⌈w⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith [log_le_self (by linarith : 0 ≤ w), Nat.le_ceil w]
  obtain ⟨U, X, h⟩ := exists_brackets A N g e ⌈w⌉₊ 0 w P (by linarith) hl hD
  simp only [pow_zero, mul_one, add_zero] at h
  have hu := hD.unit
  have hV0 : 0 ≤ surv P g := surv_nonneg fun p hp => (hu p hp).2
  have h1 := h.upper g hu
  have h2 := h.lower g hu
  have h3 := h.excess
  have hE := h.error
  have e1 := err_nonneg hD.wt U
  have e2 := err_nonneg hD.wt X
  have e3 := err_sub_le hD.wt U X
  have hpow : 2 * w ^ errExpo A.c A.t₀ ≤ w ^ (errExpo A.c A.t₀ + 1) := by
    rw [pow_succ w]
    have : 0 ≤ w ^ errExpo A.c A.t₀ := by positivity
    nlinarith
  have f1 := mul_le_mul_of_nonneg_left (show err P e U ≤ w ^ (errExpo A.c A.t₀ + 1) by linarith) hE0
  have f2 := mul_le_mul_of_nonneg_left
    (show err P e (fun J => U J - X J) ≤ w ^ (errExpo A.c A.t₀ + 1) by linarith) hE0
  have a1 := abs_le.mp ((abs_sum_ev_sub_le S P bad g e Y E hcount U).trans f1)
  have a2 := abs_le.mp
    ((abs_sum_ev_sub_le S P bad g e Y E hcount fun J => U J - X J).trans f2)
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
  have m1 : Y * ev P U g ≤ Y * (3 / 2 * surv P g) :=
    mul_le_mul_of_nonneg_left (by linarith) hY
  have m2 : Y * (1 / 2 * surv P g) ≤ Y * (ev P U g - ev P X g) :=
    mul_le_mul_of_nonneg_left (by linarith) hY
  rw [hcountS, abs_le]
  constructor <;> linarith

/-- The mass `∑ 1 / N q` of the primes of `P` with norm in `[y, y ^ 2)` is at most `Λ`. -/
def MassBound (Λ : ℝ) (N : ι → ℝ) (P : Finset ι) : Prop :=
  ∀ y : ℝ, 5 ≤ y → ∑ q ∈ P.filter (fun q => y ≤ N q ∧ N q < y ^ 2), 1 / N q ≤ Λ

theorem block_mass_le {Λ : ℝ} {N : ι → ℝ} {P B : Finset ι}  
    (hM : MassBound Λ N P) (hP : ∀ q ∈ P, 5 ≤ N q) {z : ℝ} (hz : 5 < z) (hB : B ⊆ P)
    (hBz : ∀ q ∈ B, √z ≤ N q ∧ N q < z) : ∑ q ∈ B, 1 / N q ≤ Λ := by
  have hs2 : √z ^ 2 = z := sq_sqrt (by linarith)
  have hs : 0 ≤ √z := sqrt_nonneg z
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q hq _ => ?_)
    (hM (max √z 5) (le_max_right _ _))
  · refine mem_filter.mpr ⟨hB hq, max_le (hBz q hq).1 (hP q (hB hq)), ?_⟩
    calc N q < √z ^ 2 := by rw [hs2]; exact (hBz q hq).2
      _ ≤ max √z 5 ^ 2 := pow_le_pow_left₀ hs (le_max_left _ _) 2
  · linarith [div_nonneg (zero_le_one' ℝ) (show 0 ≤ N q by linarith [hP q (mem_filter.mp hq).1])]

/-- **Brun's sieve**, abstract form. For every bound `Λ` on the mass of reciprocal norms in a
block `[y, y ^ 2)` there is an exponent `κ`. The elements of `S` are sifted by conditions
`bad q` of density `g q ≤ 2 / N q` for primes `q` of norm `5 ≤ N q < w`. If the number of
elements satisfying all conditions in `J ⊆ P` is `Y ∏_J g` up to `E ∏_J N`, then the number of
survivors is `Y V` up to `Y V / 2 + E w ^ κ`, where `V = ∏_P (1 - g q)`. -/
theorem brun_sieve (Λ : ℝ) : ∃ κ : ℕ, 1 ≤ κ ∧
    ∀ {ι α : Type} (N : ι → ℝ) (w : ℝ) (S : Finset α) (Y E : ℝ) (P : Finset ι)
      (bad : ι → α → Prop) [∀ q x, Decidable (bad q x)] (g : ι → ℝ),
      5 ≤ w → 0 ≤ Y → 0 ≤ E → (∀ q ∈ P, 5 ≤ N q ∧ N q < w) →
      (∀ q ∈ P, 0 ≤ g q ∧ g q ≤ 2 / N q) →
      (∀ y : ℝ, 5 ≤ y → ∑ q ∈ P.filter (fun q => y ≤ N q ∧ N q < y ^ 2), 1 / N q ≤ Λ) →
      (∀ J ⊆ P, |((S.filter fun x => ∀ q ∈ J, bad q x).card : ℝ) - Y * ∏ q ∈ J, g q| ≤
        E * ∏ q ∈ J, N q) →
      |((S.filter fun x => ∀ q ∈ P, ¬ bad q x).card : ℝ) - Y * ∏ q ∈ P, (1 - g q)| ≤
        Y * (∏ q ∈ P, (1 - g q)) / 2 + E * w ^ κ := by
  set Λ' := max Λ 0 with hΛ'
  have hΛ0 : 0 ≤ Λ' := le_max_right _ _
  obtain ⟨t₀, ht⟩ := exists_truncation (L := 2 * Λ') (by positivity)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 + Λ') (show (1 : ℝ) < 5 by norm_num)
  let A : Params := ⟨2 * Λ', k + 2, t₀, by positivity, ht⟩
  refine ⟨errExpo A.c A.t₀ + 1, by omega, ?_⟩
  intro ι α N w S Y E P bad _ g hw hY hE hN hg hM hcount
  classical
  have hM' : MassBound Λ' N P := fun y hy => (hM y hy).trans (le_max_left _ _)
  refine sieve_core A S bad hw hY hE ⟨hN, fun q hq => ⟨(hg q hq).1, ?_⟩,
    fun q hq => by linarith [(hN q hq).1], fun z hz B hB hBz => ?_⟩ hcount
  · have := (hN q hq).1
    exact (hg q hq).2.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  · have hm := block_mass_le hM' (fun q hq => (hN q hq).1) hz hB hBz
    have hpos : ∀ q ∈ B, 0 < N q := fun q hq => by linarith [(hN q (hB hq)).1]
    constructor
    · calc ∑ q ∈ B, g q ≤ ∑ q ∈ B, 2 * (1 / N q) :=
            sum_le_sum fun q hq => (hg q (hB hq)).2.trans (le_of_eq (by ring))
        _ = 2 * ∑ q ∈ B, 1 / N q := by rw [mul_sum]
        _ ≤ 2 * Λ' := by linarith
    · have h1 : ∑ q ∈ B, N q ≤ ∑ q ∈ B, z ^ 2 * (1 / N q) := sum_le_sum fun q hq => by
        rw [mul_one_div, le_div_iff₀ (hpos q hq)]
        have := (hBz q hq).2
        have := hpos q hq
        nlinarith
      rw [← mul_sum] at h1
      have h2 : z ^ 2 * ∑ q ∈ B, 1 / N q ≤ z ^ 2 * Λ' :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      have h3 : 1 + Λ' ≤ z ^ k := hk.le.trans (pow_le_pow_left₀ (by norm_num) hz.le k)
      have h4 : (1 + Λ') * z ^ 2 ≤ z ^ k * z ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      change _ ≤ z ^ (k + 2)
      rw [pow_add]
      have h5 : 1 ≤ z ^ 2 := by nlinarith
      linarith

end BrunSieve
