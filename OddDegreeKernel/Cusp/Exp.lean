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

public import OddDegreeKernel.Cusp.Layer

/-! The exponent inequality of the cusp count, part two. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset

noncomputable section

/-- Logarithm of the side `R_{ik}` of the box, in units of `log X`. -/
def lr (s : ℕ → ℝ) (i k : ℕ) : ℝ := s i + s k + 1

/-- The arc starting at `x` is crossed by an arc starting inside it. -/
def Crossed (p : ℕ → ℕ) (x : ℕ) : Prop := ∃ y, x < y ∧ y < p x ∧ p x < p y

instance (p : ℕ → ℕ) (x : ℕ) : Decidable (Crossed p x) :=
  decidable_of_iff (∃ y ∈ range (p x), x < y ∧ p x < p y) (by
    unfold Crossed; constructor
    · rintro ⟨y, hy, h1, h2⟩; exact ⟨y, h1, mem_range.1 hy, h2⟩
    · rintro ⟨y, h1, h2, h3⟩; exact ⟨y, mem_range.2 h2, h1, h3⟩)

/-- Entry `(i, k)`, `i < k`, is charged by the cusp count. -/
def Charged (p : ℕ → ℕ) (i k : ℕ) : Prop :=
  p i < k ∨ (p k < k ∧ p k ≤ i ∧ Crossed p (p k))

instance (p : ℕ → ℕ) (i k : ℕ) : Decidable (Charged p i k) := by unfold Charged; infer_instance

/-- Logarithm of the cost `cst_k` of step `k`. -/
def cost (p : ℕ → ℕ) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ range k, if Charged p i k then lr s i k else 0) + if p k < k then lr s k k else 0

/-- Logarithm of the bound `Bd_n`. -/
def bd (n : ℕ) (p : ℕ → ℕ) (s : ℕ → ℝ) : ℝ := ∑ k ∈ range n, cost p s k

/-- The profile attached to `a`. -/
def prof (n nu : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < nu then -a i else if n - nu ≤ i then a (n - 1 - i) else 0

/-- The exponent of the Haar weight. -/
def rho (n nu : ℕ) (a : ℕ → ℝ) : ℝ := ∑ i ∈ range nu, ((n : ℝ) - 2 - 2 * i) * a i

/-- Admissible profiles. -/
structure Prof (nu : ℕ) (a : ℕ → ℝ) : Prop where
  anti : ∀ i < nu, a (i + 1) ≤ a i
  zero : a nu = 0

/-! ### From the cost to the majorant -/

lemma sum_tri {n : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ range n, ∑ i ∈ range k, f i k = ∑ i ∈ range n, ∑ k ∈ range n, if i < k then f i k else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_filter]
  congr 1
  ext i; simp at hk ⊢; omega

/-- Excess of an inner link. -/
def exc (n : ℕ) (p : ℕ → ℕ) (s : ℕ → ℝ) (x y : ℕ) : ℝ :=
  if Lnk p x y ∧ p y < p x then val n p s x y + lr s x y else 0

lemma charged_iff {n : ℕ} {p : ℕ → ℕ} (hp : Invol n p) {i k : ℕ} (hk : k < n) (hik : i < k) :
    (¬ Charged p i k ↔ Lnk p i k ∨ (p i = k ∧ ¬ Crossed p i)) := by
  have hi : i < n := by omega
  have e1 : p i = k ↔ p k = i := ⟨fun h => h ▸ hp.inv i hi, fun h => h ▸ hp.inv k hk⟩
  unfold Charged Lnk
  by_cases h : p i = k
  · have := e1.1 h; subst h; rw [this]
    constructor
    · intro hc; exact Or.inr ⟨rfl, fun c => hc (Or.inr ⟨hik, le_rfl, c⟩)⟩
    · rintro (⟨-, h2, -⟩ | ⟨-, hc⟩) (h3 | ⟨-, -, c⟩) <;> first | omega | exact hc c
  · have h' : p k ≠ i := fun h'' => h (e1.2 h'')
    constructor
    · intro hc
      left
      have h2 : k < p i := by by_contra h2; exact hc (Or.inl (by omega))
      refine ⟨hik, h2, ?_⟩
      by_contra h3
      exact hc (Or.inr ⟨by omega, by omega, i, by omega, by rw [hp.inv k hk]; exact hik, by rw [hp.inv k hk]; exact h2⟩)
    · rintro (⟨-, h2, h3⟩ | ⟨h4, -⟩) (h5 | ⟨-, h5, -⟩) <;> omega

/-- The marked crossing link of `x`. -/
def mark (p : ℕ → ℕ) (x : ℕ) : ℕ := if h : Crossed p x then h.choose else 0

lemma mark_spec {p : ℕ → ℕ} {x : ℕ} (h : Crossed p x) :
    x < mark p x ∧ mark p x < p x ∧ p x < p (mark p x) := by
  simp only [mark, h, dite_true]; exact h.choose_spec

/-- Contribution of the entry `(x, k)` to the exponent. -/
def ent (p : ℕ → ℕ) (s : ℕ → ℝ) (x k : ℕ) : ℝ :=
  (if x < k ∧ p x = k then lr s k k else 0) - if x < k ∧ ¬ Charged p x k then lr s x k else 0

/-- Contribution of the entry `(x, k)` to the majorant. -/
def ment {α : Type*} [AddCommGroup α] (n : ℕ) (p : ℕ → ℕ) (f : ℕ → α) (x k : ℕ) : α :=
  (if x < k ∧ p x = k then f k - f x else 0) + if Lnk p x k then val n p f x k else 0

lemma sum_diag {α : Type*} [AddCommGroup α] {n : ℕ} {p : ℕ → ℕ} (hp : Invol n p) {x : ℕ}
    (hx : x < n) (f : ℕ → α) :
    ∑ k ∈ range n, (if x < k ∧ p x = k then f k else 0) = if x < p x then f (p x) else 0 := by
  rw [sum_eq_single (p x)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (mem_range.2 (hp.lt x hx)) h

lemma maj_eq {α : Type*} [AddCommGroup α] {n : ℕ} {p : ℕ → ℕ} (hp : Invol n p) (f : ℕ → α) :
    maj n p f = ∑ x ∈ range n, ∑ k ∈ range n, ment n p f x k := by
  refine sum_congr rfl fun x hx => ?_
  simp only [ment, sum_add_distrib, sum_diag hp (mem_range.1 hx)]

/-- Transfer of the charge of a crossed arc to its marked link. -/
def tr (p : ℕ → ℕ) (s : ℕ → ℝ) (x k : ℕ) : ℝ :=
  if Crossed p x then (if p x = k then lr s x (p x) else 0) - (if mark p x = k then lr s x (p x) else 0)
  else 0

lemma sum_tr {n : ℕ} {p : ℕ → ℕ} (hp : Invol n p) (s : ℕ → ℝ) {x : ℕ} (hx : x < n) :
    ∑ k ∈ range n, tr p s x k = 0 := by
  unfold tr
  split_ifs with h
  · have := mark_spec h; have := hp.lt x hx
    rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]
    simp [show p x < n by omega, show mark p x < n by omega]
  · simp

lemma ent_le {n : ℕ} {p : ℕ → ℕ} (hp : Invol n p) {s : ℕ → ℝ} {eps : ℝ} (he : 0 ≤ eps)
    (hc : ∀ i < n, -eps ≤ lr s i (p i)) {x k : ℕ} (hx : x < n) (hk : k < n) :
    ent p s x k ≤ ment n p s x k - exc n p s x k + eps + tr p s x k := by
  have hcx := hc x hx
  unfold ent ment exc tr
  by_cases hxk : x < k
  swap
  · have hl : ¬ Lnk p x k := fun h => hxk h.1
    have h1 : p x = k → ¬ Crossed p x := fun h ⟨y, a, b, _⟩ => by omega
    by_cases hcr : Crossed p x
    · have := mark_spec hcr
      simp [hxk, hl, he, hcr, show p x ≠ k by omega, show mark p x ≠ k by omega]
    · simp [hxk, hl, he, hcr]
  have hch := charged_iff hp hk hxk
  by_cases hl : Lnk p x k
  · have hn : ¬ Charged p x k := hch.2 (Or.inl hl)
    have hne : p x ≠ k := hl.2.1.ne'
    simp only [hxk, hn, hl, hne, not_false_eq_true, and_self, and_true, true_and, and_false,
      ite_true, ite_false]
    by_cases hcr : p x < p k
    · have hv : val n p s x k = s (p x) - s k := by simp [val, hcr]
      have hC : Crossed p x := ⟨k, hxk, hl.2.1, hcr⟩
      simp only [hv, not_lt.2 hcr.le, hC, ite_true, ite_false]
      unfold lr at hcx ⊢; split_ifs <;> linarith
    · have hne' : p x ≠ p k := fun h => by
        have := hp.inv x hx; rw [h, hp.inv k hk] at this; omega
      have : p k < p x := by omega
      simp only [this, ite_true]
      split_ifs with hC hm
      · have := mark_spec hC; subst hm; omega
      all_goals linarith
  · simp only [hxk, hl, true_and, false_and, ite_false]
    by_cases harc : p x = k
    · subst harc
      simp only [ite_true]
      by_cases hcr : Crossed p x
      · have : Charged p x (p x) := by
          by_contra h; rcases hch.1 h with h | h; exacts [hl h, h.2 hcr]
        have := mark_spec hcr
        simp only [‹Charged p x (p x)›, hcr, show mark p x ≠ p x by omega, not_true_eq_false, ite_false, ite_true]
        unfold lr; linarith
      · have : ¬ Charged p x (p x) := hch.2 (Or.inr ⟨rfl, hcr⟩)
        simp only [this, hcr, not_false_eq_true, ite_true, ite_false]; unfold lr; linarith
    · have : Charged p x k := by
        by_contra h; rcases hch.1 h with h | h; exacts [hl h, harc h.1]
      by_cases hcr : Crossed p x
      · have hm : mark p x ≠ k := fun h => by
          have := mark_spec hcr; subst h; exact hl ⟨hxk, by omega, by omega⟩
        simp [harc, this, he, hcr, hm]
      · simp [harc, this, he, hcr]

lemma bd_sub {n : ℕ} {p : ℕ → ℕ} (hp : Invol n p) (s : ℕ → ℝ) :
    bd n p s - ∑ i ∈ range n, ∑ k ∈ range n, (if i < k then lr s i k else 0) =
      ∑ x ∈ range n, ∑ k ∈ range n, ent p s x k := by
  unfold bd cost ent
  rw [sum_add_distrib, sum_tri]
  have : ∑ k ∈ range n, (if p k < k then lr s k k else 0) =
      ∑ x ∈ range n, ∑ k ∈ range n, (if x < k ∧ p x = k then lr s k k else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [sum_eq_single (p k)]
    · simp [hp.inv k hk]
    · intro x hx hne
      rw [ite_eq_right]; rintro ⟨-, rfl⟩; exact hne (hp.inv x (mem_range.1 hx)).symm
    · intro h; exact absurd (mem_range.2 (hp.lt k hk)) h
  rw [this, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h1 : x < k <;> by_cases h2 : Charged p x k <;> simp [h1, h2]

/-- Total excess. -/
def Exc (n : ℕ) (p : ℕ → ℕ) (s : ℕ → ℝ) : ℝ := ∑ x ∈ range n, ∑ k ∈ range n, exc n p s x k

lemma E_le {n : ℕ} {p : ℕ → ℕ} (hp : Invol n p) {s : ℕ → ℝ} {eps : ℝ} (he : 0 ≤ eps)
    (hc : ∀ i < n, -eps ≤ lr s i (p i)) :
    ∑ x ∈ range n, ∑ k ∈ range n, ent p s x k ≤ maj n p s - Exc n p s + n * n * eps := by
  have := sum_le_sum fun x hx => sum_le_sum fun k hk =>
    ent_le hp he hc (mem_range.1 hx) (mem_range.1 hk)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at this
  rw [sum_eq_zero fun x hx => sum_tr hp s (mem_range.1 hx)] at this
  rw [maj_eq hp, Exc]; linarith

/-! ### Layers of the profile -/

section prof
variable {n nu : ℕ} {a : ℕ → ℝ}

def gap (a : ℕ → ℝ) (k : ℕ) : ℝ := a k - a (k + 1)

lemma tele (a : ℕ → ℝ) {i nu : ℕ} (h : i ≤ nu) :
    ∑ k ∈ range nu, (if i ≤ k then gap a k else 0) = a i - a nu := by
  induction nu with
  | zero => obtain rfl : i = 0 := by omega
            simp
  | succ m ih =>
    rw [sum_range_succ]
    rcases h.eq_or_lt with rfl | h
    · rw [sum_eq_zero fun k hk => ite_eq_right (by rw [mem_range] at hk; omega)]; simp
    · rw [ih (by omega), ite_eq_left (by omega)]; unfold gap; ring

lemma Prof.le (ha : Prof nu a) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ nu) : a j ≤ a i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ha.anti j hj).trans (ih (by omega))

lemma Prof.nonneg (ha : Prof nu a) {i : ℕ} (hi : i ≤ nu) : 0 ≤ a i := ha.zero ▸ ha.le hi le_rfl

lemma prof_eq (hnu : 2 * nu < n) (ha : Prof nu a) {i : ℕ} (hi : i < n) :
    prof n nu a i = ∑ k ∈ range nu, gap a k * (chi n (k + 1) i : ℝ) := by
  unfold prof
  split_ifs with h1 h2
  · have : ∀ k ∈ range nu, gap a k * (chi n (k + 1) i : ℝ) = -(if i ≤ k then gap a k else 0) := by
      intro k hk; rw [mem_range] at hk; unfold chi; split_ifs <;> first | omega | simp
    rw [sum_congr rfl this, sum_neg_distrib, tele a h1.le, ha.zero, sub_zero]
  · have : ∀ k ∈ range nu, gap a k * (chi n (k + 1) i : ℝ) = if n - 1 - i ≤ k then gap a k else 0 := by
      intro k hk; rw [mem_range] at hk; unfold chi; split_ifs <;> first | omega | simp
    rw [sum_congr rfl this, tele a (by omega), ha.zero, sub_zero]
  · refine (sum_eq_zero fun k hk => ?_).symm
    rw [mem_range] at hk; unfold chi; split_ifs <;> first | omega | simp

lemma rho_eq (n : ℕ) (ha : Prof nu a) :
    rho n nu a = ∑ k ∈ range nu, gap a k * (((k + 1 : ℕ) : ℝ) * ((n : ℝ) - 1 - (k + 1 : ℕ))) := by
  have key : ∀ m : ℕ, ∑ i ∈ range m, ((n : ℝ) - 2 - 2 * i) * (a i - a m) =
      ∑ k ∈ range m, gap a k * (((k + 1 : ℕ) : ℝ) * ((n : ℝ) - 1 - (k + 1 : ℕ))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, ← ih]
      have : ∀ i ∈ range m, ((n : ℝ) - 2 - 2 * i) * (a i - a (m + 1)) =
          ((n : ℝ) - 2 - 2 * i) * (a i - a m) + ((n : ℝ) - 2 - 2 * i) * gap a m := by
        intro i _; unfold gap; ring
      rw [sum_congr rfl this, sum_add_distrib, ← sum_mul]
      have hs : ∀ m : ℕ, ∑ i ∈ range m, ((n : ℝ) - 2 - 2 * i) = m * ((n : ℝ) - 1 - m) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
      rw [hs]; unfold gap; push_cast; ring
  rw [← key, ha.zero]; simp [rho]

lemma prof_mono (hnu : 2 * nu < n) (ha : Prof nu a) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    prof n nu a i ≤ prof n nu a j := by
  rw [prof_eq hnu ha (by omega), prof_eq hnu ha hj]
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (ha.anti k (mem_range.1 hk)))
  exact_mod_cast chi_mono hij

lemma prof_rev (hnu : 2 * nu < n) {i : ℕ} (hi : i < n) : prof n nu a (n - 1 - i) = -prof n nu a i := by
  unfold prof
  rw [show n - 1 - (n - 1 - i) = i by omega]
  split_ifs <;> first | omega | simp

lemma prof_abs (hnu : 2 * nu < n) (ha : Prof nu a) {k i : ℕ} (hk : k ≤ nu) (h1 : k ≤ i)
    (h2 : i < n - k) : -a k ≤ prof n nu a i ∧ prof n nu a i ≤ a k := by
  have := ha.nonneg hk
  unfold prof
  split_ifs with h3 h4
  · have := ha.le h1 h3.le; have := ha.nonneg h3.le; constructor <;> linarith
  · have := ha.le (i := k) (j := n - 1 - i) (by omega) (by omega)
    have := ha.nonneg (i := n - 1 - i) (by omega); constructor <;> linarith
  · constructor <;> linarith

lemma prof_lo (hnu : 2 * nu < n) (ha : Prof nu a) {k i : ℕ} (hk : k < nu) (h1 : i ≤ k) :
    prof n nu a i ≤ -a k := by
  unfold prof; rw [ite_eq_left (by omega)]
  have := ha.le h1 hk.le; linarith

lemma sum_prof (hnu : 2 * nu < n) : ∑ i ∈ range n, prof n nu a i = 0 := by
  have : ∑ i ∈ range n, prof n nu a (n - 1 - i) = ∑ i ∈ range n, prof n nu a i :=
    sum_range_reflect _ n
  rw [sum_congr rfl fun i hi => prof_rev hnu (mem_range.1 hi), sum_neg_distrib] at this
  linarith

lemma sum_lr (hnu : 2 * nu < n) :
    ∑ i ∈ range n, ∑ k ∈ range n, (if i < k then lr (prof n nu a) i k else 0) =
      (n : ℝ) * (n - 1) / 2 := by
  set s := prof n nu a
  have h1 : ∀ i ∈ range n, ∀ k ∈ range n, (if i < k then lr s i k else 0) +
      (if k < i then lr s k i else 0) = lr s i k - if i = k then lr s i k else 0 := by
    intro i _ k _
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le, lr]; ring
  have h2 := sum_congr rfl fun i hi => sum_congr rfl (h1 i hi)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq] at h2
  rw [sum_comm (f := fun i k => if k < i then lr s k i else 0)] at h2
  have h3 : ∑ i ∈ range n, ∑ k ∈ range n, lr s i k = n * n := by
    simp only [lr, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, s, sum_prof hnu, ← mul_sum]
    ring
  have h4 : ∑ i ∈ range n, (if i ∈ range n then lr s i i else 0) = n := by
    rw [sum_congr rfl fun i hi => ite_eq_left hi]
    simp only [lr, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, s, sum_prof hnu]; ring
  rw [h3, h4] at h2; linarith

end prof

lemma maj_layers {n nu : ℕ} {p : ℕ → ℕ} {a : ℕ → ℝ} (hnu : 2 * nu < n) (hp : Invol n p)
    (ha : Prof nu a) :
    rho n nu a - maj n p (prof n nu a) = ∑ k ∈ range nu, gap a k * (slack n p (k + 1) : ℝ) := by
  have : ∀ x ∈ range n, ∀ k ∈ range n, ment n p (prof n nu a) x k =
      ∑ j ∈ range nu, gap a j * ((ment n p (chi n (j + 1)) x k : ℤ) : ℝ) := by
    intro x hx k hk
    rw [mem_range] at hx hk
    unfold ment val
    split_ifs <;> push_cast <;>
      simp only [prof_eq hnu ha hx, prof_eq hnu ha hk, prof_eq hnu ha (hp.lt x hx),
        prof_eq hnu ha (show min (p k) (n - 1 - k) < n by omega), mul_add, mul_sub,
        sum_add_distrib, sum_sub_distrib, mul_zero, sum_const_zero, add_zero]
  have e : ∀ k ∈ range nu, gap a k * (slack n p (k + 1) : ℝ) =
      gap a k * (((k + 1 : ℕ) : ℝ) * ((n : ℝ) - 1 - (k + 1 : ℕ))) -
        gap a k * ((maj n p (chi n (k + 1)) : ℤ) : ℝ) := by
    intro k _; unfold slack; push_cast; ring
  rw [sum_congr rfl e, sum_sub_distrib, ← rho_eq n ha]
  congr 1
  rw [maj_eq hp, sum_congr rfl fun x hx => sum_congr rfl (this x hx)]
  simp only [maj_eq hp]
  push_cast
  simp only [mul_sum]
  rw [sum_comm (s := range nu)]
  exact sum_congr rfl fun x _ => sum_comm

/-! ### Decay -/

lemma exc_eq {n nu : ℕ} {p : ℕ → ℕ} {a : ℕ → ℝ} (hnu : 2 * nu < n) (hp : Invol n p)
    (ha : Prof nu a) {x y : ℕ} (hy : y < n) (hl : Lnk p x y) (hin : p y < p x) :
    exc n p (prof n nu a) x y = min (lr (prof n nu a) y (p y)) 1 := by
  have hpy := hp.lt y hy
  have : prof n nu a (min (p y) (n - 1 - y)) = min (prof n nu a (p y)) (-prof n nu a y) := by
    rw [← prof_rev hnu hy]
    rcases le_total (p y) (n - 1 - y) with h | h
    · rw [min_eq_left h, min_eq_left (prof_mono hnu ha h (by omega))]
    · rw [min_eq_right h, min_eq_right (prof_mono hnu ha h hpy)]
  unfold exc val lr
  rw [ite_eq_left ⟨hl, hin⟩, ite_eq_right (not_lt.2 hin.le), this]
  rcases le_total (prof n nu a (p y)) (-prof n nu a y) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring

lemma exc_ge {n nu : ℕ} {p : ℕ → ℕ} {a : ℕ → ℝ} {eps : ℝ} (hnu : 2 * nu < n) (hp : Invol n p)
    (ha : Prof nu a) (he : 0 ≤ eps) (hc : ∀ i < n, -eps ≤ lr (prof n nu a) i (p i)) {x y : ℕ}
    (hy : y < n) : -eps ≤ exc n p (prof n nu a) x y := by
  by_cases h : Lnk p x y ∧ p y < p x
  · rw [exc_eq hnu hp ha hy h.1 h.2]; exact le_min (hc y hy) (by linarith)
  · unfold exc; rw [ite_eq_right h]; linarith

lemma final_num {r G X a0 eps : ℝ} (hr : 0 ≤ r) (he : 0 ≤ eps) (hG : 0 ≤ G) (hX : 0 ≤ X)
    (h : a0 ≤ G ∨ (a0 ≤ G + r * (1 + eps) ∧ 1 - 2 * G ≤ X)) :
    a0 / (3 * r + 1) - eps ≤ G + X := by
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  rcases h with h | ⟨h1, h2⟩
  · nlinarith
  · have : 1 / 3 ≤ G + X := by linarith
    nlinarith

/-- **The exponent inequality of the cusp count.** For an admissible pattern `p` and profile `a`,
the logarithm `bd` of the bound on the number of matrices, less the exponent `rho` of the Haar
weight, is at most `n(n-1)/2 - a 0 / (3r+1)` up to a multiple of the slack `eps` in the
constraints. -/
theorem decay {n nu : ℕ} {p : ℕ → ℕ} {a : ℕ → ℝ} {eps : ℝ} (hodd : Odd n) (h5 : 5 ≤ n)
    (hA : Adm n nu p) (ha : Prof nu a) (he : 0 ≤ eps)
    (hc : ∀ i < n, -eps ≤ lr (prof n nu a) i (p i)) :
    bd n p (prof n nu a) - rho n nu a ≤
      (n : ℝ) * (n - 1) / 2 - a 0 / (3 * ((n : ℝ) - 1) / 2 + 1) + (2 * n * n + 1) * eps := by
  have hp := hA.invol
  have hnu := hA.le
  set s := prof n nu a with hs
  have h1 := E_le hp he hc
  rw [← bd_sub hp, sum_lr hnu] at h1
  have h2 := maj_layers hnu hp ha
  rw [← hs] at h2
  let G : ℕ → ℝ := fun k => if 1 ≤ slack n p (k + 1) then gap a k else 0
  have hg : ∀ k < nu, 0 ≤ gap a k := fun k hk => sub_nonneg.2 (ha.anti k hk)
  have hG0 : ∀ k ∈ range nu, 0 ≤ G k := fun k hk => by
    simp only [G]; split_ifs; exacts [hg k (mem_range.1 hk), le_rfl]
  have hcase := fun k (hk : k < nu) => slack_cases hA hodd h5 (K := k + 1) (by omega) hk
  have h3 : ∑ k ∈ range nu, G k ≤ ∑ k ∈ range nu, gap a k * (slack n p (k + 1) : ℝ) := by
    refine sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    simp only [G]
    split_ifs with h
    · have : (1 : ℝ) ≤ slack n p (k + 1) := by exact_mod_cast h
      nlinarith [hg k hk]
    · have : (0 : ℝ) ≤ slack n p (k + 1) := by
        exact_mod_cast ((hcase k hk).resolve_left h).1
      exact mul_nonneg (hg k hk) this
  have hwit : ∀ k < nu, ¬ 1 ≤ slack n p (k + 1) →
      gap a k ≤ 1 + eps ∧ ∃ z < n, ∃ y < n, 1 - 2 * a (k + 1) ≤ exc n p s z y := by
    intro k hk h
    obtain ⟨-, z, y, z1, z2, z3, y1, y2, y3, hl⟩ := (hcase k hk).resolve_left h
    have hy : y < n := by have := hl.2.1; omega
    have b1 := prof_lo hnu ha hk (i := z) (by omega)
    have b2 := prof_abs hnu ha (k := k + 1) hk z2 (i := p z) (by omega)
    have b3 := prof_abs hnu ha (k := k + 1) hk y1 (i := y) (by have := hl.2.1; omega)
    have b4 := prof_abs hnu ha (k := k + 1) hk y2 (i := p y) (by omega)
    have b5 := ha.nonneg (i := k + 1) hk
    have b6 := hc z (by omega)
    refine ⟨?_, z, by omega, y, hy, ?_⟩
    · unfold lr at b6; unfold gap; linarith
    · rw [hs, exc_eq hnu hp ha hy hl y3]; unfold lr
      exact le_min (by linarith) (by linarith)
  have hE : ∀ z < n, ∀ y < n, exc n p s z y - n * n * eps ≤ Exc n p s := by
    intro z hz y hy
    have : ∑ x ∈ range n, ∑ k ∈ range n, ((if x = z ∧ k = y then exc n p s z y + eps else 0) - eps) ≤
        Exc n p s := by
      refine sum_le_sum fun x hx => sum_le_sum fun k hk => ?_
      have := exc_ge hnu hp ha he hc (x := x) (mem_range.1 hk)
      rw [← hs] at this
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; linarith
      · linarith
    simp [sum_sub_distrib, ite_and, hz, hy] at this; linarith
  have hE0 : -(n * n * eps) ≤ Exc n p s := by
    have : ∑ x ∈ range n, ∑ k ∈ range n, -eps ≤ Exc n p s :=
      sum_le_sum fun x _ => sum_le_sum fun k hk => exc_ge hnu hp ha he hc (mem_range.1 hk)
    simpa [mul_assoc] using this
  have hsum : ∀ i ≤ nu, a i = ∑ k ∈ range nu, if i ≤ k then gap a k else 0 := fun i hi => by
    rw [tele a hi, ha.zero, sub_zero]
  have hGs : 0 ≤ ∑ k ∈ range nu, G k := sum_nonneg hG0
  obtain ⟨r, hr⟩ := id hodd
  have hrn : (n : ℝ) = 2 * r + 1 := by exact_mod_cast hr
  have hfin : a 0 / (3 * r + 1) - eps ≤ ∑ k ∈ range nu, G k + (Exc n p s + n * n * eps) := by
    refine final_num (by positivity) he hGs (by linarith) ?_
    by_cases hall : ∀ k < nu, 1 ≤ slack n p (k + 1)
    · left
      rw [hsum 0 (Nat.zero_le _)]
      exact sum_le_sum fun k hk => by simp [G, hall k (mem_range.1 hk)]
    right
    push Not at hall
    constructor
    · have : a 0 ≤ ∑ k ∈ range nu, (G k + (1 + eps)) := by
        rw [hsum 0 (Nat.zero_le _)]
        refine sum_le_sum fun k hk => ?_
        rw [mem_range] at hk
        by_cases h : 1 ≤ slack n p (k + 1)
        · simp [G, h]; linarith
        · simpa [G, h] using (hwit k hk h).1
      rw [sum_add_distrib] at this
      simp only [sum_const, card_range, nsmul_eq_mul] at this
      have : (nu : ℝ) ≤ r := by exact_mod_cast (show nu ≤ r by omega)
      nlinarith
    · classical
      let Z := (range nu).filter fun k => ¬ 1 ≤ slack n p (k + 1)
      have hZ : Z.Nonempty := by
        obtain ⟨k, hk, h⟩ := hall; exact ⟨k, mem_filter.2 ⟨mem_range.2 hk, not_le.2 h⟩⟩
      obtain ⟨hk, h⟩ := mem_filter.1 (max'_mem Z hZ)
      rw [mem_range] at hk
      obtain ⟨-, z, hz, y, hy, hx⟩ := hwit _ hk h
      have : a (Z.max' hZ + 1) ≤ ∑ k ∈ range nu, G k := by
        rw [hsum _ hk]
        refine sum_le_sum fun k hk' => ?_
        split_ifs with hle
        · have : 1 ≤ slack n p (k + 1) := by
            by_contra hc'
            have := le_max' Z k (mem_filter.2 ⟨hk', hc'⟩); omega
          simp [G, this]
        · exact hG0 k hk'
      have := hE z hz y hy
      linarith
  rw [show 3 * ((n : ℝ) - 1) / 2 + 1 = 3 * r + 1 by rw [hrn]; ring]
  linarith

end
end CountPart.Cusp
