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

public import OddDegreeKernel.Cusp.Cmp
public import OddDegreeKernel.Cusp.Adm

/-! The cusp count. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset Matrix Real Inputs

variable {n nu : ℕ}

noncomputable section

lemma abs_det_le (M : Mx n ℤ) {Z : ℝ} (h : ∀ i j, |(M i j : ℝ)| ≤ Z) :
    |(M.det : ℝ)| ≤ n.factorial * Z ^ n := by
  rw [det_apply']
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin n), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (M (σ i) i : ℝ)|
      ≤ ∑ _σ : Equiv.Perm (Fin n), Z ^ n := by
        refine sum_le_sum fun σ _ => ?_
        have : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
        rw [abs_mul, this, one_mul, abs_prod]
        calc ∏ i, |(M (σ i) i : ℝ)| ≤ ∏ _i : Fin n, Z :=
              prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h _ _
          _ = Z ^ n := by simp
    _ = _ := by simp [Fintype.card_perm]

/-! ### The profile -/

/-- The logarithmic profile. -/
def lg (nu : ℕ) (t : ℝ) (al : ℕ → ℝ) (i : ℕ) : ℝ := if i < nu then log (al i) / t else 0

variable {t : ℝ} {al : ℕ → ℝ}

lemma lg_prof (ht : 0 < t) (h1 : ∀ i < nu, 1 ≤ al i) (h2 : ∀ i, i + 1 < nu → al (i + 1) ≤ al i) :
    Prof nu (lg nu t al) where
  anti i hi := by
    unfold lg
    rw [ite_eq_left hi]
    split_ifs with h
    · exact div_le_div_of_nonneg_right (log_le_log (by linarith [h1 _ h]) (h2 i h)) ht.le
    · exact div_nonneg (log_nonneg (h1 i hi)) ht.le
  zero := ite_eq_right (lt_irrefl _)

lemma mul_lg (ht : 0 < t) {i : ℕ} (hi : i < nu) : t * lg nu t al i = log (al i) := by
  rw [lg, ite_eq_left hi]; field_simp

lemma scale_eq (hnu : 2 * nu < n) (ht : 0 < t) (h1 : ∀ i < nu, 1 ≤ al i) {i : ℕ} (hi : i < n) :
    cuspScale n nu al i = exp (t * prof n nu (lg nu t al) i) := by
  unfold cuspScale prof
  by_cases a1 : i < nu
  · rw [ite_eq_left a1, ite_eq_left a1, mul_neg, mul_lg ht a1, exp_neg,
      exp_log (by linarith [h1 i a1]), one_div]
  rw [ite_eq_right a1, ite_eq_right a1]
  by_cases a2 : n ≤ i + nu
  · have a3 : n - 1 - i < nu := by omega
    rw [ite_eq_left a2, ite_eq_left (by omega), mul_lg ht a3, exp_log (by linarith [h1 _ a3])]
  · rw [ite_eq_right a2, ite_eq_right (by omega)]; simp

lemma weight_eq (hnu : 2 * nu < n) (ht : 0 < t) (h1 : ∀ i < nu, 1 ≤ al i) :
    ∏ i ∈ range nu, (al i ^ (n - 2 - 2 * i))⁻¹ = exp (-(t * rho n nu (lg nu t al))) := by
  rw [rho, mul_sum, ← sum_neg_distrib, exp_sum]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [exp_neg, mul_left_comm, mul_lg ht hi, mul_comm, ← log_rpow (by linarith [h1 i hi])]
  rw [show ((n : ℝ) - 2 - 2 * i) = ((n - 2 - 2 * i : ℕ) : ℝ) by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith]
  rw [rpow_natCast, exp_log (pow_pos (by linarith [h1 i hi]) _)] ; rw [mul_comm i]

/-! ### Constraints -/

variable {p : ℕ → ℕ} {a : ℕ → ℝ} {C eps : ℝ}

/-- The side lengths of the box. -/
def RR (n nu : ℕ) (t : ℝ) (a : ℕ → ℝ) (i j : ℕ) : ℝ := exp (t * lr (prof n nu a) i j)

lemma RR_symm (i j : ℕ) : RR n nu t a i j = RR n nu t a j i := by
  unfold RR lr; ring_nf

lemma RR_mono (hnu : 2 * nu < n) (ht : 0 < t) (ha : Prof nu a) {i i' j : ℕ} (h : i ≤ i')
    (hi' : i' < n) : RR n nu t a i j ≤ RR n nu t a i' j := by
  unfold RR lr
  gcongr
  exact prof_mono hnu ha h hi'

lemma one_le_of_ne {z : ℤ} {b : ℝ} (hz : z ≠ 0) (h : |(z : ℝ)| ≤ b) : 1 ≤ b :=
  le_trans (by exact_mod_cast Int.one_le_abs hz) h

lemma piv_bound (hnu : 2 * nu < n) (ht : 0 < t) (ha : Prof nu a) (hC : 1 ≤ C) {M : Mx n ℤ}
    (hp : Pat (cq M) p) (hb : ∀ i j : Fin n, |(M i j : ℝ)| ≤ C * RR n nu t a i j) :
    ∀ i < n, 1 ≤ C * RR n nu t a i (p i) := by
  have key : ∀ k : Fin n, p k ≤ k → 1 ≤ C * RR n nu t a (p k) k := by
    intro k hk
    obtain ⟨j, hj, hne⟩ := hp.stage.piv k k.2 hk
    have hne' : M j k ≠ 0 := fun e => hne (by rw [cq_apply, e]; simp)
    exact (one_le_of_ne hne' (hb j k)).trans
      (mul_le_mul_of_nonneg_left (RR_mono hnu ht ha hj (hp.invol.lt k k.2)) (by linarith))
  intro i hi
  rcases le_total (p i) i with h | h
  · rw [RR_symm]; exact key ⟨i, hi⟩ h
  · have := key ⟨p i, hp.invol.lt i hi⟩ (by simp only [hp.invol.inv i hi]; exact h)
    simpa [hp.invol.inv i hi] using this

lemma slack_of (ht : 0 < t) (hC : 1 ≤ C) {x : ℝ} (h : 1 ≤ C * exp (t * x)) :
    -(log C / t) ≤ x := by
  rw [neg_le_iff_add_nonneg, ← mul_nonneg_iff_of_pos_left ht, mul_add, mul_div_cancel₀ _ ht.ne']
  rw [← exp_le_exp, exp_zero, exp_add, exp_log (by linarith), mul_comm]; exact h

lemma a0_le (hA : Adm n nu p) (ha : Prof nu a) (hc : ∀ i < n, -eps ≤ lr (prof n nu a) i (p i)) :
    a 0 ≤ nu * (1 + eps) := by
  have hnu := hA.le
  have hgap : ∀ i < nu, a i - a (i + 1) ≤ 1 + eps := by
    intro i hi
    obtain ⟨j, hj, hpj⟩ := hA.cut (i + 1) (by omega) hi
    have h1 := hc j (by omega)
    have h2 := prof_lo hnu ha hi (i := j) (by omega)
    have h3 : prof n nu a (p j) ≤ a (i + 1) := by
      by_cases h : i + 1 ≤ p j
      · exact (prof_abs hnu ha hi h (by omega)).2
      · have := prof_lo hnu ha hi (i := p j) (by omega)
        have := ha.nonneg hi.le; have := ha.nonneg (i := i + 1) hi; linarith
    unfold lr at h1; linarith
  have key : ∀ m ≤ nu, a 0 - a m ≤ m * (1 + eps) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro hm; have := ih (by omega); have := hgap m hm; push_cast; linarith
  have := key nu le_rfl
  rwa [ha.zero, sub_zero] at this

/-! ### The count for one pattern -/

/-- The decay exponent. -/
def theta (n : ℕ) : ℝ := 1 / (3 * ((n : ℝ) - 1) / 2 + 1)

lemma theta_pos (h5 : 5 ≤ n) : 0 < theta n := by
  have : (5 : ℝ) ≤ n := by exact_mod_cast h5
  unfold theta; exact div_pos one_pos (by linarith)

/-- The constant in the bound for one pattern. -/
def cst0 (n : ℕ) (C : ℝ) : ℝ := n * (2 * n + 1) * log ((2 * n + 4) * C) + (3 * n * n + 1) * log C

lemma count_pat (hd : Deg n) (hA : Adm n nu p) (ht : 0 < t) (ha : Prof nu a) (hC : 1 ≤ C)
    {Y L : ℝ} {S : Finset (Mx n ℤ)} (c : Ctx n p C (RR n nu t a) Y L S) {κ : ℤ}
    (hκ : ∀ M ∈ S, M.det = κ) :
    S.card * exp (-(t * rho n nu a)) ≤
      exp (cst0 n C) * (4 * L ^ 2) ^ n * exp (t * ((n : ℝ) * (n - 1) / 2 - theta n * a 0)) := by
  have hnu := hA.le
  have hL := c.hL
  have hGn : Gk (n := n) p n = id := by ext M : 1; rw [Gk, Ix_full c.invol, msk_univ]; rfl
  have hcnt := count_le c n le_rfl S subset_rfl κ fun M hM => by rw [hGn]; exact hκ M hM
  rw [hGn, image_id] at hcnt
  set u := log ((2 * n + 4) * C)
  have hK : (1 : ℝ) ≤ (2 * n + 4) * C := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hu : 0 ≤ u := log_nonneg hK
  have he : 0 ≤ log C / t := div_nonneg (log_nonneg hC) ht.le
  have hc : ∀ i < n, -(log C / t) ≤ lr (prof n nu a) i (p i) := fun i hi =>
    slack_of ht hC (c.piv i hi)
  have hfac : fac n C (RR n nu t a) = fun i j => exp (u + t * lr (prof n nu a) i j) := by
    ext i j; rw [exp_add, exp_log (by linarith), fac, RR]; ring
  rw [hfac] at hcnt
  rw [prod_mul_distrib, prod_const, card_range] at hcnt
  simp only [stepf_exp, steps_lin _ u t, ← exp_sum, sum_add_distrib, ← mul_sum] at hcnt
  have h1 : ∑ k ∈ range n, steps n p (fun _ _ => 1) k ≤ n * (2 * n + 1) := by
    have := sum_le_sum fun k (_ : k ∈ range n) => steps_one_le (n := n) (p := p) k
    simp at this; linarith
  have h2 := sum_steps_le c.invol he (fun i j h hj => prof_mono hnu ha h hj) hc
  have h3 := decay hd.1 hd.2 hA ha he hc
  have h4 : a 0 / (3 * ((n : ℝ) - 1) / 2 + 1) = theta n * a 0 := by rw [theta]; ring
  rw [h4] at h3
  have h5 : t * (log C / t) = log C := mul_div_cancel₀ _ ht.ne'
  set E1 := u * (∑ k ∈ range n, steps n p (fun _ _ => 1) k) +
    t * ∑ k ∈ range n, steps n p (lr (prof n nu a)) k
  have h6 := mul_le_mul_of_nonneg_left h1 hu
  have h7 : ∑ k ∈ range n, steps n p (lr (prof n nu a)) k - rho n nu a ≤
      (n : ℝ) * (n - 1) / 2 - theta n * a 0 + (3 * n * n + 1) * (log C / t) := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 ht.le
  have h9 : E1 + -(t * rho n nu a) ≤ cst0 n C + t * ((n : ℝ) * (n - 1) / 2 - theta n * a 0) := by
    have : t * ((3 * n * n + 1) * (log C / t)) = (3 * n * n + 1) * log C := by
      rw [mul_left_comm, h5]
    rw [mul_add t, this] at h8
    change _ ≤ n * (2 * n + 1) * u + _ + _
    simp only [E1]; linarith
  calc (S.card : ℝ) * exp (-(t * rho n nu a)) ≤ (4 * L ^ 2) ^ n * exp E1 * exp (-(t * rho n nu a)) :=
        mul_le_mul_of_nonneg_right hcnt (exp_pos _).le
    _ = (4 * L ^ 2) ^ n * exp (E1 + -(t * rho n nu a)) := by rw [mul_assoc, ← exp_add]
    _ ≤ (4 * L ^ 2) ^ n * exp (cst0 n C + t * ((n : ℝ) * (n - 1) / 2 - theta n * a 0)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 h9) (by positivity)
    _ = _ := by rw [exp_add]; ring

end
end CountPart.Cusp
