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

public import SuperApproximation.Multiscale.Coset

/-!
# Flattening for measures that need not be symmetric

`corr μ = μ̃ * μ`. `flattening'` is the Bourgain–Gamburd lemma in terms of `corr μ * corr μ`.
`nsq_four_le` bounds the squared norm of a product of four measures by these quantities.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section
variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

/-- The autocorrelation `μ̃ * μ`. -/
def corr (μ : G → ℝ) : G → ℝ := avg (flp μ) μ

theorem isProb_corr {μ : G → ℝ} (hμ : IsProb μ) : IsProb (corr μ) := (isProb_flp hμ).mul hμ

theorem corr_le_nsq (μ : G → ℝ) (x : G) : corr μ x ≤ nsq μ := by
  rw [corr, avg_flp_left]
  have h1 := ip_sq_le μ fun s => μ (s * x)
  have h2 : nsq (fun s => μ (s * x)) = nsq μ := sum_mul_right' x fun s => μ s ^ 2
  rw [h2, ← sq] at h1
  exact (abs_le_of_sq_le_sq' h1 (nsq_nonneg _)).2

theorem flp_of_symm {μ : G → ℝ} (h : IsSymm μ) : flp μ = μ := funext h

theorem corr_flp (μ : G → ℝ) : corr (flp μ) = avg μ (flp μ) := by rw [corr, flp_flp]

theorem nsq_corr_flp (μ : G → ℝ) : nsq (corr (flp μ)) = nsq (corr μ) := by
  rw [corr_flp, nsq_corr_comm]; rfl

theorem nsq_avg_eq_ip (a b : G → ℝ) : nsq (avg a b) = ip (corr a) (corr (flp b)) := by
  have : avg (corr a) (corr (flp b)) 1 = ip (corr a) (corr (flp b)) := by
    conv_lhs => rw [← flp_of_symm (μ := corr a) (isSymm_corr a)]
    rw [avg_flp_left]; simp [ip]
  rw [← this, ← avg_flp_self_one, flp_avg, corr_flp]
  change avg (avg (flp b) (flp a)) (avg a b) 1 = avg (avg (flp a) a) (avg b (flp b)) 1
  rw [avg_assoc (flp b), avg_one_comm (flp b)]
  simp only [avg_assoc]

/-- Cauchy–Schwarz for the squared norm of a convolution. -/
theorem sq_nsq_avg_le (a b : G → ℝ) : nsq (avg a b) ^ 2 ≤ nsq (corr a) * nsq (corr b) := by
  rw [nsq_avg_eq_ip, ← nsq_corr_flp b]
  exact ip_sq_le _ _

theorem sq_nsq_corr_avg_le (a : G → ℝ) {b : G → ℝ} (hb : IsProb b) :
    nsq (corr (avg a b)) ^ 2 ≤ nsq (avg (corr a) (corr a)) * nsq (corr b) := by
  have e : corr (avg a b) = avg (flp b) (avg (corr a) b) := by
    simp only [corr, flp_avg, avg_assoc]
  have e2 : corr (corr a) = avg (corr a) (corr a) := by
    rw [corr, flp_of_symm (μ := corr a) (isSymm_corr a)]
  have h := sq_nsq_avg_le (corr a) b
  rw [e2] at h
  rw [e]
  exact (pow_le_pow_left₀ (nsq_nonneg _) ((isProb_flp hb).nsq_avg_le _) 2).trans h

theorem nsq_corr_le {a : G → ℝ} (ha : IsProb a) : nsq (corr a) ≤ nsq a :=
  (isProb_flp ha).nsq_avg_le a

/-- The squared norm of a product of four measures. -/
theorem nsq_four_le {a b c d : G → ℝ} (ha : IsProb a) (hb : IsProb b) (hc : IsProb c)
    (hd : IsProb d) {M Q : ℝ} (hbM : nsq b ≤ M) (hdM : nsq d ≤ M)
    (haQ : nsq (avg (corr a) (corr a)) ≤ Q) (hcQ : nsq (avg (corr c) (corr c)) ≤ Q) :
    nsq (avg (avg a b) (avg c d)) ^ 2 ≤ Q * M := by
  have hM : 0 ≤ M := (nsq_nonneg _).trans hbM
  have hQ : 0 ≤ Q := (nsq_nonneg _).trans haQ
  have h1 : nsq (corr (avg a b)) ^ 2 ≤ Q * M := (sq_nsq_corr_avg_le a hb).trans
    (mul_le_mul haQ ((nsq_corr_le hb).trans hbM) (nsq_nonneg _) hQ)
  have h2 : nsq (corr (avg c d)) ^ 2 ≤ Q * M := (sq_nsq_corr_avg_le c hd).trans
    (mul_le_mul hcQ ((nsq_corr_le hd).trans hdM) (nsq_nonneg _) hQ)
  have h3 := pow_le_pow_left₀ (sq_nonneg _) (sq_nsq_avg_le (avg a b) (avg c d)) 2
  rw [mul_pow] at h3
  have h4 := h3.trans (mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hQ hM))
  rw [← sq (Q * M)] at h4
  exact (pow_le_pow_iff_left₀ (sq_nonneg _) (mul_nonneg hQ hM) two_ne_zero).1 h4

end

/-- The flattening lemma for a measure that need not be symmetric. -/
theorem flattening' (C : ℕ) : ∃ R : ℕ, ∀ (G : Type) [Fintype G] [Group G] [DecidableEq G]
    (μ : G → ℝ), IsProb μ → ∀ K : ℝ, 2 ≤ K →
    nsq μ ≤ K * nsq (avg (corr μ) (corr μ)) →
    ∃ S : Finset G, (1 : G) ∈ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧
      1 ≤ K ^ R * ∑ g ∈ S, avg (corr μ) (corr μ) g ∧
      nsq μ * (Calculus.wordBall (S : Set G) C).ncard ≤ K ^ R := by
  obtain ⟨a, ha⟩ := exists_absorb (2 ^ 26) 7
  obtain ⟨b, hb⟩ := exists_absorb (2 ^ 24) (10 * a)
  obtain ⟨c, hc⟩ := exists_absorb (2 ^ (C + 8)) ((3 * C + 1) * b + 2)
  obtain ⟨d, hd⟩ := exists_absorb (2 ^ 19) (2 * a + b + 4)
  refine ⟨max c d, fun G _ _ _ μ hμ K hK hflat => ?_⟩
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hE : 0 < nsq μ := by
    have := sq_sum_le_card_mul_nsq (f := μ) (D := univ) (by simp)
    rw [hμ.sum_eq] at this
    by_contra h
    have h0 : nsq μ = 0 := le_antisymm (not_lt.1 h) (nsq_nonneg _)
    rw [h0] at this; norm_num at this
  set E := nsq μ with hEdef
  have hνp : IsProb (corr μ) := isProb_corr hμ
  have hνs : IsSymm (corr μ) := isSymm_corr μ
  have hνle : ∀ x, corr μ x ≤ E := corr_le_nsq μ
  set ν := corr μ with hν
  obtain ⟨A, hAt, hAup, hAlow, hAen⟩ := exists_level hνp hνs hE hK1 hνle hflat
  have hA : A.Nonempty := by
    rw [← card_pos]; by_contra h; rw [Nat.pos_iff_ne_zero, not_not] at h; simp [h] at hAlow
    linarith
  have hL1 : 1 ≤ K ^ a := one_le_pow₀ hK1
  have hL2 : 1 ≤ K ^ b := one_le_pow₀ hK1
  obtain ⟨B, hBA, hB, hBD⟩ := bsg A hA hL1 (hAen.trans
    (mul_le_mul_of_nonneg_right (ha K hK) (nsq_nonneg _)))
  have hA0 : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hB0 : (0 : ℝ) < #B := by
    by_contra h
    have : (#B : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hB; linarith
  have hBD' : (#(B⁻¹ * B) : ℝ) ≤ K ^ b * #B := by
    refine hBD.trans (mul_le_mul_of_nonneg_right ?_ hB0.le)
    have := hb K hK
    rwa [mul_comm 10, pow_mul] at this
  obtain ⟨S, hS1, hSs, hSmass, hSpow⟩ := approx_of_doubling B
    (card_pos.1 (Nat.cast_pos.1 hB0)) hL2 hBD'
  have hmono : ∀ m, m ≤ max c d → K ^ m ≤ K ^ max c d := fun m h => pow_le_pow_right₀ hK1 h
  refine ⟨S, hS1, hSs, ?_, ?_⟩
  · -- mass
    set t := E / (16 * K) with ht
    have ht0 : 0 < t := by positivity
    have htK : 16 * K * t = E := by rw [ht]; field_simp
    have hBt : ∀ x, t * chi B x ≤ ν x := fun x => by
      by_cases hx : x ∈ B
      · rw [chi_of_mem hx, mul_one, ht, div_le_iff₀' (by positivity)]; exact hAt x (hBA hx)
      · rw [chi_of_notMem hx, mul_zero]; exact hνp.nonneg x
    have hBt' : ∀ x, t * flp (chi B) x ≤ ν x := fun x => by
      rw [← hνs x]; exact hBt x⁻¹
    have hm : t ^ 2 * ∑ g ∈ S, avg (chi B) (flp (chi B)) g ≤ ∑ g ∈ S, avg ν ν g := by
      rw [mul_sum]
      refine sum_le_sum fun g _ => ?_
      have : t ^ 2 * avg (chi B) (flp (chi B)) g =
          avg (fun x => t * chi B x) (fun x => t * flp (chi B) x) g := by
        rw [avg_smul_left, avg_smul]; ring
      rw [this]
      exact (avg_mono_left (fun y => mul_nonneg ht0.le (chi_nonneg _ _)) hBt g).trans
        (avg_mono hνp.nonneg hBt' g)
    have hm0 : 0 ≤ ∑ g ∈ S, avg ν ν g :=
      sum_nonneg fun g _ => avg_nonneg hνp.nonneg hνp.nonneg g
    have hlow : 1 ≤ 32 * K ^ (a + 1) * (E * #B) := by
      calc (1 : ℝ) ≤ 4 * K * (E * #A) := hAlow
        _ ≤ 4 * K * (E * (8 * K ^ a * #B)) := by gcongr
        _ = _ := by ring
    have hlow2 : 1 ≤ (32 * K ^ (a + 1) * (E * #B)) ^ 2 := one_le_pow₀ hlow
    have hfin : 1 ≤ 2 ^ 19 * K ^ (2 * a + b + 4) * ∑ g ∈ S, avg ν ν g := by
      calc (1 : ℝ) ≤ _ := hlow2
        _ = 2 ^ 18 * K ^ (2 * a + 4) * (t ^ 2 * (#B : ℝ) ^ 2) := by rw [← htK]; ring
        _ ≤ 2 ^ 18 * K ^ (2 * a + 4) * (t ^ 2 * (2 * K ^ b * ∑ g ∈ S, avg (chi B) (flp (chi B)) g)) := by
          gcongr
        _ = 2 ^ 19 * K ^ (2 * a + b + 4) * (t ^ 2 * ∑ g ∈ S, avg (chi B) (flp (chi B)) g) := by ring
        _ ≤ _ := by gcongr
    exact hfin.trans (mul_le_mul_of_nonneg_right ((hd K hK).trans (hmono d (le_max_right _ _))) hm0)
  · have hcard : ((Calculus.wordBall (S : Set G) C).ncard : ℝ) ≤ #(S ^ C) := by
      rw [← Set.ncard_coe_finset]
      exact_mod_cast Set.ncard_le_ncard (wordBall_subset_pow hS1 hSs C) (S ^ C).finite_toSet
    have hBA' : (#B : ℝ) ≤ #A := Nat.cast_le.2 (card_le_card hBA)
    calc E * (Calculus.wordBall (S : Set G) C).ncard
        ≤ E * ((2 * (K ^ b) ^ 3) ^ C * K ^ b * #A) :=
          mul_le_mul_of_nonneg_left (hcard.trans ((hSpow C).trans
            (mul_le_mul_of_nonneg_left hBA' (by positivity)))) hE.le
      _ = (2 * (K ^ b) ^ 3) ^ C * K ^ b * (E * #A) := by ring
      _ ≤ (2 * (K ^ b) ^ 3) ^ C * K ^ b * (256 * K ^ 2) :=
          mul_le_mul_of_nonneg_left hAup (by positivity)
      _ = 2 ^ (C + 8) * K ^ ((3 * C + 1) * b + 2) := by ring
      _ ≤ _ := (hc K hK).trans (hmono c (le_max_left _ _))

end

end Expansion
