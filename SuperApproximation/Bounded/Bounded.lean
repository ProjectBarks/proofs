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

public import SuperApproximation.Bounded.First

/-!
# Growth modulo numbers with bounded exponents

Starting from a cover of the square-free reduction, we fill the first congruence layer at
most primes, fill each deeper layer by commutators of the previous one with the first, and
correct the cover layer by layer.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared
open Real (exp log)
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

/-- Filling the next layer by commutators. -/
theorem LFill.succ {J : Finset ℕ} {j C₁ C n : ℕ} {A : Set (gen Ω)} (hj : 1 ≤ j)
    (hG : ∀ p ∈ J, Good M p) (a : Fin n → ZVec M.𝔤.D)
    (ha : ∀ p ∈ J, ∀ x : RVec p M.𝔤.D, ∃ y : Fin n → RVec p M.𝔤.D,
      ∑ k, brk M (cv (a k)) (y k) = x)
    (h₁ : LFill M J 1 A C₁) (h : LFill M J j A C) :
    LFill M J (1 + j) A (n * (4 * max C₁ C)) := by
  intro x
  obtain ⟨y, hy⟩ := choose_on' J (P := fun p (y : Fin n → RVec p M.𝔤.D) =>
    ∑ k, brk M (cv (a k)) (y k) = x p) fun p hp => ha p hp (x p)
  choose u hu hu' using fun k => h₁ fun p => cv (a k)
  choose v hv hv' using fun k => h fun p => y p k
  refine ⟨cprod u v, cprod_mem_ball (fun k => ball_le (le_max_left _ _) (hu k))
    (fun k => ball_le (le_max_right _ _) (hv k)), fun p hp => ?_⟩
  rw [← hy p hp]
  exact Lv.ofFn_prod (hG p hp) (Nat.le_add_right 1 j) fun k =>
    (hu' k p hp).comm (hG p hp) le_rfl hj (hv' k p hp)

/-- The length needed to fill the `(j+1)`-st layer. -/
def lcost (n C : ℕ) : ℕ → ℕ
  | 0 => C
  | j + 1 => n * (4 * max C (lcost n C j))

/-- The length needed to cover modulo `p^(j+1)`. -/
def ccost (n C₀ C : ℕ) : ℕ → ℕ
  | 0 => C₀
  | j + 1 => ccost n C₀ C j + lcost n C j

theorem lfill_all {J : Finset ℕ} {C n : ℕ} {A : Set (gen Ω)}
    (hG : ∀ p ∈ J, Good M p) (a : Fin n → ZVec M.𝔤.D)
    (ha : ∀ p ∈ J, ∀ x : RVec p M.𝔤.D, ∃ y : Fin n → RVec p M.𝔤.D,
      ∑ k, brk M (cv (a k)) (y k) = x)
    (h₁ : LFill M J 1 A C) (j : ℕ) : LFill M J (j + 1) A (lcost n C j) := by
  induction j with
  | zero => exact h₁
  | succ j ih =>
    have := h₁.succ (Nat.le_add_left 1 j) hG a ha ih
    rwa [add_comm 1] at this

/-- Correcting a cover layer by layer. -/
theorem kcovers_layers {p₀ : ℕ} {J : Finset ℕ} (hJ : PSet q₀ p₀ J) (hG : ∀ p ∈ J, Good M p)
    {A : Set (gen Ω)} {n C₀ C : ℕ} (h0 : KCovers (M.ker (∏ p ∈ J, p)) (ball A C₀))
    (hL : ∀ j, LFill M J (j + 1) A (lcost n C j)) (j : ℕ) :
    KCovers (M.ker (∏ p ∈ J, p ^ (j + 1))) (ball A (ccost n C₀ C j)) := by
  induction j with
  | zero => simpa [ccost] using h0
  | succ j ih =>
    intro g
    obtain ⟨a, ha, e⟩ := ih g
    obtain ⟨b, hb, hx⟩ := hL j fun p => lvec M p (j + 1) (a⁻¹ * g)
    refine ⟨a * b, mul_mem_ball ha hb, (mem_mker_prod_pow M hJ _ _).2 fun p hp => ?_⟩
    have G := hG p hp
    rw [mul_inv_rev, mul_assoc]
    exact ((hx p hp).mem_iff G (Nat.le_add_left 1 j)
      (G.lv (Nat.le_add_left 1 j) ((mem_mker_prod_pow M hJ _ _).1 e p hp))).2 rfl

theorem kcovers_sub {p₀ : ℕ} {I J : Finset ℕ} (hI : PSet q₀ p₀ I) (hJ : J ⊆ I)
    {B : Set (gen Ω)} (h : KCovers (M.ker (∏ p ∈ I, p)) B) :
    KCovers (M.ker (∏ p ∈ J, p)) B := fun g =>
  let ⟨a, ha, e⟩ := h g
  ⟨a, ha, mker_anti M hI.moduli (prod_dvd_prod_of_subset _ _ _ hJ) e⟩

theorem exists_sec {p₀ : ℕ} {I : Finset ℕ} (hI : PSet q₀ p₀ I) {B : Set (gen Ω)}
    (h : KCovers (M.ker (∏ p ∈ I, p)) B) :
    ∃ sec : (mquot M (∏ p ∈ I, p)).G → gen Ω,
      (∀ x, (mquot M (∏ p ∈ I, p)).π (sec x) = x) ∧ ∀ x, sec x ∈ B := by
  choose sec hsec e using fun x => h (Function.surjInv (mquot M (∏ p ∈ I, p)).surj x)
  exact ⟨sec, fun x => ((mquot_eq_iff M hI.moduli _ _).2 (e x)).trans
    (Function.surjInv_eq _ _), hsec⟩

variable (M)

/-- From a cover modulo `∏ I` to a cover modulo `(∏ J)^L` for most of `I`. -/
theorem exists_deepen (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) (hQ : QuasiC)
    (hGo : GowersC) (L : ℕ) :
    ∃ p₀ : ℕ, ∀ θ : ℝ, 0 < θ → ∀ C₀ : ℕ, ∃ C : ℕ, ∀ I, PSet q₀ p₀ I → ∀ A : Set (gen Ω),
      KCovers (M.ker (∏ p ∈ I, p)) (ball A C₀) →
      ∃ J ⊆ I, lsum (I \ J) ≤ θ * lsum I ∧
        KCovers (M.ker (∏ p ∈ J, p ^ L)) (ball A C) := by
  obtain ⟨p₀, hSt⟩ := hS q₀ d Ω M
  obtain ⟨C, p₁, hC⟩ := exists_width_one M hS hFa
  obtain ⟨p₂, hG⟩ := exists_goodPrime M hLa
  obtain ⟨r, p₃, hmix⟩ := exists_mix M hS hFa hQ hGo
  obtain ⟨n, p₄, h, hh⟩ := exists_shift M
  obtain ⟨n', p₅, a, ha⟩ := exists_brk M
  let P := max (max p₀ p₁) (max (max p₂ p₃) (max p₄ p₅))
  refine ⟨P, fun θ hθ C₀ => ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (4 * (M.𝔤.D : ℝ) / θ)
  rw [div_lt_iff₀ hθ] at hT
  refine ⟨ccost n' C₀ (n * (6 * 13 ^ r) * (T * (C₀ + 2000 * (C₀ + C₀ + C₀) + C₀ +
    (C₀ + 2000 * (C₀ + C₀ + C₀) + C₀)))) L, fun I hI A hcov => ?_⟩
  have hlt : ∀ {k}, k ≤ P → ∀ p ∈ I, k < p := fun hk p hp => hk.trans_lt (hI p hp).2.2
  have h1 : ∀ p ∈ I, p₁ < p := hlt (le_max_of_le_left (le_max_right _ _))
  have h2 : ∀ p ∈ I, p₂ < p := hlt (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
  have h3 : ∀ p ∈ I, p₃ < p := hlt (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
  have h4 : ∀ p ∈ I, p₄ < p := hlt (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have h5 : ∀ p ∈ I, p₅ < p := hlt (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hI0 : PSet q₀ p₀ I := hI.mono (le_max_of_le_left (le_max_left _ _))
  have E : ESet M C p₀ I := ⟨hSt, hI0, fun p hp => hG p (hI p hp).1 (hI p hp).2.1 (h2 p hp),
    fun J hJ => hC J ((hI.sub hJ).mono (le_max_of_le_left (le_max_right _ _)))⟩
  obtain ⟨sec, hs, hb⟩ := exists_sec hI0 hcov
  obtain ⟨s, hloss⟩ := E.seeds hs (m := 2000) le_rfl hb hθ hT
  have hF := E.lfill_one hs hb s (fun p hp => hmix p (hI p hp).1 (hI p hp).2.1 (h3 p hp)) h
    fun p hp => hh p (hI p hp).1 (hI p hp).2.1 (h4 p hp)
  have hU : unfin M I s.1 ⊆ I := fun p hp => (mem_unfin.1 hp).1
  have hJ : I \ unfin M I s.1 ⊆ I := sdiff_subset
  have hGJ := fun p hp => E.good p (hJ hp)
  refine ⟨_, hJ, by rwa [Finset.sdiff_sdiff_eq_self hU], fun g => ?_⟩
  obtain ⟨b, hb', e⟩ := kcovers_layers (hI0.sub hJ) hGJ (kcovers_sub hI0 hJ hcov)
    (lfill_all hGJ a (fun p hp => ha p (hI p (hJ hp)).1 (h5 p (hJ hp))) hF) L g
  exact ⟨b, hb', mker_anti M (prod_pow_moduli (hI0.sub hJ) _)
    (prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p L.le_succ) e⟩

theorem coreFill_of_deepen (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) (hQ : QuasiC)
    (hGo : GowersC) {p₁ : ℕ} (hsq : SqFill M p₁) (L : ℕ) :
    ∃ p₂, CoreFill (Shared.gens Ω) (moduli q₀) M.ker L p₂ := by
  obtain ⟨p₂, D⟩ := exists_deepen M hS hFa hLa hQ hGo L
  refine ⟨max p₁ p₂, fun η hη => ?_⟩
  obtain ⟨β, hβ, C₀, ℓ₀, H⟩ := hsq (η / 2) (half_pos hη)
  obtain ⟨C, D⟩ := D (η / 2) (half_pos hη) C₀
  refine ⟨β, hβ, max C₀ C, ℓ₀, fun s hs hp hℓ A n hA hn hmass => ?_⟩
  have hP : PSet q₀ (max p₁ p₂) s.primeFactors := fun p hp' =>
    ⟨(prime_of_mem_pf hs hp').1, (prime_of_mem_pf hs hp').2, (hp p hp').1⟩
  obtain ⟨I, hI, hloss, hcov⟩ := H s.primeFactors (hP.mono (le_max_left _ _)) hℓ A n hA
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_left _ _)) (lsum_nonneg _)).trans hn)
    hmass
  obtain ⟨J, hJ, hloss', hcov'⟩ := D I ((hP.sub hI).mono (le_max_right _ _)) _ hcov
  have hJs := hJ.trans hI
  refine ⟨J, hJs, ?_, fun g => ?_⟩
  · have := lsum_sdiff_add hI
    have := lsum_sdiff_add hJ
    have := lsum_sdiff_add hJs
    have := mul_le_mul_of_nonneg_left (lsum_mono hI) (half_pos hη).le
    linarith
  · obtain ⟨a, ha, e⟩ := hcov' g
    exact ⟨a, ball_le (le_max_right _ _) ha, mker_anti M (prod_pow_moduli (hP.sub hJs) L)
      (prod_dvd_prod_of_dvd _ _ fun p hp' => pow_dvd_pow p (hp p (hJs hp')).2) e⟩

end Model

/-- Growth modulo numbers with bounded exponents. -/
theorem bounded (hV : VarjuC) (hFa : FactorsC) (hCo : CosetsC) (hS : StrongC)
    (hLa : LayersC) (hQ : QuasiC) (hGo : GowersC) : BoundedC := fun q₀ d Ω M L =>
  let ⟨_, h⟩ := sqFill M hV hFa hCo hS
  let ⟨_, h'⟩ := coreFill_of_deepen M hS hFa hLa hQ hGo h L
  boundedGrowth_of_core (mfam M) h'

end

end Expansion
