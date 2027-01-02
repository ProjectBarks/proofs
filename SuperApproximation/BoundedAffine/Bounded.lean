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

public import SuperApproximation.Bounded.Bounded
public import SuperApproximation.BoundedAffine.Fill

/-!
# Growth in `H ⋉ V` modulo numbers with bounded exponents

We cover the adjoint reduction, lift the cover to the Levi reduction, extract seeds for
the vectors and fill them.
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
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-- From a cover of the adjoint reduction to a cover of the affine reduction. -/
theorem exists_afill (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) (hQ : QuasiC)
    (hGo : GowersC) (hCo : CocycleC) (L : ℕ) :
    ∃ p₀ : ℕ, ∀ θ : ℝ, 0 < θ → ∀ C₀ : ℕ, ∃ C : ℕ, ∀ I, PSet q₀ p₀ I → ∀ (A : Set (gen Ω))
      (ℓ : ℝ), 0 < ℓ → lsum I ≤ ℓ → VSel M A ℓ (θ * ℓ / 2) →
      KCovers (M.ker (∏ p ∈ I, p ^ (L + 1))) (ball A C₀) →
      ∃ J ⊆ I, lsum (I \ J) ≤ θ * ℓ ∧
        KCovers (M.kA (∏ p ∈ J, p ^ (L + 1))) (ball A C) := by
  obtain ⟨C, p₁, H⟩ := exists_hset M hS hFa hLa (L + 1)
  obtain ⟨p₂, hG⟩ := exists_agood M hLa hCo
  obtain ⟨r, p₃, hmix⟩ := exists_hmix M hS hFa hLa hQ hGo
  obtain ⟨n, p₄, h, hh⟩ := exists_vshift M
  refine ⟨p₁ + p₂ + p₃ + p₄, fun θ hθ C₀ => ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (16 * (M.n : ℝ) / θ)
  rw [div_lt_iff₀ hθ] at hT
  let C₁ := C * (4 * C₀)
  let C₂ := fcost n r T C₁ (vcost 2000 C₁)
  refine ⟨C₁ + (L + 1) * (C₂ + M.𝔤.D * (4 * (C₁ + C₂))), fun I hI A ℓ hℓ hIℓ hsel hcov => ?_⟩
  obtain ⟨_, E⟩ := H I (hI.mono (by omega))
  have hL := Nat.succ_pos L
  have G : ∀ p ∈ I, AGood M p := fun p hp =>
    hG p (hI p hp).1 (hI p hp).2.1 (lt_of_le_of_lt (by omega) (hI p hp).2.2)
  obtain ⟨sec, hs, hb⟩ := E.exists_sec (E.kcovers hcov)
  obtain ⟨t, ht, s, hloss⟩ := E.vseeds hL G hs hb (m := 2000) (T := T) le_rfl
    (mul_pos hθ hℓ) hsel hIℓ (by
      have := mul_lt_mul_of_pos_right hT hℓ
      have := mul_le_mul_of_nonneg_left hIℓ (Nat.cast_nonneg (α := ℝ) M.n)
      linarith)
  have hF := E.vfill_zero hL G hs hb s
    (fun p hp => hmix p (hI p hp).1 (hI p hp).2.1 (lt_of_le_of_lt (by omega) (hI p hp).2.2)) h
    fun p hp => hh p (hI p hp).1 (hI p hp).2.1 (lt_of_le_of_lt (by omega) (hI p hp).2.2)
  have hU : vunfin M I s.1 ⊆ I := fun p hp => (mem_vunfin.1 hp).1
  exact ⟨_, sdiff_subset, by rwa [Finset.sdiff_sdiff_eq_self hU],
    E.kcovers_aff hL G hs hb sdiff_subset (hF.mono (ball_le (fcost_mono ht)))⟩

/-- A heavy set satisfies `VSel`. -/
theorem exists_vsel (hV : VecSelectionC) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ β : ℝ, 0 < β ∧ ∃ C : ℕ, ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ J : Finset ℕ, PSet q₀ 0 J →
      ℓ₀ ≤ lsum J → ∀ (A : Finset (gen Ω)) (n : ℕ), C * lsum J ≤ n →
      exp (-β * lsum J) ≤ pr (Shared.gens Ω) n (· ∈ A) →
      VSel M A (lsum J) (ϑ * lsum J) := by
  obtain ⟨c, hc, C, N₀, H⟩ := hV q₀ d Ω M ϑ hϑ
  refine ⟨c / 2, half_pos hc, C, N₀ + 1, by positivity,
    fun J hJ hℓ A n hn hmass I l a hI hIJ => ?_⟩
  classical
  have hq := hJ.moduli
  have hlog : log (∏ p ∈ J, p : ℕ) = lsum J := log_prod_primes fun p hp => (hJ p hp).1
  have hℓ0 : 0 < lsum J := lt_of_lt_of_le (by positivity) hℓ
  have hN : N₀ ≤ ∏ p ∈ J, p := by
    have := Real.log_le_self (Nat.cast_nonneg (α := ℝ) (∏ p ∈ J, p))
    exact_mod_cast (show (N₀ : ℝ) ≤ (∏ p ∈ J, p : ℕ) by linarith)
  have hprod : (∏ p ∈ I, p ^ 1) ≤ ∏ p ∈ J, p := by
    simp only [pow_one]
    have : log (∏ p ∈ I, p : ℕ) ≤ log (∏ p ∈ J, p : ℕ) := by
      rwa [hlog, log_prod_primes fun p hp => (hI p hp).1]
    exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.2 (prod_pos fun p hp =>
      (hI p hp).1.pos)) (Nat.cast_pos.2 hq.1)).1 this
  have hw := H _ hq hN I (fun _ => 1) l a (fun _ => 0) hI hprod n (by rwa [hlog])
  rw [walk_eq_pr, rpow_exp hq.1, hlog] at hw
  by_contra hne
  have : pr (Shared.gens Ω) n (· ∈ A) ≤ exp (-c * lsum J) := by
    refine le_trans (pr_mono fun g _ hg => ?_) hw
    have hg' : ϑ * lsum J < badw M I l a g := not_le.1 fun h => hne ⟨g, hg, h⟩
    refine hg'.trans_le (le_of_eq (sum_congr rfl fun p _ => ?_))
    simp
  have : exp (-c * lsum J) < exp (-(c / 2) * lsum J) := Real.exp_lt_exp.2 (by nlinarith)
  linarith

theorem coreFill_aff (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) (hQ : QuasiC)
    (hGo : GowersC) (hCo : CocycleC) (hV : VecSelectionC) {p₁ : ℕ}
    (hsq : SqFill M.toModel p₁) (L : ℕ) :
    ∃ p₂, CoreFill (Shared.gens Ω) (moduli q₀) M.kA L p₂ := by
  obtain ⟨p₂, D⟩ := exists_deepen M.toModel hS hFa hLa hQ hGo (L + 1)
  obtain ⟨p₃, F⟩ := exists_afill M hS hFa hLa hQ hGo hCo L
  refine ⟨p₁ + p₂ + p₃, fun η hη => ?_⟩
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨β, hβ, C₀, ℓ₀, H⟩ := hsq (η / 3) hη3
  obtain ⟨C, D⟩ := D (η / 3) hη3 C₀
  obtain ⟨C', F⟩ := F (η / 3) hη3 C
  obtain ⟨β', hβ', C'', ℓ₁, hℓ₁, V⟩ := exists_vsel M hV (half_pos hη3)
  refine ⟨min β β', lt_min hβ hβ', C₀ + C' + C'', max ℓ₀ ℓ₁,
    fun s hs hp hℓ A n hA hn hmass => ?_⟩
  set J := s.primeFactors
  have hP : PSet q₀ (p₁ + p₂ + p₃) J := fun p hp' =>
    ⟨(prime_of_mem_pf hs hp').1, (prime_of_mem_pf hs hp').2, (hp p hp').1⟩
  have hℓ0 : 0 < lsum J := hℓ₁.trans_le ((le_max_right _ _).trans hℓ)
  have hn' : ∀ k ≤ C₀ + C' + C'', (k : ℝ) * lsum J ≤ n := fun k hk =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hℓ0.le).trans hn
  have hm' : ∀ b, min β β' ≤ b → exp (-b * lsum J) ≤ pr (Shared.gens Ω) n (· ∈ A) :=
    fun b hb => (Real.exp_le_exp.2 (by nlinarith)).trans hmass
  obtain ⟨I, hI, hloss, hcov⟩ := H J (hP.mono (by omega)) ((le_max_left _ _).trans hℓ) A n hA
    (hn' C₀ (by omega)) (hm' β (min_le_left _ _))
  obtain ⟨K, hK, hloss', hcov'⟩ := D I ((hP.sub hI).mono (by omega)) _ hcov
  have hKI := hK.trans hI
  have hsel := V J (hP.mono (Nat.zero_le _)) ((le_max_right _ _).trans hℓ) A n
    (hn' C'' (by omega)) (hm' β' (min_le_right _ _))
  obtain ⟨K', hK', hloss'', hcov''⟩ := F K ((hP.sub hKI).mono (by omega)) _ _ hℓ0
    (lsum_mono hKI) (by rwa [show η / 3 * lsum J / 2 = η / 3 / 2 * lsum J by ring]) hcov'
  have hKs := hK'.trans hKI
  refine ⟨K', hKs, ?_, fun g => ?_⟩
  · have := lsum_sdiff_add hI
    have := lsum_sdiff_add hK
    have := lsum_sdiff_add hK'
    have := lsum_sdiff_add hKs
    have := mul_le_mul_of_nonneg_left (lsum_mono hI) hη3.le
    linarith
  · obtain ⟨a, ha, e⟩ := hcov'' g
    exact ⟨a, ball_le (by omega) ha, kA_anti M (prod_pow_moduli (hP.sub hKs) _)
      (prod_dvd_prod_of_dvd _ _ fun p hp' => pow_dvd_pow p ((hp p (hKs hp')).2.trans
        L.le_succ)) e⟩

end Model

/-- Growth in `H ⋉ V` modulo numbers with bounded exponents. -/
theorem affBounded (hV : VarjuC) (hFa : FactorsC) (hCs : CosetsC) (hS : StrongC)
    (hLa : LayersC) (hQ : QuasiC) (hGo : GowersC) (hCo : CocycleC) (hVs : VecSelectionC) :
    AffBoundedC := fun q₀ d Ω M L =>
  let ⟨_, h⟩ := sqFill M.toModel hV hFa hCs hS
  let ⟨_, h'⟩ := coreFill_aff M hS hFa hLa hQ hGo hCo hVs h L
  boundedGrowth_of_core (afam M) h'

end

end Expansion
