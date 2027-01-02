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

public import SuperApproximation.Bounded.Forms
public import SuperApproximation.Bounded.Goursat

/-!
# Non-concentration on cosets modulo square-free numbers
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- The mass of a coset is at most the square root of the mass of the subgroup. -/
theorem sq_pr_coset_le {Γ : Type*} [Group Γ] {Ω : Finset Γ} (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω)
    (H : Subgroup Γ) (x : Γ) (n : ℕ) :
    pr Ω n (fun g => x⁻¹ * g ∈ H) ^ 2 ≤ pr Ω (n + n) (· ∈ H) := by
  rw [pr_add, ← wex_inv hs]
  have : pr Ω n (fun g => x⁻¹ * g ∈ H) ^ 2 =
      wex Ω n fun a => bit (x⁻¹ * a ∈ H) * pr Ω n fun g => x⁻¹ * g ∈ H := by
    rw [wex_mul_right, sq]; rfl
  rw [this]
  refine wex_mono fun a _ => ?_
  by_cases ha : x⁻¹ * a ∈ H
  · rw [bit_pos ha, one_mul]
    refine pr_mono fun b _ hb => ?_
    have := H.mul_mem (H.inv_mem ha) hb
    convert this using 1; group
  · rw [bit_neg ha, zero_mul]; exact pr_nonneg _

theorem kcovers_iff_sup {Γ : Type} [Group Γ] {K H : Subgroup Γ} [K.Normal] :
    KCovers K H ↔ H ⊔ K = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, ha, hg⟩ := h g
    simpa using Subgroup.mul_mem_sup (S := H) ha hg
  · intro h g
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_of_sup_top h g
    exact ⟨x, hx, by simpa using hy⟩

theorem prod_primes_moduli {q₀ : ℕ} {J : Finset ℕ} (hJ : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀) :
    ∏ p ∈ J, p ∈ moduli q₀ :=
  ⟨prod_pos fun p hp => (hJ p hp).1.pos,
    Nat.Coprime.prod_left fun p hp => (prime_mem_moduli (hJ p hp).1 (hJ p hp).2).2⟩

theorem coprime_prod_primes {J : Finset ℕ} (hJ : ∀ p ∈ J, p.Prime) :
    (J : Set ℕ).Pairwise Nat.Coprime := fun p hp p' hp' hne =>
  (Nat.coprime_primes (hJ p hp) (hJ p' hp')).2 hne

section
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- Membership in the kernel of a product of distinct primes. -/
theorem mem_mker_prod {J : Finset ℕ} (hJ : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀) (g : gen Ω) :
    g ∈ M.ker (∏ p ∈ J, p) ↔ ∀ p ∈ J, g ∈ M.ker p := by
  have hm := prod_primes_moduli hJ
  refine ⟨fun h p hp => mker_anti M hm (dvd_prod_of_mem _ hp) h, fun h => ?_⟩
  rw [mem_mker_dv M hm, dv_smat_iff]
  intro i j
  refine dv_iff_dvdS.2 (dvdS_prod J id (fun p hp => (hJ p hp).1.pos)
    (coprime_prod_primes fun p hp => (hJ p hp).1) (Subtype.prop _) fun p hp => ?_)
  exact dv_iff_dvdS.1 (dv_smat_iff.1
    ((mem_mker_dv M (prime_mem_moduli (hJ p hp).1 (hJ p hp).2) g).1 (h p hp)) i j)

/-- The kernels at primes, extended by `⊤`. -/
abbrev pker (p : ℕ) : Subgroup (gen Ω) := (mfam M).ext p

theorem pker_eq {p : ℕ} (hp : p ∈ moduli q₀) : pker M p = M.ker p := (mfam M).ext_eq hp

/-- Goursat's lemma in the model. -/
theorem goursat_model {p₀ p₁ : ℕ} (hSt : Strong M p₀)
    (hN : ∀ p p' : ℕ, p.Prime → p'.Prime → p ≠ p' → ¬ p ∣ q₀ → ¬ p' ∣ q₀ → p₁ < p → p₁ < p' →
      ∀ H : Subgroup (gen Ω), M.ker p ⊓ M.ker p' ≤ H → H ⊔ M.ker p = ⊤ → H ⊔ M.ker p' = ⊤ →
        H = ⊤)
    {J : Finset ℕ} (hJ : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ ∧ max p₀ p₁ < p) {H : Subgroup (gen Ω)}
    (hH : ∀ p ∈ J, H ⊔ M.ker p = ⊤) : H ⊔ M.ker (∏ p ∈ J, p) = ⊤ := by
  have hJ' : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ := fun p hp => ⟨(hJ p hp).1, (hJ p hp).2.1⟩
  have hm : ∀ p ∈ J, p ∈ moduli q₀ := fun p hp => prime_mem_moduli (hJ p hp).1 (hJ p hp).2.1
  have e : meetK (pker M) J = M.ker (∏ p ∈ J, p) := by
    ext g
    rw [mem_meetK, mem_mker_prod M hJ']
    exact forall₂_congr fun p hp => by rw [pker_eq M (hm p hp)]
  rw [← e]
  refine goursat J (fun p hp p' hp' hne => ?_) subset_rfl fun p hp => by
    rw [pker_eq M (hm p hp)]; exact hH p hp
  rw [pker_eq M (hm p hp), pker_eq M (hm p' hp')]
  obtain ⟨a1, a2, a3⟩ := hJ p hp
  obtain ⟨b1, b2, b3⟩ := hJ p' hp'
  rw [max_lt_iff] at a3 b3
  refine ⟨hN p p' a1 b1 hne a2 b2 a3.2 b3.2, hSt.crt p (hm p hp) p' (hm p' hp')
    ((Nat.coprime_primes a1 b1).2 hne) fun t ht => ?_⟩
  rw [Nat.primeFactors_mul a1.ne_zero b1.ne_zero, a1.primeFactors, b1.primeFactors] at ht
  simp only [mem_union, mem_singleton] at ht
  rcases ht with rfl | rfl
  exacts [a3.1, b3.1]

end

/-- Non-concentration on cosets of subgroups modulo square-free numbers. -/
theorem cosets (hS : StrongC) (hA : NonConcC) (hN : NoCommonC) : CosetsC := by
  classical
  intro q₀ d Ω M
  obtain ⟨p₀, hSt⟩ := hS q₀ d Ω M
  obtain ⟨r, σ, v, hO, hspan⟩ := hSt.span
  obtain ⟨C, c, hC, hc, hnc⟩ := hA q₀ d r Ω σ v hO
  obtain ⟨-, -, hσ, hv, -⟩ := hO
  have hx : ∀ g i, InSInt q₀ (act (σ g) v i) := fun g i =>
    sorb_coe σ hσ hv g i ▸ (sorb σ hσ hv g i).2
  obtain ⟨p₁, hN⟩ := hN q₀ d Ω M
  have hD : (0 : ℝ) < (M.𝔤.D ^ 2 : ℕ) := by have := M.𝔤.D_pos; positivity
  obtain ⟨p₂, hp₂⟩ := exists_le_mul_log (log C) (half_pos hc)
  refine ⟨c / 4 / (M.𝔤.D ^ 2 : ℕ), by positivity, ⌈C⌉₊, max (max p₀ p₁) p₂,
    fun q hq hsq hpq H hH x n hn => ?_⟩
  have hJ : ∀ p ∈ q.primeFactors, p.Prime ∧ ¬ p ∣ q₀ := fun p hp => prime_of_mem_pf hq hp
  have hm : ∀ p ∈ q.primeFactors, p ∈ moduli q₀ := fun p hp =>
    prime_mem_moduli (hJ p hp).1 (hJ p hp).2
  have := mker_fin M hq
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le hH
  have hidx : 0 < H.index := Subgroup.index_pos
  rw [walk_eq_pr, rpow_exp hidx]
  set J := {p ∈ q.primeFactors | H ⊔ M.ker p ≠ ⊤} with hJdef
  set J' := {p ∈ q.primeFactors | ¬ H ⊔ M.ker p ≠ ⊤} with hJ'def
  have hJq : J ⊆ q.primeFactors := filter_subset _ _
  have hJ'q : J' ⊆ q.primeFactors := filter_subset _ _
  have hsplit : (∏ p ∈ J, p) * ∏ p ∈ J', p = q :=
    (prod_filter_mul_prod_filter_not _ _ _).trans (Nat.prod_primeFactors_of_squarefree hsq)
  have hmJ := prod_primes_moduli fun p hp => hJ p (hJq hp)
  have hmJ' := prod_primes_moduli fun p hp => hJ p (hJ'q hp)
  -- the index is controlled by the primes with proper image
  have hcov : H ⊔ M.ker (∏ p ∈ J', p) = ⊤ := goursat_model M hSt hN
    (fun p hp => ⟨(hJ p (hJ'q hp)).1, (hJ p (hJ'q hp)).2, (max_lt_iff.1 (hpq p (hJ'q hp))).1⟩)
    fun p hp => not_not.1 (mem_filter.1 hp).2
  have hle : H.index ≤ (M.ker (∏ p ∈ J, p)).index := by
    have := mker_fin M hmJ
    have := mker_normal M hmJ'
    have h1 : M.ker (∏ p ∈ J, p) ⊓ M.ker (∏ p ∈ J', p) ≤ H := by
      refine (mker_crt M hmJ hmJ' ?_).trans (hsplit ▸ hH)
      exact Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun p' hp' =>
        (Nat.coprime_primes (hJ p (hJq hp)).1 (hJ p' (hJ'q hp')).1).2 fun e =>
          (mem_filter.1 hp').2 (e ▸ (mem_filter.1 hp).2)
    have h2 : kcard H (Set.univ : Set (gen Ω)) ≤ kcard H (M.ker (∏ p ∈ J', p)) := by
      unfold kcard
      refine Nat.cast_le.2 (Set.ncard_le_ncard ?_)
      rintro _ ⟨g, -, rfl⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := exists_of_sup_top hcov g
      have hv' := (mker_normal M hmJ').conj_mem v hv u
      refine ⟨_, hv', mk_eq_mk.2 ?_⟩
      convert hu using 1; group
    have h3 : kcard H (M.ker (∏ p ∈ J', p)) ≤ kcard (M.ker (∏ p ∈ J, p)) (M.ker (∏ p ∈ J', p)) :=
      kcard_le_of_map id (fun _ => id) fun a ha b hb h => h1 ⟨h, Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) hb⟩
    rw [kcard_univ] at h2
    exact_mod_cast h2.trans (h3.trans kcard_le_index)
  rcases J.eq_empty_or_nonempty with hJ0 | ⟨p, hp⟩
  · rw [hJ0, prod_empty] at hle
    have h1 := mker_size M (show 1 ∈ moduli q₀ from ⟨one_pos, Nat.coprime_one_left _⟩)
    rw [one_pow] at h1
    rw [show H.index = 1 by omega]
    simpa using pr_le_one _
  -- the form
  have hform : ∀ p ∈ J, ∃ l : Fin r → ℤ, (∃ j, ¬ (p : ℤ) ∣ l j) ∧
      ∀ g ∈ H, DvdS q₀ p (formAt σ v l g) := by
    intro p hp
    have := mker_normal M (hm p (hJq hp))
    by_contra hno
    refine (mem_filter.1 hp).2 (kcovers_iff_sup.1 (hspan p (hJ p (hJq hp)).1
      (hJ p (hJq hp)).2 ((max_lt_iff.1 (max_lt_iff.1 (hpq p (hJq hp))).1).1) H fun l hl => ?_))
    by_contra hno'
    exact hno ⟨l, hl p (hJ p (hJq hp)).1 dvd_rfl, fun g hg => by
      by_contra h; exact hno' ⟨g, hg, h⟩⟩
  choose! l hl1 hl2 using hform
  obtain ⟨z, hz1, hz2⟩ := exists_form_crt J (fun p hp => (hJ p (hJq hp)).1) l hl1
  have hJle : (∏ p ∈ J, p) ≤ q := Nat.le_of_dvd hq.1 ⟨_, hsplit.symm⟩
  have hlogle : log (∏ p ∈ J, p : ℕ) ≤ log q :=
    Real.log_le_log (Nat.cast_pos.2 hmJ.1) (Nat.cast_le.2 hJle)
  have hn' : C * log (2 * (∏ p ∈ J, p : ℕ)) ≤ (n + n : ℕ) := by
    refine le_trans ?_ (hn.trans (Nat.cast_le.2 (Nat.le_add_right n n)))
    have h0 : 0 ≤ log (2 * (∏ p ∈ J, p : ℕ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (∏ p ∈ J, p : ℕ) := Nat.one_le_cast.2 hmJ.1
      linarith)
    refine mul_le_mul (Nat.le_ceil C) ?_ h0 (Nat.cast_nonneg _)
    have := Nat.cast_pos (α := ℝ).2 hmJ.1
    gcongr
  have hbound := hnc _ hmJ z hz1 (n + n) hn'
  rw [walk_eq_pr, rpow_exp hmJ.1] at hbound
  have hbound' : pr (Shared.gens Ω) (n + n) (· ∈ H) ≤ C * exp (-c * log (∏ p ∈ J, p : ℕ)) := by
    refine (pr_mono fun g _ hg => ?_).trans hbound
    exact dvdS_prod J id (fun p hp => (hm p (hJq hp)).1)
      (coprime_prod_primes fun p hp => (hJ p (hJq hp)).1) (inSInt_dot (hx g) z) fun p hp =>
        dvdS_congr (hx g) (hz2 p hp) (hl2 p hp g hg)
  have hsq2 := (sq_pr_coset_le (Ω := Shared.gens Ω) (inv_mem_gens M.valid.2.2) H x n).trans
    hbound'
  have hCp : log C ≤ c / 2 * log (∏ p ∈ J, p : ℕ) := by
    refine (hp₂ p ((max_lt_iff.1 (hpq p (hJq hp))).2).le).trans ?_
    gcongr
    · exact Nat.cast_pos.2 (hm p (hJq hp)).1
    · exact Nat.le_of_dvd hmJ.1 (dvd_prod_of_mem _ hp)
  set ℓ := log (∏ p ∈ J, p : ℕ) with hℓ
  set E : ℝ := ((M.𝔤.D ^ 2 : ℕ) : ℝ) with hE
  have hlogI : log H.index ≤ E * ℓ := by
    rw [hE, hℓ, ← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.2 hidx) (by exact_mod_cast hle.trans (mker_size M hmJ))
  refine le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le (hsq2.trans ?_)
  rw [← Real.exp_log (show 0 < C by linarith), ← Real.exp_add, ← Real.exp_nat_mul,
    Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left hlogI (show 0 ≤ c / 2 / E by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne'] at this
  have e : ((2 : ℕ) : ℝ) * (-(c / 4 / E) * log H.index) = -(c / 2 / E * log H.index) := by
    push_cast; ring
  rw [e]; linarith

end

end Expansion
