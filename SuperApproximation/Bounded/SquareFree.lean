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

public import SuperApproximation.Bounded.FillReduction
public import SuperApproximation.Multiscale.Flatten
public import SuperApproximation.Bounded.Places

/-!
# Growth modulo square-free numbers

A heavy set for the walk fills, in three steps, the reduction modulo most of the primes
dividing a square-free modulus.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Abstract part -/

section Abstract
variable {Γ G : Type} [Group Γ] [Group G] [Fintype G] [DecidableEq G]

theorem index_ker_of_surj {φ : Γ →* G} (hφ : Function.Surjective φ) :
    φ.ker.index = Fintype.card G := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hφ, Subgroup.card_top,
    Nat.card_eq_fintype_card]

theorem cosetBound_push {Ω : Finset Γ} {φ : Γ →* G} (hφ : Function.Surjective φ) {n : ℕ}
    {c : ℝ} (h : ∀ H : Subgroup Γ, φ.ker ≤ H → ∀ x : Γ,
      pr Ω n (fun g => x⁻¹ * g ∈ H) ≤ exp (-c * log H.index)) :
    CosetBound (cpow (push Ω φ) n) c := by
  intro H _ g
  obtain ⟨x, rfl⟩ := hφ g
  have := h (H.comap φ) (fun g hg => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hg]; exact one_mem _) x
  rw [Subgroup.index_comap_of_surjective _ hφ] at this
  rw [cm, mass_cpow_push]
  refine le_trans (le_of_eq (pr_congr fun g => ?_)) this
  rw [Subgroup.mem_comap, map_mul, map_inv]

/-- A heavy set has a large image when the walk is flat. -/
theorem card_image_ge {Ω : Finset Γ} (φ : Γ →* G) {n : ℕ} {A : Finset Γ} {a b : ℝ}
    (ha : exp a ≤ pr Ω n (· ∈ A)) (hb : nsq (cpow (push Ω φ) n) ≤ exp b) :
    exp (2 * a - b) ≤ #(A.image φ) := by
  have h1 : exp a ≤ ∑ x ∈ A.image φ, cpow (push Ω φ) n x := by
    rw [sum_cpow_push_eq]; exact ha.trans (pr_mono fun g _ hg => mem_image_of_mem _ hg)
  have h2 : exp (2 * a) ≤ #(A.image φ) * exp b := by
    rw [two_mul, Real.exp_add, ← sq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 2).trans ((sq_sum_le_nsq _ _).trans
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
  have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-b)).le
  rwa [← Real.exp_add, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    ← sub_eq_add_neg] at this

end Abstract

namespace Decomp
variable {Γ : Type} [Group Γ] (Dc : Decomp Γ)

theorem surj' : Function.Surjective Dc.π := Dc.surj

theorem mem_ker_π (g : Γ) : g ∈ Dc.π.ker ↔ ∀ i, (Dc.F i).π g = 1 := by
  rw [MonoidHom.mem_ker, funext_iff]; rfl

theorem lsum_image_le (h : ∀ i, Dc.pr i ≤ Fintype.card (Dc.F i).G) (I : Finset (Fin Dc.n)) :
    lsum (I.image Dc.pr) ≤ wt (fun i => (Dc.F i).G) I := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [lsum, wt]
  | insert i I hi ih =>
    rw [image_insert, wt_insert _ hi]
    have h1 : log (Dc.pr i) ≤ lg (fun i => (Dc.F i).G) i := by
      rcases Nat.eq_zero_or_pos (Dc.pr i) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; exact lg_nonneg _ _
      · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (h i))
    have h2 : lsum (insert (Dc.pr i) (I.image Dc.pr)) ≤ log (Dc.pr i) + lsum (I.image Dc.pr) := by
      rw [insert_eq]
      simpa [lsum] using lsum_union_le {Dc.pr i} (I.image Dc.pr)
    linarith

end Decomp

/-- The parameters for filling. -/
theorem sq_params (L D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ u : ℝ, 0 < u ∧ 3 * L * ((3 * u + u) * D) ≤ η := by
  refine ⟨η / (12 * (L + 1) * (D + 1)), by positivity, ?_⟩
  calc _ ≤ 3 * ((L : ℝ) + 1) * ((3 * (η / (12 * (L + 1) * (D + 1))) +
        η / (12 * (L + 1) * (D + 1))) * (D + 1)) := by gcongr <;> linarith
    _ = η := by field_simp; ring

theorem sq_loss {L D u η W ℓ x y : ℝ} (hL : 0 ≤ L) (hu : 0 < u)
    (hp : 3 * L * ((3 * u + u) * D) ≤ η) (hℓ : 0 ≤ ℓ) (hW : W ≤ D * ℓ)
    (hx : x ≤ 3 * L * ((3 * u + u) * W)) (hy : y ≤ x) : y ≤ η * ℓ := by
  calc y ≤ 3 * L * ((3 * u + u) * W) := hy.trans hx
    _ ≤ 3 * L * ((3 * u + u) * (D * ℓ)) := by gcongr
    _ = 3 * L * ((3 * u + u) * D) * ℓ := by ring
    _ ≤ η * ℓ := mul_le_mul_of_nonneg_right hp hℓ

theorem sq_len {C₀ K : ℕ} {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : ((2 * C₀ + 1) * K + 3 : ℕ) ≤ n / ℓ) :
    ⌈C₀ * (log 2 + ℓ)⌉₊ * K ≤ n ∧ 1 ≤ n := by
  rw [le_div_iff₀ (by linarith)] at hn
  push_cast at hn
  have h2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h0 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have hC : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
  have hceil : (⌈C₀ * (log 2 + ℓ)⌉₊ : ℝ) ≤ (2 * C₀ + 1) * ℓ := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (C₀ : ℝ) * (log 2 + ℓ) by positivity)).le
    nlinarith
  have := mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg (α := ℝ) K)
  constructor
  · exact_mod_cast (show ((⌈C₀ * (log 2 + ℓ)⌉₊ * K : ℕ) : ℝ) ≤ n by push_cast; linarith)
  · exact_mod_cast (show (1 : ℝ) ≤ n by
      have : (0 : ℝ) ≤ (2 * C₀ + 1) * K * ℓ := by positivity
      linarith)

/-! ### In the model -/

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

theorem places_nonempty {p : ℕ} (hp : p.Prime) : (places M.𝔤 p).Nonempty := by
  by_contra h
  have h1 := eq_zero_of_places M.𝔤 hp.ne_zero (y := 1) fun x hx => absurd ⟨x, hx⟩ h
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Nonempty (Fin M.𝔤.D) := ⟨⟨0, M.𝔤.D_pos⟩⟩
  exact one_ne_zero h1

/-- A decomposition with the properties of its factors. -/
theorem exists_decomp' {p₀ p₁ : ℕ} (hSt : Strong M p₀)
    {P : ℕ → ∀ (G : Type) [Group G] [Fintype G], Prop}
    (hP : M.AtPlaces p₁ fun p _ G _ _ _ => P p G) {J : Finset ℕ}
    (hJ : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ ∧ max p₀ p₁ < p) :
    ∃ Dc : Decomp (gen Ω), (∀ i, Dc.pr i ∈ J) ∧
      (∀ i, Dc.pr i ≤ Fintype.card (Dc.F i).G ∧ P (Dc.pr i) (Dc.F i).G) ∧
      (∀ p ∈ J, ∃ i, Dc.pr i = p) ∧
      ∀ (I : Finset ℕ), I ⊆ J → ∀ g, g ∈ M.ker (∏ p ∈ I, p) ↔
        ∀ i, Dc.pr i ∈ I → (Dc.F i).π g = 1 := by
  have hJ' : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ ∧ p₀ < p := fun p hp =>
    ⟨(hJ p hp).1, (hJ p hp).2.1, (max_lt_iff.1 (hJ p hp).2.2).1⟩
  obtain ⟨Dc, h1, h2, h3⟩ := exists_decomp M hSt hJ'
  have hF : ∀ i, Dc.pr i ≤ Fintype.card (Dc.F i).G ∧ P (Dc.pr i) (Dc.F i).G := fun i => by
    obtain ⟨x, hx, e⟩ := h2 i
    obtain ⟨a, b, c⟩ := hJ' _ (h1 i)
    rw [e]
    exact ⟨(atPlaces_cquot M hSt.simple a b c hx).2.2,
      atPlaces_cquot M hP a b (max_lt_iff.1 (hJ _ (h1 i)).2.2).2 hx⟩
  refine ⟨Dc, h1, hF, fun p hp => ?_, h3⟩
  by_contra hno
  obtain ⟨x, hx⟩ := places_nonempty M (hJ p hp).1
  obtain ⟨a, b, c⟩ := hJ' p hp
  have hcard := (atPlaces_cquot M hSt.simple a b c hx).2.2
  have hsub : ∀ g, (cquot M p x).π g = 1 := fun g => by
    have : g ∈ M.ker (∏ r ∈ ({p} : Finset ℕ), r) :=
      (h3 {p} (singleton_subset_iff.2 hp) g).2 fun i hi => absurd ⟨i, mem_singleton.1 hi⟩ hno
    rw [prod_singleton] at this
    exact (cquot_eq_one M p x g).2 (mker_le_plker M (prime_mem_moduli a b)
      ((mem_places M.𝔤 a.ne_zero).1 hx).1 this)
  have : Fintype.card (cquot M p x).G ≤ 1 := Fintype.card_le_one_iff.2 fun y z => by
    obtain ⟨y, rfl⟩ := (cquot M p x).surj y
    obtain ⟨z, rfl⟩ := (cquot M p x).surj z
    rw [hsub, hsub]
  have := a.two_le
  omega

/-- Exact filling modulo a product of primes larger than `p₁`. -/
def SqFill (p₁ : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧ ∃ C : ℕ, ∃ ℓ₀ : ℝ, ∀ J : Finset ℕ,
    (∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ ∧ p₁ < p) → ℓ₀ ≤ lsum J →
    ∀ (A : Finset (gen Ω)) (n : ℕ), (∀ a ∈ A, a⁻¹ ∈ A) → C * lsum J ≤ n →
      exp (-β * lsum J) ≤ pr (Shared.gens Ω) n (· ∈ A) →
      ∃ I ⊆ J, lsum (J \ I) ≤ η * lsum J ∧
        KCovers (M.ker (∏ p ∈ I, p)) (ball (A : Set (gen Ω)) C)

/-- Filling when all primes exceed the thresholds of the flattening lemmas. -/
theorem sqFill_aux {p₀ p₂ p₃ L m C₀ M₁ M₂ K : ℕ} {δ₀ c u η : ℝ} (hSt : Strong M p₀)
    (hFa : M.AtPlaces p₂ fun _ _ G _ _ _ => VarjuHyp G L m δ₀)
    (hCo : ∀ q ∈ moduli q₀, Squarefree q →
      (∀ p ∈ q.primeFactors, p₃ < p) → ∀ H : Subgroup (gen Ω), M.ker q ≤ H → ∀ x : gen Ω,
      ∀ n : ℕ, C₀ * log (2 * q) ≤ n →
        walk (Shared.gens Ω) n (fun g => x⁻¹ * g ∈ H) ≤ (H.index : ℝ) ^ (-c))
    (hu : 0 < u) (hpar : 3 * L * ((3 * u + u) * (M.𝔤.D ^ 2 : ℕ)) ≤ η)
    (hflat : ∀ (n : ℕ) (G : Fin n → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)]
      [∀ i, DecidableEq (G i)], (∀ i, M₁ ≤ Fintype.card (G i) ∧ VarjuHyp (G i) L m δ₀) →
      ∀ w : (∀ i, G i) → ℝ, IsProb w → IsSymm w → ∀ n₀ : ℕ,
      (∀ k, n₀ ≤ k → CosetBound (cpow w k) c) → ∀ k, n₀ * K ≤ k →
        nsq (cpow w k) ≤ exp (-((1 - u) * wt G univ)))
    (hfill : ∀ (m : ℕ) (δ₀ : ℝ) (n : ℕ) (G : Fin n → Type) [∀ i, Group (G i)]
      [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)],
      (∀ i, M₂ ≤ Fintype.card (G i) ∧ VarjuHyp (G i) L m δ₀) →
      ∀ (B : Finset (∀ i, G i)) (τ : ℝ), exp ((1 - τ) * wt G univ) ≤ #B →
      ∃ I : Finset (Fin n), wt G Iᶜ ≤ 3 * L * ((τ + u) * wt G univ) ∧
        ∀ x, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, mask I (a * b * c) = mask I x)
    {J : Finset ℕ} (hJ : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ ∧ max p₀ p₂ < p ∧ p₃ < p ∧
      max M₁ M₂ < p) (hℓ : 1 ≤ lsum J) (A : Finset (gen Ω)) (n : ℕ)
    (hn : ((2 * C₀ + 1) * K + 3 : ℕ) * lsum J ≤ n)
    (hmass : exp (-u * lsum J) ≤ pr (Shared.gens Ω) n (· ∈ A)) :
    ∃ I ⊆ J, lsum (J \ I) ≤ η * lsum J ∧
      KCovers (M.ker (∏ p ∈ I, p)) (ball (A : Set (gen Ω)) 3) := by
  have hJ' : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ := fun p hp => ⟨(hJ p hp).1, (hJ p hp).2.1⟩
  have hJp : ∀ p ∈ J, p.Prime := fun p hp => (hJ p hp).1
  have hq := prod_primes_moduli hJ'
  obtain ⟨hnK, hn1⟩ := sq_len hℓ ((le_div_iff₀ (by linarith)).2 hn)
  have hΩ := nonempty_of_pr_pos hn1 ((Real.exp_pos _).trans_le hmass)
  obtain ⟨Dc, hpr, hF, hsurj, hker⟩ := exists_decomp' M hSt
    (P := fun _ G _ _ => VarjuHyp G L m δ₀) hFa fun p hp => ⟨(hJ p hp).1, (hJ p hp).2.1,
      (hJ p hp).2.2.1⟩
  have hker' : Dc.π.ker = M.ker (∏ p ∈ J, p) := by
    ext g; rw [Dc.mem_ker_π, hker J subset_rfl]
    exact ⟨fun h i _ => h i, fun h i => h i (hpr i)⟩
  have hM : ∀ i, max M₁ M₂ ≤ Fintype.card (Dc.F i).G := fun i =>
    (hJ _ (hpr i)).2.2.2.2.le.trans (hF i).1
  set W := wt (fun i => (Dc.F i).G) univ with hWdef
  have hW1 : lsum J ≤ W := by
    have : univ.image Dc.pr = J := by
      ext p; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, e⟩ => e ▸ hpr i, hsurj p⟩
    rw [← this]; exact Dc.lsum_image_le (fun i => (hF i).1) _
  have hW2 : W ≤ (M.𝔤.D ^ 2 : ℕ) * lsum J := by
    rw [hWdef, ← log_card_pi, ← index_ker_of_surj Dc.surj', hker', ← log_prod_primes hJp,
      ← Real.log_pow]
    have := mker_fin M hq
    exact_mod_cast Real.log_le_log (Nat.cast_pos.2 Subgroup.index_pos)
      (Nat.cast_le.2 (mker_size M hq))
  have hlog : log (2 * ((∏ p ∈ J, p : ℕ) : ℝ)) = log 2 + lsum J := by
    rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 hq.1.ne'), log_prod_primes hJp]
  have hnsq := hflat Dc.n (fun i => (Dc.F i).G)
    (fun i => ⟨(le_max_left _ _).trans (hM i), (hF i).2⟩) _
    (isProb_push hΩ Dc.π) (isSymm_push (inv_mem_gens M.valid.2.2) Dc.π) _
    (fun k hk => cosetBound_push Dc.surj' fun H hH x => by
      rw [hker'] at hH
      have := mker_fin M hq
      have : H.FiniteIndex := Subgroup.finiteIndex_of_le hH
      have := hCo _ hq (squarefree_prod_primes hJp)
        (fun p hp => (hJ p (by rwa [Nat.primeFactors_prod hJp] at hp)).2.2.2.1) H hH x k
        (by rw [hlog]; exact Nat.ceil_le.1 hk)
      rwa [walk_eq_pr, rpow_exp Subgroup.index_pos] at this) n hnK
  have hB := card_image_ge Dc.π hmass hnsq
  obtain ⟨I, hI, hcov⟩ := hfill m δ₀ Dc.n (fun i => (Dc.F i).G)
    (fun i => ⟨(le_max_right _ _).trans (hM i), (hF i).2⟩) _ (3 * u)
    ((Real.exp_le_exp.2 (by rw [← hWdef]; nlinarith)).trans hB)
  have hdrop : Iᶜ.image Dc.pr ⊆ J := fun p hp => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hp; exact hpr i
  refine ⟨J \ Iᶜ.image Dc.pr, sdiff_subset, ?_, fun g => ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self hdrop]
    exact sq_loss (Nat.cast_nonneg _) hu hpar (lsum_nonneg _) hW2 hI
      (Dc.lsum_image_le (fun i => (hF i).1) _)
  · obtain ⟨_, ha, _, hb, _, hc, e⟩ := hcov (Dc.π g)
    obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
    refine ⟨a * b * c, mul_mem_ball (mul_mem_ball (mem_ball ha' le_rfl) (mem_ball hb' le_rfl))
      (mem_ball hc' le_rfl), (hker _ sdiff_subset _).2 fun i hi => ?_⟩
    have hiI : i ∈ I := by
      by_contra h
      exact (mem_sdiff.1 hi).2 (mem_image_of_mem _ (mem_compl.2 h))
    have := congrFun e i
    rw [mask_of_mem _ hiI, mask_of_mem _ hiI] at this
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul]
    exact this

/-- Exact filling modulo products of large primes. -/
theorem sqFill (hV : VarjuC) (hFa : FactorsC) (hCo : CosetsC) (hS : StrongC) :
    ∃ p₁, SqFill M p₁ := by
  obtain ⟨p₀, hSt⟩ := hS q₀ d Ω M
  obtain ⟨L, m, p₂, δ₀, hL, hδ₀, hFa⟩ := hFa q₀ d Ω M
  obtain ⟨c, hc, C₀, p₃, hCo⟩ := hCo q₀ d Ω M
  refine ⟨max (max p₀ p₂) p₃, fun η hη => ?_⟩
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨u, hu, hpar⟩ := sq_params L (M.𝔤.D ^ 2) hη3
  obtain ⟨M₁, K, hflat⟩ := vflat hV (m := m) hL hδ₀ hc hu
  obtain ⟨M₂, hfill⟩ := vfill hL hu
  set P := max M₁ M₂
  set ℓ₁ := max (lsum (range (P + 1))) 1 with hℓ₁
  have hℓ₁1 : 1 ≤ ℓ₁ := le_max_right _ _
  refine ⟨u * (η / 3), by positivity, (2 * C₀ + 1) * K + 3, max 1 (ℓ₁ / (η / 3)),
    fun J hJ hℓ A n _ hn hmass => ?_⟩
  have hℓ' : ℓ₁ ≤ η / 3 * lsum J := by
    rw [mul_comm]; exact (div_le_iff₀ hη3).1 ((le_max_right _ _).trans hℓ)
  set J' := {p ∈ J | P < p} with hJ'def
  have hJ' : J' ⊆ J := filter_subset _ _
  have hsmall : lsum (J \ J') ≤ η / 3 * lsum J := by
    refine (lsum_mono fun p hp => ?_).trans ((le_max_left _ _).trans hℓ')
    obtain ⟨a, b⟩ := mem_sdiff.1 hp
    exact mem_range.2 (Nat.lt_succ_of_le (not_lt.1 fun h => b (mem_filter.2 ⟨a, h⟩)))
  have hsplit := lsum_sdiff_add hJ'
  by_cases hbig : η / 3 * lsum J ≤ lsum J'
  swap
  · refine ⟨∅, empty_subset _, by rw [sdiff_empty]; nlinarith [lsum_nonneg J], ?_⟩
    rw [prod_empty]
    exact kcovers_one (mfam M) ⟨one_pos, Nat.coprime_one_left _⟩ _ _
  have hle := lsum_mono hJ'
  obtain ⟨I, hI, hloss, hcov⟩ := sqFill_aux M hSt hFa hCo hu hpar hflat hfill (J := J')
    (fun p hp => by
      obtain ⟨a, b, c⟩ := hJ p (hJ' hp)
      exact ⟨a, b, (max_lt_iff.1 c).1, (max_lt_iff.1 c).2, (mem_filter.1 hp).2⟩)
    (hℓ₁1.trans (hℓ'.trans hbig)) A n
    ((mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans hn)
    ((Real.exp_le_exp.2 (by nlinarith)).trans hmass)
  refine ⟨I, hI.trans hJ', ?_, kcovers_mono hcov (ball_le (Nat.le_add_left _ _))⟩
  have := lsum_sdiff_add (hI.trans hJ')
  have := lsum_sdiff_add hI
  have := mul_le_mul_of_nonneg_left hle hη3.le
  linarith

theorem coreFill_one {p₁ : ℕ} (h : SqFill M p₁) :
    CoreFill (Shared.gens Ω) (moduli q₀) M.ker 1 p₁ := fun η hη => by
  obtain ⟨β, hβ, C, ℓ₀, H⟩ := h η hη
  refine ⟨β, hβ, C, ℓ₀, fun s hs hp hℓ A n hA hn hmass => ?_⟩
  obtain ⟨I, hI, h1, h2⟩ := H s.primeFactors (fun p hp' =>
    ⟨(prime_of_mem_pf hs hp').1, (prime_of_mem_pf hs hp').2, (hp p hp').1⟩) hℓ A n hA hn hmass
  refine ⟨I, hI, h1, ?_⟩
  rwa [exd_eq_prod hI fun p hp' => (hp p hp').2]

end Model

/-- Growth modulo square-free numbers. -/
theorem squareFree (hV : VarjuC) (hFa : FactorsC) (hCo : CosetsC) (hS : StrongC) :
    SquareFreeC := fun q₀ d Ω M =>
  let ⟨_, h⟩ := sqFill M hV hFa hCo hS
  boundedGrowth_of_core (mfam M) (coreFill_one M h)

end

end Expansion
