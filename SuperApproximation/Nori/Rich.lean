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

public import SuperApproximation.Definitions

/-!
# Elements of prime order conjugate to their square powers

If `u` has order `p` and is conjugate to `u ^ t²` for every `t ≠ 0`, then every linear
representation of characteristic different from `p` in which `u` acts nontrivially has
dimension at least `(p - 1) / 2`.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Polynomial

noncomputable section

/-- `u ^ p = 1` and `u` is conjugate to `u ^ t²` for every `t ≠ 0`. -/
def Rich (p : ℕ) {A : Type*} [Monoid A] (u : A) : Prop :=
  u ^ p = 1 ∧ ∀ t : ZMod p, t ≠ 0 → ∃ g g' : A, g * g' = 1 ∧ g * u = u ^ (t ^ 2).val * g

theorem Rich.map {p : ℕ} {A B : Type*} [Monoid A] [Monoid B] {u : A} (h : Rich p u)
    (φ : A →* B) : Rich p (φ u) :=
  ⟨by rw [← map_pow, h.1, map_one], fun t ht => by
    obtain ⟨g, g', h1, h2⟩ := h.2 t ht
    exact ⟨φ g, φ g', by rw [← map_mul, h1, map_one], by rw [← map_pow, ← map_mul, ← map_mul, h2]⟩⟩

theorem rich_of_group {p : ℕ} {G : Type*} [Group G] {u : G} (h1 : u ^ p = 1)
    (h2 : ∀ t : ZMod p, t ≠ 0 → ∃ g : G, g * u = u ^ (t ^ 2).val * g) : Rich p u :=
  ⟨h1, fun t ht => let ⟨g, hg⟩ := h2 t ht; ⟨g, g⁻¹, mul_inv_cancel g, hg⟩⟩

/-- The nonzero squares modulo `p`. -/
def sqs (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := (univ.erase 0).image fun t => t ^ 2

theorem le_two_mul_card_sqs (p : ℕ) [Fact p.Prime] : p - 1 ≤ 2 * (sqs p).card := by
  have : (univ.erase (0 : ZMod p)).card = p - 1 := by simp
  rw [← this]
  refine card_le_mul_card_image _ 2 fun b hb => ?_
  obtain ⟨t, -, rfl⟩ := mem_image.1 hb
  refine (card_le_card (t := {t, -t}) fun s hs => ?_).trans card_le_two
  have := (mem_filter.1 hs).2
  simpa using sq_eq_sq_iff_eq_or_eq_neg.1 this

section Spec
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem intertwine_aeval {g T S : A} (h : g * T = S * g) (q : K[X]) :
    g * aeval T q = aeval S q * g := by
  have hp : ∀ n : ℕ, g * T ^ n = S ^ n * g := fun n => SemiconjBy.pow_right h n
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, map_add, mul_add, add_mul, hq, hr]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm,
      smul_mul_assoc, hp]

/-- The polynomial `1 + X + ⋯ + X^(p-1)`. -/
def gsum (K : Type*) [Field K] (p : ℕ) : K[X] := ∑ i ∈ range p, X ^ i

theorem aeval_gsum (p : ℕ) (T : A) : aeval T (gsum K p) = ∑ i ∈ range p, T ^ i := by
  simp [gsum]

/-- The minimal polynomial of a nontrivial element of prime order `p` has a primitive
`p`-th root of unity as a root. -/
theorem exists_root_minpoly {p : ℕ} [hp : Fact p.Prime] (hK : (p : K) ≠ 0) {T : A}
    (hT : T ^ p = 1) (h1 : T ≠ 1) (hμ : minpoly K T ≠ 0) :
    ∃ ζ : AlgebraicClosure K, IsPrimitiveRoot ζ p ∧ aeval ζ (minpoly K T) = 0 := by
  have hg : (gsum K p) * (X - 1) = X ^ p - 1 := geom_sum_mul _ _
  have hnc : ¬ IsCoprime (minpoly K T) (gsum K p) := by
    rintro ⟨a, b, hab⟩
    have := congrArg (aeval T) hab
    rw [map_add, map_mul, map_mul, minpoly.aeval, mul_zero, zero_add, map_one] at this
    have h2 := congrArg (aeval T) hg
    simp only [map_mul, map_sub, aeval_X, map_one, map_pow, hT, sub_self] at h2
    apply h1
    rw [← sub_eq_zero, ← one_mul (T - 1)]
    nth_rw 1 [← this]
    rw [mul_assoc, h2, mul_zero]
  have : ∃ z : K[X], ¬ IsUnit z ∧ z ∣ minpoly K T ∧ z ∣ gsum K p := by
    by_contra hc
    push Not at hc
    exact hnc (isCoprime_of_dvd _ _ (fun h => hμ h.1) fun z hz _ hd hd' => hc z hz hd hd')
  obtain ⟨z, hz, hz1, hz2⟩ := this
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) z
    fun h => hz (Polynomial.isUnit_iff_degree_eq_zero.2 h)
  have h3 := aeval_eq_zero_of_dvd_aeval_eq_zero hz2 hζ
  have h4 := congrArg (aeval ζ) hg
  simp only [map_mul, map_sub, aeval_X, map_one, map_pow, h3, zero_mul] at h4
  have hne : ζ ≠ 1 := by
    rintro rfl
    rw [aeval_gsum] at h3
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h3
    exact hK ((algebraMap K (AlgebraicClosure K)).injective (by rw [map_natCast, h3, map_zero]))
  exact ⟨ζ, IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (sub_eq_zero.1 h4.symm) hne),
    aeval_eq_zero_of_dvd_aeval_eq_zero hz1 hζ⟩

/-- The bound in terms of the degree of the minimal polynomial. -/
theorem Rich.le_minpoly {p : ℕ} [hp : Fact p.Prime] (hK : (p : K) ≠ 0) {T : A}
    (h : Rich p T) (h1 : T ≠ 1) (hμ : minpoly K T ≠ 0) :
    p - 1 ≤ 2 * (minpoly K T).natDegree := by
  classical
  obtain ⟨ζ, hζ, hr⟩ := exists_root_minpoly hK h.1 h1 hμ
  refine (le_two_mul_card_sqs p).trans (Nat.mul_le_mul_left 2 ?_)
  have hne : (minpoly K T).map (algebraMap K (AlgebraicClosure K)) ≠ 0 :=
    Polynomial.map_ne_zero hμ
  rw [← natDegree_map (algebraMap K (AlgebraicClosure K)),
    ← card_image_of_injOn (f := fun k : ZMod p => ζ ^ k.val)
      fun a _ b _ e => ZMod.val_injective p (hζ.pow_inj a.val_lt b.val_lt e)]
  refine card_le_degree_of_subset_roots fun w hw => ?_
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hw
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hk
  obtain ⟨g, g', hg, hgT⟩ := h.2 t (ne_of_mem_erase ht)
  have h2 := intertwine_aeval hgT (minpoly K T)
  rw [minpoly.aeval, mul_zero] at h2
  have h3 : aeval (T ^ (t ^ 2).val) (minpoly K T) = 0 := by
    rw [← mul_one (aeval _ _), ← hg, ← mul_assoc, ← h2, zero_mul]
  have h4 : minpoly K T ∣ (minpoly K T).comp (X ^ (t ^ 2).val) :=
    minpoly.dvd K T (by rw [aeval_comp, map_pow, aeval_X, h3])
  have h5 := aeval_eq_zero_of_dvd_aeval_eq_zero h4 hr
  rw [aeval_comp, map_pow, aeval_X] at h5
  rw [mem_roots hne, IsRoot, eval_map, ← aeval_def, h5]

end Spec

theorem Rich.le_card {p : ℕ} [Fact p.Prime] {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (hK : (p : K) ≠ 0) {T : Matrix ι ι K} (h : Rich p T) (h1 : T ≠ 1) :
    p - 1 ≤ 2 * Fintype.card ι := by
  have : Nontrivial (Matrix ι ι K) := ⟨⟨T, 1, h1⟩⟩
  have hi : IsIntegral K T := Matrix.isIntegral T
  refine (h.le_minpoly hK h1 (minpoly.ne_zero hi)).trans (Nat.mul_le_mul_left 2 ?_)
  rw [← Matrix.charpoly_natDegree_eq_dim T]
  exact natDegree_le_of_dvd (minpoly.dvd K T (Matrix.aeval_self_charpoly T))
    (Matrix.charpoly_monic T).ne_zero

theorem Rich.le_finrank {p : ℕ} [Fact p.Prime] {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hK : (p : K) ≠ 0) {T : Module.End K V}
    (h : Rich p T) (h1 : T ≠ 1) : p - 1 ≤ 2 * Module.finrank K V := by
  let φ := (LinearMap.toMatrixAlgEquiv (Module.finBasis K V)).toAlgHom.toRingHom.toMonoidHom
  have := (h.map φ).le_card hK fun e => h1 ((LinearMap.toMatrixAlgEquiv
    (Module.finBasis K V)).injective (e.trans (map_one _).symm))
  rwa [Fintype.card_fin] at this

end

end StrongApprox
