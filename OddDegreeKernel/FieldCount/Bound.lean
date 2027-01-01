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

public import OddDegreeKernel.Prelude
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IntegerLattice
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import all TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import all TauCeti.Algebra.Group.Pi.Finset
import all TauCeti.Algebra.Module.Equiv.Basic
import all TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import all TauCeti.Algebra.Module.ZLattice.Basic
import all TauCeti.Algebra.Module.ZLattice.Covolume
import all TauCeti.Algebra.Module.ZLattice.Dual
import all TauCeti.Algebra.Module.ZLattice.GaugeBasis
import all TauCeti.Algebra.Module.ZLattice.Rank
import all TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import all TauCeti.Algebra.Order.BigOperators.Factorial
import all TauCeti.Analysis.Convex.Body
import all TauCeti.Analysis.Convex.Combination
import all TauCeti.Analysis.Convex.Gauge.Basic
import all TauCeti.Analysis.Convex.Join
import all TauCeti.Analysis.Convex.L1Ball
import all TauCeti.Analysis.Convex.Star
import all TauCeti.Analysis.Convex.Topology
import all TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import all TauCeti.Analysis.InnerProductSpace.Nondegenerate
import all TauCeti.Analysis.Matrix.PosSemidef.Basic
import all TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import all TauCeti.Data.Finset.Pi
import all TauCeti.LinearAlgebra.Basis.Triangular
import all TauCeti.LinearAlgebra.BilinearForm.Basic
import all TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import all TauCeti.LinearAlgebra.Determinant.Prod
import all TauCeti.LinearAlgebra.Dimension.Submodule
import all TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import all TauCeti.LinearAlgebra.Matrix.BilinearForm
import all TauCeti.LinearAlgebra.Matrix.Block
import all TauCeti.LinearAlgebra.Matrix.Module
import all TauCeti.LinearAlgebra.Matrix.PosSemidef
import all TauCeti.LinearAlgebra.Matrix.Symmetric
import all TauCeti.LinearAlgebra.Pi
import all TauCeti.LinearAlgebra.QuadraticForm.Basic
import all TauCeti.Logic.Equiv.Pi
import all TauCeti.MeasureTheory.Constructions.Pi
import all TauCeti.MeasureTheory.Group.FundamentalDomain
import all TauCeti.MeasureTheory.Group.GeometryOfNumbers.SuccessiveMinima
import all TauCeti.MeasureTheory.MeasurableSpace.Pi
import all TauCeti.MeasureTheory.Measure.IntegerSlabs
import all TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Crosspolytope
import all TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import all TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import all TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import all TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IntegerLattice
import all TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# A weak form of Schmidt's bound on the number of fields

Let `K` be a number field of odd degree `n` and discriminant `D`, and `l = ⌊n/3⌋`. Every proper
subfield of `K` has degree at most `l`, so any `l+1` independent algebraic integers generate `K`.
By Minkowski's second theorem (taken from TauCeti, Apache 2.0) such integers exist with house at
most `B`, where `B^(n-l) ≤ √|D|`. A bounded integer combination of them generates `K`. Counting
minimal polynomials shows that at most `C Y^e` fields of degree `n` have `|D| ≤ Y`, where
`e = n(n+1)/(4(n-l))`. For `n ≥ 5` this exponent satisfies `(11/10)(n-1) e < n(n-1)/2`, which is
what the sieve needs from Schmidt's bound.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart

open Module NumberField Polynomial Finset IntermediateField
open scoped Pointwise

namespace FieldCount

section Field

variable {K : Type*} [Field K] [NumberField K]

/-- A proper subfield of a field of odd degree `n` has degree at most `n/3`. -/
theorem three_mul_finrank_le (hn : Odd (finrank ℚ K)) {F : IntermediateField ℚ K} (hF : F ≠ ⊤) :
    3 * finrank ℚ F ≤ finrank ℚ K := by
  have hmul := Module.finrank_mul_finrank ℚ F K
  have hpos : 0 < finrank F K := finrank_pos
  have hodd : Odd (finrank F K) := (Nat.odd_mul.1 (hmul ▸ hn)).2
  have h1 : finrank F K ≠ 1 := fun h => hF (finrank_eq_one_iff_eq_top.1 h)
  have h3 : 3 ≤ finrank F K := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rw [← hmul, mul_comm]
  exact Nat.mul_le_mul_left _ h3

/-- The subfield on which two embeddings agree. -/
noncomputable def eqField (σ τ : K →+* ℂ) : IntermediateField ℚ K :=
  (AlgHom.equalizer σ.toRatAlgHom τ.toRatAlgHom).toIntermediateField fun x hx => by
    change σ x = τ x at hx
    change σ x⁻¹ = τ x⁻¹
    rw [map_inv₀, map_inv₀, hx]

/-- More than `n/3` independent elements separate the complex embeddings. -/
theorem exists_ne_of_linearIndependent (hn : Odd (finrank ℚ K)) {k : ℕ}
    (hk : finrank ℚ K < 3 * k) {a : Fin k → K} (ha : LinearIndependent ℚ a)
    {σ τ : K →+* ℂ} (hστ : σ ≠ τ) : ∃ i, σ (a i) ≠ τ (a i) := by
  by_contra! h
  have hF : eqField σ τ ≠ ⊤ := by
    intro htop
    apply hστ
    ext x
    have : x ∈ eqField σ τ := htop ▸ mem_top
    exact this
  have h3 := three_mul_finrank_le hn hF
  have hli : LinearIndependent ℚ (fun i => (⟨a i, h i⟩ : eqField σ τ)) :=
    LinearIndependent.of_comp (eqField σ τ).val.toLinearMap ha
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

/-- Some `b + c a` with `c ≤ n²` separates every pair of embeddings separated by `b` or `a`. -/
theorem exists_add_mul (b a : K) : ∃ c : ℕ, c ≤ finrank ℚ K ^ 2 ∧
    ∀ σ τ : K →+* ℂ, σ (b + c * a) = τ (b + c * a) → σ b = τ b ∧ σ a = τ a := by
  classical
  let Bad : (K →+* ℂ) × (K →+* ℂ) → ℕ → Prop := fun p c =>
    (p.1 b ≠ p.2 b ∨ p.1 a ≠ p.2 a) ∧ p.1 (b + c * a) = p.2 (b + c * a)
  have huniq : ∀ p c d, Bad p c → Bad p d → c = d := by
    rintro ⟨σ, τ⟩ c d ⟨hsep, hc⟩ ⟨-, hd⟩
    simp only [map_add, map_mul, map_natCast] at hc hd
    by_contra hcd
    have hcd' : (c : ℂ) - d ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hcd)
    have ha : σ a = τ a := by
      have : ((c : ℂ) - d) * (σ a - τ a) = 0 := by linear_combination hc - hd
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hcd')
    have hb : σ b = τ b := by rw [ha] at hc; linear_combination hc
    exact hsep.elim (· hb) (· ha)
  let S : Finset ℕ := univ.image fun p => Classical.epsilon (Bad p)
  have hS : S.card < (range (finrank ℚ K ^ 2 + 1)).card := by
    refine card_image_le.trans_lt ?_
    simp [sq, Embeddings.card K ℂ]
  obtain ⟨c, hc, hcS⟩ := exists_mem_notMem_of_card_lt_card hS
  refine ⟨c, Nat.lt_succ_iff.1 (mem_range.1 hc), fun σ τ heq => ?_⟩
  by_contra! h
  have hbad : Bad (σ, τ) c := ⟨by tauto, heq⟩
  have := huniq _ _ _ hbad (Classical.epsilon_spec (p := Bad (σ, τ)) ⟨c, hbad⟩)
  exact hcS (mem_image.2 ⟨(σ, τ), mem_univ _, this.symm⟩)

/-- A bounded integer combination of `a i`, `i ∈ s`, separating all embeddings they separate. -/
theorem exists_comb {ι : Type*} (a : ι → 𝓞 K) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i, house (a i : K) ≤ B) (s : Finset ι) :
    ∃ b : 𝓞 K, house (b : K) ≤ (1 + (finrank ℚ K : ℝ) ^ 2) ^ s.card * B ∧
      ∀ σ τ : K →+* ℂ, σ b = τ b → ∀ i ∈ s, σ (a i) = τ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa [house] using hB, by simp⟩
  | insert j s hj ih =>
    obtain ⟨b, hb, hsep⟩ := ih
    obtain ⟨c, hc, hcab⟩ := exists_add_mul (b : K) (a j)
    have hcoe : ((b + c * a j : 𝓞 K) : K) = b + c * a j := by simp
    refine ⟨b + c * a j, ?_, fun σ τ h i hi => ?_⟩
    · rw [hcoe, card_insert_of_notMem hj]
      set N : ℝ := (finrank ℚ K : ℝ) ^ 2
      have hcN : (c : ℝ) ≤ N := by simp only [N]; exact_mod_cast hc
      have h1 : (1 : ℝ) ≤ (1 + N) ^ s.card := one_le_pow₀ (by simp [N])
      calc house ((b : K) + c * a j) ≤ house (b : K) + c * house (a j : K) := by
            rw [← house_nat_mul]; exact house_add_le _ _
        _ ≤ (1 + N) ^ s.card * B + N * ((1 + N) ^ s.card * B) := by
            exact add_le_add hb (mul_le_mul hcN ((ha j).trans (le_mul_of_one_le_left hB h1))
              (house_nonneg _) (by positivity))
        _ = (1 + N) ^ (s.card + 1) * B := by ring
    · rw [hcoe] at h
      obtain ⟨h1, h2⟩ := hcab σ τ h
      rcases mem_insert.1 hi with rfl | hi
      · exact h2
      · exact hsep σ τ h1 i hi

/-- An element with distinct images under distinct embeddings generates `K`. -/
theorem natDegree_minpoly_eq {b : K} (h : Function.Injective fun σ : K →+* ℂ => σ b) :
    (minpoly ℚ b).natDegree = finrank ℚ K := by
  classical
  rw [← card_rootSet_eq_natDegree (K := ℂ) (Algebra.IsSeparable.isSeparable ℚ b)
    (IsAlgClosed.splits _), ← Embeddings.card K ℂ, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ← Embeddings.range_eval_eq_rootSet_minpoly,
    Nat.card_range_of_injective h]

open scoped Classical in
/-- There are `l+1` independent algebraic integers of house at most `B`, `B^(n-l) ≤ √|D|`. -/
theorem exists_indep_house_le (l : ℕ) (hl : l < finrank ℚ K) :
    ∃ (B : ℝ) (a : Fin (l + 1) → 𝓞 K), 1 ≤ B ∧
      B ^ (finrank ℚ K - l) ≤ √|(discr K : ℝ)| ∧
      LinearIndependent ℚ (fun i => (a i : K)) ∧ ∀ i, house (a i : K) ≤ B := by
  let U : ConvexBody (mixedEmbedding.mixedSpace K) := ConvexBody.closedBall 0 1 zero_le_one
  have hU : (0 : mixedEmbedding.mixedSpace K) ∈ interior (U : Set _) :=
    ConvexBody.mem_interior_closedBall_self _ zero_lt_one
  have hdim := mixedEmbedding.finrank K
  let i : Fin (finrank ℝ (mixedEmbedding.mixedSpace K)) := ⟨l, hdim ▸ hl⟩
  let lam := ZLattice.successiveMin (mixedEmbedding.integerLattice K) U
  have h1 : ∀ j, 1 ≤ lam j :=
    TauCeti.NumberField.mixedEmbedding.one_le_successiveMin_integerLattice K
  obtain ⟨⟨ht, v, hv, hvL⟩, -⟩ :=
    ZLattice.successiveMin_isLeast (mixedEmbedding.integerLattice K) hU i
  let a : Fin (l + 1) → 𝓞 K := fun j =>
    (TauCeti.NumberField.mixedEmbedding.integerLatticeEquiv K).symm ⟨v j, (hvL j).1⟩
  have ha : ∀ j, mixedEmbedding K (a j : K) = v j := fun j =>
    TauCeti.NumberField.mixedEmbedding.mixedEmbedding_integerLatticeEquiv_symm _
  refine ⟨lam i, a, h1 i, ?_, ?_, fun j => ?_⟩
  · have hcard : (Ici i).card = finrank ℚ K - l := by rw [Fin.card_Ici]; exact congrArg (· - l) hdim
    rw [← hcard, ← prod_const]
    calc ∏ _j ∈ Ici i, lam i ≤ ∏ j ∈ Ici i, lam j :=
          prod_le_prod₀ (fun _ _ => zero_le_one.trans (h1 i)) fun j hj =>
            ZLattice.monotone_successiveMin _ hU (mem_Ici.1 hj)
      _ ≤ ∏ j, lam j := prod_mono_set_of_one_le₀ h1 (subset_univ _)
      _ ≤ _ := TauCeti.NumberField.mixedEmbedding.prod_successiveMin_integerLattice_le K
  · have hv' : LinearIndependent ℚ v := hv.restrict_scalars' ℚ
    refine LinearIndependent.of_comp (mixedEmbedding K).toRatAlgHom.toLinearMap ?_
    rwa [show (mixedEmbedding K).toRatAlgHom.toLinearMap ∘ (fun i => (a i : K)) = v from
      funext ha]
  · have hz := (hvL j).2
    rw [ConvexBody.coe_closedBall, smul_unitClosedBall_of_nonneg ht,
      mem_closedBall_zero_iff] at hz
    rwa [← TauCeti.NumberField.norm_mixedEmbedding, ha]

theorem minpoly_rat_eq (a : 𝓞 K) :
    minpoly ℚ (a : K) = (minpoly ℤ a).map (algebraMap ℤ ℚ) := by
  rw [← RingOfIntegers.minpoly_coe]
  exact minpoly.isIntegrallyClosed_eq_field_fractions' ℚ a.isIntegral_coe

theorem natDegree_minpoly_int (a : 𝓞 K) :
    (minpoly ℤ a).natDegree = (minpoly ℚ (a : K)).natDegree := by
  rw [minpoly_rat_eq, (minpoly.monic a.isIntegral).natDegree_map]

/-- The `i`-th coefficient of the minimal polynomial is at most `(2^n H)^(n-i)`. -/
theorem abs_coeff_minpoly_le (a : 𝓞 K) {H : ℝ} (hH : 0 ≤ H) (ha : house (a : K) ≤ H)
    (i : ℕ) (hi : i < (minpoly ℤ a).natDegree) :
    |((minpoly ℤ a).coeff i : ℝ)| ≤
      (2 ^ (minpoly ℤ a).natDegree * H) ^ ((minpoly ℤ a).natDegree - i) := by
  classical
  have hm := minpoly.monic a.isIntegral
  have h := coeff_le_of_roots_le (f := Int.castRingHom ℂ) (B := H) i hm (IsAlgClosed.splits _)
    fun z hz => by
      have hmap : (minpoly ℤ a).map (Int.castRingHom ℂ) =
          (minpoly ℚ (a : K)).map (algebraMap ℚ ℂ) := by
        rw [minpoly_rat_eq, Polynomial.map_map]; congr 1
      rw [hmap, ← Multiset.mem_toFinset] at hz
      obtain ⟨φ, rfl⟩ := (Embeddings.range_eval_eq_rootSet_minpoly K ℂ (a : K)).symm.subset hz
      exact (norm_embedding_le_house _ φ).trans ha
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at h
  refine h.trans ?_
  rw [mul_pow, mul_comm]
  gcongr
  calc (((minpoly ℤ a).natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ (minpoly ℤ a).natDegree := by
        exact_mod_cast Nat.choose_le_two_pow _ _
    _ ≤ _ := le_self_pow₀ (one_le_pow₀ one_le_two) (by omega)

end Field

/-- The constant in the bound for the house of a generator. -/
def houseConst (n : ℕ) : ℝ := (1 + (n : ℝ) ^ 2) ^ (n / 3 + 1)

theorem one_le_houseConst (n : ℕ) : 1 ≤ houseConst n :=
  one_le_pow₀ (by nlinarith [sq_nonneg (n : ℝ)])

/-- The monic polynomial of degree `n` whose coefficient of `X^(n-1-j)` is `v j`. -/
noncomputable def monicOf {n : ℕ} (v : Fin n → ℤ) : ℤ[X] :=
  X ^ n + ∑ j : Fin n, monomial (n - 1 - j) (v j)

theorem monicOf_coeff {p : ℤ[X]} (hp : p.Monic) {n : ℕ} (hn : p.natDegree = n) :
    monicOf (fun j : Fin n => p.coeff (n - 1 - j)) = p := by
  subst hn
  ext k
  set n := p.natDegree
  rw [monicOf, coeff_add, coeff_X_pow, finsetSum_coeff]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [ite_eq_right hk.ne, zero_add, sum_eq_single ⟨n - 1 - k, by omega⟩]
    · simp [show n - 1 - (n - 1 - k) = k by omega]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ n - 1 - k := fun h => hj (Fin.ext h)
      exact coeff_monomial_of_ne _ (by omega)
    · simp
  · rw [ite_eq_left rfl, hp.coeff_natDegree, sum_eq_zero, add_zero]
    intro j _
    have := j.2
    exact coeff_monomial_of_ne _ (by omega)
  · rw [ite_eq_right hk.ne', coeff_eq_zero_of_natDegree_lt hk, sum_eq_zero, add_zero]
    intro j _
    have := j.2
    exact coeff_monomial_of_ne _ (by omega)

/-- `1 + ⋯ + n`. -/
def weight (n : ℕ) : ℕ := ∑ j ∈ range n, (j + 1)

theorem two_mul_weight (n : ℕ) : 2 * weight n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight, sum_range_succ, mul_add, ← weight, ih]
    ring

/-- The box of coefficient vectors with `|v j| ≤ H^(j+1)`. -/
noncomputable def box (n : ℕ) (H : ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun j => Icc (-(⌊H ^ (j + 1 : ℕ)⌋)) ⌊H ^ (j + 1 : ℕ)⌋

theorem card_box_le (n : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    ((box n H).card : ℝ) ≤ 3 ^ n * H ^ weight n := by
  rw [box, Fintype.card_piFinset, Nat.cast_prod, weight, ← prod_pow_eq_pow_sum,
    ← Fin.prod_univ_eq_prod_range (fun j => H ^ (j + 1))]
  have : (3 : ℝ) ^ n = ∏ _j : Fin n, (3 : ℝ) := by simp
  rw [this, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
  have h1 : 1 ≤ H ^ (j + 1 : ℕ) := one_le_pow₀ hH
  have h0 : 0 ≤ ⌊H ^ (j + 1 : ℕ)⌋ := Int.floor_nonneg.2 (by linarith)
  have hc : ((Icc (-⌊H ^ (j + 1 : ℕ)⌋) ⌊H ^ (j + 1 : ℕ)⌋).card : ℤ) =
      2 * ⌊H ^ (j + 1 : ℕ)⌋ + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have hc' : ((Icc (-⌊H ^ (j + 1 : ℕ)⌋) ⌊H ^ (j + 1 : ℕ)⌋).card : ℝ) =
      2 * (⌊H ^ (j + 1 : ℕ)⌋ : ℝ) + 1 := by exact_mod_cast hc
  rw [hc']
  linarith [Int.floor_le (H ^ (j + 1 : ℕ))]

theorem mem_box {p : ℤ[X]} {n : ℕ} {H : ℝ}
    (h : ∀ i < n, |(p.coeff i : ℝ)| ≤ H ^ (n - i)) :
    (fun j : Fin n => p.coeff (n - 1 - j)) ∈ box n H := by
  rw [box, Fintype.mem_piFinset]
  intro j
  have hj := j.2
  have := h (n - 1 - j) (by omega)
  rw [show n - (n - 1 - j) = j + 1 by omega, abs_le] at this
  have h2 : |p.coeff (n - 1 - j)| ≤ ⌊H ^ (j + 1 : ℕ)⌋ :=
    Int.le_floor.2 (by rw [Int.cast_abs, abs_le]; exact this)
  exact mem_Icc.2 (abs_le.1 h2)

/-- The exponent `n(n+1)/(4(n - ⌊n/3⌋))` in the bound for the number of fields. -/
noncomputable def _root_.LayerPart.fieldCountExp (n : ℕ) : ℝ :=
  (weight n : ℝ) / (2 * (n - n / 3 : ℕ))

theorem pow_root_eq {n : ℕ} (hn : 0 < n) {Y : ℝ} (hY : 0 ≤ Y) :
    (Y ^ (1 / (2 * (n - n / 3 : ℕ) : ℝ))) ^ (n - n / 3) = √Y := by
  have hm : ((n - n / 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - n / 3 ≠ 0 by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY, Real.sqrt_eq_rpow]
  congr 1
  field_simp

theorem pow_root_weight (n : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    (Y ^ (1 / (2 * (n - n / 3 : ℕ) : ℝ))) ^ weight n = Y ^ fieldCountExp n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY, fieldCountExp]
  congr 1
  ring

end FieldCount

open FieldCount

/-- For `n ≥ 5` the exponent suffices for the sieve. -/
theorem fieldCountExp_lt {n : ℕ} (hn : 5 ≤ n) :
    11 / 10 * ((n : ℝ) - 1) * fieldCountExp n < (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hw : 2 * (weight n : ℝ) = n * (n + 1) := by exact_mod_cast two_mul_weight n
  have hm : 2 * (n : ℝ) ≤ 3 * ((n - n / 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * n ≤ 3 * (n - n / 3) by omega)
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < ((n - n / 3 : ℕ) : ℝ) := by linarith
  have key : 11 / 10 * fieldCountExp n < (n : ℝ) / 2 := by
    rw [fieldCountExp, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- A field of odd degree `n` has an integral generator of house `≪ |D|^(1/(2(n-⌊n/3⌋)))`. -/
theorem exists_generator_house_le (K : Type*) [Field K] [NumberField K]
    (hn : Odd (finrank ℚ K)) :
    ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧ (minpoly ℤ a).natDegree = finrank ℚ K ∧
      house (a : K) ≤ houseConst (finrank ℚ K) *
        |(discr K : ℝ)| ^ (1 / (2 * (finrank ℚ K - finrank ℚ K / 3 : ℕ) : ℝ)) := by
  have hpos : 0 < finrank ℚ K := finrank_pos
  obtain ⟨B, a, hB, hBD, hli, ha⟩ :=
    exists_indep_house_le (K := K) (finrank ℚ K / 3) (Nat.div_lt_self hpos (by norm_num))
  obtain ⟨b, hb, hsep⟩ := exists_comb a (zero_le_one.trans hB) ha univ
  have hdeg : (minpoly ℚ (b : K)).natDegree = finrank ℚ K := by
    refine natDegree_minpoly_eq fun σ τ h => ?_
    by_contra hne
    obtain ⟨i, hi⟩ := exists_ne_of_linearIndependent hn (by omega) hli hne
    exact hi (hsep σ τ h i (mem_univ _))
  refine ⟨b, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ _).2 hdeg,
    (natDegree_minpoly_int b).trans hdeg, hb.trans ?_⟩
  rw [card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (one_le_houseConst _))
  rw [← pow_root_eq hpos (abs_nonneg _)] at hBD
  exact le_of_pow_le_pow_left₀ (by omega) (Real.rpow_nonneg (abs_nonneg _) _) hBD

universe u

/-- At most `C Y^e` minimal polynomials, `e = fieldCountExp n`, describe all fields of odd
degree `n` and absolute discriminant at most `Y`. -/
theorem exists_finset_minpoly {n : ℕ} (hn : Odd n) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ∃ F : Finset ℤ[X], (F.card : ℝ) ≤ C * Y ^ fieldCountExp n ∧
      ∀ (K : Type u) [Field K] [NumberField K], finrank ℚ K = n → |(discr K : ℝ)| ≤ Y →
        ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧ minpoly ℤ a ∈ F := by
  classical
  have hpos : 0 < n := hn.pos
  set c : ℝ := 2 ^ n * houseConst n
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_houseConst n)
  refine ⟨3 ^ n * c ^ weight n, by positivity, fun Y hY => ?_⟩
  set G : ℝ := Y ^ (1 / (2 * (n - n / 3 : ℕ) : ℝ))
  have hG : 1 ≤ G := Real.one_le_rpow hY (by positivity)
  refine ⟨(box n (c * G)).image monicOf, ?_, fun K _ _ hK hD => ?_⟩
  · calc (((box n (c * G)).image monicOf).card : ℝ) ≤ (box n (c * G)).card := by
          exact_mod_cast card_image_le
      _ ≤ 3 ^ n * (c * G) ^ weight n := card_box_le n (one_le_mul_of_one_le_of_one_le hc hG)
      _ = _ := by rw [mul_pow, pow_root_weight n (zero_le_one.trans hY), mul_assoc]
  subst hK
  obtain ⟨a, hgen, hdeg, ha⟩ := exists_generator_house_le K hn
  refine ⟨a, hgen, mem_image.2 ⟨_, mem_box fun i hi => ?_,
    monicOf_coeff (minpoly.monic a.isIntegral) hdeg⟩⟩
  have ha' : house (a : K) ≤ houseConst (finrank ℚ K) * G := by
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (one_le_houseConst _)))
    exact Real.rpow_le_rpow (abs_nonneg _) hD (by positivity)
  have := abs_coeff_minpoly_le a ((house_nonneg _).trans ha') ha' i (hdeg ▸ hi)
  rwa [hdeg, ← mul_assoc] at this

/-- At most `C Y^e` pairwise nonisomorphic fields of odd degree `n` have absolute discriminant
at most `Y`, where `e = fieldCountExp n`. -/
theorem card_le_of_discr_le {n : ℕ} (hn : Odd n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ), 1 ≤ Y → ∀ {ι : Type*} (s : Finset ι) (K : ι → Type u)
      [∀ i, Field (K i)] [∀ i, NumberField (K i)],
      (∀ i ∈ s, finrank ℚ (K i) = n ∧ |(discr (K i) : ℝ)| ≤ Y) →
      (∀ i ∈ s, ∀ j ∈ s, Nonempty (K i ≃ₐ[ℚ] K j) → i = j) →
      (s.card : ℝ) ≤ C * Y ^ fieldCountExp n := by
  classical
  obtain ⟨C, hC, hF⟩ := exists_finset_minpoly.{u} hn
  refine ⟨C, hC, fun Y hY ι s K _ _ hK hinj => ?_⟩
  obtain ⟨F, hcard, hmem⟩ := hF Y hY
  have hex : ∀ i ∈ s, ∃ p ∈ F, ∃ x : K i, ℚ⟮x⟯ = ⊤ ∧ minpoly ℚ x = p.map (algebraMap ℤ ℚ) := by
    intro i hi
    obtain ⟨a, hgen, ha⟩ := hmem (K i) (hK i hi).1 (hK i hi).2
    exact ⟨_, ha, a, hgen, minpoly_rat_eq a⟩
  choose! f hf x hx hfx using hex
  refine le_trans ?_ hcard
  refine Nat.cast_le.2 (card_le_card_of_injOn f hf fun i hi j hj hij => hinj i hi j hj ⟨?_⟩)
  exact (PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ _) (hx i hi)).equivOfMinpoly
    (PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ _) (hx j hj))
    (by rw [PowerBasis.ofAdjoinSimpleEqTop_gen, PowerBasis.ofAdjoinSimpleEqTop_gen,
      hfx i hi, hfx j hj, hij])

end LayerPart
