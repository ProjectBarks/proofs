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

public import CubicKernel.Base
public import CubicKernel.Algebra.Norm

@[expose] public section

/-!
# Subfields of a cubic division algebra

The reduced characteristic polynomial, the restriction of the reduced trace and norm to a cubic
subfield, centralizers, conjugacy of embeddings, and integrality.
-/

open TensorProduct CubicKernel.Defs Module Polynomial TauCeti

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Arith

noncomputable section

/-- The monic cubic `X³ - a X² + b X - c`. -/
def cubic {R : Type} [CommRing R] (a b c : R) : R[X] := X ^ 3 - C a * X ^ 2 + C b * X - C c

section Cubic

variable {R : Type} [CommRing R] (a b c : R)

theorem cubic_coeff (n : ℕ) : (cubic a b c).coeff n =
    if n = 0 then -c else if n = 1 then b else if n = 2 then -a else if n = 3 then 1 else 0 := by
  rcases n with _ | _ | _ | _ | n <;> simp [cubic, coeff_X_pow, coeff_C_mul, coeff_X]

theorem cubic_natDegree [Nontrivial R] : (cubic a b c).natDegree = 3 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_) ?_
  · rw [cubic_coeff]; split_ifs <;> first | rfl | omega
  · simp [cubic_coeff]

theorem cubic_monic : (cubic a b c).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, cubic_natDegree, cubic_coeff]; simp

theorem aeval_cubic {A : Type} [Ring A] [Algebra R A] (x : A) :
    aeval x (cubic a b c) = x ^ 3 - a • x ^ 2 + b • x - algebraMap R A c := by
  simp [cubic, Algebra.smul_def]

end Cubic

variable {D : Type} [DivisionRing D] [Algebra ℚ D] [IsCubic D]

/-- The reduced characteristic polynomial. -/
def chi (x : D) : ℚ[X] := cubic (trd x) (mid x) (nrdQ x)

theorem chi_monic (x : D) : (chi x).Monic := cubic_monic ..
theorem chi_natDegree (x : D) : (chi x).natDegree = 3 := cubic_natDegree ..

@[simp] theorem aeval_chi (x : D) : aeval x (chi x) = 0 := by
  rw [chi, aeval_cubic, cube_eq_D]; abel

theorem nrdQ_add_one (x : D) : nrdQ (x + 1) = 1 + mid x + trd x + nrdQ x := by
  have h2 : (x + 1) ^ 2 = x ^ 2 + (2 : ℚ) • x + 1 := by
    rw [two_smul]; noncomm_ring
  have h3 : (x + 1) ^ 3 = x ^ 3 + (3 : ℚ) • x ^ 2 + (3 : ℚ) • x + 1 := by
    rw [show (3 : ℚ) = 2 + 1 by norm_num, add_smul, add_smul, two_smul, two_smul, one_smul,
      one_smul]; noncomm_ring
  simp only [nrdQ_apply, mid, h2, h3, map_add, map_smul, trd_one, smul_eq_mul]; ring

/-- `x` does not lie in `ℚ`. -/
def NonRat (x : D) : Prop := x ∉ Set.range (algebraMap ℚ D)

theorem exists_nonRat : ∃ x : D, NonRat x := by
  by_contra h
  push Not at h
  have : finrank ℚ D = 1 := Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    ⟨(algebraMap ℚ D).injective, fun x ↦ not_not.1 (h x)⟩
  rw [IsCubic.finrank_eq] at this; omega

theorem deg_eq_three : TauCeti.Algebra.deg ℚ D = 3 :=
  TauCeti.Algebra.deg_eq_of_finrank_eq_sq (n := 3) IsCubic.finrank_eq

/-- Evaluation `ℚ[X]/(p) → D` at a root of `p`. -/
def liftD (p : ℚ[X]) (x : D) (h : aeval x p = 0) : AdjoinRoot p →ₐ[ℚ] D :=
  Ideal.Quotient.liftₐ _ (aeval x) fun q hq ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hq
    rw [map_mul, h, zero_mul]

@[simp] theorem liftD_mk (p : ℚ[X]) (x : D) (h : aeval x p = 0) (q : ℚ[X]) :
    liftD p x h (AdjoinRoot.mk p q) = aeval x q := rfl

@[simp] theorem liftD_root (p : ℚ[X]) (x : D) (h : aeval x p = 0) : liftD p x h (AdjoinRoot.root p) = x :=
  aeval_X x

theorem minpoly_eq_chi {x : D} (hx : NonRat x) : minpoly ℚ x = chi x := by
  have hi : IsIntegral ℚ x := .of_finite ℚ x
  have hm := minpoly.monic hi
  have : Fact (Irreducible (minpoly ℚ x)) := ⟨minpoly.irreducible hi⟩
  let f : AdjoinRoot (minpoly ℚ x) →ₐ[ℚ] D :=
    liftD _ x (minpoly.aeval ℚ x)
  have hd := TauCeti.BaseChangeModule.finrank_mul_finrank f
  rw [(AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    IsCubic.finrank_eq] at hd
  have hle : (minpoly ℚ x).natDegree ≤ 3 :=
    (natDegree_le_of_dvd (minpoly.dvd ℚ x (aeval_chi x)) (chi_monic x).ne_zero).trans
      (chi_natDegree x).le
  have h1 : (minpoly ℚ x).natDegree ≠ 1 := fun h ↦ hx (minpoly.natDegree_eq_one_iff.1 h)
  have h3 : (minpoly ℚ x).natDegree = 3 := by
    have hdv : (minpoly ℚ x).natDegree ∣ 9 := Dvd.intro _ hd
    interval_cases (minpoly ℚ x).natDegree <;> simp_all
  exact (eq_of_monic_of_dvd_of_natDegree_le hm (chi_monic x) (minpoly.dvd ℚ x (aeval_chi x))
    (by rw [h3, chi_natDegree])).symm

theorem chi_irreducible {x : D} (hx : NonRat x) : Irreducible (chi x) :=
  minpoly_eq_chi hx ▸ minpoly.irreducible (.of_finite ℚ x)

/-- A monic cubic vanishing at a nonrational `x` is its reduced characteristic polynomial. -/
theorem eq_chi {x : D} (hx : NonRat x) {p : ℚ[X]} (hp : p.Monic) (hd : p.natDegree = 3)
    (h : aeval x p = 0) : p = chi x := by
  rw [← minpoly_eq_chi hx]
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (.of_finite ℚ x)) hp
    (minpoly.dvd ℚ x h) ?_
  rw [hd, minpoly_eq_chi hx, chi_natDegree]

/-! ## Embeddings of cubic fields -/

section Emb

variable {L : Type} [Field L] [Algebra ℚ L] (f : L →ₐ[ℚ] D) (hL : finrank ℚ L = 3)
include hL

theorem finrank_bcm : finrank L (BaseChangeModule f) = 3 := by
  have := BaseChangeModule.finrank_mul_finrank f
  rw [hL, IsCubic.finrank_eq] at this; omega

/-- A cubic subfield splits `D`. -/
def splitOfEmb : L ⊗[ℚ] D ≃ₐ[L] M3 L :=
  (BaseChangeModule.algEquivEnd f (hL.trans deg_eq_three.symm)).trans
    (algEquivMatrix (finBasisOfFinrankEq L _ (finrank_bcm f hL)))

theorem trd_emb (y : L) : trd (f y) = Algebra.trace ℚ L y := by
  have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by omega)
  let u : Module.End L (BaseChangeModule f) := algebraMap L _ y
  have hu : (BaseChangeModule.of f).symm.conj (u.restrictScalars ℚ) =
      LinearMap.mulRight ℚ (f y) := by
    ext z; simp [u, LinearEquiv.conj_apply]
  have h1 : LinearMap.trace ℚ D (LinearMap.mulRight ℚ (f y)) = 3 * Algebra.trace ℚ L y := by
    rw [← hu, LinearMap.trace_conj', LinearMap.trace_restrictScalars]
    have : LinearMap.trace L _ u = (3 : ℚ) • y := by
      simp only [u, Algebra.algebraMap_eq_smul_one (A := Module.End L _), map_smul,
        LinearMap.trace_one, finrank_bcm f hL]
      simp [Algebra.smul_def, mul_comm]
    rw [this, map_smul, smul_eq_mul]
  let r : D →ₗ[ℚ] ℚ := LinearMap.trace ℚ D ∘ₗ (LinearMap.mul ℚ D).flip
  have h2 := trd_unique r (fun a b ↦ by
    have : ∀ a b : D, LinearMap.mulRight ℚ (a * b) =
        LinearMap.mulRight ℚ b * LinearMap.mulRight ℚ a := fun a b ↦ by ext; simp [mul_assoc]
    change LinearMap.trace ℚ D (LinearMap.mulRight ℚ (a * b)) =
      LinearMap.trace ℚ D (LinearMap.mulRight ℚ (b * a))
    rw [this, this b, LinearMap.trace_mul_comm]) (f y)
  have h3 : r 1 = 9 := by
    change LinearMap.trace ℚ D (LinearMap.mulRight ℚ 1) = 9
    rw [show LinearMap.mulRight ℚ (1 : D) = 1 by ext; simp, LinearMap.trace_one,
      IsCubic.finrank_eq]; norm_num
  change (3 : ℚ) * LinearMap.trace ℚ D (LinearMap.mulRight ℚ (f y)) = trd (f y) * r 1 at h2
  rw [h1, h3] at h2; linarith

theorem nrdQ_emb (y : L) : nrdQ (f y) = Algebra.norm ℚ y := by
  have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by omega)
  let b := finBasisOfFinrankEq ℚ L hL
  let ρ : L →ₐ[ℚ] M3 ℚ := Algebra.leftMulMatrix b
  have ht : ∀ z, (ρ z).trace = Algebra.trace ℚ L z := fun z ↦ by
    rw [Algebra.trace_eq_matrix_trace b]
  have hn : (ρ y).det = Algebra.norm ℚ y := (Algebra.norm_eq_matrix_det b y).symm
  have := six_mul_det (ρ y)
  rw [← map_pow, ← map_pow, ht, ht, ht, hn] at this
  rw [nrdQ_apply, ← map_pow f, ← map_pow f, trd_emb f hL, trd_emb f hL, trd_emb f hL, ← this]; ring

/-- The image of a cubic field is its own centralizer. -/
theorem mem_range_of_commute {z : D} (hz : ∀ y, f y * z = z * f y) : ∃ y, f y = z := by
  have h := (AlgHom.range_eq_centralizer_iff_finrank_mul_finrank_eq L f).2
    (by rw [hL, IsCubic.finrank_eq])
  have : z ∈ f.range := by
    rw [h, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨y, rfl⟩; exact hz y
  exact this

theorem nonRat_emb {y : L} (hy : y ∉ Set.range (algebraMap ℚ L)) : NonRat (f y) := by
  rintro ⟨a, ha⟩
  exact hy ⟨a, f.toRingHom.injective (show f _ = f y by rw [f.commutes, ha])⟩

end Emb

/-- Two embeddings of a field into `D` are conjugate. -/
theorem exists_conj_emb {L : Type} [Field L] [Algebra ℚ L] (f g : L →ₐ[ℚ] D) :
    ∃ u : Dˣ, ∀ y, g y = u * f y * ↑u⁻¹ := by
  obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := L ⊗[ℚ] D)
    (M := BaseChangeModule f) (N := BaseChangeModule g) ℚ
    (by rw [BaseChangeModule.finrank_eq, BaseChangeModule.finrank_eq])
  set u := (BaseChangeModule.of g).symm (e (BaseChangeModule.of f 1)) with hu
  have key : ∀ l z, e (BaseChangeModule.of f (z * f l)) = BaseChangeModule.of g (z * u * g l) := by
    intro l z
    have : BaseChangeModule.of f (z * f l) = (l ⊗ₜ[ℚ] z) • BaseChangeModule.of f 1 := by simp
    rw [this, map_smul, ← (BaseChangeModule.of g).apply_symm_apply (e _),
      BaseChangeModule.smul_of]
  have hne : u ≠ 0 := fun h0 ↦ by
    have := key 1 1
    simp only [map_one, mul_one, h0, mul_zero, map_zero, EmbeddingLike.map_eq_zero_iff] at this
    exact one_ne_zero this
  refine ⟨Units.mk0 u⁻¹ (inv_ne_zero hne), fun y ↦ ?_⟩
  have h1 := key y 1
  have h2 := key 1 (f y)
  simp only [one_mul, map_one, mul_one] at h1 h2
  rw [h1] at h2
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val]
  rw [inv_inv, mul_assoc, ← (BaseChangeModule.of g).injective h2]; simp [hne]

/-! ## The subfield generated by an element -/

theorem exists_emb {x : D} (hx : NonRat x) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (f : L →ₐ[ℚ] D) (y : L),
      finrank ℚ L = 3 ∧ f y = x := by
  have : Fact (Irreducible (chi x)) := ⟨chi_irreducible hx⟩
  refine ⟨AdjoinRoot (chi x), inferInstance, inferInstance,
    liftD _ x (aeval_chi x), AdjoinRoot.root _, ?_,
    liftD_root ..⟩
  rw [(AdjoinRoot.powerBasis (chi_monic x).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    chi_natDegree]

/-- An element commuting with a nonrational `x` is a polynomial in `x`. -/
theorem exists_aeval_of_commute {x z : D} (hx : NonRat x) (hz : Commute x z) :
    ∃ p : ℚ[X], aeval x p = z := by
  have : Fact (Irreducible (chi x)) := ⟨chi_irreducible hx⟩
  let f : AdjoinRoot (chi x) →ₐ[ℚ] D :=
    liftD _ x (aeval_chi x)
  have hf : ∀ p, f (AdjoinRoot.mk _ p) = aeval x p := fun p ↦ rfl
  obtain ⟨y, hy⟩ := mem_range_of_commute f (by
    rw [(AdjoinRoot.powerBasis (chi_monic x).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      chi_natDegree]) (z := z) fun y ↦ by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [hf]
    have : aeval x p ∈ Subalgebra.centralizer ℚ {z} :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (by
        rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]; simpa using hz.symm.eq))
        (aeval_mem_adjoin_singleton ℚ x)
    rw [Subalgebra.mem_centralizer_iff] at this
    exact (this z rfl).symm
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  exact ⟨p, (hf p).symm.trans hy⟩

/-- Two nonrational elements with the same reduced characteristic polynomial are conjugate. -/
theorem exists_conj_of_chi_eq {x y : D} (hx : NonRat x) (h : chi x = chi y) :
    ∃ u : Dˣ, y = u * x * ↑u⁻¹ := by
  have : Fact (Irreducible (chi x)) := ⟨chi_irreducible hx⟩
  obtain ⟨u, hu⟩ := exists_conj_emb
    (liftD (chi x) x (aeval_chi x))
    (liftD (chi x) y (h ▸ aeval_chi y))
  exact ⟨u, by simpa using hu (AdjoinRoot.root _)⟩

/-! ## Integrality -/

theorem isIntegral_coeffs {x : D} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (trd x) ∧ IsIntegral ℤ (mid x) ∧ IsIntegral ℤ (nrdQ x) := by
  have hm : mid x = nrdQ (x + 1) - 1 - trd x - nrdQ x := by rw [nrdQ_add_one]; ring
  have key : IsIntegral ℤ (trd x) ∧ IsIntegral ℤ (nrdQ x) ∧ IsIntegral ℤ (nrdQ (x + 1)) := by
    by_cases hr : NonRat x
    · obtain ⟨L, _, _, f, y, hL, rfl⟩ := exists_emb hr
      have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by omega)
      have hy : IsIntegral ℤ y := (isIntegral_algHom_iff (f.restrictScalars ℤ)
        f.toRingHom.injective).1 hx
      rw [← map_one f, ← map_add, trd_emb f hL, nrdQ_emb f hL, nrdQ_emb f hL]
      exact ⟨Algebra.isIntegral_trace hy, Algebra.isIntegral_norm ℚ hy,
        Algebra.isIntegral_norm ℚ (hy.add isIntegral_one)⟩
    · obtain ⟨a, rfl⟩ := not_not.1 hr
      have ha : IsIntegral ℤ a := (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := D)).1 hx
      rw [← map_one (algebraMap ℚ D), ← map_add, trd_algebraMap, nrdQ_algebraMap,
        nrdQ_algebraMap]
      exact ⟨(isIntegral_natCast (R := ℤ) (B := ℚ) 3).mul ha, ha.pow 3,
        (ha.add isIntegral_one).pow 3⟩
  refine ⟨key.1, ?_, key.2.1⟩
  rw [hm]
  exact ((key.2.2.sub isIntegral_one).sub key.1).sub key.2.1

theorem isIntegral_trd {x : D} (hx : IsIntegral ℤ x) : IsIntegral ℤ (trd x) :=
  (isIntegral_coeffs hx).1

theorem isIntegral_nrdQ {x : D} (hx : IsIntegral ℤ x) : IsIntegral ℤ (nrdQ x) :=
  (isIntegral_coeffs hx).2.2

theorem isIntegral_mid {x : D} (hx : IsIntegral ℤ x) : IsIntegral ℤ (mid x) :=
  (isIntegral_coeffs hx).2.1

theorem exists_int_of_isIntegral {a : ℚ} (h : IsIntegral ℤ a) : ∃ n : ℤ, (n : ℚ) = a :=
  IsIntegrallyClosed.isIntegral_iff.1 h

/-- The reduced characteristic polynomial of an integral element has integer coefficients. -/
theorem exists_chi_int {x : D} (hx : IsIntegral ℤ x) :
    ∃ a b c : ℤ, (a : ℚ) = trd x ∧ (b : ℚ) = mid x ∧ (c : ℚ) = nrdQ x := by
  obtain ⟨a, ha⟩ := exists_int_of_isIntegral (isIntegral_trd hx)
  obtain ⟨b, hb⟩ := exists_int_of_isIntegral (isIntegral_mid hx)
  obtain ⟨c, hc⟩ := exists_int_of_isIntegral (isIntegral_nrdQ hx)
  exact ⟨a, b, c, ha, hb, hc⟩

/-- An element of norm one in an order has its inverse in the order. -/
theorem inv_mem_of_nrdQ {O : Submodule ℤ D} (hO : IsOrder O) {x : D} (hx : x ∈ O)
    (h : nrdQ x = 1) : x⁻¹ ∈ O := by
  obtain ⟨a, b, -, ha, hb, -⟩ := exists_chi_int (isIntegral_of_mem hO hx)
  have hc := cube_eq_D x
  rw [h, map_one, ← ha, ← hb, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul] at hc
  have : x⁻¹ = x * x - a • x + b • (1 : D) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc, ← sq, ← pow_succ, hc]
    abel
  rw [this]
  exact O.add_mem (O.sub_mem (hO.mul_mem _ hx _ hx) (O.smul_mem _ hx)) (O.smul_mem _ hO.one_mem)

end

end CubicKernel.Arith
