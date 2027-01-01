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

public import OddDegreeKernel.Shell.Real
public import OddDegreeKernel.Shell.Reg
public import OddDegreeKernel.Approx.Unit
public import OddDegreeKernel.Reduction.Frame
import all OddDegreeKernel.Shell.Real
import all OddDegreeKernel.Approx.Unit

/-! # The field inside `D` and its eigenframe -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sh

noncomputable section

open NumberField Module Finset Polynomial Inputs LayerPart.Ord

open Matrix (diagonal diagonal_mul_diagonal)

section Frame
variable {n : ℕ}

/-- A real matrix with distinct real eigenvalues is diagonalizable by `SLₙ(ℝ)`. -/
theorem exists_eigfr [NeZero n] {U : MR n} {r : Fin n → ℝ} (hr : Function.Injective r)
    (hc : U.charpoly = ∏ i, (X - C (r i))) : ∃ h : SL n, U * mt h = mt h * diagonal r := by
  have : ∀ i, ∃ v, v ≠ 0 ∧ U.mulVec v = r i • v := fun i ↦ BB.exists_eigvec (by
    rw [hc, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp))
  choose v hv0 hv using this
  let P : MR n := Matrix.of fun a i ↦ v i a
  have hli : LinearIndependent ℝ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' U) r hr v fun i ↦
      ⟨Module.End.mem_eigenspace_iff.2 (hv i), hv0 i⟩
  have hP : P.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det P).1 (Matrix.linearIndependent_col_iff_isUnit.1 hli)).ne_zero
  let s : Fin n → ℝ := Function.update 1 0 P.det⁻¹
  have hdet : (P * diagonal s).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, prod_update_of_mem (mem_univ _)]
    simp [hP]
  have hUP : U * P = P * diagonal r := BB.mul_eq_mul_diagonal hv
  refine ⟨⟨P * diagonal s, hdet⟩, ?_⟩
  change U * (P * diagonal s) = P * diagonal s * diagonal r
  rw [← mul_assoc, hUP, mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]

theorem diag_comm {r : Fin n → ℝ} (hr : Function.Injective r) {M : MR n}
    (h : M * diagonal r = diagonal r * M) : M = diagonal M.diag := by
  ext i j
  by_cases e : i = j
  · subst e; simp
  · have := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (r i)] at this
    rw [Matrix.diagonal_apply_ne _ e]
    exact (mul_eq_mul_left_iff.1 this).resolve_left fun e' ↦ e (hr e').symm

end Frame

variable {Z : Setup} {L : Type} [Field L] [NumberField L]

theorem aeval_castQ {A : Type} [Ring A] [Algebra ℚ A] (x : A) (f : ℤ[X]) :
    aeval x (castP ℚ f) = aeval x f := by
  rw [show castP ℚ f = f.map (algebraMap ℤ ℚ) from rfl, aeval_map_algebraMap]

theorem castQ_castP (f : ℤ[X]) : castQ ℝ (castP ℚ f) = castP ℝ f := by
  rw [castQ, castP, castP, Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℝ).comp _)]

/-- Every element of `L` is a polynomial in a generator. -/
theorem exists_poly {t : L} (ht : (minpoly ℚ t).natDegree = finrank ℚ L) (y : L) :
    ∃ p : ℚ[X], aeval t p = y := by
  have hi := IsIntegral.of_finite ℚ t
  have : Fact (Irreducible (minpoly ℚ t)) := ⟨minpoly.irreducible hi⟩
  have := (AdjoinRoot.powerBasis (minpoly.ne_zero hi)).finite
  let e := Loc.liftD (minpoly ℚ t) t (minpoly.aeval ℚ t)
  obtain ⟨z, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := e.toLinearMap) (by rw [Loc.finrank_adjoinRoot (minpoly.ne_zero hi), ht])).1
    e.injective y
  induction z using AdjoinRoot.induction_on with
  | ih p => exact ⟨p, rfl⟩

theorem minpoly_eq {f : ℤ[X]} (hm : f.Monic) (hi : Irreducible (castP ℚ f)) {t : L}
    (ht : aeval t f = 0) : minpoly ℚ t = castP ℚ f :=
  (minpoly.eq_of_irreducible_of_monic hi (by rwa [aeval_castQ]) (hm.map _)).symm

/-- The unit `u` as an element of `L`. -/
abbrev uv (u : (𝓞 L)ˣ) : L := ((u : 𝓞 L) : L)

theorem uv_mul (u v : (𝓞 L)ˣ) : uv (u * v) = uv u * uv v := by simp [uv]
theorem uv_one : uv (1 : (𝓞 L)ˣ) = 1 := by simp [uv]
theorem uv_inv (u : (𝓞 L)ˣ) : uv u⁻¹ = (uv u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← uv_mul, inv_mul_cancel, uv_one])

variable (ψ : L →ₐ[ℚ] Z.D)

/-- The norm-one units carried into `O` by `ψ`. -/
def uO (hL : finrank ℚ L = Z.n) : Subgroup (𝓞 L)ˣ where
  carrier := {u | NormOne u ∧ ψ (uv u) ∈ Z.O}
  one_mem' := ⟨normOne_one, by rw [uv_one, map_one]; exact Z.maxO.1.one_mem⟩
  mul_mem' := fun {u v} hu hv ↦ ⟨normOne_mul hu.1 hv.1, by
    rw [uv_mul, map_mul]; exact Z.maxO.1.mul_mem _ hu.2 _ hv.2⟩
  inv_mem' := fun {u} hu ↦ ⟨normOne_inv hu.1, by
    rw [uv_inv, map_inv₀]; exact inv_mem_O hu.2 ((Ap.nrdQ_emb hL ψ _).trans hu.1)⟩

/-- Coset representatives for `uO`. -/
theorem exists_reps_uO (hL : finrank ℚ L = Z.n) (h0 : centIdx Z ψ ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ) (s : κ → (𝓞 L)ˣ), Fintype.card κ = centIdx Z ψ ∧
      (∀ i, NormOne (s i)) ∧ ∀ i j, (s i)⁻¹ * s j ∈ uO ψ hL → i = j := by
  let cos : (𝓞 L)ˣ → Set (𝓞 L)ˣ := fun s ↦ {s' | NormOne s' ∧ ψ (uv (s⁻¹ * s')) ∈ Z.O}
  let κ := {c : Set (𝓞 L)ˣ // ∃ s, NormOne s ∧ c = cos s}
  have : Finite κ := Nat.finite_of_card_ne_zero h0
  have : Fintype κ := Fintype.ofFinite κ
  refine ⟨κ, inferInstance, fun c ↦ c.2.choose, Nat.card_eq_fintype_card.symm,
    fun c ↦ c.2.choose_spec.1, fun i j hij ↦ Subtype.ext ?_⟩
  rw [i.2.choose_spec.2, j.2.choose_spec.2]
  ext s'
  set a := i.2.choose
  set b := j.2.choose
  have key : ∀ x : (𝓞 L)ˣ, NormOne x → (s' ∈ cos x ↔ x⁻¹ * s' ∈ uO ψ hL) := fun x hx ↦
    ⟨fun h ↦ ⟨normOne_mul (normOne_inv hx) h.1, h.2⟩, fun h ↦
      ⟨by simpa using normOne_mul hx h.1, h.2⟩⟩
  rw [key a i.2.choose_spec.1, key b j.2.choose_spec.1,
    show a⁻¹ * s' = a⁻¹ * b * (b⁻¹ * s') by group, Subgroup.mul_mem_cancel_left _ hij]

/-- An element of `Γ` commuting with a generator is a unit of `L`. -/
theorem exists_unit (hL : finrank ℚ L = Z.n) {t : L}
    (ht : (minpoly ℚ t).natDegree = finrank ℚ L) (m : Z.Gamma)
    (hm : ψ t * Z.elt m = Z.elt m * ψ t) : ∃ w ∈ uO ψ hL, ψ (uv w) = Z.elt m := by
  obtain ⟨y, hy⟩ := Loc.mem_range_of_commute ψ
    (hL.trans (TauCeti.Algebra.deg_eq_of_finrank_eq_sq Z.rank).symm) (z := Z.elt m) fun y ↦ by
    obtain ⟨p, rfl⟩ := exists_poly ht y
    rw [← aeval_algHom_apply]
    have : aeval (ψ t) p ∈ Subalgebra.centralizer ℚ {Z.elt m} :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2
        ((Subalgebra.mem_centralizer_iff ℚ).2 (by rintro _ rfl; exact hm.symm)))
        (aeval_mem_adjoin_singleton ℚ (ψ t))
    exact ((Subalgebra.mem_centralizer_iff ℚ).1 this _ rfl).symm
  have hint : ∀ (z : L) (n : Z.Gamma), ψ z = Z.elt n → IsIntegral ℤ z := fun z n hz ↦
    (isIntegral_algHom_iff (ψ.restrictScalars ℤ) ψ.toRingHom.injective).1
      (hz ▸ isIntegral_of_mem Z.maxO.1 (elt_mem n))
  have hinv : Z.elt m * Z.elt m⁻¹ = 1 := congrArg (fun n : Z.Gamma ↦ Z.elt n) (mul_inv_cancel m)
  have hy' : ψ y⁻¹ = Z.elt m⁻¹ := by
    rw [map_inv₀, hy]; exact inv_eq_of_mul_eq_one_right hinv
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [← hy, map_zero, zero_mul] at hinv; exact zero_ne_one hinv
  refine ⟨⟨⟨y, hint y m hy⟩, ⟨y⁻¹, hint _ _ hy'⟩,
    RingOfIntegers.coe_injective (mul_inv_cancel₀ hy0),
    RingOfIntegers.coe_injective (inv_mul_cancel₀ hy0)⟩, ⟨?_, ?_⟩, hy⟩
  · change Algebra.norm ℚ y = 1
    rw [← Ap.nrdQ_emb hL ψ, hy, nrdQ_val]
  · change ψ y ∈ Z.O
    rw [hy]; exact elt_mem m

/-- A frame in which the whole field is diagonal, with the embeddings it defines. -/
theorem exists_fldfr (hL : finrank ℚ L = Z.n) {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = Z.n)
    (hi : Irreducible (castP ℚ f)) {t : L} (ht : aeval t f = 0) {r : Fin Z.n → ℝ}
    (hr : Function.Injective r) (hf : castP ℝ f = ∏ i, (X - C (r i))) :
    ∃ (h : SL Z.n) (σ : Fin Z.n → L →+* ℝ), (∀ i, σ i t = r i) ∧
      ∀ y, toR Z (ψ y) * mt h = mt h * diagonal fun i ↦ σ i y := by
  have hmin := minpoly_eq hm hi ht
  have hchr : chr (ψ t) = castP ℚ f := by
    have h0 : aeval t (chr (ψ t)) = 0 := ψ.toRingHom.injective (by
      change ψ _ = ψ _; rw [← aeval_algHom_apply, aeval_chr, map_zero])
    refine eq_of_monic_of_dvd_of_natDegree_le (hm.map _) (chr_monic _)
      (hmin ▸ minpoly.dvd ℚ t h0) ?_
    rw [chr_natDegree, castP, hm.natDegree_map, hd]
  obtain ⟨h, hh⟩ := exists_eigfr hr (U := toR Z (ψ t)) (by rw [charpoly_rep, hchr, castQ_castP, hf])
  let M : L → MR Z.n := fun y ↦ mt h⁻¹ * toR Z (ψ y) * mt h
  have hM : ∀ y, toR Z (ψ y) * mt h = mt h * M y := fun y ↦ by
    simp only [M, ← mul_assoc, mt_mul_inv, one_mul]
  have hMt : M t = diagonal r := by simp only [M, mul_assoc, hh]; rw [← mul_assoc, mt_inv_mul, one_mul]
  have hmul : ∀ x y, M (x * y) = M x * M y := fun x y ↦ by
    simp only [M, map_mul, mul_assoc]; rw [← mul_assoc (mt h), mt_mul_inv, one_mul]
  have hone : M 1 = 1 := by simp only [M, map_one, mul_one, mt_inv_mul]
  have hdiag : ∀ y, M y = diagonal (M y).diag := fun y ↦ diag_comm hr (by
    rw [← hMt, ← hmul, ← hmul, mul_comm])
  let σ : Fin Z.n → L →+* ℝ := fun i ↦
    { toFun := fun y ↦ M y i i
      map_one' := by simp [hone]
      map_mul' := fun x y ↦ by
        rw [hmul]; conv_lhs => rw [hdiag x, hdiag y, diagonal_mul_diagonal]
        simp
      map_zero' := by simp [M]
      map_add' := fun x y ↦ by simp [M, mul_add, add_mul] }
  refine ⟨h, σ, fun i ↦ ?_, fun y ↦ ?_⟩
  · change M t i i = _; rw [hMt]; simp
  · rw [hM]; exact congrArg _ (hdiag y)

end

end LayerPart.Sh
