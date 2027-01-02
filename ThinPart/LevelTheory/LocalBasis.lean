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

public import ThinPart.LevelTheory.AdLat
public import ThinPart.LevelTheory.PlaceVal

@[expose] public section

set_option linter.all false

/-!
# Local bases of lattices and the defect of the Killing form

* `AdLat.ofDet`: the defect `b` of an adjoint lattice may be taken to be the valuation of the
  determinant of the Killing matrix.
* `exists_localBasis`: a finitely generated spanning `O`-module in `F ^ n` is `B O ^ n`.
* `rebase c B`: the bracket `c` in the coordinates given by the columns of `B`.
-/

namespace LevelTheory

open Finset Matrix ThinPart WithZero

noncomputable section

namespace Place

variable {F : Type} [Field F] {P : Place F} {v : Valuation F ℤᵐ⁰} {n : ℕ}
  {M : Matrix (Fin n) (Fin n) F}

/-- An integral matrix over `P.O`. -/
def Dm.lift (h : P.Dm 0 M) : Matrix (Fin n) (Fin n) P.O :=
  Matrix.of fun l m => ⟨M l m, ds_zero_iff.1 (h l m)⟩

theorem Dm.map_lift (h : P.Dm 0 M) : h.lift.map P.O.subtype = M := rfl

theorem dm_map (N : Matrix (Fin n) (Fin n) P.O) : P.Dm 0 (N.map P.O.subtype) :=
  fun l m => ds_zero_iff.2 (N l m).2

theorem Dm.det (h : P.Dm 0 M) : M.det ∈ P.O := by
  rw [← h.map_lift, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h.lift.det.2

theorem Dm.adjugate (h : P.Dm 0 M) : P.Dm 0 M.adjugate := by
  rw [← h.map_lift, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact dm_map _

/-- The inverse of an integral matrix has denominators bounded by the determinant. -/
theorem Dm.inv (h : P.Dm 0 M) {i : ℤ} (hd : P.Ds i M.det⁻¹) : P.Dm i M⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (Dm.smul hd h.adjugate).mono (by omega)

theorem OfVal.ds_inv (h : P.OfVal v) {a : F} (ha : a ≠ 0) : P.Ds (-ord v a) a⁻¹ := by
  rw [h.ds_ord (inv_ne_zero ha), ord_inv ha]

theorem OfVal.ord_nonneg (h : P.OfVal v) {a : F} (ha : a ≠ 0) (hO : a ∈ P.O) : 0 ≤ ord v a :=
  (mem_int ha).1 (h.mem_iff.1 hO)

theorem OfVal.exists_ds (h : P.OfVal v) (a : F) : ∃ i, P.Ds i a :=
  ⟨ord v a, h.ds_iff.2 (by rw [ord, neg_neg]; exact WithZero.le_exp_log)⟩

/-- Finitely many scalars have a common bound. -/
theorem exists_ds_all {ι : Type*} [Finite ι] (h : P.OfVal v) (f : ι → F) :
    ∃ i, ∀ t, P.Ds i (f t) := by
  have := Fintype.ofFinite ι
  exact ⟨-∑ t, |ord v (f t)|, fun t => Ds.mono (i := ord v (f t))
    (h.ds_iff.2 (by rw [ord, neg_neg]; exact WithZero.le_exp_log))
    (neg_le.1 ((neg_le_abs _).trans (single_le_sum (f := fun t => |ord v (f t)|)
      (fun _ _ => abs_nonneg _) (mem_univ t))))⟩

/-! ### Local bases -/

variable (P) in
/-- The `O`-module `B (π ^ i O ^ n)`. -/
def colLat (B : Matrix (Fin n) (Fin n) F) (i : ℤ) : AddSubgroup (Fin n → F) :=
  (P.vlat n i).map (mulVecLin B).toAddMonoidHom

theorem mem_colLat {B : Matrix (Fin n) (Fin n) F} {i : ℤ} {x : Fin n → F} :
    x ∈ P.colLat B i ↔ ∃ y, P.Dv i y ∧ B *ᵥ y = x := Iff.rfl

theorem mem_colLat_iff {B : Matrix (Fin n) (Fin n) F} (hB : IsUnit B.det) {i : ℤ}
    {x : Fin n → F} : x ∈ P.colLat B i ↔ P.Dv i (B⁻¹ *ᵥ x) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change P.Dv i (B⁻¹ *ᵥ B *ᵥ y)
    rwa [mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
  · exact fun h => ⟨_, h, show B *ᵥ B⁻¹ *ᵥ x = x by
      rw [mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]⟩

/-- A matrix maps `B (π ^ i O ^ n)` into `B (π ^ j O ^ n)` exactly when its conjugate has
entries divisible by `π ^ (j - i)`. -/
theorem dm_conj_iff {B : Matrix (Fin n) (Fin n) F} (hB : IsUnit B.det) {i j : ℤ} :
    P.Dm (j - i) (B⁻¹ * M * B) ↔ ∀ x ∈ P.colLat B i, M *ᵥ x ∈ P.colLat B j := by
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    rw [mem_colLat_iff hB]
    change P.Dv j (B⁻¹ *ᵥ M *ᵥ B *ᵥ y)
    rw [mulVec_mulVec, mulVec_mulVec]
    exact (h.app hy).mono (by omega)
  · intro h
    refine Dm.of_mulVec fun l => ?_
    have h1 : P.Dv i (P.π ^ i • Pi.single l 1) := by
      simpa using (Dv.zpow_smul i).2 (Dv.single (P := P) l)
    have h2 := (mem_colLat_iff hB).1 (h _ (mem_colLat.2 ⟨_, h1, rfl⟩))
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_smul] at h2
    rwa [← Dv.zpow_smul i, sub_add_cancel]

/-- The matrix with columns `f m`. -/
def cols {s : Finset (Fin n → F)} (f : Fin n → s) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun l m => (f m).1 l

theorem exists_det_ne_zero {s : Finset (Fin n → F)}
    (hs : Submodule.span F (s : Set (Fin n → F)) = ⊤) :
    ∃ f : Fin n → s, (cols f).det ≠ 0 := by
  classical
  obtain ⟨t, ht, hsp, hli⟩ := exists_linearIndependent F (s : Set (Fin n → F))
  let b := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp, hs])
  have : Finite t := Module.Finite.finite_basis b
  have := Fintype.ofFinite t
  let e : t ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun])
  refine ⟨fun m => ⟨e.symm m, ht (e.symm m).2⟩, ?_⟩
  have : cols (s := s) (fun m => ⟨e.symm m, ht (e.symm m).2⟩) =
      (Pi.basisFun F (Fin n)).toMatrix (b.reindex e) := by
    ext l m; simp [cols, b, Module.Basis.toMatrix_apply]
  rw [this]
  exact ((Pi.basisFun F (Fin n)).isUnit_det (b.reindex e)).ne_zero

/-- Among the bases chosen in a finite spanning set `s` there is one whose `O`-span contains
`s`. -/
theorem exists_localBasis (h : P.OfVal v) {s : Finset (Fin n → F)}
    (hs : Submodule.span F (s : Set (Fin n → F)) = ⊤) :
    ∃ f : Fin n → s, IsUnit (cols f).det ∧ ∀ x ∈ s, x ∈ P.colLat (cols f) 0 := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_det_ne_zero hs
  obtain ⟨f, hf, hmin⟩ := exists_min_image (univ.filter fun f : Fin n → s => (cols f).det ≠ 0)
    (fun f => ord v (cols f).det) ⟨f₀, by simp [hf₀]⟩
  replace hf := (mem_filter.1 hf).2
  have hu : IsUnit (cols f).det := hf.isUnit
  refine ⟨f, hu, fun x hx => (mem_colLat_iff hu).2 fun j => ds_zero_iff.2 ?_⟩
  let f' : Fin n → s := Function.update f j ⟨x, hx⟩
  have e : cols f' = (cols f).updateCol j x := by
    ext l m
    by_cases hm : m = j
    · subst hm; simp [cols, f']
    · simp [cols, f', hm]
  have hc : (cols f).det * ((cols f)⁻¹ *ᵥ x) j = (cols f').det := by
    rw [e, ← cramer_apply, ← det_smul_inv_mulVec_eq_cramer _ _ hu]; rfl
  rcases eq_or_ne (((cols f)⁻¹ *ᵥ x) j) 0 with h0 | h0
  · rw [h0]; exact zero_mem _
  have h1 : (cols f').det ≠ 0 := hc ▸ mul_ne_zero hf h0
  have h2 := hmin f' (by simp [h1])
  rw [← hc, ord_mul hf h0] at h2
  exact h.mem_iff.2 ((mem_int h0).2 (by omega))

end Place

namespace Ad

open Place

variable {F : Type} [Field F] {n : ℕ} {P : Place F} {v : Valuation F ℤᵐ⁰} {c : Bracket n F}

theorem br_bas (c : Bracket n F) (i j : Fin n) : br c (bas i) (bas j) = c i j := by
  ext l; simp [br, Pi.single_apply]

theorem killingMat_mem (hint : ∀ i j l, c i j l ∈ P.O) : P.Dm 0 (killingMat c) := fun i j => by
  have : ∀ i : Fin n, P.Dm 0 (ad c (bas i)) := fun i l m =>
    ds_zero_iff.2 (by simpa [ad, Pi.single_apply] using hint i m l)
  exact ((this i).mul (this j)).trace

/-- The adjoint lattice with defect the valuation of the determinant of the Killing matrix. -/
def AdLat.ofDet (h : P.OfVal v) (hc : IsSemisimple c) (hint : ∀ i j l, c i j l ∈ P.O) :
    AdLat P c where
  ss := hc
  int := hint
  b := (ord v (killingMat c).det).toNat
  dual_mem i := by
    have h0 := hc.nondeg.ne_zero
    have hK := killingMat_mem (P := P) hint
    rw [Int.toNat_of_nonneg (h.ord_nonneg h0 hK.det)]
    exact ((hK.inv (h.ds_inv h0)).app (Dv.single i)).mono (by omega)

theorem AdLat.ofDet_b (h : P.OfVal v) (hc : IsSemisimple c) (hint : ∀ i j l, c i j l ∈ P.O) :
    ((AdLat.ofDet h hc hint).b : ℤ) = ord v (killingMat c).det :=
  Int.toNat_of_nonneg (h.ord_nonneg hc.nondeg.ne_zero (killingMat_mem hint).det)

/-! ### Change of basis -/

/-- The bracket `c` in the coordinates given by the columns of `B`. -/
def rebase (c : Bracket n F) (B : (Mat n F)ˣ) : Bracket n F := fun i j =>
  ((B⁻¹ : (Mat n F)ˣ) : Mat n F) *ᵥ br c ((B : Mat n F) *ᵥ bas i) ((B : Mat n F) *ᵥ bas j)

theorem expand_mulVec (B : Mat n F) (x : Vec n F) : ∑ i, x i • B *ᵥ bas i = B *ᵥ x := by
  conv_rhs => rw [← expand x]
  simp only [mulVec_sum, mulVec_smul]

theorem br_rebase (B : (Mat n F)ˣ) (x y : Vec n F) : br (rebase c B) x y =
    ((B⁻¹ : (Mat n F)ˣ) : Mat n F) *ᵥ br c ((B : Mat n F) *ᵥ x) ((B : Mat n F) *ᵥ y) := by
  let f : Vec n F →ₗ[F] Vec n F →ₗ[F] Vec n F :=
    ((brL c).compl₂ (mulVecLin (B : Mat n F)) ∘ₗ mulVecLin (B : Mat n F)).compr₂
      (mulVecLin ((B⁻¹ : (Mat n F)ˣ) : Mat n F))
  have : brL (rebase c B) = f := LinearMap.ext_basis (Pi.basisFun F (Fin n))
    (Pi.basisFun F (Fin n)) fun i j => by
      simp only [Pi.basisFun_apply, brL_apply, br_bas]; rfl
  exact LinearMap.congr_fun₂ this x y

theorem inv_mulVec_mulVec (B : (Mat n F)ˣ) (x : Vec n F) :
    ((B⁻¹ : (Mat n F)ˣ) : Mat n F) *ᵥ (B : Mat n F) *ᵥ x = x := by
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

theorem mulVec_inv_mulVec (B : (Mat n F)ˣ) (x : Vec n F) :
    (B : Mat n F) *ᵥ ((B⁻¹ : (Mat n F)ˣ) : Mat n F) *ᵥ x = x := by
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

theorem ad_rebase (B : (Mat n F)ˣ) (x : Vec n F) : ad (rebase c B) x =
    ((B⁻¹ : (Mat n F)ˣ) : Mat n F) * ad c ((B : Mat n F) *ᵥ x) * B :=
  ext_iff_mulVec.2 fun y => by
    simp only [← mulVec_mulVec, ad_mulVec, br_rebase]

theorem killing_rebase (B : (Mat n F)ˣ) (x y : Vec n F) :
    killing (rebase c B) x y = killing c ((B : Mat n F) *ᵥ x) ((B : Mat n F) *ᵥ y) := by
  rw [killing, killing, ad_rebase, ad_rebase]
  simp only [mul_assoc, Units.mul_inv_cancel_left]
  rw [← mul_assoc (ad c _), ← mul_assoc, trace_units_conj']

theorem killingMat_rebase (B : (Mat n F)ˣ) :
    killingMat (rebase c B) = (B : Mat n F)ᵀ * killingMat c * B := by
  ext i j
  change killing (rebase c B) (bas i) (bas j) = _
  rw [killing_rebase, kil_eq, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec]
  simp

theorem isSemisimple_rebase (hc : IsSemisimple c) (B : (Mat n F)ˣ) :
    IsSemisimple (rebase c B) where
  alt x := by rw [br_rebase, hc.alt, mulVec_zero]
  jacobi x y z := by
    simp only [br_rebase, mulVec_inv_mulVec, ← mulVec_add, ← hc.jacobi]
  nondeg := by
    rw [killingMat_rebase, det_mul, det_mul, det_transpose]
    have := (isUnit_iff_isUnit_det _).1 B.isUnit
    exact (this.mul hc.nondeg).mul this

theorem det_killingMat_rebase (B : (Mat n F)ˣ) :
    (killingMat (rebase c B)).det = (B : Mat n F).det ^ 2 * (killingMat c).det := by
  rw [killingMat_rebase, det_mul, det_mul, det_transpose]; ring

/-- Conjugation by `B⁻¹`. -/
def conjBy (B : (Mat n F)ˣ) : (Mat n F)ˣ →* (Mat n F)ˣ := (MulAut.conj B⁻¹).toMonoidHom

theorem coe_conjBy (B g : (Mat n F)ˣ) :
    (conjBy B g : Mat n F) = ((B⁻¹ : (Mat n F)ˣ) : Mat n F) * g * B := by
  simp [conjBy]

theorem preserves_conjBy {B g : (Mat n F)ˣ} (hg : PreservesBracket c (g : Mat n F)) :
    PreservesBracket (rebase c B) (conjBy B g : Mat n F) := fun x y => by
  simp only [br_rebase, coe_conjBy, ← mulVec_mulVec, mulVec_inv_mulVec, hg _ _]

theorem isUnit_det_units (B : (Mat n F)ˣ) : IsUnit (B : Mat n F).det :=
  (isUnit_iff_isUnit_det _).1 B.isUnit

theorem dm_conjBy_iff (B g : (Mat n F)ˣ) {i j : ℤ} : P.Dm (j - i) (conjBy B g : Mat n F) ↔
    ∀ x ∈ P.colLat B i, (g : Mat n F) *ᵥ x ∈ P.colLat B j := by
  rw [coe_conjBy, coe_units_inv, dm_conj_iff (isUnit_det_units B)]

theorem dm_conjBy_sub_one_iff (B g : (Mat n F)ˣ) {j : ℤ} :
    P.Dm j ((conjBy B g : Mat n F) - 1) ↔
      ∀ x ∈ P.colLat B 0, ((g : Mat n F) - 1) *ᵥ x ∈ P.colLat B j := by
  rw [← dm_conj_iff (isUnit_det_units B), sub_zero, coe_conjBy, ← coe_units_inv, mul_sub,
    sub_mul, mul_one, Units.inv_mul]

/-- An automorphism preserving the lattice `B O ^ n`, read in the basis `B`. -/
theorem conjBy_mem_aut {B g : (Mat n F)ˣ} (hg : PreservesBracket c (g : Mat n F))
    (h1 : ∀ x ∈ P.colLat B 0, (g : Mat n F) *ᵥ x ∈ P.colLat B 0)
    (h2 : ∀ x ∈ P.colLat B 0, ((g⁻¹ : (Mat n F)ˣ) : Mat n F) *ᵥ x ∈ P.colLat B 0) :
    conjBy B g ∈ AdLat.aut P (rebase c B) :=
  ⟨preserves_conjBy hg, (dm_conjBy_iff B g).2 h1, by rw [← map_inv]; exact (dm_conjBy_iff B _).2 h2⟩

end Ad

end

end LevelTheory
