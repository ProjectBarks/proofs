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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Algebra.Basic
public import ThinPart.Quaternion.Lattice.Short

@[expose] public section

set_option linter.all false

/-!
# The archimedean completion `D ⊗ ℝ` and its standard lattice
-/

set_option linter.unusedSectionVars false

namespace GapTheory.QF.Lattice

open NumberField NumberField.mixedEmbedding Module GapTheory.QF.Algebra

noncomputable section

/-! ### Determinant of left multiplication -/

section Det

variable {R : Type} [CommRing R] {a b : R}

/-- Matrix of left multiplication. -/
def lmat (x : Q R a b) : Matrix (Fin 4) (Fin 4) R :=
  !![x.re, a * x.imI, b * x.imJ, -(a * b * x.imK);
     x.imI, x.re, b * x.imK, -(b * x.imJ);
     x.imJ, -(a * x.imK), x.re, a * x.imI;
     x.imK, -x.imJ, x.imI, x.re]

theorem lmat_mulVec (x y : Q R a b) : (lmat x).mulVec (coord y) = coord (x * y) := by
  funext i
  fin_cases i <;> simp [lmat, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem toLin_lmat (x : Q R a b) :
    Matrix.toLin (QuaternionAlgebra.basisOneIJK a 0 b) (QuaternionAlgebra.basisOneIJK a 0 b)
      (lmat x) = LinearMap.mulLeft R x := by
  refine LinearMap.ext fun y => (QuaternionAlgebra.basisOneIJK a 0 b).repr.injective
    (DFunLike.coe_injective ?_)
  rw [Matrix.repr_toLin]
  exact lmat_mulVec x y

theorem det_mulLeft (x : Q R a b) : LinearMap.det (LinearMap.mulLeft R x) = (lmat x).det := by
  rw [← toLin_lmat, LinearMap.det_toLin]

theorem det_lmat_star (ha : IsUnit a) (hb : IsUnit b) (x : Q R a b) :
    (lmat (star x)).det = (lmat x).det := by
  let G : Matrix (Fin 4) (Fin 4) R := Matrix.diagonal ![1, -a, -b, a * b]
  have hG : IsUnit G.det := by
    simp only [G, Matrix.det_diagonal, Fin.prod_univ_four]
    simpa using (ha.mul hb).mul (ha.mul hb)
  have key : (lmat x).transpose * G = G * lmat (star x) := by
    ext i j
    simp only [G, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [lmat] <;> ring
  have := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm] at this
  exact (hG.mul_left_cancel this).symm

theorem det_lmat_sq (ha : IsUnit a) (hb : IsUnit b) (x : Q R a b) :
    (lmat x).det ^ 2 = nrd x ^ 4 := by
  have e : (lmat x).det ^ 2 = (lmat (star x)).det * (lmat x).det := by
    rw [det_lmat_star ha hb, sq]
  rw [e, ← det_mulLeft, ← det_mulLeft, ← map_mul,
    show LinearMap.mulLeft R (star x) * LinearMap.mulLeft R x =
      LinearMap.mulLeft R (star x * x) from LinearMap.ext fun y => (mul_assoc _ _ _).symm,
    star_mul_self']
  have : LinearMap.mulLeft R (sc (nrd x) : Q R a b) = nrd x • LinearMap.id :=
    LinearMap.ext fun y => sc_mul _ y
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
  nontriviality R
  rw [QuaternionAlgebra.finrank_eq_four]

end Det

/-! ### The space -/

variable {K : Type} [Field K] [NumberField K]

/-- `D ⊗ ℝ`. -/
abbrev V (a b : K) : Type := Q (mixedSpace K) (mixedEmbedding K a) (mixedEmbedding K b)

/-- The embedding `D → D ⊗ ℝ`. -/
abbrev ι (a b : K) : Q K a b →+* V a b := qmap (mixedEmbedding K)

variable {a b : K}

theorem ι_injective : Function.Injective (ι a b) := fun x y h =>
  ext_coord fun i => mixedEmbedding_injective K (by rw [← coord_qmap, ← coord_qmap, h])

variable (K) in
/-- Index set of a `ℤ`-basis of `D`. -/
abbrev Idx : Type := Fin 4 × Free.ChooseBasisIndex ℤ (𝓞 K)

instance : Nonempty (Idx K) := by
  have : Nonempty (Free.ChooseBasisIndex ℤ (𝓞 K)) := (integralBasis K).index_nonempty
  infer_instance

variable (a b) in
/-- Coordinates of `D ⊗ ℝ` in the standard integral basis. -/
def E : V a b ≃ₗ[ℝ] (Idx K → ℝ) where
  toFun x p := (latticeBasis K).repr (coord x p.1) p.2
  invFun v := ofCoord fun i => (latticeBasis K).equivFun.symm fun j => v (i, j)
  map_add' x y := by funext p; simp
  map_smul' r x := by
    funext p
    have : coord (r • x) p.1 = r • coord x p.1 := by
      obtain ⟨i, j⟩ := p; fin_cases i <;> rfl
    simp [this]
  left_inv x := ext_coord fun i => by
    rw [coord_ofCoord]; exact (latticeBasis K).equivFun.symm_apply_apply _
  right_inv v := by
    funext p
    simp only [coord_ofCoord]
    exact congrFun ((latticeBasis K).equivFun.apply_symm_apply fun j => v (p.1, j)) p.2

variable (a b) in
/-- The standard lattice `(𝓞 K)^4 ⊆ D`. -/
def β : (Idx K → ℤ) →+ Q K a b where
  toFun z := ofCoord fun i => ∑ j, z (i, j) • integralBasis K j
  map_zero' := ext_coord fun i => by simp
  map_add' z w := ext_coord fun i => by simp [add_smul, Finset.sum_add_distrib]

theorem E_β (z : Idx K → ℤ) : E a b (ι a b (β a b z)) = castV z := by
  funext ⟨i, j⟩
  change (latticeBasis K).repr (coord (ι a b (ofCoord _)) i) j = _
  rw [coord_qmap, coord_ofCoord]
  have : mixedEmbedding K (∑ j, z (i, j) • integralBasis K j) =
      (latticeBasis K).equivFun.symm fun j => (z (i, j) : ℝ) := by
    rw [Basis.equivFun_symm_apply, map_sum]
    simp [Int.cast_smul_eq_zsmul]
  rw [this, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]; rfl

theorem β_injective : Function.Injective (β a b) := fun z w h =>
  castV_injective (by rw [← E_β (a := a) (b := b), h, E_β])

theorem isIntegral_coord_β (z : Idx K → ℤ) (i : Fin 4) : IsIntegral ℤ (coord (β a b z) i) := by
  change IsIntegral ℤ (coord (ofCoord _ : Q K a b) i)
  rw [coord_ofCoord]
  refine IsIntegral.sum _ fun j _ => ?_
  rw [integralBasis_apply]
  exact (RingOfIntegers.isIntegral_coe _).smul _

theorem exists_β {x : Q K a b} (h : ∀ i, IsIntegral ℤ (coord x i)) : ∃ z, β a b z = x := by
  let c : Fin 4 → 𝓞 K := fun i => ⟨coord x i, h i⟩
  refine ⟨fun p => (RingOfIntegers.basis K).repr (c p.1) p.2, ext_coord fun i => ?_⟩
  change coord (ofCoord _ : Q K a b) i = _
  rw [coord_ofCoord]
  have := congrArg (algebraMap (𝓞 K) K) ((RingOfIntegers.basis K).sum_repr (c i))
  rw [map_sum] at this
  simp only [map_zsmul] at this
  simp only [integralBasis_apply]; exact this

/-! ### Size -/

/-- Size of an element of `D ⊗ ℝ`. -/
def sz (x : V a b) : ℝ := ‖E a b x‖

theorem sz_nonneg (x : V a b) : 0 ≤ sz x := norm_nonneg _

theorem exists_bound_of_continuous {W : Type} [NormedAddCommGroup W] (f : V a b → W)
    (hf : Continuous fun v => f ((E a b).symm v)) (C : ℝ) :
    ∃ C', ∀ x, sz x ≤ C → ‖f x‖ ≤ C' := by
  obtain ⟨C', h⟩ := (isCompact_closedBall (0 : Idx K → ℝ) C).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨C', fun x hx => by simpa using h (E a b x) (mem_closedBall_zero_iff.2 hx)⟩

theorem continuous_coord (i : Fin 4) : Continuous fun v => coord ((E a b).symm v) i := by
  simp only [E, LinearEquiv.coe_symm_mk', coord_ofCoord]
  exact (latticeBasis K).equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_pi fun j => continuous_apply _)

theorem continuous_E {X : Type} [TopologicalSpace X] {f : X → V a b}
    (hf : ∀ i, Continuous fun x => coord (f x) i) : Continuous fun x => E a b (f x) :=
  continuous_pi fun p =>
    ((continuous_apply p.2).comp
      (latticeBasis K).equivFun.toLinearMap.continuous_of_finiteDimensional).comp (hf p.1)

theorem continuous_coord_mul {X : Type} [TopologicalSpace X] {f g : X → V a b}
    (hf : ∀ i, Continuous fun x => coord (f x) i) (hg : ∀ i, Continuous fun x => coord (g x) i)
    (i : Fin 4) : Continuous fun x => coord (f x * g x) i := by
  have f0 : Continuous fun x => (f x).re := hf 0
  have f1 : Continuous fun x => (f x).imI := hf 1
  have f2 : Continuous fun x => (f x).imJ := hf 2
  have f3 : Continuous fun x => (f x).imK := hf 3
  have g0 : Continuous fun x => (g x).re := hg 0
  have g1 : Continuous fun x => (g x).imI := hg 1
  have g2 : Continuous fun x => (g x).imJ := hg 2
  have g3 : Continuous fun x => (g x).imK := hg 3
  fin_cases i
  · exact (((f0.mul g0).add (((continuous_const.mul f1).mul g1))).add
      ((continuous_const.mul f2).mul g2) |>.add ((continuous_const.mul f2).mul g3)).sub
      ((continuous_const.mul f3).mul g3)
  · exact ((((f0.mul g1).add (f1.mul g0)).add ((continuous_const.mul f1).mul g1)).sub
      ((continuous_const.mul f2).mul g3)).add ((continuous_const.mul f3).mul g2)
  · exact ((((f0.mul g2).add ((continuous_const.mul f1).mul g3)).add (f2.mul g0)).add
      ((continuous_const.mul f2).mul g1)).sub ((continuous_const.mul f3).mul g1)
  · exact ((((f0.mul g3).add (f1.mul g2)).add ((continuous_const.mul f1).mul g3)).sub
      (f2.mul g1)).add (f3.mul g0)

theorem continuous_coord_star {X : Type} [TopologicalSpace X] {f : X → V a b}
    (hf : ∀ i, Continuous fun x => coord (f x) i) (i : Fin 4) :
    Continuous fun x => coord (star (f x)) i := by
  have f0 : Continuous fun x => (f x).re := hf 0
  have f1 : Continuous fun x => (f x).imI := hf 1
  have f2 : Continuous fun x => (f x).imJ := hf 2
  have f3 : Continuous fun x => (f x).imK := hf 3
  fin_cases i
  exacts [f0.add (continuous_const.mul f1), f1.neg, f2.neg, f3.neg]

theorem continuous_nrd {X : Type} [TopologicalSpace X] {f : X → V a b}
    (hf : ∀ i, Continuous fun x => coord (f x) i) : Continuous fun x => nrd (f x) := by
  have f0 : Continuous fun x => (f x).re := hf 0
  have f1 : Continuous fun x => (f x).imI := hf 1
  have f2 : Continuous fun x => (f x).imJ := hf 2
  have f3 : Continuous fun x => (f x).imK := hf 3
  exact ((((f0.pow 2).sub (continuous_const.mul (f1.pow 2))).sub
    (continuous_const.mul (f2.pow 2))).add (continuous_const.mul (f3.pow 2)))

theorem exists_nrd_le (C : ℝ) : ∃ C', ∀ x : V a b, sz x ≤ C → sz (sc (nrd x) : V a b) ≤ C' :=
  exists_bound_of_continuous (fun x => E a b (sc (nrd x)))
    (continuous_E fun i => by
      fin_cases i
      exacts [continuous_nrd continuous_coord, continuous_const, continuous_const,
        continuous_const]) C

theorem exists_sz_star_le (C : ℝ) : ∃ C', ∀ x : V a b, sz x ≤ C → sz (star x) ≤ C' :=
  exists_bound_of_continuous (fun x => E a b (star x))
    (continuous_E (continuous_coord_star continuous_coord)) C

theorem exists_sz_mul_le (C C' : ℝ) :
    ∃ C'', ∀ x y : V a b, sz x ≤ C → sz y ≤ C' → sz (x * y) ≤ C'' := by
  have hc : Continuous fun p : (Idx K → ℝ) × (Idx K → ℝ) =>
      E a b ((E a b).symm p.1 * (E a b).symm p.2) :=
    continuous_E (continuous_coord_mul (fun i => (continuous_coord i).comp continuous_fst)
      (fun i => (continuous_coord i).comp continuous_snd))
  obtain ⟨C'', h⟩ := ((isCompact_closedBall (0 : Idx K → ℝ) C).prod
    (isCompact_closedBall (0 : Idx K → ℝ) C')).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C'', fun x y hx hy => by
    simpa [sz] using h (E a b x, E a b y)
      ⟨mem_closedBall_zero_iff.2 hx, mem_closedBall_zero_iff.2 hy⟩⟩

/-! ### Left multiplication in coordinates -/

/-- Left multiplication by `x`, in coordinates. -/
def lmul (x : V a b) : (Idx K → ℝ) →ₗ[ℝ] (Idx K → ℝ) :=
  (E a b : V a b →ₗ[ℝ] _) ∘ₗ (LinearMap.mulLeft ℝ x) ∘ₗ ((E a b).symm : _ →ₗ[ℝ] V a b)

theorem lmul_apply (x y : V a b) : lmul x (E a b y) = E a b (x * y) := by simp [lmul]

theorem det_lmul (x : V a b) :
    LinearMap.det (lmul x) = _root_.Algebra.norm ℝ (lmat x).det := by
  rw [lmul, LinearMap.det_conj, ← det_mulLeft, ← LinearMap.det_restrictScalars]
  rfl

theorem isUnit_mixed {x : K} (hx : x ≠ 0) : IsUnit (mixedEmbedding K x) :=
  (IsUnit.mk0 x hx).map _

/-- The volume distortion of left multiplication depends only on the reduced norm. -/
def vol (ν : mixedSpace K) : ℝ := _root_.Algebra.norm ℝ ν ^ 2

theorem abs_det_lmul (ha : a ≠ 0) (hb : b ≠ 0) (x : V a b) :
    |LinearMap.det (lmul x)| = vol (nrd x) := by
  have h := congrArg (_root_.Algebra.norm ℝ) (det_lmat_sq (isUnit_mixed ha) (isUnit_mixed hb) x)
  rw [map_pow, map_pow] at h
  rw [det_lmul, vol]
  refine (sq_eq_sq₀ (abs_nonneg _) (sq_nonneg _)).1 ?_
  rw [sq_abs, h]; ring

theorem vol_pos {ν : K} (hν : ν ≠ 0) : 0 < vol (mixedEmbedding K ν) := by
  unfold vol
  exact sq_pos_of_ne_zero ((isUnit_mixed hν).map (_root_.Algebra.norm ℝ)).ne_zero

/-! ### Finiteness -/

theorem finite_sz_le (C : ℝ) : {x : Q K a b | x ∈ (β a b).range ∧ sz (ι a b x) ≤ C}.Finite :=
  ((finite_castV_le C).image (β a b)).subset fun x ⟨⟨z, hz⟩, hx⟩ =>
    ⟨z, by subst hz; rwa [sz, E_β] at hx, hz⟩

theorem finite_integral_le (C : ℝ) :
    {x : K | IsIntegral ℤ x ∧ sz (sc (mixedEmbedding K x) : V a b) ≤ C}.Finite :=
  ((finite_sz_le (a := a) (b := b) C).image fun x => x.re).subset fun x ⟨hx, hC⟩ =>
    ⟨sc x, ⟨exists_β (forall_coord.2 ⟨hx, isIntegral_zero, isIntegral_zero, isIntegral_zero⟩),
      by rwa [qmap_sc]⟩, rfl⟩

end

end GapTheory.QF.Lattice
