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

public import ThinPart.Definitions
public import ThinPart.LieArith.Overgroup

@[expose] public section

set_option linter.all false

/-!
# The lattice preserved by the adjoint image of a congruence subgroup

In the model of `ThinPart`, every element `h` of `congruenceSet ρ N` has determinant one,
so `h` and `h⁻¹` have integral entries. For an injective `ρ`, the vectors `x` with `ρ x`
integral form a lattice in `k^D` preserved by every adjoint image of such an `h`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField Module Finset Matrix Polynomial ThinPart

noncomputable section

/-! ### Determinant one -/

theorem det_one_add_of_isNilpotent {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    {M : Matrix n n F} (hM : IsNilpotent M) : (1 + M).det = 1 := by
  have h : (-M).charpoly = X ^ Fintype.card n :=
    sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent hM.neg).eq_zero
  have := eval_charpoly (-M) 1
  rw [h] at this
  simpa [sub_neg_eq_add] using this.symm

theorem det_nilExp {F : Type} [Field F] {m : ℕ} {A : Mat m F} (hA : IsNilpotent A) :
    (nilExp A).det = 1 := by
  have : nilExp A = 1 + A * ∑ i ∈ range m, (((i + 1).factorial : F)⁻¹) • A ^ i := by
    rw [nilExp, sum_range_succ', add_comm, mul_sum]
    simp [mul_smul_comm, pow_succ']
  rw [this]
  refine det_one_add_of_isNilpotent (Commute.isNilpotent_mul_right ?_ hA)
  exact Commute.sum_right _ _ _ fun i _ => ((Commute.refl A).pow_right i).smul_right _

variable {k : Type} [Field k] {D m : ℕ} {ρ : Vec D k →ₗ[k] Mat m k}

theorem det_of_mem_coverGroup {u : GL (Fin m) (AlgebraicClosure k)} (hu : u ∈ coverGroup ρ) :
    (u : Mat m (AlgebraicClosure k)).det = 1 := by
  have : coverGroup ρ ≤ (GeneralLinearGroup.det :
      GL (Fin m) (AlgebraicClosure k) →* (AlgebraicClosure k)ˣ).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro u ⟨x, hx, hu⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, GeneralLinearGroup.val_det_apply, hu]
    exact det_nilExp hx
  have h := this hu
  rw [MonoidHom.mem_ker, Units.ext_iff, GeneralLinearGroup.val_det_apply] at h
  exact h

theorem det_of_mem_congruenceSet {N : ℕ} {h : Mat m k} (hh : h ∈ congruenceSet ρ N) :
    h.det = 1 := by
  obtain ⟨⟨u, hu, e⟩, -⟩ := hh
  apply (algebraMap k (AlgebraicClosure k)).injective
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← e, det_of_mem_coverGroup hu, map_one]

/-! ### Integral matrices -/

variable [NumberField k]

variable (k) in
/-- Matrices with entries in `𝓞 k`. -/
def intMat (m : ℕ) : Subalgebra (𝓞 k) (Mat m k) :=
  ((Algebra.ofId (𝓞 k) k).mapMatrix (m := Fin m)).range

theorem mem_intMat {A : Mat m k} : A ∈ intMat k m ↔ ∀ i j, IsIntegral ℤ (A i j) := by
  constructor
  · rintro ⟨B, rfl⟩ i j; exact RingOfIntegers.isIntegral_coe (B i j)
  · exact fun h => ⟨Matrix.of fun i j => ⟨A i j, h i j⟩, rfl⟩

theorem exists_intMat_of_mem_congruenceSet {N : ℕ} {h : Mat m k}
    (hh : h ∈ congruenceSet ρ N) :
    h ∈ intMat k m ∧ ∃ h' ∈ intMat k m, h * h' = 1 ∧ h' * h = 1 := by
  have hint : h ∈ intMat k m := by
    have : h - 1 ∈ intMat k m := mem_intMat.2 fun i j => by
      obtain ⟨a, ha⟩ := hh.2 i j
      rw [ha]; exact (isIntegral_natCast N).mul (RingOfIntegers.isIntegral_coe a)
    simpa using add_mem this (one_mem (intMat k m))
  have hdet := det_of_mem_congruenceSet hh
  refine ⟨hint, h.adjugate, ?_, by rw [mul_adjugate, hdet, one_smul],
    by rw [adjugate_mul, hdet, one_smul]⟩
  obtain ⟨B, rfl⟩ := hint
  exact ⟨B.adjugate, RingHom.map_adjugate (algebraMap (𝓞 k) k) B⟩

/-! ### The lattice -/

variable (ρ) in
/-- The vectors sent by `ρ` to integral matrices. -/
def congLat : Submodule (𝓞 k) (Vec D k) :=
  (intMat k m).toSubmodule.comap (ρ.restrictScalars (𝓞 k))

theorem mem_congLat {x : Vec D k} : x ∈ congLat ρ ↔ ρ x ∈ intMat k m := Iff.rfl

/-- Adjoint images of elements of a congruence subgroup preserve `congLat ρ`. -/
theorem mulVec_mem_congLat {N : ℕ} {h : Mat m k} (hh : h ∈ congruenceSet ρ N) {g : Mat D k}
    (hg : IsAdjointImage ρ h g) {x : Vec D k} (hx : x ∈ congLat ρ) : g *ᵥ x ∈ congLat ρ := by
  obtain ⟨hint, h', hint', h1, -⟩ := exists_intMat_of_mem_congruenceSet hh
  rw [mem_congLat] at *
  have : ρ (g *ᵥ x) = h * ρ x * h' := by rw [hg x, mul_assoc, h1, mul_one]
  rw [this]; exact mul_mem (mul_mem hint hx) hint'

theorem fg_intMat : (intMat k m).toSubmodule.FG := by
  have : (intMat k m).toSubmodule = LinearMap.range
      ((Algebra.ofId (𝓞 k) k).mapMatrix (m := Fin m)).toLinearMap := rfl
  rw [this, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

theorem fg_congLat (hρ : Function.Injective ρ) : (congLat ρ).FG :=
  Submodule.fg_of_fg_map_injective (ρ.restrictScalars (𝓞 k)) hρ
    (fg_intMat.of_le (Submodule.map_comap_le _ _))

/-- A common denominator for the entries of a matrix. -/
theorem exists_smul_mem_intMat (A : Mat m k) : ∃ d : 𝓞 k, d ≠ 0 ∧ d • A ∈ intMat k m := by
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 k))
    fun p : Fin m × Fin m => A p.1 p.2
  refine ⟨d, nonZeroDivisors.ne_zero hd, mem_intMat.2 fun i j => ?_⟩
  obtain ⟨a, ha⟩ := h (i, j)
  rw [Matrix.smul_apply, ← ha]
  exact RingOfIntegers.isIntegral_coe a

theorem span_congLat : Submodule.span k (congLat ρ : Set (Vec D k)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨d, hd, h⟩ := exists_smul_mem_intMat (ρ x)
  have hd' : algebraMap (𝓞 k) k d ≠ 0 := by simpa using hd
  rw [← Submodule.smul_mem_iff _ hd']
  refine Submodule.subset_span ?_
  change ρ _ ∈ intMat k m
  rwa [algebraMap_smul, ← algebraMap_smul k d x, map_smul, algebraMap_smul]

/-- `congLat ρ` is closed under the bracket. -/
theorem br_mem_congLat {c : Bracket D k} (hρ : IsFaithfulRep c ρ) {x y : Vec D k}
    (hx : x ∈ congLat ρ) (hy : y ∈ congLat ρ) : br c x y ∈ congLat ρ := by
  rw [mem_congLat] at *
  rw [hρ.2]; exact sub_mem (mul_mem hx hy) (mul_mem hy hx)

/-- **The adjoint image of a congruence subgroup preserves a lattice.** -/
theorem exists_lattice_congruenceSet {c : Bracket D k} (hρ : IsFaithfulRep c ρ) (N : ℕ) :
    ∃ L : Submodule (𝓞 k) (Vec D k), L.FG ∧ Submodule.span k (L : Set (Vec D k)) = ⊤ ∧
      (∀ x ∈ L, ∀ y ∈ L, br c x y ∈ L) ∧
      ∀ h ∈ congruenceSet ρ N, ∀ g, IsAdjointImage ρ h g → ∀ x ∈ L, g *ᵥ x ∈ L :=
  ⟨congLat ρ, fg_congLat hρ.1, span_congLat, fun _ hx _ hy => br_mem_congLat hρ hx hy,
    fun _ hh _ hg _ hx => mulVec_mem_congLat hh hg hx⟩

/-- The same for a group `Γ` acting on `k^D` in which a subgroup of finite index acts through
adjoint images of a congruence subgroup. -/
theorem exists_lattice_of_congruenceSet {c : Bracket D k} (hρ : IsFaithfulRep c ρ) (N : ℕ)
    {Γ : Type*} [Group Γ] (σ : Γ →* Mat D k) (hspan : Submodule.span k (Set.range σ) = ⊤)
    (H : Subgroup Γ) [H.FiniteIndex]
    (hH : ∀ γ ∈ H, ∃ h ∈ congruenceSet ρ N, IsAdjointImage ρ h (σ γ)) :
    (∀ γ, IsIntegral ℤ (σ γ).trace) ∧ (repLat σ).FG ∧
      ∃ L : Submodule (𝓞 k) (Vec D k), L.FG ∧ Submodule.span k (L : Set (Vec D k)) = ⊤ ∧
        ∀ γ, ∀ v ∈ L, σ γ *ᵥ v ∈ L :=
  exists_lattice_of_finiteIndex hspan H (fg_congLat hρ.1) span_congLat fun γ hγ v hv =>
    let ⟨_, hh, hg⟩ := hH γ hγ; mulVec_mem_congLat hh hg hv

end

end LieArith
