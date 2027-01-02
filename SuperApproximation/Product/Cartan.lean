/-
Copyright 2026 Brandon Barker.
Portions copyright (c) 2024 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the original: Johan Commelin.
The proof of `isCartan_engel` is derived from Mathlib's
Mathlib/Algebra/Lie/CartanExists.lean.
Modifications: the proof was copied under a new name and namespace; the rest of
the file is new.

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

public import SuperApproximation.Product.Frame

/-!
# Existence of root frames

We view a factor as a Lie algebra in the sense of Mathlib and read off a root frame from the
Engel subalgebra of a regular element. The proof that this subalgebra is Cartan is copied from
Mathlib, `Algebra/Lie/CartanExists.lean` (Apache License 2.0).
-/

@[expose] public section

set_option linter.all false

open Matrix Module LieAlgebra LieSubalgebra LieModule

namespace ProductTheory

noncomputable section

section Abs
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

/-- The Engel subalgebra of a regular element is a Cartan subalgebra. -/
theorem isCartan_engel {x : L} (hx : IsRegular K x) : IsCartanSubalgebra (engel K x) := by
  refine ⟨?_, normalizer_engel _ _⟩
  apply isNilpotent_of_forall_le_engel
  intro y hy
  set Ex : {engel K z | z ∈ engel K x} := ⟨engel K x, x, self_mem_engel _ _, rfl⟩
  suffices IsBot Ex from @this ⟨engel K y, y, hy, rfl⟩
  apply engel_isBot_of_isMin (Cardinal.natCast_le_aleph0.trans <| Cardinal.infinite_iff.mp
    (inferInstance : Infinite K)) (engel K x) Ex le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices finrank K (engel K x) ≤ finrank K (engel K y) by
    suffices engel K y = engel K x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(isRegular_iff_finrank_engel_eq_rank K x).mp hx]
  apply rank_le_finrank_engel

/-- Root data in a Lie algebra. -/
structure RData (H : Submodule K L) where
  n : ℕ
  v : Fin n → L
  α : Fin n → L →ₗ[K] K
  φ : Fin n → L →ₗ[K] K
  comm : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0
  act : ∀ x ∈ H, ∀ i, ⁅x, v i⁆ = α i x • v i
  φ_v : ∀ i j, φ i (v j) = if i = j then 1 else 0
  φ_h : ∀ i, ∀ x ∈ H, φ i x = 0
  rest : ∀ w, w - ∑ i, φ i w • v i ∈ H
  ne : ∀ i, ∃ x ∈ H, α i x ≠ 0
  inj : ∀ i j, i ≠ j → ∃ x ∈ H, α i x ≠ α j x
  sep : ∀ x ∈ H, (∀ i, α i x = 0) → x = 0

variable [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

theorem nonempty_rdata : Nonempty (RData H.toSubmodule) := by
  classical
  let I := {χ : Weight K H L // χ.IsNonZero}
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let χ : Fin (Fintype.card I) → Weight K H L := fun i => (e i).1
  have hχ : ∀ i, (χ i).IsNonZero := fun i => (e i).2
  have hχi : Function.Injective χ := fun i j h => e.injective (Subtype.ext h)
  choose v hv hv0 using fun i => (χ i).exists_ne_zero
  obtain ⟨R, hR⟩ := H.toSubmodule.subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let α : Fin (Fintype.card I) → L →ₗ[K] K := fun i => Weight.toLinear K H L (χ i) ∘ₗ R
  have hα : ∀ i (x : H), α i x = χ i x := fun i x => by
    have : R x = x := LinearMap.congr_fun hR x
    simp only [α, LinearMap.comp_apply, this]; rfl
  let O : Fin (Fintype.card I) → Submodule K L := fun i =>
    ⨆ (ψ : Weight K H L) (_ : ψ ≠ χ i), (genWeightSpace L (ψ : H → K)).toSubmodule
  have hO : ∀ i (ψ : Weight K H L), ψ ≠ χ i → ∀ w ∈ genWeightSpace L (ψ : H → K), w ∈ O i :=
    fun i ψ h w hw => Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem h hw)
  have hnot : ∀ i, v i ∉ O i := fun i h => by
    have hd := LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' (R := K)
      (L := H) (M := L)) (χ i)
    exact hv0 i ((Submodule.disjoint_def.1 hd) _ (hv i) h)
  have hdual : ∀ i, ∃ f : L →ₗ[K] K, f (v i) = 1 ∧ ∀ w ∈ O i, f w = 0 := fun i => by
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (hnot i) inferInstance
    refine ⟨(f (v i))⁻¹ • f, inv_mul_cancel₀ hf, fun w hw => ?_⟩
    rw [← LinearMap.le_ker_iff_map] at hf'
    simp [LinearMap.mem_ker.1 (hf' hw)]
  choose φ hφ hφ' using hdual
  have hφv : ∀ i j, φ i (v j) = if i = j then 1 else 0 := fun i j => by
    split_ifs with h
    · rw [h, hφ]
    · exact hφ' i _ (hO i _ (fun e => h (hχi e).symm) _ (hv j))
  have hzero : ∀ ψ : Weight K H L, ψ.IsZero → ∀ w ∈ genWeightSpace L (ψ : H → K), w ∈ H :=
    fun ψ h w hw => by
      rw [h.eq] at hw
      change w ∈ rootSpace H 0 at hw
      rwa [rootSpace_zero_eq] at hw
  have hφh : ∀ i, ∀ x ∈ H, φ i x = 0 := fun i x hx => by
    by_cases h0 : x = 0
    · simp [h0]
    have hx' : x ∈ genWeightSpace L (0 : H → K) := by
      change x ∈ rootSpace H 0
      rwa [rootSpace_zero_eq]
    have hne : genWeightSpace L (0 : H → K) ≠ ⊥ := fun h => h0 (by
      rw [h] at hx'; exact (LieSubmodule.mem_bot _).1 hx')
    exact hφ' i _ (hO i ⟨0, hne⟩ (fun e => hχ i (by rw [← e]; rfl)) x hx')
  refine ⟨⟨_, v, α, φ, fun x hx y hy => ?_, fun x hx i => ?_, hφv, hφh, fun w => ?_,
    fun i => ?_, fun i j hij => ?_, fun x hx h0 => ?_⟩⟩
  · exact congrArg Subtype.val (trivial_lie_zero H H ⟨x, hx⟩ ⟨y, hy⟩)
  · rw [hα i ⟨x, hx⟩]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace (hv i) ⟨x, hx⟩
  · let S : Submodule K L := H.toSubmodule.comap
      (LinearMap.id - ∑ i, (φ i).smulRight (v i) : L →ₗ[K] L)
    have hS : ∀ w, w ∈ S ↔ w - ∑ i, φ i w • v i ∈ H := fun w => by
      simp [S, LinearMap.sum_apply]
    have key : (⊤ : Submodule K L) ≤ S := by
      rw [← LieSubmodule.top_toSubmodule (L := H), ← iSup_genWeightSpace_eq_top' K H L,
        LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun ψ w hw => (hS w).2 ?_
      by_cases hψ : ψ.IsZero
      · simpa [hφh _ w (hzero ψ hψ w hw)] using hzero ψ hψ w hw
      · obtain ⟨i, rfl⟩ : ∃ i, χ i = ψ := ⟨e.symm ⟨ψ, hψ⟩, by simp [χ]⟩
        change w ∈ (rootSpace H (χ i)).toSubmodule at hw
        rw [IsKilling.toSubmodule_rootSpace_eq_span (χ i) (hχ i) (v i) (hv0 i) (hv i)] at hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
        simp [hφv]
    exact (hS w).1 (key trivial)
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 (hχ i)
    exact ⟨x, x.2, by rwa [hα]⟩
  · obtain ⟨x, hx⟩ : ∃ x, χ i x ≠ χ j x := by
      by_contra h
      push Not at h
      exact hij (hχi (Weight.ext h))
    exact ⟨x, x.2, by rwa [hα, hα]⟩
  · have : (⟨x, hx⟩ : H) ∈ ⨅ ψ : Weight K H L, ψ.ker := by
      refine (Submodule.mem_iInf _).2 fun ψ => ?_
      rw [LinearMap.mem_ker]
      change ψ _ = 0
      by_cases hψ : ψ.IsZero
      · exact congrFun hψ _
      · have := h0 (e.symm ⟨ψ, hψ⟩)
        rw [hα _ ⟨x, hx⟩] at this
        simpa [χ] using this
    rw [IsKilling.iInf_ker_weight_eq_bot, Submodule.mem_bot] at this
    exact congrArg Subtype.val this

end Abs

open StrongApprox hiding Mat Vec
open Shared (LieModel)

variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K]

/-- A factor as a Lie algebra. -/
def Fac.L (F : Fac 𝔤 K) : Type := F.sp

namespace Fac.L
variable {F : Fac 𝔤 K}

instance : AddCommGroup F.L := inferInstanceAs (AddCommGroup F.sp)
instance : Module K F.L := inferInstanceAs (Module K F.sp)
instance : FiniteDimensional K F.L := inferInstanceAs (FiniteDimensional K F.sp)

/-- The inclusion. -/
def val : F.L →ₗ[K] Fin 𝔤.D → K := F.sp.subtype

/-- The projection. -/
def proj : (Fin 𝔤.D → K) →ₗ[K] F.L :=
  LinearMap.codRestrict F.sp F.e.mulVecLin Fac.sp_mem

theorem mem (x : F.L) : val x ∈ F.sp := (x : F.sp).2
theorem val_inj : Function.Injective (val : F.L → _) := Subtype.val_injective
@[ext] theorem ext {x y : F.L} (h : val x = val y) : x = y := val_inj h
theorem val_proj (x : Fin 𝔤.D → K) : val (proj x : F.L) = F.e *ᵥ x := rfl
theorem proj_val (x : F.L) : proj (val x) = x := ext (Fac.mem_sp.1 (mem x))
theorem val_proj' {x : Fin 𝔤.D → K} (hx : x ∈ F.sp) : val (proj x : F.L) = x := Fac.mem_sp.1 hx

/-- The bracket. -/
def lb (x y : F.L) : F.L := (⟨ad 𝔤 K (val x) *ᵥ val y, Fac.br_mem_left (mem x) _⟩ : F.sp)

instance : LieRing F.L where
  bracket := lb
  add_lie x y z := ext (show ad 𝔤 K (val (x + y)) *ᵥ val z = ad 𝔤 K (val x) *ᵥ val z +
    ad 𝔤 K (val y) *ᵥ val z by rw [map_add, map_add, add_mulVec])
  lie_add x y z := ext (show ad 𝔤 K (val x) *ᵥ val (y + z) = ad 𝔤 K (val x) *ᵥ val y +
    ad 𝔤 K (val x) *ᵥ val z by rw [map_add, mulVec_add])
  lie_self x := ext (ad_self _)
  leibniz_lie x y z := ext (show ad 𝔤 K (val x) *ᵥ (ad 𝔤 K (val y) *ᵥ val z) =
    ad 𝔤 K (ad 𝔤 K (val x) *ᵥ val y) *ᵥ val z + ad 𝔤 K (val y) *ᵥ (ad 𝔤 K (val x) *ᵥ val z) by
      rw [jacobi, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel])

instance : LieAlgebra K F.L where
  lie_smul c x y := ext (show ad 𝔤 K (val x) *ᵥ val (c • y) = c • (ad 𝔤 K (val x) *ᵥ val y) by
    rw [map_smul, mulVec_smul])

theorem val_lie (x y : F.L) : val ⁅x, y⁆ = ad 𝔤 K (val x) *ᵥ val y := rfl

theorem trace_eq (f : End K F.L) (M : Mat (Fin 𝔤.D) K)
    (h : ∀ y, val (f (proj y)) = M *ᵥ y) : LinearMap.trace K F.L f = M.trace := by
  have h1 : f = (f ∘ₗ proj) ∘ₗ val := by
    refine LinearMap.ext fun x => ?_; simp [proj_val]
  have h2 : Matrix.toLin' M = val ∘ₗ (f ∘ₗ proj) := LinearMap.ext fun y => (h y).symm
  rw [← Matrix.trace_toLin'_eq, h2, LinearMap.trace_comp_comm', ← h1]

theorem val_ad (x : F.L) (y : Fin 𝔤.D → K) :
    val (LieAlgebra.ad K F.L x (proj y)) = ad 𝔤 K (val x) *ᵥ y := by
  change ad 𝔤 K (val x) *ᵥ (F.e *ᵥ y) = _
  rw [mulVec_mulVec, Fac.ad_mul_e (mem x)]

theorem val_pow (x z : F.L) (k : ℕ) :
    val ((LieAlgebra.ad K F.L x ^ k) z) = (ad 𝔤 K (val x) ^ k) *ᵥ val z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, ← mulVec_mulVec, ← ih]; rfl

/-- If the ambient Hankel determinant of size `m + 1` is nonzero, the Engel subalgebra has
codimension at least `m`. -/
theorem engel_add_le [IsAlgClosed K] {m : ℕ} (x : F.L) (h : gram (m + 1) (ad 𝔤 K (val x)) ≠ 0) :
    finrank K (engel K x) + m ≤ F.d := by
  rw [gram_eq_egram] at h
  set f : End K (Fin 𝔤.D → K) := Matrix.toLin' (ad 𝔤 K (val x))
  have h1 := finrank_add_le f h
  have hpow : ∀ k y, (f ^ k) y = (ad 𝔤 K (val x) ^ k) *ᵥ y := fun k y => by
    rw [← Matrix.toLin'_pow]; rfl
  let E := (engel K x).toSubmodule.map (val (F := F))
  let N := LinearMap.ker F.e.mulVecLin
  have hE : E ≤ f.maxGenEigenspace 0 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, hk⟩ := (mem_engel_iff K x z).1 hz
    refine (End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
    rw [zero_smul, sub_zero, hpow, ← val_pow, hk, map_zero]
  have hEsp : E ≤ F.sp := by rintro _ ⟨z, -, rfl⟩; exact mem z
  have hN : N ≤ f.maxGenEigenspace 0 := fun y hy => by
    refine (End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩
    have hy' : F.e *ᵥ y = 0 := hy
    rw [zero_smul, sub_zero, pow_one]
    change ad 𝔤 K (val x) *ᵥ y = 0
    rw [← Fac.ad_mul_e (mem x), ← mulVec_mulVec, hy', mulVec_zero]
  have hdis : E ⊓ N = ⊥ := eq_bot_iff.2 fun y hy => by
    have : F.e *ᵥ y = 0 := hy.2
    rw [Fac.mem_sp.1 (hEsp hy.1)] at this
    exact this
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq E N
  rw [hdis, finrank_bot, add_zero] at h2
  have h3 := Submodule.finrank_mono (sup_le hE hN)
  have h4 : finrank K E = finrank K (engel K x) :=
    (Submodule.equivMapOfInjective _ val_inj _).finrank_eq.symm
  have h5 : F.d + finrank K N = finrank K (Fin 𝔤.D → K) :=
    LinearMap.finrank_range_add_finrank_ker F.e.mulVecLin
  omega

instance : IsKilling K F.L := ⟨(LieSubmodule.eq_bot_iff _).2 fun x hx => ext <| by
  rw [map_zero]
  refine ext_trace fun z => ?_
  have := (LieIdeal.mem_killingCompl K F.L ⊤).1 hx (proj z) trivial
  rw [killingForm_apply_apply, trace_eq _ (ad 𝔤 K z * ad 𝔤 K (val x)) fun y => ?_] at this
  · rw [this, map_zero, Matrix.mul_zero, trace_zero]
  · rw [← mulVec_mulVec, ← val_ad]
    change ad 𝔤 K (F.e *ᵥ z) *ᵥ _ = _
    rw [Fac.br_e]; exact Fac.mem_sp.1 (Fac.br_mem _ (mem _))⟩

/-- Transport of root data to ambient coordinates. -/
def frame {H : Submodule K F.L} (R : RData H) : Frame F where
  h := H.map val
  n := R.n
  v i := val (R.v i)
  α i := R.α i ∘ₗ proj
  φ i := R.φ i ∘ₗ proj
  le := by rintro _ ⟨z, -, rfl⟩; exact mem z
  v_mem i := mem _
  comm := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← val_lie, R.comm x hx y hy, map_zero]
  act := by
    rintro _ ⟨x, hx, rfl⟩ i
    rw [← val_lie, R.act x hx, map_smul, LinearMap.comp_apply, proj_val]
  φ_v i j := by rw [LinearMap.comp_apply, proj_val, R.φ_v]
  φ_h := by
    rintro i _ ⟨x, hx, rfl⟩
    rw [LinearMap.comp_apply, proj_val, R.φ_h i x hx]
  φ_e i y := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← val_proj y, proj_val]
  rest w hw := by
    refine ⟨_, R.rest (proj w), ?_⟩
    simp [map_sum, val_proj' hw]
  ne i := by
    obtain ⟨x, hx, h⟩ := R.ne i
    exact ⟨_, ⟨x, hx, rfl⟩, by rwa [LinearMap.comp_apply, proj_val]⟩
  inj i j hij := by
    obtain ⟨x, hx, h⟩ := R.inj i j hij
    exact ⟨_, ⟨x, hx, rfl⟩, by rwa [LinearMap.comp_apply, LinearMap.comp_apply, proj_val]⟩
  sep := by
    rintro _ ⟨x, hx, rfl⟩ h
    rw [R.sep x hx fun i => by simpa [proj_val] using h i, map_zero]

end Fac.L

namespace Fac
variable (F : Fac 𝔤 K)

/-- The rank of the factor. -/
abbrev r : ℕ := LieAlgebra.rank K F.L

/-- The number of roots. -/
abbrev n : ℕ := F.d - F.r

variable {F} [IsAlgClosed K]

theorem exists_frame_of_regular {x : F.L} (hx : IsRegular K x) :
    ∃ C : Frame F, L.val x ∈ C.h ∧ finrank K C.h = F.r := by
  have := isCartan_engel hx
  obtain ⟨R⟩ := nonempty_rdata (engel K x)
  exact ⟨L.frame R, ⟨x, self_mem_engel K x, rfl⟩,
    (Submodule.equivMapOfInjective _ L.val_inj _).finrank_eq.symm.trans
      ((isRegular_iff_finrank_engel_eq_rank K x).1 hx)⟩

theorem exists_frame : ∃ C : Frame F, finrank K C.h = F.r := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular K F.L
  obtain ⟨C, -, h⟩ := exists_frame_of_regular hx
  exact ⟨C, h⟩

theorem exists_frame_of_gram {x : Fin 𝔤.D → K} (hx : x ∈ F.sp)
    (h : gram (F.n + 1) (ad 𝔤 K x) ≠ 0) : ∃ C : Frame F, x ∈ C.h ∧ finrank K C.h = F.r := by
  rw [← L.val_proj' hx] at h ⊢
  have h1 := L.engel_add_le _ h
  have h2 : F.r ≤ finrank K (engel K (L.proj x : F.L)) := rank_le_finrank_engel K _
  have h3 : F.r ≤ F.d := rank_le_finrank K F.L
  simp only [n, r] at h1 h2 h3
  exact exists_frame_of_regular ((isRegular_iff_finrank_engel_eq_rank K _).2 (by omega))

end Fac

theorem Frame.n_eq {F : Fac 𝔤 K} {C : Frame F} (h : finrank K C.h = F.r) : C.n = F.n := by
  have := C.card; simp only [Fac.n]; omega

end

end ProductTheory
