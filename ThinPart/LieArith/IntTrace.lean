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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Integrality of traces of operators preserving a lattice

If a matrix over a field `K` preserves a finitely generated `R`-submodule spanning `K^n`, its
trace is integral over `R`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Matrix Polynomial Module

variable {R K n : Type*} [CommRing R] [Field K] [Algebra R K] [Fintype n] [DecidableEq n]

/-- A matrix preserving a finitely generated spanning submodule satisfies a monic equation. -/
theorem isIntegral_of_preserves {L : Submodule R (n → K)} (hL : L.FG)
    (hspan : Submodule.span K (L : Set (n → K)) = ⊤) {M : Matrix n n K}
    (hM : ∀ v ∈ L, M *ᵥ v ∈ L) : IsIntegral R M := by
  have : Module.Finite R L := Module.Finite.iff_fg.2 hL
  let f : End K (n → K) := toLinAlgEquiv' M
  let f' : End R L := (f.restrictScalars R).restrict hM
  obtain ⟨p, hp, -, h0⟩ := LinearMap.exists_monic_and_natDegree_eq_and_aeval_eq_zero R f'
  refine ⟨p, hp, ?_⟩
  have hpow : ∀ (k : ℕ) (v : L), ((f' ^ k) v : n → K) = (f ^ k) v := fun k => by
    induction k with
    | zero => intro v; rfl
    | succ k ih => intro v; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ih]; rfl
  have haev : ∀ v : L, ((aeval f' p) v : n → K) = aeval f p v := fun v => by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply,
      Submodule.coe_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, hpow]
  have hf : aeval f p = 0 := by
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    intro v hv
    have := haev ⟨v, hv⟩
    rw [h0] at this
    exact this.symm
  change aeval M p = 0
  apply toLinAlgEquiv'.injective
  rw [map_zero, ← hf]; exact (aeval_algHom_apply ((toLinAlgEquiv' (R := K) (n := n)).toAlgHom.restrictScalars R) M p).symm

/-- Eigenvalues of a matrix killed by a monic polynomial are integral. -/
theorem isIntegral_trace_of_splits {p : R[X]} (hp : p.Monic) {M : Matrix n n K}
    (h0 : aeval M p = 0) (hs : M.charpoly.Splits) : IsIntegral R M.trace := by
  rw [trace_eq_sum_roots_charpoly_of_splits hs]
  refine IsIntegral.multiset_sum fun r hr => ⟨p, hp, ?_⟩
  have hr' : (Matrix.scalar n r - M).det = 0 := by
    rw [← eval_charpoly]; exact (mem_roots M.charpoly_monic.ne_zero).1 hr
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 hr'
  have hrv : M *ᵥ v = r • v := by
    rw [sub_mulVec, sub_eq_zero] at hMv
    rw [← hMv]; ext k; simp [mulVec_diagonal]
  have hpow : ∀ k : ℕ, M ^ k *ᵥ v = r ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hrv, mulVec_smul, ih, smul_smul, pow_succ']
  have : aeval M p *ᵥ v = aeval r p • v := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_mulVec, hpow, smul_assoc]
  rw [h0, zero_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_right hv

/-- The trace of an integral matrix is integral. -/
theorem isIntegral_trace_of_isIntegral {M : Matrix n n K} (h : IsIntegral R M) :
    IsIntegral R M.trace := by
  obtain ⟨p, hp, h0⟩ := h
  let E := AlgebraicClosure K
  let φ : Matrix n n K →ₐ[R] Matrix n n E := (IsScalarTower.toAlgHom R K E).mapMatrix
  have h1 : aeval (φ M) p = 0 := by
    rw [aeval_algHom_apply, show aeval M p = 0 from h0, map_zero]
  have h2 := isIntegral_trace_of_splits hp h1 (IsAlgClosed.splits _)
  have h3 : (φ M).trace = algebraMap K E M.trace := (AddMonoidHom.map_trace (algebraMap K E) M).symm
  rw [h3] at h2
  exact (isIntegral_algebraMap_iff).1 h2

/-- **A matrix preserving a lattice has integral trace.** -/
theorem isIntegral_trace_of_preserves {L : Submodule R (n → K)} (hL : L.FG)
    (hspan : Submodule.span K (L : Set (n → K)) = ⊤) {M : Matrix n n K}
    (hM : ∀ v ∈ L, M *ᵥ v ∈ L) : IsIntegral R M.trace :=
  isIntegral_trace_of_isIntegral (isIntegral_of_preserves hL hspan hM)

open NumberField in
/-- The same for a lattice over the integers of a number field. -/
theorem isIntegral_int_trace_of_preserves [NumberField K] {L : Submodule (𝓞 K) (n → K)}
    (hL : L.FG) (hspan : Submodule.span K (L : Set (n → K)) = ⊤) {M : Matrix n n K}
    (hM : ∀ v ∈ L, M *ᵥ v ∈ L) : IsIntegral ℤ M.trace :=
  isIntegral_trans _ (isIntegral_trace_of_preserves hL hspan hM)
end LieArith
