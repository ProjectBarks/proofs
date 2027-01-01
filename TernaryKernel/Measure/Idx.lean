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

public import TernaryKernel.Core.Defs

/-! # Index of sublattices of `ℤ[√-δ]³` and a pigeonhole principle -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

open CoreLib Matrix Finset

/-- Integer vectors. -/
abbrev ZV (δ : ℕ) : Type := Fin 3 → QA ℤ δ

theorem index_range_eq {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (f : M →ₗ[ℤ] M) (hf : Function.Injective f) :
    f.range.toAddSubgroup.index = (LinearMap.det f).natAbs := by
  have := Submodule.natAbs_det_equiv (LinearMap.range f) (LinearEquiv.ofInjective f hf)
  have e : (LinearMap.range f).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap ((LinearEquiv.ofInjective f hf : _ ≃ₗ[ℤ] _) : _ →+ _) = f :=
    LinearMap.ext fun _ ↦ rfl
  rw [e] at this
  rw [this]; rfl

variable {δ : ℕ}

theorem norm_eq {R : Type} [CommRing R] (z : QA R δ) : z.norm = z.re * z.re + δ * (z.im * z.im) := by
  rw [QuadraticAlgebra.norm_def]; ring

theorem algNorm_eq (z : QA ℤ δ) : Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]; rfl

/-- The index of a sublattice containing `T ℤ[√-δ]³` divides the norm of `det T`. -/
theorem index_dvd_norm (T : M3 (QA ℤ δ)) (hT : T.det.norm ≠ 0) (I : AddSubgroup (ZV δ))
    (hI : ∀ z, T *ᵥ z ∈ I) : I.index ∣ T.det.norm.natAbs := by
  let f : ZV δ →ₗ[ℤ] ZV δ := (Matrix.toLin' T).restrictScalars ℤ
  have hdet : LinearMap.det f = T.det.norm := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', algNorm_eq]
  have hinj : Function.Injective f := by
    intro a b hab
    have hab' : T *ᵥ a = T *ᵥ b := hab
    have h2 : T.det • a = T.det • b := by
      rw [← one_mulVec (T.det • a), ← one_mulVec (T.det • b), mulVec_smul, mulVec_smul,
        ← smul_mulVec, ← smul_mulVec, ← adjugate_mul, ← mulVec_mulVec, ← mulVec_mulVec, hab']
    ext i : 1
    have h3 : T.det * a i = T.det * b i := congrFun h2 i
    have h4 : ((T.det.norm : ℤ) : QA ℤ δ) * a i = ((T.det.norm : ℤ) : QA ℤ δ) * b i := by
      rw [← eq_intCast (algebraMap ℤ (QA ℤ δ)), QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      ]
      linear_combination (star T.det) * h3
    ext
    · exact mul_left_cancel₀ hT (by simpa using congrArg QuadraticAlgebra.re h4)
    · exact mul_left_cancel₀ hT (by simpa using congrArg QuadraticAlgebra.im h4)
  rw [← hdet, ← index_range_eq f hinj]
  exact AddSubgroup.index_dvd_of_le fun _ ⟨z, hz⟩ ↦ hz ▸ hI z

/-- A sublattice containing `T ℤ[√-δ]³` and `p^m ℤ[√-δ]³`, where the norm of `det T` is
`p^{6k}` times an integer prime to `p`, has index at most `p^{6k}`. -/
theorem index_le_of {p k m : ℕ} (hp : p.Prime) (T : M3 (QA ℤ δ)) (I : AddSubgroup (ZV δ))
    (h1 : (p : ℤ) ^ (6 * k) ∣ T.det.norm) (h2 : ¬ (p : ℤ) ^ (6 * k + 1) ∣ T.det.norm)
    (hT : ∀ z, T *ᵥ z ∈ I) (hm : ∀ z, ((p ^ m : ℕ) : QA ℤ δ) • z ∈ I) :
    I.index ≠ 0 ∧ I.index ≤ (p ^ k) ^ 6 := by
  have hT0 : T.det.norm ≠ 0 := fun h ↦ h2 (by rw [h]; exact dvd_zero _)
  have d1 := index_dvd_norm T hT0 I hT
  obtain ⟨s, hs⟩ := h1
  have hs' : ¬ p ∣ s.natAbs := fun h ↦ h2 (by rw [hs, pow_succ]; exact mul_dvd_mul_left _ (Int.ofNat_dvd_left.2 h))
  rw [hs, Int.natAbs_mul] at d1
  simp only [Int.natAbs_pow, Int.natAbs_natCast] at d1
  set S : M3 (QA ℤ δ) := ((p ^ m : ℕ) : QA ℤ δ) • 1
  have hS : S.det.norm = ((p ^ (m * 3 * 2) : ℕ) : ℤ) := by
    rw [det_smul, det_one, mul_one, Fintype.card_fin, ← Nat.cast_pow,
      QuadraticAlgebra.norm_natCast]
    push_cast; ring
  have d2 := index_dvd_norm S (by rw [hS]; exact_mod_cast pow_ne_zero _ hp.ne_zero) I
    fun z ↦ by rw [smul_mulVec, one_mulVec]; exact hm z
  rw [hS, Int.natAbs_natCast] at d2
  have hc : Nat.Coprime I.index s.natAbs :=
    Nat.Coprime.coprime_dvd_left d2 (((Nat.Prime.coprime_iff_not_dvd hp).2 hs').pow_left _)
  have d3 := hc.dvd_of_dvd_mul_right d1
  rw [mul_comm 6, pow_mul] at d3
  have hpos : 0 < (p ^ k) ^ 6 := pow_pos (pow_pos hp.pos _) _
  exact ⟨(Nat.pos_of_dvd_of_pos d3 hpos).ne', Nat.le_of_dvd hpos d3⟩

/-- The vector with coordinates in `[0, N)`. -/
def boxV (δ : ℕ) {N : ℕ} (a : Fin 3 × Fin 2 → Fin N) : ZV δ :=
  fun i ↦ ⟨(a (i, 0) : ℕ), (a (i, 1) : ℕ)⟩

theorem boxV_inj {N : ℕ} : Function.Injective (boxV δ (N := N)) := fun a b h ↦ by
  ext ⟨i, j⟩
  have := congrFun h i
  simp only [boxV, QuadraticAlgebra.mk.injEq, Nat.cast_inj] at this
  fin_cases j
  exacts [this.1, this.2]

/-- Pigeonhole: more than `M` points of `[0, Bn)⁶` lie in one coset of a sublattice of index
at most `n⁶`, if `M < B⁶`. -/
theorem exists_fiber {n B M : ℕ} (hn : 0 < n) (hM : M < B ^ 6) (I : AddSubgroup (ZV δ))
    (hI : I.index ≠ 0) (hle : I.index ≤ n ^ 6) :
    ∃ S : Finset (ZV δ), M < S.card ∧ ∀ a ∈ S, ∀ b ∈ S, a - b ∈ I ∧
      ∀ i, |((a - b) i).re| ≤ B * n ∧ |((a - b) i).im| ≤ B * n := by
  classical
  let _ := I.fintypeOfIndexNeZero hI
  obtain ⟨q, -, hq⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin 3 × Fin 2 → Fin (B * n)))) (t := univ)
    (f := fun a ↦ (QuotientAddGroup.mk (boxV δ a) : ZV δ ⧸ I)) (n := M) (fun _ _ ↦ mem_univ _) (by
      rw [card_univ, card_univ, ← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
      rw [mul_pow, mul_comm]
      exact Nat.mul_lt_mul_of_lt_of_le hM hle (pow_pos hn _))
  refine ⟨(univ.filter fun a ↦ (QuotientAddGroup.mk (boxV δ a) : ZV δ ⧸ I) = q).image (boxV δ),
    by rwa [card_image_of_injective _ boxV_inj], fun a ha b hb ↦ ?_⟩
  obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
  obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
  refine ⟨?_, fun i ↦ ?_⟩
  · have := QuotientAddGroup.eq.1 (Eq.trans (mem_filter.1 hb').2 (Eq.symm (mem_filter.1 ha').2))
    rwa [neg_add_eq_sub] at this
  · have := (a (i, 0)).2; have := (a (i, 1)).2; have := (b (i, 0)).2; have := (b (i, 1)).2
    simp only [boxV, Pi.sub_apply, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, abs_le]
    omega

end ShellLib
