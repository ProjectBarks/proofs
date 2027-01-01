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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CubicSupply.Zeta.Amplify
public import DegreeSixKernel.CubicSupply.Zeta.Ideals
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# A uniform upper bound for the number of ideals in a dyadic range
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Zeta

open NumberField NumberField.InfinitePlace Module Finset Filter Topology Ideal
open scoped nonZeroDivisors

/-- Bound for the house of a primitive element. -/
noncomputable def primB (n : ℕ) (D : ℝ) : ℝ := 2 ^ (n + 2) * D

/-- The scale above which the uniform count holds. -/
noncomputable def thr (n : ℕ) (D : ℝ) : ℝ := 2 ^ n * D * (4 * (n * primB n D ^ n)) ^ n

/-- The constant in the uniform count. -/
noncomputable def cntC (n : ℕ) : ℝ := multB n * (4 ^ n * 2)

theorem le_of_tendsto_scale {f : ℝ → ℝ} {κ a c : ℝ} (hf : Tendsto (fun s => f s / s) atTop (𝓝 κ))
    (hc : 0 < c) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ j : ℕ, a * ((m * j + 1 : ℕ) : ℝ) ^ n ≤ f (c * ((m * j + 1 : ℕ) : ℝ) ^ n)) :
    a ≤ c * κ := by
  let t : ℕ → ℝ := fun j => ((m * j + 1 : ℕ) : ℝ) ^ n
  have ht0 : ∀ j, 0 < t j := fun j => by simp only [t]; positivity
  have ht : Tendsto (fun j => c * t j) atTop atTop := by
    refine Tendsto.const_mul_atTop hc ((tendsto_pow_atTop hn.ne').comp ?_)
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => ?_) tendsto_id)
    exact (Nat.le_mul_of_pos_left j hm).trans (Nat.le_succ _)
  refine ge_of_tendsto' ((hf.comp ht).const_mul c) fun j => ?_
  simp only [Function.comp]
  rw [mul_div_assoc', mul_div_mul_left _ _ hc.ne', le_div_iff₀ (ht0 j)]
  exact h j

variable {L : Type*} [Field L] [NumberField L]

theorem exists_short_basis : ∃ (b : Fin (finrank ℚ L) → 𝓞 L) (B : Basis (Fin (finrank ℚ L)) ℚ L),
    (∀ i, B i = algebraMap (𝓞 L) L (b i)) ∧
      ∀ i w, ab w (b i) ≤ primB (finrank ℚ L) (dsc L) ^ finrank ℚ L := by
  obtain ⟨θ, hθ, hb⟩ := exists_prim (L := L)
  let pb := PowerBasis.ofAdjoinSimpleEqTop (K := ℚ) (IsIntegral.of_finite ℚ (θ : L)) hθ
  refine ⟨fun i => θ ^ (i : ℕ), pb.basis.reindex (finCongr pb.finrank.symm), fun i => ?_,
    fun i w => ?_⟩
  · simp [pb]
  · rw [ab_pow]
    have h1 : 1 ≤ primB (finrank ℚ L) (dsc L) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) one_le_dsc
    exact (pow_le_pow_left₀ (ab_nonneg _ _) (hb w) _).trans (pow_le_pow_right₀ h1 i.isLt.le)

open Classical in
/-- The class of an ideal. -/
noncomputable def cls (I : Ideal (𝓞 L)) : ClassGroup (𝓞 L) :=
  if h : I = ⊥ then 1 else ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩

theorem cls_coe (I : (Ideal (𝓞 L))⁰) : cls (I : Ideal (𝓞 L)) = ClassGroup.mk0 I :=
  dif_neg (nonZeroDivisors.coe_ne_zero I)

theorem exists_gen {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) {J : (Ideal (𝓞 L))⁰}
    (h : cls I = (ClassGroup.mk0 J)⁻¹) : ∃ g ≠ (0 : 𝓞 L), I * J = idl g := by
  rw [cls, dif_neg hI] at h; exact ClassGroup.mk0_eq_mk0_inv_iff.1 h

theorem exists_quot {J : (Ideal (𝓞 L))⁰} {y : 𝓞 L} (hy : y ∈ (J : Ideal (𝓞 L))) (hy0 : y ≠ 0) :
    ∃ I : (Ideal (𝓞 L))⁰, (I : Ideal (𝓞 L)) * J = idl y ∧
      ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ := by
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 ((span_singleton_le_iff_mem _).2 hy)
  rw [mul_comm] at hI
  have h0 : I ≠ ⊥ := by
    rintro rfl; rw [Ideal.bot_mul] at hI; exact hy0 (span_singleton_eq_bot.1 hI)
  exact ⟨⟨I, mem_nonZeroDivisors_of_ne_zero h0⟩, hI.symm,
    ClassGroup.mk0_eq_mk0_inv_iff.2 ⟨y, hy0, hI.symm⟩⟩

/-- The residue per ideal class. -/
noncomputable def kap1 (L : Type*) [Field L] [NumberField L] : ℝ :=
  (2 ^ nrRealPlaces L * (2 * Real.pi) ^ nrComplexPlaces L * Units.regulator L) /
    (Units.torsionOrder L * Real.sqrt |discr L|)

theorem card_le_class {C : ClassGroup (𝓞 L)} {J : (Ideal (𝓞 L))⁰}
    (hC : C = (ClassGroup.mk0 J)⁻¹) (E : Finset (Ideal (𝓞 L))) {s : ℝ}
    (hE : ∀ I ∈ E, ∃ y ∈ (J : Ideal (𝓞 L)), y ≠ 0 ∧ I = idl y ∧ nm y ≤ s * N (J : Ideal (𝓞 L))) :
    E.card ≤ Nat.card {I : (Ideal (𝓞 L))⁰ //
      (absNorm (I : Ideal (𝓞 L)) : ℝ) ≤ s ∧ ClassGroup.mk0 I = C} := by
  classical
  have hNJ : 0 < N (J : Ideal (𝓞 L)) := N_pos (nonZeroDivisors.coe_ne_zero J)
  have hq : ∀ I ∈ E, ∃ I' : (Ideal (𝓞 L))⁰, (I' : Ideal (𝓞 L)) * J = I ∧
      (absNorm (I' : Ideal (𝓞 L)) : ℝ) ≤ s ∧ ClassGroup.mk0 I' = C := fun I hI => by
    obtain ⟨y, hy, hy0, rfl, hle⟩ := hE I hI
    obtain ⟨I', e1, e2⟩ := exists_quot hy hy0
    refine ⟨I', e1, le_of_mul_le_mul_right (?_ : N (I' : Ideal (𝓞 L)) * _ ≤ _) hNJ,
      e2.trans hC.symm⟩
    rwa [← N_mul, e1]
  choose! q hq1 hq2 using hq
  have hfin : {I : (Ideal (𝓞 L))⁰ |
      (absNorm (I : Ideal (𝓞 L)) : ℝ) ≤ s ∧ ClassGroup.mk0 I = C}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 L) ⌊s⌋₊).subset
      fun I hI => Nat.le_floor hI.1
  have := hfin.to_subtype
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun I => ⟨q I, hq2 I I.2⟩) fun I I' h => ?_
  have := congrArg (fun t => ((t.1 : (Ideal (𝓞 L))⁰) : Ideal (𝓞 L)) * J) h
  simp only [hq1 _ I.2, hq1 _ I'.2] at this
  exact Subtype.ext this

theorem class_count {b : Fin (finrank ℚ L) → 𝓞 L} (B : Basis (Fin (finrank ℚ L)) ℚ L)
    (hB : ∀ i, B i = algebraMap (𝓞 L) L (b i))
    (hb : ∀ i w, ab w (b i) ≤ primB (finrank ℚ L) (dsc L) ^ finrank ℚ L)
    (C : ClassGroup (𝓞 L)) {Y : ℝ} (hY : thr (finrank ℚ L) (dsc L) ≤ Y)
    (F : Finset (Ideal (𝓞 L))) (hF : ∀ I ∈ F, I ≠ ⊥ ∧ cls I = C ∧ Y < N I ∧ N I ≤ 2 * Y) :
    (F.card : ℝ) ≤ cntC (finrank ℚ L) * Y * kap1 L := by
  classical
  let n := finrank ℚ L
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  have hC : C = (ClassGroup.mk0 J)⁻¹ := by rw [hJ, inv_inv]
  have hNJ : 0 < N (J : Ideal (𝓞 L)) := N_pos (nonZeroDivisors.coe_ne_zero J)
  have hD := one_le_dsc (L := L)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 finrank_pos
  set K : ℝ := 4 * (n * primB n (dsc L) ^ n) with hK
  have hK0 : 0 < K := by simp only [hK, primB]; positivity
  have hthr : 0 < thr n (dsc L) := by unfold thr; rw [← hK]; positivity
  have hY0 : 0 < Y := hthr.trans_le hY
  choose! g hg0 hg using fun I (hI : I ∈ F) => exists_gen (hF I hI).1 ((hF I hI).2.1.trans hC :
    cls I = _)
  have hnm : ∀ I ∈ F, nm (g I) = N I * N (J : Ideal (𝓞 L)) := fun I hI => by
    rw [← N_mul, hg I hI]; rfl
  have hshort : ∀ p ∈ F.image g, ∃ β ∈ (J : Ideal (𝓞 L)), β ≠ 0 ∧
      ∀ w, 4 * (Fintype.card (Fin n) * primB n (dsc L) ^ n) * ab w β ≤ ab w p := by
    intro p hp
    obtain ⟨I, hI, rfl⟩ := mem_image.1 hp
    obtain ⟨β, h1, h2, h3⟩ := exists_short J (fun w => ab w (g I) / K)
      (fun w => div_nonneg (ab_nonneg _ _) hK0.le) (by
        simp only [div_pow, prod_div_distrib, ← nm_eq_prod, prod_const_mult]
        rw [lt_div_iff₀ (by positivity), hnm I hI]
        calc _ = thr n (dsc L) * N (J : Ideal (𝓞 L)) := by unfold thr; rw [← hK]; unfold N; ring
          _ < _ := mul_lt_mul_of_pos_right (hY.trans_lt (hF I hI).2.2.1) hNJ)
    refine ⟨β, h1, h2, fun w => ?_⟩
    rw [Fintype.card_fin, ← hK, ← le_div_iff₀' hK0]; exact (h3 w).le
  choose! β hβ using hshort
  obtain ⟨m, hm, hamp⟩ := amplify B hB hb J (F.image g) (Z := 2 * Y * N (J : Ideal (𝓞 L)))
    (fun p hp => by
      obtain ⟨I, hI, rfl⟩ := mem_image.1 hp
      refine ⟨(span_singleton_le_iff_mem _).1 ?_, hg0 I hI, ?_⟩
      · rw [show span {g I} = I * J from (hg I hI).symm]; exact mul_le_right
      · rw [hnm I hI]; exact mul_le_mul_of_nonneg_right (hF I hI).2.2.2 hNJ.le)
    (fun p hp q hq h => by
      obtain ⟨I, hI, rfl⟩ := mem_image.1 hp
      obtain ⟨I', hI', rfl⟩ := mem_image.1 hq
      rw [← hg I hI, ← hg I' hI'] at h
      rw [mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero J) h]) β hβ
  have hcard : (F.image g).card = F.card := card_image_of_injOn fun I hI I' hI' h =>
    mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero J) (by rw [hg I hI, hg I' hI', h])
  have key := le_of_tendsto_scale (NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop L C)
    (a := F.card / multB n) (c := 4 ^ n * (2 * Y)) (by positivity) hm (finrank_pos (R := ℚ) (M := L)) fun j => by
      obtain ⟨E, hE, hEc⟩ := hamp _ j rfl
      rw [hcard, Fintype.card_fin] at hEc
      have hM : (0 : ℝ) < multB n := by unfold multB; positivity
      rw [div_mul_eq_mul_div, div_le_iff₀' hM]
      have h1 : (F.card : ℝ) * ((m * j + 1 : ℕ) : ℝ) ^ n ≤ multB n * E.card := by exact_mod_cast hEc
      refine h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_class hC E
        fun I hI => ?_)) hM.le)
      obtain ⟨y, hy, hy0, rfl, hle⟩ := hE I hI
      refine ⟨y, hy, hy0, rfl, hle.trans (le_of_eq ?_)⟩
      rw [mul_pow]; ring
  have hM : (0 : ℝ) < multB n := by unfold multB; positivity
  rw [div_le_iff₀' hM] at key
  refine key.trans (le_of_eq ?_)
  unfold cntC kap1; ring

/-- **Uniform count.** -/
theorem card_block_le {Y : ℝ} (hY : thr (finrank ℚ L) (dsc L) ≤ Y) (F : Finset (Ideal (𝓞 L)))
    (hF : ∀ I ∈ F, I ≠ ⊥ ∧ Y < N I ∧ N I ≤ 2 * Y) :
    (F.card : ℝ) ≤ cntC (finrank ℚ L) * Y * dedekindZeta_residue L := by
  classical
  obtain ⟨b, B, hB, hb⟩ := exists_short_basis (L := L)
  rw [card_eq_sum_card_fiberwise (f := cls) (t := univ) fun _ _ => mem_univ _, Nat.cast_sum]
  refine (sum_le_sum fun C _ => class_count B hB hb C hY _ fun I hI => ?_).trans (le_of_eq ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hI
    exact ⟨(hF I h1).1, h2, (hF I h1).2⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, dedekindZeta_residue_def, kap1, classNumber]; ring

end CubicSupply.Zeta
end
