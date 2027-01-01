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
public import DegreeSixKernel.KernelCore.Ap.Span
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # An element of infinite order in the units of the order -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KernelCore.Ap

open KernelCore KernelCore.Ord TensorProduct DegreeSixKernel Module WithZero

noncomputable section
variable {Z : Setup} {v : Place}

open NumberField in
/-- A unit of infinite order in a field of degree at least 3. -/
theorem exists_unit_inf (L : Type) [Field L] [NumberField L] (hL : 3 ≤ finrank ℚ L) :
    ∃ u : L, IsIntegral ℤ u ∧ Algebra.norm ℚ u = 1 ∧ ∀ n : ℕ, 0 < n → u ^ n ≠ 1 := by
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank L
  have h2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces L
  obtain ⟨w₁, w, hw⟩ := Fintype.exists_pair_of_one_lt_card (α := InfinitePlace L) (by omega)
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit L w₁
  have hlt : w (u : L) < 1 := by
    have := hu w hw.symm
    by_contra h
    exact absurd this (not_lt.2 (Real.log_nonneg (not_lt.1 h)))
  refine ⟨(u : L) ^ 2, (RingOfIntegers.isIntegral_coe (u : 𝓞 L)).pow 2, ?_, fun n hn e ↦ ?_⟩
  · rw [map_pow, ← sq_abs, NumberField.Units.norm, one_pow]
  · have := congrArg w e
    rw [map_pow, map_pow, map_one, ← pow_mul] at this
    exact (pow_lt_one₀ (apply_nonneg w _) hlt (by omega)).ne this

/-- Pigeonhole for a sequence in a finite type. -/
theorem exists_lt_eq {β : Type} [Finite β] (f : ℕ → β) : ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne h with h | h
  exacts [⟨i, j, h, e⟩, ⟨j, i, h, e.symm⟩]

theorem exists_nsmul_mem_all {ι : Type} [Fintype ι] (f : ι → Z.D) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ i, (d : ℤ) • f i ∈ Z.O := by
  obtain ⟨d, hd, h⟩ := exists_nat_den fun p : ι × Ix Z ↦ (ob Z).repr (f p.1) p.2
  refine ⟨d, hd, fun i ↦ ?_⟩
  rw [← natCast_smul_D]
  exact mem_O_of_isInt fun j ↦ by rw [repr_smul]; exact h (i, j)

/-- Some power of an integral element of norm one lies in the order. -/
theorem exists_pow_mem_O {z : Z.D} (hz : IsIntegral ℤ z) (hn : nrdQ z = 1) :
    ∃ n : ℕ, 0 < n ∧ z ^ n ∈ Z.O := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hn
  let Λ := Algebra.adjoin ℤ ({z} : Set Z.D)
  have m1 : z ∈ Λ := Algebra.self_mem_adjoin_singleton ℤ z
  have mi : z⁻¹ ∈ Λ := by
    obtain ⟨f, -, -, hf⟩ := exists_chr_int hz
    obtain rfl' := hasChar_iff.1 hf
    have hc : (-1) ^ (Z.n + 1) * f.coeff 0 = -1 := by
      apply IsFractionRing.injective ℤ ℚ
      have := coeff_zero_chr hn
      rw [← rfl', castP, Polynomial.coeff_map] at this
      simpa using this
    obtain ⟨q, hq, -⟩ := exists_inv_of_aeval (x := z) (p := f) (by
      rw [← Polynomial.aeval_map_algebraMap ℚ]
      exact (congrArg (Polynomial.aeval z) rfl').trans (aeval_chr z)) hc
    rw [inv_eq_of_mul_eq_one_right hq]
    exact aeval_mem_subring Λ.toSubring (fun a ↦ Λ.algebraMap_mem a) m1 q
  obtain ⟨s, hs⟩ := hz.fg_adjoin_singleton
  obtain ⟨d, hd, hds⟩ := exists_nsmul_mem_all fun y : s ↦ (y : Z.D)
  have hcl : ∀ y ∈ Λ, (d : ℤ) • y ∈ Z.O := fun y hy ↦ by
    have hy' : y ∈ Submodule.span ℤ (s : Set Z.D) := hs ▸ hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hy => exact hds ⟨y, hy⟩
    | zero => simp
    | add _ _ _ _ h h' => rw [smul_add]; exact add_mem h h'
    | smul c _ _ h => rw [smul_comm]; exact zsmul_mem h c
  obtain ⟨T, hT⟩ := exists_reps (Z := Z) (mul_ne_zero hd hd)
  choose t ht ht' using fun n : ℕ ↦ hT _ (hcl _ (pow_mem m1 n))
  obtain ⟨i, j, hij, e⟩ := exists_lt_eq fun n ↦ (⟨t n, ht n⟩ : T)
  have e' : t i = t j := congrArg Subtype.val e
  obtain ⟨w, hw, ew⟩ := ht' j
  obtain ⟨w', hw', ew'⟩ := ht' i
  rw [e'] at ew'
  have hdiff : z ^ j - z ^ i = (d : ℤ) • (w - w') := by
    have h : (d : ℤ) • (z ^ j - z ^ i) = (d : ℤ) • (d : ℤ) • (w - w') := by
      rw [smul_sub, ← sub_sub_sub_cancel_right _ _ (t j), ew, ew', ← smul_sub, smul_smul,
        Nat.cast_mul]
    rw [← Int.cast_smul_eq_zsmul ℚ (d : ℤ) (z ^ j - z ^ i),
      ← Int.cast_smul_eq_zsmul ℚ (d : ℤ) ((d : ℤ) • (w - w'))] at h
    exact smul_right_injective Z.D (by exact_mod_cast hd) h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨n + 1, n.succ_pos, ?_⟩
  have e2 : z ^ (n + 1) = 1 + ((d : ℤ) • z⁻¹ ^ i) * (w - w') := by
    rw [smul_mul_assoc, ← mul_smul_comm, ← hdiff, mul_sub, inv_pow,
      show i + n + 1 = i + (n + 1) by ring, pow_add z i, inv_mul_cancel_left₀ (pow_ne_zero _ hz0),
      inv_mul_cancel₀ (pow_ne_zero _ hz0), add_sub_cancel]
  rw [e2]
  exact add_mem Z.maxO.1.one_mem (Z.maxO.1.mul_mem _ (hcl _ (pow_mem mi i)) _ (sub_mem hw hw'))

theorem nrdQ_emb {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (hL : finrank ℚ L = Z.n) (f : L →ₐ[ℚ] Z.D) (y : L) : nrdQ (f y) = Algebra.norm ℚ y := by
  change (-1) ^ Z.n * (chr (f y)).coeff 0 = _
  rw [Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, chr_emb hL f, hL]

theorem exists_int_infOrd_of {L : Type} [Field L] [CharZero L] [iA : Algebra ℚ L]
    [hF : FiniteDimensional ℚ L] (hL : finrank ℚ L = Z.n) (f : L →ₐ[ℚ] Z.D) :
    ∃ z : Z.D, IsIntegral ℤ z ∧ nrdQ z = 1 ∧ ∀ n : ℕ, 0 < n → z ^ n ≠ 1 := by
  obtain rfl : iA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : NumberField L := ⟨⟩
  obtain ⟨u, hu, hn, hinf⟩ := exists_unit_inf L (by have := Z.five_le; omega)
  refine ⟨f u, hu.map (f.restrictScalars ℤ), (nrdQ_emb hL f u).trans hn, fun n hn0 e ↦
    hinf n hn0 (f.toRingHom.injective ?_)⟩
  change f _ = f _
  rwa [map_pow, map_one]

theorem exists_int_infOrd :
    ∃ z : Z.D, IsIntegral ℤ z ∧ nrdQ z = 1 ∧ ∀ n : ℕ, 0 < n → z ^ n ≠ 1 := by
  obtain ⟨L, _, _, f, -, _, hL, -⟩ := Loc.exists_maxSub (F := ℚ) (0 : Z.D)
  rw [TauCeti.Algebra.deg_eq_of_finrank_eq_sq Z.rank] at hL
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  exact exists_int_infOrd_of hL f

/-- **An element of infinite order in `O¹`.** -/
theorem exists_infOrd : ∃ g : Z.G, val g ∈ Z.O ∧ ∀ n : ℕ, 0 < n → g ^ n ≠ 1 := by
  obtain ⟨z, hz, hn, hinf⟩ := exists_int_infOrd (Z := Z)
  obtain ⟨m, hm, hmO⟩ := exists_pow_mem_O hz hn
  refine ⟨mkG (z ^ m) (by rw [map_pow, hn, one_pow]), hmO, fun n hn0 e ↦ hinf (m * n)
    (Nat.mul_pos hm hn0) ?_⟩
  have := congrArg val e
  rwa [val_pow, val_mkG, val_one, ← pow_mul] at this

end

end KernelCore.Ap
end
