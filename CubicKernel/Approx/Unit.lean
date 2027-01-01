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
public import CubicKernel.Approx.Span

@[expose] public section

/-! # An element of infinite order in the units of the order -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

open NumberField in
/-- A unit of infinite order in a cubic field. -/
theorem exists_unit_inf (L : Type) [Field L] [NumberField L] (hL : finrank ℚ L = 3) :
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

/-- Some power of an integral element of norm one lies in the order. -/
theorem exists_pow_mem_O {z : Z.D} (hz : IsIntegral ℤ z) (hn : nrdQ z = 1) :
    ∃ n : ℕ, 0 < n ∧ z ^ n ∈ Z.O := by
  obtain ⟨a, b, -, ha, hb, -⟩ := exists_chi_int hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hn
  let Λ := Algebra.adjoin ℤ ({z} : Set Z.D)
  have m1 : z ∈ Λ := Algebra.self_mem_adjoin_singleton ℤ z
  have mi : z⁻¹ ∈ Λ := by
    rw [inv_eq_adj hz0, hn, inv_one, one_smul, adj, ← ha, ← hb, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul]
    exact add_mem (sub_mem (pow_mem m1 2) (zsmul_mem m1 a)) (zsmul_mem (one_mem Λ) b)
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
  exact add_mem (ord Z).one_mem ((ord Z).mul_mem _ (hcl _ (pow_mem mi i)) _ (sub_mem hw hw'))

theorem exists_int_infOrd (D : Type) [DivisionRing D] [Algebra ℚ D] [IsCubic D] :
    ∃ z : D, IsIntegral ℤ z ∧ nrdQ z = 1 ∧ ∀ n : ℕ, 0 < n → z ^ n ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_nonRat (D := D)
  have : Fact (Irreducible (chi x)) := ⟨chi_irreducible hx⟩
  let L := AdjoinRoot (chi x)
  let f : L →ₐ[ℚ] D := liftD _ x (aeval_chi x)
  have hL : finrank ℚ L = 3 := by
    rw [(AdjoinRoot.powerBasis (chi_monic x).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      chi_natDegree]
  have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by omega)
  have : NumberField L := ⟨⟩
  obtain ⟨u, hu, hn, hinf⟩ := exists_unit_inf L hL
  refine ⟨f u, hu.map (f.restrictScalars ℤ), (nrdQ_emb f hL u).trans hn, fun n hn0 e ↦
    hinf n hn0 (f.toRingHom.injective ?_)⟩
  change f _ = f _
  rwa [map_pow, map_one]

theorem val_pow (g : Z.G) (n : ℕ) : val (g ^ n) = val g ^ n := Units.val_pow_eq_pow_val _ _

/-- **An element of infinite order in `O¹`.** -/
theorem exists_infOrd : ∃ g : Z.G, val g ∈ Z.O ∧ ∀ n : ℕ, 0 < n → g ^ n ≠ 1 := by
  obtain ⟨z, hz, hn, hinf⟩ := exists_int_infOrd Z.D
  obtain ⟨m, hm, hmO⟩ := exists_pow_mem_O hz hn
  refine ⟨mkG (z ^ m) (by rw [map_pow, hn, one_pow]), hmO, fun n hn0 e ↦ hinf (m * n)
    (Nat.mul_pos hm hn0) ?_⟩
  have := congrArg val e
  rwa [val_pow, val_mkG, val_one, ← pow_mul] at this

end

end CubicKernel.Arith
