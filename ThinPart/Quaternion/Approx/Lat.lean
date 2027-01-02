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

public import ThinPart.Quaternion.Approx.Ctx

@[expose] public section

set_option linter.all false

/-!
# The global standard order as a `ℤ`-lattice
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Approx

open NumberField IsDedekindDomain Module
open GapTheory.QF.Algebra (Q sc coord ofCoord coord_sub coord_smul coord_ofCoord bas sum_bas Bd emb)

/-- A multiple of an element of a `ℚ`-span lies in the `ℤ`-span. -/
theorem exists_nsmul_mem_span {E : Type} [AddCommGroup E] [Module ℚ E] {S : Set E} {y : E}
    (h : y ∈ Submodule.span ℚ S) : ∃ d : ℕ, 0 < d ∧ d • y ∈ Submodule.span ℤ S := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using Submodule.subset_span hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, hx⟩ := hx
    obtain ⟨e, he, hy⟩ := hy
    refine ⟨d * e, Nat.mul_pos hd he, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact nsmul_mem hx _
    · rw [mul_smul]; exact nsmul_mem hy _
  | smul q x _ hx =>
    obtain ⟨d, hd, hx⟩ := hx
    refine ⟨d * q.den, Nat.mul_pos hd q.den_pos, ?_⟩
    have : (d * q.den) • q • x = q.num • d • x := by
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
        smul_smul, smul_smul]
      congr 1
      push_cast
      rw [mul_assoc, Rat.den_mul_eq_num, mul_comm]
    rw [this]; exact zsmul_mem hx _

theorem exists_nsmul_mem_span_fin {E ι : Type} [AddCommGroup E] [Module ℚ E] [Fintype ι]
    {S : Set E} (y : ι → E) (h : ∀ i, y i ∈ Submodule.span ℚ S) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, d • y i ∈ Submodule.span ℤ S := by
  choose d hd hy using fun i => exists_nsmul_mem_span (h i)
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => hd i, fun i => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [he, mul_comm, mul_smul]; exact nsmul_mem (hy i) _

variable {k : Type} [Field k] [NumberField k]

/-- The index type of a `ℤ`-basis of `𝓞 k`. -/
abbrev BI (k : Type) [Field k] [NumberField k] := Free.ChooseBasisIndex ℤ (𝓞 k)

namespace Ctx

variable (X : Ctx k)

/-- A `ℤ`-basis of the standard order. -/
def gen (p : Fin 4 × BI k) : X.D := ((RingOfIntegers.basis k p.2 : 𝓞 k) : k) • bas p.1

variable {X}

theorem inO_iff {x : X.D} : InO x ↔ ∀ i, Itg (coord x i) :=
  ⟨fun h i v => at_iff.1 (h v) i, fun h v => at_iff.2 fun i => h i v⟩

theorem inO_gen (p : Fin 4 × BI k) : InO (X.gen p) := inO_iff.2 fun i v => by
  rw [gen, coord_smul, nv_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (itg_coe _ v)).trans ?_
  unfold bas; rw [coord_ofCoord]
  by_cases h : i = p.1
  · subst h; simp
  · simp [h]

theorem mem_span_gen {x : X.D} (hx : InO x) : x ∈ Submodule.span ℤ (Set.range X.gen) := by
  rw [← sum_bas x]
  refine sum_mem fun i _ => ?_
  obtain ⟨y, hy⟩ := (inO_iff.1 hx i).exists
  rw [← hy, ← (RingOfIntegers.basis k).sum_repr y]
  have : (((∑ l, (RingOfIntegers.basis k).repr y l • RingOfIntegers.basis k l : 𝓞 k)) : k) •
      (bas i : X.D) = ∑ l, (RingOfIntegers.basis k).repr y l • X.gen (i, l) := by
    rw [show ∀ z : 𝓞 k, (z : k) = algebraMap (𝓞 k) k z from fun _ => rfl, map_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, gen, smul_assoc]
  rw [this]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, l), rfl⟩)

/-- Approximate a quaternion integral on `V` by an element of the standard order. -/
theorem exists_inO_near (V : Finset (Place k)) {x : X.D} (hx : ∀ v ∈ V, At v 1 x) {ε : ℝ}
    (hε : 0 < ε) : ∃ y : X.D, InO y ∧ ∀ v ∈ V, At v ε (x - y) := by
  choose y hy using fun i : Fin 4 => crt V (fun v => emb v (coord x i))
    (fun v hv => at_iff.1 (hx v hv) i) hε
  refine ⟨ofCoord fun i => (y i : k), inO_iff.2 fun i => by simpa using itg_coe (y i),
    fun v hv => at_iff.2 fun i => ?_⟩
  rw [coord_sub, coord_ofCoord]
  simpa [nv, norm_sub_rev] using hy i v hv

end Ctx

end GapTheory.QF.Approx

end
