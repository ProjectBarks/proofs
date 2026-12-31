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

public import Fried.Full.Base

/-! Combinations of generators and one rounding step. -/

@[expose] public section


set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Fried.Full.Descent

open Finset Filter Topology
open scoped Classical

section Lin
variable {I J : Type} [Fintype I] [Fintype J]

lemma rcomb_sub (g : I → J → ℂ) (c d : I → ℝ) : rcomb g (c - d) = rcomb g c - rcomb g d := by
  simp [rcomb, sub_smul, sum_sub_distrib]

lemma rcomb_smul (g : I → J → ℂ) (a : ℝ) (c : I → ℝ) : rcomb g (a • c) = (a : ℂ) • rcomb g c := by
  simp [rcomb, smul_sum, mul_smul]

lemma norm_rcomb_le (g : I → J → ℂ) (c : I → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ i, |c i| ≤ a) (hg : ∀ i, ‖g i‖ ≤ b) : ‖rcomb g c‖ ≤ Fintype.card I * (a * b) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(c i : ℂ) • g i‖ ≤ ∑ _i : I, a * b := sum_le_sum fun i _ => by
        rw [norm_smul]; exact mul_le_mul (by simpa using hc i) (hg i) (norm_nonneg _) ha
    _ = _ := by simp

/-- One rounding step. -/
lemma rstep (g : I → J → ℂ) (c : I → ℝ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i, ‖g i‖ ≤ B) :
    ‖rcomb g c - rcomb g fun i => (round (c i) : ℝ)‖ ≤ Fintype.card I * (1 * B) := by
  rw [← rcomb_sub]
  exact norm_rcomb_le g _ zero_le_one hB (fun i => (abs_sub_round _).trans (by norm_num)) hg

lemma abs_round_le {x K : ℝ} (h : |x| ≤ K) : |((round x : ℤ) : ℝ)| ≤ K + 1 := by
  have := abs_sub_round x
  have := abs_sub_abs_le_abs_sub (round x : ℝ) x
  rw [abs_sub_comm] at this
  linarith

end Lin

section Comb
variable {Cl V : Type} [AddCommGroup V]

lemma val_add (G : Cl → V) (f g : Cl →₀ ℤ) : val G (f + g) = val G f + val G g :=
  Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _)

lemma val_sub (G : Cl → V) (f g : Cl →₀ ℤ) : val G (f - g) = val G f - val G g := by
  rw [eq_sub_iff_add_eq, ← val_add, sub_add_cancel]

lemma val_zero (G : Cl → V) : val G 0 = 0 := by simp [val]

lemma val_single (G : Cl → V) (c : Cl) (k : ℤ) : val G (Finsupp.single c k) = k • G c :=
  Finsupp.sum_single_index (by simp)

lemma val_sum {ι : Type} (G : Cl → V) (S : Finset ι) (f : ι → Cl →₀ ℤ) :
    val G (∑ i ∈ S, f i) = ∑ i ∈ S, val G (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [val_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, val_add, ih]

lemma lat_add {G : Cl → V} {Z W : V} (h : Lat G Z) (h' : Lat G W) : Lat G (Z + W) := by
  obtain ⟨f, rfl⟩ := h; obtain ⟨g, rfl⟩ := h'; exact ⟨f + g, val_add _ _ _⟩

lemma lat_sub {G : Cl → V} {Z W : V} (h : Lat G Z) (h' : Lat G W) : Lat G (Z - W) := by
  obtain ⟨f, rfl⟩ := h; obtain ⟨g, rfl⟩ := h'; exact ⟨f - g, val_sub _ _ _⟩

lemma lat_val (G : Cl → V) (f : Cl →₀ ℤ) : Lat G (val G f) := ⟨f, rfl⟩

noncomputable def blk {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) : Cl →₀ ℤ :=
  ∑ i ∈ S, Finsupp.single (col i) (z i)

lemma val_blk {ι : Type} (G : Cl → V) (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) :
    val G (blk S col z) = ∑ i ∈ S, z i • G (col i) := by
  simp [blk, val_sum, val_single]

lemma blk_add {ι : Type} (S : Finset ι) (col : ι → Cl) (z z' : ι → ℤ) :
    blk S col (z + z') = blk S col z + blk S col z' := by
  simp [blk, sum_add_distrib]

lemma blk_apply {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) (c : Cl) :
    blk S col z c = ∑ i ∈ S, if col i = c then z i else 0 := by
  simp [blk, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma map_val_blk {I J : Type} [Fintype I] (G : Cl → V) (N : V →+ (J → ℂ)) (col : I → Cl)
    (z : I → ℤ) : N (val G (blk univ col z)) = rcomb (fun i => N (G (col i))) fun i => z i := by
  simp [val_blk, rcomb, map_sum]; rfl

/-- `f` is nonnegative, supported in `S`, and at least `2` on `S`. -/
def Fits (S : Set Cl) (f : Cl →₀ ℤ) : Prop :=
  (∀ c, 0 ≤ f c) ∧ (∀ c ∈ S, 2 ≤ f c) ∧ ∀ c, f c ≠ 0 → c ∈ S

lemma Fits.add {S S' : Set Cl} {f g : Cl →₀ ℤ} (hf : Fits S f) (hg : Fits S' g) :
    Fits (S ∪ S') (f + g) := by
  refine ⟨fun c => add_nonneg (hf.1 c) (hg.1 c), fun c hc => ?_, fun c hc => ?_⟩
  · rw [Finsupp.add_apply]
    rcases hc with hc | hc
    · linarith [hf.2.1 c hc, hg.1 c]
    · linarith [hg.2.1 c hc, hf.1 c]
  · by_cases h : f c = 0
    · rw [Finsupp.add_apply, h, zero_add] at hc
      exact Or.inr (hg.2.2 c hc)
    · exact Or.inl (hf.2.2 c h)

lemma Fits.congr {S S' : Set Cl} {f : Cl →₀ ℤ} (hf : Fits S f) (h : ∀ c, c ∈ S ↔ c ∈ S') :
    Fits S' f := by rwa [← Set.ext h]

lemma fits_blk {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) (hz : ∀ i ∈ S, 2 ≤ z i) :
    Fits (col '' S) (blk S col z) := by
  have h0 : ∀ i ∈ S, ∀ c, 0 ≤ if col i = c then z i else 0 := fun i hi c => by
    split_ifs; exacts [(by norm_num : (0 : ℤ) ≤ 2).trans (hz i hi), le_rfl]
  refine ⟨fun c => by rw [blk_apply]; exact sum_nonneg fun i hi => h0 i hi c, ?_, fun c hc => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    rw [blk_apply]
    exact (by simpa using hz i hi : 2 ≤ if col i = col i then z i else 0).trans
      (single_le_sum (f := fun i' => if col i' = col i then z i' else 0) (fun i' hi' => h0 i' hi' _) hi)
  · rw [blk_apply] at hc
    obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero hc
    split_ifs at h with e
    · exact ⟨i, hi, e⟩
    · exact absurd rfl h

lemma fits_add_nonneg {S : Set Cl} {f : Cl →₀ ℤ} {ι : Type} [Fintype ι] (hf : Fits S f)
    (col : ι → Cl) (z : ι → ℤ) (hz : ∀ i, 0 ≤ z i) (hcol : ∀ i, col i ∈ S) :
    Fits S (f + blk univ col z) := by
  have h0 : ∀ c, 0 ≤ blk univ col z c := fun c => by
    rw [blk_apply]; exact sum_nonneg fun i _ => by split_ifs <;> simp [hz i]
  refine ⟨fun c => add_nonneg (hf.1 c) (h0 c), fun c hc => ?_, fun c hc => ?_⟩
  · rw [Finsupp.add_apply]; linarith [hf.2.1 c hc, h0 c]
  · by_cases h : f c = 0
    · rw [Finsupp.add_apply, h, zero_add, blk_apply] at hc
      obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero hc
      split_ifs at h with e
      · exact e ▸ hcol i
      · exact absurd rfl h
    · exact hf.2.2 c h

/-- Bottom closure on a prescribed finite set of generators. -/
lemma bottom (G : Cl → V) (F : Set V) (hF : F.Finite) (C0 : Finset Cl)
    (hL : ∀ Z ∈ F, ∃ f : Cl →₀ ℤ, val G f = Z ∧ f.support ⊆ C0) :
    ∃ R : V, Lat G R ∧ ∀ Z ∈ F, ∃ f : Cl →₀ ℤ, val G f = Z + R ∧ Fits C0 f := by
  choose! rep hrep hsub using hL
  let N0 : ℤ := ∑ Z ∈ hF.toFinset, ∑ c ∈ C0, |rep Z c|
  refine ⟨val G (blk C0 id fun _ => N0 + 2), lat_val _ _, fun Z hZ => ?_⟩
  have hZF : Z ∈ hF.toFinset := hF.mem_toFinset.2 hZ
  have hb : ∀ c ∈ C0, |rep Z c| ≤ N0 := fun c hc =>
    (single_le_sum (f := fun c => |rep Z c|) (fun _ _ => abs_nonneg _) hc).trans
      (single_le_sum (f := fun Z => ∑ c ∈ C0, |rep Z c|) (fun _ _ => by positivity) hZF)
  refine ⟨blk C0 id (⇑(rep Z) + fun _ => N0 + 2), ?_, ?_⟩
  · rw [blk_add, val_add, val_blk]
    congr 1
    conv_rhs => rw [← hrep Z hZ]
    exact (Finsupp.sum_of_support_subset _ (hsub Z hZ) (fun c k => k • G c) (by simp)).symm
  · refine (fits_blk C0 id _ fun c hc => ?_).congr fun c => by simp
    have := neg_abs_le (rep Z c); have := hb c hc; simp; linarith

end Comb

end Fried.Full.Descent
