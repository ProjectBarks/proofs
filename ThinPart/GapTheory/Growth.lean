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

public import ThinPart.GapTheory.Reduction

@[expose] public section

set_option linter.all false

/-!
# Growth of neighbourhoods from an `L²` gap (Lemma 2.2)

Functions on the quotients `H_z \ X`, where `H_z` is the stabilizer of a label `z`, are treated
simultaneously as equivariant families `f : Z → X → ℝ≥0∞`, integrated by
`mass ν f = ∫ x, ∑ z, f z x ∂ν`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open MeasureTheory Set
open scoped ENNReal

variable {Γ X Z : Type*} [Group Γ] [MeasurableSpace X]
  [MulAction Γ X] [MulAction Γ Z]

/-- The integral of a family of functions over all labels. -/
noncomputable def mass (ν : Measure X) (f : Z → X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∑' z, f z x ∂ν

variable (Γ) in
/-- Equivariance of a family of functions. -/
def EquivFam (f : Z → X → ℝ≥0∞) : Prop := ∀ (γ : Γ) (z : Z) (x : X), f (γ • z) (γ • x) = f z x

variable (Γ) in
/-- Equivariance of a family of sets. -/
def EquivSets (Y : Z → Set X) : Prop := ∀ (γ : Γ) (z : Z) (x : X), γ • x ∈ Y (γ • z) ↔ x ∈ Y z

/-- The indicator family. -/
noncomputable def indFam (Y : Z → Set X) : Z → X → ℝ≥0∞ := fun z => (Y z).indicator 1

section Thick

variable [PDist X]

/-- The `k`-th thickening: `Y` itself for `k = 0`, its open `(k s)`-neighbourhood after. -/
def thick (Y : Set X) (s : ℝ) : ℕ → Set X
  | 0 => Y
  | k + 1 => nbhd Y ((k + 1 : ℕ) * s)

theorem mem_thick_succ {Y : Set X} {s r : ℝ} (hs : r < s) {k : ℕ} {x y : X}
    (hy : y ∈ thick Y s k) (hxy : dst x y ≤ r) : x ∈ thick Y s (k + 1) := by
  cases k with
  | zero => exact ⟨y, hy, by simpa using hxy.trans_lt hs⟩
  | succ k =>
    obtain ⟨w, hw, hd⟩ := hy
    refine ⟨w, hw, ?_⟩
    have := dst_triangle x y w
    push_cast at hd ⊢; linarith

theorem thick_subset_nbhd {Y : Set X} {s L : ℝ} (hs : 0 < s) {k : ℕ} (hL : 0 < L)
    (hk : k * s ≤ L) : thick Y s k ⊆ nbhd Y L := by
  cases k with
  | zero => exact subset_nbhd hL
  | succ k => exact nbhd_mono subset_rfl hk

theorem thick_subset_succ {Y : Set X} {s : ℝ} (hs : 0 < s) (k : ℕ) :
    thick Y s k ⊆ thick Y s (k + 1) := fun x hx => mem_thick_succ hs hx (by simp)

theorem measurableSet_thick [NbhdMeas X] {Y : Set X} (hY : MeasurableSet Y)
    (s : ℝ) (k : ℕ) : MeasurableSet (thick Y s k) := by
  cases k with
  | zero => exact hY
  | succ k => exact NbhdMeas.meas _ _

theorem EquivSets.nbhd (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    {Y : Z → Set X} (hY : EquivSets Γ Y) (L : ℝ) : EquivSets Γ fun z => nbhd (Y z) L := by
  intro γ z x
  constructor
  · rintro ⟨y, hy, hd⟩
    refine ⟨γ⁻¹ • y, (hY γ z _).1 (by simpa using hy), ?_⟩
    rwa [← hiso γ, smul_inv_smul]
  · rintro ⟨y, hy, hd⟩
    exact ⟨γ • y, (hY γ z y).2 hy, by rwa [hiso]⟩

theorem EquivSets.thick (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    {Y : Z → Set X} (hY : EquivSets Γ Y) (s : ℝ) (k : ℕ) :
    EquivSets Γ fun z => thick (Y z) s k := by
  cases k with
  | zero => exact hY
  | succ k => exact hY.nbhd hiso _

end Thick

theorem EquivSets.indFam {Y : Z → Set X} (hY : EquivSets Γ Y) : EquivFam Γ (indFam Y) := by
  intro γ z x
  by_cases h : x ∈ Y z
  · simp [GapTheory.indFam, h, (hY γ z x).2 h]
  · have h' : γ • x ∉ Y (γ • z) := fun h' => h ((hY γ z x).1 h')
    simp [GapTheory.indFam, h, h']

theorem tsum_indFam {Y : Z → Set X} (hdisj : ∀ z z' x, x ∈ Y z → x ∈ Y z' → z = z') (x : X) :
    ∑' z, indFam Y z x = (⋃ z, Y z).indicator 1 x := by
  by_cases h : ∃ z, x ∈ Y z
  · obtain ⟨z, hz⟩ := h
    rw [tsum_eq_single z]
    · simp [indFam, hz, mem_iUnion_of_mem z hz]
    · intro z' hz'
      exact indicator_of_notMem (fun h' => hz' (hdisj _ _ _ h' hz)) _
  · push Not at h
    have : x ∉ ⋃ z, Y z := by simpa using h
    simp [indFam, h, this]

theorem mass_indFam (ν : Measure X) {Y : Z → Set X}
    (hdisj : ∀ z z' x, x ∈ Y z → x ∈ Y z' → z = z') (hm : MeasurableSet (⋃ z, Y z)) :
    mass ν (indFam Y) = ν (⋃ z, Y z) := by
  simp only [mass, tsum_indFam hdisj]; exact lintegral_indicator_one hm

section Expand

variable [PDist X]

/-- One-step expansion of families: each thickening multiplies the volume by at least `1/q`. -/
def StepExpands (Γ : Type*) [Group Γ] [MulAction Γ X] [MulAction Γ Z] (ν : Measure X)
    (P : Z → Prop) (s : ℝ) (q : ℝ≥0∞) : Prop :=
  ∀ Y : Z → Set X, (∀ z, MeasurableSet (Y z)) → EquivSets Γ Y →
    (∀ z, (Y z).Nonempty → P z) → ∀ k : ℕ,
    (∀ z z' x, x ∈ thick (Y z) s (k + 1) → x ∈ thick (Y z') s (k + 1) → z = z') →
    ν (⋃ z, thick (Y z) s k) ≤ q * ν (⋃ z, thick (Y z) s (k + 1))

/-- Iterating one-step expansion. -/
theorem StepExpands.familyExpands {ν : Measure X} {P : Z → Prop} {s L : ℝ} {q : ℝ≥0∞}
    (h : StepExpands Γ ν P s q) (hs : 0 < s) (hL : 0 < L) (k : ℕ) (hk : k * s ≤ L) :
    FamilyExpands Γ ν P L (q ^ k) := by
  intro Y hm he hP hsep
  have key : ∀ j ≤ k, ν (⋃ z, Y z) ≤ q ^ j * ν (⋃ z, thick (Y z) s j) := by
    intro j
    induction j with
    | zero => intro _; simp [thick]
    | succ j ih =>
      intro hj
      have hsub : ∀ z, thick (Y z) s (j + 1) ⊆ nbhd (Y z) L := fun z =>
        thick_subset_nbhd hs hL ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hs.le).trans hk)
      calc ν (⋃ z, Y z) ≤ q ^ j * ν (⋃ z, thick (Y z) s j) := ih (by omega)
        _ ≤ q ^ j * (q * ν (⋃ z, thick (Y z) s (j + 1))) := by
          gcongr; exact h Y hm he hP j fun z z' x h1 h2 => hsep z z' x (hsub z h1) (hsub z' h2)
        _ = _ := by ring
  exact (key k le_rfl).trans (by gcongr; exact subset_univ _)

end Expand

/-- Cauchy–Schwarz in the form needed, from the family of Young inequalities. -/
theorem le_of_young {a c q : ℝ≥0∞} (hc : c ≠ ∞) (ha : a ≤ c) (hq : q ≠ ∞)
    (h : ∀ t : ℝ≥0∞, t ≠ ∞ → 2 * t * a ≤ q * a + t ^ 2 * c) : a ≤ q * c := by
  lift c to NNReal using hc
  lift a to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top ha
  lift q to NNReal using hq
  have key : ∀ t : NNReal, 2 * (t : ℝ) * a ≤ q * a + (t : ℝ) ^ 2 * c := by
    intro t
    have := h t ENNReal.coe_ne_top
    exact_mod_cast this
  have hac : (a : ℝ) ≤ c := by exact_mod_cast ha
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rcases eq_or_lt_of_le c.coe_nonneg with h0 | h0
  · rw [← h0] at hac ⊢; linarith
  · let t : NNReal := ⟨a / c, by positivity⟩
    have := key t
    change 2 * ((a : ℝ) / c) * a ≤ q * a + ((a : ℝ) / c) ^ 2 * c at this
    have h1 : (a : ℝ) ^ 2 ≤ q * a * c := by
      have e : 2 * ((a : ℝ) / c) * a - ((a : ℝ) / c) ^ 2 * c = (a : ℝ) ^ 2 / c := by
        field_simp; ring
      rw [← div_le_iff₀ h0, ← e]; linarith
    rcases eq_or_lt_of_le a.coe_nonneg with h2 | h2
    · rw [← h2]; positivity
    · nlinarith

theorem young_pointwise (u t : ℝ≥0∞) : 2 * t * u ≤ u ^ 2 + t ^ 2 := by
  rcases eq_or_ne u ∞ with rfl | hu
  · simp
  rcases eq_or_ne t ∞ with rfl | ht
  · simp
  lift u to NNReal using hu
  lift t to NNReal using ht
  have : 2 * t * u ≤ u ^ 2 + t ^ 2 := by
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((u : ℝ) - t)]
  exact_mod_cast this

variable [PDist X]

/-- An averaging operator with an `L²` gap on equivariant families supported on labels in `P`. -/
structure GapOp (Γ : Type*) [Group Γ] [MulAction Γ X] [MulAction Γ Z] (ν : Measure X)
    (P : Z → Prop) (r : ℝ) (q : ℝ≥0∞) where
  op : (X → ℝ≥0∞) → X → ℝ≥0∞
  meas : ∀ u, Measurable u → Measurable (op u)
  equiv : ∀ f : Z → X → ℝ≥0∞, EquivFam Γ f → EquivFam Γ fun z => op (f z)
  supp : ∀ u x, op u x ≠ 0 → ∃ y, u y ≠ 0 ∧ dst x y ≤ r
  /-- The operator does not decrease the integral of indicator families. -/
  mass_ge : ∀ Y : Z → Set X, (∀ z, MeasurableSet (Y z)) → EquivSets Γ Y →
    (∀ z, (Y z).Nonempty → P z) → mass ν (indFam Y) ≤ mass ν fun z => op (indFam Y z)
  /-- The `L²` gap on indicator families. -/
  gap : ∀ Y : Z → Set X, (∀ z, MeasurableSet (Y z)) → EquivSets Γ Y →
    (∀ z, (Y z).Nonempty → P z) → mass ν (indFam Y) ≠ ∞ →
    mass ν (fun z => op (indFam Y z) ^ 2) ≤ q * mass ν (indFam Y)

theorem measurableSet_iUnion_of_countable {Y : Z → Set X} {P : Z → Prop}
    (hP : {z | P z}.Countable) (hm : ∀ z, MeasurableSet (Y z))
    (hYP : ∀ z, (Y z).Nonempty → P z) : MeasurableSet (⋃ z, Y z) := by
  have : ⋃ z, Y z = ⋃ z ∈ {z | P z}, Y z := by
    ext x; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, hYP z ⟨x, hz⟩, hz⟩, fun ⟨z, _, hz⟩ => ⟨z, hz⟩⟩
  rw [this]; exact MeasurableSet.biUnion hP fun z _ => hm z

/-- **Lemma 2.2, one step.** -/
theorem GapOp.stepExpands [NbhdMeas X] {ν : Measure X} {P : Z → Prop} {r s : ℝ}
    {q : ℝ≥0∞} (K : GapOp Γ ν P r q)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hP : {z | P z}.Countable) (hν : ν univ ≠ ∞) (hq : q ≠ ∞) (hr : 0 ≤ r) (hs : r < s) :
    StepExpands Γ ν P s q := by
  intro Y hm he hYP k hdisj
  set A : Z → Set X := fun z => thick (Y z) s k with hA
  set B : Z → Set X := fun z => thick (Y z) s (k + 1) with hB
  have hne : ∀ j z, (thick (Y z) s j).Nonempty → P z := by
    intro j z ⟨x, hx⟩
    apply hYP z
    cases j with
    | zero => exact ⟨x, hx⟩
    | succ j => obtain ⟨y, hy, _⟩ := hx; exact ⟨y, hy⟩
  have hAm : ∀ z, MeasurableSet (A z) := fun z => measurableSet_thick (hm z) s k
  have hBm : ∀ z, MeasurableSet (B z) := fun z => measurableSet_thick (hm z) s (k + 1)
  have hAe : EquivSets Γ A := he.thick hiso s k
  have hsupp : ∀ z x, K.op (indFam A z) x ≠ 0 → x ∈ B z := by
    intro z x hx
    obtain ⟨y, hy, hd⟩ := K.supp _ _ hx
    refine mem_thick_succ hs ?_ hd
    by_contra hy'
    exact hy (indicator_of_notMem hy' _)
  have hsub : ∀ z, A z ⊆ B z := fun z x hx => mem_thick_succ hs hx (by simpa using hr)
  have hAdisj : ∀ z z' x, x ∈ A z → x ∈ A z' → z = z' := fun z z' x h1 h2 =>
    hdisj z z' x (hsub z h1) (hsub z' h2)
  have hma := mass_indFam ν hAdisj (measurableSet_iUnion_of_countable hP hAm (hne k))
  have hc : ν (⋃ z, B z) ≠ ∞ := ne_top_of_le_ne_top hν (measure_mono (subset_univ _))
  have hgap := K.gap A hAm hAe (hne k) (by rw [hma]; exact ne_top_of_le_ne_top hν (measure_mono (subset_univ _)))
  have hge := K.mass_ge A hAm hAe (hne k)
  rw [hma] at hgap hge
  refine le_of_young hc (measure_mono (iUnion_mono hsub)) hq fun t ht => ?_
  set u : Z → X → ℝ≥0∞ := fun z => K.op (indFam A z) with hu
  have hpt : ∀ x, 2 * t * ∑' z, u z x ≤ (∑' z, u z x ^ 2) + t ^ 2 * (⋃ z, B z).indicator 1 x := by
    intro x
    rw [← tsum_indFam hdisj, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    by_cases h0 : u z x = 0
    · simp [h0]
    · have : indFam B z x = 1 := by simp [indFam, hsupp z x h0]
      rw [this, mul_one]; exact young_pointwise _ _
  have hBm' := measurableSet_iUnion_of_countable hP hBm (hne (k + 1))
  calc 2 * t * ν (⋃ z, A z) ≤ 2 * t * mass ν u := by gcongr
    _ = ∫⁻ x, 2 * t * ∑' z, u z x ∂ν := (lintegral_const_mul' _ _ (by finiteness)).symm
    _ ≤ ∫⁻ x, (∑' z, u z x ^ 2) + t ^ 2 * (⋃ z, B z).indicator 1 x ∂ν := lintegral_mono hpt
    _ = mass ν (fun z => u z ^ 2) + t ^ 2 * ν (⋃ z, B z) := by
      rw [lintegral_add_right' _ ((measurable_one.indicator hBm').const_mul _).aemeasurable,
        lintegral_const_mul' _ _ (by finiteness), lintegral_indicator_one hBm']
      rfl
    _ ≤ _ := by gcongr

/-- **Lemma 2.2.** -/
theorem GapOp.familyExpands [NbhdMeas X] {ν : Measure X} {P : Z → Prop} {r s L : ℝ}
    {q : ℝ≥0∞} (K : GapOp Γ ν P r q)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hP : {z | P z}.Countable) (hν : ν univ ≠ ∞) (hq : q ≠ ∞) (hr : 0 ≤ r) (hs : r < s)
    (hL : 0 < L) : FamilyExpands Γ ν P L (q ^ ⌊L / s⌋₊) := by
  have hs0 : 0 < s := hr.trans_lt hs
  refine (K.stepExpands hiso hP hν hq hr hs).familyExpands hs0 hL _ ?_
  rw [← le_div_iff₀ hs0]; exact Nat.floor_le (by positivity)

end GapTheory
