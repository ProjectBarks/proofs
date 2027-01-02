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
# Abstract form of the reduction to good elements (Theorem 2.8)

A countable group `Γ` acts isometrically on a space `X` with a pseudometric `dst`, which need
not induce any topology (for instance `X = G` and `dst g h = d(gK, hK)`).  Volumes in the quotient
are measured by an arbitrary measure `ν` on `X`, typically the restriction of an invariant
measure to a fundamental domain.  Each set of group elements has an envelope in a partially
ordered set `Z` of bounded height on which `Γ` acts.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open MeasureTheory Set Pointwise
open scoped ENNReal

/-- A pseudometric on `X`, independent of any topology. -/
class PDist (X : Type*) where
  dst : X → X → ℝ
  dst_self : ∀ x, dst x x = 0
  dst_comm : ∀ x y, dst x y = dst y x
  dst_triangle : ∀ x y z, dst x z ≤ dst x y + dst y z

export PDist (dst dst_self dst_comm dst_triangle)

attribute [simp] PDist.dst_self

/-- The pseudometric of a pseudometric space. -/
abbrev PDist.ofPseudoMetric (X : Type*) [PseudoMetricSpace X] : PDist X :=
  ⟨dist, dist_self, dist_comm, dist_triangle⟩

section Defs

variable (Γ : Type*) {X : Type*} [Group Γ] [PDist X] [MulAction Γ X]

/-- Elements of `Γ` moving `x` by at most `R`. -/
def short (R : ℝ) (x : X) : Set Γ := {g | dst x (g • x) ≤ R}

/-- Points moved by at most `R` by some nontrivial element of `Γ`. -/
def thinSet (R : ℝ) : Set X := {x | ∃ g : Γ, g ≠ 1 ∧ dst x (g • x) ≤ R}

variable {Γ}

/-- Number of elements of `W` moving `x` by at most `R`. -/
noncomputable def count (W : Set Γ) (R : ℝ) (x : X) : ℝ≥0∞ :=
  ∑' g : Γ, {y : X | g ∈ W ∧ dst y (g • y) ≤ R}.indicator 1 x

/-- The partial trace over `W`, integrated against `ν`. -/
noncomputable def trace [MeasurableSpace X] (ν : Measure X) (W : Set Γ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, count W R x ∂ν

/-- The open `L`-neighbourhood of `Y`. -/
def nbhd (Y : Set X) (L : ℝ) : Set X := {x | ∃ y ∈ Y, dst x y < L}

/-- Open neighbourhoods are measurable. -/
class NbhdMeas (X : Type*) [PDist X] [MeasurableSpace X] : Prop where
  meas : ∀ (Y : Set X) (L : ℝ), MeasurableSet (nbhd Y L)

theorem NbhdMeas.of_continuous [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (hc : ∀ y : X, Continuous fun x => dst x y) : NbhdMeas X := by
  refine ⟨fun Y L => IsOpen.measurableSet ?_⟩
  have : nbhd Y L = ⋃ y ∈ Y, {x | dst x y < L} := by ext x; simp [nbhd]
  rw [this]; exact isOpen_biUnion fun y _ => isOpen_lt (hc y) continuous_const

theorem nbhd_mono {Y Y' : Set X} {L L' : ℝ} (hY : Y ⊆ Y') (hL : L ≤ L') :
    nbhd Y L ⊆ nbhd Y' L' := fun _ ⟨y, hy, h⟩ => ⟨y, hY hy, h.trans_le hL⟩

theorem subset_nbhd {Y : Set X} {L : ℝ} (hL : 0 < L) : Y ⊆ nbhd Y L :=
  fun x hx => ⟨x, hx, by simpa using hL⟩

end Defs

/-- An equivariant, monotone assignment of envelopes of bounded height to sets of elements. -/
structure Envelopes (Γ Z : Type*) [Group Γ] [PartialOrder Z] [OrderTop Z] [MulAction Γ Z] where
  env : Set Γ → Z
  mono : Monotone env
  conj : ∀ (γ : Γ) (S : Set Γ), env ((fun g => γ * g * γ⁻¹) '' S) = γ • env S
  smul_top : ∀ γ : Γ, γ • (⊤ : Z) = ⊤
  rank : Z → ℕ
  rank_lt : ∀ a b : Z, a < b → rank a < rank b
  height : ℕ
  rank_lt_height : ∀ a : Z, a ≠ ⊤ → rank a < height

/-- Envelopes of finite symmetric sets containing `1` and some other element, other than `⊤`. -/
def Envelopes.Proper {Γ Z : Type*} [Group Γ] [PartialOrder Z] [OrderTop Z] [MulAction Γ Z]
    (E : Envelopes Γ Z) (z : Z) : Prop :=
  z ≠ ⊤ ∧ ∃ S : Set Γ, S.Finite ∧ (1 : Γ) ∈ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ (∃ g ∈ S, g ≠ 1) ∧ E.env S = z

/-- Expansion of equivariant families of sets with separated neighbourhoods, indexed by labels
satisfying `P`. -/
def FamilyExpands (Γ : Type*) {X Z : Type*} [Group Γ] [PDist X] [MeasurableSpace X]
    [MulAction Γ X] [MulAction Γ Z] (ν : Measure X) (P : Z → Prop) (L : ℝ) (θ : ℝ≥0∞) : Prop :=
  ∀ Y : Z → Set X, (∀ z, MeasurableSet (Y z)) →
    (∀ (γ : Γ) (z : Z) (x : X), γ • x ∈ Y (γ • z) ↔ x ∈ Y z) →
    (∀ z, (Y z).Nonempty → P z) →
    (∀ z z' x, x ∈ nbhd (Y z) L → x ∈ nbhd (Y z') L → z = z') →
    ν (⋃ z, Y z) ≤ θ * ν univ

section Main

variable {Γ X Z : Type*} [Group Γ] [PDist X] [MulAction Γ X]

theorem dst_smul_inv (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (g : Γ) (x : X) : dst x (g⁻¹ • x) = dst x (g • x) := by
  rw [← hiso g, smul_inv_smul, dst_comm]

theorem dst_smul_mul_le (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (g h : Γ) (x : X) : dst x ((g * h) • x) ≤ dst x (g • x) + dst x (h • x) := by
  rw [mul_smul, ← hiso g x (h • x)]; exact dst_triangle _ _ _

theorem dst_smul_le_add (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (g : Γ) (x y : X) : dst y (g • y) ≤ dst x (g • x) + 2 * dst x y := by
  have h1 := dst_triangle y x (g • y)
  have h2 := dst_triangle x (g • x) (g • y)
  rw [hiso] at h2; rw [dst_comm y x] at h1; linarith

theorem dst_smul_pow_le (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    {S : Set Γ} {x : X} {R : ℝ} (hS : ∀ g ∈ S, dst x (g • x) ≤ R) :
    ∀ (n : ℕ), ∀ g ∈ S ^ n, dst x (g • x) ≤ n * R
  | 0, g, hg => by rw [pow_zero, mem_one] at hg; simp [hg]
  | n + 1, g, hg => by
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    have := dst_smul_pow_le hiso hS n a ha
    have := hS b hb
    have := dst_smul_mul_le hiso a b x
    push_cast; linarith

theorem short_mono {R R' : ℝ} (h : R ≤ R') (x : X) : short Γ R x ⊆ short Γ R' x :=
  fun _ hg => le_trans (show dst x _ ≤ R from hg) h

theorem one_mem_short {R : ℝ} (h : 0 ≤ R) (x : X) : (1 : Γ) ∈ short Γ R x := by
  simpa [short] using h

theorem short_smul (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (R : ℝ) (γ : Γ) (x : X) : short Γ R (γ • x) = (fun g => γ * g * γ⁻¹) '' short Γ R x := by
  ext g
  simp only [short, mem_ofPred_eq, mem_image]
  constructor
  · intro h
    refine ⟨γ⁻¹ * g * γ, ?_, by group⟩
    rw [← hiso γ]; simpa [mul_smul] using h
  · rintro ⟨g, hg, rfl⟩
    simpa [mul_smul, hiso] using hg

theorem smul_mem_thinSet (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (R : ℝ) (γ : Γ) (x : X) : γ • x ∈ thinSet Γ R ↔ x ∈ thinSet Γ R := by
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨γ⁻¹ * g * γ, fun e => hg ?_, ?_⟩
    · calc g = γ * (γ⁻¹ * g * γ) * γ⁻¹ := by group
        _ = 1 := by rw [e]; group
    · rw [← hiso γ]; simpa [mul_smul] using h
  · rintro ⟨g, hg, h⟩
    refine ⟨γ * g * γ⁻¹, fun e => hg ?_, by simpa [mul_smul, hiso] using h⟩
    calc g = γ⁻¹ * (γ * g * γ⁻¹) * γ := by group
      _ = 1 := by rw [e]; group

theorem exists_stable_step {Z : Type*} [PartialOrder Z] [OrderTop Z] (rank : Z → ℕ)
    (hrank : ∀ a b : Z, a < b → rank a < rank b) (J : ℕ) (hJ : ∀ a, a ≠ ⊤ → rank a < J)
    (f : ℕ → Z) (hf : Monotone f) (htop : f J ≠ ⊤) : ∃ j < J, f j = f (j + 1) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ j ≤ J, j ≤ rank (f j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have := hrank _ _ (lt_of_le_of_ne (hf (Nat.le_succ j)) (hcon j (by omega)))
      have := ih (by omega)
      simp only [Nat.succ_eq_add_one] at *; omega
  have := key J le_rfl
  have := hJ _ htop
  omega

variable [MeasurableSpace X] [Countable Γ]

theorem measurableSet_disp (hcont : ∀ g : Γ, Measurable fun x : X => dst x (g • x)) (g : Γ) (R : ℝ) :
    MeasurableSet {x : X | dst x (g • x) ≤ R} :=
  measurableSet_le (hcont g) measurable_const

theorem measurableSet_thinSet (hcont : ∀ g : Γ, Measurable fun x : X => dst x (g • x)) (R : ℝ) :
    MeasurableSet (thinSet Γ (X := X) R) := by
  have : thinSet Γ (X := X) R = ⋃ g : Γ, ⋃ (_ : g ≠ 1), {x : X | dst x (g • x) ≤ R} := by
    ext x; simp [thinSet]
  rw [this]
  exact MeasurableSet.iUnion fun g => MeasurableSet.iUnion fun _ => measurableSet_disp hcont g R

theorem measurableSet_short_eq (hcont : ∀ g : Γ, Measurable fun x : X => dst x (g • x)) (R : ℝ)
    (S : Set Γ) : MeasurableSet {x : X | short Γ R x = S} := by
  have : {x : X | short Γ R x = S} =
      ⋂ g : Γ, {x : X | dst x (g • x) ≤ R ↔ g ∈ S} := by
    ext x; simp [Set.ext_iff, short]
  rw [this]
  refine MeasurableSet.iInter fun g => ?_
  by_cases hg : g ∈ S
  · convert measurableSet_disp hcont g R using 1; ext x; simp [hg]
  · convert (measurableSet_disp hcont g R).compl using 1; ext x; simp [hg]

/-- Any condition on the set `short R x` defines a measurable set of points. -/
theorem measurableSet_short_pred (hcont : ∀ g : Γ, Measurable fun x : X => dst x (g • x)) (R : ℝ)
    (hfin : ∀ x : X, (short Γ R x).Finite) (p : Set Γ → Prop) :
    MeasurableSet {x : X | p (short Γ R x)} := by
  have : {x : X | p (short Γ R x)} =
      ⋃ S : Finset Γ, ⋃ (_ : p S), {x : X | short Γ R x = S} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun h => ⟨(hfin x).toFinset, by simpa using h, by simp⟩, fun ⟨S, hS, e⟩ => e ▸ hS⟩
  rw [this]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ =>
    measurableSet_short_eq hcont R _

theorem one_le_count {W : Set Γ} {R : ℝ} {x : X} {g : Γ} (hg : g ∈ W)
    (h : dst x (g • x) ≤ R) : 1 ≤ count W R x := by
  refine le_trans ?_ (le_tsum _ g)
  rw [indicator_of_mem (show x ∈ {y : X | g ∈ W ∧ dst y (g • y) ≤ R} from ⟨hg, h⟩)]; rfl

theorem measure_le_trace (ν : Measure X) (hcont : ∀ g : Γ, Measurable fun x : X => dst x (g • x))
    {W : Set Γ} {R : ℝ} {A : Set X} (hA : ∀ x ∈ A, ∃ g ∈ W, dst x (g • x) ≤ R) :
    ν A ≤ trace ν W R := by
  set B : Set X := ⋃ g : Γ, ⋃ (_ : g ∈ W), {x : X | dst x (g • x) ≤ R} with hB
  have hBm : MeasurableSet B :=
    MeasurableSet.iUnion fun g => MeasurableSet.iUnion fun _ => measurableSet_disp hcont g R
  have hAB : A ⊆ B := fun x hx => by
    obtain ⟨g, hg, h⟩ := hA x hx; exact mem_iUnion₂.2 ⟨g, hg, h⟩
  calc ν A ≤ ν B := measure_mono hAB
    _ = ∫⁻ x, B.indicator 1 x ∂ν := (lintegral_indicator_one hBm).symm
    _ ≤ trace ν W R := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ B
      · obtain ⟨g, hg, h⟩ := mem_iUnion₂.1 hx
        rw [indicator_of_mem hx]; exact one_le_count hg h
      · rw [indicator_of_notMem hx]; exact zero_le

variable [PartialOrder Z] [OrderTop Z] [MulAction Γ Z]

/-- The points of the thin part at which the envelope is stable between the scales `a` and `b`
and equals `z`. -/
def stableSet (E : Envelopes Γ Z) (R a b : ℝ) (z : Z) : Set X :=
  {x | x ∈ thinSet Γ R ∧ E.env (short Γ a x) = z ∧ E.env (short Γ b x) = z ∧ z ≠ ⊤}

theorem short_subset_of_dst_le (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    {a b L : ℝ} (hab : a + 4 * L ≤ b) {x y : X} (h : dst x y ≤ 2 * L) :
    short Γ a x ⊆ short Γ b y := fun g hg => by
  have h1 : dst x (g • x) ≤ a := hg
  have := dst_smul_le_add hiso g x y
  show dst y (g • y) ≤ b
  linarith

theorem stableSet_sep (E : Envelopes Γ Z)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    {R a b L : ℝ} (hab : a + 4 * L ≤ b) {z z' : Z} {x : X}
    (h : x ∈ nbhd (stableSet E R a b z) L) (h' : x ∈ nbhd (stableSet E R a b z') L) : z = z' := by
  obtain ⟨y, ⟨_, hy1, hy2, _⟩, hy⟩ := h
  obtain ⟨y', ⟨_, hy1', hy2', _⟩, hy'⟩ := h'
  have hd : dst y y' ≤ 2 * L := by
    have := dst_triangle y x y'; rw [dst_comm y x] at this; linarith
  apply le_antisymm
  · rw [← hy1, ← hy2']; exact E.mono (short_subset_of_dst_le hiso hab hd)
  · rw [← hy1', ← hy2]; exact E.mono (short_subset_of_dst_le hiso hab (dst_comm y y' ▸ hd))

/-- The reduction with an arbitrary bound `t` for the volume of the points at which the
envelope at scale `R + 4 J L` is full. -/
theorem reduction_of_le (ν : Measure X) (E : Envelopes Γ Z)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hcont : ∀ g : Γ, Measurable fun x : X => dst x (g • x))
    (hfin : ∀ (R : ℝ) (x : X), (short Γ R x).Finite)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) {t θ : ℝ≥0∞}
    (hA' : ν {x | E.env (short Γ (R + 4 * E.height * L) x) = ⊤} ≤ t)
    (hexp : FamilyExpands Γ ν E.Proper L θ) :
    ν (thinSet Γ R) ≤ t + E.height * θ * ν univ := by
  set s : ℕ → ℝ := fun j => R + 4 * j * L with hs
  have hs0 : ∀ j, 0 ≤ s j := fun j => by simp only [hs]; positivity
  have hsmono : Monotone s := fun i j hij => by
    simp only [hs]; gcongr
  set Y : ℕ → Z → Set X := fun j => stableSet E R (s j) (s (j + 1)) with hY
  set A : Set X := {x | E.env (short Γ (s E.height) x) = ⊤} with hA
  have hcover : thinSet Γ R ⊆ A ∪ ⋃ j ∈ Finset.range E.height, ⋃ z, Y j z := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · right
      obtain ⟨j, hj, hst⟩ := exists_stable_step E.rank E.rank_lt E.height E.rank_lt_height
        (fun j => E.env (short Γ (s j) x)) (fun i j h => E.mono (short_mono (hsmono h) x)) hxA
      refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, mem_iUnion.2 ⟨_, hx, rfl, hst.symm, ?_⟩⟩
      intro htop
      exact hxA (top_le_iff.1 (htop ▸ E.mono (short_mono (hsmono hj.le) x)))
  have hY' : ∀ j, ν (⋃ z, Y j z) ≤ θ * ν univ := by
    intro j
    refine hexp (Y j) ?_ ?_ ?_ ?_
    · intro z
      exact (measurableSet_thinSet hcont R).inter
        ((measurableSet_short_pred hcont _ (hfin _) fun S => E.env S = z).inter
          ((measurableSet_short_pred hcont _ (hfin _) fun S => E.env S = z).inter
            (MeasurableSet.const _)))
    · intro γ z x
      have hinj : ∀ w : Z, γ • w = γ • z ↔ w = z := fun w => smul_left_cancel_iff γ
      have htop : γ • z ≠ ⊤ ↔ z ≠ ⊤ := by
        conv_lhs => rw [← E.smul_top γ]
        exact not_congr (smul_left_cancel_iff γ)
      simp only [hY, stableSet, mem_ofPred_eq, smul_mem_thinSet hiso, short_smul hiso, E.conj,
        hinj, htop]
    · rintro z ⟨x, ⟨g, hg, hgx⟩, rfl, _, hz⟩
      have hRa : R ≤ s j := by simp only [hs]; have : 0 ≤ 4 * (j : ℝ) * L := by positivity
                               linarith
      exact ⟨hz, _, hfin _ x, one_mem_short (hs0 j) x,
        fun h hh => show dst x (h⁻¹ • x) ≤ s j by rwa [dst_smul_inv hiso],
        ⟨g, hgx.trans hRa, hg⟩, rfl⟩
    · intro z z' x
      exact stableSet_sep E hiso (by simp only [hs]; push_cast; linarith)
  calc ν (thinSet Γ R) ≤ ν (A ∪ ⋃ j ∈ Finset.range E.height, ⋃ z, Y j z) := measure_mono hcover
    _ ≤ ν A + ν (⋃ j ∈ Finset.range E.height, ⋃ z, Y j z) := measure_union_le _ _
    _ ≤ t + ∑ j ∈ Finset.range E.height, θ * ν univ :=
        add_le_add hA' ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => hY' j))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf

/-- **Abstract form of Theorem 2.8.**  If every finite symmetric set with full envelope has a
good element among products of `n` of its elements, and families indexed by proper envelopes
expand by the factor `θ` at scale `L`, then the volume of the `R`-thin part is at most the
partial trace over good elements at scale `n (R + 4 J L)` plus `J θ` times the total volume. -/
theorem reduction (ν : Measure X) (E : Envelopes Γ Z)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hcont : ∀ g : Γ, Measurable fun x : X => dst x (g • x))
    (hfin : ∀ (R : ℝ) (x : X), (short Γ R x).Finite)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) {n : ℕ} {W : Set Γ} {θ : ℝ≥0∞}
    (hgood : ∀ x : X, E.env (short Γ (R + 4 * E.height * L) x) = ⊤ →
      ∃ g ∈ short Γ (R + 4 * E.height * L) x ^ n, g ∈ W)
    (hexp : FamilyExpands Γ ν E.Proper L θ) :
    ν (thinSet Γ R) ≤ trace ν W (n * (R + 4 * E.height * L)) + E.height * θ * ν univ := by
  refine reduction_of_le ν E hiso hcont hfin hR hL (measure_le_trace ν hcont fun x hx => ?_) hexp
  obtain ⟨g, hg, hgW⟩ := hgood x hx
  exact ⟨g, hgW, dst_smul_pow_le hiso (fun _ h => h) n g hg⟩

end Main

end GapTheory
