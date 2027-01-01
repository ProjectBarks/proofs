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
public import CubicKernel.KernelCount.Vol

@[expose] public section

/-! # A fundamental domain for SL3(Z) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open Matrix Finset CubicKernel.Core.Sh MeasureTheory Filter Topology
open scoped ENNReal

instance : Countable GZ := inferInstanceAs (Countable {A : Fin 3 → Fin 3 → ℤ // _})

theorem finite_ball (r : ℝ) : {γ : GZ | inc γ ∈ ball r}.Finite := by
  by_contra h
  obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq h ((2 * ⌈r + 1⌉₊ + 1) ^ 9 + 1)
  have := card_le_of_bnd ⌈r + 1⌉₊ T fun γ hγ ↦
    (bnd_of_nrm (hT hγ)).mono (Nat.le_ceil _)
  omega

theorem inc_inj : Function.Injective inc := fun γ δ h ↦ Subtype.ext <| by
  ext i j
  have : mt (inc γ) i j = mt (inc δ) i j := by rw [h]
  rw [inc_apply, inc_apply] at this
  exact_mod_cast this

theorem int_eq_of_near {a b : ℤ} (h : |(a : ℝ) - b| < 1) : a = b := by
  have : |a - b| < 1 := by exact_mod_cast h
  rw [abs_lt] at this; omega

theorem eq_one_of_nrm {γ : GZ} (h : nrm (inc γ) < 1) : γ = 1 := by
  refine Subtype.ext ?_
  ext i j
  have := (ent_le_nrm _ i j).trans_lt h
  change CubicKernel.Layers.mat γ i j = CubicKernel.Layers.mat (1 : GZ) i j
  refine int_eq_of_near ?_
  have e : ((CubicKernel.Layers.mat (1 : GZ) i j : ℤ) : ℝ) = (1 : M3 ℝ) i j := by
    change mt (inc 1) i j = _; rw [map_one]; rfl
  rw [e]; exact this

theorem tendsto_one_of_nrm {x : ℕ → GR} (hx : ∀ n : ℕ, nrm (x n) ≤ 1 / (n + 1)) :
    Tendsto x atTop (𝓝 1) := by
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3)
    (R := ℝ)).isInducing.tendsto_nhds_iff.2 ?_
  change Tendsto (fun n ↦ (mt (x n) : Fin 3 → Fin 3 → ℝ)) _ (𝓝 (mt 1 : Fin 3 → Fin 3 → ℝ))
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (ent_le_nrm (x n) i j).trans (hx n))
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Relative distance. -/
def rd (x c : GR) : ℝ := nrm (x * c⁻¹)

theorem cont_rd (c : GR) : Continuous fun x ↦ rd x c := cont_nrm.comp (continuous_mul_const _)

theorem cont_rd' (x : GR) : Continuous fun c ↦ rd x c :=
  cont_nrm.comp ((continuous_const (y := x)).mul continuous_inv)

theorem rd_free_aux {G : Type} [Group G] (N : G → ℝ) {r : ℝ}
    (h : ∀ a b : G, N a < r → N b < r → N (a * b⁻¹) < 1) {a x c : G}
    (h1 : N (x * c⁻¹) < r) (h2 : N (a * x * c⁻¹) < r) : N a < 1 := by
  have := h _ _ h2 h1
  rwa [show a * x * c⁻¹ * (x * c⁻¹)⁻¹ = a by group] at this

theorem exists_small : ∃ r > 0, ∀ a b : GR, nrm a < r → nrm b < r → rd a b < 1 := by
  by_contra hn
  push Not at hn
  choose a b ha hb hab using fun n : ℕ ↦ hn (1 / (n + 1)) (by positivity)
  have ht := cont_nrm.continuousAt.tendsto.comp
    ((tendsto_one_of_nrm fun n ↦ (ha n).le).mul (tendsto_one_of_nrm fun n ↦ (hb n).le).inv)
  simp only [inv_one, mul_one, nrm_one] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  exact (hab n).not_gt hn

/-- The first-hit domain of a sequence of sets. -/
def firstHit (V : ℕ → Set GR) : Set GR :=
  ⋃ n, V n \ ⋃ k < n, ⋃ γ : GZ, (fun x ↦ inc γ * x) ⁻¹' V k

theorem mem_firstHit {V : ℕ → Set GR} {x : GR} :
    x ∈ firstHit V ↔ ∃ n, x ∈ V n ∧ ∀ k < n, ∀ γ : GZ, inc γ * x ∉ V k := by
  simp [firstHit]

theorem inc_cancel (γ δ : GZ) (x : GR) : inc (γ * δ⁻¹) * (inc δ * x) = inc γ * x := by
  rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]

theorem firstHit_unique {V : ℕ → Set GR}
    (hV : ∀ n x (γ : GZ), x ∈ V n → inc γ * x ∈ V n → γ = 1) (hcov : ∀ x, ∃ n, x ∈ V n)
    (x : GR) : ∃! γ : GZ, inc γ * x ∈ firstHit V := by
  classical
  have hex : ∃ n, ∃ γ : GZ, inc γ * x ∈ V n := (hcov x).imp fun n h ↦ ⟨1, by simpa using h⟩
  obtain ⟨γ, hγ⟩ := Nat.find_spec hex
  have key : ∀ δ : GZ, inc δ * x ∈ firstHit V → inc δ * x ∈ V (Nat.find hex) := fun δ hδ ↦ by
    obtain ⟨n, hn, hk⟩ := mem_firstHit.1 hδ
    rcases lt_trichotomy n (Nat.find hex) with h | h | h
    · exact absurd ⟨δ, hn⟩ (Nat.find_min hex h)
    · rwa [← h]
    · exact absurd (by rwa [inc_cancel]) (hk _ h (γ * δ⁻¹))
  refine ⟨γ, mem_firstHit.2 ⟨_, hγ, fun k hk δ hδ ↦ Nat.find_min hex hk ⟨δ * γ, by
    rwa [map_mul, mul_assoc]⟩⟩, fun δ hδ ↦ ?_⟩
  have := hV _ _ (δ * γ⁻¹) hγ (by rw [inc_cancel]; exact key δ hδ)
  exact mul_inv_eq_one.1 this

theorem meas_firstHit {V : ℕ → Set GR} (hV : ∀ n, IsOpen (V n)) : MeasurableSet (firstHit V) :=
  MeasurableSet.iUnion fun n ↦ (hV n).measurableSet.diff
    (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun γ ↦
      (hV k).measurableSet.preimage (measurable_const_mul _))

/-- The neighbourhood of radius `r` of `c`. -/
def nbhd (r : ℝ) (c : GR) : Set GR := {y | rd y c < r}

theorem rd_free {r : ℝ} (hr' : ∀ a b : GR, nrm a < r → nrm b < r → rd a b < 1)
    (c x : GR) (γ : GZ) (h1 : x ∈ nbhd r c) (h2 : inc γ * x ∈ nbhd r c) : γ = 1 := by
  simp only [nbhd, Set.mem_ofPred_eq] at h1 h2
  exact eq_one_of_nrm (rd_free_aux nrm hr' (c := c) h1 h2)

theorem rd_self (x : GR) : rd x x = 0 := by unfold rd; rw [mul_inv_cancel, nrm_one]

theorem nbhd_cov {r : ℝ} (hr : 0 < r) {c : ℕ → GR} (hc : DenseRange c) (x : GR) :
    ∃ n, x ∈ nbhd r (c n) := by
  have ho : IsOpen {y : GR | rd x y < r} := isOpen_lt (cont_rd' x) continuous_const
  have hx : x ∈ {y : GR | rd x y < r} := by
    change rd x x < r; rwa [rd_self]
  obtain ⟨n, hn⟩ := hc.exists_mem_open ho ⟨x, hx⟩
  exact ⟨n, hn⟩

theorem exists_dom_of {r : ℝ} (hr : 0 < r)
    (hr' : ∀ a b : GR, nrm a < r → nrm b < r → rd a b < 1) {c : ℕ → GR}
    (hc : DenseRange c) : ∃ D : Set GR, MeasurableSet D ∧ ∀ x, ∃! γ : GZ, inc γ * x ∈ D :=
  ⟨firstHit fun n ↦ nbhd r (c n),
    meas_firstHit fun n ↦ isOpen_lt (cont_rd (c n)) continuous_const,
    firstHit_unique (V := fun n ↦ nbhd r (c n)) (fun n ↦ rd_free hr' (c n)) (nbhd_cov hr hc)⟩

theorem exists_dom : ∃ D : Set GR, MeasurableSet D ∧ ∀ x, ∃! γ : GZ, inc γ * x ∈ D :=
  exists_small.elim fun _ h ↦ exists_dom_of h.1 h.2 (TopologicalSpace.denseRange_denseSeq GR)

end

end CubicKernel.Core.BB
