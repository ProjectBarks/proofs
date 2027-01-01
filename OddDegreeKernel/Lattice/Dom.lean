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

public import OddDegreeKernel.Lattice.Red
import all OddDegreeKernel.Lattice.Red

/-! # A fundamental domain for SLₙ(ℤ) -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

noncomputable section

open Matrix Finset LayerPart.Sh MeasureTheory Filter Topology
variable {n : ℕ}
open scoped ENNReal

instance : Countable (GZ n) := inferInstanceAs (Countable {A : Fin n → Fin n → ℤ // _})

theorem finite_ball (r : ℝ) : {γ : (GZ n) | inc γ ∈ ball r}.Finite := by
  by_contra h
  obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq h ((2 * ⌈r + 1⌉₊ + 1) ^ (n * n) + 1)
  have := card_le_of_bnd ⌈r + 1⌉₊ T fun γ hγ ↦
    (bd_of_ball (hT hγ)).mono (Nat.le_ceil _)
  omega

theorem inc_inj : Function.Injective (inc (n := n)) := fun γ δ h ↦ Subtype.ext <| by
  ext i j
  have : mt (inc γ) i j = mt (inc δ) i j := by rw [h]
  rw [inc_apply, inc_apply] at this
  exact_mod_cast this

theorem int_eq_of_near {a b : ℤ} (h : |(a : ℝ) - b| < 1) : a = b := by
  have : |a - b| < 1 := by exact_mod_cast h
  rw [abs_lt] at this; omega

theorem eq_one_of_nrm {γ : (GZ n)} (h : nrm (inc γ) < 1) : γ = 1 := by
  refine Subtype.ext ?_
  ext i j
  have := (ent_le_sz _ i j).trans_lt h
  change mz γ i j = mz (1 : (GZ n)) i j
  refine int_eq_of_near ?_
  have e : ((mz (1 : (GZ n)) i j : ℤ) : ℝ) = (1 : MR n) i j := by
    change mt (inc 1) i j = _; rw [map_one]; rfl
  rw [e]; exact this

theorem tendsto_one_of_nrm {x : ℕ → (GR n)} (hx : ∀ nn : ℕ, nrm (x nn) ≤ 1 / (nn + 1)) :
    Tendsto x atTop (𝓝 1) := by
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin n)
    (R := ℝ)).isInducing.tendsto_nhds_iff.2 ?_
  change Tendsto (fun nn ↦ (mt (x nn) : Fin n → Fin n → ℝ)) _ (𝓝 (mt 1 : Fin n → Fin n → ℝ))
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun nn ↦ (ent_le_sz (x nn) i j).trans (hx nn))
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Relative distance. -/
def rd (x c : (GR n)) : ℝ := nrm (x * c⁻¹)

theorem cont_rd (c : (GR n)) : Continuous fun x ↦ rd x c := cont_nrm.comp (continuous_mul_const _)

theorem cont_rd' (x : (GR n)) : Continuous fun c ↦ rd x c :=
  cont_nrm.comp ((continuous_const (y := x)).mul continuous_inv)

theorem rd_free_aux {G : Type} [Group G] (N : G → ℝ) {r : ℝ}
    (h : ∀ a b : G, N a < r → N b < r → N (a * b⁻¹) < 1) {a x c : G}
    (h1 : N (x * c⁻¹) < r) (h2 : N (a * x * c⁻¹) < r) : N a < 1 := by
  have := h _ _ h2 h1
  rwa [show a * x * c⁻¹ * (x * c⁻¹)⁻¹ = a by group] at this

theorem exists_small : ∃ r > 0, ∀ a b : (GR n), nrm a < r → nrm b < r → rd a b < 1 := by
  by_contra hn
  push Not at hn
  choose a b ha hb hab using fun nn : ℕ ↦ hn (1 / (nn + 1)) (by positivity)
  have ht := cont_nrm.continuousAt.tendsto.comp
    ((tendsto_one_of_nrm fun nn ↦ (ha nn).le).mul (tendsto_one_of_nrm fun nn ↦ (hb nn).le).inv)
  simp only [inv_one, mul_one, nrm_one] at ht
  obtain ⟨nn, hn⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  exact (hab nn).not_gt hn

/-- The first-hit domain of a sequence of sets. -/
def firstHit (V : ℕ → Set (GR n)) : Set (GR n) :=
  ⋃ nn, V nn \ ⋃ k < nn, ⋃ γ : (GZ n), (fun x ↦ inc γ * x) ⁻¹' V k

theorem mem_firstHit {V : ℕ → Set (GR n)} {x : (GR n)} :
    x ∈ firstHit V ↔ ∃ nn, x ∈ V nn ∧ ∀ k < nn, ∀ γ : (GZ n), inc γ * x ∉ V k := by
  simp [firstHit]

theorem inc_cancel (γ δ : (GZ n)) (x : (GR n)) : inc (γ * δ⁻¹) * (inc δ * x) = inc γ * x := by
  rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]

theorem firstHit_unique {V : ℕ → Set (GR n)}
    (hV : ∀ nn x (γ : (GZ n)), x ∈ V nn → inc γ * x ∈ V nn → γ = 1) (hcov : ∀ x, ∃ nn, x ∈ V nn)
    (x : (GR n)) : ∃! γ : (GZ n), inc γ * x ∈ firstHit V := by
  classical
  have hex : ∃ nn, ∃ γ : (GZ n), inc γ * x ∈ V nn := (hcov x).imp fun nn h ↦ ⟨1, by simpa using h⟩
  obtain ⟨γ, hγ⟩ := Nat.find_spec hex
  have key : ∀ δ : (GZ n), inc δ * x ∈ firstHit V → inc δ * x ∈ V (Nat.find hex) := fun δ hδ ↦ by
    obtain ⟨nn, hn, hk⟩ := mem_firstHit.1 hδ
    rcases lt_trichotomy nn (Nat.find hex) with h | h | h
    · exact absurd ⟨δ, hn⟩ (Nat.find_min hex h)
    · rwa [← h]
    · exact absurd (by rwa [inc_cancel]) (hk _ h (γ * δ⁻¹))
  refine ⟨γ, mem_firstHit.2 ⟨_, hγ, fun k hk δ hδ ↦ Nat.find_min hex hk ⟨δ * γ, by
    rwa [map_mul, mul_assoc]⟩⟩, fun δ hδ ↦ ?_⟩
  have := hV _ _ (δ * γ⁻¹) hγ (by rw [inc_cancel]; exact key δ hδ)
  exact mul_inv_eq_one.1 this

theorem meas_firstHit {V : ℕ → Set (GR n)} (hV : ∀ nn, IsOpen (V nn)) : MeasurableSet (firstHit V) :=
  MeasurableSet.iUnion fun nn ↦ (hV nn).measurableSet.diff
    (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun γ ↦
      (hV k).measurableSet.preimage (measurable_const_mul _))

/-- The neighbourhood of radius `r` of `c`. -/
def nb (r : ℝ) (c : (GR n)) : Set (GR n) := {y | rd y c < r}

theorem rd_free {r : ℝ} (hr' : ∀ a b : (GR n), nrm a < r → nrm b < r → rd a b < 1)
    (c x : (GR n)) (γ : (GZ n)) (h1 : x ∈ nb r c) (h2 : inc γ * x ∈ nb r c) : γ = 1 := by
  simp only [nb, Set.mem_ofPred_eq] at h1 h2
  exact eq_one_of_nrm (rd_free_aux nrm hr' (c := c) h1 h2)

theorem rd_self (x : (GR n)) : rd x x = 0 := by unfold rd; rw [mul_inv_cancel, nrm_one]

theorem nb_cov {r : ℝ} (hr : 0 < r) {c : ℕ → (GR n)} (hc : DenseRange c) (x : (GR n)) :
    ∃ nn, x ∈ nb r (c nn) := by
  have ho : IsOpen {y : (GR n) | rd x y < r} := isOpen_lt (cont_rd' x) continuous_const
  have hx : x ∈ {y : (GR n) | rd x y < r} := by
    change rd x x < r; rwa [rd_self]
  obtain ⟨nn, hn⟩ := hc.exists_mem_open ho ⟨x, hx⟩
  exact ⟨nn, hn⟩

theorem exists_dom_of {r : ℝ} (hr : 0 < r)
    (hr' : ∀ a b : (GR n), nrm a < r → nrm b < r → rd a b < 1) {c : ℕ → (GR n)}
    (hc : DenseRange c) : ∃ D : Set (GR n), MeasurableSet D ∧ ∀ x, ∃! γ : (GZ n), inc γ * x ∈ D :=
  ⟨firstHit fun nn ↦ nb r (c nn),
    meas_firstHit fun nn ↦ isOpen_lt (cont_rd (c nn)) continuous_const,
    firstHit_unique (V := fun nn ↦ nb r (c nn)) (fun nn ↦ rd_free hr' (c nn)) (nb_cov hr hc)⟩

theorem exists_dom : ∃ D : Set (GR n), MeasurableSet D ∧ ∀ x, ∃! γ : (GZ n), inc γ * x ∈ D :=
  exists_small.elim fun _ h ↦ exists_dom_of h.1 h.2 (TopologicalSpace.denseRange_denseSeq (GR n))

end

end DirectPart.K
