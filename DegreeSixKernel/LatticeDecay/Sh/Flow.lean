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
public import DegreeSixKernel.LatticeDecay.Sh.NoAtom
public import DegreeSixKernel.LatticeDecay.Sh.Haar
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Shear-averaged decay and the averaged kernel -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Sh

noncomputable section

open MeasureTheory Filter Topology Finset

/-- Shear data on `G` together with the Mautner property. -/
structure Flow (G : Type) [Group G] [TopologicalSpace G] extends Shears G where
  cont : Continuous fun w : Pl ↦ v (.ofAdd w)
  mautner : ∀ ν : GroupSeminorm G, Tendsto ν (𝓝 1) (𝓝 0) → (∀ w, ν (v w) = 0) → ∀ g, ν g = 0

/-- A contracting element `d` at scale `m`: it scales the plane by `(α, β)`. -/
structure Shift {G : Type} [Group G] [TopologicalSpace G] (Φ : Flow G) where
  m : ℕ
  d : G
  α : ℝ
  β : ℝ
  pos : 0 < m
  sep : (3 * (m : ℝ) ^ 2) ^ 2 * |β| ≤ |α|
  ne : α ≠ 0
  hd : ∀ a b, Φ.v (.ofAdd (pt a b)) * d = d * Φ.v (.ofAdd (pt (α * a) (β * b)))

namespace Shift
variable {G : Type} [Group G] [TopologicalSpace G] {Φ : Flow G} (T : Shift Φ)

/-- The `i`-th and `j`-th shifted element. -/
def mm (i j : ℕ) : G := (Φ.s₁ (sh T.m j))⁻¹ * T.d * Φ.s₀ (sh T.m i)

end Shift

/-- Double average. -/
def avg2 (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ := (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, f i j

theorem avg2_add (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    avg2 n (fun i j ↦ f i j + g i j) = avg2 n f + avg2 n g := by
  simp only [avg2, sum_add_distrib, mul_add]

theorem avg2_const {n : ℕ} (hn : 0 < n) (k : ℝ) : avg2 n (fun _ _ ↦ k) = k := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  simp only [avg2, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem avg2_congr {n : ℕ} {f g : ℕ → ℕ → ℝ} (h : ∀ i < n, ∀ j < n, f i j = g i j) :
    avg2 n f = avg2 n g := by
  unfold avg2
  rw [sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ h i (mem_range.1 hi) j (mem_range.1 hj)]

theorem avg2_nonneg {n : ℕ} {f : ℕ → ℕ → ℝ} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ avg2 n f :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ h _ _)

theorem avg2_neg (n : ℕ) (f : ℕ → ℕ → ℝ) : avg2 n (fun i j ↦ -f i j) = -avg2 n f := by
  simp only [avg2, sum_neg_distrib, mul_neg]

theorem sum_avg2 {ι : Type*} (T : Finset ι) (n : ℕ) (w : ι → ℝ) (f : ι → ℕ → ℕ → ℝ) :
    ∑ γ ∈ T, w γ * avg2 n (f γ) = avg2 n fun i j ↦ ∑ γ ∈ T, w γ * f γ i j := by
  simp only [avg2, mul_sum, mul_left_comm (w _)]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_comm

theorem exists_of_avg2_ne {n : ℕ} {f : ℕ → ℕ → ℝ} (h : avg2 n f ≠ 0) :
    ∃ i < n, ∃ j < n, f i j ≠ 0 := by
  by_contra! H
  exact h (mul_eq_zero_of_right _ (sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦
    H i (mem_range.1 hi) j (mem_range.1 hj)))

namespace Rep
variable {G E : Type} [Group G] [AddCommGroup E] [Module ℝ E] (R : Rep G E)

/-- Restriction to an invariant subspace. -/
def sub (W : Submodule ℝ E) (hW : ∀ g, ∀ x ∈ W, R.act g x ∈ W) : Rep G W where
  ip := R.ip.compl₁₂ W.subtype W.subtype
  symm x y := R.symm x y
  nonneg x := R.nonneg x
  act := ⟨⟨fun g ↦ (R.act g).restrict (hW g), LinearMap.ext fun x ↦ Subtype.ext (R.act_one x)⟩,
    fun g h ↦ LinearMap.ext fun x ↦ Subtype.ext (R.act_mul g h x)⟩
  inv g x y := R.inv g x y

theorem ip_avg (n : ℕ) (g : G) (u v : ℕ → E) :
    R.ip (R.act g (avg n u)) (avg n v) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, R.ip (R.act g (u i)) (v j) := by
  simp only [avg, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
    ← mul_sum]
  rw [sum_comm]; ring

end Rep

section Decay
variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup E] [Module ℝ E] {R : Rep G E} {Φ : Flow G} (T : Shift Φ)
    (hcont : ∀ x y, Continuous fun g ↦ R.ip (R.act g x) y)
include hcont

/-- One-sided decay of the averaged coefficient, when `y` has no atom at the origin. -/
theorem Rep.decayS (x y : E) (hy : (R.res Φ.v).sm y {0} = 0) :
    avg2 (T.m ^ 2) (fun i j ↦ R.ip y (R.act (T.mm i j) x)) ≤ (R.n2 x + R.n2 y) / T.m := by
  have hd := Rep.decay Φ.toShears (Rep.cont_res Φ.cont hcont) T.pos T.sep T.ne T.hd x y hy
  rw [Rep.ip_avg] at hd
  refine le_trans (le_of_eq (avg2_congr fun i _ j _ ↦ ?_)) hd
  rw [R.symm, Rep.ip_act_act, ← Rep.act_mul]; rfl

/-- Two-sided decay of the averaged coefficient, when `y` has no atom at the origin. -/
theorem Rep.abs_decayS (x y : E) (hy : (R.res Φ.v).sm y {0} = 0) :
    |avg2 (T.m ^ 2) fun i j ↦ R.ip y (R.act (T.mm i j) x)| ≤ (R.n2 x + R.n2 y) / T.m := by
  have h2 := Rep.decayS T hcont (-x) y hy
  simp only [map_neg, avg2_neg, Rep.n2_neg] at h2
  exact abs_le.2 ⟨by linarith, Rep.decayS T hcont x y hy⟩

/-- Two-sided decay of the averaged coefficient under a uniform gap. -/
theorem Rep.decayF {K : Set G} {C : ℝ}
    (hK : IsCompact K) (hC : ∀ y ε, 0 ≤ ε → (∀ g ∈ K, R.dsp g y ≤ ε) → R.n2 y ≤ C * ε)
    (x y : E) :
    |avg2 (T.m ^ 2) fun i j ↦ R.ip y (R.act (T.mm i j) x)| ≤ (R.n2 x + R.n2 y) / T.m :=
  Rep.abs_decayS T hcont x y (Rep.sm_zero Φ.cont Φ.mautner hcont hK hC y)

end Decay

theorem le_avg2 {n : ℕ} (hn : 0 < n) {k : ℝ} {f : ℕ → ℕ → ℝ}
    (h : ∀ i < n, ∀ j < n, k ≤ f i j) : k ≤ avg2 n f := by
  rw [← avg2_const hn k]
  unfold avg2
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦
    h i (mem_range.1 hi) j (mem_range.1 hj)) (sq_nonneg _)

variable {G : Type} [Amb G]

/-- The kernel `∫ a(x) a(z⁻¹ x m) dx`. -/
def ker (a : G → ℝ) (m z : G) : ℝ := ∫ x, a x * a (z⁻¹ * x * m) ∂haar

theorem ker_nonneg {a : G → ℝ} (ha : ∀ x, 0 ≤ a x) (m z : G) : 0 ≤ ker a m z :=
  integral_nonneg fun x ↦ mul_nonneg (ha _) (ha _)

/-- The averaged kernel. -/
def kavg {Φ : Flow G} (T : Shift Φ) (a : G → ℝ) (z : G) : ℝ :=
  avg2 (T.m ^ 2) fun i j ↦ ker a (T.mm i j) z

theorem kavg_nonneg {Φ : Flow G} (T : Shift Φ) {a : G → ℝ} (ha : ∀ x, 0 ≤ a x) (z : G) :
    0 ≤ kavg T a z := avg2_nonneg fun _ _ ↦ ker_nonneg ha _ _

end

end LatticeDecay.Sh
end
