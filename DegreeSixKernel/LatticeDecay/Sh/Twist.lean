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
public import DegreeSixKernel.LatticeDecay.Sh.Equi
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Characters of a cocompact lattice have finite image -/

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

/-- `ℝ²` as `ℂ`. -/
def toC (u : Bool → ℝ) : ℂ := ⟨u false, u true⟩
/-- `ℂ` as `ℝ²`. -/
def ofC (z : ℂ) : Bool → ℝ := fun b ↦ if b then z.im else z.re

@[simp] theorem toC_ofC (z : ℂ) : toC (ofC z) = z := rfl
@[simp] theorem ofC_toC (u : Bool → ℝ) : ofC (toC u) = u := funext fun b ↦ by cases b <;> rfl

theorem dot_bool (u v : Bool → ℝ) : dot u v = ((starRingEnd ℂ) (toC u) * toC v).re := by
  simp [dot, toC]; ring

theorem dot_bool_self (u : Bool → ℝ) : dot u u = ‖toC u‖ ^ 2 := by
  rw [dot_bool, Complex.conj_mul']; simp [← Complex.ofReal_pow]

theorem d2_bool (u v : Bool → ℝ) : d2 u v = ‖toC u - toC v‖ ^ 2 := by
  rw [d2, dot_bool_self]; rfl

variable {Γ : Type} [Group Γ]

/-- Rotation by a unitary character. -/
def rotF (ζ : Γ →* Circle) : Fib Γ Bool where
  act :=
    { toFun := fun γ ↦
        { toFun := fun u ↦ ofC (ζ γ * toC u)
          map_add' := fun u v ↦ by
            rw [show toC (u + v) = toC u + toC v from rfl, mul_add]; funext b; cases b <;> rfl
          map_smul' := fun c u ↦ by
            rw [show toC (c • u) = c * toC u from Complex.ext (by simp [toC]) (by simp [toC]),
              mul_left_comm]
            funext b; cases b <;> simp [ofC] }
      map_one' := LinearMap.ext fun u ↦ by simp
      map_mul' := fun γ δ ↦ LinearMap.ext fun u ↦ by simp [mul_assoc] }
  inv γ u v := by
    change dot (ofC _) (ofC _) = _
    rw [dot_bool, dot_bool, toC_ofC, toC_ofC, map_mul, mul_mul_mul_comm, Complex.conj_mul']
    simp

theorem rotF_act (ζ : Γ →* Circle) (γ : Γ) (u : Bool → ℝ) :
    toC ((rotF ζ).act γ u) = ζ γ * toC u := rfl

theorem rigid_rot {ζ : Γ →* Circle} {δ : Γ} (hδ : ζ δ ≠ 1) :
    Lat.Rigid (rotF ζ) (· ∈ (⊤ : Submodule ℝ (Bool → ℝ))) := by
  classical
  have hδ1 : (1 : Γ) ≠ δ := by rintro rfl; simp at hδ
  have hz : (ζ δ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ hδ (Circle.ext h)
  refine ⟨{1, δ}, ‖(ζ δ : ℂ) - 1‖ ^ 2 / 2, by positivity, fun u v _ _ ↦ ?_⟩
  rw [Lat.wd, sum_pair hδ1, Fib.act_one]
  have h := d2_tri ((rotF ζ).act δ v) u v
  have e : d2 ((rotF ζ).act δ v) v = ‖(ζ δ : ℂ) - 1‖ ^ 2 * dot v v := by
    rw [d2_bool, rotF_act, dot_bool_self, ← mul_pow, ← norm_mul, sub_mul, one_mul]
  linarith

/-- A unitary character attached to `χ`. -/
def toCirc (χ : Γ →* Multiplicative UnitAddCircle) : Γ →* Circle where
  toFun γ := AddCircle.toCircle (χ γ).toAdd
  map_one' := by simp
  map_mul' γ δ := by simp [AddCircle.toCircle_add]

theorem toCirc_eq_one {χ : Γ →* Multiplicative UnitAddCircle} {γ : Γ} (h : toCirc χ γ = 1) :
    χ γ = 1 :=
  Multiplicative.toAdd.injective (AddCircle.injective_toCircle one_ne_zero (h.trans
    AddCircle.toCircle_zero.symm))

/-- Some positive power of a unitary character is close to `1` on a finite set. -/
theorem exists_pow_near (ζ : Γ →* Circle) (T : Finset Γ) :
    ∃ j : ℕ, 0 < j ∧ ∀ γ ∈ T, 1 / 2 ≤ ((ζ γ : ℂ) ^ j).re := by
  let w : ℕ → T → Circle := fun i γ ↦ ζ γ ^ i
  obtain ⟨_, -, φ, hφ, hw⟩ := isCompact_univ.tendsto_subseq (x := w) fun _ ↦ Set.mem_univ _
  have h1 : Tendsto (fun i ↦ (w (φ i))⁻¹ * w (φ (i + 1))) atTop (𝓝 1) := by
    simpa using hw.inv.mul ((tendsto_add_atTop_iff_nat 1).2 hw)
  have h2 : ∀ᶠ i in atTop, ∀ γ : T, 1 / 2 < (((w (φ i))⁻¹ * w (φ (i + 1))) γ : ℂ).re :=
    eventually_all.2 fun γ ↦ by
      have hc : Continuous fun w : T → Circle ↦ (w γ : ℂ).re :=
        Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply γ))
      exact ((hc.tendsto _).comp h1).eventually (lt_mem_nhds (by norm_num))
  obtain ⟨i, hi⟩ := h2.exists
  have hlt : φ i < φ (i + 1) := hφ (Nat.lt_succ_self i)
  refine ⟨φ (i + 1) - φ i, Nat.sub_pos_of_lt hlt, fun γ hγ ↦ ?_⟩
  have := (hi ⟨γ, hγ⟩).le
  simp only [w, Pi.mul_apply, Pi.inv_apply] at this
  rwa [mul_comm, ← pow_sub _ hlt.le, Circle.coe_pow] at this

namespace Lat

variable {G : Type} [Amb G] (Λ : Lat G Γ) {Φ : Flow G}

theorem cc_tent1 : Cc (tent (G := G) 1) := cc_tent 1

include Λ in
/-- Every character of a cocompact lattice has finite image. -/
theorem finite_range (hT : ∀ m : ℕ, ∃ T : Shift Φ, m ≤ T.m) (χ : Γ →* Multiplicative UnitAddCircle) : (Set.range χ).Finite := by
  set B := ∫ y, tent 1 y * Λ.per (tent 1) y ∂haar
  set M := (∫ x : G, tent 1 x ∂haar) ^ 2 / Λ.I fun _ ↦ 1
  have hM : 0 < M := div_pos (pow_pos (integral_tent_pos one_pos) 2) Λ.vol_pos
  obtain ⟨m₀, hm⟩ := exists_nat_gt (max (6 * B / M) 0)
  obtain ⟨T, hTm⟩ := hT m₀
  have hm := hm.trans_le (Nat.cast_le.2 hTm)
  set m := T.m
  have hm0 : 0 < m := T.pos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [max_lt_iff, div_lt_iff₀ hM] at hm
  have herr : 2 * B / m < M / 3 := by rw [div_lt_iff₀ hmr]; linarith
  have htot := (abs_lt.1 ((Λ.tot_err T cc_tent1 (tent_nonneg 1)).trans_lt herr)).1
  change -(M / 3) < _ - M at htot
  obtain ⟨j, hj, hnear⟩ := exists_pow_near (toCirc χ) (Λ.suppF T cc_tent1)
  by_cases hall : ∀ γ, (toCirc χ ^ j) γ = 1
  · refine ((Set.finite_Iio j).image fun i : ℕ ↦
      Multiplicative.ofAdd (((i : ℝ) / j : ℝ) : UnitAddCircle)).subset ?_
    rintro _ ⟨γ, rfl⟩
    have h0' : j • (χ γ).toAdd = 0 := AddCircle.injective_toCircle one_ne_zero (by
      rw [AddCircle.toCircle_nsmul, AddCircle.toCircle_zero]; exact hall γ)

    obtain ⟨i, hi, e⟩ := (AddCircle.nsmul_eq_zero_iff hj).1 h0'
    rw [mul_one] at e
    exact ⟨i, hi, congrArg Multiplicative.ofAdd e⟩

  push Not at hall
  obtain ⟨δ, hδ⟩ := hall
  exfalso
  have hc : dot (ofC 1) (ofC 1) = 1 := by simp [dot_bool_self]
  have hd := (abs_lt.1 ((decay_sum (Λ := Λ) (T := T) (F := rotF (toCirc χ ^ j))
    (fun _ _ _ ↦ trivial) (rigid_rot hδ) (c := ofC 1) (c' := ofC 1) trivial trivial cc_tent1
    (tent_nonneg 1)).trans_lt (by rw [hc, one_add_one_eq_two]; exact herr))).2
  have hge : 1 / 2 * Λ.tot T cc_tent1 ≤ ∑ γ ∈ Λ.suppF T cc_tent1,
      dot (ofC 1) ((rotF (toCirc χ ^ j)).act γ (ofC 1)) * kavg T (tent 1) (Λ.ι γ) := by
    rw [tot, mul_sum]
    refine sum_le_sum fun γ hγ ↦ mul_le_mul_of_nonneg_right ?_
      (avg2_nonneg fun _ _ ↦ ker_nonneg (tent_nonneg 1) _ _)
    rw [dot_bool, rotF_act]
    simpa using hnear γ hγ
  linarith

end Lat

end

end LatticeDecay.Sh
end
