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
public import DegreeSixKernel.LatticeDecay.Sh.Cone
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Abstract decay theorem -/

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

open Finset MeasureTheory

/-- First coordinate. -/
abbrev c0 (ξ : Pl) : ℝ := ξ 0
/-- Second coordinate. -/
abbrev c1 (ξ : Pl) : ℝ := ξ 1

/-- Data for the decay theorem: a homomorphism from the plane, two families of shears and a
contracting element. -/
structure Shears (G : Type) [Group G] where
  v : Multiplicative Pl →* G
  /-- Acts on the plane by `(a, b) ↦ (a, b + s a)`. -/
  s₀ : ℝ → G
  /-- Acts on the plane by `(a, b) ↦ (a + s b, b)`. -/
  s₁ : ℝ → G
  h₀ : ∀ s a b, v (.ofAdd (pt a b)) * s₀ s = s₀ s * v (.ofAdd (pt a (b + s * a)))
  h₁ : ∀ s a b, v (.ofAdd (pt a b)) * s₁ s = s₁ s * v (.ofAdd (pt (a + s * b) b))

/-- The shear parameter. -/
def sh (m i : ℕ) : ℝ := 3 * i / (3 * (m : ℝ) ^ 2)

theorem sh_mem {m i : ℕ} (hi : i < m ^ 2) : 0 ≤ sh m i ∧ sh m i ≤ 1 := by
  have : (0 : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  refine ⟨by unfold sh; positivity, ?_⟩
  rw [sh, div_le_one (by positivity)]
  gcongr
  exact_mod_cast hi.le

namespace Rep

variable {G E : Type} [Group G] [AddCommGroup E] [Module ℝ E] (R : Rep G E)

/-- Restriction along a homomorphism. -/
def res {H : Type} [Group H] (φ : H →* G) : Rep H E :=
  ⟨R.ip, R.symm, R.nonneg, R.act.comp φ, fun h ↦ R.inv (φ h)⟩

variable {R} (S : Shears G)

theorem img_of {g : G} {A B : Pl → Pl} (hB : Continuous B)
    (hAB : ∀ ξ v, inner ℝ (B ξ) v = inner ℝ ξ (A v))
    (h : ∀ v, S.v (.ofAdd v) * g = g * S.v (.ofAdd (A v))) (x : E) :
    (R.res S.v).Img A B x (R.act g x) := by
  refine ⟨hB, hAB, fun v ↦ ?_⟩
  change R.ip (R.act (S.v _) (R.act g x)) (R.act g x) = R.ip (R.act (S.v _) x) x
  rw [← act_mul, h, act_mul, R.inv]

theorem pt_eta (v : Pl) : pt (v 0) (v 1) = v := pl_ext rfl rfl

theorem img₀ (s : ℝ) (x : E) :
    (R.res S.v).Img (fun v ↦ pt (v 0) (v 1 + s * v 0)) (fun ξ ↦ pt (ξ 0 + s * ξ 1) (ξ 1)) x
      (R.act (S.s₀ s) x) :=
  img_of S (A := fun v ↦ pt (v 0) (v 1 + s * v 0)) (B := fun ξ ↦ pt (ξ 0 + s * ξ 1) (ξ 1))
    (cont_pt (cont_c0.add (continuous_const.mul cont_c1)) cont_c1)
    (fun ξ v ↦ by simp only [inner_pl, pt_zero, pt_one]; ring)
    (fun v ↦ by simpa only [pt_eta] using S.h₀ s (v 0) (v 1)) x

theorem img₁ (s : ℝ) (x : E) :
    (R.res S.v).Img (fun v ↦ pt (v 0 + s * v 1) (v 1)) (fun ξ ↦ pt (ξ 0) (ξ 1 + s * ξ 0)) x
      (R.act (S.s₁ s) x) :=
  img_of S (A := fun v ↦ pt (v 0 + s * v 1) (v 1)) (B := fun ξ ↦ pt (ξ 0) (ξ 1 + s * ξ 0))
    (cont_pt cont_c0 (cont_c1.add (continuous_const.mul cont_c0)))
    (fun ξ v ↦ by simp only [inner_pl, pt_zero, pt_one]; ring)
    (fun v ↦ by simpa only [pt_eta] using S.h₁ s (v 0) (v 1)) x

/-- **Decay.** If `d` scales the dual coordinates by `α`, `β` with `(3m²)² |β| ≤ |α|`, the
coefficient averaged over `m²` shears on each side is at most `(‖x‖² + ‖y‖²)/m`. -/
theorem decay (hc : (R.res S.v).Cont) {m : ℕ} (hm : 0 < m) {d : G} {α β : ℝ}
    (hαβ : (3 * (m : ℝ) ^ 2) ^ 2 * |β| ≤ |α|) (hα : α ≠ 0)
    (hd : ∀ a b, S.v (.ofAdd (pt a b)) * d = d * S.v (.ofAdd (pt (α * a) (β * b))))
    (x y : E) (hy : (R.res S.v).sm y {0} = 0) :
    R.ip (R.act d (avg (m ^ 2) fun i ↦ R.act (S.s₀ (sh m i)) x))
      (avg (m ^ 2) fun i ↦ R.act (S.s₁ (sh m i)) y) ≤ (R.n2 x + R.n2 y) / m := by
  set P := R.res S.v
  set t : ℝ := 3 * (m : ℝ) ^ 2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : 0 < t := by positivity
  have hn : 0 < m ^ 2 := by positivity
  let X := avg (m ^ 2) fun i ↦ R.act (S.s₀ (sh m i)) x
  let Y := avg (m ^ 2) fun i ↦ R.act (S.s₁ (sh m i)) y
  have hX : P.sm X (cone c1 c0 t) ≤ R.n2 x / (m : ℝ) ^ 2 := by
    have := sm_avg_le hc cont_c1 cont_c0 ht hn x _ _ _ (fun i ↦ img₀ S (sh m i) x)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rwa [Nat.cast_pow] at this
  have hY : P.sm Y (cone c0 c1 t) ≤ R.n2 y / (m : ℝ) ^ 2 := by
    have := sm_avg_le hc cont_c0 cont_c1 ht hn y _ _ _ (fun i ↦ img₁ S (sh m i) y)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rwa [Nat.cast_pow] at this
  have hD : ∀ z, P.Img (fun v ↦ pt (α * v 0) (β * v 1)) (fun ξ ↦ pt (α * ξ 0) (β * ξ 1)) z
      (R.act d z) := img_of S
    (cont_pt (continuous_const.mul cont_c0) (continuous_const.mul cont_c1))
    (fun ξ v ↦ by simp only [inner_pl, pt_zero, pt_one]; ring)
    (fun v ↦ by simpa only [pt_eta] using hd (v 0) (v 1))
  have hY0 : P.sm Y {0} = 0 := by
    refine le_antisymm ?_ (sm_nonneg _ _)
    simp only [Y, avg, sm_smul hc]
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ((sm_sum_le hc _ _ _).trans ?_)
    refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sum_nonpos fun i _ ↦ ?_)
    rw [(img₁ S (sh m i) y).sm hc (measurableSet_singleton _)]
    refine (sm_mono _ fun ξ hξ ↦ ?_).trans hy.le
    have e0 : ξ 0 = 0 := congrArg (· 0) (Set.mem_singleton_iff.1 hξ)
    have e1 : ξ 1 + sh m i * ξ 0 = 0 := congrArg (· 1) (Set.mem_singleton_iff.1 hξ)
    rw [e0, mul_zero, add_zero] at e1
    exact pl_ext e0 e1
  let Ω : Set Pl := {ξ | |ξ 0| < t * |ξ 1|}
  have hΩ : MeasurableSet Ω := measurableSet_lt cont_c0.abs.measurable
    (continuous_const.mul cont_c1.abs).measurable
  refine ip_le_split hc (R.act d X) Y hΩ hm' ?_ ?_ ?_ ?_
  · rw [(hD X).sm hc hΩ]
    refine (sm_mono _ fun ξ hξ ↦ ?_).trans hX
    change |α * ξ 0| < t * |β * ξ 1| at hξ
    rw [abs_mul, abs_mul] at hξ
    have hα' := abs_pos.2 hα
    have h1 : 0 < |ξ 1| := by
      by_contra h
      rw [le_antisymm (not_lt.1 h) (abs_nonneg _)] at hξ
      simp at hξ; linarith [mul_nonneg hα'.le (abs_nonneg (ξ 0))]
    refine ⟨?_, abs_pos.1 h1⟩
    change t * |ξ 0| ≤ |ξ 1|
    refine le_of_mul_le_mul_left ?_ hα'
    nlinarith [mul_le_mul_of_nonneg_right hαβ h1.le]
  · have hsub : Ωᶜ ⊆ cone c0 c1 t ∪ {0} := fun ξ hξ ↦ by
      change ¬ |ξ 0| < t * |ξ 1| at hξ
      rw [not_lt] at hξ
      by_cases h0 : ξ 0 = 0
      · right
        rw [h0, abs_zero] at hξ
        exact pl_ext h0 (abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right hξ ht))
      · exact Or.inl ⟨hξ, h0⟩
    have : P.sm Y Ωᶜ ≤ P.sm Y (cone c0 c1 t) + P.sm Y {0} :=
      (sm_mono Y hsub).trans (measureReal_union_le _ _)
    linarith
  · change R.n2 _ ≤ _
    rw [n2_act]; exact R.n2_avg_le hn _ fun i _ ↦ (R.n2_act _ _).le
  · exact R.n2_avg_le hn _ fun i _ ↦ (R.n2_act _ _).le

end Rep

end

end LatticeDecay.Sh
end
