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
public import DegreeSixKernel.LatticeDecay.Sh.Spec
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Cross spectral masses by polarization -/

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

open Finset MeasureTheory Complex

namespace Rep

variable {E : Type} [AddCommGroup E] [Module ℝ E] {R : PRep E}

/-- The symmetrized cross coefficient. -/
def scf (R : PRep E) (x y : E) (v : Pl) : ℝ := (R.cf x y v + R.cf y x v) / 2

/-- The cross spectral mass. -/
def tau (R : PRep E) (x y : E) (Ω : Set Pl) : ℝ := (R.sm (x + y) Ω - R.sm (x - y) Ω) / 4

theorem cf_pol (x y : E) (v : Pl) :
    R.cf (x + y) (x + y) v - R.cf (x - y) (x - y) v = 4 * R.scf x y v := by
  rw [cf_add_self, cf_sub_self, scf]; ring

/-- Transfer of signed linear identities. -/
theorem sm_transfer0 (hc : R.Cont) {n : ℕ} (a : Fin n → ℝ) (x : Fin n → E)
    (h : ∀ v, ∑ i, a i * R.cf (x i) (x i) v = 0) (Ω : Set Pl) : ∑ i, a i * R.sm (x i) Ω = 0 := by
  have e : ∀ f : Fin n → ℝ, ∑ i, a i * f i =
      ∑ i, max (a i) 0 * f i - ∑ i, max (-a i) 0 * f i := fun f ↦ by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sub_mul]; congr 1
    rcases le_total 0 (a i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [e, sub_eq_zero]
  exact sm_transfer hc _ x _ x (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
    (fun v ↦ by rw [← sub_eq_zero, ← e, h]) Ω

/-- Transfer for combinations of cross masses and masses. -/
theorem tau_transfer (hc : R.Cont) {n : ℕ} (a : Fin n → ℝ) (x y : Fin n → E)
    (h : ∀ v, ∑ i, a i * R.scf (x i) (y i) v = 0) (Ω : Set Pl) :
    ∑ i, a i * R.tau (x i) (y i) Ω = 0 := by
  have := sm_transfer0 hc (Fin.append a fun i ↦ -a i)
    (Fin.append (fun i ↦ x i + y i) fun i ↦ x i - y i) (fun v ↦ by
      rw [Fin.sum_univ_add, ← sum_add_distrib, ← mul_zero (4 : ℝ), ← h v, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.append_left, Fin.append_right]
      linear_combination a i * cf_pol (R := R) (x i) (y i) v) Ω
  rw [Fin.sum_univ_add, ← sum_add_distrib] at this
  simp only [Fin.append_left, Fin.append_right] at this
  rw [← mul_right_inj' (four_ne_zero (α := ℝ)), mul_zero, ← this, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold tau; ring

theorem scf_self (x : E) (v : Pl) : R.scf x x v = R.cf x x v := by unfold scf; ring

theorem scf_add_left (x x' y : E) (v : Pl) : R.scf (x + x') y v = R.scf x y v + R.scf x' y v := by
  simp only [scf, cf_add_left, cf_add_right]; ring

theorem scf_smul_left (c : ℝ) (x y : E) (v : Pl) : R.scf (c • x) y v = c * R.scf x y v := by
  simp only [scf, cf_smul_left, cf_smul_right]; ring

theorem scf_comm (x y : E) (v : Pl) : R.scf x y v = R.scf y x v := by unfold scf; ring

theorem tau_comm (hc : R.Cont) (x y : E) (Ω : Set Pl) : R.tau x y Ω = R.tau y x Ω := by
  have := tau_transfer hc ![1, -1] ![x, y] ![y, x] (fun v ↦ by simp [scf_comm y x]) Ω
  simp at this; linarith

theorem tau_add_compl (hc : R.Cont) (x y : E) {Ω : Set Pl} (h : MeasurableSet Ω) :
    R.tau x y Ω + R.tau x y Ωᶜ = R.ip x y := by
  have h1 := sm_add_compl hc (x + y) h
  have h2 := sm_add_compl hc (x - y) h
  rw [n2_add] at h1; rw [n2_sub] at h2
  unfold tau; linarith

theorem tau_self (hc : R.Cont) (x : E) (Ω : Set Pl) : R.tau x x Ω = R.sm x Ω := by
  have := sm_transfer0 hc ![1, -1, -4] ![x + x, x - x, x] (fun v ↦ by
    have := cf_pol (R := R) x x v
    rw [scf_self] at this
    simp [Fin.sum_univ_three] at this ⊢; linarith) Ω
  simp [Fin.sum_univ_three] at this
  simp only [tau, sub_self]
  linarith

theorem tau_add_left (hc : R.Cont) (x x' y : E) (Ω : Set Pl) :
    R.tau (x + x') y Ω = R.tau x y Ω + R.tau x' y Ω := by
  have := tau_transfer hc ![1, -1, -1] ![x + x', x, x'] ![y, y, y] (fun v ↦ by
    simp [Fin.sum_univ_three, scf_add_left]) Ω
  simp [Fin.sum_univ_three] at this; linarith

theorem tau_smul_left (hc : R.Cont) (c : ℝ) (x y : E) (Ω : Set Pl) :
    R.tau (c • x) y Ω = c * R.tau x y Ω := by
  have := tau_transfer hc ![1, -c] ![c • x, x] ![y, y] (fun v ↦ by simp [scf_smul_left]) Ω
  simp at this; linarith

theorem tau_smul_right (hc : R.Cont) (c : ℝ) (x y : E) (Ω : Set Pl) :
    R.tau x (c • y) Ω = c * R.tau x y Ω := by
  rw [tau_comm hc, tau_smul_left hc, tau_comm hc]

theorem tau_zero_left (hc : R.Cont) (y : E) (Ω : Set Pl) : R.tau 0 y Ω = 0 := by
  simpa using tau_smul_left hc 0 y y Ω

theorem tau_sum_left (hc : R.Cont) {ι : Type*} (s : Finset ι) (f : ι → E) (y : E) (Ω : Set Pl) :
    R.tau (∑ i ∈ s, f i) y Ω = ∑ i ∈ s, R.tau (f i) y Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tau_zero_left hc]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, tau_add_left hc, ih]

theorem tau_sum_right (hc : R.Cont) {ι : Type*} (s : Finset ι) (f : ι → E) (y : E) (Ω : Set Pl) :
    R.tau y (∑ i ∈ s, f i) Ω = ∑ i ∈ s, R.tau y (f i) Ω := by
  rw [tau_comm hc, tau_sum_left hc]; exact sum_congr rfl fun _ _ ↦ tau_comm hc _ _ _

theorem tau_le_amgm (hc : R.Cont) (x y : E) (Ω : Set Pl) {l : ℝ} (hl : 0 < l) :
    R.tau x y Ω ≤ (l * R.sm x Ω + R.sm y Ω / l) / 2 := by
  have := tau_transfer hc ![1, -l ^ 2, -1, 2 * l] ![l • x - y, x, y, x] ![l • x - y, x, y, y]
    (fun v ↦ by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val, scf_self, cf_sub_self, cf_smul_left, cf_smul_right, scf]
      ring) Ω
  rw [Fin.sum_univ_four] at this
  simp only [Matrix.cons_val, tau_self hc] at this
  rw [show (l * R.sm x Ω + R.sm y Ω / l) / 2 = (l ^ 2 * R.sm x Ω + R.sm y Ω) / (2 * l) by
    field_simp, le_div_iff₀ (by positivity)]
  linarith [sm_nonneg (R := R) (l • x - y) Ω]

theorem tau_le (hc : R.Cont) (x y : E) (Ω : Set Pl) :
    R.tau x y Ω ≤ (R.sm x Ω + R.sm y Ω) / 2 := by
  simpa using tau_le_amgm hc x y Ω one_pos

theorem sm_sum_le (hc : R.Cont) {ι : Type*} (s : Finset ι) (f : ι → E) (Ω : Set Pl) :
    R.sm (∑ i ∈ s, f i) Ω ≤ s.card * ∑ i ∈ s, R.sm (f i) Ω := by
  rw [← tau_self hc, tau_sum_left hc]
  simp only [tau_sum_right hc]
  calc _ ≤ ∑ i ∈ s, ∑ j ∈ s, (R.sm (f i) Ω + R.sm (f j) Ω) / 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ tau_le hc _ _ _
    _ = _ := by
        simp only [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        ring

theorem sm_smul (hc : R.Cont) (c : ℝ) (x : E) (Ω : Set Pl) :
    R.sm (c • x) Ω = c ^ 2 * R.sm x Ω := by
  rw [← tau_self hc, tau_smul_left hc, tau_smul_right hc, tau_self hc]; ring

/-- Equivariance of spectral masses. -/
theorem sm_map (hc : R.Cont) {x y : E} {A B : Pl → Pl} (hB : Measurable B)
    (hAB : ∀ ξ v, inner ℝ (B ξ) v = inner ℝ ξ (A v)) (h : ∀ v, R.cf y y v = R.cf x x (A v))
    {Ω : Set Pl} (hΩ : MeasurableSet Ω) : R.sm y Ω = R.sm x (B ⁻¹' Ω) := by
  have : R.spec y = (R.spec x).map B := spec_eq hc fun v ↦ by
    rw [h, ← congrFun (charFun_spec hc x), charFun_apply, charFun_apply,
      integral_map hB.aemeasurable (by fun_prop)]
    simp only [hAB]
  rw [sm, sm, this, map_measureReal_apply hB hΩ]

end Rep

end

end LatticeDecay.Sh
end
