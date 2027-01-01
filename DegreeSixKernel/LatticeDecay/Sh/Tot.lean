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
public import DegreeSixKernel.LatticeDecay.Sh.Mix
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The total mass of the averaged kernel -/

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

/-- The trivial representation. -/
def trivF (Γ : Type) [Group Γ] : Fib Γ Unit where
  act := 1
  inv _ _ _ := rfl

theorem dot_unit (u v : Unit → ℝ) : dot u v = u () * v () := by simp [dot]

namespace Lat

variable {G : Type} [Amb G] {Γ : Type} [Group Γ] (Λ : Lat G Γ) {Φ : Flow G} (T : Shift Φ) {a : G → ℝ}

/-- The constant section `1`. -/
def one : Λ.sec (trivF Γ) := ⟨fun _ _ ↦ 1, continuous_const, fun _ _ ↦ rfl⟩

theorem sip_unit (f h : Λ.sec (trivF Γ)) : sip f h = Λ.I fun x ↦ f.1 x () * h.1 x () := by
  simp only [sip, dot_unit]

theorem cont_unit (f : Λ.sec (trivF Γ)) : Continuous fun x ↦ f.1 x () :=
  (continuous_apply ()).comp (sec_cont f)

theorem exists_gap_triv : ∃ (K : Set G) (C : ℝ), IsCompact K ∧
    ∀ (f : Λ.sec (trivF Γ)) (ε : ℝ), sip f Λ.one = 0 → (∀ g ∈ K, (rep Λ _).dsp g f ≤ ε) →
      (rep Λ _).n2 f ≤ C * ε := by
  classical
  refine exists_gap' _ {1} one_pos fun f hf x ↦ ?_
  rw [one_mul]
  have hc := Λ.cont_unit f
  have e : (fun y ↦ wd (trivF Γ) {1} (f.1 x) (f.1 y)) = fun y ↦
      (f.1 y () * f.1 y () - 2 * f.1 x () * f.1 y ()) + f.1 x () * f.1 x () := funext fun y ↦ by
    simp only [wd, sum_singleton, Fib.act_one, d2, dot_unit, Pi.sub_apply]; ring
  have c1 : Continuous fun y ↦ 2 * f.1 x () * f.1 y () := continuous_const.mul hc
  rw [sip_unit] at hf ⊢
  simp only [one, mul_one] at hf
  rw [e, Λ.I_add (f := fun y ↦ f.1 y () * f.1 y () - 2 * f.1 x () * f.1 y ())
    ((hc.mul hc).sub c1) continuous_const,
    Λ.I_sub (f := fun y ↦ f.1 y () * f.1 y ()) (hc.mul hc) c1, I_cmul, hf, I_const]
  have := mul_nonneg (mul_self_nonneg (f.1 x ())) Λ.vol_pos.le
  linarith

/-- The total mass of the averaged kernel. -/
def tot (ha : Cc a) : ℝ := ∑ γ ∈ Λ.suppF T ha, kavg T a (Λ.ι γ)

theorem tot_err (ha : Cc a) (ha0 : ∀ x, 0 ≤ a x) :
    |Λ.tot T ha - (∫ x, a x ∂haar) ^ 2 / Λ.I (fun _ ↦ 1)| ≤
      2 * (∫ y, a y * Λ.per a y ∂haar) / T.m := by
  obtain ⟨K, C, hK, hC⟩ := Λ.exists_gap_triv
  let R := rep Λ (trivF Γ)
  let f := Λ.psec (trivF Γ) (fun _ ↦ 1) ha
  set A := ∫ x, a x ∂haar with hAdef
  set V := Λ.I fun _ ↦ 1 with hVdef
  have hV : 0 < V := Λ.vol_pos
  have h11 : R.ip Λ.one Λ.one = V := by
    change sip _ _ = _; rw [sip_unit]; simp [one, V]
  have hf1 : R.ip f Λ.one = A := by
    change sip _ _ = _; rw [sip_psec]; simp [dot_unit, one, A]
  have hfix : ∀ g, R.act g Λ.one = Λ.one := fun _ ↦ rfl
  let W : Submodule ℝ (Λ.sec (trivF Γ)) := LinearMap.ker (R.ip.flip Λ.one)
  have hW : ∀ g, ∀ x ∈ W, R.act g x ∈ W := fun g x hx ↦ by
    change R.ip (R.act g x) Λ.one = 0
    rw [← hfix g, R.inv]; exact hx
  let t := A / V
  have ht : t * V = A := div_mul_cancel₀ _ hV.ne'
  let f0 : W := ⟨f - t • Λ.one, by
    change R.ip (f - t • Λ.one) Λ.one = 0
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hf1, h11, smul_eq_mul, ht,
      sub_self]⟩
  have hsplit : ∀ g, R.ip f (R.act g f) = A ^ 2 / V + R.ip f0.1 (R.act g f0.1) := fun g ↦ by
    have e : f = f0.1 + t • Λ.one := (sub_add_cancel _ _).symm
    have h0 : R.ip f0.1 Λ.one = 0 := f0.2
    have h0' : R.ip (R.act g f0.1) Λ.one = 0 := hW g _ f0.2
    conv_lhs => rw [e]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hfix,
      h0, h11, R.symm Λ.one (R.act g f0.1), h0']
    rw [← ht]; field_simp; ring
  have hd := Rep.decayF (R := R.sub W hW) T (fun x y ↦ cont_rep x.1 y.1) hK
    (fun y ε _ ↦ hC y.1 ε y.2) f0 f0
  have e : Λ.tot T ha = A ^ 2 / V +
      avg2 (T.m ^ 2) fun i j ↦ (R.sub W hW).ip f0 ((R.sub W hW).act (T.mm i j) f0) := by
    have := sum_avg2 (Λ.suppF T ha) (T.m ^ 2) (fun _ ↦ 1) fun γ i j ↦ ker a (T.mm i j) (Λ.ι γ)
    simp only [one_mul] at this
    rw [tot]; unfold kavg
    rw [this, ← avg2_const (n := T.m ^ 2) (pow_pos T.pos 2) (A ^ 2 / V), ← avg2_add]
    refine avg2_congr fun i hi j hj ↦ Eq.trans ?_ (hsplit _)
    change _ = sip _ (shift _ _)
    rw [sip_psec_shift _ _ ha _ (Λ.suppF_spec T ha i hi j hj)]
    simp [dot_unit, trivF]
  rw [e, add_sub_cancel_left]
  refine hd.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h1 := hsplit 1
  rw [R.act_one, R.act_one] at h1
  have h2 : R.ip f f ≤ _ := sip_psec_le (Λ := Λ) (F := trivF Γ) (fun _ ↦ 1) ha ha0
  rw [dot_unit] at h2
  have h3 : 0 ≤ A ^ 2 / V := by positivity
  change R.ip f0.1 f0.1 + R.ip f0.1 f0.1 ≤ _
  linarith

end Lat

end

end LatticeDecay.Sh
end
