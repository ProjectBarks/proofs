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
public import DegreeSixKernel.LatticeDecay.Sh.Flow
public import DegreeSixKernel.LatticeDecay.Sh.Gap
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Decay of the averaged kernel on a cocompact lattice -/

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

variable {G : Type} [Amb G]

namespace Lat

variable {Γ : Type} [Group Γ] (Λ : Lat G Γ) {Φ : Flow G} (T : Shift Φ) {a : G → ℝ}

theorem exists_suppF (ha : Cc a) : ∃ U : Finset Γ, ∀ i < T.m ^ 2, ∀ j < T.m ^ 2,
    ∀ γ, γ ∉ U → ∀ x, a x * a ((Λ.ι γ)⁻¹ * x * T.mm i j) = 0 := by
  classical
  choose U hT using fun p : ℕ × ℕ ↦ Λ.exists_supp ha (T.mm p.1 p.2)
  exact ⟨(range (T.m ^ 2) ×ˢ range (T.m ^ 2)).biUnion U, fun i hi j hj γ hγ ↦
    hT (i, j) γ fun h ↦ hγ (mem_biUnion.2 ⟨(i, j), by simp [hi, hj], h⟩)⟩

/-- The support of the averaged kernel. -/
def suppF (ha : Cc a) : Finset Γ := (Λ.exists_suppF T ha).choose

theorem suppF_spec (ha : Cc a) : ∀ i < T.m ^ 2, ∀ j < T.m ^ 2,
    ∀ γ, γ ∉ Λ.suppF T ha → ∀ x, a x * a ((Λ.ι γ)⁻¹ * x * T.mm i j) = 0 :=
  (Λ.exists_suppF T ha).choose_spec

theorem kavg_supp (ha : Cc a)  {γ : Γ} (hγ : γ ∉ Λ.suppF T ha) :
    kavg T a (Λ.ι γ) = 0 := by
  by_contra h
  obtain ⟨i, hi, j, hj, h⟩ := exists_of_avg2_ne h
  simp [ker, Λ.suppF_spec T ha i hi j hj γ hγ] at h

variable {Λ T} {Q : Type} [Fintype Q] {F : Fib Γ Q}

/-- Sections with values in an invariant subspace. -/
def secW (Λ : Lat G Γ) (F : Fib Γ Q) (W : Submodule ℝ (Q → ℝ)) : Submodule ℝ (Λ.sec F) where
  carrier := {f | ∀ x, f.1 x ∈ W}
  add_mem' hf hg x := W.add_mem (hf x) (hg x)
  zero_mem' _ := W.zero_mem
  smul_mem' c _ hf x := W.smul_mem c (hf x)

theorem psec_mem {W : Submodule ℝ (Q → ℝ)} (hW : ∀ γ, ∀ u ∈ W, F.act γ u ∈ W) {c : Q → ℝ}
    (hc : c ∈ W) (ha : Cc a) : Λ.psec F c ha ∈ secW Λ F W := fun x ↦ by
  obtain ⟨T, hT⟩ := exists_fin_at (Λ := Λ) ha x
  change Λ.pfun F c a x ∈ W
  rw [pfun_eq hT]
  exact W.sum_mem fun γ _ ↦ W.smul_mem _ (hW γ c hc)

/-- **Decay on the lattice.** -/
theorem decay_sum {W : Submodule ℝ (Q → ℝ)} (hW : ∀ γ, ∀ u ∈ W, F.act γ u ∈ W)
    (hP : Rigid F (· ∈ W)) {c c' : Q → ℝ} (hc : c ∈ W) (hc' : c' ∈ W) (ha : Cc a)
    (ha0 : ∀ x, 0 ≤ a x) :
    |∑ γ ∈ Λ.suppF T ha, dot c (F.act γ c') * kavg T a (Λ.ι γ)| ≤
      (dot c' c' + dot c c) * (∫ y, a y * Λ.per a y ∂haar) / T.m := by
  obtain ⟨K, C, hK, hC⟩ := exists_gap (Λ := Λ) hP
  let R : Rep G (secW Λ F W) := (rep Λ F).sub _ fun g x hx y ↦ hx (y * g)
  let f : secW Λ F W := ⟨_, psec_mem hW hc ha⟩
  let h : secW Λ F W := ⟨_, psec_mem hW hc' ha⟩
  have hd := Rep.decayF (R := R) T (fun x y ↦ cont_rep x.1 y.1) hK
    (fun y ε _ ↦ hC y.1 ε y.2) h f
  unfold kavg
  rw [sum_avg2, avg2_congr (g := fun i j ↦ R.ip f (R.act (T.mm i j) h)) fun i hi j hj ↦
    (sip_psec_shift c c' ha _ (Λ.suppF_spec T ha i hi j hj)).symm]
  refine hd.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [add_mul]
  exact add_le_add (sip_psec_le c' ha ha0) (sip_psec_le c ha ha0)

end Lat

end

end LatticeDecay.Sh
end
