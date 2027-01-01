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

public import FunctionFieldKernel.Orbits.Base
public import FunctionFieldKernel.Orbits.Witness
public import FunctionFieldKernel.Algebra.Glue

/-!
# Auxiliary facts for the assembly of Lemma 15
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OrbitCount

open KernelCore

open IsDedekindDomain WithZero KernelCore.Algebra

noncomputable section

section Aux

variable {K : Type} [Field K] [FFld K] {a b : K}

/-- A nonzero integer divisible by every place of a finite set and by `2`. -/
theorem exists_modulus (W : Finset (Place K)) :
    ∃ β : OInt K, β ≠ 0 ∧ (2 : OInt K) ∣ β ∧ ∀ v ∈ W, β ∈ v.asIdeal := by
  have : ∀ v : Place K, ∃ x ∈ v.asIdeal, x ≠ 0 := fun v =>
    Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  choose f hf hf0 using this
  refine ⟨2 * ∏ v ∈ W, f v, mul_ne_zero (two_unit_OInt (k := K)).ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => hf0 v),
    dvd_mul_right _ _, fun v hv => ?_⟩
  exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem f hv) (hf v))

theorem notMem_of_adm {r β : OInt K} (hr : r ∈ adm β) {v : Place K} (h : r ∈ v.asIdeal) :
    β ∉ v.asIdeal := fun h' => by
  obtain ⟨x, y, e⟩ := hr.2
  exact one_notMem v (e ▸ add_mem (Ideal.mul_mem_left _ x h) (Ideal.mul_mem_left _ y h'))

variable {L : Type} [Field L] [FFld L] [_root_.Algebra K L]

theorem notMem_range_of_sq {F : K} {ω : L} (hF : ¬ IsSquare F)
    (hω : ω * ω = algebraMap K L F) : ω ∉ Set.range (algebraMap K L) := by
  rintro ⟨x, rfl⟩
  exact hF ⟨x, (algebraMap K L).injective (by rw [map_mul, hω])⟩

theorem map_ev (ψ : L →ₐ[K] Quat a b) (ω : L) (s : K × K) : ψ (ev ω s) = ev (ψ ω) s := by
  rw [ev, ev, map_add, map_smul, AlgHom.commutes]

end Aux

end

end OrbitCount
