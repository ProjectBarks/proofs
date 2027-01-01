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

public import OddDegreeKernel.Inputs
public import OddDegreeKernel.Zeta.Bound
import all OddDegreeKernel.Zeta.Bound

/-! # Lower bound for class number times regulator

The determinant method bounds the mass of primes whose Frobenius element in the Galois closure
fixes no conjugate; the remaining primes give primes of degree one, whose mass forces a large
residue of the Dedekind zeta function. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart

open NumberField

theorem classes : Inputs.Contract.Classes := by
  intro n hn
  obtain ⟨c, hc, h⟩ := Zeta.bound (n := n) (le_trans (by norm_num) hn.2)
  refine ⟨c, 1, hc, fun L _ _ hnL _ => ?_⟩
  have hs := sign_discr L
  rw [IsTotallyReal.nrComplexPlaces_eq_zero L, pow_zero, Int.sign_eq_one_iff_pos] at hs
  have := h L hnL
  have hD : 3 ≤ Zeta.dsc L := by
    have : (3 : ℤ) ≤ |discr L| := abs_discr_gt_two (K := L) (by have := hn.2; omega)
    rw [Zeta.dsc, ← Int.cast_abs]; exact_mod_cast this
  rw [Zeta.dsc, abs_of_pos (by exact_mod_cast hs)] at this hD
  rw [pow_one]
  refine le_trans ?_ this
  exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by linarith)) (by linarith)

end CountPart
