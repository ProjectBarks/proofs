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

public import FunctionFieldKernel.Defs.Setting

/-! Helpers for `2 ≠ 0`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace KernelCore

/-- `2 ≠ 0` passes along a ring homomorphism between fields. -/
theorem neZero_two_map {K L : Type} [Field K] [Field L] [h : NeZero (2 : K)] (f : K →+* L) :
    NeZero (2 : L) := ⟨by rw [← map_ofNat f 2]; exact (map_ne_zero f).2 h.out⟩

theorem four_ne_zero' {K : Type} [Field K] [NeZero (2 : K)] : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)

theorem two_ne' {K : Type} [Field K] [NeZero (2 : K)] : (2 : K) ≠ 0 := NeZero.ne 2

theorem eq_zero_of_add_self {K : Type} [Field K] [NeZero (2 : K)] {x : K} (h : x + x = 0) :
    x = 0 := by
  rw [← two_mul] at h; exact (mul_eq_zero.1 h).resolve_left two_ne'

theorem two_unit_OInt {k : Type} [Field k] [FFld k] : IsUnit (2 : OInt k) := by
  rw [← map_ofNat (algebraMap (Polynomial (Fq k)) (OInt k)) 2, ← map_ofNat (Polynomial.C (R := Fq k)) 2]
  exact ((IsUnit.mk0 _ (Ring.two_ne_zero (FFld.odd (k := k)))).map _).map _

open scoped Classical in
/-- The class group of `OInt k` is finite. -/
noncomputable instance OInt.fintypeClassGroup {k : Type} [Field k] [FFld k] :
    Fintype (ClassGroup (OInt k)) :=
  letI := Fintype.ofFinite (Fq k)
  ClassGroup.fintypeOfAdmissibleOfFinite (S := OInt k) (RatFunc (Fq k)) k
    (Polynomial.cardPowDegreeIsAdmissible :
      AbsoluteValue.IsAdmissible (Polynomial.cardPowDegree : AbsoluteValue (Polynomial (Fq k)) ℤ))

end KernelCore
