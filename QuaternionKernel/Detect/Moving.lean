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

public import QuaternionKernel.Detect.Adelic
public import QuaternionKernel.Detect.Select
public import QuaternionKernel.Detect.Central
public import QuaternionKernel.Defs.Completion

/-!
# Frobenius classes over the shared definitions
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace QuaternionKernel.Detect

open NumberField

noncomputable section

open Classical

section Arith

variable {k : Type} [Field k] [NumberField k]

theorem manyNonsq : ManyNonsq k := fun b hb =>
  (infinite_not_resSq hb).mono fun v (h : v ∈ {v | Good v b ∧ ¬ ResSq v b}) => ⟨h.1.1, h.1.2, h.2⟩

/-- Every Frobenius class is infinite. -/
theorem frobInfinite : FrobInfinite k := fun F => cls_infinite F.ne_zero F.consistent

/-- If `b` lies in the square class of a unit `p` at `v` and `SqAt v b`, then `p` is a
square modulo `v`. -/
theorem resSq_of_sqAt {v : Place k} {b : k} {p : 𝓞 k} (hp : p ∉ v.asIdeal)
    (hbp : IsSquare (b * p)) (h : SqAt v b) : QuaternionKernel.ResSq v p := by
  obtain ⟨c, -, a, d, ha, hd, he, had⟩ := h
  have hsq : IsSquare ((p * (a * d) : 𝓞 k) : k) := by
    obtain ⟨s, hs⟩ := hbp
    refine ⟨s * c * d, ?_⟩
    push_cast
    linear_combination -(p * d : k) * he + (c * d) ^ 2 * hs
  have had' : a * d ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim ha hd
  have key := chi_mul hp had'
  have h1 : chi v (p * (a * d)) = 1 := ite_eq_left (resSq_of_isSquare hsq)
  have h2 : chi v (a * d) = 1 := ite_eq_left had
  rw [h1, h2, mul_one] at key
  by_contra hn
  have h3 : chi v p = -1 := ite_eq_right hn
  rw [h3] at key
  norm_num at key

end Arith

/-- Every admitted set is infinite and avoids `S` and `Ram`. -/
theorem admits_infinite {Z : Setup} {F : Frob Z.k} {W : Set (Place Z.k)} (h : Z.Admits F W) :
    W.Infinite ∧ ∀ v ∈ W, v ∉ Z.S ∧ ¬ Z.Ram v :=
  ⟨fun hW => frobInfinite F ((h.2.1.union hW).subset fun v hv => by
    by_cases h' : v ∈ W
    exacts [Or.inr h', Or.inl ⟨hv, h'⟩]), h.2.2⟩

end

end QuaternionKernel.Detect
