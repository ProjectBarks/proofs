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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Quadruples of cycles

For a finite commutative group `G`, `a b : G` and a map `σ : G → G`, the quadruple of `x`
consists of `x`, `σ x`, `b x`, `σ (b x)`. `IsQuadFamily a b σ S` says that the cycles of
`⟨a⟩` through the points of the quadruples of the `x ∈ S` are pairwise distinct.
-/

namespace LayerExclusion.L

open Finset

set_option linter.unusedSectionVars false

variable {G : Type*} [CommGroup G]

/-- The cycles of multiplication by `a`. -/
abbrev Cyc (a : G) := G ⧸ Subgroup.zpowers a

/-- The cycle of `x`. -/
abbrev cyc (a x : G) : Cyc a := (x : G ⧸ Subgroup.zpowers a)

theorem cyc_pow_mul (a x : G) (j : ℕ) : cyc a (a ^ j * x) = cyc a x := by
  rw [cyc, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2
    (pow_mem (Subgroup.mem_zpowers a) j), one_mul]

theorem cyc_mul_self (a x : G) : cyc a (a * x) = cyc a x := by
  simpa only [pow_one] using cyc_pow_mul a x 1

theorem exists_pow_of_cyc_eq [Finite G] {a x y : G} (h : cyc a x = cyc a y) :
    ∃ j : ℕ, y = a ^ j * x := by
  classical
  rw [cyc, cyc, QuotientGroup.eq] at h
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.2 h
  exact ⟨j, by rw [show a ^ j = x⁻¹ * y from hj, mul_comm, mul_inv_cancel_left]⟩

theorem exists_pow_lt_of_cyc_eq [Finite G] {a x y : G} (h : cyc a x = cyc a y) :
    ∃ j < orderOf a, y = a ^ j * x := by
  obtain ⟨j, rfl⟩ := exists_pow_of_cyc_eq h
  exact ⟨j % orderOf a, Nat.mod_lt _ (orderOf_pos a), by rw [pow_mod_orderOf]⟩

theorem cyc_mul_congr {a x y : G} (b : G) (h : cyc a x = cyc a y) :
    cyc a (b * x) = cyc a (b * y) := by
  simp only [cyc, QuotientGroup.mk_mul] at h ⊢; rw [h]

/-- The point of the quadruple of `x` indexed by `p = (apply σ, apply b)`. -/
def quad (b : G) (σ : G → G) (x : G) (p : Bool × Bool) : G :=
  let y := if p.2 then b * x else x
  if p.1 then σ y else y

@[simp] theorem quad_ff (b : G) (σ : G → G) (x : G) : quad b σ x (false, false) = x := rfl
@[simp] theorem quad_ft (b : G) (σ : G → G) (x : G) : quad b σ x (false, true) = b * x := rfl
@[simp] theorem quad_tf (b : G) (σ : G → G) (x : G) : quad b σ x (true, false) = σ x := rfl
@[simp] theorem quad_tt (b : G) (σ : G → G) (x : G) : quad b σ x (true, true) = σ (b * x) :=
  rfl

/-- The cycles through the quadruples of the points of `S` are pairwise distinct. -/
def IsQuadFamily (a b : G) (σ : G → G) (S : Finset G) : Prop :=
  Function.Injective fun p : S × Bool × Bool => cyc a (quad b σ p.1 p.2)

theorem IsQuadFamily.cyc_eq {a b : G} {σ : G → G} {S : Finset G} (h : IsQuadFamily a b σ S)
    {x y : G} (hx : x ∈ S) (hy : y ∈ S) {p q : Bool × Bool}
    (e : cyc a (quad b σ x p) = cyc a (quad b σ y q)) : x = y ∧ p = q := by
  have := @h (⟨x, hx⟩, p) (⟨y, hy⟩, q) e
  simpa using this

end LayerExclusion.L
end
