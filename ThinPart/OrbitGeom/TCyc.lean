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

public import ThinPart.OrbitGeom.TIdx

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

variable {D : Type} [AddCommGroup D]

theorem idx_sup_of_le' {T S U : AddSubgroup D} (h : U ≤ T) : T.relIndex (S ⊔ U) = T.relIndex S := by
  rw [← relIndex_sup_right (S ⊔ U) T, sup_assoc, sup_eq_right.2 h, relIndex_sup_right]

/-- `[f S : f T] [S ∩ f⁻¹ T : T] = [S : T]`. -/
theorem idx_map_mul (f : D →+ D) {T S : AddSubgroup D} (h : T ≤ T.comap f) :
    T.relIndex (S.map f) * T.relIndex (S ⊓ T.comap f) = T.relIndex S := by
  rw [← relIndex_comap, mul_comm, inf_comm S, relIndex_inf_mul_relIndex,
    inf_eq_left.2 h]
/-- A cyclic action of order `p` on `A`, cohomologically trivial, with a stable subgroup `C`
of finite index. -/
structure Cyc (s n : D →+ D) (A C : AddSubgroup D) : Prop where
  le : C ≤ A
  fin : C.relIndex A ≠ 0
  sA : ∀ x ∈ A, s x ∈ A
  sC : ∀ x ∈ C, s x ∈ C
  nA : ∀ x ∈ A, n x ∈ A
  nC : ∀ x ∈ C, n x ∈ C
  sn : ∀ x ∈ A, s (n x) = n x
  ns : ∀ x ∈ A, n (s x) = n x
  h0 : ∀ x ∈ A, s x = x → ∃ y ∈ A, n y = x
  h1 : ∀ x ∈ A, n x = 0 → ∃ y ∈ A, s y - y = x

/-- `s - 1`. -/
def dif (s : D →+ D) : D →+ D := s - AddMonoidHom.id D

theorem dif_app (s : D →+ D) (x : D) : dif s x = s x - x := rfl

/-- Fixed points of `s`. -/
def fx (s : D →+ D) : AddSubgroup D := (dif s).ker

theorem mem_fx {s : D →+ D} {x : D} : x ∈ fx s ↔ s x = x := sub_eq_zero

namespace Cyc
variable {s n : D →+ D} {A C : AddSubgroup D} (H : Cyc s n A C)
include H

theorem dA : A.map (dif s) ≤ A := by rintro _ ⟨x, hx, rfl⟩; exact sub_mem (H.sA x hx) hx
theorem dC : C.map (dif s) ≤ C := by rintro _ ⟨x, hx, rfl⟩; exact sub_mem (H.sC x hx) hx
theorem mA : A.map n ≤ A := map_le_iff_le_comap.2 H.nA
theorem mC : C.map n ≤ C := map_le_iff_le_comap.2 H.nC

/-- **Herbrand equality** for the finite module `A / C`. -/
theorem herbrand : (A.map n ⊔ C).relIndex (A ⊓ C.comap (dif s)) =
    (A.map (dif s) ⊔ C).relIndex (A ⊓ C.comap n) := by
  have e1 := idx_map_mul (S := A) (dif s) (map_le_iff_le_comap.1 H.dC)
  have e2 := idx_map_mul (S := A) n H.nC
  have l1 : A.map n ⊔ C ≤ A ⊓ C.comap (dif s) := sup_le (le_inf H.mA (by
    rintro _ ⟨x, hx, rfl⟩; rw [mem_comap, dif_app, H.sn x hx, sub_self]
    exact zero_mem _)) (le_inf H.le (map_le_iff_le_comap.1 H.dC))
  have l2 : A.map (dif s) ⊔ C ≤ A ⊓ C.comap n := sup_le (le_inf H.dA (by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_comap, dif_app, map_sub, H.ns x hx, sub_self]
    exact zero_mem _)) (le_inf H.le H.nC)
  rw [← relIndex_mul_relIndex _ _ _ le_sup_right l1, relIndex_sup_right] at e1
  rw [← relIndex_mul_relIndex _ _ _ le_sup_right l2, relIndex_sup_right] at e2
  have key : C.relIndex (A.map (dif s)) * (C.relIndex (A.map n) *
      (A.map n ⊔ C).relIndex (A ⊓ C.comap (dif s))) = C.relIndex (A.map n) *
      (C.relIndex (A.map (dif s)) * (A.map (dif s) ⊔ C).relIndex (A ⊓ C.comap n)) :=
    e1.trans e2.symm
  rw [mul_left_comm] at key
  exact mul_left_cancel₀ (left_ne_zero_of_mul (e1.symm ▸ H.fin))
    (mul_left_cancel₀ (left_ne_zero_of_mul (e2.symm ▸ H.fin)) key)

/-- `[C^s : n C] = [X : n A + C]`. -/
theorem tate_eq : (C.map n).relIndex (C ⊓ fx s) = (A.map n ⊔ C).relIndex (A ⊓ C.comap (dif s)) := by
  rw [H.herbrand]
  have e : (A ⊓ C.comap n).map n = C ⊓ fx s := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨hy.2, mem_fx.2 (H.sn y hy.1)⟩
    · obtain ⟨y, hy, rfl⟩ := H.h0 x (H.le hx.1) (mem_fx.1 hx.2); exact ⟨y, ⟨hy, hx.1⟩, rfl⟩
  have e' : (A.map (dif s) ⊔ C).map n = C.map n := by
    rw [AddSubgroup.map_sup, map_map, sup_eq_right]
    rintro _ ⟨x, hx, rfl⟩
    change n (s x - x) ∈ _
    rw [map_sub, H.ns x hx, sub_self]; exact zero_mem _
  rw [← e, ← e', ← relIndex_comap, ← inf_relIndex_right, ← inf_relIndex_right (A.map (dif s) ⊔ C)]
  congr 1
  ext x
  simp only [mem_inf]
  refine ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨mem_map_of_mem n hx.1, hx.2⟩⟩
  obtain ⟨c, hc, h⟩ : n x ∈ C.map n := e' ▸ hx.1
  obtain ⟨y, hy, h⟩ := H.h1 (x - c) (sub_mem hx.2.1 (H.le hc)) (by rw [map_sub, h, sub_self])
  exact mem_sup.2 ⟨_, ⟨y, hy, h⟩, c, hc, sub_add_cancel _ _⟩

/-- The cyclic step. -/
theorem tate_le {a b : ℕ} (ha : IdxLe ((A ⊓ fx s) ⊔ C) (A ⊓ C.comap (dif s)) a)
    (hb : IdxLe (A.map n ⊔ C) (A ⊓ fx s) b) : IdxLe (C.map n) (C ⊓ fx s) (a * b) := by
  have hb' : IdxLe (A.map n ⊔ C) ((A ⊓ fx s) ⊔ C) b := by
    rw [IdxLe, idx_sup_of_le' le_sup_right]; exact hb
  rw [IdxLe, H.tate_eq, mul_comm]; exact hb'.trans ha

end Cyc

end

end OrbitGeom.Tor
