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

public import QuaternionKernel.Abelian.Window
public import QuaternionKernel.Local.Structure

/-!
# The local data for `SL₂` over a local field
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QuaternionKernel.Abelian

open QuaternionKernel.Local (LField Sm vl rc)

noncomputable section

variable {F : Type} [Field F] [LField F]

theorem sm_mul_inv_pow (n : ℕ) (x : F) : Sm 0 (x * (Local.π F ^ n)⁻¹) ↔ Sm n x := by
  rw [← zpow_natCast, ← _root_.zpow_neg, ← Local.sm_π_zpow_mul_iff (k := n) (l := -(n : ℤ)),
    add_neg_cancel]

theorem sm_mul_inv (x : F) : Sm 0 (x * (Local.π F)⁻¹) ↔ Sm 1 x := by
  simpa using sm_mul_inv_pow 1 x

variable (F) in
/-- The integers of `F`. -/
def ints : Subring F where
  carrier := {x | Sm 0 x}
  mul_mem' hx hy := Sm.mul' hx hy le_rfl
  one_mem' := Sm.one
  add_mem' := Sm.add
  zero_mem' := Sm.zero 0
  neg_mem' := Sm.neg

theorem mem_ints {x : F} : x ∈ ints F ↔ Sm 0 x := Iff.rfl

open Classical in
variable (F) in
/-- The valuation data of a local field of odd residue characteristic. -/
def valOf (h2 : rc F ≠ 2) : Val F where
  O := ints F
  τ := Local.π F
  p := rc F
  τ_mem := by rw [mem_ints]; simpa using (Sm.self (F := F) 1).mono zero_le_one
  τ_ne := Local.π_ne_zero
  inv_τ := by rw [mem_ints, ← one_mul (Local.π F)⁻¹, sm_mul_inv]; exact Local.not_sm_one_one
  inv_mem x _ hx := Local.sm_inv (by rwa [mem_ints, sm_mul_inv] at hx)
  p_mem := (sm_mul_inv _).2 Local.sm_rc
  p_pos := (Fact.out : (rc F).Prime).pos
  two_inv := Local.sm_of_unit (Local.unit_inv (Local.unit_two h2))
  two_ne := two_ne_zero
  denom x := ⟨(-Local.ord x).toNat, by
    have := (Sm.self (F := F) ((-Local.ord x).toNat : ℤ)).mul' (Local.sm_ord x) (m := 0)
      (by omega)
    rwa [zpow_natCast] at this⟩
  cov := Finset.univ.image (Local.lift (F := F))
  cov_mem r hr := by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hr
    exact Local.sm_lift s
  cov_spec x hx := ⟨Local.lift (Local.red x), Finset.mem_image_of_mem _ (Finset.mem_univ _),
    (sm_mul_inv _).2 ((Local.red_eq_iff hx (Local.sm_lift _)).1 (Local.red_lift _).symm)⟩

variable {h2 : rc F ≠ 2}

theorem D_valOf {n : ℕ} {x : F} : (valOf F h2).D n x ↔ Sm n x := sm_mul_inv_pow n x

theorem U_valOf {x : F} : (valOf F h2).U x ↔ vl x = 1 := by
  rw [Val.U_iff, D_valOf]
  exact ⟨fun h => Local.vl_eq_one_of h.1 (by simpa using h.2),
    fun h => ⟨Local.sm_of_unit h, by simpa using Local.not_sm_of_unit h⟩⟩

open Classical in
/-- `diag(u, u⁻¹)` as a total function. -/
def dgOf (u : F) : Local.G F := if h : u = 0 then 1 else Local.dg (Units.mk0 u h)

theorem dgOf_eq (u : Fˣ) : dgOf (u : F) = Local.dg u := by
  rw [dgOf, dite_eq_right u.ne_zero, Units.mk0_val]

theorem dg_mul_un (u : Fˣ) (x : F) :
    Local.dg u * Local.un x = Local.un ((u : F) ^ 2 * x) * Local.dg u := by
  rw [← Local.dg_mul_un_mul_inv, inv_mul_cancel_right]

variable (F) in
/-- The local data of `SL₂(F)`. -/
def locOf (h2 : rc F ≠ 2) : Loc F (Local.G F) where
  val := valOf F h2
  C := Local.cong F
  anti _ _ h := Local.cong_anti h
  conj _ _ hk _ hg := Local.conj_mem_cong hk hg
  un := Local.un
  un_add := Local.un_add
  un_mem _ _ hx := Local.un_mem_cong.2 (D_valOf.1 hx)
  gen N _ h := Local.eq_top_of_normal_of_un N (h 1)
  dg := dgOf
  dg_mem u hu := by
    rw [show u = (Units.mk0 u hu.ne : F) from rfl, dgOf_eq]
    exact Local.dg_mem_K (U_valOf.1 hu)
  dg_un u hu x := by
    rw [show u = (Units.mk0 u hu.ne : F) from rfl, dgOf_eq]
    exact dg_mul_un _ x
  b := Local.b
  b_un x := dg_mul_un _ x
  inter _ e _ _ hg := Local.bconj_mem_cong e hg

theorem shallow_of {k : Local.G F} (hk : k ∈ Local.K F) {u : Fˣ} (hu : vl (u : F) = 1)
    (hu1 : ¬ Sm 1 ((u : F) ^ 2 - 1)) : (locOf F h2).Shallow (k * Local.dg u * k⁻¹) :=
  ⟨k, hk, u, (U_valOf (h2 := h2)).2 hu, fun h => hu1 (by simpa using (D_valOf (h2 := h2)).1 h), by
    change _ = k * dgOf (u : F) * k⁻¹
    rw [dgOf_eq]⟩

end

end QuaternionKernel.Abelian
