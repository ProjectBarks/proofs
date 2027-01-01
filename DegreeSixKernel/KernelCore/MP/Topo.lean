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
public import DegreeSixKernel.KernelCore.MP.QM
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The V-topology induced by a finite quotient -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option autoImplicit false
namespace KernelCore.MP

noncomputable section

namespace QM

variable {D H : Type} [DivisionRing D] [Group H] (Q : QM D H)

/-- Small elements do not move the classes of elements away from `0`. -/
def Stable : Prop := ∀ W, Q.Nb W → Q.Nb fun m ↦ ∀ x, ¬ W x → Q.Near x m

variable {Q} {g : D}

theorem Stable.inv (hS : Q.Stable) {P R : D → Prop} (hP : Q.Nb P) (hR : Q.Nb R) :
    Q.Nb fun o ↦ ∀ x, ¬ P x → R (o * x⁻¹) := by
  obtain ⟨A, hA⟩ := hR
  refine (nb_all A (P := fun a o ↦ ∀ x, ¬ P x → Q.Near a (o * x⁻¹)) fun a ha ↦ ?_).mono
    fun o ho x hx ↦ hA _ fun a ha ↦ ho a ha x hx
  have ha0 := A.nz a ha
  refine (hS _ (hP.left a⁻¹)).mono fun o ho x hx ↦ ?_
  have hx0 : x ≠ 0 := by rintro rfl; exact hx hP.zero
  have := Q.near_right (mul_ne_zero ha0 hx0) (inv_ne_zero hx0)
    (ho (a * x) (by rwa [inv_mul_cancel_left₀ ha0]))
  rwa [mul_inv_cancel_right₀ hx0] at this

theorem Nb.and {P R : D → Prop} (h : Q.Nb P) (h' : Q.Nb R) : Q.Nb fun x ↦ P x ∧ R x :=
  Q.flt.and h h'

/-- `R` is a neighbourhood whose sums with itself lie in `P`. -/
abbrev Half (Q : QM D H) (f : D → D → D) (P : D → Prop) : Prop :=
  ∃ R : D → Prop, Q.Nb R ∧ ∀ x y, R x → R y → P (f x y)

theorem half_of {f : D → D → D} {P R R' : D → Prop} (h : Q.Nb R) (h' : Q.Nb R')
    (hf : ∀ x y, R x → R' y → P (f x y)) : Q.Half f P :=
  ⟨_, h.and h', fun x y hx hy ↦ hf x y hx.1 hy.2⟩

theorem Half.all {f : D → D → D} (A : Pts D) {P : D → D → Prop}
    (h : ∀ a ∈ A.A, Q.Half f (P a)) : Q.Half f fun x ↦ ∀ a ∈ A.A, P a x := by
  classical
  obtain ⟨A, hA⟩ := A
  induction A using Finset.induction_on with
  | empty => exact ⟨_, Q.flt.top, by simp⟩
  | insert i s _ ih =>
    obtain ⟨R, hR, h1⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨R', hR', h2⟩ := ih (fun a ha ↦ hA a (Finset.mem_insert_of_mem ha))
      fun a ha ↦ h a (Finset.mem_insert_of_mem ha)
    exact ⟨_, hR.and hR', fun x y hx hy ↦ Finset.forall_mem_insert _ _ _ |>.2
      ⟨h1 x y hx.1 hy.1, h2 x y hx.2 hy.2⟩⟩

theorem Stable.add (hS : Q.Stable) (hg : g ≠ 0) (hg1 : Q.q g ≠ 1) {P : D → Prop}
    (hP : Q.Nb P) : Q.Half (· + ·) P := by
  obtain ⟨A, hA⟩ := hP
  obtain ⟨R, hR, h⟩ := Half.all (Q := Q) (f := (· + ·)) (P := Q.Near) A fun a ha ↦ by
    obtain ⟨W, hW, hW1⟩ := exists_away hg hg1 (A.nz a ha)
    refine half_of (hW1.and (nb_near (A.nz a ha))) (hS W hW) fun x y hx hy ↦ ?_
    have := hy _ hx.1
    show Q.Near a (x + y)
    unfold Near; rw [← sub_sub]
    exact ⟨(sub_ne_zero.1 (sub_sub a x y ▸ sub_ne_zero.2 this.1.symm)).symm, this.2.trans hx.2.2⟩
  exact ⟨R, hR, fun x y hx hy ↦ hA _ (h x y hx hy)⟩

/-- Joint continuity of multiplication at `0`, through the point `1`. -/
theorem Stable.mul (hS : Q.Stable) (hg : g ≠ 0) (hg1 : Q.q g ≠ 1) {P : D → Prop}
    (hP : Q.Nb P) : Q.Half (· * ·) P := by
  obtain ⟨W, hW, hW1⟩ := exists_away hg hg1 (one_ne_zero (α := D))
  obtain ⟨R, hR, h⟩ := hS.add hg hg1 hP
  obtain ⟨R₂, hR₂, h₂⟩ := hS.add hg hg1 hR
  obtain ⟨R₃, hR₃, h₃⟩ := hS.add hg hg1 (hS.inv hW hR₂)
  -- `u t = (1 + t)⁻¹ - 1`
  let u : D → D := fun t ↦ (1 + t)⁻¹ - 1
  have hu : ∀ {V : D → Prop}, Q.Nb V → Q.Nb fun t ↦ V (u t) := fun hV ↦
    (hW1.neg.and (hS.inv hW hV).neg).mono fun t ht ↦ by
      have h1 : ¬ W (1 + t) := by simpa using ht.1
      have h0 : 1 + t ≠ 0 := fun e ↦ h1 (e ▸ hW.zero)
      have : u t = -t * (1 + t)⁻¹ := by
        simp only [u]; rw [eq_mul_inv_iff_mul_eq₀ h0, sub_mul, inv_mul_cancel₀ h0]; noncomm_ring
      rw [this]; exact ht.2 _ h1
  refine half_of (hR₃.and hR₂.neg) ((hu (hR₃.neg.and hW1.neg)).and hR.neg) fun s t hs ht ↦ ?_
  have h1 : ¬ W (1 + t)⁻¹ := by simpa [u] using ht.1.2
  have h2 := h₃ s _ hs.1 ht.1.1 _ h1
  dsimp only at h2
  rw [inv_inv, show s + -u t = 1 + s - (1 + t)⁻¹ by simp only [u]; abel] at h2
  have h0 : 1 + t ≠ 0 := fun e ↦ h1 (by rw [e, inv_zero]; exact hW.zero)
  rw [sub_mul, inv_mul_cancel₀ h0] at h2
  convert h _ _ (h₂ _ _ h2 hs.2) ht.2 using 1
  noncomm_ring

/-- The V-topology induced by `Q`. -/
def Stable.vt [CharZero D] [Finite H] (hS : Q.Stable) (hg : g ≠ 0) (hg1 : Q.q g ≠ 1) : VT D where
  toFlt := Q.flt
  zero := Nb.zero
  nz := Nb.nz
  haus := let ⟨_, he, _, h⟩ := exists_sep hg hg1 (one_ne_zero (α := D))
    (nb_near he).mono fun _ hx e ↦ h (e ▸ hx.2)
  add := hS.add hg hg1
  mul := hS.mul hg hg1
  neg := Nb.neg
  left c := Nb.left c
  right c := Nb.right c
  inv := hS.inv

end QM

end

end KernelCore.MP
end
