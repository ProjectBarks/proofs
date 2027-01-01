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
public import DegreeSixKernel.KernelCore.MP.VT
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Finite quotients of the multiplicative group of a division ring -/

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

/-- A homomorphism `Dˣ → H` killing `-1`, extended arbitrarily to `0`. -/
structure QM (D H : Type) [DivisionRing D] [Group H] where
  q : D → H
  mul : ∀ {x y : D}, x ≠ 0 → y ≠ 0 → q (x * y) = q x * q y
  neg : ∀ {x : D}, x ≠ 0 → q (-x) = q x

namespace QM

variable {D H : Type} [DivisionRing D] [Group H] (Q : QM D H)

theorem one : Q.q 1 = 1 := by
  have := Q.mul (one_ne_zero (α := D)) one_ne_zero
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem inv {x : D} (hx : x ≠ 0) : Q.q x⁻¹ = (Q.q x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Q.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, Q.one])

theorem sub_comm {x y : D} (h : x ≠ y) : Q.q (x - y) = Q.q (y - x) := by
  rw [← Q.neg (sub_ne_zero.2 h), neg_sub]

/-- The image. -/
def im : Subgroup H where
  carrier := {g | ∃ x, x ≠ 0 ∧ Q.q x = g}
  one_mem' := ⟨1, one_ne_zero, Q.one⟩
  mul_mem' := fun ⟨x, hx, e⟩ ⟨y, hy, e'⟩ ↦ ⟨x * y, mul_ne_zero hx hy, by rw [Q.mul hx hy, e, e']⟩
  inv_mem' := fun ⟨x, hx, e⟩ ↦ ⟨x⁻¹, inv_ne_zero hx, by rw [Q.inv hx, e]⟩

theorem mem_im {x : D} (hx : x ≠ 0) : Q.q x ∈ Q.im := ⟨x, hx, rfl⟩

/-- The kernel. -/
def ker (x : D) : Prop := x ≠ 0 ∧ Q.q x = 1

/-- The image has trivial centre. -/
def Centerless : Prop := ∀ g ∈ Q.im, (∀ h ∈ Q.im, Commute g h) → g = 1

/-- `x` does not move the class of `a`. -/
def Near (a x : D) : Prop := x ≠ a ∧ Q.q (a - x) = Q.q a

theorem near_zero {a : D} (ha : a ≠ 0) : Q.Near a 0 := ⟨ha.symm, by rw [sub_zero]⟩

theorem near_neg {a x : D} (ha : a ≠ 0) (h : Q.Near a x) : Q.Near (-a) (-x) :=
  ⟨neg_injective.ne h.1, by
    rw [neg_sub_neg, Q.sub_comm h.1, Q.neg ha, h.2]⟩

theorem near_left {a x c : D} (ha : a ≠ 0) (hc : c ≠ 0) (h : Q.Near a x) :
    Q.Near (c * a) (c * x) :=
  ⟨fun e ↦ h.1 (mul_left_cancel₀ hc e), by
    rw [← mul_sub, Q.mul hc (sub_ne_zero.2 h.1.symm), Q.mul hc ha, h.2]⟩

theorem near_right {a x c : D} (ha : a ≠ 0) (hc : c ≠ 0) (h : Q.Near a x) :
    Q.Near (a * c) (x * c) :=
  ⟨fun e ↦ h.1 (mul_right_cancel₀ hc e), by
    rw [← sub_mul, Q.mul (sub_ne_zero.2 h.1.symm) hc, Q.mul ha hc, h.2]⟩

/-- A finite set of nonzero elements. -/
structure Pts (D : Type) [Zero D] where
  A : Finset D
  nz : ∀ a ∈ A, a ≠ 0

/-- The basic neighbourhood attached to `A`. -/
def UA (A : Pts D) (x : D) : Prop := ∀ a ∈ A.A, Q.Near a x

/-- Neighbourhoods of `0`. -/
def Nb (P : D → Prop) : Prop := ∃ A : Pts D, ∀ x, Q.UA A x → P x

variable {Q}

theorem ua_zero (A : Pts D) : Q.UA A 0 := fun a ha ↦ Q.near_zero (A.nz a ha)

theorem nb_ua (A : Pts D) : Q.Nb (Q.UA A) := ⟨A, fun _ ↦ id⟩

theorem nb_near {a : D} (ha : a ≠ 0) : Q.Nb (Q.Near a) :=
  ⟨⟨{a}, by simpa using ha⟩, fun _ h ↦ h a (Finset.mem_singleton_self a)⟩

theorem Nb.mono {P R : D → Prop} (h : Q.Nb P) (h' : ∀ x, P x → R x) : Q.Nb R :=
  let ⟨A, hA⟩ := h; ⟨A, fun x hx ↦ h' x (hA x hx)⟩

theorem Nb.zero {P : D → Prop} (h : Q.Nb P) : P 0 := let ⟨A, hA⟩ := h; hA 0 (ua_zero A)

open Classical in
def Pts.union (A B : Pts D) : Pts D :=
  ⟨A.A ∪ B.A, fun a ha ↦ (Finset.mem_union.1 ha).elim (A.nz a) (B.nz a)⟩

theorem Pts.mem_union {A B : Pts D} {a : D} : a ∈ (A.union B).A ↔ a ∈ A.A ∨ a ∈ B.A := by
  classical
  exact Finset.mem_union

open Classical in
def Pts.image (A : Pts D) (f : D → D) (hf : ∀ a, a ≠ 0 → f a ≠ 0) : Pts D :=
  ⟨A.A.image f, fun _ h ↦ let ⟨a, ha, e⟩ := Finset.mem_image.1 h; e ▸ hf a (A.nz a ha)⟩

theorem Pts.mem_image {A : Pts D} {f : D → D} {hf} {a : D} (ha : a ∈ A.A) :
    f a ∈ (A.image f hf).A := by
  classical
  exact Finset.mem_image_of_mem f ha

def flt (Q : QM D H) : Flt D where
  N := Q.Nb
  mono := Nb.mono
  and := fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ ⟨A.union B, fun x hx ↦
    ⟨hA x fun a ha ↦ hx a (Pts.mem_union.2 (.inl ha)),
      hB x fun a ha ↦ hx a (Pts.mem_union.2 (.inr ha))⟩⟩
  top := ⟨⟨∅, by simp⟩, fun _ _ ↦ trivial⟩

theorem nb_all (A : Pts D) {P : D → D → Prop} (h : ∀ a ∈ A.A, Q.Nb (P a)) :
    Q.Nb fun x ↦ ∀ a ∈ A.A, P a x := Q.flt.all A.A h

theorem Nb.neg {P : D → Prop} (h : Q.Nb P) : Q.Nb fun x ↦ P (-x) :=
  let ⟨A, hA⟩ := h
  ⟨A.image (- ·) fun _ ↦ neg_ne_zero.2, fun x hx ↦ hA _ fun a ha ↦ by
    simpa using Q.near_neg (neg_ne_zero.2 (A.nz a ha)) (hx _ (Pts.mem_image ha))⟩

theorem Nb.left {P : D → Prop} (c : D) (h : Q.Nb P) : Q.Nb fun x ↦ P (c * x) := by
  by_cases hc : c = 0
  · subst hc; exact Q.flt.mono Q.flt.top fun _ _ ↦ by simpa using h.zero
  obtain ⟨A, hA⟩ := h
  refine ⟨A.image (c⁻¹ * ·) fun _ ↦ mul_ne_zero (inv_ne_zero hc), fun x hx ↦ hA _ fun a ha ↦ ?_⟩
  simpa [hc] using Q.near_left (mul_ne_zero (inv_ne_zero hc) (A.nz a ha)) hc
    (hx _ (Pts.mem_image ha))

theorem Nb.right {P : D → Prop} (c : D) (h : Q.Nb P) : Q.Nb fun x ↦ P (x * c) := by
  by_cases hc : c = 0
  · subst hc; exact Q.flt.mono Q.flt.top fun _ _ ↦ by simpa using h.zero
  obtain ⟨A, hA⟩ := h
  refine ⟨A.image (· * c⁻¹) fun _ h ↦ mul_ne_zero h (inv_ne_zero hc), fun x hx ↦ hA _ fun a ha ↦ ?_⟩
  simpa [hc] using Q.near_right (mul_ne_zero (A.nz a ha) (inv_ne_zero hc)) hc
    (hx _ (Pts.mem_image ha))

/-- Turnwald's theorem. -/
theorem exists_ua_ne [CharZero D] [Finite H] (A : Pts D) : ∃ x, Q.UA A x ∧ x ≠ 0 := by
  classical
  obtain ⟨n, hn, b, c, h⟩ := Combinatorics.exists_mono_homothetic_copy
    (insert 0 (A.A.image (·⁻¹))) fun x : D ↦ if x = 0 then none else some (Q.q x)
  have h0 := h 0 (Finset.mem_insert_self _ _)
  simp only [smul_zero, zero_add] at h0
  have key : ∀ a ∈ A.A, b ≠ 0 ∧ n • a⁻¹ + b ≠ 0 ∧ Q.q (n • a⁻¹ + b) = Q.q b := by
    intro a ha
    have h1 := (h a⁻¹ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))).trans h0.symm
    have ha' := inv_ne_zero (A.nz a ha)
    have hn' : (n : D) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    by_cases hb : b = 0
    · subst hb; simp [ha', hn.ne'] at h1
    by_cases hx : n • a⁻¹ + b = 0
    · simp only [hx, hb, if_true, if_false] at h1; cases h1
    simp only [hx, hb, if_false, Option.some.injEq] at h1
    exact ⟨hb, hx, h1⟩
  by_cases hA : A.A = ∅
  · exact ⟨1, fun a ha ↦ by simp [hA] at ha, one_ne_zero⟩
  obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.2 hA
  have hb := (key a₀ ha₀).1
  have hn' : (n : D) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨-((n : D) * b⁻¹), fun a ha ↦ ?_, neg_ne_zero.2 (mul_ne_zero hn' (inv_ne_zero hb))⟩
  obtain ⟨-, hx, e⟩ := key a ha
  have ha0 := A.nz a ha
  rw [nsmul_eq_mul] at hx e
  have eq : a - -((n : D) * b⁻¹) = a * ((n : D) * a⁻¹ + b) * b⁻¹ := by
    rw [mul_add, ← mul_assoc, ← Nat.cast_comm, mul_assoc (n : D), mul_inv_cancel₀ ha0, mul_one,
      add_mul, mul_inv_cancel_right₀ hb, sub_neg_eq_add, add_comm]
  have hne : a * ((n : D) * a⁻¹ + b) * b⁻¹ ≠ 0 := by simp [ha0, hx, hb]
  rw [← eq] at hne
  refine ⟨(sub_ne_zero.1 hne).symm, ?_⟩
  rw [eq, Q.mul (mul_ne_zero ha0 hx) (inv_ne_zero hb), Q.mul ha0 hx, e, Q.inv hb,
    mul_inv_cancel_right]

theorem Nb.nz [CharZero D] [Finite H] {P : D → Prop} (h : Q.Nb P) : ∃ x, P x ∧ x ≠ 0 :=
  let ⟨A, hA⟩ := h; let ⟨x, hx, hx0⟩ := exists_ua_ne A; ⟨x, hA x hx, hx0⟩

/-- Separation of a nonzero point from `0`. -/
theorem exists_sep {g a : D} (hg : g ≠ 0) (hg1 : Q.q g ≠ 1) (ha : a ≠ 0) :
    ∃ e, e ≠ 0 ∧ e ≠ a ∧ Q.q (e - a) ≠ Q.q e := by
  have h1 : (1 : D) - g ≠ 0 := sub_ne_zero.2 fun e ↦ hg1 (by rw [← e, Q.one])
  have he : a * (1 - g)⁻¹ ≠ 0 := mul_ne_zero ha (inv_ne_zero h1)
  have eq : a * (1 - g)⁻¹ - a = a * (1 - g)⁻¹ * g := by
    have h2 : a * (1 - g)⁻¹ * (1 - g) = a := inv_mul_cancel_right₀ h1 a
    rw [mul_sub, mul_one] at h2
    exact sub_eq_of_eq_add' (sub_eq_iff_eq_add.1 h2)
  refine ⟨_, he, sub_ne_zero.1 (eq ▸ mul_ne_zero he hg), fun h ↦ hg1 ?_⟩
  rw [eq, Q.mul he hg] at h
  exact mul_eq_left.1 h

/-- Points near `a` stay outside a neighbourhood of `0`. -/
theorem exists_away {g a : D} (hg : g ≠ 0) (hg1 : Q.q g ≠ 1) (ha : a ≠ 0) :
    ∃ W : D → Prop, Q.Nb W ∧ Q.Nb fun s ↦ ¬ W (a - s) := by
  obtain ⟨e, he, hea, h⟩ := exists_sep hg hg1 ha
  refine ⟨_, nb_near he, (nb_near (sub_ne_zero.2 hea.symm)).mono fun s hs h' ↦ h ?_⟩
  rw [Q.sub_comm hea, ← h'.2, show e - (a - s) = -(a - e - s) by abel,
    Q.neg (sub_ne_zero.2 hs.1.symm), hs.2]

end QM

end

end KernelCore.MP
end
