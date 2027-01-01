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
public import DegreeSixKernel.KernelCore.MP.Topo
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Direct factors of a finite quotient -/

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

/-- `G` is the internal direct product of `X` and `Y`. -/
structure DSplit {H : Type} [Group H] (G X Y : Subgroup H) : Prop where
  leX : X ≤ G
  leY : Y ≤ G
  comm : ∀ x ∈ X, ∀ y ∈ Y, Commute x y
  dec : ∀ g ∈ G, ∃ x ∈ X, ∃ y ∈ Y, g = x * y
  disj : ∀ x ∈ X, x ∈ Y → x = 1

/-- The `Y`-component. -/
def prj {H : Type} [Group H] (X Y : Subgroup H) (g : H) : H :=
  Classical.epsilon fun y ↦ y ∈ Y ∧ g * y⁻¹ ∈ X

namespace DSplit

variable {H : Type} [Group H] {G X Y : Subgroup H} (S : DSplit G X Y)
include S

theorem symm : DSplit G Y X :=
  ⟨S.leY, S.leX, fun y hy x hx ↦ (S.comm x hx y hy).symm, fun g hg ↦
    let ⟨x, hx, y, hy, e⟩ := S.dec g hg; ⟨y, hy, x, hx, e.trans (S.comm x hx y hy)⟩,
    fun x hy hx ↦ S.disj x hx hy⟩

theorem spec {g : H} (hg : g ∈ G) : prj X Y g ∈ Y ∧ g * (prj X Y g)⁻¹ ∈ X :=
  let ⟨_, hx, y, hy, e⟩ := S.dec g hg
  Classical.epsilon_spec (p := fun y ↦ y ∈ Y ∧ g * y⁻¹ ∈ X) ⟨y, hy, by simpa [e] using hx⟩

theorem eq {g y : H} (hy : y ∈ Y) (h : g * y⁻¹ ∈ X) : prj X Y g = y := by
  have hg : g ∈ G := by simpa using mul_mem (S.leX h) (S.leY hy)
  obtain ⟨h1, h2⟩ := S.spec hg
  refine mul_inv_eq_one.1 (S.disj _ ?_ (mul_mem h1 (inv_mem hy)))
  simpa using mul_mem (inv_mem h2) h

theorem eq' {x y : H} (hx : x ∈ X) (hy : y ∈ Y) : prj X Y (x * y) = y :=
  S.eq hy (by simpa using hx)

theorem self {y : H} (hy : y ∈ Y) : prj X Y y = y := S.eq hy (by simp)

theorem one : prj X Y 1 = 1 := S.self (one_mem _)

theorem mul {g h : H} (hg : g ∈ G) (hh : h ∈ G) : prj X Y (g * h) = prj X Y g * prj X Y h := by
  obtain ⟨x, hx, y, hy, rfl⟩ := S.dec g hg
  obtain ⟨x', hx', y', hy', rfl⟩ := S.dec h hh
  rw [S.eq' hx hy, S.eq' hx' hy', show x * y * (x' * y') = x * x' * (y * y') by
    rw [mul_assoc, ← mul_assoc y, ← (S.comm x' hx' y hy).eq]; group]
  exact S.eq' (mul_mem hx hx') (mul_mem hy hy')

theorem mem_of {g : H} (hg : g ∈ G) (h : prj X Y g = 1) : g ∈ X := by
  simpa [h] using (S.spec hg).2

theorem centerless (hc : ∀ g ∈ G, (∀ h ∈ G, Commute g h) → g = 1) {y : H} (hy : y ∈ Y)
    (h : ∀ y' ∈ Y, Commute y y') : y = 1 :=
  hc y (S.leY hy) fun g hg ↦ let ⟨x, hx, y', hy', e⟩ := S.dec g hg
    e ▸ (S.comm x hx y hy).symm.mul_right (h y' hy')

theorem card_lt [Finite H] (hX : X ≠ ⊥) : Nat.card Y < Nat.card G := by
  refine Subgroup.card_lt_of_lt (lt_of_le_of_ne S.leY fun e ↦ hX ?_)
  exact (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ S.disj x hx (e ▸ S.leX hx)

end DSplit

namespace QM

variable {D H : Type} [DivisionRing D] [Group H] {Q : QM D H} {X Y : Subgroup H}

/-- The projection of `Q` to the factor `Y`. -/
def proj (S : DSplit Q.im X Y) : QM D H where
  q x := prj X Y (Q.q x)
  mul hx hy := by rw [Q.mul hx hy, S.mul (Q.mem_im hx) (Q.mem_im hy)]
  neg hx := by rw [Q.neg hx]

theorem im_proj (S : DSplit Q.im X Y) : (proj S).im = Y := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (S.spec (Q.mem_im hx)).1
  · intro hg
    obtain ⟨x, hx, rfl⟩ := S.leY hg
    exact ⟨x, hx, S.self hg⟩

theorem centerless_proj (S : DSplit Q.im X Y) (hc : Q.Centerless) : (proj S).Centerless := by
  unfold Centerless; rw [im_proj]; exact fun _ hy h ↦ S.centerless hc hy h

theorem ker_of_proj (S : DSplit Q.im X Y) {x : D} (h : (proj S).ker x)
    (h' : (proj S.symm).ker x) : Q.ker x :=
  ⟨h.1, S.disj _ (S.mem_of (Q.mem_im h.1) h.2) (S.symm.mem_of (Q.mem_im h.1) h'.2)⟩

end QM

end

end KernelCore.MP
end
