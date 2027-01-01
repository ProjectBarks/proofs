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
public import DegreeSixKernel.KernelCore.MP.RatV
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Neighbourhoods of zero in a V-topology -/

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

/-- A filter, given by the properties holding near `0`. -/
structure Flt (D : Type) where
  N : (D → Prop) → Prop
  mono : ∀ {P Q : D → Prop}, N P → (∀ x, P x → Q x) → N Q
  and : ∀ {P Q : D → Prop}, N P → N Q → N fun x ↦ P x ∧ Q x
  top : N fun _ ↦ True

/-- The neighbourhoods of `0` in a nondiscrete Hausdorff ring topology of type V. -/
structure VT (D : Type) [DivisionRing D] extends Flt D where
  zero : ∀ {P : D → Prop}, N P → P 0
  nz : ∀ {P : D → Prop}, N P → ∃ x, P x ∧ x ≠ 0
  haus : N fun x ↦ x ≠ 1
  add : ∀ {P : D → Prop}, N P → ∃ Q : D → Prop, N Q ∧ ∀ x y, Q x → Q y → P (x + y)
  mul : ∀ {P : D → Prop}, N P → ∃ Q : D → Prop, N Q ∧ ∀ x y, Q x → Q y → P (x * y)
  neg : ∀ {P : D → Prop}, N P → N fun x ↦ P (-x)
  left : ∀ (c : D) {P : D → Prop}, N P → N fun x ↦ P (c * x)
  right : ∀ (c : D) {P : D → Prop}, N P → N fun x ↦ P (x * c)
  inv : ∀ {P Q : D → Prop}, N P → N Q → N fun o ↦ ∀ x, ¬ P x → Q (o * x⁻¹)

theorem Flt.all {D ι : Type} (T : Flt D) (s : Finset ι) {P : ι → D → Prop}
    (h : ∀ i ∈ s, T.N (P i)) : T.N fun x ↦ ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact T.mono T.top (by simp)
  | insert i s _ ih =>
    exact T.mono (T.and (h i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))) (by simp)

namespace VT

variable {D : Type} [DivisionRing D] (T : VT D)

/-- `f` is continuous at `0` and `f 0 = 0`. -/
def Ct (f : D → D) : Prop := ∀ P, T.N P → T.N fun x ↦ P (f x)

theorem ct_sum {ι : Type} (s : Finset ι) {f : ι → D → D} (hf : ∀ i, T.Ct (f i)) :
    T.Ct fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun P hP ↦ T.mono T.top fun _ _ ↦ by simpa using T.zero hP
  | insert i s hi ih =>
    intro P hP
    obtain ⟨Q, hQ, h⟩ := T.add hP
    exact T.mono (T.and (hf i Q hQ) (ih Q hQ)) fun x hx ↦ by
      simpa [Finset.sum_insert hi] using h _ _ hx.1 hx.2

theorem ct_lr (a b : D) : T.Ct fun x ↦ a * x * b := fun _ h ↦ T.left a (T.right b h)

/-- Products of two elements away from `0` stay away from `0`. -/
theorem mul_away {P : D → Prop} (hP : T.N P) : T.N fun o ↦ ∀ x y, o = x * y → P x ∨ P y :=
  T.mono (T.inv hP hP) fun o ho x y e ↦ by
    by_cases hy : P y
    · exact .inr hy
    have hy0 : y ≠ 0 := by rintro rfl; exact hy (T.zero hP)
    left; have := ho y hy; rwa [e, mul_inv_cancel_right₀ hy0] at this

/-- Restriction to a subfield. -/
def comap {K : Type} [DivisionRing K] (i : K →+* D)
    (hnz : ∀ {P : D → Prop}, T.N P → ∃ x : K, P (i x) ∧ x ≠ 0) : VT K where
  N P := ∃ Q, T.N Q ∧ ∀ x, Q (i x) → P x
  mono := fun ⟨Q, hQ, h⟩ h' ↦ ⟨Q, hQ, fun x hx ↦ h' x (h x hx)⟩
  and := fun ⟨_, hQ, h⟩ ⟨_, hR, h'⟩ ↦ ⟨_, T.and hQ hR, fun x hx ↦ ⟨h x hx.1, h' x hx.2⟩⟩
  top := ⟨_, T.top, fun _ _ ↦ trivial⟩
  zero := fun ⟨_, hQ, h⟩ ↦ h 0 (by rw [map_zero]; exact T.zero hQ)
  nz := fun ⟨_, hQ, h⟩ ↦ let ⟨x, hx, hx0⟩ := hnz hQ; ⟨x, h x hx, hx0⟩
  haus := ⟨_, T.haus, fun x h h1 ↦ h (by rw [h1, map_one])⟩
  add := fun ⟨_, hQ, h⟩ ↦ let ⟨R, hR, h'⟩ := T.add hQ
    ⟨fun x ↦ R (i x), ⟨R, hR, fun _ ↦ id⟩, fun x y hx hy ↦ h _ (by
      rw [map_add]; exact h' _ _ hx hy)⟩
  mul := fun ⟨_, hQ, h⟩ ↦ let ⟨R, hR, h'⟩ := T.mul hQ
    ⟨fun x ↦ R (i x), ⟨R, hR, fun _ ↦ id⟩, fun x y hx hy ↦ h _ (by
      rw [map_mul]; exact h' _ _ hx hy)⟩
  neg := fun {_} ⟨_, hQ, h⟩ ↦ ⟨_, T.neg hQ, fun x hx ↦ h _ (by rwa [map_neg])⟩
  left c := fun {_} ⟨_, hQ, h⟩ ↦ ⟨_, T.left (i c) hQ, fun x hx ↦ h _ (by rwa [map_mul])⟩
  right c := fun {_} ⟨_, hQ, h⟩ ↦ ⟨_, T.right (i c) hQ, fun x hx ↦ h _ (by rwa [map_mul])⟩
  inv := fun ⟨Q, hQ, h⟩ ⟨_, hR, h'⟩ ↦ ⟨_, T.inv hQ hR, fun o ho x hx ↦ h' _ (by
    rw [map_mul, map_inv₀]; exact ho _ fun h'' ↦ hx (h x h''))⟩

end VT

/-! ### On `ℚ` -/

/-- A bounded multiplicative neighbourhood. -/
theorem exists_monoid (T : VT ℚ) : ∃ M : Submonoid ℚ, T.N (· ∈ M) ∧
    ((∃ p : ℕ, p.Prime ∧ ∀ y ∈ M, ¬ p ∣ y.den) ∨ ∃ C : ℚ, ∀ y ∈ M, |y| ≤ C) := by
  obtain ⟨V, hV, hVV⟩ := T.mul T.haus
  let V' : ℚ → Prop := fun x ↦ V x ∧ V (-x)
  have hV' : T.N V' := T.and hV (T.neg hV)
  have bd : ∀ {W : ℚ → Prop}, T.N W → T.N fun o ↦ ∀ v, V' v → W (o * v) :=
    fun hW ↦ T.mono (T.inv hV' hW) fun o ho v hv ↦ by
      by_cases hv0 : v = 0
      · subst hv0; simpa using T.zero hW
      simpa using ho v⁻¹ fun h ↦ hVV _ _ hv.1 h.1 (mul_inv_cancel₀ hv0)
  let M : Submonoid ℚ :=
    { carrier := {m | ∀ v, V' v → V' (m * v)}
      one_mem' := fun v hv ↦ by simpa using hv
      mul_mem' := fun ha hb v hv ↦ by rw [mul_assoc]; exact ha _ (hb v hv) }
  have hM : T.N (· ∈ M) := bd hV'
  obtain ⟨v₀, hv₀, hv00⟩ := T.nz hV'
  have bdM : ∀ {W : ℚ → Prop}, T.N W → T.N fun o ↦ ∀ m ∈ M, W (o * m) :=
    fun {W} hW ↦ T.mono (bd (W := fun x ↦ W (v₀⁻¹ * x)) (T.left _ hW))
      fun o ho m hm ↦ by
        convert ho _ (hm v₀ hv₀) using 1; field_simp
  obtain ⟨W, hW, hWW⟩ := T.add hM
  obtain ⟨d, ⟨⟨hd, hd1⟩, hd2⟩, hd0⟩ := T.nz (T.and (T.and hM (bdM hW)) (T.inv hM hM))
  obtain ⟨s, ⟨hs, hs1⟩, hs0⟩ := T.nz (T.and hM (bdM T.haus))
  refine ⟨M, hM, dichotomy M (T.zero hM) (fun v hv ↦ by simpa [V', and_comm] using hv) hd hd0
    (fun x hx y hy ↦ by rw [mul_add]; exact hWW _ _ (hd1 x hx) (hd1 y hy)) hd2 hs hs0
    fun h ↦ hs1 _ h (mul_inv_cancel₀ hs0)⟩

/-- The unit ball of an absolute value on `ℚ`. -/
structure Gau where
  U : ℚ → Prop
  mul : ∀ {x y}, U x → U y → U (x * y)
  tot : ∀ {x}, ¬ U x → U x⁻¹
  out : ∃ c, ¬ U c

namespace Gau
variable {g : Gau}

theorem congr {x y : ℚ} (h : g.U x) (e : y = x) : g.U y := e ▸ h

theorem ne_zero {c : ℚ} (h : ¬ g.U c) : c ≠ 0 := by
  rintro rfl
  have := g.tot h
  rw [inv_zero] at this; exact h this

/-- If one neighbourhood is bounded for `g`, every neighbourhood contains a ball of `g`. -/
theorem exists_in (T : VT ℚ) {M : ℚ → Prop} (hM : T.N M) {c : ℚ} (hc : c ≠ 0)
    (h : ∀ x, M x → g.U (c * x)) {W : ℚ → Prop} (hW : T.N W) :
    ∃ c' : ℚ, c' ≠ 0 ∧ ∀ x, g.U (c' * x) → W x := by
  obtain ⟨o, ho, ho0⟩ := T.nz (T.inv hW hM)
  obtain ⟨b, hb⟩ := g.out
  have hb0 := ne_zero hb
  refine ⟨b / (c * o), by positivity, fun x hx ↦ by_contra fun hxW ↦ hb ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact hxW (T.zero hW)
  exact congr (g.mul (h _ (ho x hxW)) hx) (by field_simp)

/-- A common refinement of two balls. -/
theorem exists_both {c d : ℚ} (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ e : ℚ, e ≠ 0 ∧ ∀ x, g.U (e * x) → g.U (c * x) ∧ g.U (d * x) := by
  by_cases h : g.U (c / d)
  · exact ⟨d, hd, fun x hx ↦ ⟨congr (g.mul h hx) (by field_simp), hx⟩⟩
  · exact ⟨c, hc, fun x hx ↦ ⟨hx, congr (g.mul (g.tot h) hx) (by field_simp)⟩⟩

theorem exists_all {ι : Type} (s : Finset ι) {P : ι → ℚ → Prop}
    (h : ∀ i ∈ s, ∃ c : ℚ, c ≠ 0 ∧ ∀ x, g.U (c * x) → P i x) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x, g.U (c * x) → ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s _ ih =>
    obtain ⟨c, hc, h1⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨d, hd, h2⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    obtain ⟨e, he, h3⟩ := exists_both (g := g) hc hd
    exact ⟨e, he, fun x hx ↦ by
      rw [Finset.forall_mem_insert]; exact ⟨h1 x (h3 x hx).1, h2 x (h3 x hx).2⟩⟩

end Gau

end

end KernelCore.MP
end
