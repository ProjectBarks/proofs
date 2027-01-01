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
public import DegreeSixKernel.LayerExclusion.L.Quad
public import DegreeSixKernel.LayerExclusion.Mod.Main
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Lemma 20(b) in the language of quadruple families -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace LayerExclusion.L

open Finset LayerExclusion.Mod

section Mul

variable {R : Type*} [CommRing R]

/-- The group of `2 × 4` matrices with unit entries. -/
abbrev UG (R : Type*) [CommRing R] := UMat Rˣ

/-- The underlying matrix. -/
def um (x : UG R) : UMat R := fun a p b => x a p b

theorem um_inj : Function.Injective (um (R := R)) := fun x y h => by
  funext a p b; exact Units.ext (congrFun (congrFun (congrFun h a) p) b)

/-- The torus action as multiplication. -/
def tor (d : Fin 3 → Rˣ) : UG R := fun a p b => msg (d 0) a * (msg (d (pl p)) b)⁻¹

/-- The action of `ε` as multiplication. -/
def eps (e : Fin 3 → Rˣ) : UG R := fun _ p _ => e 0 * (e (pl p))⁻¹

/-- The action of `c`. -/
def swp (κ x : UG R) : UG R := fun a p b => κ a p b * x (!a) p (!b)

/-- Scalar multiplication. -/
def scl (z : Rˣ) : UG R := fun _ _ _ => z

theorem tor_pow (d : Fin 3 → Rˣ) (k : ℕ) : tor (d ^ k) = tor d ^ k := by
  funext a p b; cases a <;> cases b <;> simp [tor, msg, mul_pow]

theorem um_tor (d : Fin 3 → Rˣ) (x : UG R) : um (tor d * x) = tact d (um x) := rfl

theorem um_quad (κ : UG R) (e : Fin 3 → Rˣ) (x : UG R) (i : Bool × Bool) :
    um (quad (eps e) (swp κ) x i) = quadM κ e i (um x) := by
  obtain ⟨_ | _, _ | _⟩ := i <;> rfl

theorem swp_tor (κ : UG R) (d : Fin 3 → Rˣ) (x : UG R) :
    swp κ (tor d * x) = (tor d)⁻¹ * swp κ x := by
  funext a p b
  cases a <;> cases b <;> simp [swp, tor, msg, mul_comm, mul_left_comm, mul_assoc]

theorem cyc_swp [Finite Rˣ] (κ : UG R) (d : Fin 3 → Rˣ) (x y : UG R)
    (h : cyc (tor d) x = cyc (tor d) y) : cyc (tor d) (swp κ x) = cyc (tor d) (swp κ y) := by
  obtain ⟨j, rfl⟩ := exists_pow_of_cyc_eq h
  rw [← tor_pow, swp_tor, tor_pow, ← inv_pow]
  have := cyc_pow_mul (tor d) ((tor d ^ j)⁻¹ * swp κ x) j
  rwa [mul_inv_cancel_left] at this

end Mul

variable {v n : ℕ} [hv : Fact v.Prime]

/-- **Lemma 20(b).** A quadruple family of at least `v^(n-1)/16` points of the form
`z³ (d x)` with `z ≡ 1 mod v`; the torus element `t` and its action have the same order. -/
theorem exists_family (hv' : 30 ≤ v) (hn : 1 ≤ n) (t e : Fin 3 → (ZMod (v ^ n))ˣ)
    (κ : UG (ZMod (v ^ n)))
    (ht : ∀ k : ℕ, ¬ ∀ i, redv v hn (t i) ^ k = -1)
    (he : redv v hn (e 1) ^ 2 ≠ redv v hn (e 2) ^ 2) (x : UG (ZMod (v ^ n))) :
    ∃ (d : Fin 3 → (ZMod (v ^ n))ˣ) (S : Finset (UG (ZMod (v ^ n)))),
      v ^ (n - 1) ≤ 16 * S.card ∧ IsQuadFamily (tor t) (eps e) (swp κ) S ∧
      (∀ y ∈ S, ∃ z : (ZMod (v ^ n))ˣ, redv v hn (z : ZMod (v ^ n)) = 1 ∧
        y = scl (z ^ 3) * (tor d * x)) ∧
      ∀ k : ℕ, tor t ^ k = 1 → t ^ k = 1 := by
  classical
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  obtain ⟨d, S, hS, hz, hfree, hdis⟩ := exists_quads hv' hn t e κ ht he (um x)
    fun a p b => (x a p b).isUnit
  let y : (ZMod (v ^ n))ˣ → UG (ZMod (v ^ n)) := fun z => scl (z ^ 3) * (tor d * x)
  have hy : ∀ z, um (y z) = pt d (um x) z := fun z => rfl
  have horb : ∀ u w : UG (ZMod (v ^ n)), cyc (tor t) u = cyc (tor t) w → InOrb t (um u) (um w) := by
    intro u w h
    obtain ⟨j, rfl⟩ := exists_pow_of_cyc_eq h
    exact ⟨j, by rw [← um_tor, tor_pow]⟩
  refine ⟨d, S.image y, ?_, ?_, ?_, fun k hk => ?_⟩
  · rwa [card_image_of_injOn]
    intro z hz z' hz' h
    by_contra hne
    exact hdis z hz z' hz' (false, false) (false, false) (by simpa using hne)
      (horb (y z) (y z') (by rw [h]))
  · rintro ⟨⟨u, hu⟩, i⟩ ⟨⟨w, hw⟩, j⟩ h
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hw
    have h' := horb _ _ h
    simp only [um_quad, hy] at h'
    by_cases heq : (z, i) = (z', j)
    · cases heq; rfl
    · exact absurd h' (hdis z hz z' hz' i j heq)
  · intro u hu
    obtain ⟨z, hzS, rfl⟩ := mem_image.1 hu
    exact ⟨z, hz z hzS, rfl⟩
  · obtain ⟨z, hzS⟩ : S.Nonempty := card_pos.1 (by
      have := pow_pos hv.out.pos (n - 1); omega)
    refine hfree z hzS k ?_
    rw [← hy, ← um_tor, tor_pow, hk, one_mul]

end LayerExclusion.L
end
