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
public import DegreeSixKernel.CubicSupply.Ar.Idx
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Self-duality of monogenic orders -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar

noncomputable section
/-- Euler's identities. -/
theorem euler3 {x y z : ℂ} (hxy : x - y ≠ 0) (hxz : x - z ≠ 0) (hyz : y - z ≠ 0) (i j k : ℂ) :
    el x i j k / ((x - y) * (x - z)) + el y i j k / ((y - x) * (y - z)) +
      el z i j k / ((z - x) * (z - y)) = k := by
  have h1 : y - x ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hxy).symm
  have h2 : z - x ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hxz).symm
  have h3 : z - y ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hyz).symm
  unfold el; field_simp; ring

variable {L : Type} [Field L] [NumberField L] {a b c : ℤ} {u : 𝓞 L}

/-- `Tr((i + j u + k u²)/g'(u)) = k`. -/
theorem tr_el (h3 : finrank ℚ L = 3) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0)
    (i j k : ℚ) : Algebra.trace ℚ L (el (u : L) (i : L) j k / der a b (u : L)) = k := by
  let E := Emb.any h3
  have hu' := cub_coe hu
  obtain ⟨ha, hb, -⟩ := E.coeffs hno hu'
  have hd : ∀ n, E.σ n (der a b (u : L)) =
      3 * E.σ n u ^ 2 + 2 * -E.tr u * E.σ n u + E.md u := fun n => by
    rw [← ha, ← hb]; simp [der, map_ofNat]
  have hi := E.v_inj hno hu'
  apply (Rat.castHom ℂ).injective
  have h := E.tr_eq (el (u : L) (i : L) j k / der a b (u : L))
  rw [eq_ratCast, ← h, eq_ratCast]
  rw [← euler3 (i := (i : ℂ)) (j := (j : ℂ)) (k := (k : ℂ))
    (sub_ne_zero.2 (hi.ne (show (0 : Fin 3) ≠ 1 by decide)))
    (sub_ne_zero.2 (hi.ne (show (0 : Fin 3) ≠ 2 by decide)))
    (sub_ne_zero.2 (hi.ne (show (1 : Fin 3) ≠ 2 by decide)))]
  rw [Emb.tr, map_div₀, map_div₀, map_div₀, hd, hd, hd, map_el, map_el, map_el]
  simp only [Emb.tr, Emb.md, map_ratCast]
  congr 3 <;> ring

theorem el_mul {K : Type*} [CommRing K] {a b c u : K} (hu : cub a b c u = 0) (i j k : K) :
    el u i j k * u = el u (-c * k) (i - b * k) (j - a * k) := by
  unfold el; unfold cub at hu; linear_combination k * hu

/-- A monogenic maximal order is self-dual for `Tr(z z'/g'(u))`. -/
theorem dual_of_monogenic (h3 : finrank ℚ L = 3) (hno : NoRoot a b c)
    (hu : cub (a : 𝓞 L) b c u = 0) (hidx : (ord u).index = 1) (z : L) :
    (∀ z' : 𝓞 L, ∃ m : ℤ, Algebra.trace ℚ L (z * z' / der a b (u : L)) = m) ↔
      IsIntegral ℤ z := by
  have hu' := cub_coe hu
  constructor
  · intro H
    obtain ⟨i, j, k, rfl⟩ := exists_el h3 hno hu' z
    obtain ⟨m0, h0⟩ := H 1
    obtain ⟨m1, h1⟩ := H u
    obtain ⟨m2, h2⟩ := H (u * u)
    rw [show ((1 : 𝓞 L) : L) = 1 by simp, mul_one, tr_el h3 hno hu] at h0
    rw [el_mul hu'] at h1
    have e1 : el (u : L) (-(c : L) * k) ((i : L) - b * k) ((j : L) - a * k) =
        el (u : L) ((-(c : ℚ) * k : ℚ) : L) ((i - b * k : ℚ) : L) ((j - a * k : ℚ) : L) := by
      push_cast; rfl
    rw [e1, tr_el h3 hno hu] at h1
    have e2 : ∀ p q r : ℚ, el (u : L) (-(c : L) * r) ((p : L) - b * r) ((q : L) - a * r) =
        el (u : L) ((-(c : ℚ) * r : ℚ) : L) ((p - b * r : ℚ) : L) ((q - a * r : ℚ) : L) :=
      fun p q r => by push_cast; rfl
    rw [show ((u * u : 𝓞 L) : L) = u * u by simp, ← mul_assoc, el_mul hu', e1, el_mul hu', e2,
      tr_el h3 hno hu] at h2
    have : el (u : L) (i : L) j k = ((z3 u (m2 + b * m0 + a * m1) (m1 + a * m0) m0 : 𝓞 L) : L) := by
      rw [coe_z3]
      have q0 : ((m0 : ℤ) : L) = k := by exact_mod_cast congrArg (Rat.cast : ℚ → L) h0.symm
      have q1 : ((m1 : ℤ) : L) = j - a * k := by
        exact_mod_cast congrArg (Rat.cast : ℚ → L) h1.symm
      have q2 : ((m2 : ℤ) : L) = i - b * k - a * (j - a * k) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → L) h2.symm
      push_cast; rw [q0, q1, q2]; unfold el; ring
    rw [this]; exact RingOfIntegers.isIntegral_coe _
  · intro hz z'
    obtain ⟨i, j, k, h⟩ := exists_z3 hu (y := (show 𝓞 L from ⟨z, hz⟩) * z') (by
      rw [AddSubgroup.index_eq_one.1 hidx]; trivial)
    have h' : z * z' = el (u : L) ((i : ℚ) : L) ((j : ℚ) : L) ((k : ℚ) : L) := by
      have := congrArg (fun y : 𝓞 L => (y : L)) h
      simp only [coe_z3] at this
      push_cast; exact this
    exact ⟨k, by rw [h', tr_el h3 hno hu]⟩

/-- A cubic without roots modulo `p` is not deficient at `p`. -/
theorem not_def_of_noRoot {p : ℕ} (h : ∀ r : ℤ, ¬ (p : ℤ) ∣ cub a b c r) : ¬ Def p a b c :=
  fun ⟨r, hr, _⟩ => h r ((dvd_pow_self _ two_ne_zero).trans hr)

/-- Self-duality for `w = d u` when `ℤ[u]` is maximal. -/
theorem selfDual_of {d : ℕ} (hd : d ≠ 0) (h3 : finrank ℚ L = 3) (hno : NoRoot a b c)
    (hu : cub (a : 𝓞 L) b c u = 0) (hno' : NoRoot (d * a) (d ^ 2 * b) (d ^ 3 * c))
    (hidx : (ord u).index = 1) : SelfDual d ((d : 𝓞 L) * u) := by
  have hw : cub ((d * a : ℤ) : 𝓞 L) (d ^ 2 * b : ℤ) (d ^ 3 * c : ℤ) ((d : 𝓞 L) * u) = 0 := by
    unfold cub at *; push_cast; linear_combination (d : 𝓞 L) ^ 3 * hu
  have hd0 : (d : L) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hder : der (d * a) (d ^ 2 * b) (((d : 𝓞 L) * u : 𝓞 L) : L) = d ^ 2 * der a b (u : L) := by
    unfold der; push_cast; ring
  intro z
  rw [der_eq hno' hw, hder, ← dual_of_monogenic h3 hno hu hidx z]
  refine forall_congr' fun z' => ?_
  rw [show (d : L) ^ 2 * z * z' / (d ^ 2 * der a b (u : L)) = z * z' / der a b (u : L) by
    rw [mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hd0)]]

end

end CubicSupply.Ob
end
