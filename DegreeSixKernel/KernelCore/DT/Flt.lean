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
/-! # Filtrations and homomorphisms near 1 -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.DT

noncomputable section
/-- A multiplicative filtration on a division ring with a central uniformizer. -/
structure Flt (D : Type) [DivisionRing D] where
  sm : ℕ → D → Prop
  mono : ∀ {j k : ℕ} {x : D}, j ≤ k → sm k x → sm j x
  zero : ∀ k, sm k 0
  one : sm 0 1
  add : ∀ {k : ℕ} {x y : D}, sm k x → sm k y → sm k (x + y)
  neg : ∀ {k : ℕ} {x : D}, sm k x → sm k (-x)
  mul : ∀ {j k : ℕ} {x y : D}, sm j x → sm k y → sm (j + k) (x * y)
  inv : ∀ {x : D}, sm 1 (x - 1) → x ≠ 0 ∧ sm 0 x⁻¹
  π : D
  π_ne : π ≠ 0
  π_comm : ∀ x, Commute π x
  π_sm : sm 1 π
  π_sat : ∀ {k : ℕ} {x : D}, sm (k + 1) (π * x) → sm k x
  bd : ∀ x, ∃ b : ℕ, sm 0 (π ^ b * x)

namespace Flt

variable {D : Type} [DivisionRing D] (F : Flt D) {j k : ℕ} {x y : D}

/-- `x ≡ 1` modulo level `k`. -/
def nr (k : ℕ) (x : D) : Prop := F.sm k (x - 1)

theorem sub (hx : F.sm k x) (hy : F.sm k y) : F.sm k (x - y) := by
  rw [sub_eq_add_neg]; exact F.add hx (F.neg hy)

theorem mulL (hx : F.sm 0 x) (hy : F.sm k y) : F.sm k (x * y) := by
  simpa using F.mul hx hy

theorem mulR (hx : F.sm k x) (hy : F.sm 0 y) : F.sm k (x * y) := F.mul hx hy

theorem sum {ι : Type} (s : Finset ι) {f : ι → D} (h : ∀ i ∈ s, F.sm k (f i)) :
    F.sm k (∑ i ∈ s, f i) :=
  Finset.sum_induction f (F.sm k) (fun _ _ ↦ F.add) (F.zero k) h

theorem nr_one (k : ℕ) : F.nr k 1 := by simpa [nr] using F.zero k

theorem nr_mono (h : j ≤ k) (hx : F.nr k x) : F.nr j x := F.mono h hx

theorem nr_add (hx : F.sm k x) : F.nr k (1 + x) := by simpa [nr] using hx

theorem sm_of_nr (hx : F.nr k x) : F.sm 0 x := by
  simpa using F.add (F.mono (Nat.zero_le k) hx) F.one

theorem nr_mul (hx : F.nr k x) (hy : F.nr k y) : F.nr k (x * y) := by
  have := F.add (F.mulL (F.sm_of_nr hx) hy) hx
  rwa [mul_sub, mul_one, sub_add_sub_cancel] at this

theorem ne (hx : F.nr (k + 1) x) : x ≠ 0 := (F.inv (F.mono (Nat.le_add_left 1 k) hx)).1

theorem sm_inv (hx : F.nr (k + 1) x) : F.sm 0 x⁻¹ := (F.inv (F.mono (Nat.le_add_left 1 k) hx)).2

theorem inv_sub_one {x : D} (hx : x ≠ 0) : x⁻¹ - 1 = x⁻¹ * -(x - 1) := by
  rw [neg_sub, mul_sub, mul_one, inv_mul_cancel₀ hx]

theorem nr_inv (hx : F.nr (k + 1) x) : F.nr (k + 1) x⁻¹ := by
  rw [nr, inv_sub_one (F.ne hx)]; exact F.mulL (F.sm_inv hx) (F.neg hx)

theorem π_pow (b : ℕ) : F.sm b (F.π ^ b) := by
  induction b with
  | zero => simpa using F.one
  | succ b ih => rw [pow_succ]; exact F.mul ih F.π_sm

theorem π_pow_ne (b : ℕ) : F.π ^ b ≠ 0 := pow_ne_zero _ F.π_ne

theorem sat {b : ℕ} (h : F.sm (k + b) (F.π ^ b * x)) : F.sm k x := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih (F.π_sat h)

theorem bd_mono {b c : ℕ} (h : F.sm 0 (F.π ^ b * x)) (hbc : b ≤ c) : F.sm 0 (F.π ^ c * x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbc
  rw [add_comm, pow_add, mul_assoc]
  exact F.mulL (F.mono (Nat.zero_le d) (F.π_pow d)) h

theorem exists_bd_all {ι : Type} [Finite ι] (f : ι → D) : ∃ b : ℕ, ∀ i, F.sm 0 (F.π ^ b * f i) := by
  have := Fintype.ofFinite ι
  choose b hb using fun i ↦ F.bd (f i)
  exact ⟨Finset.univ.sup b, fun i ↦ F.bd_mono (hb i) (Finset.le_sup (Finset.mem_univ i))⟩

theorem bdL {b : ℕ} (hx : F.sm 0 (F.π ^ b * x)) (hy : F.sm (k + b) y) : F.sm k (x * y) :=
  F.sat (by rw [← mul_assoc]; exact F.mulL hx hy)

theorem bdR {b : ℕ} (hx : F.sm 0 (F.π ^ b * x)) (hy : F.sm (k + b) y) : F.sm k (y * x) :=
  F.sat (by rw [← mul_assoc, ((F.π_comm y).pow_left b).eq, mul_assoc]; exact F.mulR hy hx)

/-- Rescaling a product. -/
theorem rescale (b : ℕ) (x y : D) : F.π ^ b * x * ((F.π ^ b)⁻¹ * y) = x * y := by
  rw [((F.π_comm x).pow_left b).eq, mul_assoc, mul_inv_cancel_left₀ (F.π_pow_ne b)]

theorem rescale' (b : ℕ) (x y : D) : (F.π ^ b)⁻¹ * y * (F.π ^ b * x) = y * x := by
  rw [((F.π_comm y).pow_left b).inv_left₀.eq, mul_assoc, inv_mul_cancel_left₀ (F.π_pow_ne b)]

theorem sm_rescale {b : ℕ} (hy : F.sm (k + b) y) : F.sm k ((F.π ^ b)⁻¹ * y) :=
  F.sat (by rwa [mul_inv_cancel_left₀ (F.π_pow_ne b)])

theorem sm_scale {b : ℕ} (hx : F.sm 0 (F.π ^ b * x)) : F.sm k (F.π ^ (k + b) * x) := by
  rw [pow_add, mul_assoc]; exact F.mulR (F.π_pow k) hx

end Flt

/-- A map to a commutative group, multiplicative near `1`. -/
structure Hom {D : Type} [DivisionRing D] (F : Flt D) (Q : Type) [CommGroup Q] where
  φ : D → Q
  k₀ : ℕ
  mul : ∀ {x y : D}, F.nr (k₀ + 1) x → F.nr (k₀ + 1) y → φ (x * y) = φ x * φ y

namespace Hom

variable {D : Type} [DivisionRing D] {F : Flt D} {Q : Type} [CommGroup Q] (H : Hom F Q)

theorem one : H.φ 1 = 1 := by
  have := H.mul (F.nr_one _) (F.nr_one _)
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem inv {x : D} (hx : F.nr (H.k₀ + 1) x) : H.φ x⁻¹ = (H.φ x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← H.mul (F.nr_inv hx) hx, inv_mul_cancel₀ (F.ne hx), H.one]

/-- `1 + x y ≡ 1 + y x` for small `x`, `y`. -/
theorem comm {x y : D} (hx : F.sm (H.k₀ + 1) x) (hy : F.sm (H.k₀ + 1) y) :
    H.φ (1 + x * y) = H.φ (1 + y * x) := by
  have hs : F.nr (H.k₀ + 1) (1 + -x) := F.nr_add (F.neg hx)
  have hv : F.nr (H.k₀ + 1) (1 + y) := F.nr_add hy
  set s := 1 + -x
  set v := 1 + y
  have hu : F.sm (H.k₀ + 1) (x * s⁻¹) := F.mulR hx (F.sm_inv hs)
  have hxs : x * s⁻¹ = s⁻¹ * x := by
    have : Commute x s := (Commute.one_right x).add_right (Commute.refl x).neg_right
    exact this.inv_right₀.eq
  have e1 : s * (1 + x * s⁻¹ * v) = 1 + x * y := by
    rw [mul_add, mul_one, hxs, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (F.ne hs), one_mul]
    simp only [s, v]; noncomm_ring
  have e2 : (1 + v * (x * s⁻¹)) * s = 1 + y * x := by
    rw [add_mul, one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ (F.ne hs), mul_one]
    simp only [s, v]; noncomm_ring
  have h1 : F.nr (H.k₀ + 1) (1 + x * s⁻¹ * v) := F.nr_add (F.mulR hu (F.sm_of_nr hv))
  have h2 : F.nr (H.k₀ + 1) (1 + v * (x * s⁻¹)) := F.nr_add (F.mulL (F.sm_of_nr hv) hu)
  have e3 : (1 + v * (x * s⁻¹)) * v = v * (1 + x * s⁻¹ * v) := by noncomm_ring
  have h3 := congrArg H.φ e3
  rw [H.mul h2 hv, H.mul hv h1, mul_comm (H.φ v)] at h3
  rw [← e1, ← e2, H.mul hs h1, H.mul h2 hs, mul_right_cancel h3, mul_comm]

end Hom

end
end KernelCore.DT
end
