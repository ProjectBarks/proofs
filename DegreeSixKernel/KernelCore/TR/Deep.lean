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
public import DegreeSixKernel.KernelCore.TR.Kill
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Deepening modulo powers inside the norm one group. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.TR

open KernelCore.DT KernelCore.DT.Flt

noncomputable section
variable {L : Type} [Field L] (F : Flt L)

theorem nr_pow {a : ℕ} {x : L} (hx : F.nr a x) (r : ℕ) : F.nr a (x ^ r) := by
  induction r with
  | zero => simpa using F.nr_one a
  | succ r ih => rw [pow_succ]; exact F.nr_mul ih hx

theorem sm_nat (r : ℕ) : F.sm 0 (r : L) := by
  induction r with
  | zero => simpa using F.zero 0
  | succ r ih => rw [Nat.cast_succ]; exact F.add ih F.one

theorem expand {x : L} (hx : F.sm 0 x) (r : ℕ) :
    ∃ t : L, F.sm 0 t ∧ (1 + x) ^ r = 1 + r * x + x * x * t := by
  induction r with
  | zero => exact ⟨0, F.zero _, by simp⟩
  | succ r ih =>
    obtain ⟨t, ht, e⟩ := ih
    refine ⟨r + t * (1 + x), F.add (sm_nat F r) (F.mulR ht (F.add F.one hx)), ?_⟩
    rw [pow_succ, e]; push_cast; ring

variable {F} {r b : ℕ}

theorem newton (hr : (r : L) ≠ 0) (hb : F.sm 0 (F.π ^ b * (r : L)⁻¹)) {a : ℕ} {e : L}
    (he : F.sm (a + 1 + 3 * b) e) :
    F.nr (a + 1) (1 + -(e * (r : L)⁻¹)) ∧
      F.nr (a + 2 + 3 * b) ((1 + e) * (1 + -(e * (r : L)⁻¹)) ^ r) := by
  have h1 : F.sm (a + 1 + b) (e * (r : L)⁻¹) := F.bdR hb (F.mono (by omega) he)
  have h2 : F.sm (a + 1) (e * (r : L)⁻¹ * (r : L)⁻¹) := F.bdR hb h1
  have hxs : F.sm (a + 1) (-(e * (r : L)⁻¹)) := F.neg (F.mono (by omega) h1)
  have he0 : F.sm 0 e := F.mono (Nat.zero_le _) he
  refine ⟨F.nr_add hxs, ?_⟩
  obtain ⟨t, ht, et⟩ := expand F (F.mono (Nat.zero_le _) hxs) r
  have hrx : (r : L) * -(e * (r : L)⁻¹) = -e := by field_simp
  have : (1 + e) * (1 + -(e * (r : L)⁻¹)) ^ r - 1 =
      e * (-e + e * (r : L)⁻¹ * (r : L)⁻¹ * (t * (1 + e))) := by
    rw [et, hrx]; ring
  rw [Flt.nr, this]
  have h3 : F.sm (a + 1) (-e + e * (r : L)⁻¹ * (r : L)⁻¹ * (t * (1 + e))) :=
    F.add (F.neg (F.mono (by omega) he)) (F.mulR h2 (F.mulR ht (F.add F.one he0)))
  exact F.mono (by omega) (F.mul he h3)

/-- Deepening modulo `r`-th powers. -/
theorem deepen (hr : (r : L) ≠ 0) (hb : F.sm 0 (F.π ^ b * (r : L)⁻¹)) {a : ℕ} {d : L}
    (hd : F.nr (a + 1 + 3 * b) d) (c : ℕ) : ∃ q : L, F.nr (a + 1) q ∧ F.nr c (d * q ^ r) := by
  have key : ∀ c : ℕ, ∃ q : L, F.nr (a + 1) q ∧ F.nr (a + c + 1 + 3 * b) (d * q ^ r) := by
    intro c
    induction c with
    | zero => exact ⟨1, F.nr_one _, by simpa using hd⟩
    | succ c ih =>
      obtain ⟨q, hq, h⟩ := ih
      obtain ⟨h1, h2⟩ := newton hr hb (a := a + c) (e := d * q ^ r - 1) h
      refine ⟨q * (1 + -((d * q ^ r - 1) * (r : L)⁻¹)), F.nr_mul hq (F.nr_mono (by omega) h1), ?_⟩
      convert F.nr_mono (show a + (c + 1) + 1 + 3 * b ≤ a + c + 2 + 3 * b by omega) h2 using 1
      rw [mul_pow]; ring
  obtain ⟨q, hq, h⟩ := key c
  exact ⟨q, hq, F.nr_mono (by omega) h⟩

/-- Roots of deep elements are deep. -/
theorem nr_of_pow (hr : (r : L) ≠ 0) (hb : F.sm 0 (F.π ^ b * (r : L)⁻¹)) {c : ℕ} {x : L}
    (hx : F.nr (2 * b + 1) x) (h : F.nr (c + b) (x ^ r)) : F.nr c x := by
  obtain ⟨t, ht, et⟩ := expand F (x := x - 1) (F.mono (Nat.zero_le _) hx) r
  rw [add_sub_cancel] at et
  have h1 : F.nr 1 (1 + (x - 1) * (r : L)⁻¹ * t) :=
    F.nr_add (F.mulR (F.bdR hb (F.mono (show 1 + b ≤ 2 * b + 1 by omega) hx)) ht)
  have h2 := F.mulR (F.bdR hb h) (F.sm_inv h1)
  have e : (x ^ r - 1) * (r : L)⁻¹ = (x - 1) * (1 + (x - 1) * (r : L)⁻¹ * t) := by
    rw [et]; field_simp; ring
  rwa [e, mul_inv_cancel_right₀ (F.ne h1)] at h2

/-- Deepening modulo `r`-th powers inside the kernel of a norm `ν`. -/
theorem deepen_ker (ν : L →* L) {n : ℕ} (hν : ∀ x, ν (ν x) = ν x ^ n)
    (hνc : ∀ a x, F.nr a x → F.nr a (ν x)) (hr : ((n * r : ℕ) : L) ≠ 0)
    (hb : F.sm 0 (F.π ^ b * ((n * r : ℕ) : L)⁻¹)) {a : ℕ} {d : L} (hd1 : ν d = 1)
    (hd : F.nr (a + 2 * b + 1 + 1 + 3 * b) d) (c : ℕ) :
    ∃ s : L, F.nr (a + 1) s ∧ ν s = 1 ∧ F.nr c (d * s ^ r) := by
  obtain ⟨q, hq, h⟩ := deepen hr hb hd (c + 1 + b)
  have h1 : F.nr (c + 1 + b) (ν q ^ (n * r)) := by simpa [hd1] using hνc _ _ h
  have h2 : F.nr (c + 1) (ν q) := nr_of_pow hr hb (F.nr_mono (by omega) (hνc _ _ hq)) h1
  refine ⟨q ^ n * (ν q)⁻¹, ?_, ?_, ?_⟩
  · exact F.nr_mul (nr_pow F (F.nr_mono (by omega) hq) n)
      (F.nr_inv (hνc _ _ (F.nr_mono (by omega) hq)))
  · rw [map_mul, map_pow, ← hν, ← map_mul, mul_inv_cancel₀ (F.ne h2), map_one]
  · have := F.nr_mul (F.nr_mono (show c + 1 ≤ c + 1 + b by omega) h) (nr_pow F (F.nr_inv h2) r)
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    exact F.nr_mono (Nat.le_succ c) this

end
end KernelCore.TR
end
