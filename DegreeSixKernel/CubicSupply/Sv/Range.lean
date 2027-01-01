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
public import DegreeSixKernel.CubicSupply.Sv.Grid
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # A grid inside the box -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sv

open Finset Real CubicSupply.Box CubicSupply.Pr

/-- The grid at scale `u = ⌊H / 100⌋`. -/
def grid (F : Cls) (u : ℕ) : Grid where
  a₁ := 200 * u + (F.a0 + F.M - 200 * u % F.M) % F.M
  I := u / F.M
  lo := 10000 * u ^ 2 / F.Dw
  hi := 10000 * u ^ 2 / F.Dw + 10000 * u ^ 2 / F.Dw / 100
  lo' := 9900 * u ^ 2 / F.Dh
  hi' := 9900 * u ^ 2 / F.Dh + 9900 * u ^ 2 / F.Dh / 100

theorem grid_mod (F : Cls) (u : ℕ) : (grid F u).a₁ ≡ F.a0 [MOD F.M] := by
  have hM : 0 < F.M := F.pos
  have hm := Nat.mod_lt (200 * u) hM
  have e : 200 * u + (F.a0 + F.M - 200 * u % F.M) = F.a0 + F.M * (200 * u / F.M + 1) := by
    have := Nat.mod_add_div (200 * u) F.M
    rw [mul_add, mul_one]; omega
  change (200 * u + (F.a0 + F.M - 200 * u % F.M) % F.M) % F.M = _
  rw [Nat.add_mod_mod, e, Nat.add_mul_mod_self_left]

/-- Bounds for an interval `(c / d, c / d + c / d / 100]`. -/
theorem iv_bounds {c d x : ℕ} (hd : 0 < d) (h1 : c / d < x) (h2 : x ≤ c / d + c / d / 100) :
    c < d * x ∧ 100 * (d * x) ≤ 101 * c := by
  constructor
  · have := (Nat.div_lt_iff_lt_mul hd).1 h1
    rwa [mul_comm]
  · have a1 : d * (c / d) ≤ c := Nat.mul_div_le c d
    have a2 : 100 * (c / d / 100) ≤ c / d := Nat.mul_div_le _ _
    calc 100 * (d * x) ≤ 100 * (d * (c / d + c / d / 100)) := by gcongr
      _ = 100 * (d * (c / d)) + d * (100 * (c / d / 100)) := by ring
      _ ≤ 100 * c + c := by
          gcongr
          exact (Nat.mul_le_mul_left d a2).trans a1
      _ = _ := by ring

theorem inBox_num {H u a n m : ℝ} (hu : 200 ≤ u) (h1 : 100 * u ≤ H) (h2 : H ≤ 100 * u + 100)
    (a1 : 200 * u ≤ a) (a2 : a ≤ 202 * u) (n1 : 10000 * u ^ 2 ≤ n) (n2 : n ≤ 10100 * u ^ 2)
    (m1 : 9900 * u ^ 2 ≤ m) (m2 : m ≤ 9999 * u ^ 2) :
    InBox H a (m - 1 - a + n) (-n) := by
  have hH : 0 < H := by linarith
  have hu2 : 200 * u ≤ u ^ 2 := by nlinarith
  have s1 : 10000 * u ^ 2 ≤ H ^ 2 := by nlinarith
  have s2 : H ^ 2 ≤ 10101 * u ^ 2 := by
    have : H ≤ 100.5 * u := by linarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  · rw [neg_div, ← sub_eq_neg_add, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; linarith
  · rw [neg_div, ← sub_eq_neg_add, sub_le_comm, le_div_iff₀ (by positivity)]; linarith

theorem grid_inBox (F : Cls) {u : ℕ} {H : ℝ} (hu : 200 ≤ u) (hM : F.M ≤ u)
    (h1 : 100 * (u : ℝ) ≤ H) (h2 : H ≤ 100 * u + 100) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ (grid F u).set F) :
    InBox H (F.coef ((grid F u).pt F t)).1 (F.coef ((grid F u).pt F t)).2.1
      (F.coef ((grid F u).pt F t)).2.2 := by
  obtain ⟨i, n, m⟩ := t
  obtain ⟨⟨-, hi⟩, hn, hm⟩ := Grid.mem_set.1 ht
  obtain ⟨⟨n1, n2⟩, -⟩ := mem_primesAP.1 hn
  obtain ⟨⟨m1, m2⟩, -⟩ := mem_primesAP.1 hm
  obtain ⟨n1, n2⟩ := iv_bounds F.Dw_pos n1 n2
  obtain ⟨m1, m2⟩ := iv_bounds F.Dh_pos m1 m2
  have hM0 : 0 < F.M := F.pos
  have a1 : 200 * u ≤ (grid F u).a₁ + F.M * i := by
    simp only [grid]; omega
  have a2 : (grid F u).a₁ + F.M * i ≤ 202 * u := by
    have := Nat.mod_lt (F.a0 + F.M - 200 * u % F.M) hM0
    have : F.M * i ≤ u := (Nat.mul_le_mul_left _ hi).trans (Nat.mul_div_le u F.M)
    simp only [grid]; omega
  have key := inBox_num (a := (((grid F u).a₁ + F.M * i : ℕ) : ℝ)) (n := ((F.Dw * n : ℕ) : ℝ))
    (m := ((F.Dh * m : ℕ) : ℝ)) (by exact_mod_cast hu) h1 h2 (by exact_mod_cast a1)
    (by exact_mod_cast a2) (by exact_mod_cast n1.le) ?_ (by exact_mod_cast m1.le) ?_
  · convert key using 2 <;> simp only [Cls.coef, Grid.pt, Cls.cB, Cls.cC] <;> push_cast <;> ring
  · have : F.Dw * n ≤ 10100 * u ^ 2 := by
      have : 100 * (F.Dw * n) ≤ 100 * (10100 * u ^ 2) := by linarith
      omega
    exact_mod_cast this
  · have : F.Dh * m ≤ 9999 * u ^ 2 := by
      have : 100 * (F.Dh * m) ≤ 100 * (9999 * u ^ 2) := by linarith
      omega
    exact_mod_cast this

/-- Sizes of an interval `(c / d, c / d + c / d / 100]`. -/
theorem iv_size {c d : ℕ} (hd : 0 < d) (hc : 400 * d ≤ c) :
    (c : ℝ) / (2 * d) ≤ (c / d : ℕ) ∧ ((c / d : ℕ) : ℝ) ≤ c / d ∧
      (c : ℝ) / (400 * d) ≤ (c / d / 100 : ℕ) ∧ ((c / d / 100 : ℕ) : ℝ) ≤ c / d / 100 ∧
      (1 + 1 / 200 : ℝ) * (c / d : ℕ) ≤ ((c / d + c / d / 100 : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h400 : 400 ≤ c / d := (Nat.le_div_iff_mul_le hd).2 hc
  have h4 : 4 ≤ c / d / 100 := by omega
  have b1 : ((c / d : ℕ) : ℝ) ≤ c / d := Nat.cast_div_le
  have b2 : (c : ℝ) / d < (c / d : ℕ) + 1 := by
    rw [div_lt_iff₀ hd']
    exact_mod_cast (by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hd : c < (c / d + 1) * d)
  have b3 : ((c / d / 100 : ℕ) : ℝ) ≤ (c / d : ℕ) / 100 := by exact_mod_cast Nat.cast_div_le (α := ℝ)
  have b4 : ((c / d : ℕ) : ℝ) < 100 * ((c / d / 100 : ℕ) + 1) := by
    exact_mod_cast (by omega : c / d < 100 * (c / d / 100 + 1))
  have b5 : (400 : ℝ) ≤ (c / d : ℕ) := by exact_mod_cast h400
  have b6 : (4 : ℝ) ≤ (c / d / 100 : ℕ) := by exact_mod_cast h4
  refine ⟨?_, b1, ?_, by linarith, ?_⟩
  · rw [mul_comm, ← div_div]; linarith
  · rw [mul_comm, ← div_div]; linarith
  · rw [Nat.cast_add]; linarith

end CubicSupply.Sv
end
