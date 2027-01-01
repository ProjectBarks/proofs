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

public import CubicKernel.Base
public import CubicKernel.Classify.Base

@[expose] public section

/-! # Positive definite unimodular ternary forms -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Cl

noncomputable section

open Matrix CubicKernel.Core.BB

/-- Positive definite. -/
def Pos (A : M3 ℤ) : Prop := ∀ v, v ≠ 0 → 0 < qf A v

theorem Pos.pb' {A : M3 ℤ} (h : Pos A) (g : G3) : Pos (pb (mm g) A) := fun v hv ↦ by
  rw [qf_pb]
  refine h _ fun e ↦ hv ?_
  have : mm g⁻¹ *ᵥ (mm g *ᵥ v) = v := by
    rw [mulVec_mulVec, ← mm_mul, inv_mul_cancel]; exact one_mulVec v
  rw [← this, e, mulVec_zero]

theorem Pos.val {a b c x y z : ℤ} (h : Pos (sm a b c x y z)) (u v w : ℤ)
    (hn : ¬ (u = 0 ∧ v = 0 ∧ w = 0)) :
    0 < a * u ^ 2 + b * v ^ 2 + c * w ^ 2 + 2 * x * u * v + 2 * y * u * w + 2 * z * v * w := by
  rw [← qf_sm]; exact h _ (ne3 hn)

theorem Pos.a_pos {a b c x y z : ℤ} (h : Pos (sm a b c x y z)) : 0 < a := by
  simpa using h.val 1 0 0 (by simp)

theorem Pos.d_pos {a b c x y z : ℤ} (h : Pos (sm a b c x y z)) : 0 < a * b - x ^ 2 := by
  have ha := h.a_pos
  have := h.val (-x) a 0 (by omega)
  have : 0 < a * (a * b - x ^ 2) := by linear_combination this
  exact pos_of_mul_pos_right this ha.le

theorem ex_rnd (x : ℤ) {a : ℤ} (ha : 0 < a) : ∃ k : ℤ, 4 * (x + k * a) ^ 2 ≤ a ^ 2 := by
  have h0 := Int.emod_nonneg (2 * x + a) (show 2 * a ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (2 * x + a) (show 0 < 2 * a by omega)
  have h2 := Int.emod_add_mul_ediv (2 * x + a) (2 * a)
  generalize (2 * x + a) % (2 * a) = r at *
  generalize (2 * x + a) / (2 * a) = k at *
  refine ⟨-k, ?_⟩
  have : 0 ≤ r * (2 * a - r) := mul_nonneg h0 (by omega)
  have e : 2 * (x + -k * a) = r - a := by linear_combination -h2
  have : (2 * (x + -k * a)) ^ 2 = (r - a) ^ 2 := by rw [e]
  nlinarith

theorem kz_num {a d e n : ℤ} (ha : 0 < a) (hd : 0 < d) (h1 : 3 * a ^ 2 ≤ 4 * d) (h2 : d ≤ e)
    (h3 : 4 * n ^ 2 ≤ d ^ 2) (h4 : d * e - n ^ 2 = a) : a = 1 ∧ d = 1 ∧ n = 0 := by
  have h5 : 3 * d ^ 2 ≤ 4 * a := by nlinarith
  have ha1 : a = 1 := by
    by_contra hne
    have : 2 ≤ a := by omega
    have : 9 * a ^ 4 ≤ 16 * d ^ 2 := by nlinarith [sq_nonneg a]
    have : 8 ≤ a ^ 3 := by nlinarith
    nlinarith
  subst ha1
  have hd1 : d = 1 := by nlinarith
  subst hd1
  refine ⟨rfl, rfl, ?_⟩
  by_contra hne
  have : 1 ≤ n ^ 2 := by
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  nlinarith

theorem zero_of_sq {x : ℤ} (h : 4 * x ^ 2 ≤ 1 ^ 2) : x = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h <;> nlinarith

theorem kz_end {a b c x y z : ℤ} (ha : 0 < a) (hd : 0 < a * b - x ^ 2)
    (hdet : (sm a b c x y z).det = 1) (hx : 4 * x ^ 2 ≤ a ^ 2) (hy : 4 * y ^ 2 ≤ a ^ 2)
    (hn : 4 * (a * z - x * y) ^ 2 ≤ (a * b - x ^ 2) ^ 2) (hb : a ≤ b)
    (he : a * b - x ^ 2 ≤ a * c - y ^ 2) : sm a b c x y z = 1 := by
  rw [det_sm] at hdet
  have h1 : 3 * a ^ 2 ≤ 4 * (a * b - x ^ 2) := by nlinarith
  have h4 : (a * b - x ^ 2) * (a * c - y ^ 2) - (a * z - x * y) ^ 2 = a := by
    linear_combination a * hdet
  obtain ⟨rfl, hd1, hn0⟩ := kz_num ha hd h1 he hn h4
  obtain rfl := zero_of_sq hx
  obtain rfl := zero_of_sq hy
  obtain rfl : b = 1 := by linarith
  obtain rfl : z = 0 := by linarith
  obtain rfl : c = 1 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The leading minor of order two. -/
def d2 (A : M3 ℤ) : ℤ := A 0 0 * A 1 1 - A 0 1 ^ 2

theorem sm00 (a b c x y z : ℤ) : sm a b c x y z 0 0 = a := rfl
theorem d2_sm (a b c x y z : ℤ) : d2 (sm a b c x y z) = a * b - x ^ 2 := rfl

theorem ex_minima (A : M3 ℤ) : ∃ g : G3,
    (∀ h : G3, (pb (mm g) A 0 0).toNat ≤ (pb (mm h) A 0 0).toNat) ∧
    ∀ h : G3, pb (mm h) A 0 0 = pb (mm g) A 0 0 →
      (d2 (pb (mm g) A)).toNat ≤ (d2 (pb (mm h) A)).toNat := by
  obtain ⟨g, -, hg⟩ := ex_min (fun g : G3 ↦ (pb (mm g) A 0 0).toNat) (fun _ ↦ True) ⟨1, trivial⟩
  obtain ⟨g', e, hg'⟩ := ex_min (fun h : G3 ↦ (d2 (pb (mm h) A)).toNat)
    (fun h ↦ pb (mm h) A 0 0 = pb (mm g) A 0 0) ⟨g, rfl⟩
  exact ⟨g', fun h ↦ e ▸ hg h trivial, fun h hh ↦ hg' h (hh.trans e)⟩

theorem ex_shear {a b c x y z : ℤ} (ha : 0 < a) (hd : 0 < a * b - x ^ 2) :
    ∃ (g : G3) (b' c' x' y' z' : ℤ), pb (mm g) (sm a b c x y z) = sm a b' c' x' y' z' ∧
      a * b' - x' ^ 2 = a * b - x ^ 2 ∧ 4 * x' ^ 2 ≤ a ^ 2 ∧ 4 * y' ^ 2 ≤ a ^ 2 ∧
      4 * (a * z' - x' * y') ^ 2 ≤ (a * b' - x' ^ 2) ^ 2 := by
  obtain ⟨l, hl⟩ := ex_rnd (a * z - x * y) hd
  obtain ⟨k, hk⟩ := ex_rnd x ha
  obtain ⟨m, hm⟩ := ex_rnd (y + l * x) ha
  refine ⟨_, _, _, _, _, _, pb_up a b c x y z k l m, by ring, hk, hm, ?_⟩
  convert hl using 2 <;> ring

/-- A positive definite unimodular form is equivalent to the identity. -/
theorem defn {A : M3 ℤ} (hA : Unimod A) (hP : Pos A) : ∃ g : G3, pb (mm g) A = 1 := by
  obtain ⟨g, m1, m2⟩ := ex_minima A
  obtain ⟨a, b, c, x, y, z, e⟩ := ex_sm (uni_pb g hA).1
  have hP' := hP.pb' g
  rw [e] at hP' m1 m2
  rw [sm00] at m1 m2
  rw [d2_sm] at m2
  have ha := hP'.a_pos
  obtain ⟨g', b', c', x', y', z', e', hd', hx, hy, hn⟩ := ex_shear ha hP'.d_pos
  rw [← e, ← pb_mul] at e'
  have hdet := (uni_pb (g * g') hA).2
  have hQ := hP.pb' (g * g')
  rw [e'] at hdet hQ
  have k1 := m1 (g * g' * sw1)
  rw [pb_mul, e', pb_sw1, sm00] at k1
  have k2 := m2 (g * g' * sw2) (by rw [pb_mul, e', pb_sw2, sm00])
  rw [pb_mul, e', pb_sw2, d2_sm, ← hd'] at k2
  have hb := (hQ.pb' sw1)
  rw [pb_sw1] at hb
  have hc := (hQ.pb' sw2)
  rw [pb_sw2] at hc
  have := hb.a_pos
  have := hc.d_pos
  have hd := hQ.d_pos
  exact ⟨_, e'.trans (kz_end ha hd hdet hx hy hn (by omega) (by omega))⟩

end

end CubicKernel.Core.Cl
