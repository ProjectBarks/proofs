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

public import TernaryKernel.Unitary.Rk
public import TernaryKernel.Central.Cov

/-! # Canonical lifts of the Heisenberg group -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Un CoreLib.NC CoreLib.NC.Cov

section Grp

variable {G : Type} [Group G]

/-- Powers of a product with central commutator. -/
theorem mul_pow_cen {a b c : G} (hca : Commute c a) (hcb : Commute c b)
    (h : b * a = c * (a * b)) (k : ℕ) : (a * b) ^ k = c ^ k.choose 2 * (a ^ k * b ^ k) := by
  have key : ∀ k : ℕ, b ^ k * a = c ^ k * (a * b ^ k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc b ^ (k + 1) * a = b ^ k * c * (a * b) := by rw [pow_succ, mul_assoc, h, mul_assoc]
        _ = c * (b ^ k * a) * b := by rw [← (hcb.pow_right k).eq]; simp only [mul_assoc]
        _ = _ := by rw [ih, pow_succ' c k, pow_succ]; simp only [mul_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Commute (c ^ k) (a ^ k) := (hca.pow_left k).pow_right k
    rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm k,
      pow_add, pow_succ a k, pow_succ b k]
    calc c ^ k.choose 2 * (a ^ k * b ^ k) * (a * b) = c ^ k.choose 2 * (a ^ k * (b ^ k * a)) * b := by
          simp only [mul_assoc]
      _ = c ^ k.choose 2 * (a ^ k * c ^ k) * (a * b ^ k) * b := by rw [key]; simp only [mul_assoc]
      _ = _ := by rw [← h1.eq]; simp only [mul_assoc]

end Grp

variable {L : Type} [Field L] [QF L]

namespace Un

theorem cj_inv_nat (k : ℕ) : cj (k : L)⁻¹ = (k : L)⁻¹ := by rw [map_inv₀, cj_nat]

theorem re_mk' (y f : L) : re (mk' y f).z = re f := by
  have : re (hv * th * (y * cj y)) = 0 := by
    simp only [re, map_mul, cj_hv, cj_th, cj_cj]; ring
  rw [z_mk', sub_eq_add_neg, re_add, re_neg, this, re_of (cj_re f)]; ring

/-- The `k`-th root. -/
def rt (k : ℕ) (x : Un L) : Un L := scl (k : L)⁻¹ (cj_inv_nat k) x

theorem scl_scl (r s : L) (hr : cj r = r) (hs : cj s = s) (hrs : cj (r * s) = r * s) (x : Un L) :
    scl r hr (scl s hs x) = scl (r * s) hrs x := by
  refine ext' (by simp [mul_assoc]) ?_
  have : re (scl s hs x).z = s * re x.z := by
    rw [show (scl s hs x).z = (mk' (s * x.y) (s * x.z)).z from rfl, re_mk', re_mul hs]
  rw [z_scl, this, z_scl, y_scl, map_mul, hs]
  ring

theorem scl_one (hr : cj (1 : L) = 1) (x : Un L) : scl 1 hr x = x :=
  ext' (by simp) (by rw [z_scl]; simp only [one_mul]; exact x.z_eq.symm)

theorem scl_congr {r s : L} (h : r = s) (hr : cj r = r) (hs : cj s = s) (x : Un L) :
    scl r hr x = scl s hs x := by subst h; rfl

theorem rt_pow {k : ℕ} (hk : (k : L) ≠ 0) (x : Un L) : rt k x ^ k = x := by
  rw [pow_eq, rt, scl_scl _ _ _ _ (by rw [mul_inv_cancel₀ hk, map_one]),
    scl_congr (mul_inv_cancel₀ hk) _ (map_one _), scl_one]

theorem rt_act (k : ℕ) (b : Lˣ) (x : Un L) : rt k (act b x) = act b (rt k x) :=
  (act_scl _ _ _ _).symm

theorem rt_cen (k : ℕ) (f : L) : rt k (cen f) = cen ((k : L)⁻¹ * f) :=
  ext' (by simp [rt]) (by
    rw [rt, z_scl, z_cen f, y_cen, re_of (cj_re f), z_cen, re_mul (cj_inv_nat k)]; simp)

theorem cen_pow (f : L) (k : ℕ) : cen f ^ k = cen (k * f) := by
  rw [pow_eq]
  refine ext' (by simp) ?_
  rw [z_scl, z_cen f, y_cen, re_of (cj_re f), z_cen, re_mul (cj_nat k)]; simp

theorem act_cen (b : Lˣ) (f : L) : act b (cen f) = cen (nm (b : L) * f) :=
  ext' (by simp) (by rw [z_act, z_cen, z_cen, re_mul (cj_nm _)])

/-- The commutator coordinate. -/
def bta (a b : Un L) : L := th * (a.y * cj b.y - cj a.y * b.y)

theorem cj_bta (a b : Un L) : cj (bta a b) = bta a b := by
  simp only [bta, map_mul, map_sub, cj_cj, cj_th]; ring

theorem swp (a b : Un L) : b * a = cen (bta b a) * (a * b) := by
  refine ext' (by simp [add_comm]) ?_
  simp only [z_mul, z_cen, y_cen, re_of (cj_bta b a), map_zero]
  unfold bta; ring

theorem exists_cen {a b : Un L} (h : a.y = b.y) : ∃ d : L, a = cen d * b :=
  ⟨(a * b⁻¹).z, by rw [← eq_cen (by simp [h]), inv_mul_cancel_right]⟩

end Un

end

end ShellLib.U3
