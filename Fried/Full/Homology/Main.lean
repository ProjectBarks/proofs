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

public import Fried.Full.Homology.Eigen
public import Fried.Full.Homology.Schedule
public import Fried.Full.GeoContracts

/-! The staggered sides on the cover and one step of twists. -/

@[expose] public section


set_option linter.unusedSectionVars false

namespace Fried.Full.Homology

open Finset

noncomputable section

/-- `(-1)^k`. -/
def sgn (k : ℤ) : ℝ := if Even k then 1 else -1

lemma sgn_succ (k : ℤ) : sgn (k + 1) = -sgn k := by
  unfold sgn; simp only [Int.even_add_one]; split_ifs <;> simp
lemma sgn_sub_two (k : ℤ) : sgn (k - 2) = sgn k := by
  simp [sgn]
lemma sgn_mul_self (k : ℤ) : sgn k * sgn k = 1 := by unfold sgn; split_ifs <;> simp

/-- The side with weights `c`, `c'` at exponent `s` in round `k`. -/
def side (x c c' : ℝ) (s k : ℤ) : Plane := (sgn k * c * x ^ (-s), sgn k * c' * x ^ s)

variable {x : ℝ} {m : ℕ}

lemma zadd (hx : 0 < x) (a b : ℤ) : x ^ (a + b) = x ^ a * x ^ b := zpow_add₀ hx.ne' a b

/-- One round of twisting. -/
lemma side_succ (hx : 0 < x) (c c' : ℝ) (s k : ℤ) :
    side x c c' (s + 2 * m) (k + 1) = side x c c' s k -
      side x ((x ^ m + (x ^ m)⁻¹) * c) ((x ^ m + (x ^ m)⁻¹) * c') (s + m) k := by
  have hX : 0 < x ^ m := by positivity
  have e1 : x ^ (s + (m : ℤ)) = x ^ s * x ^ m := by rw [zadd hx, zpow_natCast]
  have e2 : x ^ (s + 2 * (m : ℤ)) = x ^ s * (x ^ m * x ^ m) := by
    rw [show s + 2 * (m : ℤ) = s + m + m by ring, zadd hx, e1, zpow_natCast]; ring
  have hs : 0 < x ^ s := by positivity
  simp only [side, sgn_succ, zpow_neg, e1, e2, Prod.mk_sub_mk, Prod.mk.injEq]
  generalize x ^ m = X at *
  generalize x ^ s = Y at *
  constructor <;> field_simp <;> ring

lemma side_neg (c c' : ℝ) (s k : ℤ) : side x c c' s (k + 1) = -side x c c' s k := by
  simp only [side, sgn_succ, Prod.neg_mk]; congr 1 <;> ring

lemma side_per (c c' : ℝ) (t k : ℤ) :
    side x c c' (t + 4 * m + 2 * m * (k - 2)) (k - 2) = side x c c' (t + 2 * m * k) k := by
  rw [show t + 4 * m + 2 * m * (k - 2) = t + 2 * m * k by ring]
  simp only [side, sgn_sub_two]

lemma side_shift (hx : 0 < x) (c c' : ℝ) (s k : ℤ) :
    act (stretch x) (side x c c' (s + 1) k) = side x c c' s k := by
  have := hx.ne'
  simp only [act, stretch, side, zpow_neg, zadd hx, zpow_one]
  simp; constructor <;> field_simp

/-- Determinant of two sides in the same round. -/
lemma det_side (hx : 0 < x) (c c' e e' : ℝ) (s t k : ℤ) :
    (side x c c' s k).1 * (side x e e' t k).2 - (side x c c' s k).2 * (side x e e' t k).1 =
      x ^ (s - t) * (c * e' * (x ^ (t - s)) ^ 2 - c' * e) := by
  have h : x ^ (t - s) * x ^ (s - t) = 1 := by rw [← zadd hx]; simp
  have h1 : x ^ (-s) * x ^ t = x ^ (t - s) := by rw [← zadd hx]; ring_nf
  have h2 : x ^ s * x ^ (-t) = x ^ (s - t) := by rw [← zadd hx]; ring_nf
  calc _ = (sgn k * sgn k) * (c * e' * (x ^ (-s) * x ^ t) - c' * e * (x ^ s * x ^ (-t))) := by
        simp only [side]; ring
    _ = _ := by
        rw [sgn_mul_self, h1, h2]; linear_combination (-(c * e' * x ^ (t - s))) * h

/-- A weighted sum of sides. -/
lemma sum_side (hx : 0 < x) (D : Finset ℤ) (n : Bool → ℤ → ℕ) (c c' : Bool → ℝ) (s k ε : ℤ) :
    ∑ i : Bool, ∑ l ∈ D, (n i l : ℝ) • side x (c i) (c' i) (s + ε * l) k =
      side x (∑ i : Bool, ∑ l ∈ D, (n i l : ℝ) * x ^ (-ε * l) * c i)
        (∑ i : Bool, ∑ l ∈ D, (n i l : ℝ) * x ^ (ε * l) * c' i) s k := by
  ext <;> simp only [side, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_sum, sum_mul] <;> refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  · rw [show -(s + ε * l) = -s + -ε * l by ring, zadd hx]; ring
  · rw [zadd hx]; ring

/-- `κ = x^m + x^{-m}`. -/
def kap (x : ℝ) (m : ℕ) : ℝ := x ^ m + (x ^ m)⁻¹

lemma kap_sq_lt (hx : 1 < x) (hm : m ≠ 0) : kap x m ^ 2 < 4 * (x ^ m) ^ 2 := by
  have hX : 1 < x ^ m := one_lt_pow₀ hx hm
  have : (x ^ m)⁻¹ < x ^ m := (inv_lt_one_of_one_lt₀ hX).trans hX
  have h0 : 0 < kap x m := by unfold kap; positivity
  have : kap x m < 2 * x ^ m := by unfold kap; linarith
  nlinarith

/-- Each crossing contributes to the eigenvector relations, which keeps every cell positive. -/
lemma cross_pos {a b κ X Y u v : ℝ} (hκ : 0 < κ) (hκX : κ ^ 2 < 4 * X ^ 2)
    (ha : 0 < a) (hb : 0 < b) (hu : 2 * Y * a ≤ κ * u) (hv : 2 * Y * b ≤ κ * v) (hY : 0 < Y) :
    Y ^ 2 * (a * b) < X ^ 2 * (u * v) := by
  have h1 : (2 * Y * a) * (2 * Y * b) ≤ (κ * u) * (κ * v) :=
    mul_le_mul hu hv (by positivity) (le_trans (by positivity) hu)
  have hpos : 0 < u * v := by
    have : 0 < κ ^ 2 * (u * v) := lt_of_lt_of_le (by positivity) (h1.trans_eq (by ring))
    exact pos_of_mul_pos_right this (by positivity)
  nlinarith

variable {d : Datum}

lemma le_dsum (n : Bool → ℤ → ℕ) (ε : ℤ) (v : Bool → ℝ) (hx : 0 < x) (hv : ∀ i, 0 < v i)
    (i : Bool) {l : ℤ} (hl : l ∈ d.D) (hn : 2 ≤ n i l) :
    2 * x ^ (ε * l) * v i ≤ ∑ i : Bool, ∑ l ∈ d.D, (n i l : ℝ) * x ^ (ε * l) * v i := by
  have h0 : ∀ i l, 0 ≤ (n i l : ℝ) * x ^ (ε * l) * v i := fun i l => by
    have := hv i; positivity
  refine le_trans ?_ ((single_le_sum (f := fun l => (n i l : ℝ) * x ^ (ε * l) * v i)
    (fun l _ => h0 i l) hl).trans (single_le_sum
      (f := fun i => ∑ l ∈ d.D, (n i l : ℝ) * x ^ (ε * l) * v i)
      (fun i _ => sum_nonneg fun l _ => h0 i l) (mem_univ i)))
  have := hv i
  gcongr; exact_mod_cast hn

namespace Eig4
variable (E : Eig4 d x (kap x m))

/-- Bottom side of column `b` in round `k`. -/
def ex (b : CCyl) (k : ℤ) : Plane := side x (E.β b.1) (E.β' b.1) (b.2 + 2 * m * k) k
/-- Left side of row `a` in round `k`. -/
def ey (a : CCyl) (k : ℤ) : Plane := side x (E.α a.1) (E.α' a.1) (a.2 + m + 2 * m * k) k

/-- The shape with the given counters. -/
def shape (A B : ℤ → ℤ) : CoverShape := ⟨fun b => E.ex b (B b.2), fun a => E.ey a (A a.2)⟩

lemma ex_succ (hx : 0 < x) (A B : ℤ → ℤ) (b : CCyl) (k : ℤ)
    (hA : ∀ l ∈ d.D, A (b.2 + l) = k) :
    E.ex b (k + 1) = E.ex b k + ((-1 : ℤ) : ℝ) • colHol d (E.shape A B) b := by
  have : colHol d (E.shape A B) b = ∑ i : Bool, ∑ l ∈ d.D,
      (d.n i b.1 l : ℝ) • side x (E.α i) (E.α' i) (b.2 + 2 * m * k + m + 1 * l) k := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun l hl => ?_
    simp only [shape, ey, hA l hl]; congr 2; ring
  rw [this, sum_side hx]
  simp only [neg_mul, one_mul]
  have c1 := E.c1 b.1; have c2 := E.c2 b.1
  simp only [colSum, neg_mul, one_mul] at c1 c2
  rw [c1, c2, ex, ex, show b.2 + 2 * (m : ℤ) * (k + 1) = b.2 + 2 * m * k + 2 * m by ring,
    side_succ (m := m) hx]
  simp [kap, sub_eq_add_neg]

lemma ey_succ (hx : 0 < x) (A B : ℤ → ℤ) (a : CCyl) (k : ℤ)
    (hB : ∀ l ∈ d.D, B (a.2 - l) = k + 1) :
    E.ey a (k + 1) = E.ey a k + ((1 : ℤ) : ℝ) • rowHol d (E.shape A B) a := by
  have : rowHol d (E.shape A B) a = ∑ j : Bool, ∑ l ∈ d.D,
      (d.n a.1 j l : ℝ) • side x (E.β j) (E.β' j) (a.2 + m + 2 * m * k + m + -1 * l) (k + 1) := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
    simp only [shape, ex, hB l hl]; congr 2; ring
  rw [this, sum_side hx, side_neg]
  have r1 := E.r1 a.1; have r2 := E.r2 a.1
  simp only [rowSum] at r1 r2
  rw [neg_neg, r1, r2, ey, ey,
    show a.2 + m + 2 * (m : ℤ) * (k + 1) = a.2 + m + 2 * m * k + 2 * m by ring,
    side_succ (m := m) hx]
  simp [kap, sub_eq_add_neg]

lemma valid (hx : 1 < x) (hm : d.Below m) (A B : ℤ → ℤ)
    (h : ∀ l ∈ d.D, ∀ q, B q = A (q + l) ∨ B q = A (q + l) + 1) : (E.shape A B).Valid d := by
  intro i j l hl q
  have hx0 : 0 < x := by linarith
  have hl' := abs_lt.1 (hm l hl)
  have hκX : kap x m ^ 2 < 4 * (x ^ m) ^ 2 := kap_sq_lt hx (by omega)
  have hκ : 0 < kap x m := by unfold kap; positivity
  obtain ⟨a1, -, a2, -⟩ := E.pos i
  obtain ⟨-, b1, -, b2⟩ := E.pos j
  have hn := d.two_le i j l hl
  set k := A (q + l)
  simp only [shape, ex, ey]
  rcases h l hl q with e | e <;> rw [e]
  · rw [det_side hx0]
    refine mul_pos (by positivity) (sub_pos.2 ?_)
    have u := le_dsum (fun i l => d.n i j l) (-1) E.α hx0 (fun i => (E.pos i).1) i hl hn
    have v := le_dsum (fun j l => d.n i j l) (-1) E.β' hx0 (fun j => (E.pos j).2.2.2) j hl hn
    change _ ≤ colSum d x (-1) E.α j at u
    change _ ≤ rowSum d x (-1) E.β' i at v
    rw [E.c1] at u; rw [E.r2] at v
    have := cross_pos hκ hκX a1 b2 u v (by positivity)
    rw [show q + l + m + 2 * m * k - (q + 2 * m * k) = m + l by ring, zadd hx0, zpow_natCast]
    have hY : x ^ (-1 * l) * x ^ l = 1 := by rw [← zadd hx0]; simp
    have hp : 0 < (x ^ l) ^ 2 := by positivity
    have := mul_lt_mul_of_pos_right this hp
    calc E.β' j * E.α i = (x ^ (-1 * l) * x ^ l) ^ 2 * (E.α i * E.β' j) := by rw [hY]; ring
      _ = (x ^ (-1 * l)) ^ 2 * (E.α i * E.β' j) * (x ^ l) ^ 2 := by ring
      _ < _ := this
      _ = _ := by ring
  · rw [side_neg]
    have key := det_side hx0 (E.β j) (E.β' j) (E.α i) (E.α' i) (q + 2 * m * (k + 1))
      (q + l + m + 2 * m * k) k
    have u := le_dsum (fun i l => d.n i j l) 1 E.α' hx0 (fun i => (E.pos i).2.2.1) i hl hn
    have v := le_dsum (fun j l => d.n i j l) 1 E.β hx0 (fun j => (E.pos j).2.1) j hl hn
    change _ ≤ colSum d x 1 E.α' j at u
    change _ ≤ rowSum d x 1 E.β i at v
    rw [E.c2] at u; rw [E.r1] at v
    have := cross_pos hκ hκX a2 b1 u v (by positivity)
    rw [show q + l + m + 2 * m * k - (q + 2 * m * (k + 1)) = 1 * l + -(m : ℤ) by ring,
      zadd hx0, zpow_neg, zpow_natCast] at key
    have hX : 0 < (x ^ m) ^ 2 := by positivity
    have hneg : x ^ (q + 2 * m * (k + 1) - (q + l + m + 2 * m * k)) *
        (E.β j * E.α' i * (x ^ (1 * l) * (x ^ m)⁻¹) ^ 2 - E.β' j * E.α i) < 0 := by
      refine mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 ?_)
      rw [mul_pow, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ hX]
      linarith
    rw [← key] at hneg
    simp only [Prod.fst_neg, Prod.snd_neg]; linarith

lemma per (A B : ℤ → ℤ) (hA : ∀ r, A (r + 4 * m) = A r - 2) (hB : ∀ q, B (q + 4 * m) = B q - 2) :
    (E.shape A B).Periodic m := fun v => by
  simp only [shape, ex, ey, hA, hB]
  refine ⟨side_per _ _ _ _, ?_⟩
  rw [show v.2 + 4 * m + m = v.2 + m + 4 * m by ring]; exact side_per _ _ _ _

/-- Proposition 5.1. -/
def step (hx : 1 < x) (hm : d.Below m) : Step d m x :=
  have hx0 : 0 < x := by linarith
  have hl : ∀ l ∈ d.D, -(m : ℤ) < l ∧ l < m := fun l h => abs_lt.1 (hm l h)
  have hm0 : (0 : ℤ) < m := by have := hl 1 d.one_mem; omega
  { σ₀ := E.shape (ka m) (kb m)
    σ₁ := E.shape (ka m) fun q => kb m (q - 1)
    σ₂ := E.shape (fun r => ka m (r - 1)) fun q => kb m (q - 1)
    valid₀ := E.valid hx hm _ _ fun l h => near hm0 (hl l h)
    valid₁ := E.valid hx hm _ _ fun l h => near' hm0 (hl l h)
    valid₂ := E.valid hx hm _ _ fun l h => near'' hm0 (hl l h)
    per₀ := E.per _ _ (ka_add hm0) (kb_add hm0)
    per₁ := E.per _ _ (ka_add hm0) fun q => by
      rw [show q + 4 * m - 1 = q - 1 + 4 * m by ring, kb_add hm0]
    per₂ := E.per _ _ (fun r => by rw [show r + 4 * m - 1 = r - 1 + 4 * m by ring, ka_add hm0])
      fun q => by rw [show q + 4 * m - 1 = q - 1 + 4 * m by ring, kb_add hm0]
    ey₁ := rfl
    ex₁ := fun b => by
      by_cases h : kb m (b.2 - 1) = kb m b.2
      · exact ⟨0, by simp [shape, h]⟩
      · refine ⟨-1, ?_⟩
        have := E.ex_succ hx0 (ka m) (kb m) b _ fun l h' => kb_front hm0 (hl l h') h
        exact (congrArg (E.ex b) ((kb_pred hm0 b.2).resolve_left h)).trans this
    ex₂ := rfl
    ey₂ := fun a => by
      by_cases h : ka m (a.2 - 1) = ka m a.2
      · exact ⟨0, by simp [shape, h]⟩
      · refine ⟨1, ?_⟩
        have e := (ka_pred hm0 a.2).resolve_left h
        have := E.ey_succ hx0 (ka m) (fun q => kb m (q - 1)) a (ka m a.2) fun l h' =>
          (ka_front hm0 (hl l h') h).trans e
        exact (congrArg (E.ey a) e).trans this
    ex_shift := fun v => by
      simp only [shape, ex, add_sub_cancel_right]
      rw [add_right_comm]; exact side_shift hx0 _ _ _ _
    ey_shift := fun v => by
      simp only [shape, ey, add_sub_cancel_right]
      rw [show v.2 + 1 + m + 2 * m * ka m v.2 = v.2 + m + 2 * m * ka m v.2 + 1 by ring]
      exact side_shift hx0 _ _ _ _ }

end Eig4

theorem shapes : Fried.Full.Contract.Shapes := fun d m x p hm hx hp hs =>
  have hx0 : 0 < x := by linarith
  ⟨(eig4 (κ := kap x m) hx0 (by unfold kap; positivity) hp hs.1 hs.2).step hx hm⟩

end
end Fried.Full.Homology
