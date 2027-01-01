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
/-! # Generic reductions modulo a test prime (Section 8) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace LayerExclusion.Gen

open Finset

variable {v : ℕ} [hv : Fact v.Prime]

/-- `hl l = (l + 2 + 1/l)/4`. -/
def hl (l : ZMod v) : ZMod v := (l + 2 + l⁻¹) / 4

theorem char_ne (h4 : v % 4 = 1) : ringChar (ZMod v) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

theorem four_ne (h4 : v % 4 = 1) : (4 : ZMod v) ≠ 0 := by
  intro h
  have : ((4 : ℕ) : ZMod v) = 0 := by exact_mod_cast h
  have h5 := hv.out.two_le
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 this)
  omega

theorem two_ne (h4 : v % 4 = 1) : (2 : ZMod v) ≠ 0 := fun h =>
  four_ne h4 (by linear_combination 2 * h)

theorem hl_inv (l : ZMod v) : hl l⁻¹ = hl l := by unfold hl; rw [inv_inv]; ring

theorem hl_eq_iff (h4 : v % 4 = 1) {l m : ZMod v} (hl0 : l ≠ 0) (hm0 : m ≠ 0) :
    hl l = hl m ↔ l = m ∨ l = m⁻¹ := by
  constructor
  · intro h
    unfold hl at h
    rw [div_left_inj' (four_ne h4)] at h
    have : (l - m) * (l * m - 1) = 0 := by
      have e1 := mul_inv_cancel₀ hl0
      have e2 := mul_inv_cancel₀ hm0
      linear_combination l * m * h - m * e1 + l * e2
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h))
  · rintro (rfl | rfl)
    exacts [rfl, hl_inv m]

/-- `l` is a unit with `l² ≠ 1`. -/
def Adm (l : ZMod v) : Prop := l ≠ 0 ∧ l ^ 2 ≠ 1

theorem Adm.inv {l : ZMod v} (h : Adm l) : Adm l⁻¹ :=
  ⟨inv_ne_zero h.1, by rw [inv_pow, Ne, inv_eq_one]; exact h.2⟩

theorem Adm.ne_inv {l : ZMod v} (h : Adm l) : l ≠ l⁻¹ := fun e =>
  h.2 (by rw [sq]; nth_rw 2 [e]; exact mul_inv_cancel₀ h.1)

theorem qc_inv (l : ZMod v) : quadraticChar (ZMod v) l⁻¹ = quadraticChar (ZMod v) l := by
  by_cases h : l = 0
  · simp [h]
  have h1 : quadraticChar (ZMod v) l * quadraticChar (ZMod v) l⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h, map_one]
  rcases quadraticChar_dichotomy h with h2 | h2 <;> rw [h2] at h1 ⊢ <;> linarith

theorem qc_neg_one (h4 : v % 4 = 1) : quadraticChar (ZMod v) (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).2
    (ZMod.exists_sq_eq_neg_one_iff.2 (by omega))

/-- The triple `(l₀, l₁, l₂)` is generic. -/
structure GenT (l : Fin 3 → ZMod v) : Prop where
  adm : ∀ i, Adm (l i)
  inj : Function.Injective fun i => hl (l i)
  sq : ∃ i, quadraticChar (ZMod v) (l i) = 1
  nsq : ∃ i, quadraticChar (ZMod v) (l i) = -1

/-- The six eigenvalues are distinct. -/
theorem GenT.distinct (h4 : v % 4 = 1) {l : Fin 3 → ZMod v} (h : GenT l) :
    Function.Injective fun p : Fin 3 × Bool => if p.2 then (l p.1)⁻¹ else l p.1 := by
  have key : ∀ p : Fin 3 × Bool, hl (if p.2 then (l p.1)⁻¹ else l p.1) = hl (l p.1) := by
    rintro ⟨i, _ | _⟩ <;> simp [hl_inv]
  rintro ⟨i, a⟩ ⟨j, b⟩ e
  simp only at e
  obtain rfl : i = j := h.inj (by
    have := congrArg hl e
    rwa [key (i, a), key (j, b)] at this)
  cases a <;> cases b <;> simp at e
  · rfl
  · exact absurd e (h.adm i).ne_inv
  · exact absurd e.symm (h.adm i).ne_inv
  · rfl

theorem one_ne_neg (h4 : v % 4 = 1) : (1 : ZMod v) ≠ -1 := fun h =>
  two_ne h4 (by linear_combination h)

theorem aux_no_neg (h4 : v % 4 = 1) {u : ℕ} (hu : Odd u) (r : ℕ) :
    ∀ (x y : ZMod v) (k : ℕ), x ^ (2 ^ r * u) = 1 → y ^ (2 ^ r * u) = -1 →
      x ^ k = -1 → y ^ k = -1 → False := by
  induction r with
  | zero =>
    intro x y k hx _ hxk _
    have : (x ^ k) ^ u = (x ^ u) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    simp only [pow_zero, one_mul] at hx
    rw [hxk, hx, one_pow, hu.neg_one_pow] at this
    exact one_ne_neg h4 this.symm
  | succ r ih =>
    intro x y k hx hy hxk hyk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ho
    · refine ih (x ^ 2) (y ^ 2) m ?_ ?_ ?_ ?_
      · rw [← pow_mul, ← hx]; ring_nf
      · rw [← pow_mul, ← hy]; ring_nf
      · rw [← pow_mul, two_mul, hxk]
      · rw [← pow_mul, two_mul, hyk]
    · have : (y ^ k) ^ (2 ^ (r + 1) * u) = (y ^ (2 ^ (r + 1) * u)) ^ k := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      have he : Even (2 ^ (r + 1) * u) := (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right _
      rw [hyk, hy, ho.neg_one_pow, he.neg_one_pow] at this
      exact one_ne_neg h4 this

/-- No power is `-1`. -/
theorem GenT.no_neg (h4 : v % 4 = 1) {l : Fin 3 → ZMod v} (h : GenT l) (k : ℕ) :
    ¬ ∀ i, l i ^ k = -1 := by
  intro hk
  obtain ⟨i, hi⟩ := h.sq
  obtain ⟨j, hj⟩ := h.nsq
  have ei := (quadraticChar_one_iff_isSquare (h.adm i).1).1 hi
  have ej := quadraticChar_neg_one_iff_not_isSquare.1 hj
  rw [ZMod.euler_criterion v (h.adm i).1] at ei
  rw [ZMod.euler_criterion v (h.adm j).1] at ej
  have hf : (l j ^ (v / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show v / 2 * 2 = v - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (h.adm j).1
  replace ej := (sq_eq_one_iff.1 hf).resolve_left ej
  obtain ⟨r, u, hu, hru⟩ := Nat.exists_eq_two_pow_mul_odd (n := v / 2) (by
    have := hv.out.two_le; omega)
  rw [hru] at ei ej
  exact aux_no_neg h4 hu r _ _ k ei ej (hk i) (hk j)

/-- If `e₀ e₁ e₂ = 1` and some `eᵢ` is a nonsquare, two of the squares differ. -/
theorem exists_sq_ne (h4 : v % 4 = 1) {e : Fin 3 → ZMod v} (he : e 0 * e 1 * e 2 = 1)
    (hn : ∃ i, ¬ IsSquare (e i)) : ∃ i j, e i ^ 2 ≠ e j ^ 2 := by
  by_contra hno
  push Not at hno
  have hne : ∀ i, e i ≠ 0 := by
    have : e 0 ≠ 0 ∧ e 1 ≠ 0 ∧ e 2 ≠ 0 := by
      have h : e 0 * e 1 * e 2 ≠ 0 := by rw [he]; exact one_ne_zero
      simpa [and_assoc] using h
    intro i; fin_cases i
    exacts [this.1, this.2.1, this.2.2]
  have same : ∀ i j, quadraticChar (ZMod v) (e i) = quadraticChar (ZMod v) (e j) := by
    intro i j
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hno i j) with h | h
    · rw [h]
    · rw [h, ← neg_one_mul, map_mul, qc_neg_one h4, one_mul]
  have hp := congrArg (quadraticChar (ZMod v)) he
  rw [map_mul, map_mul, map_one, same 1 0, same 2 0] at hp
  obtain ⟨i, hi⟩ := hn
  rw [← quadraticChar_neg_one_iff_not_isSquare, same i 0] at hi
  rw [hi] at hp; norm_num at hp

/-! ### Counting -/

/-- Coefficients `(A, B, C)` of `(z - w₀)(z - w₁)(z - w₂) = z³ - A z² + B z - C`. -/
def coef (w : Fin 3 → ZMod v) : ZMod v × ZMod v × ZMod v :=
  (w 0 + w 1 + w 2, w 0 * w 1 + w 0 * w 2 + w 1 * w 2, w 0 * w 1 * w 2)

/-- Evaluation of `z³ - A z² + B z - C`. -/
def ev (f : ZMod v × ZMod v × ZMod v) (z : ZMod v) : ZMod v :=
  z ^ 3 - f.1 * z ^ 2 + f.2.1 * z - f.2.2

theorem ev_coef (w : Fin 3 → ZMod v) (z : ZMod v) :
    ev (coef w) z = (z - w 0) * (z - w 1) * (z - w 2) := by
  simp only [ev, coef]; ring

theorem ev_coef_eq_zero {w : Fin 3 → ZMod v} {z : ZMod v} : ev (coef w) z = 0 ↔ ∃ i, z = w i := by
  rw [ev_coef]
  simp only [mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

/-- The coefficients of the cubic attached to `l`. -/
def coefL (l : Fin 3 → ZMod v) : ZMod v × ZMod v × ZMod v := coef fun i => hl (l i) - 1

/-- `f` is generic modulo `v`. -/
def Generic (f : ZMod v × ZMod v × ZMod v) : Prop := ∃ l, GenT l ∧ coefL l = f

open Classical in
/-- Representatives of `{l, l⁻¹}` of sign `c`. -/
noncomputable def reps (v : ℕ) [Fact v.Prime] (c : ℤ) : Finset (ZMod v) :=
  univ.filter fun l => Adm l ∧ quadraticChar (ZMod v) l = c ∧ l.val < l⁻¹.val

theorem mem_reps {c : ℤ} {l : ZMod v} :
    l ∈ reps v c ↔ Adm l ∧ quadraticChar (ZMod v) l = c ∧ l.val < l⁻¹.val := by
  simp [reps]

open Classical in
theorem card_sign (h4 : v % 4 = 1) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    v - 1 ≤ 2 * (univ.filter fun l : ZMod v => quadraticChar (ZMod v) l = c).card := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (char_ne h4)
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hsplit : ∀ l : ZMod v, l ≠ 0 → quadraticChar (ZMod v) l = 1 ∨
      quadraticChar (ZMod v) l = -1 := fun l hl => quadraticChar_dichotomy hl
  have heq : (univ.filter fun l : ZMod v => quadraticChar (ZMod v) l = 1).card =
      (univ.filter fun l : ZMod v => quadraticChar (ZMod v) l = -1).card := by
    refine card_nbij' (a * ·) (a⁻¹ * ·) ?_ ?_ ?_ ?_
    · intro l hl; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hl ⊢
      rw [map_mul, ha, hl]; rfl
    · intro l hl; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hl ⊢
      rw [map_mul, qc_inv, ha, hl]; rfl
    · intro l _; simp [ha0]
    · intro l _; simp [ha0]
  have htot : (univ.filter fun l : ZMod v => l ≠ 0).card ≤
      (univ.filter fun l : ZMod v => quadraticChar (ZMod v) l = 1).card +
      (univ.filter fun l : ZMod v => quadraticChar (ZMod v) l = -1).card := by
    refine (card_le_card fun l hl => ?_).trans (card_union_le _ _)
    simpa using hsplit l (mem_filter.1 hl).2
  have : (univ.filter fun l : ZMod v => l ≠ 0).card = v - 1 := by
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  rcases hc with rfl | rfl <;> omega

open Classical in
theorem card_reps (h4 : v % 4 = 1) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    v - 5 ≤ 4 * (reps v c).card := by
  have h1 := card_sign h4 hc
  have hsub : (univ.filter fun l : ZMod v => quadraticChar (ZMod v) l = c) ⊆
      reps v c ∪ (reps v c).image (·⁻¹) ∪ {1, -1} := by
    intro l hl
    have hl := (mem_filter.1 hl).2
    have hl0 : l ≠ 0 := by rintro rfl; simp at hl; omega
    by_cases h2 : l ^ 2 = 1
    · have : l = 1 ∨ l = -1 := sq_eq_one_iff.1 h2
      rcases this with h | h <;> simp [h]
    have hadm : Adm l := ⟨hl0, h2⟩
    rcases lt_or_gt_of_ne (fun e => hadm.ne_inv (ZMod.val_injective v e)) with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_reps.2 ⟨hadm, hl, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨l⁻¹,
        mem_reps.2 ⟨hadm.inv, by rwa [qc_inv], by rwa [inv_inv]⟩, inv_inv l⟩))
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  have h5 := card_union_le (reps v c) ((reps v c).image (·⁻¹))
  have h6 := card_image_le (s := reps v c) (f := (·⁻¹))
  have h7 := card_le_two (a := (1 : ZMod v)) (b := -1)
  omega

theorem reps_inj (h4 : v % 4 = 1) {c c' : ℤ} {l m : ZMod v} (hl' : l ∈ reps v c)
    (hm : m ∈ reps v c') (h : hl l = hl m) : l = m := by
  rw [mem_reps] at hl' hm
  rcases (hl_eq_iff h4 hl'.1.1 hm.1.1).1 h with h | rfl
  · exact h
  · rw [inv_inv] at hl'; omega

/-- All representatives. -/
noncomputable def repsAll (v : ℕ) [Fact v.Prime] : Finset (ZMod v) := reps v 1 ∪ reps v (-1)

theorem mem_repsAll {l : ZMod v} : l ∈ repsAll v ↔ ∃ c, (c = 1 ∨ c = -1) ∧ l ∈ reps v c := by
  simp only [repsAll, mem_union]
  constructor
  · rintro (h | h)
    exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, h⟩]
  · rintro ⟨c, rfl | rfl, h⟩
    exacts [Or.inl h, Or.inr h]

theorem all_inj (h4 : v % 4 = 1) {l m : ZMod v} (hl' : l ∈ repsAll v) (hm : m ∈ repsAll v)
    (h : hl l = hl m) : l = m := by
  obtain ⟨_, -, hl'⟩ := mem_repsAll.1 hl'
  obtain ⟨_, -, hm⟩ := mem_repsAll.1 hm
  exact reps_inj h4 hl' hm h

theorem all_of {c : ℤ} (hc : c = 1 ∨ c = -1) {l : ZMod v} (h : l ∈ reps v c) : l ∈ repsAll v :=
  mem_repsAll.2 ⟨c, hc, h⟩

theorem cross {a b : ZMod v} (ha : a ∈ reps v 1) (hb : b ∈ reps v (-1)) : a ≠ b := by
  rintro rfl
  have := (mem_reps.1 ha).2.1; have := (mem_reps.1 hb).2.1; omega

/-- Triples used for counting: a square, a nonsquare and a third representative. -/
noncomputable def trips (v : ℕ) [Fact v.Prime] : Finset (ZMod v × ZMod v × ZMod v) :=
  (reps v 1 ×ˢ reps v (-1) ×ˢ repsAll v).filter fun p => p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1

/-- A triple as a function. -/
def tf (p : ZMod v × ZMod v × ZMod v) : Fin 3 → ZMod v := ![p.1, p.2.1, p.2.2]

theorem mem_trips {p : ZMod v × ZMod v × ZMod v} : p ∈ trips v ↔
    (p.1 ∈ reps v 1 ∧ p.2.1 ∈ reps v (-1) ∧ p.2.2 ∈ repsAll v) ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1 := by
  simp [trips]

theorem tf_mem {p : ZMod v × ZMod v × ZMod v} (hp : p ∈ trips v) (i : Fin 3) :
    tf p i ∈ repsAll v := by
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := mem_trips.1 hp
  fin_cases i
  exacts [all_of (Or.inl rfl) h0, all_of (Or.inr rfl) h1, h2]

theorem genT_of_trips (h4 : v % 4 = 1) {p : ZMod v × ZMod v × ZMod v} (hp : p ∈ trips v) :
    GenT (tf p) := by
  obtain ⟨⟨h0, h1, h2⟩, n0, n1⟩ := mem_trips.1 hp
  have n01 := cross h0 h1
  refine ⟨fun i => ?_, fun i j h => ?_, ⟨0, (mem_reps.1 h0).2.1⟩, ⟨1, (mem_reps.1 h1).2.1⟩⟩
  · obtain ⟨_, -, h⟩ := mem_repsAll.1 (tf_mem hp i); exact (mem_reps.1 h).1
  · have h := all_inj h4 (tf_mem hp i) (tf_mem hp j) h
    fin_cases i <;> fin_cases j <;> simp [tf] at h ⊢ <;>
      first | exact n01 h | exact n01 h.symm | exact n0 h | exact n0 h.symm |
        exact n1 h | exact n1 h.symm

theorem root_mem (h4 : v % 4 = 1) {p q : ZMod v × ZMod v × ZMod v} (hp : p ∈ trips v)
    (hq : q ∈ trips v) (h : coefL (tf p) = coefL (tf q)) (i : Fin 3) :
    tf p i = q.1 ∨ tf p i = q.2.1 ∨ tf p i = q.2.2 := by
  have : ev (coefL (tf q)) (hl (tf p i) - 1) = 0 := by
    rw [← h]; exact ev_coef_eq_zero.2 ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := ev_coef_eq_zero.1 this
  have := all_inj h4 (tf_mem hp i) (tf_mem hq j) (sub_left_injective hj)
  rw [this]; fin_cases j <;> simp [tf]

open Classical in
/-- The generic cubics modulo `v`. -/
noncomputable def genSet (v : ℕ) [Fact v.Prime] : Finset (ZMod v × ZMod v × ZMod v) :=
  univ.filter Generic

theorem mem_genSet {f : ZMod v × ZMod v × ZMod v} : f ∈ genSet v ↔ Generic f := by
  simp [genSet]

/-- At least `v³/100` of the monic cubics modulo `v` are generic. -/
theorem le_card_genSet (h4 : v % 4 = 1) (hv' : 1000 < v) : v ^ 3 ≤ 100 * (genSet v).card := by
  have hA := card_reps h4 (Or.inl rfl)
  have hB := card_reps h4 (Or.inr rfl)
  have hfib : (trips v).card ≤ 2 * ((trips v).image fun p => coefL (tf p)).card := by
    refine card_le_mul_card_image _ 2 fun f hf => ?_
    obtain ⟨⟨a, b, c⟩, hq, rfl⟩ := mem_image.1 hf
    refine (card_le_card (t := {(a, b, c), if c ∈ reps v 1 then (c, b, a) else (a, c, b)}) fun p hp => ?_).trans
      card_le_two
    obtain ⟨hp, hpq⟩ := mem_filter.1 hp
    obtain ⟨x, y, z⟩ := p
    obtain ⟨⟨p0, p1, p2⟩, n0, n1⟩ := mem_trips.1 hp
    obtain ⟨⟨q0, q1, q2⟩, -⟩ := mem_trips.1 hq
    simp only at p0 p1 p2 n0 n1 q0 q1 q2
    have r0 : x = a ∨ x = b ∨ x = c := root_mem h4 hp hq hpq 0
    have r1 : y = a ∨ y = b ∨ y = c := root_mem h4 hp hq hpq 1
    have r2 : z = a ∨ z = b ∨ z = c := root_mem h4 hp hq hpq 2
    have nxy := cross p0 p1
    have e1 : x ≠ b := fun h => cross p0 q1 h
    have e2 : y ≠ a := fun h => cross q0 p1 h.symm
    by_cases hc : c ∈ reps v 1
    · have e3 : y ≠ c := fun h => cross hc p1 h.symm
      simp only [hc, if_true, mem_insert, mem_singleton, Prod.mk.injEq]
      rcases r0 with rfl | rfl | rfl <;> rcases r1 with rfl | rfl | rfl <;>
        rcases r2 with rfl | rfl | rfl <;> simp_all
    · have e3 : x ≠ c := fun h => hc (h ▸ p0)
      simp only [hc, if_false, mem_insert, mem_singleton, Prod.mk.injEq]
      rcases r0 with rfl | rfl | rfl <;> rcases r1 with rfl | rfl | rfl <;>
        rcases r2 with rfl | rfl | rfl <;> simp_all
  have hsub : ((trips v).image fun p => coefL (tf p)) ⊆ genSet v := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hf
    exact mem_genSet.2 ⟨_, genT_of_trips h4 hp, rfl⟩
  have hle := card_le_card hsub
  have hdisj : Disjoint (reps v 1) (reps v (-1)) :=
    disjoint_left.2 fun _ ha hb => cross ha hb rfl
  have hAll : (repsAll v).card = (reps v 1).card + (reps v (-1)).card := card_union_of_disjoint hdisj
  have htr : (reps v 1).card * ((reps v (-1)).card * (repsAll v).card) ≤
      (trips v).card + 2 * ((reps v 1).card * (reps v (-1)).card) := by
    have := card_filter_add_card_filter_not
      (s := reps v 1 ×ˢ reps v (-1) ×ˢ repsAll v) (fun p => p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1)
    rw [card_product, card_product] at this
    rw [← this]
    refine Nat.add_le_add le_rfl ?_
    rw [mul_comm, ← card_product, ← card_range 2, ← card_product]
    refine (card_le_card (t := ((reps v 1 ×ˢ reps v (-1)) ×ˢ range 2).image
      fun p => (p.1.1, p.1.2, if p.2 = 0 then p.1.1 else p.1.2)) ?_).trans card_image_le
    rintro ⟨a, b, c⟩ hp
    simp only [mem_filter, mem_product, not_and_or, not_not] at hp
    obtain ⟨⟨ha, hb, -⟩, h | h⟩ := hp <;> subst h
    · exact mem_image.2 ⟨((c, b), 0), by simp [ha, hb], by simp⟩
    · exact mem_image.2 ⟨((a, c), 1), by simp [ha, hb], by simp⟩
  set A := (reps v 1).card
  set B := (reps v (-1)).card
  rw [hAll] at htr
  have e1 : 10 * v ≤ 41 * A := by omega
  have e2 : 10 * v ≤ 41 * B := by omega
  have h1 : 100 * (A * (B * (A + B))) ≤ 101 * (trips v).card := by
    have : 202 * (A * B) ≤ A * (B * (A + B)) := by
      calc 202 * (A * B) = A * (B * 202) := by ring
        _ ≤ _ := by gcongr; omega
    omega
  have h2 : 2000 * v ^ 3 ≤ 41 ^ 3 * (A * (B * (A + B))) := by
    have e3 : 20 * v ≤ 41 * (A + B) := by omega
    calc 2000 * v ^ 3 = (10 * v) * ((10 * v) * (20 * v)) := by ring
      _ ≤ (41 * A) * ((41 * B) * (41 * (A + B))) := by gcongr
      _ = _ := by ring
  omega

end LayerExclusion.Gen
end
