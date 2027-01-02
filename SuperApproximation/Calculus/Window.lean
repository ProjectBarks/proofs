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

public import SuperApproximation.Calculus.Lattice

/-!
# Windows over a family of components

A `Sys G ι` records, for each component `i`, the logarithm `lg i g` of the `i`-th component of
every element `g` of a subgroup `H`. `S.Fills Y C s e` says that `Y` fills the window `[s, e)`
on the components in `C`. The main result is `Sys.deepen`.
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Shared LieLat
open scoped commutatorElement

noncomputable section

/-! ### Word balls -/

section Ball
variable {G : Type*} [Group G] {A B : Set G} {C D : ℕ} {g h : G}

theorem ball_one : (1 : G) ∈ ball A C := one_mem_wordBall
theorem ball_of_mem (hg : g ∈ A) : g ∈ ball A 1 := mem_wordBall_of_mem hg le_rfl
theorem ball_mono (hAB : A ⊆ B) (hCD : C ≤ D) : ball A C ⊆ ball B D := wordBall_mono hAB hCD
theorem ball_le (hg : g ∈ ball A C) (hCD : C ≤ D) : g ∈ ball A D := ball_mono subset_rfl hCD hg
theorem ball_mul (hg : g ∈ ball A C) (hh : h ∈ ball A D) : g * h ∈ ball A (C + D) :=
  mul_mem_wordBall hg hh
theorem ball_inv (hg : g ∈ ball A C) : g⁻¹ ∈ ball A C := inv_mem_wordBall hg
theorem ball_ball : ball (ball A C) D ⊆ ball A (D * C) := wordBall_wordBall_subset
theorem ball_comm (hg : g ∈ ball A C) (hh : h ∈ ball A D) : ⁅g, h⁆ ∈ ball A (C + D + C + D) :=
  ball_mul (ball_mul (ball_mul hg hh) (ball_inv hg)) (ball_inv hh)
theorem ball_conj (hg : g ∈ ball A C) (hh : h ∈ ball A D) : g * h * g⁻¹ ∈ ball A (C + D + C) :=
  ball_mul (ball_mul hg hh) (ball_inv hg)
theorem ball_prod {n : ℕ} (f : Fin n → G) (hf : ∀ i, f i ∈ ball A C) :
    (List.ofFn f).prod ∈ ball A (n * C) := by
  have := list_prod_mem_wordBall (List.ofFn f) (C := C) (A := A) fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact hf i
  rwa [List.length_ofFn] at this

end Ball

theorem neg_lmul {p d : ℕ} [Fact p.Prime] {x y : PMat p d} (hx : Dp 2 x) (hy : Dp 2 y) :
    -lmul x y = lmul (-y) (-x) := by
  have h := dp_lmul le_rfl hx hy
  rw [← plog_pexp h.neg, show lmul (-y) (-x) = plog (pexp (-y) * pexp (-x)) from rfl]
  congr 1
  have e1 := pexp_neg_mul h
  rw [pexp_lmul hx hy] at e1
  calc _ = pexp (-lmul x y) * (pexp x * pexp y * (pexp (-y) * pexp (-x))) := by
        rw [mul_assoc (pexp x), ← mul_assoc (pexp y), pexp_mul_neg hy, one_mul, pexp_mul_neg hx,
          mul_one]
    _ = _ := by rw [← mul_assoc, e1, one_mul]

/-- A group seen through the logarithms of its components. -/
structure Sys (G ι : Type*) [Group G] where
  /-- The prime below each component. -/
  p : ι → ℕ
  [prime : ∀ i, Fact (p i).Prime]
  /-- The size of the matrices. -/
  d : ℕ
  /-- The Lie lattice of each component. -/
  lat : ∀ i, LieLat (p i) d
  /-- The subgroup of deep elements. -/
  H : Subgroup G
  /-- The depth of `H`. -/
  a : ι → ℤ
  /-- The depth beyond which nothing is required. -/
  m : ι → ℤ
  /-- The logarithm of the `i`-th component. -/
  lg : ∀ i, G → PMat (p i) d
  base : ∀ i, 2 * (lat i).ω ≤ a i
  lg_mem : ∀ i, ∀ g ∈ H, lg i g ∈ (lat i).F (a i)
  lg_mul : ∀ i, ∀ g ∈ H, ∀ h ∈ H, lg i (g * h) = lmul (lg i g) (lg i h)

attribute [instance] Sys.prime

namespace Sys
variable {G ι : Type*} [Group G] (S : Sys G ι)

/-- Families of vectors, one per component. -/
abbrev Vec := ∀ i, PMat (S.p i) S.d

variable {S} {i : ι} {g h : G} {s e b : ℤ} {Y Y' : Set G} {C C' : Set ι}

theorem dp_lg (hg : g ∈ S.H) : Dp 2 (S.lg i g) :=
  (F_dp (S.lg_mem i g hg)).mono (two_le (S.base i))

theorem base_of_le (hs : S.a i ≤ s) : 2 * (S.lat i).ω ≤ s := (S.base i).trans hs

theorem lg_one : S.lg i 1 = 0 := by
  have h1 := dp_lg (i := i) S.H.one_mem
  have := congrArg pexp (S.lg_mul i 1 S.H.one_mem 1 S.H.one_mem)
  rw [mul_one, pexp_lmul h1 h1] at this
  have h2 : pexp (S.lg i 1) = 1 := by
    have := congrArg (pexp (-S.lg i 1) * ·) this
    simp only [← mul_assoc, pexp_neg_mul h1, one_mul] at this
    exact this.symm
  rw [← plog_pexp h1, h2, plog_one]

theorem lg_inv (hg : g ∈ S.H) : S.lg i g⁻¹ = -S.lg i g := by
  have h1 := dp_lg (i := i) hg
  have h2 := dp_lg (i := i) (inv_mem hg)
  have := congrArg pexp (S.lg_mul i g hg g⁻¹ (inv_mem hg))
  rw [mul_inv_cancel, lg_one, pexp_zero, pexp_lmul h1 h2] at this
  have := congrArg (pexp (-S.lg i g) * ·) this
  simp only [← mul_assoc, pexp_neg_mul h1, one_mul, mul_one] at this
  rw [← plog_pexp h2, ← this, plog_pexp h1.neg]

theorem lg_conj (hg : g ∈ S.H) (hh : h ∈ S.H) : S.lg i (g * h * g⁻¹) = lad (S.lg i g) (S.lg i h) := by
  have h1 := dp_lg (i := i) hg
  have h2 := dp_lg (i := i) hh
  rw [S.lg_mul i _ (mul_mem hg hh) _ (inv_mem hg), lg_inv hg, S.lg_mul i _ hg _ hh, lmul,
    pexp_lmul h1 h2, ← pexp_lad h1 h2, plog_pexp (dp_lad h1 h2)]

theorem lg_comm (hg : g ∈ S.H) (hh : h ∈ S.H) : S.lg i ⁅g, h⁆ = lcomm (S.lg i g) (S.lg i h) := by
  rw [commutatorElement_def, S.lg_mul i _ (mul_mem (mul_mem hg hh) (inv_mem hg)) _ (inv_mem hh),
    lg_conj hg hh, lg_inv hh, lcomm]

theorem comm_mem {H : Subgroup G} (hg : g ∈ H) (hh : h ∈ H) : ⁅g, h⁆ ∈ H :=
  mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)

theorem lg_mul_sub (hs : S.a i ≤ s) (he : S.a i ≤ e) (hg : g ∈ S.H) (hh : h ∈ S.H)
    (h1 : S.lg i g ∈ (S.lat i).F s) (h2 : S.lg i h ∈ (S.lat i).F e) :
    S.lg i (g * h) - (S.lg i g + S.lg i h) ∈ (S.lat i).F (s + e - (S.lat i).ω) := by
  rw [S.lg_mul i g hg h hh]; exact lmul_sub (base_of_le hs) (base_of_le he) h1 h2

theorem lg_mul_mem (hs : S.a i ≤ s) (hg : g ∈ S.H) (hh : h ∈ S.H)
    (h1 : S.lg i g ∈ (S.lat i).F s) (h2 : S.lg i h ∈ (S.lat i).F s) :
    S.lg i (g * h) ∈ (S.lat i).F s := by
  rw [S.lg_mul i g hg h hh]; exact F_lmul (base_of_le hs) h1 h2

/-- The isometry property in the group. -/
theorem lg_inv_mul_mem_iff (hs : S.a i ≤ s) (hse : s ≤ e) (hg : g ∈ S.H) (hh : h ∈ S.H)
    (h1 : S.lg i g ∈ (S.lat i).F s) (h2 : S.lg i h ∈ (S.lat i).F s) :
    S.lg i (g⁻¹ * h) ∈ (S.lat i).F e ↔ S.lg i h - S.lg i g ∈ (S.lat i).F e := by
  rw [S.lg_mul i _ (inv_mem hg) h hh, lg_inv hg]
  exact lmul_neg_mem_iff (base_of_le hs) hse h1 h2

variable (S) in
/-- Elements of `H` whose components on `C` have depth at least `s`. -/
def deep (C : Set ι) (s : ι → ℤ) : Subgroup G where
  carrier := {g | g ∈ S.H ∧ ∀ i ∈ C, S.lg i g ∈ (S.lat i).F (max (s i) (S.a i))}
  one_mem' := ⟨one_mem _, fun i _ => by rw [lg_one]; exact zero_mem _⟩
  mul_mem' hg hh := ⟨mul_mem hg.1 hh.1, fun i hi =>
    lg_mul_mem (le_max_right _ _) hg.1 hh.1 (hg.2 i hi) (hh.2 i hi)⟩
  inv_mem' hg := ⟨inv_mem hg.1, fun i hi => by rw [lg_inv hg.1]; exact neg_mem (hg.2 i hi)⟩

theorem mem_deep {s : ι → ℤ} (hs : ∀ i ∈ C, S.a i ≤ s i) :
    g ∈ S.deep C s ↔ g ∈ S.H ∧ ∀ i ∈ C, S.lg i g ∈ (S.lat i).F (s i) := by
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [max_eq_left (hs i hi)]

theorem ball_subset_subgroup {H : Subgroup G} (hY : Y ⊆ H) (n : ℕ) : ball Y n ⊆ H := by
  rintro g ⟨l, -, hl, rfl⟩
  refine H.list_prod_mem fun a ha => (hl a ha).elim (@hY a) fun h => ?_
  simpa using inv_mem (hY h)

/-- Logarithms of products add up to first order. -/
theorem lg_list_prod (hs : S.a i ≤ s) (l : List G)
    (hl : ∀ g ∈ l, g ∈ S.H ∧ S.lg i g ∈ (S.lat i).F s) :
    l.prod ∈ S.H ∧ S.lg i l.prod ∈ (S.lat i).F s ∧
      S.lg i l.prod - (l.map (S.lg i)).sum ∈ (S.lat i).F (s + s - (S.lat i).ω) := by
  induction l with
  | nil => simp [lg_one]
  | cons g l ih =>
    obtain ⟨hg, hg'⟩ := hl g (by simp)
    obtain ⟨h1, h2, h3⟩ := ih fun g hg => hl g (by simp [hg])
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    refine ⟨mul_mem hg h1, lg_mul_mem hs hg h1 hg' h2, ?_⟩
    convert add_mem (lg_mul_sub hs hs hg h1 hg' h2) h3 using 1
    abel

theorem lg_prod {n : ℕ} (hs : S.a i ≤ s) (f : Fin n → G)
    (hf : ∀ j, f j ∈ S.H ∧ S.lg i (f j) ∈ (S.lat i).F s) :
    S.lg i (List.ofFn f).prod ∈ (S.lat i).F s ∧
      S.lg i (List.ofFn f).prod - ∑ j, S.lg i (f j) ∈ (S.lat i).F (s + s - (S.lat i).ω) := by
  have := (lg_list_prod hs (List.ofFn f) fun g hg => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg; exact hf j).2
  rwa [List.map_ofFn, List.sum_ofFn] at this

theorem prod_mem_H {n : ℕ} {f : Fin n → G} (hf : ∀ j, f j ∈ S.H) : (List.ofFn f).prod ∈ S.H :=
  S.H.list_prod_mem fun g hg => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg; exact hf j

/-! ### Filling -/

variable (S) in
/-- `Y` fills the window `[s, e)` on `C`: every family of targets in `p^(s i) L_i` is
approximated modulo `p^(e i) L_i` by the logarithms of one `y ∈ Y ∩ H` whose components on
`C` have depth at least `s`. -/
def Fills (Y : Set G) (C : Set ι) (s e : ι → ℤ) : Prop :=
  ∀ t : S.Vec, (∀ i ∈ C, t i ∈ (S.lat i).F (s i)) →
    ∃ y ∈ Y, y ∈ S.H ∧ ∀ i ∈ C, S.lg i y ∈ (S.lat i).F (s i) ∧ t i - S.lg i y ∈ (S.lat i).F (e i)

variable {s e s' e' : ι → ℤ}

theorem Fills.mono (h : S.Fills Y C s e) (hY : Y ⊆ Y') (hC : C' ⊆ C) (hs : ∀ i ∈ C', s i ≤ s' i)
    (he : ∀ i ∈ C', e' i ≤ e i) (hse : ∀ i ∈ C', s' i ≤ e i) : S.Fills Y' C' s' e' :=
  fun t ht => by
    classical
    obtain ⟨y, hy, hyH, hy'⟩ := h (fun i => if i ∈ C' then t i else 0) fun i _ => by
      split_ifs with hi
      · exact F_le (ht i hi) (hs i hi)
      · exact zero_mem _
    refine ⟨y, hY hy, hyH, fun i hi => ?_⟩
    have := (hy' i (hC hi)).2
    simp only [hi, ite_true] at this
    exact ⟨by simpa using sub_mem (ht i hi) (F_le this (hse i hi)), F_le this (he i hi)⟩

theorem Fills.subset (h : S.Fills Y C s e) (hY : Y ⊆ Y') : S.Fills Y' C s e := fun t ht => by
  obtain ⟨y, hy, h'⟩ := h t ht; exact ⟨y, hY hy, h'⟩

theorem Fills.restrict (h : S.Fills Y C s e) (hC : C' ⊆ C) : S.Fills Y C' s e := fun t ht => by
  classical
  obtain ⟨y, hy, hyH, hy'⟩ := h (fun i => if i ∈ C' then t i else 0) fun i _ => by
    split_ifs with hi
    · exact ht i hi
    · exact zero_mem _
  exact ⟨y, hy, hyH, fun i hi => by simpa [hi] using hy' i (hC hi)⟩

theorem Fills.weaken (h : S.Fills Y C s e) (he : ∀ i ∈ C, e' i ≤ e i) : S.Fills Y C s e' :=
  fun t ht => by
    obtain ⟨y, hy, hyH, hy'⟩ := h t ht
    exact ⟨y, hy, hyH, fun i hi => ⟨(hy' i hi).1, F_le (hy' i hi).2 (he i hi)⟩⟩

/-- Simultaneous choice of several approximating elements. -/
theorem Fills.choose {n : ℕ} (h : S.Fills Y C s e) (t : Fin n → S.Vec)
    (ht : ∀ j, ∀ i ∈ C, t j i ∈ (S.lat i).F (s i)) :
    ∃ y : Fin n → G, (∀ j, y j ∈ Y) ∧ (∀ j, y j ∈ S.H) ∧ ∀ j, ∀ i ∈ C,
      S.lg i (y j) ∈ (S.lat i).F (s i) ∧ t j i - S.lg i (y j) ∈ (S.lat i).F (e i) := by
  choose y hy hyH hy' using fun j => h (t j) (ht j)
  exact ⟨y, hy, hyH, hy'⟩

/-- Chaining two overlapping windows. -/
theorem Fills.mul (h : S.Fills Y C s e) (h' : S.Fills Y' C s' e') (ha : ∀ i ∈ C, S.a i ≤ s i)
    (h1 : ∀ i ∈ C, s i ≤ s' i) (h2 : ∀ i ∈ C, s' i ≤ e i) :
    S.Fills {z | ∃ y ∈ Y, ∃ y' ∈ Y', z = y * y'} C s e' := fun t ht => by
  obtain ⟨y, hy, hyH, hy'⟩ := h t ht
  have hr : ∀ i ∈ C, lmul (-S.lg i y) (t i) ∈ (S.lat i).F (s' i) := fun i hi =>
    (lmul_neg_mem_iff (base_of_le (ha i hi)) (h1 i hi) (hy' i hi).1 (ht i hi)).2
      (F_le (hy' i hi).2 (h2 i hi))
  obtain ⟨y', hy2, hy2H, hy2'⟩ := h' (fun i => lmul (-S.lg i y) (t i)) hr
  refine ⟨y * y', ⟨y, hy, y', hy2, rfl⟩, mul_mem hyH hy2H, fun i hi => ?_⟩
  have hm := lg_mul_mem (ha i hi) hyH hy2H (hy' i hi).1 (F_le (hy2' i hi).1 (h1 i hi))
  refine ⟨hm, ?_⟩
  rcases le_total (e' i) (s' i) with hle | hle
  · have := (lmul_neg_mem_iff (base_of_le (ha i hi)) (h1 i hi) (hy' i hi).1 (ht i hi)).1 (hr i hi)
    rw [S.lg_mul i y hyH y' hy2H]
    have := sub_mem (sub_mem this (hy2' i hi).1) (F_le (lmul_sub (base_of_le (ha i hi))
      (base_of_le ((ha i hi).trans (h1 i hi))) (hy' i hi).1 (hy2' i hi).1) (j := s' i)
      (by have := base_of_le (ha i hi); have := (S.lat i).ω_ge; omega))
    convert F_le this hle using 1
    abel
  · have hb := base_of_le ((ha i hi).trans (h1 i hi))
    have d1 := (F_dp (hy' i hi).1).mono (two_le (base_of_le (ha i hi)))
    have d2 := (F_dp (ht i hi)).mono (two_le (base_of_le (ha i hi)))
    have d3 := (F_dp (hy2' i hi).1).mono (two_le hb)
    have := (lmul_neg_mem_iff hb hle (hy2' i hi).1 (hr i hi)).2 (hy2' i hi).2
    refine (lmul_neg_mem_iff (base_of_le (ha i hi)) ((h1 i hi).trans hle) hm (ht i hi)).1 ?_
    rwa [S.lg_mul i y hyH y' hy2H, neg_lmul d1 d3, lmul_assoc d3.neg d1.neg d2]

end Sys

end

end Calculus
