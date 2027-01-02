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

public import SuperApproximation.SumProduct.Place
public import SuperApproximation.SumProduct.Expr
public import SuperApproximation.SumProduct.Frame

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Real (exp log)

/-! # The setting of the core argument -/

/-- A family of places with weights and a finite family of normalized points. The predicate
`Rl n m v` says that `v` is realized, after rescaling by `c ^ n`, by an expression. -/
structure Sys (ι Ω E : Type) [CommRing E] where
  P : ι → Pl
  u : ι → ℕ
  y : Ω → ∀ i, (P i).L
  int : ∀ ω i, (P i).V.D 0 (y ω i)
  A : Set E
  ev : ∀ i, E →+* (P i).L
  c : ∀ i, (P i).L
  atom : Ω → E
  atom_mem : ∀ ω, atom ω ∈ A
  atom_ev : ∀ ω ω' i, ev i (atom ω - atom ω') = c i * (y ω i - y ω' i)

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] (S : Sys ι Ω E)

/-- Global scalars. -/
abbrev Gl : Type := ∀ i, (S.P i).L

/-- Global vectors. -/
abbrev GV (k : ℕ) : Type := ∀ i, Fin k → (S.P i).L

/-- The valuation. -/
abbrev V (i : ι) : VF (S.P i).L := (S.P i).V

/-- Weight. -/
def w (i : ι) : ℝ := S.u i * log (S.P i).p

/-- Weight of a set. -/
def wt (J : Finset ι) : ℝ := ∑ i ∈ J, S.w i

theorem w_nonneg (i : ι) : 0 ≤ S.w i :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
theorem wt_nonneg (J : Finset ι) : 0 ≤ S.wt J := sum_nonneg fun i _ => S.w_nonneg i
theorem wt_mono {J J' : Finset ι} (h : J ⊆ J') : S.wt J ≤ S.wt J' :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => S.w_nonneg i
theorem wt_split (J : Finset ι) (Q : ι → Prop) :
    S.wt {i ∈ J | Q i} + S.wt {i ∈ J | ¬ Q i} = S.wt J := sum_filter_add_sum_filter_not _ _ _

/-- `n` units in steps of the valuation. -/
def un (n : ℕ) (i : ι) : ℕ := (S.P i).e * (n * S.u i)

theorem un_mul_lp (n : ℕ) (i : ι) : S.un n i * (S.P i).lp = n * S.w i := by
  rw [un, w]; push_cast; rw [← (S.P i).e_mul_lp]; ring

/-- Logarithmic size of a depth vector. -/
def len (n : ι → ℕ) : ℝ := ∑ i, n i * (S.P i).lp

/-- Non-concentration in boxes. -/
def NC (β : ℝ) (N : ι → ℕ) : Prop :=
  ∀ (n : ι → ℕ) (b : S.Gl), (∀ i, n i ≤ N i) →
    (#{ω | ∀ i, (S.V i).D (n i) (S.y ω i - b i)} : ℝ) ≤ exp (-β * S.len n) * Fintype.card Ω

variable {S}

theorem NC.one {β : ℝ} {N : ι → ℕ} (h : S.NC β N) (i : ι) {n : ℕ} (hn : n ≤ N i)
    (b : (S.P i).L) :
    (#{ω | (S.V i).D n (S.y ω i - b)} : ℝ) ≤ exp (-β * (n * (S.P i).lp)) * Fintype.card Ω := by
  have := h (Pi.single i n) (Pi.single i b) fun j => by
    by_cases e : j = i
    · subst e; simpa using hn
    · simp [e]
  have e1 : S.len (Pi.single i n) = n * (S.P i).lp := by
    rw [len, sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
  rw [e1] at this
  refine le_trans (le_of_eq ?_) this
  congr 2
  refine filter_congr fun ω _ => ⟨fun h j => ?_, fun h => by simpa using h i⟩
  by_cases e : j = i
  · subst e; simpa using h
  · simp only [Pi.single_eq_of_ne e, Nat.cast_zero, sub_zero]
    exact S.int ω j

variable (S)

/-! ### Realizable scalars -/

/-- `v`, rescaled by `c ^ n`, is the value of an expression of degree `n` and size `m`. -/
def Rl (n m : ℕ) (v : S.Gl) : Prop := ∃ e, Ex S.A n m e ∧ ∀ i, S.ev i e = S.c i ^ n * v i

/-- Every coordinate is realizable. -/
def RlV {k : ℕ} (n m : ℕ) (v : S.GV k) : Prop := ∀ j, S.Rl n m fun i => v i j

namespace Rl
variable {S} {n n' m m' : ℕ} {v v' : S.Gl}

theorem diff (ω ω' : Ω) : S.Rl 1 1 (S.y ω - S.y ω') :=
  ⟨_, Ex.of_mem (S.atom_mem ω) (S.atom_mem ω'), fun i => by rw [S.atom_ev, pow_one]; rfl⟩
theorem zero : S.Rl n m 0 := ⟨0, Ex.zero, by simp⟩
theorem le (h : S.Rl n m v) (hm : m ≤ m') : S.Rl n m' v :=
  let ⟨e, h1, h2⟩ := h; ⟨e, h1.le hm, h2⟩
theorem cast (h : S.Rl n m v) (hn : n = n') (hm : m ≤ m') : S.Rl n' m' v := hn ▸ h.le hm
theorem add (h : S.Rl n m v) (h' : S.Rl n m' v') : S.Rl n (m + m') (v + v') := by
  obtain ⟨e, h1, h2⟩ := h; obtain ⟨e', h1', h2'⟩ := h'
  exact ⟨_, h1.add h1', fun i => by simp [h2, h2', mul_add]⟩
theorem sub (h : S.Rl n m v) (h' : S.Rl n m' v') : S.Rl n (m + m') (v - v') := by
  obtain ⟨e, h1, h2⟩ := h; obtain ⟨e', h1', h2'⟩ := h'
  exact ⟨_, h1.sub h1', fun i => by simp [h2, h2', mul_sub]⟩
theorem mul (h : S.Rl n m v) (h' : S.Rl n' m' v') : S.Rl (n + n') (2 * m * m') (v * v') := by
  obtain ⟨e, h1, h2⟩ := h; obtain ⟨e', h1', h2'⟩ := h'
  exact ⟨_, h1.mul h1', fun i => by simp only [map_mul, h2, h2', pow_add, Pi.mul_apply]; ring⟩
theorem ite (Q : Prop) (h : S.Rl n m v) : S.Rl n m (if Q then v else 0) := by
  split_ifs
  exacts [h, zero]

theorem exists_fam {κ : Type*} {f : κ → S.Gl} {d w : κ → ℕ} (h : ∀ j, S.Rl (d j) (w j) (f j)) :
    ∃ e : κ → E, (∀ j, Ex S.A (d j) (w j) (e j)) ∧ ∀ j i, S.ev i (e j) = S.c i ^ d j * f j i := by
  choose e h1 h2 using h
  exact ⟨e, h1, h2⟩

theorem sum {κ : Type*} [Fintype κ] (f : κ → S.Gl) (h : ∀ j, S.Rl n m (f j)) :
    S.Rl n (Fintype.card κ * m) (∑ j, f j) := by
  obtain ⟨e, h1, h2⟩ := exists_fam h
  exact ⟨_, Ex.fsum e h1, fun i => by simp [h2, mul_sum]⟩

/-- The size of a volume. -/
def volW {r : ℕ} (k : ℕ) (w : Fin (r + 1) → ℕ) : ℕ := Ex.detW fun j => k * (2 * 1 * w j)

theorem gvol {k r : ℕ} (C Y : Fin (r + 1) → S.GV k) (d w : Fin (r + 1) → ℕ)
    (hC : ∀ j, S.RlV 1 1 (C j)) (hY : ∀ j, S.RlV (d j) (w j) (Y j)) :
    S.Rl (∑ j, (1 + d j)) (volW k w) fun i => vol (fun j => C j i) (fun j => Y j i) := by
  choose eC hC1 hC2 using fun j => exists_fam (hC j)
  choose eY hY1 hY2 using fun j => exists_fam (hY j)
  refine ⟨vol eC eY, ?_, fun i => ?_⟩
  · rw [vol, ← Matrix.det_transpose]
    exact Ex.det _ (fun j => 1 + d j) (fun j => k * (2 * 1 * w j)) fun a j => by
      have := Ex.fsum (fun l => eC a l * eY j l) fun l => (hC1 a l).mul (hY1 j l)
      rwa [Fintype.card_fin] at this
  · rw [map_vol, ← prod_pow_eq_pow_sum]
    unfold vol
    rw [← Matrix.det_mul_column]
    congr 1; ext j a
    simp only [gram, Matrix.of_apply, hC2, hY2, dotProduct, mul_sum]
    exact sum_congr rfl fun l _ => by ring

end Rl

namespace RlV
variable {S} {k n m m' : ℕ} {v v' : S.GV k}
theorem add (h : S.RlV n m v) (h' : S.RlV n m' v') : S.RlV n (m + m') (v + v') :=
  fun j => (h j).add (h' j)
theorem sub (h : S.RlV n m v) (h' : S.RlV n m' v') : S.RlV n (m + m') (v - v') :=
  fun j => (h j).sub (h' j)
theorem le (h : S.RlV n m v) (hm : m ≤ m') : S.RlV n m' v := fun j => (h j).le hm
end RlV

end Sys

/-! ### Averaging -/

/-- The proportion of points satisfying `Q`. -/
def fr {X : Type*} [Fintype X] (Q : X → Prop) : ℝ := #{x | Q x} / Fintype.card X

theorem fr_nonneg {X : Type*} [Fintype X] (Q : X → Prop) : 0 ≤ fr Q := by unfold fr; positivity

theorem fr_mono {X : Type*} [Fintype X] {Q Q' : X → Prop} (h : ∀ x, Q x → Q' x) : fr Q ≤ fr Q' := by
  unfold fr; gcongr with x; exact h x

theorem fr_le_one {X : Type*} [Fintype X] (Q : X → Prop) : fr Q ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (Nat.cast_nonneg _)

theorem fr_add_not {X : Type*} [Fintype X] [Nonempty X] (Q : X → Prop) :
    fr Q + fr (fun x => ¬ Q x) = 1 := by
  rw [fr, fr, ← add_div, div_eq_one_iff_eq (by positivity)]
  have := card_filter_add_card_filter_not (s := (univ : Finset X)) Q
  rw [card_univ] at this
  rw [← this]; push_cast; congr

/-- Some outcome keeps at least the expected weight. -/
theorem exists_keep {X κ : Type*} [Fintype X] [Nonempty X] (J : Finset κ) (w : κ → ℝ)
    (Q : X → κ → Prop) : ∃ x, ∑ i ∈ J, w i * fr (Q · i) ≤ ∑ i ∈ J with Q x i, w i := by
  obtain ⟨x, hx⟩ := Calculus.exists_average_le fun x => ∑ i ∈ J with Q x i, w i
  refine ⟨x, le_trans (le_of_eq ?_) hx⟩
  simp only [sum_filter, fr]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]; ring

end

end SumProduct
