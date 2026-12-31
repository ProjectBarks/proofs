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

public import Fried.Contracts

/-! The eigenvector computation of Lemma 2.2, for the weight vector `w` (eigenvalue `x`) and the
dual vector `ℓ` (eigenvalue `1/x`, evolving by the inverse twists). -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Fried.Anosov

open Finset
open scoped Classical

/-! ### Twists acting on vectors -/

section Twists
variable {V : Type} [Fintype V] [DecidableEq V] (Ω : Matrix V V ℕ)

/-- `(Ω y) v`. -/
def nb (v : V) (y : V → ℝ) : ℝ := ∑ t, (Ω v t : ℝ) * y t

/-- Apply `s` twists about `v` to a vector. -/
def tw (v : V) (s : ℝ) (y : V → ℝ) : V → ℝ := Function.update y v (y v + s * nb Ω v y)

/-- Apply a list of (curve, multiplicity) twists, first letter first, with sign `ε`. -/
def run (ε : ℝ) (l : List (V × ℕ)) (y : V → ℝ) : V → ℝ :=
  l.foldl (fun y p => tw Ω p.1 (ε * p.2) y) y

/-- Expand multiplicities into a word. -/
def expand (l : List (V × ℕ)) : List V := l.flatMap fun p => List.replicate p.2 p.1

@[simp] lemma run_nil (ε : ℝ) (y : V → ℝ) : run Ω ε [] y = y := rfl
@[simp] lemma run_cons (ε : ℝ) (p : V × ℕ) (l : List (V × ℕ)) (y : V → ℝ) :
    run Ω ε (p :: l) y = run Ω ε l (tw Ω p.1 (ε * p.2) y) := rfl
lemma run_append (ε : ℝ) (l l' : List (V × ℕ)) (y : V → ℝ) :
    run Ω ε (l ++ l') y = run Ω ε l' (run Ω ε l y) := List.foldl_append

lemma nb_congr (v : V) {y z : V → ℝ} (h : ∀ t, Ω v t ≠ 0 → y t = z t) : nb Ω v y = nb Ω v z := by
  refine sum_congr rfl fun t _ => ?_
  by_cases h0 : Ω v t = 0
  · simp [h0]
  · rw [h t h0]

lemma tw_self (v : V) (s : ℝ) (y : V → ℝ) : tw Ω v s y v = y v + s * nb Ω v y := by simp [tw]
lemma tw_ne {u v : V} (h : u ≠ v) (s : ℝ) (y : V → ℝ) : tw Ω v s y u = y u := by simp [tw, h]

lemma nb_update {v : V} (h : Ω v v = 0) (z : ℝ) (y : V → ℝ) :
    nb Ω v (Function.update y v z) = nb Ω v y :=
  nb_congr Ω v fun t ht => Function.update_of_ne (by rintro rfl; exact ht h) _ _

lemma tw_tw {v : V} (h : Ω v v = 0) (s s' : ℝ) (y : V → ℝ) :
    tw Ω v s' (tw Ω v s y) = tw Ω v (s + s') y := by
  unfold tw
  rw [nb_update Ω h, Function.update_self, Function.update_idem]
  congr 1; ring

lemma tw_zero (v : V) (y : V → ℝ) : tw Ω v 0 y = y := by simp [tw]

lemma run_of_not_mem (ε : ℝ) {l : List (V × ℕ)} {u : V} (h : ∀ p ∈ l, p.1 ≠ u) (y : V → ℝ) :
    run Ω ε l y u = y u := by
  induction l generalizing y with
  | nil => rfl
  | cons p l ih =>
    rw [run_cons, ih fun q hq => h q (by simp [hq]), tw_ne Ω (h p (by simp)).symm]

/-- Acting by a list of pairwise non-adjacent distinct curves. -/
lemma run_indep (ε : ℝ) (l : List (V × ℕ)) (hnd : (l.map Prod.fst).Nodup)
    (hind : ∀ p ∈ l, ∀ q ∈ l, Ω p.1 q.1 = 0) (y : V → ℝ) {p : V × ℕ} (hp : p ∈ l) :
    run Ω ε l y p.1 = y p.1 + ε * p.2 * nb Ω p.1 y := by
  induction l generalizing y with
  | nil => simp at hp
  | cons q l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hq : ∀ r ∈ l, r.1 ≠ q.1 := fun r hr e => hnd.1 (List.mem_map.2 ⟨r, hr, e⟩)
    rw [run_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [run_of_not_mem Ω ε hq, tw_self]
    · rw [ih hnd.2 (fun r hr s hs => hind r (by simp [hr]) s (by simp [hs])) _ hp,
        tw_ne Ω (hq p hp), nb_congr Ω p.1 (z := y)]
      intro t ht
      exact tw_ne Ω (by rintro rfl; exact ht (hind p (by simp [hp]) q (by simp))) _ _

lemma penner_nil : penner Ω [] = 1 := rfl
lemma penner_append (l l' : List V) : penner Ω (l ++ l') = penner Ω l' * penner Ω l := by
  simp [penner]

/-- The real Penner matrix. -/
def pennerR (l : List V) : Matrix V V ℝ := (penner Ω l).map fun k : ℕ => (k : ℝ)

lemma pennerR_append (l l' : List V) (y : V → ℝ) :
    (pennerR Ω (l ++ l')).mulVec y = (pennerR Ω l').mulVec ((pennerR Ω l).mulVec y) := by
  rw [Matrix.mulVec_mulVec, pennerR, pennerR, pennerR, penner_append]
  congr 1
  exact Matrix.map_mul (f := Nat.castRingHom ℝ)

lemma pennerR_nil (y : V → ℝ) : (pennerR Ω []).mulVec y = y := by simp [pennerR, penner_nil]

lemma pennerR_single (v : V) (y : V → ℝ) : (pennerR Ω [v]).mulVec y = tw Ω v 1 y := by
  ext u
  simp only [pennerR, penner, List.reverse_singleton, List.map_singleton, List.prod_singleton,
    Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, Nat.cast_add,
    add_mul, sum_add_distrib, Matrix.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
    one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases h : u = v
  · subst h; simp [tw, nb]
  · simp [tw, h]

lemma pennerR_rep {v : V} (h : Ω v v = 0) (n : ℕ) (y : V → ℝ) :
    (pennerR Ω (List.replicate n v)).mulVec y = tw Ω v n y := by
  induction n generalizing y with
  | zero => simp [pennerR_nil, tw_zero]
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, pennerR_append, pennerR_single, ih, tw_tw Ω h]
    congr 1; push_cast; ring

lemma pennerR_expand (h : ∀ v, Ω v v = 0) (l : List (V × ℕ)) (y : V → ℝ) :
    (pennerR Ω (expand l)).mulVec y = run Ω 1 l y := by
  induction l generalizing y with
  | nil => exact pennerR_nil Ω y
  | cons p l ih =>
    rw [expand, List.flatMap_cons, pennerR_append, pennerR_rep Ω (h _), ← expand, ih, run_cons,
      one_mul]

/-- The inverse action undoes the forward action in reverse order. -/
lemma run_rev_neg (h : ∀ v, Ω v v = 0) (l : List (V × ℕ)) (y : V → ℝ) :
    run Ω 1 l.reverse (run Ω (-1) l y) = y := by
  induction l generalizing y with
  | nil => rfl
  | cons p l ih =>
    rw [List.reverse_cons, run_append, run_cons Ω (-1), ih, run_cons, run_nil, tw_tw Ω (h _)]
    simp [tw_zero]

lemma run_smul (ε c : ℝ) (l : List (V × ℕ)) (y : V → ℝ) : run Ω ε l (c • y) = c • run Ω ε l y := by
  induction l generalizing y with
  | nil => rfl
  | cons p l ih =>
    rw [run_cons, run_cons, ← ih]
    congr 1
    ext u
    by_cases hu : u = p.1
    · subst hu
      simp only [tw_self, Pi.smul_apply, smul_eq_mul, nb, mul_add, mul_sum]
      congr 1; exact sum_congr rfl fun _ _ => by ring
    · simp [tw_ne Ω hu]

end Twists

/-! ### Columns -/

/-- Sum over the entries of a column. -/
def csum (c : Col) (f : Bool → ℕ → ℝ) : ℝ := f c.1 0 + if 0 < c.2.2 then f c.2.1 c.2.2 else 0

lemma csum_congr (c : Col) {f g : Bool → ℕ → ℝ} (h : ∀ i l, l ≤ c.2.2 → f i l = g i l) :
    csum c f = csum c g := by
  unfold csum; rw [h _ 0 (Nat.zero_le _), h _ _ le_rfl]

lemma csum_mul (c : Col) (a : ℝ) (f : Bool → ℕ → ℝ) : a * csum c f = csum c fun i l => a * f i l := by
  unfold csum; split_ifs <;> ring

lemma csum_mul' (c : Col) (a : ℝ) (f : Bool → ℕ → ℝ) : csum c f * a = csum c fun i l => f i l * a := by
  unfold csum; split_ifs <;> ring

lemma csum_add (c : Col) (f g : Bool → ℕ → ℝ) :
    csum c f + csum c g = csum c fun i l => f i l + g i l := by
  unfold csum; split_ifs <;> ring

lemma csum_pos (c : Col) {f : Bool → ℕ → ℝ} (h : ∀ i l, 0 < f i l) : 0 < csum c f := by
  unfold csum; have := h c.1 0; have := h c.2.1 c.2.2; split_ifs <;> linarith

lemma csum_nonneg (c : Col) {f : Bool → ℕ → ℝ} (h : ∀ i l, 0 ≤ f i l) : 0 ≤ csum c f := by
  unfold csum; have := h c.1 0; have := h c.2.1 c.2.2; split_ifs <;> linarith

/-- `c(y) · p`. -/
def cdot (y : ℝ) (p : Bool → ℝ) (c : Col) : ℝ := csum c fun i l => y ^ l * p i

lemma gen_eq (y : ℝ) (p : Bool → ℝ) (c : Col) (r : Bool) :
    gen y p c r = csum c fun i l => if r = i then (y ^ l)⁻¹ * cdot y p c else 0 := by
  unfold gen cdot csum
  simp only [pow_zero, one_mul, inv_one]
  by_cases hl : 0 < c.2.2 <;> by_cases h1 : r = c.1 <;> by_cases h2 : r = c.2.1 <;> simp [hl, h1, h2]

/-- `H(y) p`. -/
noncomputable def Hop {x : ℝ} (D : CyclicDatum x) (y : ℝ) (p : Bool → ℝ) (r : Bool) : ℝ :=
  ∑ c ∈ D.cols, (D.n c : ℝ) * gen y p c r

lemma gen_lin (y : ℝ) (p : Bool → ℝ) (c : Col) (r : Bool) :
    gen y p c r = gen y (fun i => if i = false then 1 else 0) c r * p false +
      gen y (fun i => if i = true then 1 else 0) c r * p true := by
  obtain ⟨i, j, l⟩ := c
  simp only [gen_eq, cdot, csum]
  cases i <;> cases j <;> cases r <;> by_cases hl : 0 < l <;> simp [hl] <;> ring

lemma Hop_lin {x : ℝ} (D : CyclicDatum x) (y : ℝ) (p : Bool → ℝ) (r : Bool) :
    Hop D y p r = Hop D y (fun i => if i = false then 1 else 0) r * p false +
      Hop D y (fun i => if i = true then 1 else 0) r * p true := by
  unfold Hop
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by rw [gen_lin]; ring

lemma Hop_tr {x : ℝ} (D : CyclicDatum x) {y : ℝ} (hy : 0 < y) (r s : Bool) :
    Hop D y⁻¹ (fun i => if i = s then 1 else 0) r = Hop D y (fun i => if i = r then 1 else 0) s := by
  refine sum_congr rfl fun c _ => ?_
  congr 1
  obtain ⟨i, j, l⟩ := c
  simp only [gen_eq, cdot, csum, inv_pow, inv_inv]
  cases i <;> cases j <;> cases r <;> cases s <;> by_cases hl : 0 < l <;> simp [hl] <;> ring

lemma Hop_nonneg {x : ℝ} (D : CyclicDatum x) {y : ℝ} (hy : 0 < y) (r s : Bool) :
    0 ≤ Hop D y (fun i => if i = s then 1 else 0) r := by
  refine sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) ?_
  rw [gen_eq]
  have : 0 ≤ cdot y (fun i => if i = s then 1 else 0) c := csum_nonneg c fun _ _ => by positivity
  exact csum_nonneg c fun _ _ => by positivity

lemma Hop_off_pos {x : ℝ} (D : CyclicDatum x) {y : ℝ} (hy : 0 < y) :
    0 < Hop D y (fun i => if i = true then 1 else 0) false := by
  refine sum_pos' (fun c _ => mul_nonneg (Nat.cast_nonneg _) ?_) ⟨_, D.has_link, ?_⟩
  · rw [gen_eq]
    have : 0 ≤ cdot y (fun i => if i = true then 1 else 0) c := csum_nonneg c fun _ _ => by positivity
    exact csum_nonneg c fun _ _ => by positivity
  · have := D.n_pos _ D.has_link
    simp [gen]; positivity

lemma Hop_off_pos' {x : ℝ} (D : CyclicDatum x) {y : ℝ} (hy : 0 < y) :
    0 < Hop D y (fun i => if i = false then 1 else 0) true := by
  have := Hop_off_pos D (inv_pos.2 hy)
  rw [← Hop_tr D hy false true]; exact this

/-- The transposed equation has a positive solution. -/
lemma exists_dual {x : ℝ} (hx : 0 < x) (D : CyclicDatum x) :
    ∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ ∀ r, Hop D x⁻¹ q r = (x ^ D.m + (x ^ D.m)⁻¹ - 2) * q r := by
  set T := x ^ D.m + (x ^ D.m)⁻¹ - 2
  have h0 : Hop D x D.p false = T * D.p false := D.solves false
  have h1 : Hop D x D.p true = T * D.p true := D.solves true
  rw [Hop_lin] at h0 h1
  have hB := Hop_off_pos D hx
  have hC := Hop_off_pos' D hx
  have p0 := D.p_pos false
  have p1 := D.p_pos true
  set A := Hop D x (fun i => if i = false then 1 else 0) false
  set B := Hop D x (fun i => if i = true then 1 else 0) false
  set C := Hop D x (fun i => if i = false then 1 else 0) true
  set E := Hop D x (fun i => if i = true then 1 else 0) true
  refine ⟨fun i => if i then B * D.p true else C * D.p false, fun i => by cases i <;> simp <;> positivity, ?_⟩
  intro r
  rw [Hop_lin, Hop_tr D hx, Hop_tr D hx]
  cases r
  · simp only [Bool.false_eq_true, ite_false]
    change A * (C * D.p false) + C * (B * D.p true) = _
    linear_combination C * h0
  · simp only [ite_true]
    change B * (C * D.p false) + E * (B * D.p true) = _
    linear_combination B * h1

/-! ### Curves and the word -/

variable {x : ℝ} (D : CyclicDatum x)

instance : NeZero D.m := ⟨by have := D.three_le; omega⟩

/-- `a`-curves. -/
abbrev CA := Bool × ZMod D.m
/-- `b`-curves. -/
abbrev CB := D.cols × ZMod D.m
/-- All curves. -/
abbrev CV := CA D ⊕ CB D

/-- Intersection matrix. -/
noncomputable def cΩ : Matrix (CA D) (CB D) ℕ := fun a b => if crosses b.1.1 b.2 a then 1 else 0

noncomputable def cA : Matrix (CV D) (CV D) ℕ := bipartiteAdj (cΩ D)

lemma delay_lt' (c : D.cols) : c.1.2.2 < D.m := by have := D.delay_lt c c.2; omega

lemma cA_diag (v : CV D) : cA D v v = 0 := by cases v <;> rfl

lemma nb_inl (a : CA D) (y : CV D → ℝ) :
    nb (cA D) (.inl a) y = ∑ c : D.cols, csum c fun i l => if a.1 = i then y (.inr (c, a.2 - l)) else 0 := by
  simp only [nb, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have z : ∀ i k, ((cA D (.inl a) (.inl (i, k)) : ℕ) : ℝ) = 0 := fun _ _ => by simp [cA, bipartiteAdj]
  simp only [z, zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨i, k⟩ := a
  have hc := delay_lt' D c
  have e : ∀ k', ((cA D (.inl (i, k)) (.inr (c, k')) : ℕ) : ℝ) * y (.inr (c, k')) =
      (if i = c.1.1 ∧ k' = k then y (.inr (c, k')) else 0) +
      (if 0 < c.1.2.2 ∧ i = c.1.2.1 ∧ k' = k - c.1.2.2 then y (.inr (c, k')) else 0) := by
    intro k'
    simp only [cA, bipartiteAdj, Matrix.fromBlocks_apply₁₂, cΩ, crosses, Prod.mk.injEq, eq_sub_iff_add_eq]
    by_cases h1 : i = c.1.1 ∧ k' = k
    · obtain ⟨rfl, rfl⟩ := h1
      have : ¬ (0 < c.1.2.2 ∧ c.1.1 = c.1.2.1 ∧ k' + c.1.2.2 = k') := by
        rintro ⟨h0, -, h⟩
        rw [add_eq_left, ZMod.natCast_eq_zero_iff] at h
        exact absurd (Nat.le_of_dvd h0 h) (not_le.2 hc)
      rw [ite_eq_right this]; simp
    · have h1' : ¬ (i = c.1.1 ∧ k = k') := fun h => h1 ⟨h.1, h.2.symm⟩
      simp only [h1, h1', ite_false, zero_add, false_or, eq_comm (a := k) (b := k' + _)]
      split_ifs <;> simp
  simp only [e, sum_add_distrib, csum]
  congr 1
  · by_cases h : i = c.1.1 <;> simp [h]
  · by_cases h : 0 < c.1.2.2 <;> by_cases h' : i = c.1.2.1 <;> simp [h, h']

lemma nb_inr (b : CB D) (y : CV D → ℝ) :
    nb (cA D) (.inr b) y = csum b.1 fun i l => y (.inl (i, b.2 + l)) := by
  simp only [nb, Fintype.sum_sum_type]
  have z : ∀ b', ((cA D (.inr b) (.inr b') : ℕ) : ℝ) = 0 := fun _ => by simp [cA, bipartiteAdj]
  simp only [z, zero_mul, sum_const_zero, add_zero]
  obtain ⟨c, k⟩ := b
  have hc := delay_lt' D c
  have e : ∀ a : CA D, ((cA D (.inr (c, k)) (.inl a) : ℕ) : ℝ) * y (.inl a) =
      (if a = (c.1.1, k) then y (.inl a) else 0) +
      (if 0 < c.1.2.2 ∧ a = (c.1.2.1, k + c.1.2.2) then y (.inl a) else 0) := by
    intro a
    simp only [cA, bipartiteAdj, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, cΩ, crosses]
    by_cases h1 : a = (c.1.1, k)
    · subst h1
      have : ¬ (0 < c.1.2.2 ∧ ((c.1.1, k) : CA D) = (c.1.2.1, k + c.1.2.2)) := by
        rintro ⟨h0, h⟩
        rw [Prod.mk.injEq, left_eq_add, ZMod.natCast_eq_zero_iff] at h
        exact absurd (Nat.le_of_dvd h0 h.2) (not_le.2 hc)
      simp only [this, ite_false, true_or, ite_true]; simp
    · simp only [h1, ite_false, zero_add, false_or]
      split_ifs <;> simp
  simp only [e, sum_add_distrib, csum]
  by_cases h : 0 < c.1.2.2 <;> simp [h]

/-- The twists of `g_k` about `b`-curves. -/
noncomputable def blkB (k : ZMod D.m) : List (CV D × ℕ) :=
  D.cols.attach.toList.map fun c => (.inr (c, k), D.n c)

/-- The twists of `g_k` about `a`-curves. -/
def blkA (k : ZMod D.m) : List (CV D × ℕ) := [(.inl (false, k), 1), (.inl (true, k), 1)]

/-- `g_k`. -/
noncomputable def blk (k : ZMod D.m) : List (CV D × ℕ) := blkB D k ++ blkA D k

/-- `g_{n-1} ∘ ⋯ ∘ g_0`. -/
noncomputable def pre (n : ℕ) : List (CV D × ℕ) := (List.range n).flatMap fun k : ℕ => blk D k

/-- The full word of Lemma 2.2. -/
noncomputable def word : List (CV D) := expand (pre D D.m)

lemma mem_blkB {k : ZMod D.m} {p : CV D × ℕ} : p ∈ blkB D k ↔ ∃ c : D.cols, p = (.inr (c, k), D.n c) := by
  simp [blkB, eq_comm]

lemma mem_word (v : CV D) : v ∈ word D := by
  have key : ∀ (k : ZMod D.m) (n : ℕ), 0 < n → (v, n) ∈ blk D k → v ∈ word D := fun k n hn h =>
    List.mem_flatMap.2 ⟨(v, n), List.mem_flatMap.2 ⟨k.val, List.mem_range.2 k.val_lt, by simpa using h⟩,
      List.mem_replicate.2 ⟨hn.ne', rfl⟩⟩
  rcases v with ⟨i, k⟩ | ⟨c, k⟩
  · exact key k 1 one_pos (by cases i <;> simp [blk, blkA])
  · exact key k _ (D.n_pos c c.2) (List.mem_append_left _ ((mem_blkB D).2 ⟨c, rfl⟩))

lemma act_blkB (ε : ℝ) (k : ZMod D.m) (y : CV D → ℝ) :
    run (cA D) ε (blkB D k) y = Sum.elim (fun a => y (.inl a))
      fun b => if b.2 = k then y (.inr b) + ε * D.n b.1 * nb (cA D) (.inr b) y else y (.inr b) := by
  ext v
  rcases v with a | ⟨c, k'⟩
  · exact run_of_not_mem _ _ (fun p hp => by obtain ⟨c, rfl⟩ := (mem_blkB D).1 hp; simp) _
  · by_cases h : k' = k
    · subst h
      simp only [Sum.elim_inr, ite_true]
      refine run_indep _ _ _ ?_ ?_ y (p := (.inr (c, k'), D.n c)) ((mem_blkB D).2 ⟨c, rfl⟩)
      · rw [blkB, List.map_map]
        exact (nodup_toList _).map fun c c' h => by simpa using h
      · intro p hp q hq
        obtain ⟨c, rfl⟩ := (mem_blkB D).1 hp
        obtain ⟨c', rfl⟩ := (mem_blkB D).1 hq
        rfl
    · simp only [Sum.elim_inr, h, ite_false]
      exact run_of_not_mem _ _ (fun p hp => by obtain ⟨c, rfl⟩ := (mem_blkB D).1 hp; simp [Ne.symm h]) _

lemma act_blkA (ε : ℝ) (k : ZMod D.m) (y : CV D → ℝ) :
    run (cA D) ε (blkA D k) y = Sum.elim
      (fun a => if a.2 = k then y (.inl a) + ε * nb (cA D) (.inl a) y else y (.inl a))
      fun b => y (.inr b) := by
  ext v
  rcases v with ⟨i, k'⟩ | b
  · by_cases h : k' = k
    · subst h
      simp only [Sum.elim_inl, ite_true]
      have := run_indep (cA D) ε (blkA D k') (by simp [blkA]) (by
        intro p hp q hq
        simp only [blkA, List.mem_cons, List.not_mem_nil, or_false] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rfl) y (p := (.inl (i, k'), 1))
        (by cases i <;> simp [blkA])
      simpa using this
    · simp only [Sum.elim_inl, h, ite_false]
      refine run_of_not_mem _ _ (fun p hp => ?_) _
      simp only [blkA, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [Ne.symm h]
  · refine run_of_not_mem _ _ (fun p hp => ?_) _
    simp only [blkA, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp

/-! ### The eigenvectors -/

/-- A solution of the local equations: base `y`, sign `ε`, profile `p`. -/
structure Sol where
  y : ℝ
  ε : ℝ
  p : Bool → ℝ
  y_pos : 0 < y
  gap : 0 < ε * (y ^ D.m - 1)
  eps_sq : ε * ε = 1
  p_pos : ∀ i, 0 < p i
  solves : ∀ r, Hop D y p r = (y ^ D.m + (y ^ D.m)⁻¹ - 2) * p r

variable {D}

/-- Position of a curve. -/
def pos : CV D → ZMod D.m := Sum.elim Prod.snd Prod.snd

/-- Shift a curve by `k`. -/
def sh (k : ZMod D.m) : CV D → CV D := Sum.map (fun a => (a.1, a.2 + k)) fun b => (b.1, b.2 + k)

@[simp] lemma pos_sh (k : ZMod D.m) (v : CV D) : pos (sh k v) = pos v + k := by cases v <;> rfl
@[simp] lemma sh_sh (k k' : ZMod D.m) (v : CV D) : sh k' (sh k v) = sh (k + k') v := by
  cases v <;> simp [sh, add_assoc]
@[simp] lemma sh_zero (v : CV D) : sh 0 v = v := by cases v <;> simp [sh]

namespace Sol
variable (S : Sol D)

/-- Profile of a curve. -/
noncomputable def prof : CV D → ℝ :=
  Sum.elim (fun a => S.p a.1) fun b => S.ε * (D.n b.1 * cdot S.y S.p b.1) / (S.y ^ D.m - 1)

/-- The eigenvector. -/
noncomputable def vec (v : CV D) : ℝ := S.y ^ (pos v).val * S.prof v

@[simp] lemma prof_sh (k : ZMod D.m) (v : CV D) : S.prof (sh k v) = S.prof v := by cases v <;> rfl

lemma gap_ne : S.y ^ D.m - 1 ≠ 0 := fun h => by have := S.gap; simp [h] at this
lemma eps_ne : S.ε ≠ 0 := fun h => by have := S.gap; simp [h] at this

lemma prof_pos (v : CV D) : 0 < S.prof v := by
  have := S.y_pos
  rcases v with a | b
  · exact S.p_pos _
  · have h : 0 < (D.n b.1 : ℝ) * cdot S.y S.p b.1 := mul_pos (Nat.cast_pos.2 (D.n_pos _ b.1.2))
      (csum_pos _ fun j l => mul_pos (by positivity) (S.p_pos j))
    have e : S.ε * (D.n b.1 * cdot S.y S.p b.1) / (S.y ^ D.m - 1) =
        D.n b.1 * cdot S.y S.p b.1 / (S.ε * (S.y ^ D.m - 1)) := by
      rw [div_eq_div_iff S.gap_ne S.gap.ne']
      linear_combination ((D.n b.1 * cdot S.y S.p b.1) * (S.y ^ D.m - 1)) * S.eps_sq
    simp only [prof, Sum.elim_inr, e]; exact div_pos h S.gap

lemma vec_pos (v : CV D) : 0 < S.vec v := mul_pos (pow_pos S.y_pos _) (S.prof_pos v)


/-- The value of `v` lifted to the integer position `j ≡ pos v`. -/
lemma pow_val (j : ℕ) : S.y ^ j = (S.y ^ D.m) ^ (j / D.m) * S.y ^ (j : ZMod D.m).val := by
  rw [ZMod.val_natCast, ← pow_mul, ← pow_add, Nat.div_add_mod]

/-- State after the first `n` blocks, `n ≤ m`. -/
noncomputable def state (n : ℕ) (v : CV D) : ℝ :=
  if (pos v).val < n then S.y ^ D.m * S.vec v else S.vec v

lemma state_zero : S.state 0 = S.vec := by ext v; simp [state]
lemma state_m : S.state D.m = S.y ^ D.m • S.vec := by ext v; simp [state, ZMod.val_lt]

/-- Lifted value at integer position `j`. -/
lemma state_lift {n j : ℕ} (hn : n ≤ D.m) (hj : n ≤ j) (hj' : j < n + D.m) (v : CV D)
    (hv : pos v = j) : S.state n v = S.y ^ j * S.prof v := by
  have hm : 0 < D.m := NeZero.pos _
  rw [state, pow_val S j, ← hv]
  by_cases h : j < D.m
  · rw [Nat.div_eq_of_lt h, hv, ZMod.val_natCast, Nat.mod_eq_of_lt h, ite_eq_right (by omega)]
    simp [vec, hv, ZMod.val_natCast, Nat.mod_eq_of_lt h]
  · have h1 : j / D.m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h2 : j % D.m = j - D.m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, hv, ZMod.val_natCast, h2, ite_eq_left (by omega)]
    simp [vec, hv, ZMod.val_natCast, h2]; ring

lemma step_b {n : ℕ} (hn : n < D.m) (c : D.cols) :
    S.state n (.inr (c, n)) + S.ε * D.n c * nb (cA D) (.inr (c, n)) (S.state n) =
      S.y ^ D.m * S.vec (.inr (c, n)) := by
  have hv : (n : ZMod D.m).val = n := ZMod.val_cast_of_lt hn
  have e : nb (cA D) (.inr (c, n)) (S.state n) = S.y ^ n * cdot S.y S.p c := by
    rw [nb_inr, cdot, csum_mul]
    refine csum_congr _ fun i l hl => ?_
    have := delay_lt' D c
    dsimp only at hl
    rw [S.state_lift hn.le (j := n + l) (by omega) (by omega) _ (by simp [pos])]
    simp [prof]; ring
  rw [e]
  simp only [state, vec, pos, Sum.elim_inr, hv, lt_irrefl, ite_false, prof]
  have := S.gap_ne; have := S.eps_ne
  field_simp; ring

lemma step_a {n : ℕ} (hn : n < D.m) (r : Bool) (z : CV D → ℝ)
    (hz : ∀ (c : D.cols) l, l ≤ c.1.2.2 →
      z (.inr (c, n - l)) = S.y ^ D.m * S.y ^ n * (S.y ^ l)⁻¹ * S.prof (.inr (c, 0))) :
    S.state n (.inl (r, n)) + S.ε * nb (cA D) (.inl (r, n)) z = S.y ^ D.m * S.vec (.inl (r, n)) := by
  have hv : (n : ZMod D.m).val = n := ZMod.val_cast_of_lt hn
  have hy := S.y_pos; have := S.gap_ne; have := S.eps_ne
  have e : S.ε * nb (cA D) (.inl (r, n)) z = S.y ^ n * (S.y ^ D.m / (S.y ^ D.m - 1)) * Hop D S.y S.p r := by
    rw [nb_inl, Hop, ← sum_coe_sort D.cols, mul_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [gen_eq, csum_mul, csum_mul, csum_mul]
    refine csum_congr _ fun i l hl => ?_
    split_ifs
    · rw [hz c l hl]; simp only [prof, Sum.elim_inr]
      have e3 : S.ε * (S.y ^ D.m * S.y ^ n * (S.y ^ l)⁻¹ * (S.ε * (D.n c * cdot S.y S.p c) / (S.y ^ D.m - 1))) =
        (S.ε * S.ε) * (S.y ^ n * (S.y ^ D.m / (S.y ^ D.m - 1)) * (D.n c * ((S.y ^ l)⁻¹ * cdot S.y S.p c))) := by ring
      rw [e3, S.eps_sq, one_mul]
    · simp
  rw [e, S.solves]
  simp only [state, vec, pos, Sum.elim_inl, hv, lt_irrefl, ite_false, prof]
  field_simp; ring

lemma step {n : ℕ} (hn : n < D.m) : run (cA D) S.ε (blk D n) (S.state n) = S.state (n + 1) := by
  have hv : (n : ZMod D.m).val = n := ZMod.val_cast_of_lt hn
  have hne : ∀ k : ZMod D.m, k ≠ n → (k.val < n + 1 ↔ k.val < n) := fun k hk => by
    have : k.val ≠ n := fun h => hk (by rw [← h, ZMod.natCast_zmod_val])
    omega
  set z := run (cA D) S.ε (blkB D n) (S.state n) with hzd
  have hz : ∀ c : D.cols, z (.inr (c, n)) = S.y ^ D.m * S.vec (.inr (c, n)) := fun c => by
    rw [hzd, act_blkB]; simpa using S.step_b hn c
  have hz' : ∀ (c : D.cols) (k : ZMod D.m), k ≠ n → z (.inr (c, k)) = S.state n (.inr (c, k)) := fun c k hk => by
    rw [hzd, act_blkB]; simp [hk]
  have hza : ∀ a, z (.inl a) = S.state n (.inl a) := fun a => by rw [hzd, act_blkB]; rfl
  rw [blk, run_append, ← hzd, act_blkA]
  ext v
  rcases v with ⟨r, k⟩ | ⟨c, k⟩
  · by_cases hk : k = n
    · subst hk
      simp only [Sum.elim_inl, ite_true, hza]
      rw [S.step_a hn r z]
      · simp [state, pos, hv]
      intro c l hl
      have hl' : l < D.m := lt_of_le_of_lt hl (delay_lt' D c)
      have hy := S.y_pos
      have e : S.y ^ (n + D.m - l) = S.y ^ D.m * S.y ^ n * (S.y ^ l)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]; ring
      rw [← e]
      by_cases h0 : l = 0
      · subst h0; simp only [Nat.cast_zero, sub_zero, hz, Nat.sub_zero, vec, pos, Sum.elim_inr, hv, prof]
        ring
      · have hk : (n : ZMod D.m) - l ≠ n := fun h => by
          rw [sub_eq_self, ZMod.natCast_eq_zero_iff] at h
          exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h) (not_le.2 hl')
        rw [hz' c _ hk, S.state_lift hn.le (j := n + D.m - l) (by omega) (by omega)]
        · rfl
        · simp only [pos, Sum.elim_inr]
          rw [Nat.cast_sub (by omega)]; simp
    · rw [Sum.elim_inl, ite_eq_right hk, hza]; unfold state; simp only [pos, Sum.elim_inl, hne k hk]; rfl
  · simp only [Sum.elim_inr]
    by_cases hk : k = n
    · subst hk; rw [hz]; simp [state, pos, hv]
    · rw [hz' c k hk]; unfold state; simp only [pos, Sum.elim_inr, hne k hk]; rfl

lemma run_pre {n : ℕ} (hn : n ≤ D.m) : run (cA D) S.ε (pre D n) S.vec = S.state n := by
  induction n with
  | zero => exact S.state_zero.symm
  | succ n ih =>
    rw [pre, List.range_succ, List.flatMap_append, ← pre, run_append, ih (by omega)]
    simpa using S.step (n := n) (by omega)

/-- After `g_0`, the vector shifted by one is `y` times the original. -/
lemma root (v : CV D) : run (cA D) S.ε (blk D 0) S.vec (sh 1 v) = S.y * S.vec v := by
  have hm : 1 < D.m := by have := D.three_le; omega
  have := S.step (n := 0) (by omega)
  rw [Nat.cast_zero, state_zero] at this
  rw [this]
  have hv := (pos v).val_lt
  rw [S.state_lift (j := (pos v).val + 1) hm.le (by omega) (by omega) _ (by simp)]
  simp [vec]; ring

lemma full : run (cA D) S.ε (pre D D.m) S.vec = S.y ^ D.m • S.vec := by
  rw [S.run_pre le_rfl, state_m]

end Sol

variable (D)

/-- The weight solution of Lemma 2.2. -/
def solW (hx : 1 < x) : Sol D where
  y := x
  ε := 1
  p := D.p
  y_pos := by linarith
  gap := by have := one_lt_pow₀ hx (NeZero.ne D.m); linarith
  eps_sq := by norm_num
  p_pos := D.p_pos
  solves := D.solves

/-- The dual solution. -/
noncomputable def solL (hx : 1 < x) : Sol D where
  y := x⁻¹
  ε := -1
  p := (exists_dual (by linarith) D).choose
  y_pos := by positivity
  gap := by
    have := one_lt_pow₀ hx (NeZero.ne D.m)
    have := inv_lt_one_of_one_lt₀ this
    rw [inv_pow]; linarith
  eps_sq := by norm_num
  p_pos := (exists_dual (by linarith) D).choose_spec.1
  solves r := by rw [(exists_dual (by linarith) D).choose_spec.2 r, inv_pow, inv_inv]; ring

/-- Lemma 2.2, matrix form: the Penner matrix of the word has spectral radius `x ^ m`. -/
theorem word_spectralRadius (hx : 1 < x) (hP : Contract.PerronBasic) :
    (∀ v, v ∈ word D) ∧ IsSpectralRadius (pennerR (cA D) (word D)) (x ^ D.m) := by
  refine ⟨mem_word D, hP _ _ _ (solW D hx).vec (fun _ _ => Nat.cast_nonneg _) (solW D hx).vec_pos ?_
    ⟨.inl (false, 0)⟩⟩
  rw [word, pennerR_expand _ (cA_diag D)]
  exact (solW D hx).full

/-- The dual vector is a positive eigenvector of the reversed word. -/
theorem word_dual (hx : 1 < x) :
    (pennerR (cA D) (expand (pre D D.m).reverse)).mulVec (solL D hx).vec = x ^ D.m • (solL D hx).vec := by
  rw [pennerR_expand _ (cA_diag D)]
  have h := run_rev_neg (cA D) (cA_diag D) (pre D D.m) (solL D hx).vec
  have h2 : run (cA D) (-1) (pre D D.m) (solL D hx).vec = (x ^ D.m)⁻¹ • (solL D hx).vec := by
    have := (solL D hx).full
    rw [← inv_pow]; exact this
  rw [h2, run_smul] at h
  have hx0 : x ^ D.m ≠ 0 := by positivity
  conv_rhs => rw [← h]
  rw [smul_smul, mul_inv_cancel₀ hx0, one_smul]

end Fried.Anosov
