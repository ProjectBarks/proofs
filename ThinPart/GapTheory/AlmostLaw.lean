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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Almost laws for groups with a bi-invariant length

Following A. Thom (arXiv:1003.4093).  A `CTree` is a word built from commutators of powers of
one variable `a` with conjugates of themselves, each conjugation using its own variable.
For a suitable tree the value is uniformly close to `1` in every group with a bi-invariant
length in which some bounded power of each element is small (`CTree.law_small`).
If conjugators can be chosen greedily so as to stay inside a class of elements, the same tree
takes a value in that class (`CTree.exists_good`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

/-- The commutator `x y x⁻¹ y⁻¹`. -/
def comm {G : Type*} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- The conjugate `c x c⁻¹`. -/
def cnj {G : Type*} [Group G] (c x : G) : G := c * x * c⁻¹

theorem map_comm {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (comm x y) = comm (f x) (f y) := by simp [comm]

theorem map_cnj {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (cnj x y) = cnj (f x) (f y) := by simp [cnj]

/-- Trees of commutators.  The numbers `c` index the conjugating variables. -/
inductive CTree
  | leaf (m c : ℕ)
  | node (l r : CTree) (c : ℕ)
  | sq (l : CTree) (c : ℕ)

namespace CTree

/-- Value of the tree at `a` with conjugators `v`. -/
def eval {G : Type*} [Group G] (a : G) (v : ℕ → G) : CTree → G
  | leaf m c => comm (a ^ m) (cnj (v c) (a ^ m))
  | node l r c => comm (l.eval a v) (cnj (v c) (r.eval a v))
  | sq l c => comm (l.eval a v) (cnj (v c) (l.eval a v))

theorem map_eval {G H : Type*} [Group G] [Group H] (f : G →* H) (a : G) (v : ℕ → G) (t : CTree) :
    f (t.eval a v) = t.eval (f a) (fun i => f (v i)) := by
  induction t with
  | leaf m c => simp [eval, map_comm, map_cnj]
  | node l r c ihl ihr => simp [eval, map_comm, map_cnj, ihl, ihr]
  | sq l c ih => simp [eval, map_comm, map_cnj, ih]

/-- The conjugating variables used by the tree. -/
def vars : CTree → List ℕ
  | leaf _ c => [c]
  | node l r c => c :: (l.vars ++ r.vars)
  | sq l c => c :: l.vars

theorem eval_congr {G : Type*} [Group G] (a : G) {v w : ℕ → G} (t : CTree)
    (h : ∀ i ∈ t.vars, v i = w i) : t.eval a v = t.eval a w := by
  induction t with
  | leaf m c => simp [eval, h c (by simp [vars])]
  | node l r c ihl ihr =>
    simp only [vars, List.mem_cons, List.mem_append] at h
    simp only [eval, h c (Or.inl rfl), ihl fun i hi => h i (Or.inr (Or.inl hi)),
      ihr fun i hi => h i (Or.inr (Or.inr hi))]
  | sq l c ih =>
    simp only [vars, List.mem_cons] at h
    simp only [eval, h c (Or.inl rfl), ih fun i hi => h i (Or.inr hi)]

/-- All exponents at the leaves are positive. -/
def Pos : CTree → Prop
  | leaf m _ => 0 < m
  | node l r _ => l.Pos ∧ r.Pos
  | sq l _ => l.Pos

/-- A class of elements of `H` stable, for suitable conjugators, under the operations of a
tree. -/
structure Greedy {H : Type*} [Group H] (a : H) (Good : H → Prop) : Prop where
  leaf : ∀ m, 0 < m → ∃ c, Good (comm (a ^ m) (cnj c (a ^ m)))
  node : ∀ x y, Good x → Good y → ∃ c, Good (comm x (cnj c y))

theorem exists_good {H : Type*} [Group H] {a : H} {Good : H → Prop} (hG : Greedy a Good)
    (t : CTree) (hnd : t.vars.Nodup) (hpos : t.Pos) :
    ∃ v : ℕ → H, Good (t.eval a v) := by
  induction t with
  | leaf m c =>
    obtain ⟨g, hg⟩ := hG.leaf m hpos
    exact ⟨fun _ => g, hg⟩
  | node l r c ihl ihr =>
    simp only [vars, List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
    obtain ⟨⟨hcl, hcr⟩, hl, hr, hdis⟩ := hnd
    obtain ⟨v, hv⟩ := ihl hl hpos.1
    obtain ⟨w, hw⟩ := ihr hr hpos.2
    obtain ⟨g, hg⟩ := hG.node _ _ hv hw
    refine ⟨fun i => if i = c then g else if i ∈ l.vars then v i else w i, ?_⟩
    have e1 : l.eval a (fun i => if i = c then g else if i ∈ l.vars then v i else w i) =
        l.eval a v := eval_congr a l fun i hi => by
      have : i ≠ c := fun e => hcl (e ▸ hi)
      simp [this, hi]
    have e2 : r.eval a (fun i => if i = c then g else if i ∈ l.vars then v i else w i) =
        r.eval a w := eval_congr a r fun i hi => by
      have : i ≠ c := fun e => hcr (e ▸ hi)
      have : i ∉ l.vars := fun h => hdis i h i hi rfl
      simp [*]
    simpa only [eval, e1, e2, ite_true] using hg
  | sq l c ih =>
    simp only [vars, List.nodup_cons] at hnd
    obtain ⟨v, hv⟩ := ih hnd.2 hpos
    obtain ⟨g, hg⟩ := hG.node _ _ hv hv
    refine ⟨fun i => if i = c then g else v i, ?_⟩
    have e1 : l.eval a (fun i => if i = c then g else v i) = l.eval a v :=
      eval_congr a l fun i hi => by
        have : i ≠ c := fun e => hnd.1 (e ▸ hi)
        simp [this]
    simpa only [eval, e1, ite_true] using hg

/-! ### Words -/

/-- A letter: `none` is the variable `a`, `some c` a conjugator; `true` means inverted. -/
abbrev Letter := Option ℕ × Bool

def invW (w : List Letter) : List Letter := (w.map fun p => (p.1, !p.2)).reverse

def commW (x y : List Letter) : List Letter := x ++ y ++ invW x ++ invW y

def cnjW (c : ℕ) (x : List Letter) : List Letter := (some c, false) :: x ++ [(some c, true)]

def word : CTree → List Letter
  | leaf m c => commW (List.replicate m (none, false)) (cnjW c (List.replicate m (none, false)))
  | node l r c => commW l.word (cnjW c r.word)
  | sq l c => commW l.word (cnjW c l.word)

def evalL {G : Type*} [Group G] (a : G) (v : ℕ → G) (p : Letter) : G :=
  if p.2 then (p.1.elim a v)⁻¹ else p.1.elim a v

def evalW {G : Type*} [Group G] (a : G) (v : ℕ → G) (w : List Letter) : G :=
  (w.map (evalL a v)).prod

@[simp] theorem evalW_nil {G : Type*} [Group G] (a : G) (v : ℕ → G) : evalW a v [] = 1 := rfl

@[simp] theorem evalW_cons {G : Type*} [Group G] (a : G) (v : ℕ → G) (p : Letter)
    (w : List Letter) : evalW a v (p :: w) = evalL a v p * evalW a v w := rfl

@[simp] theorem evalW_append {G : Type*} [Group G] (a : G) (v : ℕ → G) (w w' : List Letter) :
    evalW a v (w ++ w') = evalW a v w * evalW a v w' := by simp [evalW]

@[simp] theorem evalW_invW {G : Type*} [Group G] (a : G) (v : ℕ → G) (w : List Letter) :
    evalW a v (invW w) = (evalW a v w)⁻¹ := by
  rw [evalW, evalW, List.prod_inv_reverse, invW, List.map_reverse, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨o, b⟩ := p
  cases b <;> simp [evalL]

theorem evalW_commW {G : Type*} [Group G] (a : G) (v : ℕ → G) (x y : List Letter) :
    evalW a v (commW x y) = comm (evalW a v x) (evalW a v y) := by simp [commW, comm, mul_assoc]

theorem evalW_cnjW {G : Type*} [Group G] (a : G) (v : ℕ → G) (c : ℕ) (x : List Letter) :
    evalW a v (cnjW c x) = cnj (v c) (evalW a v x) := by simp [cnjW, cnj, evalL, mul_assoc]

theorem evalW_word {G : Type*} [Group G] (a : G) (v : ℕ → G) (t : CTree) :
    evalW a v t.word = t.eval a v := by
  induction t with
  | leaf m c =>
    simp only [word, eval, evalW_commW, evalW_cnjW]
    simp [evalW, evalL]
  | node l r c ihl ihr => simp only [word, eval, evalW_commW, evalW_cnjW, ihl, ihr]
  | sq l c ih => simp only [word, eval, evalW_commW, evalW_cnjW, ih]

/-- The length of the word, computed without building it. -/
def len : CTree → ℕ
  | leaf m _ => 4 * m + 4
  | node l r _ => 2 * l.len + 2 * r.len + 4
  | sq l _ => 4 * l.len + 4

theorem length_word (t : CTree) : t.word.length = t.len := by
  induction t with
  | leaf m c => simp [word, len, commW, cnjW, invW]; ring
  | node l r c ihl ihr => simp [word, len, commW, cnjW, invW, ihl, ihr]; ring
  | sq l c ih => simp [word, len, commW, cnjW, invW, ih]; ring

end CTree

/-! ### Bi-invariant lengths -/

/-- A conjugation-invariant length in which commutators contract quadratically. -/
structure BiLen (U : Type*) [Group U] where
  len : U → ℝ
  nonneg : ∀ g, 0 ≤ len g
  conj : ∀ c g, len (cnj c g) = len g
  comm_mul : ∀ g h, len (comm g h) ≤ 2 * len g * len h
  comm_left : ∀ g h, len (comm g h) ≤ 2 * len g
  comm_right : ∀ g h, len (comm g h) ≤ 2 * len h

namespace CTree

/-- `k` squaring steps on top of `t`, using the variables `b, …, b+k-1`. -/
def amp (t : CTree) (b : ℕ) : ℕ → CTree
  | 0 => t
  | k + 1 => sq (amp t b k) (b + k)

theorem vars_amp (t : CTree) (b k : ℕ) : ∀ i ∈ (amp t b k).vars, i ∈ t.vars ∨ (b ≤ i ∧ i < b + k) := by
  induction k with
  | zero => intro i hi; exact Or.inl hi
  | succ k ih =>
    intro i hi
    simp only [amp, vars, List.mem_cons] at hi
    rcases hi with rfl | hi
    · right; omega
    · rcases ih i hi with h | h
      · exact Or.inl h
      · right; omega

theorem nodup_amp {t : CTree} {b : ℕ} (ht : t.vars.Nodup) (hb : ∀ i ∈ t.vars, i < b) (k : ℕ) :
    (amp t b k).vars.Nodup := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    refine List.nodup_cons.2 ⟨fun hc => ?_, ih⟩
    rcases vars_amp t b k _ hc with h | h
    · have := hb _ h; omega
    · omega

theorem pos_amp {t : CTree} (ht : t.Pos) (b k : ℕ) : (amp t b k).Pos := by
  induction k with
  | zero => exact ht
  | succ k ih => exact ih

/-- A full binary tree of depth `h` whose `i`-th leaf (`o ≤ i < o + 2^h`) is the leaf of
exponent `i+1` followed by `k` squaring steps.  The variables lie in `[s, s + size k h)`. -/
def size (k : ℕ) : ℕ → ℕ
  | 0 => k + 1
  | h + 1 => 2 * size k h + 1

def full (k : ℕ) : ℕ → ℕ → ℕ → CTree
  | 0, o, s => amp (leaf (o + 1) s) (s + 1) k
  | h + 1, o, s => node (full k h o (s + 1)) (full k h (o + 2 ^ h) (s + 1 + size k h)) s

theorem vars_full (k h o s : ℕ) : ∀ i ∈ (full k h o s).vars, s ≤ i ∧ i < s + size k h := by
  induction h generalizing o s with
  | zero =>
    intro i hi
    simp only [size]
    rcases vars_amp _ _ _ i hi with h | h
    · simp [vars] at h; omega
    · omega
  | succ h ih =>
    intro i hi
    simp only [full, vars, List.mem_cons, List.mem_append] at hi
    simp only [size]
    rcases hi with rfl | hi | hi
    · omega
    · have := ih _ _ i hi; omega
    · have := ih _ _ i hi; omega

theorem nodup_full (k h o s : ℕ) : (full k h o s).vars.Nodup := by
  induction h generalizing o s with
  | zero => exact nodup_amp (by simp [vars]) (by simp [vars]) k
  | succ h ih =>
    simp only [full, vars, List.nodup_cons, List.mem_append, not_or, List.nodup_append]
    refine ⟨⟨fun hc => ?_, fun hc => ?_⟩, ih _ _, ih _ _, fun i hi j hj e => ?_⟩
    · have := vars_full _ _ _ _ _ hc; omega
    · have := vars_full _ _ _ _ _ hc; omega
    · have := vars_full _ _ _ _ _ hi; have := vars_full _ _ _ _ _ hj; omega

theorem pos_full (k h o s : ℕ) : (full k h o s).Pos := by
  induction h generalizing o s with
  | zero => exact pos_amp (t := leaf (o + 1) s) (Nat.succ_pos o) _ _
  | succ h ih => exact ⟨ih _ _, ih _ _⟩

variable {U : Type*} [Group U] (L : BiLen U)

theorem amp_small (t : CTree) (b : ℕ) (a : U) (v : ℕ → U) (ht : L.len (t.eval a v) ≤ 1 / 4)
    (k : ℕ) : L.len ((amp t b k).eval a v) ≤ 1 / 4 * (1 / 2) ^ k := by
  induction k with
  | zero => simpa [amp] using ht
  | succ k ih =>
    simp only [amp, eval]
    set x := (amp t b k).eval a v
    have h1 := L.comm_mul x (cnj (v (b + k)) x)
    rw [L.conj] at h1
    have h0 := L.nonneg x
    have h3 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : L.len x * L.len x ≤ 1 / 4 * (1 / 4 * (1 / 2) ^ k) :=
      mul_le_mul (by linarith) ih h0 (by norm_num)
    rw [pow_succ]
    linarith

theorem full_small (k : ℕ) (a : U) (v : ℕ → U) (h o s m : ℕ) (hm1 : o < m) (hm2 : m ≤ o + 2 ^ h)
    (hδ : L.len (a ^ m) ≤ 1 / 8) :
    L.len ((full k h o s).eval a v) ≤ 2 ^ h * (1 / 4 * (1 / 2) ^ k) := by
  induction h generalizing o s with
  | zero =>
    have : m = o + 1 := by simp at hm2; omega
    subst this
    simp only [full, pow_zero, one_mul]
    refine amp_small L _ _ a v ?_ k
    have := L.comm_left (a ^ (o + 1)) (cnj (v s) (a ^ (o + 1)))
    simp only [eval]; linarith
  | succ h ih =>
    simp only [full, eval]
    rw [pow_succ] at hm2
    rw [pow_succ]
    by_cases hm : m ≤ o + 2 ^ h
    · have h1 := ih o (s + 1) hm1 hm
      have h2 := L.comm_left ((full k h o (s + 1)).eval a v)
        (cnj (v s) ((full k h (o + 2 ^ h) (s + 1 + size k h)).eval a v))
      linarith
    · have h1 := ih (o + 2 ^ h) (s + 1 + size k h) (by omega) (by omega)
      have h2 := L.comm_right ((full k h o (s + 1)).eval a v)
        (cnj (v s) ((full k h (o + 2 ^ h) (s + 1 + size k h)).eval a v))
      rw [L.conj] at h2
      linarith

/-- The almost law with `2 ^ h` leaves and `k` final squaring steps. -/
def law (h k : ℕ) : CTree := amp (full h h 0 0) (size h h) k

theorem nodup_law (h k : ℕ) : (law h k).vars.Nodup :=
  nodup_amp (nodup_full _ h 0 0) (fun i hi => by simpa using (vars_full _ h 0 0 i hi).2) k

theorem pos_law (h k : ℕ) : (law h k).Pos := pos_amp (pos_full _ h 0 0) _ k

theorem law_small (h k : ℕ) (a : U) (v : ℕ → U)
    (ha : ∃ m, 0 < m ∧ m ≤ 2 ^ h ∧ L.len (a ^ m) ≤ 1 / 8) :
    L.len ((law h k).eval a v) ≤ (1 / 2) ^ k := by
  obtain ⟨m, hm1, hm2, hm⟩ := ha
  have h1 := full_small L h a v h 0 0 m hm1 (by simpa using hm2) hm
  have e : (2 : ℝ) ^ h * (1 / 4 * (1 / 2) ^ h) = 1 / 4 := by
    rw [one_div_pow]; field_simp
  have h2 := amp_small L _ (size h h) a v (h1.trans e.le) k
  have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  unfold law; linarith

end CTree

end GapTheory
