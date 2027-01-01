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

public import CriticalFPP.Defs

/-!
# Finite expectations and weighted walks

Expectations under finitely many independent coins, and least costs of weighted walks.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset
open Classical

noncomputable section

/-! ### Finite product expectations -/

section Prob
variable {E : Type*} [Fintype E]

/-- Weight of a configuration when coordinate `e` is `true` with probability `r e`. -/
def wt (r : E → ℝ) (ω : E → Bool) : ℝ := ∏ e, if ω e then r e else 1 - r e

/-- Expectation under independent coins. -/
def ex (r : E → ℝ) (f : (E → Bool) → ℝ) : ℝ := ∑ ω, wt r ω * f ω

/-- Indicator. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

/-- Admissible coin biases. -/
def Bias (r : E → ℝ) : Prop := ∀ e, 0 ≤ r e ∧ r e ≤ 1

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
lemma ind_neg {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind, h]
lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hp : P
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg _
lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [ind, hp, hq]
lemma ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

lemma wt_nonneg {r : E → ℝ} (hr : Bias r) (ω : E → Bool) : 0 ≤ wt r ω :=
  prod_nonneg fun e _ => by
    split_ifs
    · exact (hr e).1
    · linarith [(hr e).2]

lemma ex_prod (r : E → ℝ) (g : E → Bool → ℝ) :
    ex r (fun ω => ∏ e, g e (ω e)) = ∏ e, (r e * g e true + (1 - r e) * g e false) := by
  unfold ex wt
  simp_rw [← prod_mul_distrib]
  have := Fintype.prod_sum (fun e (b : Bool) => (if b then r e else 1 - r e) * g e b)
  rw [← this]
  simp

lemma ex_const (r : E → ℝ) (c : ℝ) : ex r (fun _ => c) = c := by
  have := ex_prod r (fun _ _ => 1)
  simp only [prod_const_one, mul_one, add_sub_cancel] at this
  unfold ex at *; simp only [mul_one] at this
  rw [← sum_mul, this, one_mul]

lemma ex_add (r : E → ℝ) (f g : (E → Bool) → ℝ) :
    ex r (fun ω => f ω + g ω) = ex r f + ex r g := by
  simp [ex, mul_add, sum_add_distrib]

lemma ex_sub (r : E → ℝ) (f g : (E → Bool) → ℝ) :
    ex r (fun ω => f ω - g ω) = ex r f - ex r g := by
  simp [ex, mul_sub, sum_sub_distrib]

lemma ex_mul_left (r : E → ℝ) (c : ℝ) (f : (E → Bool) → ℝ) :
    ex r (fun ω => c * f ω) = c * ex r f := by
  simp [ex, mul_sum, mul_left_comm]

lemma ex_mono {r : E → ℝ} (hr : Bias r) {f g : (E → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    ex r f ≤ ex r g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (wt_nonneg hr ω)

lemma ex_le_const {r : E → ℝ} (hr : Bias r) {f : (E → Bool) → ℝ} {c : ℝ} (h : ∀ ω, f ω ≤ c) :
    ex r f ≤ c := (ex_mono hr h).trans_eq (ex_const r c)

lemma const_le_ex {r : E → ℝ} (hr : Bias r) {f : (E → Bool) → ℝ} {c : ℝ} (h : ∀ ω, c ≤ f ω) :
    c ≤ ex r f := (ex_const r c).symm.trans_le (ex_mono hr h)

lemma ex_congr (r : E → ℝ) {f g : (E → Bool) → ℝ} (h : ∀ ω, f ω = g ω) : ex r f = ex r g := by
  rw [funext h]

lemma ex_sum {ι : Type*} (r : E → ℝ) (s : Finset ι) (f : ι → (E → Bool) → ℝ) :
    ex r (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, ex r (f i) := by
  unfold ex; simp_rw [mul_sum]; exact sum_comm

/-- `f` does not depend on coordinate `e`. -/
def Indep (e : E) {α : Type*} (f : (E → Bool) → α) : Prop :=
  ∀ ω b, f (Function.update ω e b) = f ω

lemma wt_update (r : E → ℝ) (ω : E → Bool) (e : E) (b : Bool) :
    wt r (Function.update ω e b) =
      (if b then r e else 1 - r e) * ∏ i ∈ univ.erase e, if ω i then r i else 1 - r i := by
  unfold wt
  rw [← mul_prod_erase univ _ (mem_univ e)]
  simp only [Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]

lemma wt_eq (r : E → ℝ) (ω : E → Bool) (e : E) :
    wt r ω = (if ω e then r e else 1 - r e) * ∏ i ∈ univ.erase e, if ω i then r i else 1 - r i := by
  rw [← wt_update, Function.update_eq_self]

lemma sum_flip (e : E) (g : (E → Bool) → ℝ) :
    ∑ ω, g (Function.update ω e (!ω e)) = ∑ ω, g ω := by
  refine Fintype.sum_equiv ⟨fun ω => Function.update ω e (!ω e),
    fun ω => Function.update ω e (!ω e), ?_, ?_⟩ _ _ (fun _ => rfl) <;> intro ω <;> simp

/-- Conditioning on one coin. -/
lemma ex_split (r : E → ℝ) (e : E) (f f1 f0 : (E → Bool) → ℝ) (h1 : Indep e f1) (h0 : Indep e f0)
    (hf1 : ∀ ω, ω e = true → f ω = f1 ω) (hf0 : ∀ ω, ω e = false → f ω = f0 ω) :
    ex r f = r e * ex r f1 + (1 - r e) * ex r f0 := by
  rw [← ex_mul_left, ← ex_mul_left, ← ex_add]
  set g : (E → Bool) → ℝ := fun ω => wt r ω * (r e * f1 ω + (1 - r e) * f0 ω)
  set h : (E → Bool) → ℝ := fun ω => wt r ω * f ω
  have key : ∀ ω, h ω + h (Function.update ω e (!ω e)) = g ω + g (Function.update ω e (!ω e)) := by
    intro ω
    simp only [h, g, h1 ω, h0 ω]
    rw [wt_update, wt_eq r ω e]
    cases hb : ω e
    · rw [hf0 ω hb, hf1 (Function.update ω e (!false)) (by simp)]
      rw [h1 ω]; simp; ring
    · rw [hf1 ω hb, hf0 (Function.update ω e (!true)) (by simp)]
      rw [h0 ω]; simp; ring
  have : ∑ ω, (h ω + h (Function.update ω e (!ω e))) =
      ∑ ω, (g ω + g (Function.update ω e (!ω e))) := sum_congr rfl fun ω _ => key ω
  rw [sum_add_distrib, sum_add_distrib, sum_flip e h, sum_flip e g] at this
  change ∑ ω, h ω = ∑ ω, g ω
  linarith

lemma sum_univ_irrel {α : Type*} (i j : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@univ α i) f = @Finset.sum α ℝ _ (@univ α j) f := by
  rw [Subsingleton.elim i j]

lemma ex_eq_sum [i : Fintype (E → Bool)] (r : E → ℝ) (f : (E → Bool) → ℝ) :
    ex r f = ∑ ω, wt r ω * f ω := sum_univ_irrel _ i _

lemma ex_group {N : ℕ} (r : E → ℝ) (g : E → (Fin N → Bool) → ℝ) :
    ex (fun i : E × Fin N => r i.1) (fun ω => ∏ e, g e fun j => ω (e, j)) =
      ∏ e, ex (fun _ : Fin N => r e) (g e) := by
  simp only [ex_eq_sum]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.curry E (Fin N) Bool) _ _ fun ω => ?_
  simp only [wt, Fintype.prod_prod_type, prod_mul_distrib]
  rfl

lemma ex_split' (r : E → ℝ) (e : E) (f f1 f0 : (E → Bool) → ℝ)
    (h1 : ∀ ω ω', (∀ i, i ≠ e → ω i = ω' i) → f1 ω = f1 ω')
    (h0 : ∀ ω ω', (∀ i, i ≠ e → ω i = ω' i) → f0 ω = f0 ω')
    (hf1 : ∀ ω, ω e = true → f ω = f1 ω) (hf0 : ∀ ω, ω e = false → f ω = f0 ω) :
    ex r f = r e * ex r f1 + (1 - r e) * ex r f0 :=
  ex_split r e f f1 f0 (fun _ _ => h1 _ _ fun _ hi => Function.update_of_ne hi _ _)
    (fun _ _ => h0 _ _ fun _ hi => Function.update_of_ne hi _ _) hf1 hf0

end Prob

/-! ### Weighted walks -/

section Path
variable {V : Type*}

/-- A finite walk of total cost `c`. -/
inductive Path (st : V → V → ℕ → Prop) : V → V → ℕ → Prop
  | nil (x : V) : Path st x x 0
  | cons {x y z : V} {w c : ℕ} : st x y w → Path st y z c → Path st x z (w + c)

variable {st st' : V → V → ℕ → Prop}

lemma Path.trans {x y z : V} {c d : ℕ} (h : Path st x y c) (h' : Path st y z d) :
    Path st x z (c + d) := by
  induction h with
  | nil => simpa using h'
  | cons hs _ ih => rw [add_assoc]; exact Path.cons hs (ih h')

lemma Path.single {x y : V} {w : ℕ} (h : st x y w) : Path st x y w := by
  simpa using Path.cons h (Path.nil y)

lemma Path.tail {x y z : V} {c w : ℕ} (h : Path st x y c) (hs : st y z w) : Path st x z (c + w) :=
  h.trans (Path.single hs)

/-- Simulation of walks. -/
lemma Path.sim {W : Type*} {st2 : W → W → ℕ → Prop} (f : V → W)
    (h : ∀ x y w, st x y w → ∃ c ≤ w, Path st2 (f x) (f y) c) {x y : V} {c : ℕ}
    (hp : Path st x y c) : ∃ c' ≤ c, Path st2 (f x) (f y) c' := by
  induction hp with
  | nil x => exact ⟨0, le_rfl, Path.nil _⟩
  | cons hs _ ih =>
    obtain ⟨a, ha, h1⟩ := h _ _ _ hs
    obtain ⟨b, hb, h2⟩ := ih
    exact ⟨a + b, add_le_add ha hb, h1.trans h2⟩

lemma Path.mono (h : ∀ x y w, st x y w → st' x y w) {x y : V} {c : ℕ} (hp : Path st x y c) :
    Path st' x y c := by
  induction hp with
  | nil x => exact Path.nil x
  | cons hs _ ih => exact Path.cons (h _ _ _ hs) ih

/-- Dual bound. -/
lemma Path.dual (D : V → ℕ∞) (h : ∀ x y w, st x y w → D y ≤ D x + w) {x y : V} {c : ℕ}
    (hp : Path st x y c) : D y ≤ D x + c := by
  induction hp with
  | nil x => simp
  | cons hs _ ih =>
    calc _ ≤ _ := ih
      _ ≤ _ := by rw [Nat.cast_add, ← add_assoc]; gcongr; exact h _ _ _ hs

/-- Some walk from `S` to `A` costs at most `k`. -/
def Within (st : V → V → ℕ → Prop) (S A : Set V) (k : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ A, ∃ c ≤ k, Path st x y c

/-- Least cost, in `ℕ∞`. -/
def edist (st : V → V → ℕ → Prop) (S A : Set V) : ℕ∞ :=
  ⨅ (x ∈ S) (y ∈ A) (c : ℕ) (_ : Path st x y c), (c : ℕ∞)

lemma edist_le {S A : Set V} {x y : V} {c : ℕ} (hx : x ∈ S) (hy : y ∈ A) (hp : Path st x y c) :
    edist st S A ≤ c :=
  iInf_le_of_le x <| iInf_le_of_le hx <| iInf_le_of_le y <| iInf_le_of_le hy <|
    iInf_le_of_le c <| iInf_le_of_le hp le_rfl

lemma le_edist {S A : Set V} {m : ℕ∞}
    (h : ∀ x ∈ S, ∀ y ∈ A, ∀ c, Path st x y c → m ≤ c) : m ≤ edist st S A := by
  simp only [edist, le_iInf_iff]; exact h

lemma edist_le_iff {S A : Set V} {k : ℕ} : edist st S A ≤ k ↔ Within st S A k := by
  constructor
  · intro h
    by_contra hn
    have : ((k + 1 : ℕ) : ℕ∞) ≤ edist st S A := le_edist fun x hx y hy c hp => by
      exact_mod_cast (Nat.succ_le_of_lt (not_le.1 fun hc => hn ⟨x, hx, y, hy, c, hc, hp⟩))
    have := this.trans h
    norm_cast at this
    omega
  · rintro ⟨x, hx, y, hy, c, hc, hp⟩
    exact (edist_le hx hy hp).trans (by exact_mod_cast hc)

/-- Least cost as a natural number (0 if there is no walk). -/
def dist (st : V → V → ℕ → Prop) (S A : Set V) : ℕ := sInf {c | ∃ x ∈ S, ∃ y ∈ A, Path st x y c}

lemma dist_spec {S A : Set V} (h : ∃ k, Within st S A k) :
    ∃ x ∈ S, ∃ y ∈ A, Path st x y (dist st S A) := by
  obtain ⟨k, x, hx, y, hy, c, _, hp⟩ := h
  exact Nat.sInf_mem (s := {c | ∃ x ∈ S, ∃ y ∈ A, Path st x y c}) ⟨c, x, hx, y, hy, hp⟩

lemma dist_le {S A : Set V} {x y : V} {c : ℕ} (hx : x ∈ S) (hy : y ∈ A) (hp : Path st x y c) :
    dist st S A ≤ c := Nat.sInf_le ⟨x, hx, y, hy, hp⟩

lemma dist_le_iff {S A : Set V} (h : ∃ k, Within st S A k) {k : ℕ} :
    dist st S A ≤ k ↔ Within st S A k := by
  constructor
  · intro hk
    obtain ⟨x, hx, y, hy, hp⟩ := dist_spec h
    exact ⟨x, hx, y, hy, _, hk, hp⟩
  · rintro ⟨x, hx, y, hy, c, hc, hp⟩
    exact (dist_le hx hy hp).trans hc

lemma dist_eq_of_iff {W : Type*} {st2 : W → W → ℕ → Prop} {S A : Set V} {S2 A2 : Set W}
    (h : ∀ k, Within st S A k ↔ Within st2 S2 A2 k) : dist st S A = dist st2 S2 A2 := by
  by_cases hex : ∃ k, Within st S A k
  · have hex2 : ∃ k, Within st2 S2 A2 k := by simpa only [h] using hex
    exact le_antisymm ((dist_le_iff hex).2 ((h _).2 ((dist_le_iff hex2).1 le_rfl)))
      ((dist_le_iff hex2).2 ((h _).1 ((dist_le_iff hex).1 le_rfl)))
  · have e1 : {c | ∃ x ∈ S, ∃ y ∈ A, Path st x y c} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, y, hy, hp⟩; exact hex ⟨c, x, hx, y, hy, c, le_rfl, hp⟩
    have e2 : {c | ∃ x ∈ S2, ∃ y ∈ A2, Path st2 x y c} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, y, hy, hp⟩; exact hex ⟨c, (h c).2 ⟨x, hx, y, hy, c, le_rfl, hp⟩⟩
    simp [dist, e1, e2]

end Path

end
end CriticalFPP.Proof

