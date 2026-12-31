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

public import Fried.HalfModel
public import Fried.Growth.Chain
public import Fried.Final.Basic

/-! The crossings of a filling pair, their cyclic order along the curves, and the gluing of
squares they determine once each crossing has a sign. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.NormalForm

open Set Filter Topology Fried.Growth Equiv

noncomputable section

/-! ### Cyclic order on a finite set of points of circles -/

/-- The representative in `[0, 1)`. -/
def crep (x : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 x

@[simp] lemma coe_crep (x : UnitAddCircle) : (crep x : UnitAddCircle) = x := AddCircle.coe_equivIco

lemma crep_mem (x : UnitAddCircle) : crep x ∈ Ico (0 : ℝ) 1 := by
  simpa [crep] using (AddCircle.equivIco 1 0 x).2

/-- Forward distance in `(0, 1]`. -/
def gap (x y : UnitAddCircle) : ℝ := if crep (y - x) = 0 then 1 else crep (y - x)

lemma gap_pos (x y : UnitAddCircle) : 0 < gap x y := by
  unfold gap; split_ifs with h
  · exact one_pos
  · exact (crep_mem _).1.lt_of_ne (Ne.symm h)

lemma gap_le (x y : UnitAddCircle) : gap x y ≤ 1 := by
  unfold gap; split_ifs
  · exact le_rfl
  · exact (crep_mem _).2.le

@[simp] lemma coe_gap (x y : UnitAddCircle) : (gap x y : UnitAddCircle) = y - x := by
  unfold gap; split_ifs with h
  · rw [← coe_crep (y - x), h]; simp
  · exact coe_crep _

lemma add_gap (x y : UnitAddCircle) : x + (gap x y : UnitAddCircle) = y := by simp

lemma coe_inj_Ioc {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (h : (s : UnitAddCircle) = t) : s = t := by
  obtain ⟨k, rfl⟩ := coe_eq_coe.1 h
  have h1 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
  have : k = 0 := by
    have := (Int.cast_lt (R := ℝ)).1 (show (k : ℝ) < ((1 : ℤ) : ℝ) by simpa using h1)
    have := (Int.cast_lt (R := ℝ)).1 (show ((-1 : ℤ) : ℝ) < k by simpa using h2)
    omega
  simp [this]

lemma gap_eq {x y : UnitAddCircle} {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    (h : x + (d : UnitAddCircle) = y) : gap x y = d :=
  coe_inj_Ioc ⟨gap_pos x y, gap_le x y⟩ hd (add_left_cancel ((add_gap x y).trans h.symm))

lemma gap_self (x : UnitAddCircle) : gap x x = 1 := gap_eq ⟨one_pos, le_rfl⟩ (by simp)

lemma gap_add {x y z : UnitAddCircle} (h : gap x y < gap x z) : gap x y + gap y z = gap x z := by
  have : gap y z = gap x z - gap x y := gap_eq ⟨sub_pos.2 h, by linarith [gap_le x z, gap_pos x y]⟩
    (by rw [AddCircle.coe_sub]; simp)
  rw [this]; ring

/-- Finite labeled points on circles, distinct on each circle. -/
structure Cyc (Q L : Type) where
  lab : Q → L
  pos : Q → UnitAddCircle
  inj : ∀ q r, lab q = lab r → pos q = pos r → q = r

namespace Cyc
variable {Q L : Type} [Finite Q] (C : Cyc Q L)

lemma exists_next (q : Q) : ∃ r, C.lab r = C.lab q ∧
    ∀ s, C.lab s = C.lab q → gap (C.pos q) (C.pos r) ≤ gap (C.pos q) (C.pos s) := by
  obtain ⟨r, hr, h⟩ := Set.exists_min_image {r | C.lab r = C.lab q}
    (fun r => gap (C.pos q) (C.pos r)) (toFinite _) ⟨q, rfl⟩
  exact ⟨r, hr, h⟩

/-- The next point along the circle. -/
def next (q : Q) : Q := (C.exists_next q).choose

/-- The length of the arc to the next point. -/
def len (q : Q) : ℝ := gap (C.pos q) (C.pos (C.next q))

@[simp] lemma lab_next (q : Q) : C.lab (C.next q) = C.lab q := (C.exists_next q).choose_spec.1

lemma len_le {q s : Q} (h : C.lab s = C.lab q) : C.len q ≤ gap (C.pos q) (C.pos s) :=
  (C.exists_next q).choose_spec.2 s h

lemma len_pos (q : Q) : 0 < C.len q := gap_pos _ _
lemma len_le_one (q : Q) : C.len q ≤ 1 := gap_le _ _

lemma pos_next (q : Q) : C.pos (C.next q) = C.pos q + C.len q := (add_gap _ _).symm

/-- No point lies strictly inside an arc. -/
lemma not_inside {q s : Q} (h : C.lab s = C.lab q) {d : ℝ} (hd : d ∈ Ioo 0 (C.len q)) :
    C.pos q + (d : UnitAddCircle) ≠ C.pos s := fun e => by
  have := C.len_le h
  rw [gap_eq ⟨hd.1, hd.2.le.trans (C.len_le_one q)⟩ e] at this
  linarith [hd.2]

lemma next_eq {q r : Q} (h : C.lab r = C.lab q) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    (e : C.pos q + (d : UnitAddCircle) = C.pos r)
    (hno : ∀ s, C.lab s = C.lab q → ∀ d' ∈ Ioo 0 d, C.pos q + (d' : UnitAddCircle) ≠ C.pos s) :
    C.next q = r := by
  have h1 := C.len_le h
  rw [gap_eq hd e] at h1
  rcases h1.lt_or_eq with h1 | h1
  · exact absurd (C.pos_next q).symm (hno _ (C.lab_next q) _ ⟨C.len_pos q, h1⟩)
  · refine C.inj _ _ ((C.lab_next q).trans h.symm) ?_
    rw [C.pos_next, h1, e]

lemma next_injective : Function.Injective C.next := by
  have key : ∀ q q', C.next q = C.next q' → C.len q < C.len q' → False := by
    intro q q' e hlt
    have hl : C.lab q = C.lab q' := by rw [← C.lab_next q, e, C.lab_next]
    refine C.not_inside hl (d := C.len q' - C.len q) ⟨sub_pos.2 hlt, by linarith [C.len_pos q]⟩ ?_
    have := C.pos_next q
    rw [e, C.pos_next] at this
    rw [AddCircle.coe_sub, ← add_sub_assoc, this, add_sub_cancel_right]
  intro q q' e
  rcases lt_trichotomy (C.len q) (C.len q') with h | h | h
  · exact (key _ _ e h).elim
  · refine C.inj _ _ (by rw [← C.lab_next q, e, C.lab_next]) ?_
    have := C.pos_next q
    rw [e, C.pos_next, h] at this
    exact (add_right_cancel this).symm
  · exact (key _ _ e.symm h).elim

/-- The successor permutation. -/
def perm : Perm Q := Equiv.ofBijective C.next (Finite.injective_iff_bijective.1 C.next_injective)

@[simp] lemma perm_apply (q : Q) : C.perm q = C.next q := rfl

lemma reach {q s : Q} (h : C.lab s = C.lab q) : ∃ n : ℕ, C.next^[n + 1] q = s := by
  classical
  have := Fintype.ofFinite Q
  generalize hm : (Finset.univ.filter fun r => C.lab r = C.lab q ∧
    gap (C.pos q) (C.pos r) < gap (C.pos q) (C.pos s)).card = m
  induction m using Nat.strong_induction_on generalizing q with
  | _ m ih =>
  rcases (C.len_le h).eq_or_lt with e | hlt
  · exact ⟨0, C.inj _ _ ((C.lab_next q).trans h.symm)
      (show C.pos (C.next q) = _ by rw [C.pos_next, e, add_gap])⟩
  have hs : C.lab s = C.lab (C.next q) := by rw [C.lab_next, h]
  have hsum : C.len q + gap (C.pos (C.next q)) (C.pos s) = gap (C.pos q) (C.pos s) := gap_add hlt
  suffices hcard : (Finset.univ.filter fun r => C.lab r = C.lab (C.next q) ∧
      gap (C.pos (C.next q)) (C.pos r) < gap (C.pos (C.next q)) (C.pos s)).card < m by
    obtain ⟨n, hn⟩ := ih _ hcard hs rfl
    exact ⟨n + 1, hn⟩
  rw [← hm]; refine Finset.card_lt_card ?_; rw [Finset.ssubset_iff_of_subset]
  · refine ⟨C.next q, Finset.mem_filter.2 ⟨Finset.mem_univ _, C.lab_next q, hlt⟩, ?_⟩
    simp [gap_self, (gap_le _ _).not_gt]
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C.lab_next] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have : gap (C.pos q) (C.pos r) = C.len q + gap (C.pos (C.next q)) (C.pos r) :=
      gap_eq ⟨add_pos (C.len_pos q) (gap_pos _ _), by linarith [gap_le (C.pos q) (C.pos s)]⟩
        (by rw [AddCircle.coe_add, ← add_assoc, ← C.pos_next, add_gap])
    linarith [hr.2]

lemma lab_iter (n : ℕ) (q : Q) : C.lab (C.next^[n] q) = C.lab q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', C.lab_next, ih]

lemma sameCycle (q r : Q) : C.perm.SameCycle q r ↔ C.lab q = C.lab r := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact (C.lab_iter n q).symm
  · intro h
    obtain ⟨n, hn⟩ := C.reach h.symm
    exact ⟨(n + 1 : ℕ), by rw [zpow_natCast, Perm.coe_pow]; exact hn⟩

/-- The point of the circle at parameter `u ∈ [0, 1]` of the arc after `q`. -/
def arc (q : Q) (u : ℝ) : UnitAddCircle := C.pos q + ((u * C.len q : ℝ) : UnitAddCircle)

@[simp] lemma arc_zero (q : Q) : C.arc q 0 = C.pos q := by simp [arc]
@[simp] lemma arc_one (q : Q) : C.arc q 1 = C.pos (C.next q) := by simp [arc, C.pos_next]

@[fun_prop] lemma continuous_arc (q : Q) : Continuous (C.arc q) := by unfold arc; fun_prop

lemma arc_ne {q s : Q} (h : C.lab s = C.lab q) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    C.arc q u ≠ C.pos s :=
  C.not_inside h ⟨mul_pos hu.1 (C.len_pos q), mul_lt_of_lt_one_left (C.len_pos q) hu.2⟩

lemma arc_inj {q r : Q} (h : C.lab q = C.lab r) {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hv : v ∈ Ico (0 : ℝ) 1) (e : C.arc q u = C.arc r v) : q = r ∧ u = v := by
  have hu' : u * C.len q < C.len q := mul_lt_of_lt_one_left (C.len_pos q) hu.2
  have hv' : v * C.len r < C.len r := mul_lt_of_lt_one_left (C.len_pos r) hv.2
  have hu0 := mul_nonneg hu.1 (C.len_pos q).le
  have hv0 := mul_nonneg hv.1 (C.len_pos r).le
  have key : ∀ {q r : Q} {a b : ℝ}, C.lab q = C.lab r → 0 ≤ b → b < a → a < C.len q →
      C.pos q + (a : UnitAddCircle) ≠ C.pos r + b := fun {q r a b} h hb hab ha e =>
    C.not_inside h.symm ⟨sub_pos.2 hab, by linarith⟩ (by
      rw [AddCircle.coe_sub, ← add_sub_assoc, e, add_sub_cancel_right])
  rcases lt_trichotomy (u * C.len q) (v * C.len r) with h1 | h1 | h1
  · exact (key h.symm hu0 h1 hv' e.symm).elim
  · unfold arc at e
    rw [h1] at e
    obtain rfl := C.inj _ _ h (add_right_cancel e)
    exact ⟨rfl, mul_right_cancel₀ (C.len_pos q).ne' h1⟩
  · exact (key h hv0 h1 hu' e).elim

/-- Every point of a circle carrying a point lies on an arc. -/
lemma exists_arc (q₀ : Q) (x : UnitAddCircle) :
    ∃ q, C.lab q = C.lab q₀ ∧ ∃ u ∈ Ico (0 : ℝ) 1, C.arc q u = x := by
  obtain ⟨q, hq, hmin⟩ := Set.exists_min_image {r | C.lab r = C.lab q₀}
    (fun r => gap (C.pos r) x) (toFinite _) ⟨q₀, rfl⟩
  have hq : C.lab q = C.lab q₀ := hq
  have hle : gap (C.pos q) x ≤ C.len q := by
    by_contra hlt
    push Not at hlt
    have h1 : C.len q + gap (C.pos (C.next q)) x = gap (C.pos q) x := gap_add hlt
    have h2 := hmin (C.next q) ((C.lab_next q).trans hq)
    linarith [C.len_pos q]
  rcases hle.lt_or_eq with hlt | e
  · refine ⟨q, hq, gap (C.pos q) x / C.len q, ⟨(div_pos (gap_pos _ _) (C.len_pos q)).le,
      (div_lt_one (C.len_pos q)).2 hlt⟩, ?_⟩
    rw [arc, div_mul_cancel₀ _ (C.len_pos q).ne', add_gap]
  · exact ⟨C.next q, (C.lab_next q).trans hq, 0, ⟨le_rfl, one_pos⟩, by
      rw [arc_zero, C.pos_next, ← e, add_gap]⟩

end Cyc

/-! ### Lifting a permutation to oriented cells -/

lemma bool_cases (b c : Bool) : b = c ∨ b = !c := by cases b <;> cases c <;> simp

@[simp] lemma hturn_hturn {Q : Type} (x : Q × Bool) : halfTurn (halfTurn x) = x := by
  simp [halfTurn]

@[simp] lemma hturn_fst {Q : Type} (x : Q × Bool) : (halfTurn x).1 = x.1 := rfl

/-- One step of `lift2`. -/
def step2 {Q : Type} (σ : Perm Q) (d : Q → Bool) (x : Q × Bool) : Q × Bool :=
  if x.2 = d x.1 then (σ x.1, d (σ x.1)) else (σ.symm x.1, !d (σ.symm x.1))

@[simp] lemma step2_fwd {Q : Type} (σ : Perm Q) (d : Q → Bool) (q : Q) :
    step2 σ d (q, d q) = (σ q, d (σ q)) := by simp [step2]

@[simp] lemma step2_bwd {Q : Type} (σ : Perm Q) (d : Q → Bool) (q : Q) :
    step2 σ d (q, !d q) = (σ.symm q, !d (σ.symm q)) := by simp [step2]

/-- The permutation of `Q × Bool` that follows `σ` on the cells `(q, d q)` and its inverse on
the turned cells. -/
def lift2 {Q : Type} (σ : Perm Q) (d : Q → Bool) : Perm (Q × Bool) where
  toFun := step2 σ d
  invFun := step2 σ.symm d
  left_inv := by
    rintro ⟨q, b⟩; rcases bool_cases b (d q) with rfl | rfl <;> simp
  right_inv := by
    rintro ⟨q, b⟩; rcases bool_cases b (d q) with rfl | rfl <;> simp

@[simp] lemma lift2_apply {Q : Type} (σ : Perm Q) (d : Q → Bool) (x : Q × Bool) :
    lift2 σ d x = step2 σ d x := rfl

@[simp] lemma lift2_symm_apply {Q : Type} (σ : Perm Q) (d : Q → Bool) (x : Q × Bool) :
    (lift2 σ d).symm x = step2 σ.symm d x := rfl

lemma lift2_turn {Q : Type} (σ : Perm Q) (d : Q → Bool) (x : Q × Bool) :
    lift2 σ d (halfTurn x) = halfTurn ((lift2 σ d).symm x) := by
  obtain ⟨q, b⟩ := x
  rcases bool_cases b (d q) with rfl | rfl <;> simp [halfTurn]

lemma lift2_ne {Q : Type} (σ : Perm Q) (d : Q → Bool) (x : Q × Bool) :
    lift2 σ d x ≠ halfTurn x := by
  obtain ⟨q, b⟩ := x
  intro e
  have e1 := congrArg Prod.fst e
  rcases bool_cases b (d q) with rfl | rfl <;> simp at e e1 <;> simp [e1, halfTurn] at e

lemma lift2_iter {Q : Type} (σ : Perm Q) (d : Q → Bool) (n : ℕ) (q : Q) :
    (lift2 σ d)^[n] (q, d q) = (σ^[n] q, d (σ^[n] q)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, lift2_apply, step2_fwd,
      Function.iterate_succ_apply']

lemma sameCycle_of_step {X Y : Type} [Finite X] {f : Perm X} {g : Perm Y} (m : X → Y)
    (hm : ∀ x, g.SameCycle (m x) (m (f x))) {x y : X} (h : f.SameCycle x y) :
    g.SameCycle (m x) (m y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow]
  clear h
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hm _)

lemma sameCycle_apply' {X : Type} (f : Perm X) (x : X) : f.SameCycle x (f x) := ⟨1, by simp⟩

lemma sameCycle_symm_apply' {X : Type} (f : Perm X) (x : X) : f.SameCycle x (f.symm x) :=
  ⟨-1, by simp⟩

lemma lift2_sameCycle {Q : Type} [Finite Q] (σ : Perm Q) (d : Q → Bool) (x y : Q × Bool) :
    ((lift2 σ d).SameCycle x y ∨ (lift2 σ d).SameCycle (halfTurn x) y) ↔
      σ.SameCycle x.1 y.1 := by
  have fwd : ∀ {x y : Q × Bool}, (lift2 σ d).SameCycle x y → σ.SameCycle x.1 y.1 :=
    sameCycle_of_step Prod.fst fun ⟨q, b⟩ => by
      rcases bool_cases b (d q) with rfl | rfl
      · simpa using sameCycle_apply' σ q
      · simpa using sameCycle_symm_apply' σ q
  refine ⟨fun h => h.elim fwd fun h => fwd (x := halfTurn x) h, fun h => ?_⟩
  have base : ∀ q r, σ.SameCycle q r → (lift2 σ d).SameCycle (q, d q) (r, d r) := fun q r h =>
    sameCycle_of_step (fun q => (q, d q)) (fun q => by
      simpa using sameCycle_apply' (lift2 σ d) (q, d q)) h
  have base' : ∀ q r, σ.SameCycle q r → (lift2 σ d).SameCycle (q, !d q) (r, !d r) := fun q r h =>
    (sameCycle_of_step (fun q => (q, !d q)) (fun q => by
      simpa using (sameCycle_apply' (lift2 σ d) (σ q, !d (σ q))).symm) h)
  obtain ⟨q, b⟩ := x
  obtain ⟨r, c⟩ := y
  rcases bool_cases b (d q) with rfl | rfl <;> rcases bool_cases c (d r) with rfl | rfl
  · exact Or.inl (base _ _ h)
  · exact Or.inr (base' _ _ h)
  · exact Or.inr (by simpa [halfTurn] using base _ _ h)
  · exact Or.inl (base' _ _ h)

/-! ### Crossings of a filling pair -/

variable {S : Surface} {A B : Type} (P : FillingPair S A B)

/-- A crossing of curve `a` with curve `b`. -/
@[ext] structure Cross where
  a : A
  b : B
  s : UnitAddCircle
  t : UnitAddCircle
  eq : P.curve (.inl a) s = P.curve (.inr b) t

namespace Cross
variable {P}

/-- The crossing point. -/
def pt (q : Cross P) : S := P.curve (.inl q.a) q.s

lemma pt_eq (q : Cross P) : P.curve (.inr q.b) q.t = q.pt := q.eq.symm

lemma eq_of_left {q r : Cross P} (h : q.a = r.a) (e : q.s = r.s) : q = r := by
  obtain ⟨a, b, s, t, h1⟩ := q
  obtain ⟨a', b', s', t', h2⟩ := r
  simp only at h e; subst h e
  obtain rfl : b = b' := by
    by_contra hne
    exact disjoint_left.1 (P.disjoint (.inr b) (.inr b') (by simpa using hne) rfl)
      ⟨t, h1.symm⟩ ⟨t', h2.symm⟩
  obtain rfl := (P.essential _).1 (h1.symm.trans h2)
  rfl

lemma eq_of_right {q r : Cross P} (h : q.b = r.b) (e : q.t = r.t) : q = r := by
  obtain ⟨a, b, s, t, h1⟩ := q
  obtain ⟨a', b', s', t', h2⟩ := r
  simp only at h e; subst h e
  obtain rfl : a = a' := by
    by_contra hne
    exact disjoint_left.1 (P.disjoint (.inl a) (.inl a') (by simpa using hne) rfl)
      ⟨s, h1⟩ ⟨s', h2⟩
  obtain rfl := (P.essential _).1 (h1.trans h2.symm)
  rfl

lemma pt_injective : Function.Injective (pt (P := P)) := by
  intro q r e
  have ha : q.a = r.a := by
    by_contra hne
    exact disjoint_left.1 (P.disjoint (.inl q.a) (.inl r.a) (by simpa using hne) rfl)
      ⟨q.s, rfl⟩ ⟨r.s, e.symm⟩
  refine eq_of_left ha ((P.essential (.inl q.a)).1 ?_)
  unfold pt at e; rwa [← ha] at e

variable (P)

lemma finite_pair (a : A) (b : B) :
    {st : UnitAddCircle × UnitAddCircle | P.curve (.inl a) st.1 = P.curve (.inr b) st.2}.Finite :=
  encard_ne_top_iff.1 (P.minimal a b).1

instance : Finite (Cross P) := by
  have := P.finite
  have : Finite A := Finite.of_injective (Sum.inl : A → A ⊕ B) Sum.inl_injective
  have : Finite B := Finite.of_injective (Sum.inr : B → A ⊕ B) Sum.inr_injective
  have : ∀ ab : A × B, Finite {st : UnitAddCircle × UnitAddCircle |
      P.curve (.inl ab.1) st.1 = P.curve (.inr ab.2) st.2} := fun ab => finite_pair P ab.1 ab.2
  exact Finite.of_injective (β := Σ ab : A × B, {st : UnitAddCircle × UnitAddCircle |
      P.curve (.inl ab.1) st.1 = P.curve (.inr ab.2) st.2})
    (fun q => ⟨(q.a, q.b), ⟨(q.s, q.t), q.eq⟩⟩) (by
      rintro ⟨a, b, s, t, _⟩ ⟨a', b', s', t', _⟩ e
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, e⟩ := e
      simp only [heq_eq_eq, Subtype.mk.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e; rfl)

lemma card_eq (a : A) (b : B) : Nat.card {q : Cross P // q.a = a ∧ q.b = b} = P.inter a b := by
  rw [FillingPair.inter, ← (P.minimal a b).2, crossings, ← (finite_pair P a b).cast_ncard_eq,
    ENat.toNat_natCast, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun q => ⟨(q.1.s, q.1.t), ?_⟩, fun st => ⟨⟨a, b, st.1.1, st.1.2, st.2⟩,
    rfl, rfl⟩, ?_, fun _ => rfl⟩
  · obtain ⟨⟨a', b', s, t, e⟩, rfl, rfl⟩ := q; exact e
  · rintro ⟨⟨a', b', s, t, e⟩, rfl, rfl⟩; rfl

/-- Order along the curves of `A`. -/
def cycA : Cyc (Cross P) A := ⟨a, s, fun _ _ => eq_of_left⟩
/-- Order along the curves of `B`. -/
def cycB : Cyc (Cross P) B := ⟨b, t, fun _ _ => eq_of_right⟩

end Cross

/-! ### The gluing determined by signed crossings -/

/-- `right` of the gluing: curve `a` runs to the right in the unturned cell. -/
def rightP : Perm (Cross P × Bool) := lift2 (Cross.cycA P).perm fun _ => false

/-- `up` of the gluing: curve `b` runs upward in the unturned cell exactly when `sg q`. -/
def upP (sg : Cross P → Bool) : Perm (Cross P × Bool) := lift2 (Cross.cycB P).perm fun q => !sg q

/-- The facts about a filling pair and a choice of signs needed to form the gluing. -/
structure Good (sg : Cross P → Bool) : Prop where
  nonempty : Nonempty (Cross P)
  row_surj : Function.Surjective (Cross.a (P := P))
  col_surj : Function.Surjective (Cross.b (P := P))
  connected : ∀ q r : Cross P, Relation.EqvGen (fun q r : Cross P => q.a = r.a ∨ q.b = r.b) q r
  noBigon : ∀ x, halfTurn ((upP P sg).symm ((rightP P).symm x)) ≠ x

lemma eqvGen_of_sameCycle {Q : Type} [Finite Q] {f : Perm Q} {R : Q → Q → Prop}
    (hR : ∀ a, Relation.EqvGen R a (f a)) {q r : Q} (h : f.SameCycle q r) :
    Relation.EqvGen R q r := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow]
  clear h
  induction n with
  | zero => exact .refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact .trans _ _ _ ih (hR _)

lemma eqvGen_step {Q : Type} (σ : Perm Q) (d : Q → Bool) {R : Q → Q → Prop}
    (hR : ∀ x : Q × Bool, R x.1 (lift2 σ d x).1) (q : Q) : Relation.EqvGen R q (σ q) := by
  have := hR (q, d q); rw [lift2_apply, step2_fwd] at this; exact .rel _ _ this

/-- The gluing of one square per crossing. -/
def gluing {sg : Cross P → Bool} (G : Good P sg) : HalfGluing A B (Cross P) where
  finite := inferInstance
  row := Cross.a
  col := Cross.b
  right := rightP P
  up := upP P sg
  right_turn := lift2_turn _ _
  up_turn := lift2_turn _ _
  right_ne := lift2_ne _ _
  up_ne := lift2_ne _ _
  sameCycle_right x y := (lift2_sameCycle _ _ x y).trans ((Cross.cycA P).sameCycle _ _)
  sameCycle_up x y := (lift2_sameCycle _ _ x y).trans ((Cross.cycB P).sameCycle _ _)
  row_surj := G.row_surj
  col_surj := G.col_surj
  nonempty := G.nonempty
  connected q r := by
    induction G.connected q r with
    | rel q r h =>
      rcases h with h | h
      · refine eqvGen_of_sameCycle (eqvGen_step _ (fun _ => false) ?_)
          (((Cross.cycA P).sameCycle q r).2 h)
        rintro ⟨q, _ | _⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · refine eqvGen_of_sameCycle (eqvGen_step _ (fun q => !sg q) ?_)
          (((Cross.cycB P).sameCycle q r).2 h)
        rintro ⟨q, _ | _⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  noBigon := G.noBigon

lemma gluing_inter {sg : Cross P → Bool} (G : Good P sg) : (gluing P G).inter = P.inter := by
  funext a b; exact Cross.card_eq P a b

/-- A translation gluing as a gluing with half turns. -/
def ofGluing {Q : Type} (G : Gluing A B Q) : HalfGluing A B Q :=
  have := G.finite
  { finite := G.finite
    row := G.row
    col := G.col
    right := lift2 G.right fun _ => false
    up := lift2 G.up fun _ => false
    right_turn := lift2_turn _ _
    up_turn := lift2_turn _ _
    right_ne := lift2_ne _ _
    up_ne := lift2_ne _ _
    sameCycle_right := fun x y => (lift2_sameCycle _ _ x y).trans (G.sameCycle_right _ _)
    sameCycle_up := fun x y => (lift2_sameCycle _ _ x y).trans (G.sameCycle_up _ _)
    row_surj := G.row_surj
    col_surj := G.col_surj
    nonempty := G.nonempty
    connected := fun q r => by
      induction G.connected q r with
      | refl => exact .refl _
      | tail _ h ih =>
        refine .trans _ _ _ ih (.rel _ _ ?_)
        rcases h with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inr (Or.inl (by simp)))
    noBigon := by
      rintro ⟨q, b⟩ e
      cases b <;> simp [step2, halfTurn] at e }

end
end Fried.NormalForm
