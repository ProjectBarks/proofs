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

public import SuperApproximation.SumProduct.Val

/-!
# Quotients `ϖ^a O / ϖ^b O`
-/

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

namespace VF
variable {L : Type} [Field L] (V : VF L) {a b : ℤ} {x y : L}

/-- `ϖ^a O / ϖ^b O`. -/
abbrev Q (a b : ℤ) : Type := V.ball a ⧸ (V.ball b).addSubgroupOf (V.ball a)

variable {V}

/-- Reduction. -/
def red (a b : ℤ) (x : L) : V.Q a b :=
  if h : x ∈ V.ball a then QuotientAddGroup.mk ⟨x, h⟩ else 0

/-- A representative. -/
def rep (g : V.Q a b) : L := (Quotient.out g : V.ball a)

theorem rep_mem (g : V.Q a b) : V.D a (rep g) :=
  (Quotient.out g : V.ball a).2

theorem red_coe (z : V.ball a) : (red a b (z : L) : V.Q a b) = QuotientAddGroup.mk z := by
  rw [red, dite_eq_left z.2]

@[simp] theorem red_rep (g : V.Q a b) : red a b (rep g) = g := by
  rw [rep, red_coe]; exact Quotient.out_eq _

theorem red_eq_iff (hx : V.D a x) (hy : V.D a y) : (red a b x : V.Q a b) = red a b y ↔ V.D b (x - y) := by
  have := QuotientAddGroup.eq_iff_sub_mem (N := (V.ball b).addSubgroupOf (V.ball a))
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
  rw [show (red a b x : V.Q a b) = _ from red_coe ⟨x, hx⟩,
    show (red a b y : V.Q a b) = _ from red_coe ⟨y, hy⟩]
  exact this

theorem red_congr (hx : V.D a x) (hy : V.D a y) (h : V.D b (x - y)) :
    (red a b x : V.Q a b) = red a b y := (red_eq_iff hx hy).2 h

theorem rep_red (hx : V.D a x) : V.D b (rep (red a b x : V.Q a b) - x) :=
  (red_eq_iff (rep_mem _) hx).1 (red_rep _)

theorem red_add (hx : V.D a x) (hy : V.D a y) : (red a b (x + y) : V.Q a b) = red a b x + red a b y := by
  rw [show (red a b x : V.Q a b) = _ from red_coe ⟨x, hx⟩,
    show (red a b y : V.Q a b) = _ from red_coe ⟨y, hy⟩,
    show (red a b (x + y) : V.Q a b) = _ from red_coe ⟨x + y, V.add hx hy⟩]
  rfl

@[simp] theorem red_zero : (red a b 0 : V.Q a b) = 0 := by
  rw [show (red a b 0 : V.Q a b) = _ from red_coe ⟨0, V.zero a⟩]; rfl

theorem red_neg (hx : V.D a x) : (red a b (-x) : V.Q a b) = - red a b x := by
  rw [eq_neg_iff_add_eq_zero, ← red_add (V.neg hx) hx, neg_add_cancel, red_zero]

theorem red_sub (hx : V.D a x) (hy : V.D a y) : (red a b (x - y) : V.Q a b) = red a b x - red a b y := by
  rw [sub_eq_add_neg, red_add hx (V.neg hy), red_neg hy, ← sub_eq_add_neg]

theorem red_eq_zero (hx : V.D a x) : (red a b x : V.Q a b) = 0 ↔ V.D b x := by
  rw [← red_zero, red_eq_iff hx (V.zero a), sub_zero]

theorem red_sum {ι : Type*} (t : Finset ι) (f : ι → L) (h : ∀ l ∈ t, V.D a (f l)) :
    (red a b (∑ l ∈ t, f l) : V.Q a b) = ∑ l ∈ t, red a b (f l) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert l t hl ih =>
    have h' : ∀ l ∈ t, V.D a (f l) := fun l hl => h l (mem_insert_of_mem hl)
    rw [sum_insert hl, sum_insert hl, red_add (h l (mem_insert_self _ _)) (V.sum h'), ih h']

theorem rep_add (g h : V.Q a b) : V.D b (rep (g + h) - (rep g + rep h)) :=
  (red_eq_iff (rep_mem _) (V.add (rep_mem g) (rep_mem h))).1
    (by rw [red_rep, red_add (rep_mem g) (rep_mem h), red_rep, red_rep])

theorem red_nsmul (n : ℕ) (hx : V.D a x) : (red a b (n • x) : V.Q a b) = n • red a b x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, red_add (x := n • x) ((V.ball a).nsmul_mem hx n) hx, ih]

/-- A homomorphism out of `Q a b` induced by an additive map. -/
def liftQ {H : Type*} [AddCommGroup H] (f : L → H)
    (hf : ∀ x y, V.D a x → V.D a y → f (x + y) = f x + f y)
    (h0 : ∀ x, V.D a x → V.D b x → f x = 0) : V.Q a b →+ H :=
  AddMonoidHom.mk' (fun g => f (rep g)) fun g h => by
    have h1 := V.add (rep_mem g) (rep_mem h)
    have h2 := rep_add g h
    rw [← hf _ _ (rep_mem g) (rep_mem h), ← sub_add_cancel (rep (g + h)) (rep g + rep h),
      hf _ _ (V.sub (rep_mem _) h1) h1, h0 _ (V.sub (rep_mem _) h1) h2, zero_add]

theorem liftQ_red {H : Type*} [AddCommGroup H] (f : L → H) (hf h0) (hx : V.D a x) :
    liftQ (V := V) (b := b) f hf h0 (red a b x) = f x := by
  change f (rep (red a b x)) = f x
  have h2 := rep_red (b := b) hx
  have h3 := V.sub (rep_mem (red a b x : V.Q a b)) hx
  rw [← sub_add_cancel (rep (red a b x : V.Q a b)) x, hf _ _ h3 hx, h0 _ h3 h2, zero_add]


/-! ### Counting -/

/-- Shifting by `ϖ^k`. -/
def shiftQ (a b k : ℤ) : V.Q a b ≃+ V.Q (k + a) (k + b) :=
  { liftQ (a := a) (b := b) (fun x => red (k + a) (k + b) (V.π ^ k * x))
      (fun x y hx hy => by rw [mul_add, red_add (V.mul (V.zpow k) hx) (V.mul (V.zpow k) hy)])
      (fun x hx hx' => (red_eq_zero (V.mul (V.zpow k) hx)).2 (V.mul (V.zpow k) hx')) with
    invFun := liftQ (a := k + a) (b := k + b) (fun x => red a b (V.π ^ (-k) * x))
      (fun x y hx hy => by
        rw [mul_add, red_add (V.mul' (V.zpow _) hx (by omega)) (V.mul' (V.zpow _) hy (by omega))])
      (fun x hx hx' => (red_eq_zero (V.mul' (V.zpow _) hx (by omega))).2
        (V.mul' (V.zpow _) hx' (by omega)))
    left_inv := fun g => by
      change liftQ _ _ _ (liftQ _ _ _ g) = g
      rw [← red_rep g, liftQ_red _ _ _ (rep_mem g), liftQ_red _ _ _ (V.mul (V.zpow k) (rep_mem g)),
        ← mul_assoc, ← zpow_add₀ V.π_ne]
      simp
    right_inv := fun g => by
      change liftQ _ _ _ (liftQ _ _ _ g) = g
      rw [← red_rep g, liftQ_red _ _ _ (rep_mem g),
        liftQ_red _ _ _ (V.mul' (V.zpow _) (rep_mem g) (by omega)),
        ← mul_assoc, ← zpow_add₀ V.π_ne]
      simp }

theorem card_Q_shift (a b k : ℤ) : Nat.card (V.Q (k + a) (k + b)) = Nat.card (V.Q a b) :=
  (Nat.card_congr (shiftQ a b k).toEquiv).symm

theorem card_Q_add {c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    Nat.card (V.Q a c) = Nat.card (V.Q a b) * Nat.card (V.Q b c) := by
  let f : V.Q a c →+ V.Q a b := liftQ (red a b) (fun _ _ => red_add)
    fun x hx hx' => (red_eq_zero hx).2 (V.mono hx' hbc)
  let g : V.Q b c →+ V.Q a c := liftQ (red a c)
    (fun _ _ hx hy => red_add (V.mono hx hab) (V.mono hy hab))
    fun x hx hx' => (red_eq_zero (V.mono hx hab)).2 hx'
  have hf : ∀ x, V.D a x → f (red a c x) = red a b x := fun x hx => liftQ_red _ _ _ hx
  have hg : ∀ x, V.D b x → g (red b c x) = red a c x := fun x hx => liftQ_red _ _ _ hx
  have hsurj : Function.Surjective f := fun z => ⟨red a c (rep z), by rw [hf _ (rep_mem z), red_rep]⟩
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [← red_rep z, hg _ (rep_mem z), red_eq_zero (V.mono (rep_mem z) hab)] at hz
    rw [← red_rep z, red_eq_zero (rep_mem z)]; exact hz
  have hker : f.ker = g.range := by
    ext z
    rw [← red_rep z, AddMonoidHom.mem_ker, hf _ (rep_mem z), red_eq_zero (rep_mem z)]
    constructor
    · intro h; exact ⟨red b c (rep z), hg _ h⟩
    · rintro ⟨w, hw⟩
      rw [← red_rep w, hg _ (rep_mem w), red_eq_iff (V.mono (rep_mem w) hab) (rep_mem z)] at hw
      exact V.of_sub (V.mono (V.symm hw) hbc) (rep_mem w)
  rw [← AddSubgroup.card_ker_mul_card_range f, hker,
    AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top, mul_comm,
    ← Nat.card_congr (AddMonoidHom.ofInjective hinj).toEquiv]

theorem card_Q_self (a : ℤ) : Nat.card (V.Q a a) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun g h => ?_⟩, ⟨0⟩⟩
  rw [← red_rep g, ← red_rep h, red_eq_iff (rep_mem g) (rep_mem h)]
  exact V.sub (rep_mem g) (rep_mem h)

theorem card_Q_nat (n : ℕ) : Nat.card (V.Q 0 n) = Nat.card (V.Q 0 1) ^ n := by
  induction n with
  | zero => simp [card_Q_self]
  | succ n ih =>
    rw [pow_succ, ← ih, card_Q_add (b := n) (by omega) (by omega)]
    have := card_Q_shift (V := V) 0 1 n
    rw [add_zero] at this
    push_cast; rw [this]

/-- The classes modulo `ϖ^c` lying in `ϖ^b O`. -/
theorem card_Q_sub {c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    Nat.card {g : V.Q a c // V.D b (rep g)} = Nat.card (V.Q b c) := by
  have h1 : ∀ g : V.Q b c, V.D c (rep (red a c (rep g) : V.Q a c) - rep g) := fun g =>
    rep_red (V.mono (rep_mem g) hab)
  have h2 : ∀ g : V.Q b c, V.D b (rep (red a c (rep g) : V.Q a c)) := fun g =>
    V.of_sub (V.mono (h1 g) hbc) (rep_mem g)
  exact Nat.card_congr
    { toFun := fun g => red b c (rep g.1)
      invFun := fun g => ⟨red a c (rep g), h2 g⟩
      left_inv := fun g => Subtype.ext ((red_congr (V.mono (rep_mem _) hab) (rep_mem g.1)
        (rep_red g.2)).trans (red_rep _))
      right_inv := fun g => (red_congr (h2 g) (rep_mem g) (h1 g)).trans (red_rep g) }

/-- The number of classes `g` modulo `ϖ^n` with `g x ∈ ϖ^n O`. -/
theorem card_Q_mul {n m : ℕ} (hm : m ≤ n) (hx : V.Ex m x) :
    Nat.card {g : V.Q 0 n // V.D n (rep g * x)} = Nat.card (V.Q 0 m) := by
  have key : ∀ y, V.D n (y * x) ↔ V.D (n - m) y := fun y => by
    rw [mul_comm, ← V.ex_mul_iff hx (j := n - m), add_sub_cancel]
  simp only [key]
  rw [card_Q_sub (by omega) (by omega), ← card_Q_shift 0 m (n - m), add_zero, sub_add_cancel]

end VF

end

end SumProduct
