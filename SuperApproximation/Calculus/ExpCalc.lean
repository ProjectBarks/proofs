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

public import SuperApproximation.Calculus.Bridge
public import SuperApproximation.Calculus.SumWord

/-!
# The exponential calculus in a filtered algebra

All statements hold modulo `F K`, for elements of depth at least `2`. This is the finite core of
the exponential calculus in the ambient algebra, of the fact that exponentials
of a Lie subalgebra form a group, and of the exact-sum word.
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Ser

noncomputable section

namespace Filt
variable {A : Type*} [Ring A] [Algebra ℚ A] {V : Filt A} {K : ℕ} {a b j : ℤ} {x y g h : A}

theorem lift_mem (hx : x ∈ V.F a) : (Ser.mono 1 x : Ser K A) ∈ V.G (a - 2) 1 :=
  G_mono1 (V.le hx (by omega))

theorem lift_mem0 (ha : 2 ≤ a) (hx : x ∈ V.F a) : (Ser.mono 1 x : Ser K A) ∈ V.G 0 1 :=
  G_le (lift_mem hx) (by omega) le_rfl

theorem ev_mem' {c : ℤ} {m : ℕ} {u : Ser K A} (hu : u ∈ V.G c m) (hj : j ≤ c + 1 + m) :
    ev u ∈ V.F j := V.le (ev_mem hu) hj

theorem trans_mem {z : A} (h1 : x - y ∈ V.F j) (h2 : y - z ∈ V.F j) : x - z ∈ V.F j := by
  simpa using add_mem h1 h2

theorem symm_mem (h1 : x - y ∈ V.F j) : y - x ∈ V.F j := by simpa using neg_mem h1

theorem texp_sub_one_mem (ha : 1 ≤ a) (hx : x ∈ V.F a) : texp K x - 1 ∈ V.F a := by
  rw [texp_eq', add_sub_cancel_left]; exact tame_exp.mem' ha hx

theorem tlog_mem (ha : 1 ≤ a) (hg : g - 1 ∈ V.F a) : tlog K g ∈ V.F a := by
  rw [tlog_eq']; exact tame_log.mem' ha hg

/-- `exp x = 1 + x + O(2a - 1)`. -/
theorem texp_rem (hK : 2 ≤ K) (ha : 1 ≤ a) (hx : x ∈ V.F a) :
    texp K x - 1 - x ∈ V.F (a + a - 1) := by
  rw [texp_eq', add_sub_cancel_left]; exact tame_exp.rem (by omega) ha hx

/-- `log g = g - 1 + O(2a - 1)`. -/
theorem tlog_rem (hK : 2 ≤ K) (ha : 1 ≤ a) (hg : g - 1 ∈ V.F a) :
    tlog K g - (g - 1) ∈ V.F (a + a - 1) := by
  rw [tlog_eq']; exact tame_log.rem (by omega) ha hg

theorem texp_sub_mem (ha : 1 ≤ a) (hx : x ∈ V.F a) (hy : y ∈ V.F a) (h : x - y ∈ V.F j) :
    texp K x - texp K y ∈ V.F j := by
  rw [texp_eq', texp_eq', add_sub_add_left_eq_sub]; exact tame_exp.sub_mem' ha hx hy h

theorem tlog_sub_mem (ha : 1 ≤ a) (hg : g - 1 ∈ V.F a) (hh : h - 1 ∈ V.F a)
    (hd : g - h ∈ V.F j) : tlog K g - tlog K h ∈ V.F j := by
  rw [tlog_eq', tlog_eq']
  exact tame_log.sub_mem' ha hg hh (by rwa [sub_sub_sub_cancel_right])

theorem Tame.mem_iff {q : ℕ → ℚ} (hq : Tame (V := V) q) (hK : 1 ≤ K) (ha : 2 ≤ a)
    (hx : x ∈ V.F a) (hy : y ∈ V.F a) :
    tsum' q K x - tsum' q K y ∈ V.F j ↔ x - y ∈ V.F j := by
  refine ⟨fun h => ?_, hq.sub_mem' (by omega) hx hy⟩
  have key : ∀ n : ℕ, x - y ∈ V.F (min j (a + n)) := by
    intro n
    induction n with
    | zero => exact V.le (sub_mem hx hy) (by omega)
    | succ n ih =>
      have := sub_mem (V.le h (min_le_left j (a + (n + 1 : ℕ))))
        (V.le (hq.sub_rem hK (by omega) hx hy ih) (j := min j (a + (n + 1 : ℕ)))
        (by push_cast; omega))
      rwa [sub_sub_cancel] at this
  have := key (j - a).toNat
  rwa [min_eq_left (by omega)] at this

/-- The exponential is an isometry. -/
theorem texp_sub_mem_iff (hK : 2 ≤ K) (ha : 2 ≤ a) (hx : x ∈ V.F a) (hy : y ∈ V.F a) :
    texp K x - texp K y ∈ V.F j ↔ x - y ∈ V.F j := by
  rw [texp_eq', texp_eq', add_sub_add_left_eq_sub]
  exact tame_exp.mem_iff (by omega) ha hx hy

/-- The logarithm is an isometry. -/
theorem tlog_sub_mem_iff (hK : 2 ≤ K) (ha : 2 ≤ a) (hg : g - 1 ∈ V.F a) (hh : h - 1 ∈ V.F a) :
    tlog K g - tlog K h ∈ V.F j ↔ g - h ∈ V.F j := by
  rw [tlog_eq', tlog_eq', tame_log.mem_iff (by omega) ha hg hh, sub_sub_sub_cancel_right]

theorem rel_lift (hK : 2 ≤ K) (ha : 2 ≤ a) (hx : x ∈ V.F a) :
    V.Rel (ex (Ser.mono 1 x : Ser K A)) (texp K x) :=
  rel_texp (by omega) (lift_mem0 ha hx) (V.le hx (by omega)) (by rw [ev_mono (by omega)]; simp)

theorem tlog_sub_of_rel {u : Ser K A} (hK : 2 ≤ K) (hu : u ∈ V.G 0 1) (hg : g - 1 ∈ V.F 1)
    (h : V.Rel (ex u) g) : tlog K g - ev u ∈ V.F K := by
  have := ev_lg_sub (by omega) (G_ex_sub_one le_rfl hu) hg h
  rw [lg_ex hu.1] at this
  exact symm_mem this

theorem tlog_texp (hK : 2 ≤ K) (ha : 2 ≤ a) (hx : x ∈ V.F a) :
    tlog K (texp K x) - x ∈ V.F K := by
  have := tlog_sub_of_rel hK (lift_mem0 ha hx) (texp_sub_one_mem le_rfl (V.le hx (by omega)))
    (rel_lift hK ha hx)
  rwa [ev_mono (by omega)] at this

theorem texp_tlog (hK : 2 ≤ K) (ha : 2 ≤ a) (hg : g - 1 ∈ V.F a) :
    texp K (tlog K g) - g ∈ V.F K := by
  have hu := lift_mem0 (K := K) ha hg
  have hu1 : (1 + Ser.mono 1 (g - 1) : Ser K A) - 1 ∈ V.G 0 1 := by rwa [add_sub_cancel_left]
  have hr : V.Rel (1 + Ser.mono 1 (g - 1) : Ser K A) g := by
    simpa using (Rel.one (V := V) (K := K) (by omega)).add (rel_of_G hu) |>.congr
      (b := g) (by rw [ev_mono (by omega)]; simp)
  have hl := G_lg le_rfl hu1
  have := rel_texp (by omega) hl (tlog_mem le_rfl (V.le hg (by omega)))
    (ev_lg_sub (by omega) hu1 (V.le hg (by omega)) hr)
  rw [ex_lg hu1.1] at this
  exact this.diff hr

/-- The lift of a group element. -/
theorem rel_lift_log (hK : 2 ≤ K) (ha : 2 ≤ a) (hg : g - 1 ∈ V.F a) :
    V.Rel (ex (Ser.mono 1 (tlog K g) : Ser K A)) g :=
  (rel_lift hK ha (tlog_mem (by omega) hg)).congr (texp_tlog hK ha hg)

theorem mul_sub_one_mem (ha : 0 ≤ a) (hg : g - 1 ∈ V.F a) (hh : h - 1 ∈ V.F a) :
    g * h - 1 ∈ V.F a := by
  have : g * h - 1 = (g - 1) * (h - 1) + (g - 1) + (h - 1) := by noncomm_ring
  rw [this]
  exact add_mem (add_mem (V.mul' hg hh (by omega)) hg) hh

/-- `log (g h) = log g + log h` up to depth `a + b - 2`. -/
theorem tlog_mul (hK : 2 ≤ K) (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : g - 1 ∈ V.F a)
    (hh : h - 1 ∈ V.F b) (hj : j ≤ K) (hj' : j ≤ a + b - 2) :
    tlog K (g * h) - (tlog K g + tlog K h) ∈ V.F j := by
  have hx := tlog_mem (K := K) (by omega) hg
  have hy := tlog_mem (K := K) (by omega) hh
  have hG := G_mul_sub_one le_rfl (G_ex_sub_one le_rfl (lift_mem0 (K := K) ha hx))
    (G_ex_sub_one le_rfl (lift_mem0 hb hy))
  have h1 := ev_lg_sub (by omega) hG
    (mul_sub_one_mem (by omega) (V.le hg (by omega)) (V.le hh (by omega)))
    ((rel_lift_log hK ha hg).mul (rel_lift_log hK hb hh))
  have h2 := ev_mem' (G_lg_mul (by omega) (by omega) (lift_mem (K := K) hx) (lift_mem hy))
    (j := j) (by push_cast; omega)
  rw [ev_sub, ev_add, ev_mono (by omega), ev_mono (by omega)] at h2
  exact trans_mem (V.le (symm_mem h1) hj) h2


omit [Algebra ℚ A] in
theorem mono_neg (x : A) : (Ser.mono 1 (-x) : Ser K A) = -Ser.mono 1 x := by
  ext n hn; rw [cf_neg, cf_mono, cf_mono]; split_ifs <;> simp

omit [Algebra ℚ A] in
theorem mono_nsmul (n : ℕ) (x : A) : (Ser.mono 1 (n • x) : Ser K A) = n • Ser.mono 1 x := by
  ext m hm; rw [cf_nsmul, cf_mono, cf_mono]; split_ifs <;> simp

omit [Algebra ℚ A] in
theorem ev_mono_mul (hK : 3 ≤ K) (x y : A) :
    ev ((Ser.mono 1 x : Ser K A) * Ser.mono 1 y) = x * y := by
  have : (Ser.mono 1 x : Ser K A) * Ser.mono 1 y = Ser.mono 2 (x * y) := by
    ext n hn
    rw [cf_mul hn, cf_mono]
    simp only [cf_mono, ite_mul, mul_ite, zero_mul, mul_zero]
    by_cases h2 : n = 2
    · subst h2; simp [sum_range_succ, hn, show 1 < K by omega]
    · rw [ite_eq_right (by omega)]
      refine sum_eq_zero fun i hi => ?_
      have := mem_range.1 hi
      split_ifs <;> first | rfl | omega
  rw [this, ev_mono (by omega)]

theorem Rel.pow {u : Ser K A} (hK : 0 < K) (h : V.Rel u g) (n : ℕ) : V.Rel (u ^ n) (g ^ n) := by
  induction n with
  | zero => simpa using Rel.one (V := V) hK
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- A series in the gauge whose value is close to `g - 1` bounds `g - 1`. -/
theorem mem_of_rel {u : Ser K A} {c : ℤ} {m : ℕ} (h : V.Rel u g) (hu : u ∈ V.G c m)
    (hj : j ≤ K) (hj' : j ≤ c + 1 + m) : g ∈ V.F j := by
  simpa using sub_mem (ev_mem' hu hj') (V.le h.2 hj)

theorem texp_mul_neg (hK : 2 ≤ K) (ha : 2 ≤ a) (hx : x ∈ V.F a) :
    texp K x * texp K (-x) - 1 ∈ V.F K := by
  have := (rel_lift hK ha hx).mul (rel_lift hK ha (neg_mem hx))
  rw [mono_neg, ex_mul_neg (ord_mono x)] at this
  exact this.diff (Rel.one (by omega))

theorem texp_nsmul (hK : 2 ≤ K) (ha : 2 ≤ a) (hx : x ∈ V.F a) (n : ℕ) :
    texp K x ^ n - texp K (n • x) ∈ V.F K := by
  have := rel_lift hK ha ((V.F a).nsmul_mem hx n)
  rw [mono_nsmul, ex_nsmul (ord_mono x)] at this
  exact ((rel_lift hK ha hx).pow (by omega) n).diff this

/-- Transfer for a series congruent to `1`. -/
theorem tlog_sub_ev {u : Ser K A} (hK : 2 ≤ K) (hu : u - 1 ∈ V.G 0 1) (h : V.Rel u g) :
    tlog K g - ev (lg u) ∈ V.F K := by
  have h1 := h.sub (Rel.one (by omega))
  exact symm_mem (ev_lg_sub (by omega) hu (mem_of_rel h1 hu (by omega) (by omega)) h)

theorem tlog_texp_mul (hK : 2 ≤ K) (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : x ∈ V.F a)
    (hy : y ∈ V.F b) (hj : j ≤ K) (hj' : j ≤ a + b - 2) :
    tlog K (texp K x * texp K y) - (x + y) ∈ V.F j := by
  have hG := G_mul_sub_one le_rfl (G_ex_sub_one le_rfl (lift_mem0 (K := K) ha hx))
    (G_ex_sub_one le_rfl (lift_mem0 hb hy))
  have h1 := tlog_sub_ev hK hG ((rel_lift hK ha hx).mul (rel_lift hK hb hy))
  have h2 := ev_mem' (G_lg_mul (by omega) (by omega) (lift_mem (K := K) hx) (lift_mem hy))
    (j := j) (by push_cast; omega)
  rw [ev_sub, ev_add, ev_mono (by omega), ev_mono (by omega)] at h2
  exact trans_mem (V.le h1 hj) h2

theorem lg_ex_neg_mul {u w : Ser K A} (hu : Ord 1 u) (hw : Ord 1 w) :
    lg (ex (-u) * ex (u + w)) = -lg (ex (-u + -w) * ex (- -u)) := by
  have h1 : Ord 1 (-u + -w) := hu.neg.add hw.neg
  have hg := ord_mul_sub_one (ord_ex h1 h1) (ord_ex hu.neg.neg hu.neg.neg)
  have hz := ord_lg hg hg
  have e : ex (-lg (ex (-u + -w) * ex (- -u))) = ex (-u) * ex (u + w) := by
    have hinv := ex_mul_neg hz
    rw [ex_lg hg] at hinv
    have hinv2 : ex (-u) * ex (u + w) * (ex (-u + -w) * ex (- -u)) = 1 := by
      rw [← neg_add, neg_neg, ← mul_assoc, mul_assoc (ex (-u)), ex_mul_neg (hu.add hw),
        mul_one, ex_neg_mul hu]
    rw [← one_mul (ex (-lg _)), ← hinv2, mul_assoc, hinv, mul_one]
  rw [← e, lg_ex hz.neg]

/-- `log (exp (-x) exp y) = y - x` up to depth `j + a - 2`. -/
theorem tlog_neg_mul {j' : ℤ} (hK : 2 ≤ K) (ha : 2 ≤ a) (haj : a ≤ j) (hx : x ∈ V.F a)
    (hxy : y - x ∈ V.F j) (hj1 : j' ≤ K) (hj2 : j' ≤ j + a - 2) :
    tlog K (texp K (-x) * texp K y) - (y - x) ∈ V.F j' := by
  have hy : y ∈ V.F a := by simpa using add_mem (V.le hxy haj) hx
  have hG := G_mul_sub_one le_rfl (G_ex_sub_one le_rfl (lift_mem0 (K := K) ha (neg_mem hx)))
    (G_ex_sub_one le_rfl (lift_mem0 ha hy))
  have h1 := tlog_sub_ev hK hG ((rel_lift hK ha (neg_mem hx)).mul (rel_lift hK ha hy))
  have hu := lift_mem (K := K) hx
  have hw := lift_mem (K := K) hxy
  have huw : (Ser.mono 1 y : Ser K A) = Ser.mono 1 x + Ser.mono 1 (y - x) := by
    rw [← mono_add, add_sub_cancel]
  have h2 := ev_mem' (neg_mem (G_lg_mul_neg (by omega) (by omega) (neg_mem hu) (neg_mem hw)))
    (j := j') (by push_cast; omega)
  rw [mono_neg, huw, lg_ex_neg_mul hu.1 hw.1] at h1
  rw [neg_sub, ev_sub, ev_neg, ev_mono (by omega)] at h2
  rw [ev_neg] at h1
  rw [show tlog K (texp K (-x) * texp K y) - (y - x) = _ + _ from
    (sub_add_sub_cancel _ _ _).symm]
  convert add_mem (V.le h1 hj1) h2 using 2
  abel

/-- `exp x * y * exp (-x) = y + [x, y]` up to depth `2a + b - 4`. -/
theorem conj_rem (hK : 3 ≤ K) (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : x ∈ V.F a)
    (hy : y ∈ V.F b) (hj : j ≤ K) (hj' : j ≤ a + a + b - 4) :
    texp K x * y * texp K (-x) - y - (x * y - y * x) ∈ V.F j := by
  have hu := lift_mem (K := K) hx
  have hw := lift_mem (K := K) hy
  have hry : V.Rel (Ser.mono 1 y : Ser K A) y := by
    simpa [ev_mono (show 1 < K by omega)] using rel_of_G (lift_mem0 (K := K) hb hy)
  have h := ((rel_lift (by omega) ha hx).mul hry).mul (rel_lift (by omega) ha (neg_mem hx))
  rw [mono_neg, mul_assoc, mul_ex hu.1.neg, ← mul_assoc, ex_mul_neg hu.1, one_mul] at h
  have h2 := ev_mem' (G_conj_rem (by omega) (neg_mem hu) hw) (j := j) (by push_cast; omega)
  rw [show (Ser.mono 1 y : Ser K A) * -Ser.mono 1 x - -Ser.mono 1 x * Ser.mono 1 y =
    Ser.mono 1 x * Ser.mono 1 y - Ser.mono 1 y * Ser.mono 1 x by noncomm_ring] at h2
  rw [ev_sub, ev_sub, ev_sub, ev_mono (by omega), ev_mono_mul hK, ev_mono_mul hK] at h2
  convert sub_mem h2 (V.le h.2 hj) using 1
  abel

/-- `log [exp x, exp y] = [x, y]` up to depth `a + b + min a b - 4`. -/
theorem tlog_comm (hK : 3 ≤ K) (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : x ∈ V.F a)
    (hy : y ∈ V.F b) (hj : j ≤ K) (hj1 : j ≤ a + b + a - 4) (hj2 : j ≤ a + b + b - 4) :
    tlog K (texp K x * texp K y * texp K (-x) * texp K (-y)) - (x * y - y * x) ∈ V.F j := by
  have hu := lift_mem (K := K) hx
  have hw := lift_mem (K := K) hy
  have hnx := neg_mem hx
  have hny := neg_mem hy
  have e1 := fun {z : A} {c : ℤ} (hc : 2 ≤ c) (hz : z ∈ V.F c) =>
    G_ex_sub_one le_rfl (lift_mem0 (K := K) hc hz)
  have hG := G_mul_sub_one le_rfl (G_mul_sub_one le_rfl (G_mul_sub_one le_rfl (e1 ha hx)
    (e1 hb hy)) (e1 ha hnx)) (e1 hb hny)
  have h1 := tlog_sub_ev (by omega) hG ((((rel_lift (by omega) ha hx).mul
    (rel_lift (by omega) hb hy)).mul (rel_lift (by omega) ha hnx)).mul
    (rel_lift (by omega) hb hny))
  rw [mono_neg, mono_neg] at h1
  have h2 := ev_mem' (G_lg_comm (e := j - 2) (by omega) (by omega) (by omega) (by omega) hu hw)
    (j := j) (by push_cast; omega)
  rw [ev_sub, ev_sub, ev_mono_mul hK, ev_mono_mul hK] at h2
  exact trans_mem (V.le h1 hj) h2

/-- **Baker–Campbell–Hausdorff** modulo `F K`. -/
theorem tlog_mul_mem_lie {L : Submodule ℚ A} (hL : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (hK : 2 ≤ K) (ha : 2 ≤ a) (hx : x ∈ V.F a) (hy : y ∈ V.F a) (hxL : x ∈ L) (hyL : y ∈ L) :
    ∃ z ∈ L, tlog K (texp K x * texp K y) - z ∈ V.F K := by
  have hu := lift_mem0 (K := K) ha hx
  have hw := lift_mem0 (K := K) ha hy
  have hG := G_mul_sub_one le_rfl (G_ex_sub_one le_rfl hu) (G_ex_sub_one le_rfl hw)
  exact ⟨_, L.sum_mem fun n _ => inL_lg_ex_mul_ex hL hu.1 hw.1 (InL.mono' 1 hxL)
    (InL.mono' 1 hyL) n, tlog_sub_ev hK hG ((rel_lift hK ha hx).mul (rel_lift hK ha hy))⟩

/-! ### The exact-sum word -/

variable (V) in
/-- The filtration coarsened by the factor `r`. -/
def coarse (r : ℤ) (hr : 1 ≤ r) : Filt A where
  F i := V.F (r * i)
  anti _ _ h := V.anti (mul_le_mul_of_nonneg_left h (by omega))
  one_mem := by simpa using V.one_mem
  mul_mem hx hy := by rw [mul_add]; exact V.mul_mem hx hy
  div_mem n hn hx := V.le (V.div_mem n hn hx) (by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith)

/-- The value of a word on exponentials. -/
def tword {ι : Type*} (K : ℕ) (W : List (ι × Bool)) (x : ι → A) : A :=
  (W.map fun t => if t.2 then texp K (x t.1) else texp K (-x t.1)).prod

theorem rel_tword {ι : Type*} (hK : 2 ≤ K) (ha : 2 ≤ a) {x : ι → A} (hx : ∀ i, x i ∈ V.F a)
    (W : List (ι × Bool)) :
    V.Rel (FreeGroup.lift (fun i => genU K (x i)) (FreeGroup.mk W) : Ser K A) (tword K W x) ∧
      tword K W x - 1 ∈ V.F a ∧
      (FreeGroup.lift (fun i => genU K (x i)) (FreeGroup.mk W) : Ser K A) - 1 ∈ V.G 0 1 := by
  induction W with
  | nil =>
    have : FreeGroup.mk ([] : List (ι × Bool)) = 1 := rfl
    rw [this, map_one]
    exact ⟨Rel.one (by omega), by simp [tword], by simp⟩
  | cons t W ih =>
    have e : FreeGroup.lift (fun i => genU K (x i)) (FreeGroup.mk (t :: W)) =
        cond t.2 (genU K (x t.1)) (genU K (x t.1))⁻¹ *
          FreeGroup.lift (fun i => genU K (x i)) (FreeGroup.mk W) := rfl
    rw [e, Units.val_mul, tword, List.map_cons, List.prod_cons, ← tword]
    obtain ⟨i, s⟩ := t
    cases s
    · have h := rel_lift hK ha (neg_mem (hx i))
      rw [mono_neg] at h
      exact ⟨h.mul ih.1, mul_sub_one_mem (by omega) (texp_sub_one_mem (by omega)
        (neg_mem (hx i))) ih.2.1, G_mul_sub_one le_rfl
        (G_ex_sub_one le_rfl (neg_mem (lift_mem0 ha (hx i)))) ih.2.2⟩
    · exact ⟨(rel_lift hK ha (hx i)).mul ih.1, mul_sub_one_mem (by omega)
        (texp_sub_one_mem (by omega) (hx i)) ih.2.1, G_mul_sub_one le_rfl
        (G_ex_sub_one le_rfl (lift_mem0 ha (hx i))) ih.2.2⟩

theorem tlog_tword.{u} {A : Type u} [Ring A] [Algebra ℚ A] {V : Filt A} {K : ℕ}
    {a j : ℤ} {ι : Type} [Fintype ι] {n D : ℕ} {W : List (ι × Bool)}
    (hW : IsSumWord.{u} n (FreeGroup.mk W) D) (hK : 2 ≤ K) (ha : 2 ≤ a) {x : ι → A}
    (hx : ∀ i, x i ∈ V.F a) (hj : j ≤ K) (hj' : j ≤ 1 + n) :
    tlog K (tword K W x) - (D : ℤ) • ∑ i, x i ∈ V.F j := by
  have hr := rel_tword hK ha hx W
  have h1 := tlog_sub_ev hK hr.2.2 hr.1
  have hD : (D : ℤ) • (Ser.mono 1 (∑ i, x i) : Ser K A) ∈ V.G 0 1 :=
    (V.G 0 1).zsmul_mem (lift_mem0 ha (sum_mem fun i _ => hx i)) D
  have hG : wordLog K (FreeGroup.mk W) x - (D : ℤ) • Ser.mono 1 (∑ i, x i) ∈ V.G 0 n :=
    ⟨hW A K x, (sub_mem (G_lg le_rfl hr.2.2) hD).2⟩
  have h2 := ev_mem' hG (j := j) (by omega)
  rw [ev_sub, ev_zsmul, ev_mono (by omega)] at h2
  exact trans_mem (V.le h1 hj) h2

end Filt

end

end Calculus
