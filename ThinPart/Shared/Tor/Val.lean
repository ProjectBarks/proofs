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

public import ThinPart.Definitions
public import ThinPart.Shared.Torus
public import ThinPart.LieArith.Kummer

@[expose] public section

set_option linter.all false

/-!
# Depths at primes of a number field

`Dp w i x` says that `x` has order at least `i` at the prime `w`; `Dv` and `Dm` are the
analogues for vectors and matrices. `Ev L P` says that `P` holds at all primes not dividing
some fixed positive integer.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tor

open Finset Matrix ThinPart NumberField IsDedekindDomain WithZero Shared.Torus
open scoped nonZeroDivisors

noncomputable section

/-- The finite primes of `L`. -/
abbrev Pm (L : Type) [Field L] [NumberField L] : Type := HeightOneSpectrum (𝓞 L)

variable {L : Type} [Field L] [NumberField L]

section Ord
variable (w : Pm L) {x y : L} {i j : ℤ}

theorem val_eq (hx : x ≠ 0) : w.valuation L x = exp (-ord w x) := by
  rw [ord, neg_neg, exp_log ((Valuation.ne_zero_iff _).2 hx)]

variable {w}

theorem ord_eq (h : w.valuation L x = exp (-i)) : ord w x = i := by rw [ord, h, log_exp, neg_neg]

theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : ord w (x * y) = ord w x + ord w y :=
  ord_eq (by rw [map_mul, val_eq w hx, val_eq w hy, neg_add, exp_add])

theorem ord_inv (hx : x ≠ 0) : ord w x⁻¹ = -ord w x :=
  ord_eq (by rw [map_inv₀, val_eq w hx, inv_exp])

theorem ord_zpow (hx : x ≠ 0) (m : ℤ) : ord w (x ^ m) = m * ord w x :=
  ord_eq (by rw [map_zpow₀, val_eq w hx, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg])

theorem ord_pow (hx : x ≠ 0) (m : ℕ) : ord w (x ^ m) = m * ord w x := by
  rw [← zpow_natCast, ord_zpow hx]

theorem ord_one : ord w (1 : L) = 0 := ord_eq (by simp)

theorem ord_neg (x : L) : ord w (-x) = ord w x := by simp [ord]

/-- The order of a unit. -/
abbrev ou (w : Pm L) (u : Lˣ) : ℤ := ord w u

theorem ou_mul (u v : Lˣ) : ou w (u * v) = ou w u + ou w v := ord_mul u.ne_zero v.ne_zero

theorem ou_inv (u : Lˣ) : ou w u⁻¹ = -ou w u := by rw [ou, Units.val_inv_eq_inv_val, ord_inv u.ne_zero]

theorem ou_zpow (u : Lˣ) (m : ℤ) : ou w (u ^ m) = m * ou w u := by
  rw [ou, Units.val_zpow_eq_zpow_val, ord_zpow u.ne_zero]

theorem ou_one : ou w (1 : Lˣ) = 0 := ord_one

theorem ou_prod {ι : Type} (s : Finset ι) (f : ι → Lˣ) : ou w (∏ l ∈ s, f l) = ∑ l ∈ s, ou w (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ou_one]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ou_mul, ih]

end Ord

/-! ### Depths of scalars -/

/-- `x` has order at least `i` at `w`. -/
def Dp (w : Pm L) (i : ℤ) (x : L) : Prop := w.valuation L x ≤ exp (-i)

section Dp
variable {w : Pm L} {x y : L} {i j : ℤ}

theorem dp_iff (hx : x ≠ 0) : Dp w i x ↔ i ≤ ord w x := by
  rw [Dp, val_eq w hx, exp_le_exp, neg_le_neg_iff]

theorem dp_iff' : Dp w i x ↔ x = 0 ∨ i ≤ ord w x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Dp]
  · simp [dp_iff hx, hx]

theorem dp_zero (w : Pm L) (i : ℤ) : Dp w i 0 := by simp [Dp]

theorem Dp.mono (h : Dp w i x) (hij : j ≤ i) : Dp w j x :=
  le_trans h (exp_le_exp.2 (neg_le_neg hij))

theorem Dp.add (h : Dp w i x) (h' : Dp w i y) : Dp w i (x + y) := Valuation.map_add_le _ h h'

theorem Dp.neg (h : Dp w i x) : Dp w i (-x) := by rwa [Dp, Valuation.map_neg]

theorem Dp.sub (h : Dp w i x) (h' : Dp w i y) : Dp w i (x - y) := Valuation.map_sub_le _ h h'

theorem Dp.mul (h : Dp w i x) (h' : Dp w j y) : Dp w (i + j) (x * y) := by
  rw [Dp, map_mul, neg_add, exp_add]; exact mul_le_mul' h h'

theorem Dp.mul' {l : ℤ} (h : Dp w i x) (h' : Dp w j y) (e : l ≤ i + j) : Dp w l (x * y) :=
  (h.mul h').mono e

theorem dp_sum {ι : Type*} (s : Finset ι) {f : ι → L} (h : ∀ l ∈ s, Dp w i (f l)) :
    Dp w i (∑ l ∈ s, f l) := Valuation.map_sum_le _ h

theorem dp_self (w : Pm L) (x : L) : Dp w (ord w x) x := dp_iff'.2 (.inr le_rfl)

theorem Dp.comm (h : Dp w i (x - y)) : Dp w i (y - x) := by rw [← neg_sub]; exact h.neg

theorem Dp.trans {z : L} (h : Dp w i (x - y)) (h' : Dp w i (y - z)) : Dp w i (x - z) := by
  simpa using h.add h'

theorem dp_zero_iff : Dp w 0 x ↔ w.valuation L x ≤ 1 := by simp [Dp]

theorem dp_one_iff : Dp w 1 x ↔ w.valuation L x < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Dp]
  rw [dp_iff hx, val_eq w hx, exp_lt_one_iff]; omega

theorem dp_int (w : Pm L) (hx : IsIntegral ℤ x) : Dp w 0 x :=
  dp_zero_iff.2 (w.valuation_le_one (K := L) (⟨x, hx⟩ : 𝓞 L))

theorem dp_coe (w : Pm L) (a : 𝓞 L) : Dp w 0 (a : L) := dp_zero_iff.2 (w.valuation_le_one a)

theorem dp_one_coe {a : 𝓞 L} : Dp w 1 (a : L) ↔ a ∈ w.asIdeal :=
  dp_one_iff.trans (w.valuation_lt_one_iff_mem a)

theorem ord_coe_eq_zero {a : 𝓞 L} (ha : a ∉ w.asIdeal) : ord w (a : L) = 0 :=
  ord_eq (by simpa using (w.valuation_eq_one_iff_notMem (K := L)).2 ha)

theorem ord_coe_pos {a : 𝓞 L} (h0 : a ≠ 0) (ha : a ∈ w.asIdeal) : 1 ≤ ord w (a : L) :=
  (dp_iff (by simpa using h0)).1 (dp_one_coe.2 ha)

theorem dp_coe_pow {a : 𝓞 L} {n : ℕ} : Dp w n (a : L) ↔ a ∈ w.asIdeal ^ n := by
  rw [Dp, w.valuation_of_algebraMap, w.intValuation_le_pow_iff_mem]

theorem dp_nat (w : Pm L) (n : ℕ) : Dp w 0 (n : L) := by
  simpa using dp_coe w (n : 𝓞 L)

theorem dp_intCast (w : Pm L) (n : ℤ) : Dp w 0 (n : L) := by
  simpa using dp_coe w (n : 𝓞 L)

theorem dp_one (w : Pm L) : Dp w 0 (1 : L) := by simp [Dp]

theorem Dp.nsmul (h : Dp w i x) (n : ℕ) : Dp w i (n • x) := by
  rw [nsmul_eq_mul]; exact (dp_nat w n).mul' h (by omega)

theorem Dp.zsmul (h : Dp w i x) (n : ℤ) : Dp w i (n • x) := by
  rw [zsmul_eq_mul]; exact (dp_intCast w n).mul' h (by omega)

theorem dp_mul_iff (hx : x ≠ 0) : Dp w i (x * y) ↔ Dp w (i - ord w x) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [dp_zero]
  rw [dp_iff hy, dp_iff (mul_ne_zero hx hy), ord_mul hx hy]; omega

theorem Dp.pow (h : Dp w i x) (n : ℕ) : Dp w (n * i) (x ^ n) := by
  induction n with
  | zero => simpa using dp_one w
  | succ n ih => rw [pow_succ]; exact ih.mul' h (by push_cast; linarith)

theorem eq_zero_of_dp (h : ∀ n : ℕ, Dp w n x) : x = 0 := by
  by_contra hx
  have := (dp_iff hx).1 (h ((ord w x).toNat + 1))
  omega

theorem exists_dp (w : Pm L) (x : L) : ∃ i, Dp w i x := ⟨_, dp_self w x⟩

theorem int_of_dp (h : ∀ w : Pm L, Dp w 0 x) : IsIntegral ℤ x := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L x fun w => dp_zero_iff.1 (h w)
  exact a.2

/-- The residue characteristic. -/
def rc (w : Pm L) : ℕ := Ideal.absNorm (w.asIdeal.under ℤ)

theorem rc_prime (w : Pm L) : (rc w).Prime :=
  have : NeZero w.asIdeal := ⟨w.ne_bot⟩
  Nat.absNorm_under_prime _

theorem nat_mem_iff (n : ℕ) : (n : 𝓞 L) ∈ w.asIdeal ↔ rc w ∣ n := by
  rw [← Int.cast_natCast, Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast, rc]

theorem rc_ne (w : Pm L) : (rc w : L) ≠ 0 := Nat.cast_ne_zero.2 (rc_prime w).ne_zero

theorem ord_rc_pos (w : Pm L) : 1 ≤ ord w (rc w : L) := by
  simpa using ord_coe_pos (w := w) (a := (rc w : 𝓞 L)) (Nat.cast_ne_zero.2 (rc_prime w).ne_zero)
    ((nat_mem_iff _).2 dvd_rfl)

theorem ord_nat_nonneg (w : Pm L) {n : ℕ} (hn : n ≠ 0) : 0 ≤ ord w (n : L) :=
  (dp_iff (Nat.cast_ne_zero.2 hn)).1 (dp_nat w n)

theorem ord_nat_eq_zero {n : ℕ} (h : ¬ rc w ∣ n) : ord w (n : L) = 0 := by
  simpa using ord_coe_eq_zero (w := w) (a := (n : 𝓞 L)) (mt (nat_mem_iff n).1 h)

theorem ord_nat_pos {n : ℕ} (hn : n ≠ 0) (h : rc w ∣ n) : 1 ≤ ord w (n : L) := by
  simpa using ord_coe_pos (w := w) (a := (n : 𝓞 L)) (Nat.cast_ne_zero.2 hn) ((nat_mem_iff n).2 h)

/-- Outside the discriminant the residue characteristic is a uniformizer. -/
theorem ord_rc (h : ¬ rc w ∣ (discr L).natAbs) : ord w (rc w : L) = 1 := by
  refine le_antisymm (not_lt.1 fun h2 => h ?_) (ord_rc_pos w)
  have h3 : ((rc w : ℕ) : 𝓞 L) ∈ w.asIdeal ^ 2 :=
    dp_coe_pow.1 ((dp_iff (by simpa using rc_ne w)).2 (by simp; omega))
  have : NeZero w.asIdeal := ⟨w.ne_bot⟩
  have e : (w.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 L)) = Ideal.span {((rc w : ℕ) : 𝓞 L)} := by
    conv_lhs => rw [← Int.ideal_span_absNorm_eq_self (w.asIdeal.under ℤ)]
    rw [Ideal.map_span, Set.image_singleton]; simp [rc]
  have : (w.asIdeal.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ w.asIdeal
  have h4 := pow_sub_one_dvd_differentIdeal ℤ (p := w.asIdeal.under ℤ) w.asIdeal 2
    (mt Ideal.eq_bot_of_under_eq_bot w.ne_bot) (by rw [e, Ideal.dvd_span_singleton]; exact h3)
  rw [pow_one] at h4
  rw [← nat_mem_iff, ← absNorm_differentIdeal L (𝓞 L)]
  exact Ideal.dvd_iff_le.1 h4 (Ideal.absNorm_mem _)

end Dp

/-! ### Almost all primes -/

variable (L) in
/-- `P` holds at all primes not dividing some positive integer. -/
def Ev (P : Pm L → Prop) : Prop := ∃ n : ℕ, 0 < n ∧ ∀ w : Pm L, ¬ rc w ∣ n → P w

namespace Ev
variable {P Q : Pm L → Prop}

theorem of_forall (h : ∀ w, P w) : Ev L P := ⟨1, one_pos, fun w _ => h w⟩

theorem mono (h : Ev L P) (hPQ : ∀ w, P w → Q w) : Ev L Q :=
  let ⟨n, hn, h⟩ := h; ⟨n, hn, fun w hw => hPQ w (h w hw)⟩

theorem and (h : Ev L P) (h' : Ev L Q) : Ev L fun w => P w ∧ Q w :=
  let ⟨n, hn, h⟩ := h; let ⟨m, hm, h'⟩ := h'
  ⟨n * m, by positivity, fun w hw => ⟨h w fun d => hw (d.mul_right m),
    h' w fun d => hw (d.mul_left n)⟩⟩

theorem not_dvd {n : ℕ} (hn : 0 < n) : Ev L fun w => ¬ rc w ∣ n := ⟨n, hn, fun _ h => h⟩

theorem finset {ι : Type*} (s : Finset ι) {P : ι → Pm L → Prop} (h : ∀ l ∈ s, Ev L (P l)) :
    Ev L fun w => ∀ l ∈ s, P l w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_forall (by simp)
  | insert a s _ ih =>
    exact ((h a (mem_insert_self _ _)).and (ih fun l hl => h l (mem_insert_of_mem hl))).mono
      fun w hw => (forall_mem_insert _ _ _).2 hw

theorem all {ι : Type*} [Finite ι] {P : ι → Pm L → Prop} (h : ∀ l, Ev L (P l)) :
    Ev L fun w => ∀ l, P l w :=
  have := Fintype.ofFinite ι
  (finset univ fun l _ => h l).mono fun _ h l => h l (mem_univ l)

theorem dp (x : L) : Ev L fun w => Dp w 0 x :=
  let ⟨d, hd, h⟩ := LieArith.exists_den_fintype fun _ : Unit => x
  ⟨d, hd, fun w hw => dp_zero_iff.2 (LieArith.val_le_one_of_den (h ()) w (mt (nat_mem_iff d).1 hw))⟩

theorem unit (u : Lˣ) : Ev L fun w => ou w u = 0 :=
  ((dp (u : L)).and (dp ((u⁻¹ : Lˣ) : L))).mono fun w ⟨h1, h2⟩ => by
    have a := (dp_iff u.ne_zero).1 h1
    have b := (dp_iff (u⁻¹).ne_zero).1 h2
    have := ou_inv (w := w) u
    simp only [ou] at *; omega

theorem unram : Ev L fun w => ord w (rc w : L) = 1 :=
  (not_dvd (Int.natAbs_pos.2 (discr_ne_zero L))).mono fun _ => ord_rc

end Ev

/-- The primes dividing `n`. -/
def pms (L : Type) [Field L] [NumberField L] {n : ℕ} (hn : 0 < n) : Finset (Pm L) :=
  (Ideal.finite_factors (I := Ideal.span {(n : 𝓞 L)}) (by simpa using hn.ne')).toFinset

theorem mem_pms {n : ℕ} (hn : 0 < n) {w : Pm L} : w ∈ pms L hn ↔ rc w ∣ n := by
  rw [pms, Set.Finite.mem_toFinset, ← nat_mem_iff, ← Ideal.dvd_span_singleton]; rfl

/-- A bound for the orders of `n`. -/
theorem exists_ord_le {n : ℕ} (hn : 0 < n) : ∃ q : ℕ, ∀ w : Pm L, ord w (n : L) ≤ q := by
  refine ⟨(pms L hn).sup fun w => (ord w (n : L)).toNat, fun w => ?_⟩
  by_cases h : rc w ∣ n
  · exact Int.toNat_le.1 (le_sup (f := fun w => (ord w (n : L)).toNat) ((mem_pms hn).2 h))
  · rw [ord_nat_eq_zero h]; omega

/-- An integer vanishing exactly at `w`. -/
theorem exists_gen (w : Pm L) : ∃ a : 𝓞 L, a ≠ 0 ∧ a ∈ w.asIdeal ∧
    ∀ w' : Pm L, w' ≠ w → a ∉ w'.asIdeal := by
  let I : (Ideal (𝓞 L))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have h : ((I ^ classNumber L : (Ideal (𝓞 L))⁰) : Ideal (𝓞 L)).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff _).1 (by rw [map_pow]; exact pow_card_eq_one)
  obtain ⟨a, ha⟩ := h
  have ha' : w.asIdeal ^ classNumber L = Ideal.span {a} := ha
  have h0 : a ≠ 0 := fun e => pow_ne_zero (classNumber L) w.ne_bot (by rw [ha', e]; simp)
  have hmem : ∀ w' : Pm L, a ∈ w'.asIdeal ↔ w' = w := fun w' => by
    rw [← Ideal.dvd_span_singleton, ← ha']
    refine ⟨fun d => ?_, fun e => e ▸ dvd_pow_self _ (classNumber_ne_zero L)⟩
    exact HeightOneSpectrum.ext (w.isMaximal.eq_of_le w'.isPrime.ne_top
      (Ideal.dvd_iff_le.1 (w'.prime.dvd_of_dvd_pow d))).symm
  exact ⟨a, h0, (hmem w).2 rfl, fun w' h h' => h ((hmem w').1 h')⟩

/-! ### Vectors and matrices -/

section Vec
variable {w : Pm L} {i j : ℤ} {ι : Type*} {x y : ι → L}

/-- Every coordinate has depth `i`. -/
def Dv (w : Pm L) (i : ℤ) (x : ι → L) : Prop := ∀ a, Dp w i (x a)

theorem dv_zero : Dv w i (0 : ι → L) := fun _ => dp_zero w i
theorem Dv.mono (h : Dv w i x) (hij : j ≤ i) : Dv w j x := fun a => (h a).mono hij
theorem Dv.add (h : Dv w i x) (h' : Dv w i y) : Dv w i (x + y) := fun a => (h a).add (h' a)
theorem Dv.sub (h : Dv w i x) (h' : Dv w i y) : Dv w i (x - y) := fun a => (h a).sub (h' a)
theorem Dv.neg (h : Dv w i x) : Dv w i (-x) := fun a => (h a).neg
theorem Dv.smul {r : L} (hr : Dp w i r) (h : Dv w j x) : Dv w (i + j) (r • x) :=
  fun a => hr.mul (h a)
theorem Dv.smul' {r : L} {l : ℤ} (hr : Dp w i r) (h : Dv w j x) (e : l ≤ i + j) :
    Dv w l (r • x) := (Dv.smul hr h).mono e
theorem Dv.nsmul (h : Dv w i x) (n : ℕ) : Dv w i (n • x) := fun a => (h a).nsmul n
theorem Dv.zsmul (h : Dv w i x) (n : ℤ) : Dv w i (n • x) := fun a => (h a).zsmul n
theorem dv_sum {κ : Type*} (s : Finset κ) {f : κ → ι → L} (h : ∀ l ∈ s, Dv w i (f l)) :
    Dv w i (∑ l ∈ s, f l) := fun a => by rw [Finset.sum_apply]; exact dp_sum s fun l hl => h l hl a
theorem dv_smul_iff {r : L} (hr : r ≠ 0) : Dv w i (r • x) ↔ Dv w (i - ord w r) x :=
  forall_congr' fun _ => dp_mul_iff hr
theorem Dv.comm (h : Dv w i (x - y)) : Dv w i (y - x) := fun a => (h a).comm
theorem Dv.trans {z : ι → L} (h : Dv w i (x - y)) (h' : Dv w i (y - z)) : Dv w i (x - z) :=
  fun a => (h a).trans (h' a)
theorem eq_zero_of_dv (h : ∀ n : ℕ, Dv w n x) : x = 0 := funext fun a => eq_zero_of_dp fun n => h n a

theorem dp_dot [Fintype ι] (h : Dv w i x) (h' : Dv w j y) : Dp w (i + j) (x ⬝ᵥ y) :=
  dp_sum _ fun a _ => (h a).mul (h' a)

theorem ev_dv [Finite ι] (x : ι → L) : Ev L fun w => Dv w 0 x := Ev.all fun a => Ev.dp (x a)

/-- The exact depth of a nonzero family. -/
theorem exists_exact [Fintype ι] (w : Pm L) (hx : x ≠ 0) :
    ∃ a, x a ≠ 0 ∧ Dv w (ord w (x a)) x := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hx
  obtain ⟨a, ha, hmin⟩ := exists_min_image (univ.filter fun a => x a ≠ 0) (fun a => ord w (x a))
    ⟨b, by simpa using hb⟩
  exact ⟨a, (mem_filter.1 ha).2, fun c => dp_iff'.2 (or_iff_not_imp_left.2 fun hc =>
    hmin c (by simpa using hc))⟩

theorem exists_dv [Fintype ι] (w : Pm L) (x : ι → L) : ∃ i, Dv w i x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, dv_zero⟩
  obtain ⟨a, -, h⟩ := exists_exact w hx; exact ⟨_, h⟩

end Vec

section Mat
variable {w : Pm L} {i j : ℤ} {D : ℕ} {A B : Mat D L}

/-- Every entry has depth `i`. -/
def Dm (w : Pm L) (i : ℤ) (A : Mat D L) : Prop := ∀ a b, Dp w i (A a b)

theorem dm_zero : Dm w i (0 : Mat D L) := fun _ _ => dp_zero w i
theorem Dm.mono (h : Dm w i A) (hij : j ≤ i) : Dm w j A := fun a b => (h a b).mono hij
theorem Dm.add (h : Dm w i A) (h' : Dm w i B) : Dm w i (A + B) := fun a b => (h a b).add (h' a b)
theorem Dm.sub (h : Dm w i A) (h' : Dm w i B) : Dm w i (A - B) := fun a b => (h a b).sub (h' a b)
theorem Dm.neg (h : Dm w i A) : Dm w i (-A) := fun a b => (h a b).neg
theorem Dm.mul (h : Dm w i A) (h' : Dm w j B) : Dm w (i + j) (A * B) := fun a b =>
  dp_sum univ fun c _ => (h a c).mul (h' c b)
theorem Dm.mul' {l : ℤ} (h : Dm w i A) (h' : Dm w j B) (e : l ≤ i + j) : Dm w l (A * B) :=
  (h.mul h').mono e
theorem Dm.smul {r : L} (hr : Dp w i r) (h : Dm w j A) : Dm w (i + j) (r • A) :=
  fun a b => hr.mul (h a b)
theorem Dm.smul' {r : L} {l : ℤ} (hr : Dp w i r) (h : Dm w j A) (e : l ≤ i + j) :
    Dm w l (r • A) := (Dm.smul hr h).mono e
theorem Dm.nsmul (h : Dm w i A) (n : ℕ) : Dm w i (n • A) := fun a b => (h a b).nsmul n
theorem Dm.zsmul (h : Dm w i A) (n : ℤ) : Dm w i (n • A) := fun a b => (h a b).zsmul n
theorem dm_sum {κ : Type*} (s : Finset κ) {f : κ → Mat D L} (h : ∀ l ∈ s, Dm w i (f l)) :
    Dm w i (∑ l ∈ s, f l) := fun a b => by
  rw [Matrix.sum_apply]; exact dp_sum s fun l hl => h l hl a b
theorem dm_smul_iff {r : L} (hr : r ≠ 0) : Dm w i (r • A) ↔ Dm w (i - ord w r) A :=
  forall_congr' fun _ => forall_congr' fun _ => dp_mul_iff hr
theorem Dm.comm (h : Dm w i (A - B)) : Dm w i (B - A) := fun a b => (h a b).comm
theorem Dm.trans {C : Mat D L} (h : Dm w i (A - B)) (h' : Dm w i (B - C)) : Dm w i (A - C) :=
  fun a b => (h a b).trans (h' a b)
theorem eq_zero_of_dm (h : ∀ n : ℕ, Dm w n A) : A = 0 :=
  Matrix.ext fun a b => eq_zero_of_dp fun n => h n a b
theorem dm_one : Dm w 0 (1 : Mat D L) := fun a b => by
  rw [Matrix.one_apply]; split_ifs
  exacts [dp_one w, dp_zero w 0]
theorem Dm.pow (h : Dm w 0 A) (n : ℕ) : Dm w 0 (A ^ n) := by
  induction n with
  | zero => exact dm_one
  | succ n ih => rw [pow_succ]; exact ih.mul' h le_rfl
theorem Dm.mulVec {x : Vec D L} (h : Dm w i A) (h' : Dv w j x) : Dv w (i + j) (A *ᵥ x) :=
  fun a => dp_dot (h a) h'
theorem Dm.mulVec' {x : Vec D L} {l : ℤ} (h : Dm w i A) (h' : Dv w j x) (e : l ≤ i + j) :
    Dv w l (A *ᵥ x) := (h.mulVec h').mono e
theorem Dm.trace (h : Dm w i A) : Dp w i A.trace := dp_sum _ fun a _ => h a a
theorem dm_vecMulVec {x y : Vec D L} (h : Dv w i x) (h' : Dv w j y) :
    Dm w (i + j) (vecMulVec x y) := fun a b => (h a).mul (h' b)
theorem ev_dm (A : Mat D L) : Ev L fun w => Dm w 0 A := Ev.all fun a => ev_dv (A a)

theorem exists_exact_m (w : Pm L) (hA : A ≠ 0) :
    ∃ a b, A a b ≠ 0 ∧ Dm w (ord w (A a b)) A := by
  obtain ⟨⟨a, b⟩, h0, h⟩ := exists_exact w (x := fun p : Fin D × Fin D => A p.1 p.2)
    fun e => hA (Matrix.ext fun a b => congrFun e (a, b))
  exact ⟨a, b, h0, fun c d => h (c, d)⟩

theorem exists_dm (w : Pm L) (A : Mat D L) : ∃ i, Dm w i A := by
  rcases eq_or_ne A 0 with rfl | hA
  · exact ⟨0, dm_zero⟩
  obtain ⟨a, b, -, h⟩ := exists_exact_m w hA; exact ⟨_, h⟩

/-- `g` and its inverse are integral at `w`. -/
def Ig (w : Pm L) (g : (Mat D L)ˣ) : Prop := Dm w 0 (g : Mat D L) ∧ Dm w 0 ((g⁻¹ : (Mat D L)ˣ) : Mat D L)

theorem Ig.mul {g h : (Mat D L)ˣ} (hg : Ig w g) (hh : Ig w h) : Ig w (g * h) :=
  ⟨hg.1.mul' hh.1 le_rfl, by rw [_root_.mul_inv_rev]; exact hh.2.mul' hg.2 le_rfl⟩
theorem Ig.inv {g : (Mat D L)ˣ} (hg : Ig w g) : Ig w g⁻¹ := ⟨hg.2, by rw [inv_inv]; exact hg.1⟩
theorem ig_one : Ig w (1 : (Mat D L)ˣ) := ⟨dm_one, dm_one⟩
theorem ev_ig (g : (Mat D L)ˣ) : Ev L fun w => Ig w g := (ev_dm _).and (ev_dm _)

/-- `g` is congruent to `1` modulo depth `i`. -/
def Cg (w : Pm L) (i : ℤ) (g : (Mat D L)ˣ) : Prop := Dm w i ((g : Mat D L) - 1)

theorem cg_one : Cg w i (1 : (Mat D L)ˣ) := by simpa [Cg] using dm_zero
theorem Cg.mono {g : (Mat D L)ˣ} (h : Cg w i g) (hij : j ≤ i) : Cg w j g := Dm.mono h hij
theorem Cg.dm {g : (Mat D L)ˣ} (h : Cg w i g) (hi : 0 ≤ i) : Dm w 0 (g : Mat D L) := by
  simpa using (Dm.mono h hi).add dm_one
theorem Cg.mul {g h : (Mat D L)ˣ} (hg : Cg w i g) (hh : Cg w i h) (hi : 0 ≤ i) : Cg w i (g * h) := by
  have := ((hg.dm hi).mul' hh (by omega)).add hg
  unfold Cg; convert this using 1; rw [Units.val_mul]; noncomm_ring

/-- The inverse of a matrix close to `1` is integral. -/
theorem dm_inv_of_cg {g : (Mat D L)ˣ} (hg : Cg w 1 g) : Dm w 0 ((g⁻¹ : (Mat D L)ˣ) : Mat D L) := by
  set B : Mat D L := ((g⁻¹ : (Mat D L)ˣ) : Mat D L)
  have e : B = 1 - ((g : Mat D L) - 1) * B := by
    rw [sub_mul, one_mul, show (g : Mat D L) * B = 1 from g.mul_inv]; abel
  obtain ⟨l, hl⟩ := exists_dm w B
  have key : ∀ n : ℕ, Dm w (min 0 (l + n)) B := fun n => by
    induction n with
    | zero => exact hl.mono (by omega)
    | succ n ih =>
      rw [e]; exact (dm_one.mono (min_le_left _ _)).sub (Dm.mul' hg ih (by push_cast; omega))
  exact (key (-l).toNat).mono (by omega)

theorem Cg.inv {g : (Mat D L)ˣ} (hg : Cg w i g) (hi : 1 ≤ i) : Cg w i g⁻¹ := by
  have := ((dm_inv_of_cg (hg.mono hi)).mul' (l := i) hg (by omega)).neg
  unfold Cg; convert this using 1; rw [mul_sub, Units.inv_mul, mul_one, neg_sub]

theorem Cg.ig {g : (Mat D L)ˣ} (hg : Cg w i g) (hi : 1 ≤ i) : Ig w g :=
  ⟨hg.dm (by omega), dm_inv_of_cg (hg.mono hi)⟩

theorem cg_zero_iff {g : (Mat D L)ˣ} : Cg w 0 g ↔ Dm w 0 (g : Mat D L) :=
  ⟨fun h => h.dm le_rfl, fun h => h.sub dm_one⟩

/-- The congruence subgroup of level `i ≥ 0`, with integral inverses. -/
def cgG (w : Pm L) (i : ℕ) : Subgroup (Mat D L)ˣ where
  carrier := {g | Cg w i g ∧ Cg w i g⁻¹}
  one_mem' := ⟨cg_one, by rw [inv_one]; exact cg_one⟩
  mul_mem' ha hb := ⟨ha.1.mul hb.1 (by omega), by
    rw [_root_.mul_inv_rev]; exact hb.2.mul ha.2 (by omega)⟩
  inv_mem' ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

theorem mem_cgG {n : ℕ} {g : (Mat D L)ˣ} : g ∈ cgG w n ↔ Cg w n g ∧ Cg w n g⁻¹ := Iff.rfl

theorem ig_of_cgG {n : ℕ} {g : (Mat D L)ˣ} (h : g ∈ cgG w n) : Ig w g :=
  ⟨h.1.dm (by omega), h.2.dm (by omega)⟩

theorem cgG_of_ig {g : (Mat D L)ˣ} (h : Ig w g) : g ∈ cgG w 0 :=
  ⟨cg_zero_iff.2 h.1, cg_zero_iff.2 h.2⟩

theorem cgG_of_cg {n : ℕ} {g : (Mat D L)ˣ} (h : Cg w n g) (hn : 1 ≤ n) : g ∈ cgG w n :=
  ⟨h, h.inv (by omega)⟩

end Mat

/-! ### The Galois action -/

section Gal
variable {k : Type} [Field k] [NumberField k] [Algebra k L]

/-- The action of `σ` on the integers. -/
abbrev gI (σ : L ≃ₐ[k] L) : 𝓞 L ≃+* 𝓞 L := MulSemiringAction.toRingEquiv _ (𝓞 L) σ

theorem coe_gI (σ : L ≃ₐ[k] L) (a : 𝓞 L) : ((gI σ a : 𝓞 L) : L) = σ a := rfl

/-- The image of `w` under `σ`. -/
def mv (σ : L ≃ₐ[k] L) (w : Pm L) : Pm L :=
  HeightOneSpectrum.comap (gI σ).symm.toRingHom (gI σ).symm.surjective w

theorem mem_mv (σ : L ≃ₐ[k] L) (w : Pm L) (a : 𝓞 L) : gI σ a ∈ (mv σ w).asIdeal ↔ a ∈ w.asIdeal := by
  change (gI σ).symm (gI σ a) ∈ w.asIdeal ↔ _
  simp

theorem val_mv (σ : L ≃ₐ[k] L) (w : Pm L) (x : L) : (mv σ w).valuation L (σ x) = w.valuation L x := by
  have key : ∀ a : 𝓞 L, (mv σ w).valuation L (σ a) = w.valuation L a := fun a => by
    rw [← coe_gI, w.valuation_of_algebraMap, (mv σ w).valuation_of_algebraMap]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have ha' : gI σ a ≠ 0 := (map_ne_zero_iff _ (gI σ).injective).2 ha
    have e : (mv σ w).asIdeal = Ideal.map (gI σ) w.asIdeal :=
      (Ideal.map_comap_of_equiv (gI σ)).symm
    rw [(mv σ w).intValuation_if_neg ha', w.intValuation_if_neg ha, e,
      show Ideal.span {gI σ a} = Ideal.map (gI σ) (Ideal.span {a}) by
        rw [Ideal.map_span, Set.image_singleton], Ideal.count_factors_map_of_ringEquiv]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  rw [map_div₀, map_div₀, map_div₀, key, key]

theorem ord_mv (σ : L ≃ₐ[k] L) (w : Pm L) (x : L) : ord (mv σ w) (σ x) = ord w x := by
  rw [ord, ord, val_mv]

theorem dp_mv (σ : L ≃ₐ[k] L) (w : Pm L) (i : ℤ) (x : L) : Dp (mv σ w) i (σ x) ↔ Dp w i x := by
  rw [Dp, Dp, val_mv]

theorem dm_mv {D : ℕ} (σ : L ≃ₐ[k] L) (w : Pm L) (i : ℤ) (A : Mat D L) :
    Dm (mv σ w) i (A.map σ) ↔ Dm w i A := forall_congr' fun _ => forall_congr' fun _ => dp_mv ..

theorem ord_mv_alg (σ : L ≃ₐ[k] L) (w : Pm L) (x : k) :
    ord (mv σ w) (algebraMap k L x) = ord w (algebraMap k L x) := by
  conv_lhs => rw [← σ.commutes x, ord_mv]

theorem dp_mv_alg (σ : L ≃ₐ[k] L) (w : Pm L) (i : ℤ) (x : k) :
    Dp (mv σ w) i (algebraMap k L x) ↔ Dp w i (algebraMap k L x) := by
  conv_lhs => rw [← σ.commutes x, dp_mv]

theorem mv_one (w : Pm L) : mv (1 : L ≃ₐ[k] L) w = w := by
  ext a
  have := mem_mv (1 : L ≃ₐ[k] L) w a
  rwa [show gI (1 : L ≃ₐ[k] L) a = a from one_smul (L ≃ₐ[k] L) a] at this

theorem mv_mul (σ τ : L ≃ₐ[k] L) (w : Pm L) : mv (σ * τ) w = mv σ (mv τ w) := by
  ext a
  obtain ⟨a, rfl⟩ := (gI (σ * τ)).surjective a
  rw [mem_mv, show gI (σ * τ) a = gI σ (gI τ a) from mul_smul σ τ a, mem_mv, mem_mv]

theorem mv_ne {w : Pm L} (hw : Split k w) {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) : mv σ w ≠ w := fun e => by
  obtain ⟨a, ha, hb⟩ := hw σ hσ
  exact hb (e ▸ (mem_mv σ w a).2 ha)

theorem rc_mv (σ : L ≃ₐ[k] L) (w : Pm L) : rc (mv σ w) = rc w := by
  have := mem_mv σ w (rc w)
  rw [map_natCast, nat_mem_iff] at this
  exact (Nat.prime_dvd_prime_iff_eq (rc_prime _) (rc_prime _)).1 (this.2 ((nat_mem_iff _).2 dvd_rfl))

/-- `w'` lies in the orbit of `w`. -/
def Orb (k : Type) [Field k] [NumberField k] [Algebra k L] (w w' : Pm L) : Prop :=
  ∃ σ : L ≃ₐ[k] L, mv σ w = w'

theorem Orb.refl (w : Pm L) : Orb k w w := ⟨1, mv_one w⟩
theorem Orb.symm {w w' : Pm L} (h : Orb k w w') : Orb k w' w :=
  let ⟨σ, e⟩ := h; ⟨σ⁻¹, by rw [← e, ← mv_mul, inv_mul_cancel, mv_one]⟩
theorem Orb.trans {w w' w'' : Pm L} (h : Orb k w w') (h' : Orb k w' w'') : Orb k w w'' :=
  let ⟨σ, e⟩ := h; let ⟨τ, e'⟩ := h'; ⟨τ * σ, by rw [mv_mul, e, e']⟩

/-- A representative of the orbit. -/
def rep (k : Type) [Field k] [NumberField k] [Algebra k L] (w : Pm L) : Pm L :=
  haveI : Nonempty (Pm L) := ⟨w⟩
  Classical.epsilon (Orb k w)

theorem orb_rep (w : Pm L) : Orb k w (rep k w) :=
  haveI : Nonempty (Pm L) := ⟨w⟩
  Classical.epsilon_spec (p := Orb k w) ⟨w, Orb.refl w⟩

theorem rep_eq {w w' : Pm L} (h : Orb k w w') : rep k w = rep k w' := by
  have : Orb k w = Orb k w' := funext fun v => propext ⟨h.symm.trans, h.trans⟩
  unfold rep; rw [this]

end Gal

/-! ### Residues -/

section Res
variable {k : Type} [Field k] [NumberField k] [Algebra k L] {w : Pm L}

/-- An element of `k` integral at `w` is congruent to an integer of `k`. -/
theorem exists_res_k {x : k} (hx : Dp w 0 (algebraMap k L x)) :
    ∃ θ : 𝓞 k, Dp w 1 (algebraMap k L (x - θ)) := by
  let v : Pm k := w.under (𝓞 k)
  let f : 𝓞 k →+* 𝓞 L := algebraMap (𝓞 k) (𝓞 L)
  have hf : ∀ a : 𝓞 k, ((f a : 𝓞 L) : L) = algebraMap k L a := fun a => rfl
  have hm : ∀ a : 𝓞 k, f a ∈ w.asIdeal ↔ a ∈ v.asIdeal := fun a => Iff.rfl
  have hu : ∀ a : 𝓞 k, a ∉ v.asIdeal → ord w (algebraMap k L a) = 0 ∧ algebraMap k L (a : k) ≠ 0 :=
    fun a ha => by
      rw [← hf]
      exact ⟨ord_coe_eq_zero (mt (hm a).1 ha), fun e => ha (by
        rw [← hm, show f a = 0 from RingOfIntegers.coe_injective e]; exact zero_mem _)⟩
  obtain ⟨n, d, hnd⟩ : ∃ n d : 𝓞 k, d ∉ v.asIdeal ∧ x * d = n := by
    obtain ⟨n, d, h | h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq x
    · exact ⟨n, d, d.2, h⟩
    refine ⟨d, n, fun hn => ?_, h⟩
    have h1 : Dp w 1 (algebraMap k L n) := hf n ▸ dp_one_coe.2 ((hm n).2 hn)
    have h2 := hx.mul' h1 (le_refl 1)
    rw [← map_mul, show x * n = ((d : 𝓞 k) : k) from h] at h2
    have := (dp_iff (hu d d.2).2).1 h2
    rw [(hu d d.2).1] at this; omega
  obtain ⟨c, hc⟩ := Ideal.Quotient.exists_inv (I := v.asIdeal) (a := Ideal.Quotient.mk _ d)
    (mt Ideal.Quotient.eq_zero_iff_mem.1 hnd.1)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_mul, ← map_one (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq] at hc
  refine ⟨n * c, ?_⟩
  have h1 : Dp w 1 (algebraMap k L ((d * c - 1 : 𝓞 k) : k)) := hf _ ▸ dp_one_coe.2 ((hm _).2 hc)
  have := (hx.mul' h1 (le_refl 1)).neg
  rw [← map_mul, ← map_neg] at this
  convert this using 2
  change x - (n : k) * c = -(x * ((d : k) * c - 1))
  rw [← hnd.2]; ring

theorem exists_res {x : L} (hx : Dp w 0 x) : ∃ a : 𝓞 L, Dp w 1 (x - a) := by
  obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer (dp_zero_iff.1 hx)
    (Units.mk0 (1 : ℤᵐ⁰) one_ne_zero)
  exact ⟨a, (dp_one_iff.2 ha).comm⟩

/-- At a split prime the residues come from `k`. -/
theorem exists_res_split [IsGalois k L] (hw : Split k w) {x : L} (hx : Dp w 0 x) :
    ∃ θ : 𝓞 k, Dp w 1 (x - algebraMap k L θ) := by
  classical
  obtain ⟨x, hx'⟩ := exists_res hx
  choose! a ha hb using hw
  let b : 𝓞 L := ∏ σ ∈ univ.erase (1 : L ≃ₐ[k] L), gI σ (a σ)
  have hb0 : b ∉ w.asIdeal := fun h => by
    obtain ⟨σ, hσ, h⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
    exact hb σ (ne_of_mem_erase hσ) h
  have hb1 : ∀ τ : L ≃ₐ[k] L, τ ≠ 1 → gI τ b ∈ w.asIdeal := fun τ hτ => by
    have hτ' : τ⁻¹ ≠ 1 := inv_ne_one.2 hτ
    rw [show b = ∏ σ ∈ univ.erase (1 : L ≃ₐ[k] L), gI σ (a σ) from rfl, map_prod]
    refine Ideal.IsPrime.prod_mem_iff.2 ⟨τ⁻¹, mem_erase.2 ⟨hτ', mem_univ _⟩, ?_⟩
    rw [show gI τ (gI τ⁻¹ (a τ⁻¹)) = a τ⁻¹ from smul_inv_smul τ _]
    exact ha _ hτ'
  obtain ⟨c, hc⟩ := Ideal.Quotient.exists_inv (I := w.asIdeal) (a := Ideal.Quotient.mk _ b)
    (mt Ideal.Quotient.eq_zero_iff_mem.1 hb0)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_mul, ← map_one (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq] at hc
  let y : 𝓞 L := x * c * b
  let t : 𝓞 L := ∑ σ : L ≃ₐ[k] L, gI σ y
  have ht : algebraMap k L (Algebra.trace k L (y : L)) = t := by
    rw [trace_eq_sum_automorphisms]
    change _ = algebraMap (𝓞 L) L (∑ σ : L ≃ₐ[k] L, gI σ y)
    rw [map_sum]; rfl
  refine ⟨⟨Algebra.trace k L (y : L), (isIntegral_algebraMap_iff (B := L)).1 (ht ▸ t.2)⟩, ?_⟩
  refine hx'.trans ?_
  change Dp w 1 (_ - algebraMap k L (Algebra.trace k L (y : L)))
  rw [ht]
  have : x - t ∈ w.asIdeal := by
    have h1 : t - y ∈ w.asIdeal := by
      rw [show t - y = ∑ σ ∈ univ.erase (1 : L ≃ₐ[k] L), gI σ y by
        rw [sub_eq_iff_eq_add, add_comm]
        exact (add_sum_erase _ (fun σ : L ≃ₐ[k] L => gI σ y) (mem_univ 1)).symm.trans
          (by rw [show gI (1 : L ≃ₐ[k] L) y = y from one_smul (L ≃ₐ[k] L) y])]
      refine Ideal.sum_mem _ fun σ hσ => ?_
      simp only [y, map_mul]; exact Ideal.mul_mem_left _ _ (hb1 σ (ne_of_mem_erase hσ))
    have h2 : x - y ∈ w.asIdeal := by
      rw [show x - y = -(x * (b * c - 1)) by simp only [y]; ring]
      exact neg_mem (Ideal.mul_mem_left _ _ hc)
    convert sub_mem h2 h1 using 1; ring
  simpa using dp_one_coe.2 this

end Res

end

end Shared.Tor
