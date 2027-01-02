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

-- Taken from an earlier Lean development on super-approximation from the same proof search.

public import ThinPart.LieArith.RSys
public import TauCeti.RingTheory.Nilpotent.Log

@[expose] public section

set_option linter.all false

/-!
# Truncated power series with noncommuting coefficients

`Ser K A` is the ring `A[X]/(X^K)`. Elements of positive order are nilpotent, so the finite
exponential and logarithm apply to them.
-/

namespace LieArith.Cv.Bch

open Finset Polynomial

noncomputable section

variable {A : Type*} [Ring A]

/-- Polynomials vanishing below degree `K`. -/
def tailIdeal (K : ℕ) (A : Type*) [Ring A] : Ideal A[X] where
  carrier := {p | ∀ n < K, p.coeff n = 0}
  add_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  zero_mem' n _ := by simp
  smul_mem' c p hp n hn := by
    rw [smul_eq_mul, coeff_mul]
    refine sum_eq_zero fun ij hij => ?_
    have := mem_antidiagonal.1 hij
    rw [hp ij.2 (by omega), mul_zero]

instance (K : ℕ) : (tailIdeal K A).IsTwoSided where
  mul_mem_of_left b ha n hn := by
    rw [coeff_mul]
    refine sum_eq_zero fun ij hij => ?_
    have := mem_antidiagonal.1 hij
    rw [ha ij.1 (by omega), zero_mul]

/-- The ring of power series truncated below degree `K`. -/
abbrev Ser (K : ℕ) (A : Type*) [Ring A] : Type _ := A[X] ⧸ tailIdeal K A

namespace Ser

variable {K : ℕ}

/-- The class of a polynomial. -/
def ofP (p : A[X]) : Ser K A := Ideal.Quotient.mk _ p

/-- The `n`-th coefficient, zero from `K` on. -/
def cf (n : ℕ) (u : Ser K A) : A :=
  Quotient.liftOn' u (fun p => if n < K then p.coeff n else 0) fun p q h => by
    split_ifs with hn
    · have := (Submodule.quotientRel_def _).1 h n hn
      rwa [coeff_sub, sub_eq_zero] at this
    · rfl

@[simp] theorem cf_ofP (n : ℕ) (p : A[X]) : cf n (ofP p : Ser K A) = if n < K then p.coeff n else 0 :=
  rfl

theorem surj (u : Ser K A) : ∃ p, ofP p = u := Ideal.Quotient.mk_surjective u

theorem cf_of_le {n : ℕ} (h : K ≤ n) (u : Ser K A) : cf n u = 0 :=
by
  obtain ⟨p, rfl⟩ := surj u; simp [not_lt.2 h]

@[simp] theorem cf_add (n : ℕ) (u v : Ser K A) : cf n (u + v) = cf n u + cf n v :=
by
  obtain ⟨p, rfl⟩ := surj u; obtain ⟨q, rfl⟩ := surj v
  change cf n (ofP (p + q) : Ser K A) = _; by_cases h : n < K <;> simp [h]

@[simp] theorem cf_zero (n : ℕ) : cf n (0 : Ser K A) = 0 := by
  change cf n (ofP 0 : Ser K A) = _; simp

@[simp] theorem cf_neg (n : ℕ) (u : Ser K A) : cf n (-u) = -cf n u :=
by
  obtain ⟨p, rfl⟩ := surj u
  change cf n (ofP (-p) : Ser K A) = _; by_cases h : n < K <;> simp [h]

@[simp] theorem cf_sub (n : ℕ) (u v : Ser K A) : cf n (u - v) = cf n u - cf n v := by
  rw [sub_eq_add_neg, cf_add, cf_neg, sub_eq_add_neg]

@[simp] theorem cf_one (n : ℕ) : cf n (1 : Ser K A) = if n = 0 ∧ 0 < K then 1 else 0 := by
  change cf n (ofP 1 : Ser K A) = _
  rw [cf_ofP, coeff_one]
  split_ifs <;> first | rfl | omega

@[simp] theorem cf_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Ser K A) :
    cf n (∑ i ∈ s, f i) = ∑ i ∈ s, cf n (f i) :=
  map_sum (AddMonoidHom.mk' (cf n) (cf_add n)) f s

@[simp] theorem cf_nsmul (n m : ℕ) (u : Ser K A) : cf n (m • u) = m • cf n u :=
  map_nsmul (AddMonoidHom.mk' (cf n) (cf_add n)) m u

@[simp] theorem cf_zsmul (n : ℕ) (m : ℤ) (u : Ser K A) : cf n (m • u) = m • cf n u :=
  map_zsmul (AddMonoidHom.mk' (cf n) (cf_add n)) m u

@[simp] theorem cf_smul [Algebra ℚ A] (n : ℕ) (r : ℚ) (u : Ser K A) : cf n (r • u) = r • cf n u :=
  map_rat_smul (AddMonoidHom.mk' (cf n) (cf_add n)) r u

@[ext] theorem ext {u v : Ser K A} (h : ∀ n < K, cf n u = cf n v) : u = v := by
  obtain ⟨p, rfl⟩ := surj u; obtain ⟨q, rfl⟩ := surj v
  refine Ideal.Quotient.eq.2 fun n hn => ?_
  have := h n hn
  simp only [cf_ofP, hn, ite_true] at this
  rw [coeff_sub, this, sub_self]

theorem cf_mul {n : ℕ} (hn : n < K) (u v : Ser K A) :
    cf n (u * v) = ∑ i ∈ range (n + 1), cf i u * cf (n - i) v := by
  obtain ⟨p, rfl⟩ := surj u; obtain ⟨q, rfl⟩ := surj v
  change cf n (ofP (p * q) : Ser K A) = _
  rw [cf_ofP, ite_eq_left hn, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [cf_ofP, cf_ofP, ite_eq_left (by omega), ite_eq_left (by omega)]

/-- The series with given coefficients. -/
def ofCf (f : ℕ → A) : Ser K A := ofP (∑ n ∈ range K, monomial n (f n))

@[simp] theorem cf_ofCf (f : ℕ → A) (n : ℕ) :
    cf n (ofCf f : Ser K A) = if n < K then f n else 0 := by
  rw [ofCf, cf_ofP, finsetSum_coeff]
  split_ifs with h
  · simp [coeff_monomial, Finsupp.single_apply, h]
  · rfl

/-- The monomial `x X^n`. -/
def mono (n : ℕ) (x : A) : Ser K A := ofCf fun m => if m = n then x else 0

@[simp] theorem cf_mono (n m : ℕ) (x : A) :
    cf m (mono n x : Ser K A) = if m = n ∧ n < K then x else 0 := by
  rw [mono, cf_ofCf]
  split_ifs <;> first | rfl | omega

/-- `u` has order at least `m`. -/
def Ord (m : ℕ) (u : Ser K A) : Prop := ∀ n < m, cf n u = 0

namespace Ord
variable {m m' : ℕ} {u v : Ser K A}

theorem zero (m : ℕ) : Ord m (0 : Ser K A) := fun _ _ => cf_zero _
theorem of_zero (u : Ser K A) : Ord 0 u := fun _ h => absurd h (Nat.not_lt_zero _)
theorem mono' (h : Ord m u) (hm : m' ≤ m) : Ord m' u := fun n hn => h n (by omega)
theorem add (h : Ord m u) (h' : Ord m v) : Ord m (u + v) := fun n hn => by simp [h n hn, h' n hn]
theorem neg (h : Ord m u) : Ord m (-u) := fun n hn => by simp [h n hn]
theorem sub (h : Ord m u) (h' : Ord m v) : Ord m (u - v) := fun n hn => by simp [h n hn, h' n hn]
theorem sum {ι : Type*} {s : Finset ι} {f : ι → Ser K A} (h : ∀ i ∈ s, Ord m (f i)) :
    Ord m (∑ i ∈ s, f i) := fun n hn => by
  rw [cf_sum]; exact sum_eq_zero fun i hi => h i hi n hn
theorem smul [Algebra ℚ A] (h : Ord m u) (r : ℚ) : Ord m (r • u) := fun n hn => by simp [h n hn]
theorem zsmul (h : Ord m u) (r : ℤ) : Ord m (r • u) := fun n hn => by
  rw [cf_zsmul, h n hn, smul_zero]
theorem eq_zero (h : Ord K u) : u = 0 := ext fun n hn => by simp [h n hn]
theorem mul (h : Ord m u) (h' : Ord m' v) : Ord (m + m') (u * v) := fun n hn => by
  by_cases hK : n < K
  · rw [cf_mul hK]
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.1 hi
    by_cases him : i < m
    · rw [h i him, zero_mul]
    · rw [h' (n - i) (by omega), mul_zero]
  · exact cf_of_le (not_lt.1 hK) _
theorem mul_left (h : Ord m v) (u : Ser K A) : Ord m (u * v) := by
  simpa using (of_zero u).mul h
theorem mul_right (h : Ord m u) (v : Ser K A) : Ord m (u * v) := h.mul (of_zero v)
theorem pow (h : Ord m u) (k : ℕ) : Ord (m * k) (u ^ k) := by
  induction k with
  | zero => exact of_zero _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h
theorem pow' (h : Ord 1 u) (k : ℕ) : Ord k (u ^ k) := by simpa using h.pow k
theorem pow_eq_zero (h : Ord 1 u) : u ^ K = 0 := (h.pow' K).eq_zero
theorem nilp (h : Ord 1 u) : IsNilpotent u := ⟨K, h.pow_eq_zero⟩
end Ord

theorem ord_mono {n : ℕ} (x : A) : Ord n (mono n x : Ser K A) := fun m hm => by
  simp [show m ≠ n by omega]


theorem ord_one_iff {u : Ser K A} : Ord 1 u ↔ cf 0 u = 0 :=
  ⟨fun h => h 0 one_pos, fun h n hn => by rwa [Nat.lt_one_iff.1 hn]⟩

theorem ord_sub_mul {m : ℕ} {u u' v v' : Ser K A} (h : Ord m (u - u')) (h' : Ord m (v - v')) :
    Ord m (u * v - u' * v') := by
  have := (h.mul_right v).add (h'.mul_left u')
  convert this using 1
  noncomm_ring

theorem ord_sub_pow {m : ℕ} {u v : Ser K A} (h : Ord m (u - v)) (k : ℕ) :
    Ord m (u ^ k - v ^ k) := by
  induction k with
  | zero => simpa using Ord.zero m
  | succ k ih => rw [pow_succ, pow_succ]; exact ord_sub_mul ih h

/-- Truncation to a shorter length. -/
def cut {K' : ℕ} (h : K' ≤ K) : Ser K A →+* Ser K' A :=
  Ideal.Quotient.lift _ (Ideal.Quotient.mk _) fun _ hp =>
    Ideal.Quotient.eq_zero_iff_mem.2 fun n hn => hp n (lt_of_lt_of_le hn h)

@[simp] theorem cf_cut {K' : ℕ} (h : K' ≤ K) (n : ℕ) (u : Ser K A) :
    cf n (cut h u) = if n < K' then cf n u else 0 := by
  obtain ⟨p, rfl⟩ := surj u
  change cf n (ofP p : Ser K' A) = _
  by_cases hn : n < K'
  · simp [hn, lt_of_lt_of_le hn h]
  · simp [hn]

theorem cut_eq_zero_iff {K' : ℕ} (h : K' ≤ K) {u : Ser K A} : cut h u = 0 ↔ Ord K' u := by
  constructor
  · intro hu n hn
    have := congrArg (cf n) hu
    simpa [hn] using this
  · intro hu
    ext n hn
    simp [hn, hu n hn]

theorem cut_eq_iff {K' : ℕ} (h : K' ≤ K) {u v : Ser K A} : cut h u = cut h v ↔ Ord K' (u - v) := by
  rw [← cut_eq_zero_iff h, map_sub, sub_eq_zero]

/-- Rescaling the variable by an integer. -/
def scale (r : ℤ) : Ser K A →+* Ser K A where
  toFun u := ofCf fun n => r ^ n • cf n u
  map_one' := by
    ext n hn
    rw [cf_ofCf, ite_eq_left hn, cf_one]
    by_cases h0 : n = 0
    · subst h0; simp [hn]
    · simp [h0]
  map_mul' u v := by
    ext n hn
    rw [cf_ofCf, ite_eq_left hn, cf_mul hn, cf_mul hn, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [cf_ofCf, cf_ofCf, ite_eq_left (by omega), ite_eq_left (by omega), smul_mul_smul_comm,
      ← pow_add, Nat.add_sub_cancel' (by omega)]
  map_zero' := by ext n hn; simp
  map_add' u v := by
    ext n hn
    simp only [cf_ofCf, cf_add, hn, ite_true, smul_add]

@[simp] theorem cf_scale (r : ℤ) (n : ℕ) (u : Ser K A) : cf n (scale r u) = r ^ n • cf n u := by
  change cf n (ofCf _ : Ser K A) = _
  rw [cf_ofCf]
  split_ifs with h
  · rfl
  · rw [cf_of_le (not_lt.1 h), smul_zero]

theorem Ord.scale' {m : ℕ} {u : Ser K A} (h : Ord m u) (r : ℤ) : Ord m (scale r u) :=
  fun n hn => by rw [cf_scale, h n hn, smul_zero]

section ExpLog
variable [Algebra ℚ A] {m : ℕ} {u v g : Ser K A}

/-- Finite exponential. -/
abbrev ex (u : Ser K A) : Ser K A := IsNilpotent.exp u
/-- Finite logarithm. -/
abbrev lg (g : Ser K A) : Ser K A := IsNilpotent.log g

theorem ex_eq (h : Ord 1 u) : ex u = ∑ i ∈ range (K + 1), (i.factorial : ℚ)⁻¹ • u ^ i :=
  IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ K) h.pow_eq_zero)

theorem lg_eq (h : Ord 1 (g - 1)) :
    lg g = ∑ i ∈ range (K + 1), ((-1 : ℚ) ^ (i + 1) / i) • (g - 1) ^ i :=
  IsNilpotent.log_eq_sum (pow_eq_zero_of_le (Nat.le_succ K) h.pow_eq_zero)

theorem ex_eq' (h : Ord 1 u) : ex u - 1 = ∑ i ∈ range K, ((i + 1).factorial : ℚ)⁻¹ • u ^ (i + 1) := by
  rw [ex_eq h, sum_range_succ']; simp

theorem lg_eq' (h : Ord 1 (g - 1)) :
    lg g = ∑ i ∈ range K, ((-1 : ℚ) ^ i / (i + 1 : ℕ)) • (g - 1) ^ (i + 1) := by
  rw [lg_eq h, sum_range_succ']
  simp [pow_succ]

theorem ord_ex (h : Ord m u) (h1 : Ord 1 u) : Ord m (ex u - 1) := by
  rw [ex_eq' h1]
  exact Ord.sum fun i _ => ((h.pow (i + 1)).mono' (Nat.le_mul_of_pos_right _ i.succ_pos)).smul _

theorem ord_lg (h : Ord m (g - 1)) (h1 : Ord 1 (g - 1)) : Ord m (lg g) := by
  rw [lg_eq' h1]
  exact Ord.sum fun i _ => ((h.pow (i + 1)).mono' (Nat.le_mul_of_pos_right _ i.succ_pos)).smul _

theorem ord_ex_sub (h : Ord m (u - v)) (hu : Ord 1 u) (hv : Ord 1 v) : Ord m (ex u - ex v) := by
  rw [ex_eq hu, ex_eq hv, ← sum_sub_distrib]
  exact Ord.sum fun i _ => by rw [← smul_sub]; exact (ord_sub_pow h i).smul _

theorem ord_lg_sub {g' : Ser K A} (h : Ord m (g - g')) (hg : Ord 1 (g - 1))
    (hg' : Ord 1 (g' - 1)) : Ord m (lg g - lg g') := by
  rw [lg_eq hg, lg_eq hg', ← sum_sub_distrib]
  refine Ord.sum fun i _ => ?_
  rw [← smul_sub]
  exact (ord_sub_pow (by rwa [sub_sub_sub_cancel_right]) i).smul _

omit [Algebra ℚ A] in
theorem ord_mul_sub_one {g' : Ser K A} (h : Ord m (g - 1)) (h' : Ord m (g' - 1)) :
    Ord m (g * g' - 1) := by
  have := (h.mul_right g').add h'
  rwa [sub_mul, one_mul, sub_add_sub_cancel] at this

theorem lg_ex (h : Ord 1 u) : lg (ex u) = u := IsNilpotent.log_exp h.nilp
theorem ex_lg (h : Ord 1 (g - 1)) : ex (lg g) = g := IsNilpotent.exp_log h.nilp

theorem ex_add (hc : Commute u v) (hu : Ord 1 u) (hv : Ord 1 v) : ex (u + v) = ex u * ex v :=
  IsNilpotent.exp_add_of_commute hc hu.nilp hv.nilp

theorem ex_neg_mul (h : Ord 1 u) : ex (-u) * ex u = 1 := IsNilpotent.exp_neg_mul_exp_self h.nilp
theorem ex_mul_neg (h : Ord 1 u) : ex u * ex (-u) = 1 := IsNilpotent.exp_mul_exp_neg_self h.nilp

theorem ex_nsmul (h : Ord 1 u) (n : ℕ) : ex (n • u) = ex u ^ n := by
  induction n with
  | zero => simp [ex]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    exact ex_add ((Commute.refl u).smul_left n) (by simpa using h.zsmul n) h

/-- The unit `exp u`. -/
def exU (u : Ser K A) (h : Ord 1 u) : (Ser K A)ˣ :=
  ⟨ex u, ex (-u), ex_mul_neg h, ex_neg_mul h⟩

theorem ex_zsmul (h : Ord 1 u) (n : ℤ) : ex (n • u) = ((exU u h ^ n : (Ser K A)ˣ) : Ser K A) := by
  cases n with
  | ofNat n => simpa [exU] using ex_nsmul h n
  | negSucc n =>
    rw [negSucc_zsmul, _root_.zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, ← neg_nsmul]
    exact ex_nsmul h.neg _

theorem map_ex {K' : ℕ} (f : Ser K A →+* Ser K' A) (h : Ord 1 u) : f (ex u) = ex (f u) :=
  IsNilpotent.map_exp h.nilp f
theorem map_lg {K' : ℕ} (f : Ser K A →+* Ser K' A) (h : Ord 1 (g - 1)) : f (lg g) = lg (f g) :=
  IsNilpotent.map_log h.nilp f

omit [Algebra ℚ A] in
theorem Ord.cut' {K' : ℕ} (hK : K' ≤ K) (h : Ord m u) : Ord m (cut hK u) := fun n hn => by
  rw [cf_cut, h n hn, ite_self]

/-- Exponentials of elements commuting below degree `m`. -/
theorem ord_ex_mul_ex_sub (hc : Ord m (u * v - v * u)) (hu : Ord 1 u) (hv : Ord 1 v) :
    Ord m (ex u * ex v - ex (u + v)) := by
  rcases le_total m K with hm | hm
  · rw [← cut_eq_iff hm, map_mul, map_ex _ hu, map_ex _ hv, map_ex _ (hu.add hv), map_add]
    have hc' : Commute (cut hm u) (cut hm v) := by
      have := (cut_eq_iff hm).2 hc
      rwa [map_mul, map_mul] at this
    exact (ex_add hc' (hu.cut' hm) (hv.cut' hm)).symm
  · rw [ex_add (sub_eq_zero.1 (hc.mono' hm).eq_zero) hu hv, sub_self]
    exact Ord.zero m

end ExpLog

end Ser

end

end LieArith.Cv.Bch
