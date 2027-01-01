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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Dn.Shim
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Local depth of scalars and of global elements of `D`, and continuity of the reduced
norm. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section

namespace LatticeDecay.Dn

open NumberField IsDedekindDomain Polynomial DegreeSixKernel KernelCore Module

section Scalar

variable {k : Type} [Field k] [NumberField k]

/-- `x ∈ ϖ_v^m`. -/
def Dp (v : PlK k) (m : ℕ) (x : k) : Prop := v.valuation k x ≤ WithZero.exp (-(m : ℤ))

theorem valued_k (v : PlK k) (x : k) : Valued.v (algebraMap k (v.adicCompletion k) x) = v.valuation k x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

theorem vl_ne_zero (v : PlK k) {x : k} (hx : x ≠ 0) : v.valuation k x ≠ 0 := (Valuation.ne_zero_iff _).2 hx

theorem vl_int_le (v : PlK k) (a : 𝓞 k) : v.valuation k (a : k) ≤ 1 := v.valuation_le_one a

theorem vl_nat_le (v : PlK k) (a : ℕ) : v.valuation k (a : k) ≤ 1 := by
  simpa using vl_int_le v (a : 𝓞 k)

theorem vl_eq_exp (v : PlK k) {x : k} (hx : x ≠ 0) : v.valuation k x = WithZero.exp (WithZero.log (v.valuation k x)) :=
  (WithZero.exp_log (vl_ne_zero v hx)).symm

/-- The order of `x` at `v`, truncated. -/
def ordv (v : PlK k) (x : k) : ℕ := (-WithZero.log (v.valuation k x)).toNat

theorem vl_eq_ordv (v : PlK k) {x : k} (hx : x ≠ 0) (h1 : v.valuation k x ≤ 1) :
    v.valuation k x = WithZero.exp (-(ordv v x : ℤ)) := by
  rw [vl_eq_exp v hx] at h1 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  rw [ordv, Int.toNat_of_nonneg (by omega), neg_neg]

theorem vl_nat (v : PlK k) {a : ℕ} (ha : a ≠ 0) :
    v.valuation k (a : k) = WithZero.exp (-(ordN v a : ℤ)) :=
  vl_eq_ordv v (Nat.cast_ne_zero.2 ha) (vl_nat_le v a)

theorem ordN_one (v : PlK k) : ordN v 1 = 0 := by simp [ordN]

theorem ordN_mul (v : PlK k) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ordN v (a * b) = ordN v a + ordN v b := by
  have h := vl_nat v (mul_ne_zero ha hb)
  rw [Nat.cast_mul, map_mul, vl_nat v ha, vl_nat v hb, ← WithZero.exp_add,
    WithZero.exp_inj] at h
  omega

theorem le_ordN_of_dvd (v : PlK k) {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : ordN v a ≤ ordN v b := by
  obtain ⟨c, rfl⟩ := h
  rw [ordN_mul v (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]; omega

theorem nv_ne_zero (v : PlK k) : nv v ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot

theorem natCast_mem_iff (v : PlK k) {a : ℕ} : v.valuation k (a : k) < 1 ↔ (a : 𝓞 k) ∈ v.asIdeal := by
  simpa using v.valuation_lt_one_iff_mem (K := k) (a : 𝓞 k)

theorem ordN_pos (v : PlK k) {a : ℕ} (ha : a ≠ 0) : 0 < ordN v a ↔ (a : 𝓞 k) ∈ v.asIdeal := by
  rw [← natCast_mem_iff, vl_nat v ha, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem ordN_eq_zero (v : PlK k) {a : ℕ} (ha : a ≠ 0) (h : (a : 𝓞 k) ∉ v.asIdeal) :
    ordN v a = 0 := by
  have := ordN_pos v ha; by_contra h0; exact h (this.1 (Nat.pos_of_ne_zero h0))

theorem ordN_pow (v : PlK k) {a : ℕ} (ha : a ≠ 0) (j : ℕ) : ordN v (a ^ j) = j * ordN v a := by
  induction j with
  | zero => simp [ordN_one]
  | succ j ih => rw [pow_succ, ordN_mul v (pow_ne_zero _ ha) ha, ih]; ring

theorem le_ordN_nv (v : PlK k) (j : ℕ) : j ≤ ordN v (nv v ^ j) := by
  rw [ordN_pow v (nv_ne_zero v)]
  exact Nat.le_mul_of_pos_right _ ((ordN_pos v (nv_ne_zero v)).2 (Ideal.absNorm_mem _))

/-- A level of depth at least `j` on a finite set. -/
theorem exists_level (T : Finset (PlK k)) (j : ℕ) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ v ∈ T, j ≤ ordN v m := by
  refine ⟨(∏ v ∈ T, nv v) ^ j, pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => nv_ne_zero v),
    fun v hv => (le_ordN_nv v j).trans (le_ordN_of_dvd v ?_ (pow_dvd_pow_of_dvd
      (Finset.dvd_prod_of_mem _ hv) j))⟩
  exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => nv_ne_zero v)

theorem finite_mem {a : ℕ} (ha : a ≠ 0) : {v : PlK k | (a : 𝓞 k) ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {(a : 𝓞 k)}) (by simpa using ha)).subset fun v hv =>
    Ideal.dvd_span_singleton.2 hv

theorem finite_ordN {a : ℕ} (ha : a ≠ 0) : {v : PlK k | ordN v a ≠ 0}.Finite :=
  (finite_mem ha).subset fun v hv => by_contra fun h => hv (ordN_eq_zero v ha h)

variable {v : PlK k} {m m' : ℕ} {x y : k}

theorem Dp.zero : Dp v m 0 := by simp [Dp]
theorem Dp.add (hx : Dp v m x) (hy : Dp v m y) : Dp v m (x + y) := Valuation.map_add_le _ hx hy
theorem Dp.neg (hx : Dp v m x) : Dp v m (-x) := by unfold Dp at *; rwa [Valuation.map_neg]
theorem Dp.sub (hx : Dp v m x) (hy : Dp v m y) : Dp v m (x - y) := Valuation.map_sub_le _ hx hy
theorem Dp.mono (h : m ≤ m') (hx : Dp v m' x) : Dp v m x :=
  hx.trans (WithZero.exp_le_exp.2 (by omega))
theorem Dp.mul (hx : Dp v m x) (hy : Dp v m' y) : Dp v (m + m') (x * y) := by
  unfold Dp at *
  rw [map_mul, Nat.cast_add, neg_add, WithZero.exp_add]
  exact mul_le_mul' hx hy
theorem Dp.mul_le (hx : Dp v m x) (hy : v.valuation k y ≤ 1) : Dp v m (x * y) := by
  unfold Dp at *; rw [map_mul]; exact (mul_le_of_le_one_right' hy).trans hx
theorem Dp.le_mul (hx : Dp v m x) (hy : v.valuation k y ≤ 1) : Dp v m (y * x) := mul_comm x y ▸ hx.mul_le hy
theorem Dp.le_one (hx : Dp v m x) : v.valuation k x ≤ 1 :=
  hx.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
theorem dp_zero_iff : Dp v 0 x ↔ v.valuation k x ≤ 1 := by simp [Dp]
theorem Dp.sum {ι : Type*} {s : Finset ι} {f : ι → k} (h : ∀ i ∈ s, Dp v m (f i)) :
    Dp v m (∑ i ∈ s, f i) := Valuation.map_sum_le _ h
theorem Dp.pow (hx : Dp v m x) (j : ℕ) : Dp v (m * j) (x ^ j) := by
  induction j with
  | zero => simpa [dp_zero_iff]
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hx
theorem Dp.pow' (hx : Dp v m x) {j : ℕ} (hj : j ≠ 0) : Dp v m (x ^ j) :=
  (hx.pow j).mono (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj))

theorem dp_nat {a : ℕ} (ha : a ≠ 0) : Dp v (ordN v a) (a : k) := (vl_nat v ha).le

theorem dp_of_mul {a : k} (ha : a ≠ 0) (h1 : v.valuation k a ≤ 1) (h : Dp v (m + ordv v a) (a * x)) :
    Dp v m x := by
  unfold Dp at *
  rw [map_mul, show v.valuation k a = _ from vl_eq_ordv v ha h1, Nat.cast_add, neg_add,
    WithZero.exp_add, mul_comm (WithZero.exp (-(m : ℤ)))] at h
  exact le_of_mul_le_mul_left h (zero_lt_iff.2 WithZero.exp_ne_zero)

theorem dp_of_nat_mul {a : ℕ} (ha : a ≠ 0) (h : Dp v (m + ordN v a) (a * x)) : Dp v m x :=
  dp_of_mul (Nat.cast_ne_zero.2 ha) (vl_nat_le v a) h

theorem exists_not_dp (v : PlK k) (hx : x ≠ 0) : ∃ m, ¬ Dp v m x :=
  ⟨ordv v x + 1, fun h => by
    unfold Dp at h; rw [vl_eq_exp v hx, WithZero.exp_le_exp] at h; unfold ordv at h; omega⟩

/-- Every scalar is bounded. -/
theorem exists_bound (v : PlK k) (x : k) : ∃ c : ℕ, ∀ m y, Dp v (m + c) y → Dp v m (x * y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, fun _ _ _ => by rw [zero_mul]; exact Dp.zero⟩
  obtain ⟨l, hl⟩ : ∃ l, v.valuation k x = WithZero.exp l := ⟨_, vl_eq_exp v hx⟩
  refine ⟨l.toNat, fun m y hy => ?_⟩
  unfold Dp at *
  rw [map_mul, hl]
  refine (mul_le_mul_right hy _).trans ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega

theorem exists_pow_bound (v : PlK k) (x : k) :
    ∃ c : ℕ, ∀ j, c ≤ j → v.valuation k ((nv v : k) ^ j * x) ≤ 1 := by
  obtain ⟨c, hc⟩ := exists_bound v x
  refine ⟨c, fun j hj => ?_⟩
  have h : Dp v (0 + c) ((nv v ^ j : ℕ) : k) :=
    (dp_nat (pow_ne_zero j (nv_ne_zero v))).mono (by have := le_ordN_nv v j; omega)
  rw [mul_comm]; simpa using dp_zero_iff.1 (hc 0 _ h)

theorem vl_inv_le (h : Dp v 1 (x - 1)) : v.valuation k x = 1 := by
  have : v.valuation k (x - 1) < v.valuation k (1 : k) := by
    rw [map_one]; exact h.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have := Valuation.map_add_eq_of_lt_left _ this
  simpa using this

theorem Dp.inv_sub_one (h : Dp v m (x - 1)) (hm : 1 ≤ m) : Dp v m (x⁻¹ - 1) := by
  have h1 := vl_inv_le (h.mono hm)
  have hx : x ≠ 0 := by rintro rfl; simp at h1
  have : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [this]; exact h.neg.mul_le (by rw [map_inv₀, h1, inv_one])

theorem Dp.pow_sub_one (h : Dp v m (x - 1)) (j : ℕ) : Dp v m (x ^ j - 1) := by
  have hx : v.valuation k x ≤ 1 := by simpa using Valuation.map_add_le _ h.le_one (map_one _).le
  induction j with
  | zero => simpa using Dp.zero
  | succ j ih =>
    rw [show x ^ (j + 1) - 1 = (x ^ j - 1) * x + (x - 1) by ring]
    exact (ih.mul_le hx).add h

/-- Clearing denominators by a natural number. -/
theorem exists_nat_den (x : k) : ∃ d : ℕ, d ≠ 0 ∧ ∃ a : 𝓞 k, (d : k) * x = a := by
  obtain ⟨y, hy, hi⟩ := IsAlgebraic.exists_integral_multiple (R := ℤ)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).2 (Algebra.IsAlgebraic.isAlgebraic x))
  refine ⟨y.natAbs, Int.natAbs_ne_zero.2 hy, ?_⟩
  rcases Int.natAbs_eq y with e | e
  · refine ⟨⟨_, hi⟩, ?_⟩
    change _ = y • x
    rw [zsmul_eq_mul]; conv_rhs => rw [e]
    simp
  · refine ⟨⟨_, hi.neg⟩, ?_⟩
    change _ = -(y • x)
    rw [zsmul_eq_mul]; conv_rhs => rw [e]
    simp

theorem exists_nat_den_fintype {ι : Type*} [Fintype ι] (f : ι → k) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ i, ∃ a : 𝓞 k, (d : k) * f i = a := by
  choose d hd a ha using fun i => exists_nat_den (f i)
  classical
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.2 fun i _ => hd i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  exact ⟨c * a i, by rw [hc, Nat.cast_mul, mul_right_comm, ha, mul_comm]; push_cast; rfl⟩

/-- A common denominator outside `v`. -/
theorem exists_den_fintype {ι : Type*} [Fintype ι] (f : ι → k) (h : ∀ i, v.valuation k (f i) ≤ 1) :
    ∃ d : 𝓞 k, d ∉ v.asIdeal ∧ ∀ i, ∃ a : 𝓞 k, (d : k) * f i = a := by
  classical
  choose a d hd using fun i => v.exists_primeCompl_mul_eq_of_integer (f i) (h i)
  refine ⟨((∏ i, d i : v.asIdeal.primeCompl) : 𝓞 k), (∏ i, d i : v.asIdeal.primeCompl).2,
    fun i => ⟨(∏ j ∈ Finset.univ.erase i, (d j : 𝓞 k)) * a i, ?_⟩⟩
  rw [SubmonoidClass.coe_finsetProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  change algebraMap (𝓞 k) k _ * _ = algebraMap (𝓞 k) k _
  rw [map_mul, map_mul, ← hd]; ring

end Scalar

/-! ### Depth in `D_v` -/

section Local

variable {Z : Setup} {v : (ZPl Z)} {m m' : ℕ} {x y : Z.Dv v}

theorem vdeep_iff {r : Kv v} : VDeep v m r ↔ Valued.v r ≤ WithZero.exp (-(m : ℤ)) := Iff.rfl

theorem vdeep_k {a : ℚ} : VDeep v m (algebraMap ℚ (Kv v) a) ↔ Dp v m a := by
  rw [vdeep_iff, valued_k]; rfl

theorem inOv_gen {r : Kv v} (hr : VDeep v m r) {y : Z.D} (hy : y ∈ Z.O) :
    Z.InOv v m (r • Z.loc v y) := AddSubgroup.subset_closure ⟨r, hr, y, hy, rfl⟩

theorem inOv_ind {P : Z.Dv v → Prop} (hx : Z.InOv v m x)
    (gen : ∀ r : Kv v, VDeep v m r → ∀ y ∈ Z.O, P (r • Z.loc v y)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (neg : ∀ x, P x → P (-x)) : P x :=
  AddSubgroup.closure_induction (fun _ ⟨r, hr, y, hy, e⟩ => e ▸ gen r hr y hy) zero
    (fun x y _ _ => add x y) (fun x _ => neg x) hx

theorem inOv_zero : Z.InOv v m 0 := zero_mem _
theorem inOv_add (hx : Z.InOv v m x) (hy : Z.InOv v m y) : Z.InOv v m (x + y) := add_mem hx hy
theorem inOv_neg (hx : Z.InOv v m x) : Z.InOv v m (-x) := neg_mem hx
theorem inOv_sub (hx : Z.InOv v m x) (hy : Z.InOv v m y) : Z.InOv v m (x - y) := sub_mem hx hy
theorem inOv_sum {ι : Type*} {s : Finset ι} {f : ι → Z.Dv v} (h : ∀ i ∈ s, Z.InOv v m (f i)) :
    Z.InOv v m (∑ i ∈ s, f i) := sum_mem h

theorem inOv_mono (h : m ≤ m') (hx : Z.InOv v m' x) : Z.InOv v m x :=
  inOv_ind (P := Z.InOv v m) hx (fun _ hr _ hy => inOv_gen (hr.trans (WithZero.exp_le_exp.2 (by omega))) hy)
    inOv_zero (fun _ _ => inOv_add) (fun _ => inOv_neg)

theorem inOv_smul {r : Kv v} (hr : VDeep v m' r) (hx : Z.InOv v m x) :
    Z.InOv v (m' + m) (r • x) :=
  inOv_ind (P := fun x => Z.InOv v (m' + m) (r • x)) hx (fun s hs _ hy => by
      rw [smul_smul]; refine inOv_gen ?_ hy
      rw [vdeep_iff, map_mul, Nat.cast_add, neg_add, WithZero.exp_add]
      exact mul_le_mul' hr hs)
    (by rw [smul_zero]; exact inOv_zero) (fun _ _ => by rw [smul_add]; exact inOv_add)
    (fun _ => by rw [smul_neg]; exact inOv_neg)

theorem inOv_mul (hx : Z.InOv v m x) (hy : Z.InOv v m' y) : Z.InOv v (m + m') (x * y) :=
  inOv_ind (P := fun x => Z.InOv v (m + m') (x * y)) hx (fun r hr a ha =>
    inOv_ind (P := fun y => Z.InOv v (m + m') ((r • Z.loc v a) * y)) hy (fun s hs b hb => by
      rw [smul_mul_smul_comm, ← map_mul]; refine inOv_gen ?_ (Z.maxO.1.mul_mem _ ha _ hb)
      rw [vdeep_iff, map_mul, Nat.cast_add, neg_add, WithZero.exp_add]
      exact mul_le_mul' hr hs)
    (by rw [mul_zero]; exact inOv_zero) (fun _ _ => by rw [mul_add]; exact inOv_add)
    (fun _ => by rw [mul_neg]; exact inOv_neg))
    (by rw [zero_mul]; exact inOv_zero) (fun _ _ => by rw [add_mul]; exact inOv_add)
    (fun _ => by rw [neg_mul]; exact inOv_neg)

theorem inOv_one : Z.InOv v 0 1 := by
  simpa using inOv_gen (v := v) (m := 0) (r := 1) (by simp [VDeep]) Z.maxO.1.one_mem

theorem inK_one : Z.InK v m 1 := by
  change Z.InOv v m ((1 : Z.Dv v) - 1); rw [sub_self]; exact inOv_zero

theorem lval_mul (g h : Z.Gv v) : Z.lval (g * h) = Z.lval g * Z.lval h := rfl
theorem lval_inv_mul (g : Z.Gv v) : Z.lval g⁻¹ * Z.lval g = 1 := by
  rw [← lval_mul, inv_mul_cancel]; rfl
theorem lval_mul_inv (g : Z.Gv v) : Z.lval g * Z.lval g⁻¹ = 1 := by
  rw [← lval_mul, mul_inv_cancel]; rfl

theorem inOv_lval {g : Z.Gv v} (hg : Z.InK v m g) : Z.InOv v 0 (Z.lval g) := by
  simpa using inOv_add (inOv_mono (Nat.zero_le m) hg) inOv_one

variable (hO : OrderApi Z)
include hO

theorem inK_mul {g h : Z.Gv v} (hg : Z.InK v m g) (hh : Z.InK v m h) : Z.InK v m (g * h) := by
  obtain ⟨H, hH, -⟩ := hO.subgroup v m; exact (hH _).1 (mul_mem ((hH _).2 hg) ((hH _).2 hh))
theorem inK_inv {g : Z.Gv v} (hg : Z.InK v m g) : Z.InK v m g⁻¹ := by
  obtain ⟨H, hH, -⟩ := hO.subgroup v m; exact (hH _).1 (inv_mem ((hH _).2 hg))
theorem inK_pow {g : Z.Gv v} (hg : Z.InK v m g) (j : ℕ) : Z.InK v m (g ^ j) := by
  obtain ⟨H, hH, -⟩ := hO.subgroup v m; exact (hH _).1 (pow_mem ((hH _).2 hg) j)

theorem inK_of_sub {g h : Z.Gv v} (hg : Z.InK v 0 g) (H : Z.InOv v m (Z.lval h - Z.lval g)) :
    Z.InK v m (g⁻¹ * h) := by
  change Z.InOv v m (Z.lval g⁻¹ * Z.lval h - 1)
  rw [← lval_inv_mul g, ← mul_sub]
  simpa using inOv_mul (inOv_lval (inK_inv hO hg)) H

omit hO in
theorem sub_of_inK {g h : Z.Gv v} (hg : Z.InK v 0 g) (H : Z.InK v m (g⁻¹ * h)) :
    Z.InOv v m (Z.lval h - Z.lval g) := by
  have := inOv_mul (inOv_lval hg) H
  rwa [mul_sub, ← lval_mul, mul_inv_cancel_left, mul_one, zero_add] at this

theorem inK_of_inK {g h : Z.Gv v} (hg : Z.InK v 0 g) (H : Z.InK v m (g⁻¹ * h)) : Z.InK v 0 h := by
  simpa using inK_mul hO hg (hO.anti v 0 m _ (Nat.zero_le _) H)

theorem inK_pow_congr {g h : Z.Gv v} (hg : Z.InK v 0 g) (H : Z.InK v m (g⁻¹ * h)) (j : ℕ) :
    Z.InK v m ((g ^ j)⁻¹ * h ^ j) := by
  obtain ⟨H', hH', hc⟩ := hO.subgroup v m
  induction j with
  | zero => simpa using inK_one
  | succ j ih =>
    have := hc _ _ (inK_inv hO hg) ((hH' _).2 ih)
    rw [inv_inv] at this
    convert inK_mul hO ((hH' _).1 this) H using 1
    rw [pow_succ, pow_succ]; group

end Local

/-! ### Global elements -/

section Global

variable {Z : Setup} {v : (ZPl Z)} {m m' : ℕ} {x y : Z.D}

/-- `x ∈ ϖ_v^m O_v`. -/
abbrev Nr (v : (ZPl Z)) (m : ℕ) (x : Z.D) : Prop := Z.InOv v m (Z.loc v x)

theorem loc_smul (a : ℚ) (x : Z.D) : Z.loc v (a • x) = algebraMap ℚ (Kv v) a • Z.loc v x := by
  rw [map_smul, algebraMap_smul]

theorem Nr.of_mem (hx : x ∈ Z.O) : Nr v 0 x := by
  simpa using inOv_gen (v := v) (m := 0) (r := 1) (by simp [VDeep]) hx
theorem Nr.add (hx : Nr v m x) (hy : Nr v m y) : Nr v m (x + y) := by
  unfold Nr; rw [map_add]; exact inOv_add hx hy
theorem Nr.sub (hx : Nr v m x) (hy : Nr v m y) : Nr v m (x - y) := by
  unfold Nr; rw [map_sub]; exact inOv_sub hx hy
theorem Nr.neg (hx : Nr v m x) : Nr v m (-x) := by unfold Nr; rw [map_neg]; exact inOv_neg hx
theorem Nr.zero : Nr v m 0 := by unfold Nr; rw [map_zero]; exact inOv_zero
theorem Nr.one : Nr v 0 1 := Nr.of_mem Z.maxO.1.one_mem
theorem Nr.mono (h : m ≤ m') (hx : Nr v m' x) : Nr v m x := inOv_mono h hx
theorem Nr.mul (hx : Nr v m x) (hy : Nr v m' y) : Nr v (m + m') (x * y) := by
  unfold Nr; rw [map_mul]; exact inOv_mul hx hy
theorem Nr.mul_l (hx : Nr v m x) (hy : Nr v 0 y) : Nr v m (y * x) := by simpa using hy.mul hx
theorem Nr.mul_r (hx : Nr v m x) (hy : Nr v 0 y) : Nr v m (x * y) := Nr.mul (m' := 0) hx hy
theorem Nr.smul {a : ℚ} (ha : Dp v m' a) (hx : Nr v m x) : Nr v (m' + m) (a • x) := by
  unfold Nr; rw [loc_smul]; exact inOv_smul (vdeep_k.2 ha) hx
theorem Nr.smul' {a : ℚ} (ha : Dp v m a) (hx : Nr v 0 x) : Nr v m (a • x) := Nr.smul (m := 0) ha hx
theorem Nr.smul_int {a : ℚ} (ha : v.valuation ℚ a ≤ 1) (hx : Nr v m x) : Nr v m (a • x) := by
  simpa using hx.smul (dp_zero_iff.2 ha)
theorem Nr.sum {ι : Type*} {s : Finset ι} {f : ι → Z.D} (h : ∀ i ∈ s, Nr v m (f i)) :
    Nr v m (∑ i ∈ s, f i) := by unfold Nr; rw [map_sum]; exact inOv_sum h
theorem Nr.pow (hx : Nr v 0 x) (j : ℕ) : Nr v 0 (x ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact Nr.one
  | succ j ih => rw [pow_succ]; exact ih.mul_r hx
theorem Nr.alg {a : ℚ} (ha : Dp v m a) : Nr v m (algebraMap ℚ Z.D a) := by
  rw [Algebra.algebraMap_eq_smul_one]; exact Nr.one.smul' ha

theorem Nr.of_smul {a : ℕ} (ha : a ≠ 0) (h : Nr v (m + ordN v a) ((a : ℚ) • x)) : Nr v m x := by
  have h0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 ha
  have : Z.loc v x = algebraMap ℚ (Kv v) (a : ℚ)⁻¹ • Z.loc v ((a : ℚ) • x) := by
    rw [← loc_smul, smul_smul, inv_mul_cancel₀ h0, one_smul]
  unfold Nr; rw [this]
  refine inOv_ind (P := fun y => Z.InOv v m (algebraMap ℚ (Kv v) (a : ℚ)⁻¹ • y)) h
    (fun s hs b hb => ?_) (by rw [smul_zero]; exact inOv_zero)
    (fun _ _ => by rw [smul_add]; exact inOv_add) (fun _ => by rw [smul_neg]; exact inOv_neg)
  rw [smul_smul]; refine inOv_gen ?_ hb
  rw [vdeep_iff, map_mul, valued_k, map_inv₀, vl_nat v ha,
    inv_mul_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), ← WithZero.exp_add]
  exact hs.trans (WithZero.exp_le_exp.2 (by omega))

theorem Nr.pow_sub_pow (h : Nr v m (y - x)) (hx : Nr v 0 x) (j : ℕ) : Nr v m (y ^ j - x ^ j) := by
  have hy : Nr v 0 y := by simpa using (h.mono (Nat.zero_le _)).add hx
  induction j with
  | zero => simpa using Nr.zero
  | succ j ih =>
    rw [show y ^ (j + 1) - x ^ (j + 1) = (y ^ j - x ^ j) * y + x ^ j * (y - x) by
      rw [pow_succ, pow_succ, sub_mul, mul_sub]; abel]
    exact (ih.mul_r hy).add (h.mul_l (hx.pow j))

theorem Nr.pow_sub_one (h : Nr v m (x - 1)) (j : ℕ) : Nr v m (x ^ j - 1) := by
  simpa using Nr.pow_sub_pow h Nr.one j

theorem Nr.mul_sub_one (hx : Nr v m (x - 1)) (hy : Nr v m (y - 1)) : Nr v m (x * y - 1) := by
  have hy0 : Nr v 0 y := by simpa using (hy.mono (Nat.zero_le _)).add Nr.one
  rw [show x * y - 1 = (x - 1) * y + (y - 1) by rw [sub_mul, one_mul]; abel]
  exact (hx.mul_r hy0).add hy

theorem int_smul_mem (a : 𝓞 ℚ) (hx : x ∈ Z.O) : (a : ℚ) • x ∈ Z.O := by
  exact KernelCore.Ord.int_smul_mem a hx

theorem nat_smul_mem (a : ℕ) (hx : x ∈ Z.O) : (a : ℚ) • x ∈ Z.O := by
  simpa using int_smul_mem (a : 𝓞 ℚ) hx

/-- Clearing denominators in `D`. -/
theorem exists_den (x : Z.D) : ∃ d : ℕ, d ≠ 0 ∧ (d : ℚ) • x ∈ Z.O := by
  have hx : x ∈ Submodule.span ℚ (Z.O : Set Z.D) := Z.maxO.1.span ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hx⟩ := hx; obtain ⟨b, hb, hy⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_add, Nat.cast_mul]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact nat_smul_mem b hx
    · rw [mul_smul]; exact nat_smul_mem a hy
  | smul c x _ hx =>
    obtain ⟨a, ha, hx⟩ := hx; obtain ⟨b, hb, e, he⟩ := exists_nat_den c
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_smul, Nat.cast_mul, mul_assoc, he, mul_comm, mul_smul]
    exact int_smul_mem e hx

theorem exists_den_fintype' {ι : Type*} [Fintype ι] (f : ι → Z.D) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ i, (d : ℚ) • f i ∈ Z.O := by
  choose d hd h using fun i => exists_den (f i)
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.2 fun i _ => hd i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [hc, Nat.cast_mul, mul_comm, mul_smul]; exact nat_smul_mem c (h i)

/-- Multiplication by a fixed element loses bounded depth. -/
theorem exists_loss (v : (ZPl Z)) (x : Z.D) : ∃ c : ℕ, ∀ m y, Nr v (m + c) y →
    Nr v m (x * y) ∧ Nr v m (y * x) := by
  obtain ⟨d, hd, hx⟩ := exists_den x
  refine ⟨ordN v d, fun m y hy => ⟨Nr.of_smul hd ?_, Nr.of_smul hd ?_⟩⟩
  · rw [← smul_mul_assoc]; exact hy.mul_l (Nr.of_mem hx)
  · rw [← mul_smul_comm]; exact hy.mul_r (Nr.of_mem hx)

theorem exists_loss_smul (v : (ZPl Z)) (a : ℚ) : ∃ c : ℕ, ∀ m y, Nr v (m + c) y →
    Nr v m (a • y) := by
  obtain ⟨d, hd, e, he⟩ := exists_nat_den a
  refine ⟨ordN v d, fun m y hy => Nr.of_smul hd ?_⟩
  rw [smul_smul, he]; exact hy.smul_int (vl_int_le v e)

/-- Continuity of polynomial evaluation at an integral point. -/
theorem exists_aeval_near (v : (ZPl Z)) (P : ℚ[X]) (hx : Nr v 0 x) (m : ℕ) :
    ∃ m', ∀ y, Nr v m' (y - x) → Nr v m (aeval y P - aeval x P) := by
  choose c hc using fun i => exists_loss_smul v (P.coeff i)
  refine ⟨m + P.support.sup c, fun y hy => ?_⟩
  rw [aeval_def, aeval_def, eval₂_eq_sum, eval₂_eq_sum, Polynomial.sum, Polynomial.sum,
    ← Finset.sum_sub_distrib]
  refine Nr.sum fun i hi => ?_
  rw [← Algebra.smul_def, ← Algebra.smul_def, ← smul_sub]
  exact hc i m _ ((hy.mono (Nat.add_le_add_left (Finset.le_sup (f := c) hi) m)).pow_sub_pow hx i)

end Global

end LatticeDecay.Dn
end
end
