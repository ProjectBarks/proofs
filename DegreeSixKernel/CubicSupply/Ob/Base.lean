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
public import DegreeSixKernel.KernelCore.Ob.Api
public import DegreeSixKernel.CubicSupply.Sup.Good
public import DegreeSixKernel.CubicSupply.Ob.Req
public import DegreeSixKernel.CubicSupply.Ob.Idl
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Depth calculus, units and the centralizer -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {v : Place}

/-! ## Depth of rationals -/

theorem gq_zero (n : ℤ) : GQ v n 0 := by unfold GQ; simpa using vdeep_null (v := v) n
theorem gq_add {n : ℤ} {x y : ℚ} (hx : GQ v n x) (hy : GQ v n y) : GQ v n (x + y) := by
  unfold GQ; rw [Rat.cast_add]; exact vd_add hx hy
theorem gq_sub {n : ℤ} {x y : ℚ} (hx : GQ v n x) (hy : GQ v n y) : GQ v n (x - y) := by
  unfold GQ; rw [Rat.cast_sub]; exact vd_sub hx hy
theorem gq_neg {n : ℤ} {x : ℚ} (hx : GQ v n x) : GQ v n (-x) := by
  unfold GQ; rw [Rat.cast_neg]; exact vd_neg hx
theorem gq_mul {m n : ℤ} {x y : ℚ} (hx : GQ v m x) (hy : GQ v n y) : GQ v (m + n) (x * y) := by
  unfold GQ; rw [Rat.cast_mul]; exact vd_mul hx hy
theorem gq_mul0 {x y : ℚ} (hx : GQ v 0 x) (hy : GQ v 0 y) : GQ v 0 (x * y) := gq_mul hx hy
theorem gq_mono {m n : ℤ} {x : ℚ} (hx : GQ v n x) (h : m ≤ n) : GQ v m x := vd_mono hx h
theorem gq_one : GQ v 0 1 := by unfold GQ; simpa using vdeep_one (v := v)
theorem gq_sum {ι : Type} (s : Finset ι) {n : ℤ} {f : ι → ℚ} (h : ∀ i ∈ s, GQ v n (f i)) :
    GQ v n (∑ i ∈ s, f i) := by
  unfold GQ; rw [Rat.cast_sum]; exact vdeep_sum s h

theorem gq_iff_kv {n : ℤ} {x : ℚ} : GQ v n x ↔ VDeep v n (kv v x) := by rw [GQ, kv_eq]

theorem gq_inv_nat {n : ℕ} (hn : ¬ v.prime ∣ n) : GQ v 0 (n : ℚ)⁻¹ := by
  unfold GQ; rw [Rat.cast_inv, Rat.cast_natCast]
  exact vdeep_inv (valued_natCast_of_not_dvd hn)

theorem gq_of_mul_nat {n : ℕ} (hn : ¬ v.prime ∣ n) {x : ℚ} (h : GQ v 0 (n * x)) : GQ v 0 x := by
  have h0 : (n : ℚ) ≠ 0 := by rintro h; rw [Nat.cast_eq_zero.1 h] at hn; exact hn (dvd_zero _)
  have := gq_mul0 (gq_inv_nat hn) h
  rwa [inv_mul_cancel_left₀ h0] at this

theorem gq_int_iff (z : ℤ) (n : ℕ) : GQ v n z ↔ (v.prime : ℤ) ^ n ∣ z := by
  unfold GQ; rw [Rat.cast_intCast]; exact vdeep_intCast_iff z n

theorem gq_nat_iff (m n : ℕ) : GQ v n m ↔ v.prime ^ n ∣ m := by
  unfold GQ; rw [Rat.cast_natCast]; exact vdeep_natCast_iff m n

theorem exists_den {q : ℚ} (h : GQ v 0 q) : ∃ n : ℕ, ¬ v.prime ∣ n ∧ ∃ z : ℤ, (z : ℚ) = n * q := by
  refine ⟨q.den, fun hd => ?_, q.num, by rw [mul_comm, Rat.mul_den_eq_num]⟩
  have h1 : GQ v 1 ((q.den : ℚ) * q) := by
    have := gq_mul ((gq_nat_iff q.den 1).2 (by rwa [pow_one])) h
    simpa using this
  rw [mul_comm, Rat.mul_den_eq_num] at h1
  have h2 : (v.prime : ℤ) ∣ q.num := by simpa using (gq_int_iff _ 1).1 (by simpa using h1)
  exact (prime_prime v).one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced (Int.natCast_dvd.1 h2) hd)

/-! ## Depth in `D` -/

theorem gd_congr {m n : ℤ} {x : Z.D} (hx : GD v m x) (h : m = n) : GD v n x := h ▸ hx

theorem gd_one : GD v 0 (1 : Z.D) := at_one
theorem gd_mul0 {x y : Z.D} (hx : GD v 0 x) (hy : GD v 0 y) : GD v 0 (x * y) := At.mul hx hy
theorem gd_smul0 {q : ℚ} {x : Z.D} (hq : GQ v 0 q) (hx : GD v 0 x) : GD v 0 (q • x) :=
  gd_congr (GD.smul hq hx) (add_zero 0)
theorem gd_nrd {x : Z.D} (hx : GD v 0 x) : GQ v 0 (nrdQ x) := gq_iff_kv.2 (At.nrd hx)
theorem gd_pow {x : Z.D} (hx : GD v 0 x) (n : ℕ) : GD v 0 (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact gd_one
  | succ n ih => rw [pow_succ]; exact gd_mul0 ih hx
theorem gd_intCast (z : ℤ) : GD v 0 (z : Z.D) := by
  have := (gd_one (Z := Z) (v := v)).int z
  rwa [Int.cast_smul_eq_zsmul, zsmul_one] at this
theorem gd_natCast (z : ℕ) : GD v 0 (z : Z.D) := by simpa using gd_intCast (Z := Z) (v := v) z

theorem gd_of_smul_nat {n : ℕ} (hn : ¬ v.prime ∣ n) {x : Z.D} (h : GD v 0 ((n : ℚ) • x)) :
    GD v 0 x := by
  have h0 : (n : ℚ) ≠ 0 := by rintro h; rw [Nat.cast_eq_zero.1 h] at hn; exact hn (dvd_zero _)
  have := gd_smul0 (gq_inv_nat hn) h
  rwa [inv_smul_smul₀ h0] at this

theorem p_ne (v : Place) : (v.prime : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (prime_prime v).ne_zero

theorem gd_shift {k : ℕ} {x : Z.D} : GD v 0 ((v.prime : ℚ) ^ k • x) ↔ GD v (-k) x := by
  have := gd_pow_smul (v := v) (m := k) (n := -k) (x := x)
  rwa [add_neg_cancel] at this

theorem exists_gd (x : Z.D) : ∃ k : ℕ, GD v (-k) x := exists_dp _

theorem exists_gd_all {ι : Type} [Finite ι] (f : ι → Z.D) : ∃ k : ℕ, ∀ i, GD v (-k) (f i) :=
  exists_dp_all _

theorem gd_nrd_bd {k : ℕ} {x : Z.D} (hx : GD v (-k) x) :
    GQ v (-((6 * k : ℕ) : ℤ)) (nrdQ x) := by
  have := gd_nrd (gd_shift.2 hx)
  rw [nrdQ_smul, Z.six, ← pow_mul, mul_comm k] at this
  rw [gq_iff_kv, kv_eq] at this ⊢
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] at this
  have h := vdeep_zpow_mul (v := v) (m := ((6 * k : ℕ) : ℤ)) (n := -((6 * k : ℕ) : ℤ))
    (x := (nrdQ x : Kv v))
  rw [add_neg_cancel, zpow_natCast] at h
  exact h.1 this

/-- `x` is a unit of `O_v`. -/
def Uv (v : Place) (x : Z.D) : Prop := x ≠ 0 ∧ GD v 0 x ∧ GD v 0 x⁻¹

theorem uv_one : Uv v (1 : Z.D) := ⟨one_ne_zero, gd_one, by rw [inv_one]; exact gd_one⟩
theorem Uv.mul {x y : Z.D} (hx : Uv v x) (hy : Uv v y) : Uv v (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, gd_mul0 hx.2.1 hy.2.1, by
    rw [mul_inv_rev]; exact gd_mul0 hy.2.2 hx.2.2⟩
theorem Uv.inv {x : Z.D} (hx : Uv v x) : Uv v x⁻¹ :=
  ⟨inv_ne_zero hx.1, hx.2.2, by rw [inv_inv]; exact hx.2.1⟩
theorem Uv.nrd {x : Z.D} (hx : Uv v x) : GQ v 0 (nrdQ x)⁻¹ := by
  rw [← nrdQ_inv]; exact gd_nrd hx.2.2

theorem uv_of {x : Z.D} (h0 : x ≠ 0) (hx : GD v 0 x) (h : GQ v 0 (nrdQ x)⁻¹) : Uv v x :=
  ⟨h0, hx, by rw [inv_eq_adj h0]; exact gd_smul0 h (At.adj' hx)⟩

theorem finite_not_gd (x : Z.D) : {v : Place | ¬ GD v 0 x}.Finite := finite_not_dp x

theorem finite_not_uv {x : Z.D} (hx : x ≠ 0) : {v : Place | ¬ Uv v x}.Finite :=
  ((finite_not_gd x).union (finite_not_gd x⁻¹)).subset fun v hv => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hv ⟨hx, h⟩

theorem nrd_ne {x : Z.D} (hx : x ≠ 0) : nrdQ x ≠ 0 := nrdQ_eq_zero.not.2 hx

/-! ## The centralizer -/

variable {I : Invol Z}

theorem unc_one : UnC I 1 := ⟨Commute.one_left _, one_ne_zero⟩
theorem unc_mul {x y : Z.D} (hx : UnC I x) (hy : UnC I y) : UnC I (x * y) :=
  ⟨hx.1.mul_left hy.1, mul_ne_zero hx.2 hy.2⟩
theorem unc_inv {x : Z.D} (hx : UnC I x) : UnC I x⁻¹ := ⟨hx.1.inv_left₀, inv_ne_zero hx.2⟩
theorem unc_pow {x : Z.D} (hx : UnC I x) (n : ℕ) : UnC I (x ^ n) :=
  ⟨hx.1.pow_left n, pow_ne_zero n hx.2⟩

theorem s_sq : I.s * I.s = (I.r : ℚ) • (1 : Z.D) := by
  rw [I.sq, Int.cast_smul_eq_zsmul, zsmul_one]
theorem r_ne' : (I.r : ℚ) ≠ 0 := Int.cast_ne_zero.2 I.neg.ne
theorem s_inv : I.s⁻¹ = (I.r : ℚ)⁻¹ • I.s :=
  inv_eq_of_mul_eq_one_right (by rw [mul_smul_comm, s_sq, inv_smul_smul₀ r_ne'])

theorem s_mul_assoc' (x : Z.D) : I.s * (I.s * x) = (I.r : ℚ) • x := by
  rw [← mul_assoc, s_sq, smul_mul_assoc, one_mul]

theorem not_dvd_r {n : ℤ} (h : ¬ (v.prime : ℤ) ∣ n) : ¬ v.prime ∣ n.natAbs :=
  fun h' => h (Int.natCast_dvd.2 h')

theorem uv_s (h : ¬ (v.prime : ℤ) ∣ I.r) : Uv v I.s := by
  refine ⟨s_ne I, gd_of_mem I.mem, gd_of_smul_nat (not_dvd_r h) ?_⟩
  have : (I.r.natAbs : ℚ) = -I.r := by
    rw [Nat.cast_natAbs, abs_of_neg I.neg, Int.cast_neg]
  rw [this, s_inv, smul_smul, neg_mul, mul_inv_cancel₀ r_ne', neg_smul, one_smul]
  exact (gd_of_mem I.mem).neg

/-- Conjugation by `c`. -/
def cjD {c : Z.D} (hc : c ≠ 0) : Z.D →ₐ[ℚ] Z.D where
  toFun z := c * z * c⁻¹
  map_one' := by rw [mul_one, mul_inv_cancel₀ hc]
  map_mul' a b := by
    rw [show c * a * c⁻¹ * (c * b * c⁻¹) = c * a * (c⁻¹ * c) * b * c⁻¹ by simp only [mul_assoc],
      inv_mul_cancel₀ hc, mul_one]
    simp only [mul_assoc]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' a b := by rw [mul_add, add_mul]
  commutes' q := by rw [← Algebra.commutes, mul_assoc, mul_inv_cancel₀ hc, mul_one]

theorem cjD_apply {c : Z.D} (hc : c ≠ 0) (z : Z.D) : cjD hc z = c * z * c⁻¹ := rfl

/-! ## Embedded number fields -/

variable {L : Type} [Field L] [NumberField L]

theorem nrd_emb' (h3 : finrank ℚ L = 3) (ψ : L →ₐ[ℚ] Z.D) (z : L) :
    nrdQ (ψ z) = Algebra.norm ℚ z ^ 2 := by
  have hm : (Algebra.lmul ℚ L z).charpoly.Monic := LinearMap.charpoly_monic _
  have : chr (ψ z) = (Algebra.lmul ℚ L z).charpoly ^ 2 :=
    chr_eq_of_nrd (hm.pow 2) fun t => by
      rw [eval_pow, eval_charpoly_lmul, ← AlgHom.commutes ψ, ← map_sub ψ, Z.six, nrd_emb h3,
        Algebra.norm_apply]
  change (-1) ^ Z.n * (chr (ψ z)).coeff 0 = _
  rw [this, Z.six, Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, h3, sq,
    mul_coeff_zero]
  ring

theorem emb_ne (ψ : L →ₐ[ℚ] Z.D) {z : L} (hz : z ≠ 0) : ψ z ≠ 0 :=
  (map_ne_zero ψ).2 hz

theorem exists_den_conj {c : Z.D} (hc : c ≠ 0) (ψ : L →ₐ[ℚ] Z.D) {z : L}
    (h : GD v 0 (c * ψ z * c⁻¹)) : ∃ n : ℕ, ¬ v.prime ∣ n ∧ IsIntegral ℤ ((n : L) * z) := by
  obtain ⟨s, hs, hm⟩ := dp_loc_iff.1 h
  obtain ⟨m, rfl⟩ := exists_int_eq s
  have hm' : ¬ v.prime ∣ m.natAbs := fun hd => hs (by
    rw [asIdeal_eq, Ideal.mem_span_singleton]
    have := map_dvd (Int.castRingHom (𝓞 ℚ)) (Int.natCast_dvd.2 hd)
    simpa using this)
  refine ⟨m.natAbs, hm', ?_⟩
  have hi := isIntegral_of_mem Z.maxO.1 hm
  have e : (((m : 𝓞 ℚ) : ℚ)) • (c * ψ z * c⁻¹) = cjD hc (ψ ((m : L) * z)) := by
    rw [map_mul, map_mul, map_intCast, map_intCast, ← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℚ]
    rw [cjD_apply]; simp
  rw [e] at hi
  have hi := (isIntegral_algHom_iff (ψ.toRingHom.toIntAlgHom) ψ.toRingHom.injective).1
    ((isIntegral_algHom_iff ((cjD hc).toRingHom.toIntAlgHom) (cjD hc).toRingHom.injective).1 hi)
  rcases Int.natAbs_eq m with e | e
  · rwa [← Int.cast_natCast, ← e]
  · rw [e, Int.cast_neg, neg_mul] at hi
    simpa using hi.neg

theorem gd_of_li {c : Z.D} (ψ : L →ₐ[ℚ] Z.D) (h : ∀ y : 𝓞 L, GD v 0 (c * ψ y * c⁻¹)) {z : L}
    (hz : LI v.prime z) : GD v 0 (c * ψ z * c⁻¹) := by
  obtain ⟨n, hn, hi⟩ := hz
  refine gd_of_smul_nat hn ?_
  have := h ⟨_, hi⟩
  change GD v 0 (c * ψ ((n : L) * z) * c⁻¹) at this
  rwa [map_mul, map_natCast, ← nsmul_eq_mul, mul_smul_comm, smul_mul_assoc,
    ← Nat.cast_smul_eq_nsmul ℚ] at this

end

end CubicSupply.Ob
end
