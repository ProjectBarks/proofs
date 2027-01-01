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

public import TernaryKernel.Orbits.Alg
public import TernaryKernel.Quaternion.Algebra.Place

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # Local integrality in `D` and the integral matrix model -/

variable {v : Place} {δ b₁ b₂ : ℕ}

/-! ## Integrality -/

/-- `x ∈ ℤ_v`. -/
def I0 (x : Kv v) : Prop := VDeep v 0 x

theorem I0.add {x y : Kv v} (hx : I0 x) (hy : I0 y) : I0 (x + y) := VDeep.add hx hy
theorem I0.sub {x y : Kv v} (hx : I0 x) (hy : I0 y) : I0 (x - y) := VDeep.sub hx hy
theorem I0.neg {x : Kv v} (hx : I0 x) : I0 (-x) := VDeep.neg hx
theorem I0.mul {x y : Kv v} (hx : I0 x) (hy : I0 y) : I0 (x * y) := VDeep.mul' hx hy
theorem I0.pow {x : Kv v} (hx : I0 x) (n : ℕ) : I0 (x ^ n) := VDeep.pow hx n
theorem i0_nat (n : ℕ) : I0 (n : Kv v) := vdeep_natCast n
theorem i0_int (n : ℤ) : I0 (n : Kv v) := vdeep_intCast n
theorem i0_one : I0 (1 : Kv v) := vdeep_one
theorem i0_zero : I0 (0 : Kv v) := vdeep_zero 0
theorem i0_two : I0 (2 : Kv v) := vdeep_ofNat 2

/-- `x` is a unit of `ℤ_v`. -/
def U0 (x : Kv v) : Prop := Valued.v x = 1

theorem U0.i0 {x : Kv v} (h : U0 x) : I0 x := vdeep_of_valued_one h
theorem U0.inv {x : Kv v} (h : U0 x) : U0 x⁻¹ := by rw [U0, map_inv₀, h, inv_one]
theorem U0.mul {x y : Kv v} (hx : U0 x) (hy : U0 y) : U0 (x * y) := by rw [U0, map_mul, hx, hy, one_mul]
theorem U0.div {x y : Kv v} (hx : U0 x) (hy : U0 y) : U0 (x / y) := by rw [U0, map_div₀, hx, hy, div_one]
theorem U0.neg {x : Kv v} (h : U0 x) : U0 (-x) := by rw [U0, Valuation.map_neg, h]
theorem U0.pow {x : Kv v} (h : U0 x) (n : ℕ) : U0 (x ^ n) := by rw [U0, map_pow, h, one_pow]
theorem U0.ne {x : Kv v} (h : U0 x) : x ≠ 0 := by rintro rfl; simp [U0] at h
theorem u0_nat {n : ℕ} (h : ¬ v.prime ∣ n) : U0 (n : Kv v) := valued_natCast_of_not_dvd h
theorem u0_one : U0 (1 : Kv v) := map_one _
theorem I0.div {x y : Kv v} (hx : I0 x) (hy : U0 y) : I0 (x / y) := (vdeep_div_unit hy).2 hx
theorem U0.not_deep {x : Kv v} (h : U0 x) : ¬ VDeep v 1 x := not_vdeep_one h

theorem u0_of_not_deep {x : Kv v} (h0 : I0 x) (h1 : ¬ VDeep v 1 x) : U0 x := valued_eq_one h0 h1

theorem u0_of_near {x y : Kv v} (hx : U0 x) (h : VDeep v 1 (y - x)) : U0 y := by
  refine u0_of_not_deep (by simpa using I0.add (VDeep.mono h zero_le_one) hx.i0) fun h' => ?_
  exact hx.not_deep (by simpa using VDeep.sub h' h)

theorem u0_of_sq {x : Kv v} (h : U0 (x * x)) : U0 x := by
  rw [U0, map_mul] at h
  rcases lt_trichotomy (Valued.v x) 1 with hl | hl | hl
  · exact absurd h (mul_lt_one_of_lt_of_le hl hl.le).ne
  · exact hl
  · exact absurd h (one_lt_mul_of_lt_of_le hl hl.le).ne'

theorem qdp_sc {r : Kv v} (h : I0 r) : QDp 0 (sc r : QA (Kv v) δ) := ⟨h, vdeep_zero _⟩

theorem QDp.nq {x : QA (Kv v) δ} (h : QDp 0 x) : I0 (nq x) :=
  I0.add (I0.pow h.1 2) (I0.mul (i0_nat _) (I0.pow h.2 2))

theorem QDp.pow {x : QA (Kv v) δ} (h : QDp 0 x) (n : ℕ) : QDp 0 (x ^ n) := (Ov v δ).pow_mem h n

theorem qdp_two : QDp 0 (2 : QA (Kv v) δ) := ⟨i0_two, vdeep_zero _⟩

/-- `z ∈ O_v`. -/
def DI (z : DQ (Kv v) δ b₁ b₂) : Prop := QDp 0 (kx z) ∧ QDp 0 (ky z)

theorem di_mkD {x y : QA (Kv v) δ} (hx : QDp 0 x) (hy : QDp 0 y) : DI (mkD x y : DQ (Kv v) δ b₁ b₂) :=
  ⟨hx, hy⟩
theorem di_one : DI (1 : DQ (Kv v) δ b₁ b₂) := ⟨qdp_one, qdp_zero _⟩
theorem di_sc {r : Kv v} (h : I0 r) : DI (mkD (sc r) 0 : DQ (Kv v) δ b₁ b₂) := ⟨qdp_sc h, qdp_zero _⟩
theorem di_jj : DI (jj : DQ (Kv v) δ b₁ b₂) := ⟨qdp_zero _, qdp_one⟩

theorem DI.mul {z w : DQ (Kv v) δ b₁ b₂} (hz : DI z) (hw : DI w) : DI (z * w) := by
  refine ⟨?_, ?_⟩
  · rw [kx_mul]
    exact (hz.1.mul' hw.1).sub (((qdp_natCast _).mul' (qdp_natCast _)).mul' (hz.2.mul' hw.2.cj))
  · rw [ky_mul]; exact (hz.1.mul' hw.2).add (hz.2.mul' hw.1.cj)

theorem DI.star {z : DQ (Kv v) δ b₁ b₂} (hz : DI z) : DI (star z) := by
  rw [DI, kx_star, ky_star]; exact ⟨hz.1.cj, hz.2.neg⟩
theorem DI.add {z w : DQ (Kv v) δ b₁ b₂} (hz : DI z) (hw : DI w) : DI (z + w) := by
  rw [DI, kx_add, ky_add]; exact ⟨hz.1.add hw.1, hz.2.add hw.2⟩
theorem DI.sub {z w : DQ (Kv v) δ b₁ b₂} (hz : DI z) (hw : DI w) : DI (z - w) := by
  rw [DI, kx_sub, ky_sub]; exact ⟨hz.1.sub hw.1, hz.2.sub hw.2⟩
theorem DI.smul {r : Kv v} {z : DQ (Kv v) δ b₁ b₂} (hr : I0 r) (hz : DI z) : DI (r • z) := by
  rw [DI, kx_smul, ky_smul]; exact ⟨(qdp_sc hr).mul' hz.1, (qdp_sc hr).mul' hz.2⟩
theorem DI.nd {z : DQ (Kv v) δ b₁ b₂} (hz : DI z) : I0 (nd z) :=
  I0.add hz.1.nq (I0.mul (I0.mul (i0_nat _) (i0_nat _)) hz.2.nq)

/-- The embedding `D → D_v`. -/
abbrev dl (v : Place) : DQ ℚ δ b₁ b₂ →+* DQ (Kv v) δ b₁ b₂ := mapD (algebraMap ℚ (Kv v))

/-- The embedding `K → K_v`. -/
abbrev kl (v : Place) : QA ℚ δ →+* QA (Kv v) δ := mapQ (algebraMap ℚ (Kv v))

theorem am_eq (x : ℚ) : algebraMap ℚ (Kv v) x = x := eq_ratCast _ _

theorem finite_not_di (z : DQ ℚ δ b₁ b₂) : {v : Place | ¬ DI (dl v z)}.Finite := by
  refine ((((finite_not_vdeep z.re).union (finite_not_vdeep z.imI)).union
    (finite_not_vdeep z.imJ)).union (finite_not_vdeep z.imK)).subset fun v hv => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  apply hv
  simp only [DI, QDp, kx, ky, dl, mapD, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, am_eq]
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2, h.2⟩

/-! ## Inverses -/

theorem smul_one_D {R : Type} [CommRing R] (r : R) :
    r • (1 : DQ R δ b₁ b₂) = mkD (sc r) 0 := by rw [← mkD_sc_mul, mul_one]

theorem nd_scD {R : Type} [CommRing R] (r : R) : nd (mkD (sc r) 0 : DQ R δ b₁ b₂) = r ^ 2 := by
  simp [nd, nq]

section Inv
variable {F : Type} [Field F]

/-- The inverse in `D`. -/
def dinv (z : DQ F δ b₁ b₂) : DQ F δ b₁ b₂ := (nd z)⁻¹ • star z

theorem mkD_one : (mkD (sc 1) 0 : DQ F δ b₁ b₂) = 1 := rfl

theorem mul_dinv {z : DQ F δ b₁ b₂} (h : nd z ≠ 0) : z * dinv z = 1 := by
  rw [dinv, mul_smul_comm, mul_starD, ← smul_one_D, smul_smul, inv_mul_cancel₀ h,
    one_smul]

theorem dinv_mul {z : DQ F δ b₁ b₂} (h : nd z ≠ 0) : dinv z * z = 1 := by
  rw [dinv, smul_mul_assoc, star_mulD, ← smul_one_D, smul_smul, inv_mul_cancel₀ h,
    one_smul]

@[simp] theorem nd_dinv (z : DQ F δ b₁ b₂) : nd (dinv z) = (nd z)⁻¹ := by
  rw [dinv, nd_smul, nd_star]
  by_cases h : nd z = 0
  · simp [h]
  · field_simp
end Inv

theorem nle_iff_i0 {x : Kv v} : ‖x‖ ≤ 1 ↔ I0 x :=
  Full.Algebra.nle_one_iff.trans vdeep_zero_iff.symm

theorem nd_eq_nrd {R : Type} [CommRing R] (z : DQ R δ b₁ b₂) : nd z = Full.nrd z := by
  simp [nd, nq, kx, ky, Full.nrd]; ring

/-! ## Square roots -/

theorem nlt_of_vdeep {x y : Kv v} {n : ℤ} (hy : Valued.v y = exp (-n)) (hx : VDeep v (n + 1) x) :
    ‖x‖ < ‖y‖ := by
  rw [Full.Algebra.nlt_iff, hy]
  exact lt_of_le_of_lt hx (exp_lt_exp.2 (by omega))

/-- Elements of `1 + 8 ℤ_v` are squares. -/
theorem exists_sqrt8 {c : Kv v} (h : VDeep v 3 (c - 1)) : ∃ s : Kv v, s * s = c := by
  have h4 : (4 : Kv v) = ((4 : ℕ) : Kv v) := by norm_num
  have hle : (4 : ℕ).factorization v.prime ≤ 2 := by
    by_contra hc
    have := ((prime_prime v).pow_dvd_iff_le_factorization (by norm_num)).2 (show 3 ≤ _ from not_le.1 hc)
    have h8 : 2 ^ 3 ≤ v.prime ^ 3 := Nat.pow_le_pow_left (prime_prime v).two_le 3
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨s, hs⟩ := Full.Algebra.exists_sqrt_of_near_one (c := c) (by
    rw [h4]
    exact nlt_of_vdeep (valued_natCast (by norm_num)) (VDeep.mono h (by omega)))
  exact ⟨s, by rw [← sq, hs]⟩

/-- A `1`-unit at an odd place has a square root near `1`. -/
theorem exists_sqrt1 (h2 : U0 (2 : Kv v)) {c : Kv v} (h : VDeep v 1 (c - 1)) :
    ∃ s : Kv v, s * s = c ∧ VDeep v 1 (s - 1) :=
  exists_sqrt (u0_of_near u0_one h).i0 i0_one (by simpa using vdeep_swap.1 h) (by rwa [mul_one])

/-! ## The integral matrix model -/

/-- `2 × 2` matrices. -/
abbrev M2 (F : Type) := Matrix (Fin 2) (Fin 2) F

/-- Integral matrices. -/
def MI (A : M2 (Kv v)) : Prop := ∀ i j, I0 (A i j)

theorem mi_iff {A : M2 (Kv v)} : MI A ↔ I0 (A 0 0) ∧ I0 (A 0 1) ∧ I0 (A 1 0) ∧ I0 (A 1 1) :=
  ⟨fun h => ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩, fun h i j => by
    fin_cases i <;> fin_cases j
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩

theorem exists_split_int {β : ℕ} (h2 : v.prime ≠ 2) (hδ : ¬ v.prime ∣ δ) (hβ : ¬ v.prime ∣ β) :
    ∃ s t : Kv v, I0 s ∧ I0 t ∧ s ^ 2 + δ * t ^ 2 = -(β : Kv v) := by
  have hp := prime_prime v
  have := Fact.mk hp
  have nz : ∀ n : ℕ, ¬ v.prime ∣ n → (n : ZMod v.prime) ≠ 0 := fun n hn h =>
    hn ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have h2' : (2 : ZMod v.prime) ≠ 0 := by
    exact_mod_cast nz 2 fun d => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 d)
  obtain ⟨x, y, hxy⟩ := Full.Algebra.splits_finite h2' (neg_ne_zero.2 (nz δ hδ)) (-(β : ZMod v.prime))
  have hd : VDeep v 1 (((x.val ^ 2 + δ * y.val ^ 2 + β : ℕ)) : Kv v) := by
    have := (vdeep_natCast_iff (v := v) (x.val ^ 2 + δ * y.val ^ 2 + β) 1).2 (by
      rw [pow_one, ← ZMod.natCast_eq_zero_iff]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; linear_combination hxy)
    simpa using this
  push_cast at hd
  have h2u : U0 (2 : Kv v) := valued_two h2
  have hδu : U0 (δ : Kv v) := u0_nat hδ
  have unit : ∀ w : ZMod v.prime, w ≠ 0 → U0 ((w.val : ℕ) : Kv v) := fun w hw => u0_nat fun d =>
    hw (by rw [← ZMod.natCast_zmod_val w, (ZMod.natCast_eq_zero_iff _ _).2 d])
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      rintro rfl; apply nz β hβ; rw [hx] at hxy; linear_combination hxy
    obtain ⟨t, ht, ht'⟩ := exists_sqrt (c := -(β : Kv v) / (δ : Kv v))
      (I0.div (i0_nat β).neg hδu) (i0_nat y.val) (by
        rw [← vdeep_unit_mul hδu]
        convert hd using 1
        rw [hx]; field_simp [hδu.ne]; simp) (h2u.mul (unit y hy))
    refine ⟨0, t, i0_zero, (u0_of_near (unit y hy) ht').i0, ?_⟩
    rw [sq t, ht]; field_simp [hδu.ne]; ring
  · obtain ⟨s, hs, hs'⟩ := exists_sqrt (c := -(β : Kv v) - (δ : Kv v) * (y.val : Kv v) ^ 2)
      (I0.sub (i0_nat β).neg (I0.mul (i0_nat _) (I0.pow (i0_nat _) 2))) (i0_nat x.val)
      (by convert hd using 1; ring) (h2u.mul (unit x hx))
    exact ⟨s, y.val, (u0_of_near (unit x hx) hs').i0, i0_nat _, by rw [sq, hs]; ring⟩

/-- An isomorphism `D_v ≅ M₂(ℚ_v)` matching `O_v` with `M₂(ℤ_v)`. -/
structure Mod2 (v : Place) (δ b₁ b₂ : ℕ) where
  e : DQ (Kv v) δ b₁ b₂ ≃ₐ[Kv v] M2 (Kv v)
  det : ∀ z, (e z).det = nd z
  int : ∀ z, DI z ↔ MI (e z)

theorem Mod2.e_star (E : Mod2 v δ b₁ b₂) (z : DQ (Kv v) δ b₁ b₂) : E.e (star z) = (E.e z).adjugate := by
  have h : z + star z = (2 * z.re) • (1 : DQ (Kv v) δ b₁ b₂) := by
    ext <;> simp [two_mul]
  have ht : (E.e z).trace = 2 * z.re := by
    have h1 := E.det (z + 1)
    rw [map_add, map_one] at h1
    have h0 := E.det z
    rw [Matrix.det_fin_two] at h0 h1
    simp at h1
    rw [Matrix.trace_fin_two]
    simp only [nd, nq, kx, ky, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_one,
      QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one] at h0 h1
    linear_combination h1 - h0
  rw [eq_sub_of_add_eq' h, map_sub, map_smul, map_one, ← ht, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem Mod2.nd_symm (E : Mod2 v δ b₁ b₂) (A : M2 (Kv v)) : nd (E.e.symm A) = A.det := by
  rw [← E.det, AlgEquiv.apply_symm_apply]

theorem exists_mod2 (h2 : v.prime ≠ 2) (hδ : ¬ v.prime ∣ δ) (hb1 : ¬ v.prime ∣ b₁)
    (hb2 : ¬ v.prime ∣ b₂) : Nonempty (Mod2 v δ b₁ b₂) := by
  have hβ : ¬ v.prime ∣ b₁ * b₂ := fun d => ((prime_prime v).dvd_mul.1 d).elim hb1 hb2
  obtain ⟨s, t, hs, ht, hst⟩ := exists_split_int h2 hδ hβ
  push_cast at hst
  have h2u : U0 (2 : Kv v) := valued_two h2
  have ha : U0 (-(δ : Kv v)) := (u0_nat hδ).neg
  have hb : U0 (-((b₁ : Kv v) * (b₂ : Kv v))) := ((u0_nat hb1).mul (u0_nat hb2)).neg
  have hst' : s ^ 2 - -(δ : Kv v) * t ^ 2 = -((b₁ : Kv v) * b₂) := by linear_combination hst
  refine ⟨⟨Full.Algebra.splitEquiv ha.ne hb.ne s t hst', fun z => ?_, fun z => ?_⟩⟩
  · exact (Full.Algebra.det_toM hst' z).trans (nd_eq_nrd z).symm
  change DI z ↔ MI (Full.Algebra.toM s t z)
  rw [mi_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    have h0 : I0 z.re := h0
    have h1 : I0 z.imI := h1
    have h2 : I0 z.imJ := h2
    have h3 : I0 z.imK := h3
    exact ⟨(h0.add (hs.mul h2)).add ((ha.i0.mul ht).mul h3),
      ((ha.i0.mul h1).sub ((ha.i0.mul ht).mul h2)).sub ((ha.i0.mul hs).mul h3),
      (h1.add (ht.mul h2)).add (hs.mul h3), (h0.sub (hs.mul h2)).sub ((ha.i0.mul ht).mul h3)⟩
  · rintro ⟨m0, m1, m2, m3⟩
    have e : (Full.Algebra.ofM s t (Full.Algebra.toM s t z) : DQ (Kv v) δ b₁ b₂) = z :=
      (Full.Algebra.splitEquiv ha.ne hb.ne s t hst').left_inv z
    rw [← e]
    generalize Full.Algebra.toM s t z = m at *
    have A := (m0.add m3).div h2u
    have B := ((m1.div ha).add m2).div h2u
    have C := (m0.sub m3).div h2u
    have D := ((m1.div ha).sub m2).div h2u
    exact ⟨⟨A, B⟩, ((hs.mul C).add ((ha.i0.mul ht).mul D)).div hb,
      ((ht.neg.mul C).sub (hs.mul D)).div hb⟩

end

end OrbitLib
