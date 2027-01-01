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

public import TernaryKernel.Orbits.Appr

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # The matrices attached to a vector `z` and their local integrality -/

section Gen

variable {R : Type} [CommRing R] {δ b₁ b₂ : ℕ}

/-- `√-δ`. -/
def ii : QA R δ := ⟨0, 1⟩

/-- `w + 1`. -/
def al1 (w : QA R δ) : QA R δ := w + 1
/-- `√-δ (1 - w)`. -/
def al2 (w : QA R δ) : QA R δ := ii * (1 - w)

theorem nq_al (w : QA R δ) : δ * nq (al1 w) + nq (al2 w) = δ * (4 - 2 * (1 - nq w)) := by
  simp [nq, al1, al2, ii, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; ring

theorem al2_mul_al1 (w : QA R δ) :
    cjQ (al1 w) * al2 w = sc (2 * δ * w.im) + sc (1 - nq w) * ii := by
  ext <;> simp [nq, al1, al2, ii, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

theorem al1_mul_al2 (w : QA R δ) :
    cjQ (al2 w) * al1 w = sc (2 * δ * w.im) + sc (1 - nq w) * -ii := by
  ext <;> simp [nq, al1, al2, ii, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

theorem cj_mul (x : QA R δ) : cjQ x * x = sc (nq x) := by rw [mul_comm, mul_cj]

/-- `x ∈ K` inside `D`. -/
def kD (x : QA R δ) : DQ R δ b₁ b₂ := mkD x 0

theorem kD_mul (x y : QA R δ) : (kD x * kD y : DQ R δ b₁ b₂) = kD (x * y) :=
  dq_ext (by simp [kD]) (by simp [kD])

theorem star_kD (x : QA R δ) : star (kD x : DQ R δ b₁ b₂) = kD (cjQ x) :=
  dq_ext (by simp [kD]) (by simp [kD])

theorem nd_kD (x : QA R δ) : nd (kD x : DQ R δ b₁ b₂) = nq x := by simp [nd, nq, kD]

theorem kD_add (x y : QA R δ) : (kD x + kD y : DQ R δ b₁ b₂) = kD (x + y) :=
  dq_ext (by simp [kD]) (by simp [kD])

theorem smul_kD (r : R) (x : QA R δ) : r • (kD x : DQ R δ b₁ b₂) = kD (sc r * x) :=
  dq_ext (by simp [kD]) (by simp [kD])

theorem kD_sc (r : R) : (kD (sc r) : DQ R δ b₁ b₂) = r • 1 := (smul_one_D r).symm

/-- The sandwich `z̄' α z` for `z' = γ z ε`. -/
theorem sandwich (γ α β : QA R δ) (c ν m n : R) (z ε : DQ R δ b₁ b₂)
    (h : cjQ γ * α = sc c + sc ν * β) (hn : nd z = n) (hm : m * n = 1) (ν' : R) (hν : ν = ν' * n) :
    m • (star (kD γ * z * ε) * kD α * z) = star ε * (c • 1 + ν' • (star z * kD β * z)) := by
  have e : star (kD γ * z * ε) * kD α * z = star ε * (star z * kD (cjQ γ * α) * z) := by
    simp only [star_mul, star_kD, ← kD_mul, mul_assoc]
  rw [e, h, ← kD_add, ← smul_kD, kD_sc, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, mul_one, star_mulD, hn, ← smul_one_D, smul_smul, ← mul_smul_comm,
    smul_add, smul_smul, smul_smul, show m * (c * n) = c by linear_combination c * hm,
    show m * ν = ν' by rw [hν]; linear_combination ν' * hm]

theorem low_eq (w : QA R δ) (z z' ξ : DQ R δ b₁ b₂) (m e : R) (he : e * (2 * δ) = 1) :
    m • low w z z' ξ = e • ((δ : R) • (ξ * (m • (star z' * kD (al1 w) * z))) +
      kD ii * ξ * (m • (star z' * kD (al2 w) * z))) := by
  have h := low_decomp w z z' ξ
  change _ = (δ : R) • (ξ * (star z' * kD (al1 w) * z)) +
    kD ii * ξ * (star z' * kD (al2 w) * z) at h
  rw [mul_smul_comm, mul_smul_comm, smul_comm (δ : R) m, ← smul_add, ← h, smul_comm m, smul_smul, he, one_smul]

theorem comp_self {m c m' σ : R} (ζ : QA R δ) {z k : DQ R δ b₁ b₂} (hm : m * nd z = 1)
    (hc : c * b₁ = m) (hm' : m' * (σ ^ 2 * b₁ * nd z) = 1) (hk : nd k = 1) :
    comp m c σ ζ z (z * k) = (frm R δ b₁ b₂).lift (sc m') ζ (va σ z) (vb σ z) * act (star k) := by
  have hm1 : sc m' * (frm R δ b₁ b₂).n2 (va σ z) (vb σ z) = 1 := by
    rw [n2_v, sc_mul_sc, hm', sc_one]
  have hm2 : sc m' * (frm R δ b₁ b₂).n2 (va σ (z * k)) (vb σ (z * k)) = 1 := by
    rwa [n2_v, nd_mul, hk, mul_one, ← n2_v]
  apply eq_of_mul_eq (Form.isUnit_det_frame hm2)
  rw [comp_mul_frame σ ζ (by rwa [nd_mul, hk, mul_one]) hc, mul_assoc, act_mul_frame,
    mul_assoc z, mul_starD, hk, show (mkD (sc 1) 0 : DQ R δ b₁ b₂) = 1 from rfl, mul_one,
    Form.lift_mul_frame hm1, n2_v, n2_v, nd_mul, hk, mul_one]; rfl

@[simp] theorem nq_natCast (n : ℕ) : nq (n : QA R δ) = (n : R) ^ 2 := by simp [nq]

theorem lift_eq {m m' σ : R} (ζ : QA R δ) {z : DQ R δ b₁ b₂} (hm : m' * (σ ^ 2 * b₁) = m) :
    (frm R δ b₁ b₂).lift (sc m') ζ (va σ z) (vb σ z) =
      !![ζ, -((b₁ : QA R δ) * cjQ (va σ z)), -((b₂ : QA R δ) * cjQ (vb σ z));
         va σ z, 1 + sc m * (cjQ ζ - 1) * sc (nq (kx z)),
           sc m * (cjQ ζ - 1) * ((b₂ : QA R δ) * (kx z * cjQ (ky z)));
         vb σ z, sc m * (cjQ ζ - 1) * ((b₁ : QA R δ) * (ky z * cjQ (kx z))),
           1 + sc m * (cjQ ζ - 1) * ((b₂ : QA R δ) * ((b₁ : QA R δ) * sc (nq (ky z))))] := by
  subst hm
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [Form.lift, nm_eq, va, vb, sc_natCast] <;> ring

/-- The commutator `t` of an element with column `(ζ, σ io z)`. -/
def tt (σ : R) (ζ : QA R δ) (z : DQ R δ b₁ b₂) : M3 (QA R δ) :=
  (frm R δ b₁ b₂).tOf ζ (va σ z) (vb σ z)

/-- `s_g(d)` for `g` with column `(ζ, σ io z)`; `κ ν = d̄ - d²`. -/
def ss (σ : R) (z : DQ R δ b₁ b₂) (d κ : QA R δ) : M3 (QA R δ) :=
  (frm R δ b₁ b₂).sOf (va σ z) (vb σ z) d κ

theorem map_tt {S : Type} [CommRing S] (f : R →+* S) (σ : R) (ζ : QA R δ) (z : DQ R δ b₁ b₂) :
    (tt σ ζ z).map (mapQ f) = tt (f σ) (mapQ f ζ) (mapD f z) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [tt, Form.tOf, Form.nm, va, vb, mapQ_cjQ, map_ofNat]

theorem map_ss {S : Type} [CommRing S] (f : R →+* S) (σ : R) (z : DQ R δ b₁ b₂) (d κ : QA R δ) :
    (ss σ z d κ).map (mapQ f) = ss (f σ) (mapD f z) (mapQ f d) (mapQ f κ) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [ss, Form.sOf, Form.nm, Form.n2, va, vb, mapQ_cjQ]

theorem map_act {S : Type} [CommRing S] (f : R →+* S) (z : DQ R δ b₁ b₂) :
    (act z).map (mapQ f) = act (mapD f z) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [act, blk, mapQ_cjQ]

/-- `t - 1` with the factor `σ` pulled out. -/
def tt1 (σ : R) (ζ : QA R δ) (z : DQ R δ b₁ b₂) : M3 (QA R δ) :=
  !![-(2 * sc (σ * b₁ * nd z)), -(2 * ((b₁ : QA R δ) * (ζ * cjQ (kx z)))),
      -(2 * ((b₂ : QA R δ) * (ζ * ((b₁ : QA R δ) * cjQ (ky z)))));
     2 * (kx z * cjQ ζ), -(2 * ((b₁ : QA R δ) * sc (σ * nq (kx z)))),
      -(2 * ((b₂ : QA R δ) * (kx z * (sc (σ * b₁) * cjQ (ky z)))));
     2 * ((b₁ : QA R δ) * ky z * cjQ ζ),
      -(2 * ((b₁ : QA R δ) * ((b₁ : QA R δ) * ky z * (sc σ * cjQ (kx z))))),
      -(2 * ((b₂ : QA R δ) * sc (σ * b₁ ^ 2 * nq (ky z))))]

theorem tt_sub_one {σ : R} {ζ : QA R δ} {z : DQ R δ b₁ b₂}
    (hn : σ ^ 2 * b₁ * nd z = 1 - nq ζ) (i j : Fin 3) :
    (tt σ ζ z - 1) i j = sc σ * tt1 σ ζ z i j := by
  have e : (frm R δ b₁ b₂).nm ζ = 1 - sc (σ ^ 2 * b₁ * nd z) := by
    rw [nm_eq, hn, sc_sub, sc_one, sub_sub_cancel]
  fin_cases i <;> fin_cases j <;>
    simp [tt, tt1, Form.tOf, e, va, vb, sc_natCast, nm_eq] <;> ring

end Gen

variable {v : Place} {δ b₁ b₂ : ℕ}

theorem ldp_of {n : ℤ} {A : M3 (QA (Kv v) δ)} (h00 : QDp n (A 0 0)) (h01 : QDp n (A 0 1))
    (h02 : QDp n (A 0 2)) (h10 : QDp n (A 1 0)) (h11 : QDp n (A 1 1)) (h12 : QDp n (A 1 2))
    (h20 : QDp n (A 2 0)) (h21 : QDp n (A 2 1)) (h22 : QDp n (A 2 2)) : LDp n A := by
  intro i j; fin_cases i <;> fin_cases j <;> assumption

theorem QDp.mul0 {n : ℤ} {x y : QA (Kv v) δ} (hx : QDp 0 x) (hy : QDp n y) : QDp n (x * y) := by
  simpa using hx.mul hy
theorem QDp.mul0' {n : ℤ} {x y : QA (Kv v) δ} (hx : QDp n x) (hy : QDp 0 y) : QDp n (x * y) := by
  simpa using hx.mul hy

theorem qdp_sc' {n : ℤ} {r : Kv v} (h : VDeep v n r) : QDp n (sc r : QA (Kv v) δ) :=
  ⟨h, vdeep_zero _⟩

theorem qdp_va {σ : Kv v} {z : DQ (Kv v) δ b₁ b₂} (hσ : I0 σ) (hz : DI z) : QDp 0 (va σ z) :=
  (qdp_sc hσ).mul' hz.1
theorem qdp_vb {σ : Kv v} {z : DQ (Kv v) δ b₁ b₂} (hσ : I0 σ) (hz : DI z) : QDp 0 (vb σ z) :=
  (qdp_sc (hσ.mul (i0_nat _))).mul' hz.2

theorem ldp_act {u : DQ (Kv v) δ b₁ b₂} (hu : DI u) : LDp 0 (act u) :=
  ldp_of qdp_one (qdp_zero _) (qdp_zero _) (qdp_zero _) hu.1 ((qdp_natCast _).mul' hu.2.cj).neg
    (qdp_zero _) ((qdp_natCast _).mul' hu.2) hu.1.cj

theorem di_of_act (hb : U0 (b₁ : Kv v)) {u : DQ (Kv v) δ b₁ b₂} (h : LDp 0 (act u)) : DI u := by
  refine ⟨h 1 1, ?_⟩
  have h2 : QDp 0 ((b₁ : QA (Kv v) δ) * ky u) := h 2 1
  have := (qdp_sc (δ := δ) hb.inv.i0).mul' h2
  rwa [← sc_natCast, ← mul_assoc, sc_mul_sc, inv_mul_cancel₀ hb.ne, sc_one, one_mul] at this

theorem ldp_tt {n : ℤ} (hn0 : 0 ≤ n) {σ : Kv v} {ζ : QA (Kv v) δ} {z : DQ (Kv v) δ b₁ b₂}
    (hn : σ ^ 2 * b₁ * nd z = 1 - nq ζ) (hσ : VDeep v n σ) (hζ : QDp 0 ζ) (hz : DI z) :
    LDp n (tt σ ζ z - 1) := by
  have h0 : I0 σ := VDeep.mono hσ hn0
  have t : QDp 0 (2 : QA (Kv v) δ) := qdp_two
  have c1 : QDp 0 ((b₁ : QA (Kv v) δ)) := qdp_natCast _
  have c2 : QDp 0 ((b₂ : QA (Kv v) δ)) := qdp_natCast _
  have H : LDp 0 (tt1 σ ζ z) := ldp_of
    (t.mul' (qdp_sc ((h0.mul (i0_nat _)).mul hz.nd))).neg
    (t.mul' (c1.mul' (hζ.mul' hz.1.cj))).neg
    (t.mul' (c2.mul' (hζ.mul' (c1.mul' hz.2.cj)))).neg
    (t.mul' (hz.1.mul' hζ.cj))
    (t.mul' (c1.mul' (qdp_sc (h0.mul hz.1.nq)))).neg
    (t.mul' (c2.mul' (hz.1.mul' ((qdp_sc (h0.mul (i0_nat _))).mul' hz.2.cj)))).neg
    (t.mul' ((c1.mul' hz.2).mul' hζ.cj))
    (t.mul' (c1.mul' ((c1.mul' hz.2).mul' ((qdp_sc h0).mul' hz.1.cj)))).neg
    (t.mul' (c2.mul' (qdp_sc ((h0.mul ((i0_nat _).pow 2)).mul hz.2.nq)))).neg
  intro i j
  rw [tt_sub_one hn]
  exact (qdp_sc' hσ).mul0' (H i j)

theorem ldp_ss {σ : Kv v} {z : DQ (Kv v) δ b₁ b₂} {d κ : QA (Kv v) δ} (hσ : I0 σ) (hz : DI z)
    (hd : QDp 0 d) (hκ : QDp 0 κ) : LDp 0 (ss σ z d κ) := by
  have a := qdp_va hσ hz
  have b := qdp_vb hσ hz
  have d2 := hd.pow 2
  have c1 : QDp 0 ((b₁ : QA (Kv v) δ)) := qdp_natCast _
  have c2 : QDp 0 ((b₂ : QA (Kv v) δ)) := qdp_natCast _
  have na := c1.mul' (a.mul' a.cj)
  have nb := c2.mul' (b.mul' b.cj)
  exact ldp_of (d2.add (hκ.mul' (na.add nb))) (qdp_zero _) (qdp_zero _) (qdp_zero _)
    (d2.add (hκ.mul' na)) (hκ.mul' (c2.mul' (a.mul' b.cj))) (qdp_zero _)
    (hκ.mul' (c1.mul' (b.mul' a.cj))) (d2.add (hκ.mul' nb))

/-- The matrix `comp` with the inverses filled in. -/
def cmp (σ : Kv v) (ζ : QA (Kv v) δ) (z z' : DQ (Kv v) δ b₁ b₂) : M3 (QA (Kv v) δ) :=
  comp (nd z)⁻¹ ((nd z)⁻¹ / b₁) σ ζ z z'

theorem ldp_cmp {σ : Kv v} {ζ : QA (Kv v) δ} {z z' : DQ (Kv v) δ b₁ b₂} (hσ : I0 σ)
    (hζ : QDp 0 ζ) (hz : DI z) (hz' : DI z') (hb : U0 (b₁ : Kv v))
    (h1 : DI ((nd z)⁻¹ • low (cjQ ζ) z z' 1)) (h2 : DI ((nd z)⁻¹ • low (cjQ ζ) z z' jj)) :
    LDp 0 (cmp σ ζ z z') := by
  rw [DI, kx_smul, ky_smul] at h1 h2
  have e1 : sc ((nd z)⁻¹ / b₁) * kx (low (cjQ ζ) z z' jj) =
      sc (b₁ : Kv v)⁻¹ * (sc (nd z)⁻¹ * kx (low (cjQ ζ) z z' jj)) := by
    rw [← mul_assoc, sc_mul_sc, div_eq_inv_mul]
  have e2 : sc ((nd z)⁻¹ * b₁) * ky (low (cjQ ζ) z z' 1) =
      sc (b₁ : Kv v) * (sc (nd z)⁻¹ * ky (low (cjQ ζ) z z' 1)) := by
    rw [← mul_assoc, sc_mul_sc, mul_comm (b₁ : Kv v) (nd z)⁻¹]
  have f1 : QDp 0 (sc ((nd z)⁻¹ / b₁) * kx (low (cjQ ζ) z z' jj)) := by
    rw [e1]; exact (qdp_sc hb.inv.i0).mul' h2.1
  have f2 : QDp 0 (sc ((nd z)⁻¹ * b₁) * ky (low (cjQ ζ) z z' 1)) := by
    rw [e2]; exact (qdp_sc (i0_nat _)).mul' h1.2
  exact ldp_of hζ ((qdp_sc (hσ.mul (i0_nat _))).mul' hz'.1.cj).neg
    ((qdp_sc ((hσ.mul (i0_nat _)).mul (i0_nat _))).mul' hz'.2.cj).neg (qdp_va hσ hz)
    h1.1 f1 (qdp_vb hσ hz) f2 h2.2

theorem di_low {w : QA (Kv v) δ} {z z' ξ : DQ (Kv v) δ b₁ b₂} (hw : QDp 0 w) (hz : DI z)
    (hz' : DI z') (hξ : DI ξ) : DI (low w z z' ξ) :=
  DI.mul (di_mkD (hw.mul' (hξ.mul hz'.star).1) (hξ.mul hz'.star).2) hz

/-- Integrality when `nrd z` is a unit and `z' ∈ z O^×`. -/
theorem ldp_cmp_unit {σ : Kv v} {ζ : QA (Kv v) δ} {z k : DQ (Kv v) δ b₁ b₂} (hσ : I0 σ)
    (h0 : σ ^ 2 * (b₁ : Kv v) ≠ 0) (hζ : QDp 0 ζ) (hz : DI z) (hn : U0 (nd z)) (hk : DI k)
    (hk1 : nd k = 1) : LDp 0 (cmp σ ζ z (z * k)) := by
  have hb : (b₁ : Kv v) ≠ 0 := right_ne_zero_of_mul h0
  have hm : (nd z)⁻¹ * nd z = 1 := inv_mul_cancel₀ hn.ne
  have hm' : (σ ^ 2 * (b₁ : Kv v))⁻¹ * (nd z)⁻¹ * (σ ^ 2 * (b₁ : Kv v)) = (nd z)⁻¹ := by
    rw [mul_right_comm, inv_mul_cancel₀ h0, one_mul]
  have hc : (nd z)⁻¹ / (b₁ : Kv v) * (b₁ : Kv v) = (nd z)⁻¹ := div_mul_cancel₀ _ hb
  have hm2 : (σ ^ 2 * (b₁ : Kv v))⁻¹ * (nd z)⁻¹ * (σ ^ 2 * (b₁ : Kv v) * nd z) = 1 := by
    rw [← mul_assoc, hm', hm]
  rw [cmp, comp_self ζ hm hc hm2 hk1, lift_eq ζ hm']
  apply LDp.mul0' _ (ldp_act hk.star)
  have a := qdp_va hσ hz
  have b := qdp_vb hσ hz
  have c1 : QDp 0 ((b₁ : QA (Kv v) δ)) := qdp_natCast _
  have c2 : QDp 0 ((b₂ : QA (Kv v) δ)) := qdp_natCast _
  have e := (qdp_sc hn.inv.i0).mul' (hζ.cj.sub qdp_one)
  exact ldp_of hζ (c1.mul' a.cj).neg (c2.mul' b.cj).neg a
    (qdp_one.add (e.mul' (qdp_sc hz.1.nq))) (e.mul' (c2.mul' (hz.1.mul' hz.2.cj))) b
    (e.mul' (c1.mul' (hz.2.mul' hz.1.cj)))
    (qdp_one.add (e.mul' (c2.mul' (c1.mul' (qdp_sc hz.2.nq)))))

theorem qdp_ii : QDp 0 (ii : QA (Kv v) δ) := ⟨i0_zero, i0_one⟩
theorem di_kD {x : QA (Kv v) δ} (h : QDp 0 x) : DI (kD x : DQ (Kv v) δ b₁ b₂) := ⟨h, qdp_zero _⟩

/-- `γ̄ α` is a scalar modulo `ν`. -/
def Scal (ν : Kv v) (γ α : QA (Kv v) δ) : Prop :=
  ∃ (c : Kv v) (β : QA (Kv v) δ), I0 c ∧ QDp 0 β ∧ cjQ γ * α = sc c + sc ν * β

theorem scal_self (ν : Kv v) {γ : QA (Kv v) δ} (h : QDp 0 γ) : Scal ν γ γ :=
  ⟨_, 0, h.nq, qdp_zero _, by rw [cj_mul, mul_zero, add_zero]⟩

/-- One of `w + 1`, `√-δ (1 - w)` has unit norm and makes both sandwiches integral. -/
theorem exists_gam (h2 : U0 (2 : Kv v)) (hδ : U0 (δ : Kv v)) {w : QA (Kv v) δ} (hw : QDp 0 w)
    (hν : VDeep v 1 (1 - nq w)) :
    ∃ γ : QA (Kv v) δ, QDp 0 γ ∧ U0 (nq γ) ∧ Scal (1 - nq w) γ (al1 w) ∧
      Scal (1 - nq w) γ (al2 w) := by
  have g1 : QDp 0 (al1 w) := hw.add qdp_one
  have g2 : QDp 0 (al2 w) := qdp_ii.mul' (qdp_one.sub hw)
  have hc : I0 (2 * (δ : Kv v) * w.im) := (i0_two.mul (i0_nat _)).mul hw.2
  by_cases h : U0 (nq (al1 w))
  · exact ⟨_, g1, h, scal_self _ g1, _, _, hc, qdp_ii, al2_mul_al1 w⟩
  · refine ⟨_, g2, u0_of_not_deep g2.nq fun h' => ?_, ⟨_, _, hc, qdp_ii.neg, al1_mul_al2 w⟩,
      scal_self _ g2⟩
    have h1 : VDeep v 1 (nq (al1 w)) := by_contra fun h1 => h (u0_of_not_deep g1.nq h1)
    have h3 := VDeep.add (VDeep.mul0 (i0_nat δ) h1) h'
    rw [nq_al] at h3
    have h4 : U0 ((δ : Kv v) * (4 - 2 * (1 - nq w))) := hδ.mul (u0_of_near (h2.mul h2) (by
      convert VDeep.neg (VDeep.mul0 i0_two hν) using 1; ring))
    exact h4.not_deep h3

theorem di_sandwich {γ α : QA (Kv v) δ} {ν' : Kv v} {z ε : DQ (Kv v) δ b₁ b₂} (hν : I0 ν')
    (hz : DI z) (h0 : nd z ≠ 0) (hε : DI ε) (h : Scal (ν' * nd z) γ α) :
    DI ((nd z)⁻¹ • (star (kD γ * z * ε) * kD α * z)) := by
  obtain ⟨c, β, hc, hβ, h⟩ := h
  rw [sandwich γ α β c _ _ _ z ε h rfl (inv_mul_cancel₀ h0) ν' rfl]
  exact hε.star.mul ((di_one.smul hc).add (((hz.star.mul (di_kD hβ)).mul hz).smul hν))

theorem di_low_gam (h2 : U0 (2 : Kv v)) (hδ : U0 (δ : Kv v)) {w γ : QA (Kv v) δ} {ν' : Kv v}
    {z ε k ξ : DQ (Kv v) δ b₁ b₂} (hν : I0 ν') (hz : DI z) (h0 : nd z ≠ 0) (hε : DI ε)
    (hk : DI k) (hξ : DI ξ) (g1 : Scal (ν' * nd z) γ (al1 w)) (g2 : Scal (ν' * nd z) γ (al2 w)) :
    DI ((nd z)⁻¹ • low w z (kD γ * z * ε * k) ξ) := by
  have hu := h2.mul hδ
  have e : ∀ α : QA (Kv v) δ, (nd z)⁻¹ • (star (kD γ * z * ε * k) * kD α * z) =
      star k * ((nd z)⁻¹ • (star (kD γ * z * ε) * kD α * z)) := fun α => by
    rw [star_mul _ k, mul_smul_comm]; simp only [mul_assoc]
  rw [low_eq w z _ ξ _ _ (inv_mul_cancel₀ hu.ne), e, e]
  exact (((hξ.mul (hk.star.mul (di_sandwich hν hz h0 hε g1))).smul (i0_nat _)).add
    (((di_kD qdp_ii).mul hξ).mul (hk.star.mul (di_sandwich hν hz h0 hε g2)))).smul hu.inv.i0

/-- Integrality at a prime dividing `nrd z`. -/
theorem ldp_cmp_gam (h2 : U0 (2 : Kv v)) (hδ : U0 (δ : Kv v)) (hb : U0 (b₁ : Kv v))
    {σ : Kv v} {ζ γ : QA (Kv v) δ} {z ε k : DQ (Kv v) δ b₁ b₂} (hσ : I0 σ) (hζ : QDp 0 ζ)
    (hz : DI z) (h0 : nd z ≠ 0) (hγ : QDp 0 γ) (hε : DI ε) (hk : DI k)
    (g1 : Scal (σ ^ 2 * (b₁ : Kv v) * nd z) γ (al1 (cjQ ζ)))
    (g2 : Scal (σ ^ 2 * (b₁ : Kv v) * nd z) γ (al2 (cjQ ζ))) :
    LDp 0 (cmp σ ζ z (kD γ * z * ε * k)) :=
  have hν : I0 (σ ^ 2 * (b₁ : Kv v)) := (hσ.pow 2).mul (i0_nat b₁)
  ldp_cmp hσ hζ hz ((((di_kD hγ).mul hz).mul hε).mul hk) hb
    (di_low_gam h2 hδ hν hz h0 hε hk di_one g1 g2) (di_low_gam h2 hδ hν hz h0 hε hk di_jj g1 g2)

end

end OrbitLib
