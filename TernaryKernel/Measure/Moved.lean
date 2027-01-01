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

public import TernaryKernel.Measure.Arith

/-! # The lattice attached to a local element of `G` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

open CoreLib OrbitLib TernaryKernel
open scoped Matrix

noncomputable section

/-! ### Scalars -/

section Sc

variable {R : Type} [CommRing R] {δ : ℕ}

theorem re_nat_mul (m : ℕ) (x : QA R δ) : ((m : QA R δ) * x).re = m * x.re := by
  simp [qa_re_mul]

theorem im_nat_mul (m : ℕ) (x : QA R δ) : ((m : QA R δ) * x).im = m * x.im := by
  simp [qa_im_mul]

theorem norm_nat_mul (m : ℕ) (x : QA R δ) : ((m : QA R δ) * x).norm = (m * m) * x.norm := by
  rw [map_mul, QuadraticAlgebra.norm_natCast, sq]

/-- The map on vectors induced by a ring homomorphism. -/
abbrev mv {S : Type} [CommRing S] (f : R →+* S) (u : Fin 3 → R) : Fin 3 → S := fun i ↦ f (u i)

theorem mv_mulVec {S : Type} [CommRing S] (f : R →+* S) (A : M3 R) (u : Fin 3 → R) :
    mv f (A *ᵥ u) = A.map f *ᵥ mv f u := funext fun i ↦ RingHom.map_mulVec f A u i

theorem mv_smul {S : Type} [CommRing S] (f : R →+* S) (c : R) (u : Fin 3 → R) :
    mv f (c • u) = f c • mv f u := funext fun i ↦ map_mul f c (u i)

theorem mv_add {S : Type} [CommRing S] (f : R →+* S) (u w : Fin 3 → R) :
    mv f (u + w) = mv f u + mv f w := funext fun i ↦ map_add f (u i) (w i)

theorem mv_neg {S : Type} [CommRing S] (f : R →+* S) (u : Fin 3 → R) :
    mv f (-u) = -mv f u := funext fun i ↦ map_neg f (u i)

theorem mv_zero {S : Type} [CommRing S] (f : R →+* S) : mv f 0 = 0 := funext fun _ ↦ map_zero f

theorem map_smul' {S : Type} [CommRing S] (f : R →+* S) (c : R) (A : M3 R) :
    (c • A).map f = f c • A.map f := Matrix.ext fun i j ↦ map_mul f c (A i j)

theorem map_sub' {S : Type} [CommRing S] (f : R →+* S) (A B : M3 R) :
    (A - B).map f = A.map f - B.map f := Matrix.ext fun i j ↦ map_sub f (A i j) (B i j)

theorem map_adj {S : Type} [CommRing S] (f : R →+* S) (A : M3 R) :
    A.adjugate.map f = (A.map f).adjugate := RingHom.map_adjugate f A

theorem det_map'' {S : Type} [CommRing S] (f : R →+* S) (A : M3 R) :
    (A.map f).det = f A.det := (RingHom.map_det f A).symm

variable {b₁ b₂ : ℕ}

theorem map_h {S : Type} [CommRing S] (f : R →+* S) (u w : Fin 3 → QA R δ) :
    mapQ f ((form R δ b₁ b₂).h u w) = (form S δ b₁ b₂).h (mv (mapQ f) u) (mv (mapQ f) w) := by
  simp [Form.h, form, mapQ_cjQ]

theorem map_frm {S : Type} [CommRing S] (f : R →+* S) (u w : Fin 3 → QA R δ) :
    (frm (form R δ b₁ b₂) u w).map (mapQ f) =
      frm (form S δ b₁ b₂) (mv (mapQ f) u) (mv (mapQ f) w) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [frm, cols, crs, form, mapQ_cjQ]

theorem frm_mul' {g : SUq R δ b₁ b₂}
    (hreg : ∀ x y : QA R δ, (b₁ : QA R δ) * b₂ * x = (b₁ : QA R δ) * b₂ * y → x = y)
    (u w : Fin 3 → QA R δ) :
    mat g * frm (form R δ b₁ b₂) u w = frm (form R δ b₁ b₂) (mat g *ᵥ u) (mat g *ᵥ w) :=
  frm_mul hreg (inSU_mat g) (mat_mul_inv g) u w

end Sc

/-! ### Local depth -/

section Loc

variable {v : Place} {δ b₁ b₂ : ℕ}

/-- Every coordinate of `u` has depth `n`. -/
def VD (n : ℤ) (u : Fin 3 → QA (Kv v) δ) : Prop := ∀ i, QDp n (u i)

theorem vd_zero (n : ℤ) : VD n (0 : Fin 3 → QA (Kv v) δ) := fun _ ↦ qdp_zero n
theorem VD.add {n : ℤ} {u w : Fin 3 → QA (Kv v) δ} (h : VD n u) (h' : VD n w) : VD n (u + w) :=
  fun i ↦ (h i).add (h' i)
theorem VD.neg {n : ℤ} {u : Fin 3 → QA (Kv v) δ} (h : VD n u) : VD n (-u) := fun i ↦ (h i).neg
theorem VD.mono {m n : ℤ} {u : Fin 3 → QA (Kv v) δ} (h : VD n u) (e : m ≤ n) : VD m u :=
  fun i ↦ (h i).mono e

theorem vd_mulVec {m n : ℤ} {A : M3 (QA (Kv v) δ)} {u : Fin 3 → QA (Kv v) δ} (hA : LDp m A)
    (hu : VD n u) : VD (m + n) (A *ᵥ u) := fun i ↦
  show QDp _ (∑ k, A i k * u k) from qdp_sum _ fun k _ ↦ (hA i k).mul (hu k)

theorem vd_mulVec0 {A : M3 (QA (Kv v) δ)} {u : Fin 3 → QA (Kv v) δ} (hA : LDp 0 A)
    (hu : VD 0 u) : VD 0 (A *ᵥ u) := vd_mulVec hA hu

theorem qdp_h {u w : Fin 3 → QA (Kv v) δ} (hu : VD 0 u) (hw : VD 0 w) :
    QDp 0 ((form (Kv v) δ b₁ b₂).h u w) :=
  (((hu 0).mul' (hw 0).cj).add ((qdp_natCast b₁).mul' ((hu 1).mul' (hw 1).cj))).add
    ((qdp_natCast b₂).mul' ((hu 2).mul' (hw 2).cj))

theorem ldp_frm {u w : Fin 3 → QA (Kv v) δ} (hu : VD 0 u) (hw : VD 0 w) :
    LDp 0 (frm (form (Kv v) δ b₁ b₂) u w) := by
  have c : ∀ i j, QDp 0 (cjQ (u i * w j - u j * w i)) := fun i j ↦
    (((hu i).mul' (hw j)).sub ((hu j).mul' (hw i))).cj
  have hc : VD 0 (crs (form (Kv v) δ b₁ b₂) u w) := fun i ↦ by
    fin_cases i
    exacts [((qdp_natCast b₁).mul' (qdp_natCast b₂)).mul' (c 1 2), (qdp_natCast b₂).mul' (c 2 0),
      (qdp_natCast b₁).mul' (c 0 1)]
  intro i j
  fin_cases j <;> fin_cases i
  exacts [hu 0, hu 1, hu 2, hw 0, hw 1, hw 2, hc 0, hc 1, hc 2]

theorem qdp_nat_mul {m : ℕ} (hm : m ≠ 0) {n : ℤ} {x : QA (Kv v) δ} :
    QDp (m.factorization v.prime + n) ((m : QA (Kv v) δ) * x) ↔ QDp n x := by
  rw [QDp, re_nat_mul, im_nat_mul, vdeep_mul_of_eq (valued_natCast hm),
    vdeep_mul_of_eq (valued_natCast hm), QDp]

theorem qdp_pow_mul {k : ℕ} {n : ℤ} {x : QA (Kv v) δ} :
    QDp (k + n) (((v.prime ^ k : ℕ) : QA (Kv v) δ) * x) ↔ QDp n x := by
  rw [QDp, re_nat_mul, im_nat_mul, Nat.cast_pow, ← zpow_natCast, vdeep_zpow_mul,
    vdeep_zpow_mul, QDp]

theorem qdp_unit_mul {m : ℕ} (hc : Valued.v (m : Kv v) = 1) {n : ℤ}
    {x : QA (Kv v) δ} : QDp n ((m : QA (Kv v) δ) * x) ↔ QDp n x := by
  rw [QDp, re_nat_mul, im_nat_mul, vdeep_unit_mul hc, vdeep_unit_mul hc, QDp]

theorem vd_pow_mul {k : ℕ} {n : ℤ} {u : Fin 3 → QA (Kv v) δ} :
    VD (k + n) (((v.prime ^ k : ℕ) : QA (Kv v) δ) • u) ↔ VD n u :=
  forall_congr' fun _ ↦ qdp_pow_mul

theorem ldp_pow_mul {k : ℕ} {n : ℤ} {A : M3 (QA (Kv v) δ)} :
    LDp (k + n) (((v.prime ^ k : ℕ) : QA (Kv v) δ) • A) ↔ LDp n A :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ qdp_pow_mul

theorem ldp_nat_mul {m : ℕ} (hm : m ≠ 0) {n : ℤ} {A : M3 (QA (Kv v) δ)} :
    LDp (m.factorization v.prime + n) ((m : QA (Kv v) δ) • A) ↔ LDp n A :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ qdp_nat_mul hm

theorem qdp_pow (k : ℕ) : QDp k (((v.prime ^ k : ℕ) : QA (Kv v) δ)) := by
  simpa using (qdp_pow_mul (k := k)).2 (qdp_one (v := v) (δ := δ))

theorem qdp_nat_smul (m : ℕ) {n : ℤ} {x : QA (Kv v) δ} (h : QDp n x) :
    QDp n ((m : QA (Kv v) δ) * x) := by simpa using (qdp_natCast m).mul h

theorem exists_ldp (A : M3 (QA (Kv v) δ)) : ∃ k : ℕ, LDp (-k) A := by
  obtain ⟨k, hk⟩ := exists_vdeep_all fun t : (Fin 3 × Fin 3) × Bool ↦
    if t.2 then (A t.1.1 t.1.2).re else (A t.1.1 t.1.2).im
  exact ⟨k, fun i j ↦ ⟨by simpa using hk ((i, j), true), by simpa using hk ((i, j), false)⟩⟩

theorem exists_ldp2 {b₁ b₂ : ℕ} (g : SUq (Kv v) δ b₁ b₂) :
    ∃ k : ℕ, LDp (-k) (mat g) ∧ LDp (-k) (mat g⁻¹) := by
  obtain ⟨k, hk⟩ := exists_ldp (mat g)
  obtain ⟨l, hl⟩ := exists_ldp (mat g⁻¹)
  exact ⟨k + l, hk.mono (by omega), hl.mono (by omega)⟩

/-- Cancellation of a nonzero natural scalar. -/
theorem nat_cancel_loc {m : ℕ} (hm : m ≠ 0) {x y : QA (Kv v) δ}
    (h : (m : QA (Kv v) δ) * x = (m : QA (Kv v) δ) * y) : x = y := by
  have hm' : (m : Kv v) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  rw [re_nat_mul, re_nat_mul] at h1
  rw [im_nat_mul, im_nat_mul] at h2
  exact QuadraticAlgebra.ext (mul_left_cancel₀ hm' h1) (mul_left_cancel₀ hm' h2)

/-! ### Integral vectors -/

/-- `ℤ[√-δ] → ℚ_v[√-δ]`. -/
abbrev cl : QA ℤ δ →+* QA (Kv v) δ := mapQ (Int.castRingHom (Kv v))

theorem qdp_cl (z : QA ℤ δ) : QDp 0 (cl (v := v) z) := ⟨vdeep_intCast _, vdeep_intCast _⟩

theorem vd_cl (z : ZV δ) : VD 0 (mv (cl (v := v)) z) := fun i ↦ qdp_cl (z i)

theorem norm_mapQ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (z : QA R δ) :
    (mapQ f z).norm = f z.norm := by simp [norm_eq]

theorem exists_near_q {x : QA (Kv v) δ} (hx : QDp 0 x) (n : ℕ) :
    ∃ z : QA ℤ δ, QDp n (cl z - x) := by
  obtain ⟨a, ha⟩ := exists_int_near hx.1 n
  obtain ⟨b, hb⟩ := exists_int_near hx.2 n
  exact ⟨⟨a, b⟩, vdeep_swap.1 ha, vdeep_swap.1 hb⟩

/-- A matrix close to `c • 1` has determinant close to `c ^ 3`. -/
theorem qdp_det_sub {c : QA (Kv v) δ} {k : ℤ} (hc : QDp k c) {A : M3 (QA (Kv v) δ)}
    (h : LDp (k + 1) (A - c • 1)) : QDp (k + k + k + 1) (A.det - c * c * c) := by
  have d : ∀ i, QDp (k + 1) (A i i - c) := fun i ↦ by simpa using h i i
  have o : ∀ i j, i ≠ j → QDp (k + 1) (A i j) := fun i j hij ↦ by simpa [hij] using h i j
  have a : ∀ i j, QDp k (A i j) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa using ((d i).mono (by omega)).add hc
    · exact (o i j hij).mono (by omega)
  have t1 : ∀ {x y z : QA (Kv v) δ}, QDp (k + 1) x → QDp k y → QDp k z → QDp (k + k + k + 1) (x * y * z) :=
    fun hx hy hz ↦ ((hx.mul hy).mul hz).mono (by omega)
  have e : A.det - c * c * c = (A 0 0 - c) * A 1 1 * A 2 2 + (A 1 1 - c) * c * A 2 2 +
      (A 2 2 - c) * c * c - A 1 2 * A 0 0 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 := by
    rw [Matrix.det_fin_three]; ring
  rw [e]
  exact (((((((t1 (d 0) (a 1 1) (a 2 2)).add (t1 (d 1) hc (a 2 2))).add
    (t1 (d 2) hc hc)).sub (t1 (o 1 2 (by decide)) (a 0 0) (a 2 1))).sub
    (t1 (o 0 1 (by decide)) (a 1 0) (a 2 2))).add (t1 (o 0 1 (by decide)) (a 1 2) (a 2 0))).add
    (t1 (o 0 2 (by decide)) (a 1 0) (a 2 1))).sub (t1 (o 0 2 (by decide)) (a 1 1) (a 2 0))

theorem qdp_int_iff {a b : ℤ} {n : ℕ} :
    QDp n (cl (v := v) (⟨a, b⟩ : QA ℤ δ)) ↔ (v.prime : ℤ) ^ n ∣ a ∧ (v.prime : ℤ) ^ n ∣ b :=
  and_congr (vdeep_intCast_iff a n) (vdeep_intCast_iff b n)

theorem dvd_norm_of {k : ℕ} {z : QA ℤ δ}
    (h : QDp (3 * k + 1 : ℕ) (cl (v := v) z - ((v.prime ^ (3 * k) : ℕ) : QA (Kv v) δ))) :
    (v.prime : ℤ) ^ (6 * k) ∣ z.norm ∧ ¬ (v.prime : ℤ) ^ (6 * k + 1) ∣ z.norm := by
  obtain ⟨a, b⟩ := z
  have h' : cl (v := v) (⟨a, b⟩ : QA ℤ δ) - ((v.prime ^ (3 * k) : ℕ) : QA (Kv v) δ) =
      cl ⟨a - (v.prime : ℤ) ^ (3 * k), b⟩ := by
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_sub, qa_re_natCast]; simp
    · rw [QuadraticAlgebra.im_sub, qa_im_natCast]; simp
  rw [h', qdp_int_iff] at h
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h
  have ha : a = (v.prime : ℤ) ^ (3 * k) + (v.prime : ℤ) ^ (3 * k + 1) * s := by linarith
  subst ha ht
  set P : ℤ := (v.prime : ℤ)
  have e : QuadraticAlgebra.norm (⟨P ^ (3 * k) + P ^ (3 * k + 1) * s, P ^ (3 * k + 1) * t⟩ :
      QA ℤ δ) = P ^ (6 * k) * (1 + P * (2 * s + P * (s * s) + δ * P * (t * t))) := by
    rw [norm_eq]; ring
  rw [e, pow_succ]
  refine ⟨dvd_mul_right _ _, fun hd ↦ ?_⟩
  have hp := prime_prime v
  have := (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))).1 hd
  have h1 : P ∣ 1 := (dvd_add_left (dvd_mul_right P _)).1 this
  exact (Nat.prime_iff_prime_int.1 hp).not_dvd_one h1

/-! ### The moved lattice -/

/-- The integral vectors `z` with `g⁻¹ z ∈ p^k O³`. -/
def moved (g : SUq (Kv v) δ b₁ b₂) (k : ℕ) : AddSubgroup (ZV δ) where
  carrier := {z | VD k (mat g⁻¹ *ᵥ mv cl z)}
  zero_mem' := by
    change VD _ _; rw [mv_zero, Matrix.mulVec_zero]; exact vd_zero _
  add_mem' ha hb := by
    change VD _ _; rw [mv_add, Matrix.mulVec_add]; exact VD.add ha hb
  neg_mem' ha := by
    change VD _ _; rw [mv_neg, Matrix.mulVec_neg]; exact VD.neg ha

theorem mem_moved {g : SUq (Kv v) δ b₁ b₂} {k : ℕ} {z : ZV δ} :
    z ∈ moved g k ↔ VD k (mat g⁻¹ *ᵥ mv cl z) := Iff.rfl

theorem moved_index {g : SUq (Kv v) δ b₁ b₂} {k : ℕ} (hg : LDp (-k) (mat g))
    (hg' : LDp (-k) (mat g⁻¹)) :
    (moved g k).index ≠ 0 ∧ (moved g k).index ≤ (v.prime ^ k) ^ 6 := by
  have hA : LDp 0 (((v.prime ^ k : ℕ) : QA (Kv v) δ) • mat g) :=
    (ldp_pow_mul (k := k)).2 hg |>.mono (by omega)
  choose T hT using fun i j ↦ exists_near_q (hA i j) (k + k + 1)
  set T' : M3 (QA ℤ δ) := Matrix.of T
  have hT' : LDp (k + k + 1 : ℕ) (T'.map cl - ((v.prime ^ k : ℕ) : QA (Kv v) δ) • mat g) := hT
  set E := mat g⁻¹ * T'.map cl with hEdef
  have hE : LDp (k + 1) (E - ((v.prime ^ k : ℕ) : QA (Kv v) δ) • 1) := by
    have : E - ((v.prime ^ k : ℕ) : QA (Kv v) δ) • 1 =
        mat g⁻¹ * (T'.map cl - ((v.prime ^ k : ℕ) : QA (Kv v) δ) • mat g) := by
      rw [mul_sub, Matrix.mul_smul, mat_inv_mul]
    rw [this]
    exact (hg'.mul hT').mono (by push_cast; omega)
  have hc1 : LDp k (((v.prime ^ k : ℕ) : QA (Kv v) δ) • (1 : M3 (QA (Kv v) δ))) :=
    ((ldp_pow_mul (k := k)).2 ldp_one).mono (by omega)
  have hE0 : LDp k E := by
    have := (hE.mono (show (k : ℤ) ≤ k + 1 by omega)).add hc1
    rwa [sub_add_cancel] at this
  have hdet := qdp_det_sub (qdp_pow k) hE
  rw [hEdef, Matrix.det_mul, det_mat, one_mul, det_map''] at hdet
  obtain ⟨d1, d2⟩ := dvd_norm_of (k := k) (v := v) (z := T'.det) (by
    have e1 : ((v.prime ^ (3 * k) : ℕ) : QA (Kv v) δ) = ((v.prime ^ k : ℕ) : QA (Kv v) δ) *
        ((v.prime ^ k : ℕ) : QA (Kv v) δ) * ((v.prime ^ k : ℕ) : QA (Kv v) δ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul]; congr 1; ring
    rw [e1]; exact hdet.mono (by push_cast; omega))
  refine index_le_of (m := k + k) (prime_prime v) T' _ d1 d2 (fun z ↦ ?_) fun z ↦ ?_
  · rw [mem_moved, mv_mulVec, Matrix.mulVec_mulVec]
    exact (vd_mulVec hE0 (vd_cl z)).mono (by omega)
  · rw [mem_moved, mv_smul, map_natCast, Matrix.mulVec_smul]
    refine ((vd_pow_mul (k := k + k) (n := -k)).2 ?_).mono (by omega)
    exact (vd_mulVec hg' (vd_cl z)).mono (by omega)

end Loc

end

end ShellLib
