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

public import TernaryKernel.Witness.Level

/-! # Matrix models at split places -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! ## Splitting `F[√-δ]` over a field -/

section Split

variable {F : Type} [Field F] [CharZero F] {δ : ℕ} {r : F}

/-- Evaluation at `r`. -/
def evH (r : F) (hr : r * r = -(δ : F)) : QA F δ →+* F where
  toFun x := x.re + x.im * r
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by rw [qa_re_mul, qa_im_mul]; linear_combination (-(x.im * y.im)) * hr
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem evH_apply (hr : r * r = -(δ : F)) (x : QA F δ) : evH r hr x = x.re + x.im * r := rfl

theorem sq_neg' (hr : r * r = -(δ : F)) : -r * -r = -(δ : F) := by rw [neg_mul_neg, hr]

theorem evH_cj (hr : r * r = -(δ : F)) (x : QA F δ) : evH r hr (cjQ x) = evH (-r) (sq_neg' hr) x := by
  simp [evH_apply]

theorem evH_cj' (hr : r * r = -(δ : F)) (x : QA F δ) :
    evH (-r) (sq_neg' hr) (cjQ x) = evH r hr x := by simp [evH_apply]

/-- The element with components `x`, `y`. -/
def mkQ (r x y : F) : QA F δ := ⟨(x + y) / 2, (x - y) / (2 * r)⟩

theorem evH_mkQ (hr : r * r = -(δ : F)) (h0 : r ≠ 0) (x y : F) : evH r hr (mkQ r x y) = x := by
  simp only [evH_apply, mkQ]; field_simp; ring

theorem evH_mkQ' (hr : r * r = -(δ : F)) (h0 : r ≠ 0) (x y : F) :
    evH (-r) (sq_neg' hr) (mkQ r x y) = y := by
  simp only [evH_apply, mkQ]; field_simp; ring

theorem re_eq_evH (hr : r * r = -(δ : F)) (x : QA F δ) :
    x.re = (evH r hr x + evH (-r) (sq_neg' hr) x) / 2 := by simp only [evH_apply]; ring

theorem im_eq_evH (hr : r * r = -(δ : F)) (h0 : r ≠ 0) (x : QA F δ) :
    x.im = (evH r hr x - evH (-r) (sq_neg' hr) x) / (2 * r) := by
  simp only [evH_apply]; field_simp; ring

theorem ext_evH (hr : r * r = -(δ : F)) (h0 : r ≠ 0) {x y : QA F δ}
    (h1 : evH r hr x = evH r hr y) (h2 : evH (-r) (sq_neg' hr) x = evH (-r) (sq_neg' hr) y) :
    x = y := by
  ext
  · rw [re_eq_evH hr, re_eq_evH hr y, h1, h2]
  · rw [im_eq_evH hr h0, im_eq_evH hr h0 y, h1, h2]

theorem mext_evH (hr : r * r = -(δ : F)) (h0 : r ≠ 0) {A B : M3 (QA F δ)}
    (h1 : A.map (evH r hr) = B.map (evH r hr))
    (h2 : A.map (evH (-r) (sq_neg' hr)) = B.map (evH (-r) (sq_neg' hr))) : A = B :=
  Matrix.ext fun i j ↦ ext_evH hr h0 (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem map_cj (hr : r * r = -(δ : F)) (A : M3 (QA F δ)) :
    (A.map cjQ).map (evH r hr) = A.map (evH (-r) (sq_neg' hr)) := Matrix.ext fun _ _ ↦ evH_cj hr _

theorem map_cj' (hr : r * r = -(δ : F)) (A : M3 (QA F δ)) :
    (A.map cjQ).map (evH (-r) (sq_neg' hr)) = A.map (evH r hr) :=
  Matrix.ext fun _ _ ↦ evH_cj' hr _

/-- The inverse Gram matrix. -/
def gramInv (b₁ b₂ : ℕ) : M3 F := Matrix.diagonal ![1, (b₁ : F)⁻¹, (b₂ : F)⁻¹]

variable {b₁ b₂ : ℕ}

theorem gram_mul_inv (h1 : (b₁ : F) ≠ 0) (h2 : (b₂ : F) ≠ 0) :
    (gram b₁ b₂ : M3 F) * gramInv b₁ b₂ = 1 := by
  rw [gram, gramInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i <;> simp [h1, h2]

theorem gramInv_mul (h1 : (b₁ : F) ≠ 0) (h2 : (b₂ : F) ≠ 0) :
    (gramInv b₁ b₂ : M3 F) * gram b₁ b₂ = 1 := mul_eq_one_comm.1 (gram_mul_inv h1 h2)

theorem gram_transpose : (gram b₁ b₂ : M3 F)ᵀ = gram b₁ b₂ := Matrix.diagonal_transpose _

/-- The second component of an isometry with first component `A`. -/
def dualM (b₁ b₂ : ℕ) (A : M3 F) : M3 F := gramInv b₁ b₂ * A.adjugateᵀ * gram b₁ b₂

theorem dualM_spec (h1 : (b₁ : F) ≠ 0) (h2 : (b₂ : F) ≠ 0) {A : M3 F} (hA : A.det = 1) :
    Aᵀ * gram b₁ b₂ * dualM b₁ b₂ A = gram b₁ b₂ := by
  rw [dualM, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (gramInv b₁ b₂), gram_mul_inv h1 h2,
    mul_one, ← Matrix.transpose_mul, Matrix.adjugate_mul, hA]
  simp

theorem eq_dualM (h1 : (b₁ : F) ≠ 0) (h2 : (b₂ : F) ≠ 0) {A B : M3 F} (hA : A.det = 1)
    (h : Aᵀ * gram b₁ b₂ * B = gram b₁ b₂) : B = dualM b₁ b₂ A := by
  calc B = gramInv b₁ b₂ * (A * A.adjugate)ᵀ * gram b₁ b₂ * B := by
        rw [Matrix.mul_adjugate, hA]; simp [gramInv_mul h1 h2]
    _ = gramInv b₁ b₂ * A.adjugateᵀ * (Aᵀ * gram b₁ b₂ * B) := by
        rw [Matrix.transpose_mul]; simp only [mul_assoc]
    _ = _ := by rw [h, dualM]

theorem det_dualM (h1 : (b₁ : F) ≠ 0) (h2 : (b₂ : F) ≠ 0) {A : M3 F} (hA : A.det = 1) :
    (dualM b₁ b₂ A).det = 1 := by
  have := congrArg Matrix.det (gram_mul_inv h1 h2)
  rw [Matrix.det_mul, Matrix.det_one] at this
  rw [dualM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_adjugate, hA,
    one_pow, mul_one, mul_comm, this]

theorem det_map' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : M3 R) :
    (A.map f).det = f A.det := (RingHom.map_det f A).symm

/-- The matrix with first component `A`. -/
def joinM (b₁ b₂ : ℕ) (r : F) (A : M3 F) : M3 (QA F δ) :=
  Matrix.of fun i j ↦ mkQ r (A i j) (dualM b₁ b₂ A i j)

theorem joinM_fst (hr : r * r = -(δ : F)) (h0 : r ≠ 0) (A : M3 F) :
    (joinM b₁ b₂ r A).map (evH r hr) = A := Matrix.ext fun _ _ ↦ evH_mkQ hr h0 _ _

theorem joinM_snd (hr : r * r = -(δ : F)) (h0 : r ≠ 0) (A : M3 F) :
    (joinM b₁ b₂ r A).map (evH (-r) (sq_neg' hr)) = dualM b₁ b₂ A :=
  Matrix.ext fun _ _ ↦ evH_mkQ' hr h0 _ _

theorem snd_eq_dualM (hr : r * r = -(δ : F)) (h1 : (b₁ : F) ≠ 0) (h2 : (b₂ : F) ≠ 0)
    (g : SUq F δ b₁ b₂) :
    (mat g).map (evH (-r) (sq_neg' hr)) = dualM b₁ b₂ ((mat g).map (evH r hr)) := by
  refine eq_dualM h1 h2 (by rw [det_map', det_mat, map_one]) ?_
  have := congrArg (·.map (evH r hr)) (iso_mat g)
  simpa only [Matrix.map_mul, map_gram, map_cj hr, Matrix.transpose_map] using this

/-- `SU₃(F) ≃ SL₃(F)` when `F[√-δ]` splits. -/
def splitEquiv (hr : r * r = -(δ : F)) (h0 : r ≠ 0) (h1 : (b₁ : F) ≠ 0) (h2 : (b₂ : F) ≠ 0) :
    SUq F δ b₁ b₂ ≃* SL3 F where
  toFun g := ⟨(mat g).map (evH r hr), by rw [det_map', det_mat, map_one]⟩
  invFun A := mkSU (joinM b₁ b₂ r A)
    (ext_evH hr h0 (by rw [← det_map', joinM_fst hr h0, map_one]; exact A.2)
      (by rw [← det_map', joinM_snd hr h0, map_one]; exact det_dualM h1 h2 A.2))
    (mext_evH hr h0
      (by rw [Matrix.map_mul, Matrix.map_mul, map_gram, map_cj hr, Matrix.transpose_map,
            joinM_fst hr h0, joinM_snd hr h0]; exact dualM_spec h1 h2 A.2)
      (by rw [Matrix.map_mul, Matrix.map_mul, map_gram, map_cj' hr, Matrix.transpose_map,
            joinM_fst hr h0, joinM_snd hr h0]
          have := congrArg Matrix.transpose (dualM_spec h1 h2 A.2)
          simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, gram_transpose,
            mul_assoc] using this))
  left_inv g := mat_inj (mext_evH hr h0 (joinM_fst hr h0 _)
    ((joinM_snd hr h0 _).trans (snd_eq_dualM hr h1 h2 g).symm))
  right_inv A := Subtype.ext (joinM_fst hr h0 _)
  map_mul' g h := Subtype.ext Matrix.map_mul

end Split

/-! ## Integrality in the model -/

variable {Z : Setup} {v : Place}

theorem bad_pos (Z : Setup) : 0 < Z.bad := by
  obtain ⟨a, b, c⟩ := Z.pos; unfold Setup.bad; positivity

theorem good_facts (hv : Z.GoodPl v) :
    v.prime ≠ 2 ∧ ¬ v.prime ∣ Z.δ ∧ ¬ v.prime ∣ Z.b₁ ∧ ¬ v.prime ∣ Z.b₂ := by
  have h := hv.2
  unfold Setup.bad at h
  refine ⟨fun e ↦ h ?_, fun d ↦ h ?_, fun d ↦ h ?_, fun d ↦ h ?_⟩
  · rw [e]; exact (((dvd_refl 2).mul_right _).mul_right _).mul_right _
  · exact ((d.mul_left _).mul_right _).mul_right _
  · exact (d.mul_left _).mul_right _
  · exact d.mul_left _

theorem valued_two (h : v.prime ≠ 2) : Valued.v (2 : Kv v) = 1 := by
  have : ¬ v.prime ∣ 2 := fun d ↦ h ((Nat.prime_dvd_prime_iff_eq (prime_prime v) Nat.prime_two).1 d)
  simpa using valued_natCast_of_not_dvd this

theorem valued_root {δ : ℕ} (hδ : ¬ v.prime ∣ δ) {r : Kv v} (hr : r * r = -(δ : Kv v)) :
    Valued.v r = 1 := by
  have h : Valued.v r * Valued.v r = 1 := by
    rw [← map_mul, hr, Valuation.map_neg, valued_natCast_of_not_dvd hδ]
  rcases lt_trichotomy (Valued.v r) 1 with hl | hl | hl
  · exact absurd h (mul_lt_one_of_lt_of_le hl hl.le).ne
  · exact hl
  · exact absurd h (one_lt_mul_of_lt_of_le hl hl.le).ne'

theorem vdeep_of_valued_one {x : Kv v} (h : Valued.v x = 1) : VDeep v 0 x := vdeep_zero_iff.2 h.le

theorem vdeep_div_unit {c x : Kv v} {n : ℤ} (hc : Valued.v c = 1) :
    VDeep v n (x / c) ↔ VDeep v n x := by rw [VDeep, VDeep, map_div₀, hc, div_one]

/-- Every entry of `A` lies in `p^n ℤ_v`. -/
def MDp (v : Place) (n : ℤ) (A : M3 (Kv v)) : Prop := ∀ i j, VDeep v n (A i j)

theorem mdp_one : MDp v 0 1 := fun i j ↦ by
  rw [Matrix.one_apply]; split_ifs
  exacts [vdeep_one, vdeep_zero _]

theorem MDp.add {n : ℤ} {A B : M3 (Kv v)} (hA : MDp v n A) (hB : MDp v n B) : MDp v n (A + B) :=
  fun i j ↦ VDeep.add (hA i j) (hB i j)

theorem MDp.sub {n : ℤ} {A B : M3 (Kv v)} (hA : MDp v n A) (hB : MDp v n B) : MDp v n (A - B) :=
  fun i j ↦ VDeep.sub (hA i j) (hB i j)

theorem MDp.mul {m n : ℤ} {A B : M3 (Kv v)} (hA : MDp v m A) (hB : MDp v n B) :
    MDp v (m + n) (A * B) := fun i j ↦ by
  rw [Matrix.mul_apply]; exact vdeep_sum _ fun k _ ↦ VDeep.mul (hA i k) (hB k j)

theorem MDp.mul0 {n : ℤ} {A B : M3 (Kv v)} (hA : MDp v 0 A) (hB : MDp v n B) :
    MDp v n (A * B) := by simpa using hA.mul hB

theorem MDp.mul0' {n : ℤ} {A B : M3 (Kv v)} (hA : MDp v n A) (hB : MDp v 0 B) :
    MDp v n (A * B) := by simpa using hA.mul hB

theorem MDp.transpose {n : ℤ} {A : M3 (Kv v)} (hA : MDp v n A) : MDp v n Aᵀ := fun i j ↦ hA j i

theorem MDp.mono {m n : ℤ} {A : M3 (Kv v)} (hA : MDp v n A) (h : m ≤ n) : MDp v m A :=
  fun i j ↦ VDeep.mono (hA i j) h

theorem MDp.adjugate {A : M3 (Kv v)} (hA : MDp v 0 A) : MDp v 0 A.adjugate := by
  let B : M3 (Zv v) := Matrix.of fun i j ↦ ⟨A i j, mem_Zv.2 (hA i j)⟩
  have hB : (v.adicCompletionIntegers ℚ).subtype.mapMatrix B = A := rfl
  rw [← hB, ← RingHom.map_adjugate]
  exact fun i j ↦ vdeep_coe (B.adjugate i j)

theorem mdp_diag {a b c : Kv v} (ha : VDeep v 0 a) (hb : VDeep v 0 b) (hc : VDeep v 0 c) :
    MDp v 0 (Matrix.diagonal ![a, b, c]) := fun i j ↦ by
  rw [Matrix.diagonal_apply]; split_ifs
  · fin_cases i
    exacts [ha, hb, hc]
  · exact vdeep_zero _

section Model

variable {r : Kv v} (hr : r * r = -(Z.δ : Kv v))

theorem vdeep_evH (hr1 : Valued.v r = 1) {n : ℤ} {x : Z.Kloc v} (hx : QDp n x) :
    VDeep v n (evH r hr x) := VDeep.add hx.1 (VDeep.mul0' hx.2 (vdeep_of_valued_one hr1))

theorem r_ne_zero (hr1 : Valued.v r = 1) : r ≠ 0 := by rintro rfl; simp at hr1

theorem qdp_of_evH (h2 : Valued.v (2 : Kv v) = 1) (hr1 : Valued.v r = 1) {n : ℤ} {x : Z.Kloc v}
    (ha : VDeep v n (evH r hr x)) (hb : VDeep v n (evH (-r) (sq_neg' hr) x)) : QDp n x := by
  rw [QDp, re_eq_evH hr, im_eq_evH hr (r_ne_zero hr1), vdeep_div_unit h2,
    vdeep_div_unit (by rw [map_mul, h2, hr1, one_mul])]
  exact ⟨VDeep.add ha hb, VDeep.sub ha hb⟩

theorem mdp_dualM (hv : Z.GoodPl v) {n : ℕ} {A : M3 (Kv v)} (hA : A.det = 1)
    (h : MDp v n (A - 1)) : MDp v n (dualM Z.b₁ Z.b₂ A - 1) := by
  obtain ⟨-, -, g1, g2⟩ := good_facts hv
  have h1 : (Z.b₁ : Kv v) ≠ 0 := Nat.cast_ne_zero.2 Z.pos.2.1.ne'
  have h2 : (Z.b₂ : Kv v) ≠ 0 := Nat.cast_ne_zero.2 Z.pos.2.2.ne'
  have hA0 : MDp v 0 A := by simpa using (h.mono (Int.natCast_nonneg n)).add mdp_one
  have hadj : MDp v n (A.adjugate - 1) := by
    rw [show A.adjugate - 1 = A.adjugate * (1 - A) by
      rw [mul_sub, mul_one, Matrix.adjugate_mul, hA, one_smul]]
    exact hA0.adjugate.mul0 fun i j ↦ vdeep_swap.1 (h i j)
  have : dualM Z.b₁ Z.b₂ A - 1 = gramInv Z.b₁ Z.b₂ * (A.adjugate - 1)ᵀ * gram Z.b₁ Z.b₂ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, mul_sub, sub_mul, mul_one, gramInv_mul h1 h2,
      dualM]
  rw [this]
  exact MDp.mul0' (MDp.mul0 (mdp_diag vdeep_one (vdeep_inv (valued_natCast_of_not_dvd g1))
    (vdeep_inv (valued_natCast_of_not_dvd g2))) hadj.transpose)
    (mdp_diag vdeep_one (vdeep_natCast _) (vdeep_natCast _))

theorem map_sub_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : M3 R) :
    (A - 1).map f = A.map f - 1 := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)]

/-- The model at a good split place. -/
def mkModel (hv : Z.GoodPl v) : MatModel Z v :=
  have hr1 := valued_root (good_facts hv).2.1 hr
  have h2 := valued_two (good_facts hv).1
  have b1 : (Z.b₁ : Kv v) ≠ 0 := Nat.cast_ne_zero.2 Z.pos.2.1.ne'
  have b2 : (Z.b₂ : Kv v) ≠ 0 := Nat.cast_ne_zero.2 Z.pos.2.2.ne'
  { r := r
    r_sq := hr
    e := (MulEquiv.subgroupCongr (Z.GvS_eq hv.1)).trans (splitEquiv hr (r_ne_zero hr1) b1 b2)
    e_eq := fun _ _ _ ↦ rfl
    mem_K := fun n g ↦ by
      change (∀ i j, VDeep v n ((mat g).map (evH r hr) i j - (1 : M3 (Kv v)) i j)) ↔
        LDp n (mat g - 1)
      constructor
      · intro h i j
        have h' : MDp v n ((mat g).map (evH r hr) - 1) := h
        have hd := mdp_dualM hv (by rw [det_map', det_mat, map_one]) h'
        rw [← snd_eq_dualM hr b1 b2 ⟨g.1, (Z.GvS_eq hv.1).le g.2⟩, ← map_sub_one] at hd
        rw [← map_sub_one] at h'
        exact qdp_of_evH hr h2 hr1 (h' i j) (hd i j)
      · intro h i j
        have := vdeep_evH hr hr1 (h i j)
        rwa [← Matrix.map_apply (f := evH r hr), map_sub_one] at this }

end Model

/-! ## Infinitely many split places -/

/-- A square root in `ℚ_v` from a simple root modulo `v`. -/
theorem exists_sqrt {c : Kv v} (hc : VDeep v 0 c) {t : Kv v} (ht : VDeep v 0 t)
    (h1 : VDeep v 1 (t * t - c)) (h2 : Valued.v (2 * t) = 1) :
    ∃ s : Kv v, s * s = c ∧ VDeep v 1 (s - t) := by
  obtain ⟨s, hs, hs'⟩ := hensel_cubic (vdeep_zero 0) vdeep_one (vdeep_zero 0) (VDeep.neg hc) ht
    (by convert h1 using 1; ring) (by convert h2 using 2; ring)
  exact ⟨s, by linear_combination hs, hs'⟩

theorem exists_split_gt {δ : ℕ} (hδ : 0 < δ) (N : ℕ) :
    ∃ v : Place, N < v.prime ∧ ¬ v.prime ∣ δ ∧ SplitsQ δ v := by
  set m := (N + 2).factorial
  have hm : 0 < m := Nat.factorial_pos _
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd (n := δ * m ^ 2 + 1) (by
    have : 0 < δ * m ^ 2 := by positivity
    omega)
  have hqm : ¬ q ∣ m := fun d ↦ hq.not_dvd_one
    ((Nat.dvd_add_right ((d.pow two_ne_zero).mul_left δ)).1 hdvd)
  have hqδ : ¬ q ∣ δ := fun d ↦ hq.not_dvd_one ((Nat.dvd_add_right (d.mul_right _)).1 hdvd)
  have hN : N + 2 < q := by
    by_contra h; exact hqm (Nat.dvd_factorial hq.pos (by omega))
  refine ⟨placeOf q hq, by simp; omega, by simpa using hqδ, ?_⟩
  set v := placeOf q hq
  have hv : v.prime = q := prime_placeOf q hq
  have ht : Valued.v ((δ * m : ℕ) : Kv v) = 1 := valued_natCast_of_not_dvd (by
    rw [hv]; exact fun d ↦ (hq.dvd_mul.1 d).elim hqδ hqm)
  obtain ⟨s, hs, -⟩ := exists_sqrt (VDeep.neg (vdeep_natCast (v := v) δ)) (vdeep_of_valued_one ht)
    (by
      have := (vdeep_natCast_iff (v := v) (δ * (δ * m ^ 2 + 1)) 1).2
        (by rw [pow_one, hv]; exact hdvd.mul_left δ)
      convert this using 1 <;> push_cast <;> ring)
    (by rw [map_mul, ht, valued_two (by omega), one_mul])
  exact ⟨s, hs⟩

theorem infinite_adm' (Z : Setup) : {v | Z.Adm v}.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := (hfin.image Place.prime).bddAbove
  have hb := bad_pos Z
  obtain ⟨v, hv, -, hs⟩ := exists_split_gt Z.pos.1 (N + Z.bad + Z.p.prime)
  have : Z.Adm v := ⟨⟨fun e ↦ by rw [e] at hv; omega,
    fun d ↦ by have := Nat.le_of_dvd hb d; omega⟩, hs⟩
  have := hN ⟨v, this, rfl⟩
  omega

theorem finite_bad' (Z : Setup) : {v | ¬ Z.GoodPl v}.Finite :=
  ((finite_dvd (bad_pos Z).ne').insert Z.p).subset fun v hv ↦ by
    by_cases h : v = Z.p
    · exact Or.inl h
    · exact Or.inr (not_not.1 fun d ↦ hv ⟨h, d⟩)

theorem orders : CoreLib.Contract.Orders := fun Z ↦
  { finite_bad := finite_bad' Z
    infinite_adm := infinite_adm' Z
    model := fun _ hv ↦ ⟨mkModel hv.2.choose_spec hv.1⟩
    mem_gamma := mem_gamma'
    subgroup := fun v n ↦ ⟨Ksub v Z n, fun _ ↦ Iff.rfl, fun _ _ ↦ conj_mem_Ksub⟩
    anti := fun _ _ _ _ h hg ↦ LDp.mono hg (Int.ofNat_le.2 h)
    index := fun _ ↦ exists_index
    cong := fun n hn ↦ ⟨congSub Z n, congSub_normal n, congSub_finiteIndex hn,
      fun _ ↦ mem_congSub⟩ }

end

end OrbitLib
