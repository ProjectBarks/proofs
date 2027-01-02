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

public import ThinPart.LieArith.CvNor

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # The Gauss decomposition of the big cell attached to a regular coweight -/

section Minor
variable {R : Type} [CommRing R] {m : ℕ}

/-- The block of `A` on the coordinates in `s`, completed by the identity. -/
def blk (s : Fin m → Bool) (A : Mat m R) : Mat m R :=
  Matrix.of fun i j => if s i && s j then A i j else (1 : Mat m R) i j

/-- The principal minor on the coordinates in `s`. -/
def mnr (s : Fin m → Bool) (A : Mat m R) : R := (blk s A).det

theorem blk_one (s : Fin m → Bool) : blk s (1 : Mat m R) = 1 := by
  ext i j; simp [blk]

@[simp] theorem mnr_one (s : Fin m → Bool) : mnr s (1 : Mat m R) = 1 := by rw [mnr, blk_one, det_one]

theorem mnr_map {R' : Type} [CommRing R'] (f : R →+* R') (s : Fin m → Bool) (A : Mat m R) :
    mnr s (A.map f) = f (mnr s A) := by
  rw [mnr, mnr, RingHom.map_det]; congr 1; ext i j
  simp only [blk, of_apply, RingHom.mapMatrix_apply, map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem blk_tt {s : Fin m → Bool} (A : Mat m R) {i j : Fin m} (hi : s i) (hj : s j) :
    blk s A i j = A i j := by simp [blk, hi, hj]
theorem blk_f {s : Fin m → Bool} (A : Mat m R) {i : Fin m} (hi : s i = false) (j : Fin m) :
    blk s A i j = (1 : Mat m R) i j := by simp [blk, hi]
theorem blk_f' {s : Fin m → Bool} (A : Mat m R) (i : Fin m) {j : Fin m} (hj : s j = false) :
    blk s A i j = (1 : Mat m R) i j := by simp [blk, hj]

/-- If `A` preserves the complement of `s` or `B` preserves `s`, minors multiply. -/
theorem blk_mul {s : Fin m → Bool} {A B : Mat m R}
    (h : (∀ i l, s i → s l = false → A i l = 0) ∨ (∀ l j, s l = false → s j → B l j = 0)) :
    blk s (A * B) = blk s A * blk s B := by
  ext i j
  rw [Matrix.mul_apply]
  cases hi : s i
  · simp only [blk_f _ hi, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
      if_true]
  cases hj : s j
  · simp only [blk_f' _ _ hj, Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, if_true]
  rw [blk_tt _ hi hj, Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  cases hl : s l
  · rw [blk_f' _ _ hl, blk_f _ hl, one_apply_ne (by rintro rfl; simp_all), zero_mul]
    rcases h with h | h
    · rw [h i l hi hl, zero_mul]
    · rw [h l j hl hj, mul_zero]
  · rw [blk_tt _ hi hl, blk_tt _ hl hj]

theorem mnr_mul {s : Fin m → Bool} {A B : Mat m R}
    (h : (∀ i l, s i → s l = false → A i l = 0) ∨ (∀ l j, s l = false → s j → B l j = 0)) :
    mnr s (A * B) = mnr s A * mnr s B := by rw [mnr, blk_mul h, det_mul]; rfl

theorem blk_diagonal (s : Fin m → Bool) (a : Fin m → R) :
    blk s (diagonal a) = diagonal fun i => if s i then a i else 1 := by
  ext i j
  by_cases e : i = j
  · subst e; simp [blk]
  · simp [blk, e]

theorem mnr_diagonal (s : Fin m → Bool) (a : Fin m → R) :
    mnr s (diagonal a) = ∏ i, if s i then a i else 1 := by
  rw [mnr, blk_diagonal, det_diagonal]

/-- The coordinates of degree at least `k`. -/
def ge (d : Fin m → ℤ) (k : ℤ) : Fin m → Bool := fun i => decide (k ≤ d i)

@[simp] theorem ge_iff {d : Fin m → ℤ} {k : ℤ} {i : Fin m} : ge d k i = true ↔ k ≤ d i := by
  simp [ge]
theorem ge_f {d : Fin m → ℤ} {k : ℤ} {i : Fin m} : ge d k i = false ↔ d i < k := by simp [ge]

end Minor

section MinorF
variable {F : Type} [Field F] {m : ℕ} {d : Fin m → ℤ}

theorem Up.mnr_mul_left {A : Mat m F} (h : Up (-d) 0 A) (k : ℤ) (B : Mat m F) :
    mnr (ge d k) (A * B) = mnr (ge d k) A * mnr (ge d k) B :=
  mnr_mul (.inl fun i l hi hl => h i l (by rw [ge_iff] at hi; rw [ge_f] at hl; simp; omega))

theorem Up.mnr_mul_right {B : Mat m F} (h : Up d 0 B) (k : ℤ) (A : Mat m F) :
    mnr (ge d k) (A * B) = mnr (ge d k) A * mnr (ge d k) B :=
  mnr_mul (.inr fun l j hl hj => h l j (by rw [ge_iff] at hj; rw [ge_f] at hl; omega))

/-- The determinant of a matrix that is diagonal modulo raising terms. -/
theorem det_of_up {A : Mat m F} {a : Fin m → F} (h : Up d 1 (A - diagonal a)) :
    A.det = ∏ i, a i := by
  have hA : ∀ i j, d i ≤ d j → A i j = diagonal a i j := fun i j e =>
    sub_eq_zero.1 (h i j (by omega))
  have hb : A.BlockTriangular fun i => OrderDual.toDual (d i) := fun i j hij => by
    have hij : d i < d j := hij
    rw [hA i j hij.le, diagonal_apply_ne _ (by rintro rfl; omega)]
  rw [hb.det, ← prod_fiberwise_of_maps_to (g := fun i => OrderDual.toDual (d i))
    (t := univ.image fun i => OrderDual.toDual (d i)) fun i _ => mem_image_of_mem _ (mem_univ i)]
  refine prod_congr rfl fun b _ => ?_
  have : A.toSquareBlock (fun i => OrderDual.toDual (d i)) b = diagonal fun i => a i.1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have e : d i = d j := hi.trans hj.symm
    simp [toSquareBlock_def, hA i j e.le, diagonal_apply]
  rw [this, det_diagonal, prod_subtype (p := fun i => OrderDual.toDual (d i) = b) _ (by simp)]

theorem mnr_of_up' {A : Mat m F} {a : Fin m → F} (h : Up d 1 (A - diagonal a))
    (s : Fin m → Bool) : mnr s A = ∏ i, if s i then a i else 1 :=
  det_of_up (d := d) fun i j e => by
    rw [← blk_diagonal, Matrix.sub_apply, sub_eq_zero]
    have := sub_eq_zero.1 (h i j e)
    simp only [blk, of_apply, this]

theorem mnr_of_up {A : Mat m F} (h : Up d 1 (A - 1)) (s : Fin m → Bool) : mnr s A = 1 := by
  rw [mnr_of_up' (d := d) (a := fun _ => 1) (by simpa using h) s]; simp

/-- Restriction to the coordinates in `s`. -/
def msk (s : Fin m → Bool) (x : Vec m F) : Vec m F := fun i => if s i then x i else 0

theorem blk_mv_f {s : Fin m → Bool} (A : Mat m F) (x : Vec m F) {i : Fin m} (hi : s i = false) :
    (blk s A *ᵥ x) i = x i := by
  conv_rhs => rw [← one_mulVec x]
  simp [mulVec, dotProduct, blk_f A hi]

theorem blk_mv {s : Fin m → Bool} (A : Mat m F) {x : Vec m F} (hx : ∀ i, s i = false → x i = 0) :
    blk s A *ᵥ x = msk s (A *ᵥ x) := by
  ext i
  cases hi : s i
  · simp [blk_mv_f A x hi, msk, hi, hx i hi]
  · simp only [msk, hi, if_true, mulVec, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    cases hj : s j
    · simp [hx j hj]
    · rw [blk_tt A hi hj]

theorem msk_upV (k : ℤ) (x : Vec m F) : UpV d k (msk (ge d k) x) := fun i e => by
  simp [msk, ge_f.2 e]

theorem upV_out {k : ℤ} {x : Vec m F} (hx : UpV d k x) : ∀ i, ge d k i = false → x i = 0 :=
  fun i e => hx i (ge_f.1 e)

theorem eq_zero_of_mnr {k : ℤ} {A : Mat m F} (hA : mnr (ge d k) A ≠ 0) {x : Vec m F}
    (hx : UpV d k x) (h : ∀ i, k ≤ d i → (A *ᵥ x) i = 0) : x = 0 := by
  refine eq_zero_of_mulVec_eq_zero hA ?_
  rw [blk_mv A (upV_out hx)]
  ext i
  by_cases e : k ≤ d i
  · simp [msk, e, h i e]
  · simp [msk, e]

theorem exists_of_mnr {k : ℤ} {A : Mat m F} (hA : mnr (ge d k) A ≠ 0) (z : Vec m F) :
    ∃ x, UpV d k x ∧ ∀ i, k ≤ d i → (A *ᵥ x) i = z i := by
  set y := (blk (ge d k) A)⁻¹ *ᵥ msk (ge d k) z
  have hy : blk (ge d k) A *ᵥ y = msk (ge d k) z := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit hA), one_mulVec]
  have hy' : UpV d k y := fun i e => by
    rw [← blk_mv_f A y (ge_f.2 e), hy, msk_upV k z i e]
  refine ⟨y, hy', fun i e => ?_⟩
  rw [blk_mv A (upV_out hy')] at hy
  simpa [msk, e] using congrFun hy i

/-- A subspace stable under a diagonal operator and transverse to the low degrees lies in the
high degrees. -/
theorem upV_of_stable [CharZero F] (W : Submodule F (Vec m F))
    (hW : ∀ w ∈ W, (fun i => (d i : F) * w i) ∈ W)
    (h0 : ∀ w ∈ W, (∀ i, 1 ≤ d i → w i = 0) → w = 0) {w : Vec m F} (hw : w ∈ W) : UpV d 1 w := by
  classical
  suffices ∀ (n : ℕ) (w : Vec m F), w ∈ W → ((univ.filter fun i => w i ≠ 0).image d).card ≤ n →
      UpV d 1 w from this _ w hw le_rfl
  intro n
  induction n with
  | zero =>
    intro w _ hn i _
    by_contra hi
    exact absurd hn (not_le.2 (card_pos.2 ⟨d i, mem_image_of_mem _ (by simp [hi])⟩))
  | succ n ih =>
    intro w hw hn i hi
    by_contra hwi
    refine hwi (congrFun (h0 w hw fun j hj => ?_) i)
    by_contra hwj
    let w' : Vec m F := (fun i => (d i : F) * w i) - (d j : F) • w
    have hw' : ∀ l, w' l = ((d l - d j : ℤ) : F) * w l := fun l => by simp [w']; ring
    have := ih w' (W.sub_mem (hW w hw) (W.smul_mem _ hw)) (by
      refine Nat.le_of_lt_succ ((card_lt_card (t := (univ.filter fun i => w i ≠ 0).image d)
        ⟨fun a ha => ?_, fun hsub => ?_⟩).trans_le hn)
      · obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
        have ha2 := (mem_filter.1 ha').2
        rw [hw'] at ha2
        exact mem_image_of_mem _ (by simp [right_ne_zero_of_mul ha2])
      · obtain ⟨a, ha, e⟩ := mem_image.1 (hsub (mem_image_of_mem d
          (show j ∈ univ.filter fun i => w i ≠ 0 by simp [hwj])))
        simp [hw', e] at ha) i hi
    rw [hw'] at this
    exact hwi ((mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (by omega)))

/-- A diagonal-plus-raising operator on the positive degrees with a zero diagonal entry is
singular. -/
theorem exists_ker_of_up {A : Mat m F} {a : Fin m → F} (hA : Up d 1 (A - diagonal a))
    {i : Fin m} (hi : 1 ≤ d i) (ha : a i = 0) : ∃ x, UpV d 1 x ∧ x ≠ 0 ∧ A *ᵥ x = 0 := by
  have hdet : mnr (ge d 1) A = 0 := by
    rw [mnr_of_up' hA]; exact prod_eq_zero (mem_univ i) (by simp [hi, ha])
  obtain ⟨x, hx, e⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hx' : UpV d 1 x := fun l hl => by rw [← blk_mv_f A x (ge_f.2 hl), e]; rfl
  rw [blk_mv A (upV_out hx')] at e
  refine ⟨x, hx', hx, funext fun l => ?_⟩
  by_cases hl : 1 ≤ d l
  · simpa [msk, hl] using congrFun e l
  · have h1 : Up d 0 A := by
      simpa using (hA.mono zero_le_one).add (show Up d 0 (diagonal a) from fun p q h =>
        diagonal_apply_ne _ (by rintro rfl; omega))
    exact (h1.mv hx') l (by omega)

end MinorF

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F} {μ : Fin X.S.r → ℤ}

theorem upV_neg_iff {k : ℤ} {x : Vec X.D F} : UpV (X.dl (-μ)) k x ↔ ∀ i, -k < X.dl μ i → x i = 0 := by
  rw [X.dl_neg]; exact forall_congr' fun i => by simp only [Pi.neg_apply]; exact imp_congr_left (by omega)

theorem up_neg {k : ℤ} {A : Mat X.D F} (h : Up (X.dl (-μ)) k A) : Up (-X.dl μ) k A := by
  rwa [X.dl_neg] at h

theorem upV_sub_cart {x : Vec X.D F} (hx : UpV (X.dl μ) 0 x) (hμ : Rgl X.S μ) :
    UpV (X.dl μ) 1 (x - P.R.cart (cc x)) := upV_iff.2 ⟨.inr (by
      ext j; have := congrFun (P.cc_cart (cc x)) j; simp only [cc] at *; simp [this]),
    fun i hi => by
      have := hμ i
      simp [rc, P.cart_apply, show x (X.ix (.inr i)) = 0 from (upV_iff.1 hx).2 i (by omega)]⟩

variable (P) in
theorem ac_E_sub {k k' : ℤ} (hk : 1 ≤ k) {y x : Vec X.D F} (hy : UpV (X.dl μ) k y)
    (hx : UpV (X.dl μ) k' x) : UpV (X.dl μ) (k + 1 + k') (ac (P.E y) x - x - br P.c y x) := by
  have hy1 := hy.mono hk
  have := ((P.up_ad hy1).exp_sub' (P.up_ad hy)).mv hx
  rwa [sub_mulVec, sub_mulVec, one_mulVec, ad_mulVec, ← coe_E_snd (P.nil_of_upV hy1)] at this

/-- A regular element of the Borel subalgebra is conjugate into the Cartan subalgebra. -/
theorem exists_U_conj {t : Fin X.S.r → F} (ht : ∀ i, 0 < dg X.S μ i → X.S.ev t i ≠ 0)
    {x : Vec X.D F} (hx : UpV (X.dl μ) 1 x) : ∃ u ∈ P.U μ, ac u (P.R.cart t + x) = P.R.cart t := by
  suffices ∀ (n : ℕ) (k : ℤ), 1 ≤ k → bnd (X.dl μ) ≤ k + n → ∀ x, UpV (X.dl μ) k x →
      ∃ u ∈ P.U μ, ac u (P.R.cart t + x) = P.R.cart t from
    this (bnd (X.dl μ)) 1 le_rfl (by omega) x hx
  intro n
  induction n with
  | zero => intro k _ hk x hx; exact ⟨1, one_mem _, by simp [hx.eq_zero (by simpa using hk)]⟩
  | succ n ih =>
    intro k hk hn x hx
    let y : Vec X.D F := fun l => x l / evc t l
    have hy : UpV (X.dl μ) k y := fun l e => by simp [y, hx l e]
    have hbr : br P.c y (P.R.cart t) = -x := by
      refine funext (X.ix_ind (fun j => ?_) fun i => ?_)
      · rw [br_cart_apply', Pi.neg_apply, hx _ (by rw [X.dl_inl]; omega)]; simp
      · rw [br_cart_apply', Pi.neg_apply, evc_inr]
        by_cases e : X.dl μ (X.ix (.inr i)) < k
        · simp [y, hx _ e]
        · rw [X.dl_inr] at e
          simp only [y, evc_inr]; rw [mul_div_cancel₀ _ (ht i (by omega))]
    have h1 := P.ac_E_sub hk hy (P.upV_cart t μ)
    have h2 := (P.up_ad hy).exp_sub (by omega) |>.mv hx
    rw [sub_mulVec, one_mulVec, ← coe_E_snd (P.nil_of_upV (hy.mono hk))] at h2
    have h3 : UpV (X.dl μ) (k + 1) (ac (P.E y) (P.R.cart t + x) - P.R.cart t) := by
      convert (h1.mono (c' := k + 1) (by omega)).add (h2.mono (by omega)) using 1
      rw [hbr, ac_add]; change _ = _ + (ac (P.E y) x - x); abel
    obtain ⟨u, hu, e⟩ := ih (k + 1) (by omega) (by push_cast at hn; omega) _ h3
    exact ⟨u * P.E y, mul_mem hu (E_mem_U (hy.mono hk)), by rw [add_sub_cancel] at e; rwa [ac_mul]⟩

/-- The action of `U` on a regular element is free. -/
theorem eq_one_of_ac_cart {t : Fin X.S.r → F} (ht : ∀ i, 0 < dg X.S μ i → X.S.ev t i ≠ 0)
    {u : Pr X F} (hu : u ∈ P.U μ) (h : ac u (P.R.cart t) = P.R.cart t) : u = 1 := by
  obtain ⟨y, hy, rfl⟩ := hu
  suffices ∀ (n : ℕ) (k : ℤ), 1 ≤ k → bnd (X.dl μ) ≤ k + n → UpV (X.dl μ) k y → y = 0 by
    rw [this (bnd (X.dl μ)) 1 le_rfl (by omega) hy, E_zero]
  intro n
  induction n with
  | zero => intro k _ hk hy; exact hy.eq_zero (by simpa using hk)
  | succ n ih =>
    intro k hk hn hy
    refine ih (k + 1) (by omega) (by push_cast at hn; omega) fun l hl => ?_
    by_cases e : X.dl μ l < k
    · exact hy l e
    obtain ⟨j | i, rfl⟩ := X.ix.surjective l
    · exact hy _ (by rw [X.dl_inl]; omega)
    have := P.ac_E_sub hk hy (P.upV_cart t μ) _ (show X.dl μ (X.ix (.inr i)) < k + 1 + 0 by omega)
    rw [h, sub_self, zero_sub, Pi.neg_apply, br_cart_apply', evc_inr, neg_neg] at this
    rw [X.dl_inr] at e
    exact (mul_eq_zero.1 this).resolve_left (ht i (by omega))

theorem ev_H_ne (hμ : Rgl X.S μ) (i : Fin X.S.m) : X.S.ev (cst F (X.S.C *ᵥ μ)) i ≠ 0 := by
  rw [ev_H]; exact Int.cast_ne_zero.2 (hμ i)

theorem nc_of_ac {u : Pr X F} (hu : u ∈ P.Nrm) {t t' : Fin X.S.r → F} (ht' : ∀ i, X.S.ev t' i ≠ 0)
    (h : ac u (P.R.cart t) = P.R.cart t') : P.NC u := ⟨hu, fun s => ⟨_, P.eq_cart' fun i => by
  have := P.R.eq_cart_of_br ht' (x := ac u (P.R.cart s)) (by
    rw [← h, ← ac_br hu, P.R.br_cart_cart, ac_zero])
  rw [this]; exact P.cart_apply _ _⟩⟩

end Rep

/-- The test for the big cell of `μ`. -/
def Dat.big {R : Type} [CommRing R] (X : Dat) (μ : Fin X.S.r → ℤ) (A : Mat X.D R) : R :=
  mnr (ge (X.dl μ) 1) A * mnr (ge (X.dl μ) 0) A

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F} {μ : Fin X.S.r → ℤ}

/-- **Gauss decomposition.** An element passing the test factors as an element of the opposite
unipotent group, an element normalizing the Cartan subalgebra and preserving the positive
degrees, and an element of the unipotent group. -/
theorem gauss (hμ : Rgl X.S μ) {g : Pr X F} (hg : g ∈ P.Nrm) (hb : X.big μ (g.2 : Mat X.D F) ≠ 0) :
    ∃ v ∈ P.U (-μ), ∃ w ∈ P.U μ, P.NC (v * g * w) ∧
      ∀ x, UpV (X.dl μ) 1 x → UpV (X.dl μ) 1 (ac (v * g * w) x) := by
  obtain ⟨b1, b0⟩ := mul_ne_zero_iff.1 hb
  obtain ⟨y, hy, e⟩ := exists_of_mnr b0 (P.H μ)
  obtain ⟨v, hv, ev⟩ := exists_U_conj (P := P) (μ := -μ) (fun i _ => ev_H_ne hμ i)
    (x := ac g y - P.H μ) (upV_neg_iff.2 fun i hi => by
      rw [Pi.sub_apply, sub_eq_zero]; exact e i (by omega))
  have ev' : ac (v * g) y = P.H μ := by
    rw [ac_mul]; rwa [← H, add_sub_cancel] at ev
  have hg1 : v * g ∈ P.Nrm := mul_mem (U_le_Nrm hv) hg
  have hup : ∀ x, UpV (X.dl μ) 1 x → UpV (X.dl μ) 1 (ac (v * g) x) := fun x hx => by
    refine upV_of_stable ((upS (X.dl μ) 1).map (toLin' ((v * g).2 : Mat X.D F))) ?_ ?_ ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨br P.c y x, (P.upV_br hy hx).mono (by omega), ?_⟩
      change ac (v * g) _ = _
      rw [ac_br hg1, ev']; exact funext (P.br_H μ _)
    · rintro _ ⟨x, hx, rfl⟩ h0
      change ac (v * g) x = 0
      have h1 : UpV (X.dl (-μ)) 0 (ac (v * g) x) := upV_neg_iff.2 fun i hi => h0 i (by omega)
      have h2 := upV_neg_iff.1 (upV_ac (inv_mem hv) h1)
      rw [ac_mul, ac_inv_ac] at h2
      rw [eq_zero_of_mnr b1 hx fun i hi => h2 i (by omega), ac_zero]
  have ht : ∀ i, X.S.ev (cc y) i ≠ 0 := by
    have pos : ∀ i, 0 < dg X.S μ i → X.S.ev (cc y) i ≠ 0 := fun i hi e0 => by
      have hA : Up (X.dl μ) 1 (ad P.c y - diagonal (evc (cc y))) := by
        have := P.up_ad (upV_sub_cart (P := P) hy hμ)
        rwa [show ad P.c (y - P.R.cart (cc y)) = ad P.c y - ad P.c (P.R.cart (cc y)) from
          map_sub (adL P.c) _ _, P.R.ad_cart, dg_eq] at this
      obtain ⟨x, hx, hx0, e1⟩ := exists_ker_of_up hA (i := X.ix (.inr i))
        (by rw [X.dl_inr]; exact hi) (by rw [evc_inr, e0])
      rw [ad_mulVec] at e1
      have e2 := ac_br hg1 y x
      rw [e1, ac_zero, ev'] at e2
      refine hx0 (ac_inj (v * g) (Eq.trans (funext fun l => ?_) (ac_zero _).symm))
      by_cases hl : X.dl μ l < 1
      · exact hup x hx l hl
      · have := congrFun e2 l
        rw [br_H] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 (by omega))
    intro i
    rcases lt_or_gt_of_ne (hμ i) with h | h
    · have := pos (X.S.neg i) (by rw [dg_neg]; omega)
      rwa [X.S.ev_neg, neg_ne_zero] at this
    · exact pos i h
  obtain ⟨w, hw, ew⟩ := exists_U_conj (fun i _ => ht i) (upV_sub_cart (P := P) hy hμ)
  rw [add_sub_cancel] at ew
  refine ⟨v, hv, w⁻¹, inv_mem hw, nc_of_ac (mul_mem hg1 (U_le_Nrm (inv_mem hw)))
    (ev_H_ne hμ) (t := cc y) ?_, fun x hx => ?_⟩
  · rw [ac_mul, ← ew, ac_inv_ac, ev']; rfl
  · rw [ac_mul]; exact hup _ (upV_ac (inv_mem hw) hx)

theorem big_one : X.big μ (1 : Mat X.D F) = 1 := by simp [Dat.big]

omit [CharZero F] in
theorem up0 {m : ℕ} {d : Fin m → ℤ} {A : Mat m F} (h : Up d 1 (A - 1)) : Up d 0 A := by
  simpa using (h.mono zero_le_one).add Up.one

theorem mnr_U_left {v : Pr X F} (hv : v ∈ P.U (-μ)) (k : ℤ) (A : Mat X.D F) :
    mnr (ge (X.dl μ) k) ((v.2 : Mat X.D F) * A) = mnr (ge (X.dl μ) k) A := by
  rw [Up.mnr_mul_left (up0 (up_neg (up_U_snd hv))), mnr_of_up (up_U_snd hv), one_mul]

theorem mnr_U_right {w : Pr X F} (hw : w ∈ P.U μ) (k : ℤ) (A : Mat X.D F) :
    mnr (ge (X.dl μ) k) (A * (w.2 : Mat X.D F)) = mnr (ge (X.dl μ) k) A := by
  rw [Up.mnr_mul_right (up0 (up_U_snd hw)), mnr_of_up (up_U_snd hw), mul_one]

theorem big_mul {v w : Pr X F} (hv : v ∈ P.U (-μ)) (hw : w ∈ P.U μ) (g : Pr X F) :
    X.big μ ((v * g * w).2 : Mat X.D F) = X.big μ (g.2 : Mat X.D F) := by
  simp only [Dat.big, Prod.snd_mul, Units.val_mul, mnr_U_right hw, mnr_U_left hv]

/-- An element of `U` normalizing the Cartan subalgebra is trivial. -/
theorem NC.eq_one (hμ : Rgl X.S μ) {u : Pr X F} (h : P.NC u) (hu : u ∈ P.U μ) : u = 1 := by
  refine eq_one_of_ac_cart (fun i _ => ev_H_ne hμ i) hu (sub_eq_zero.1 ?_)
  obtain ⟨t, e⟩ := h.2 (cst F (X.S.C *ᵥ μ))
  have := upV_ac_sub hu (P.upV_cart (cst F (X.S.C *ᵥ μ)) μ)
  rw [e] at this ⊢
  refine ext_c (funext fun j => this _ (by rw [X.dl_inl]; omega)) fun i => ?_
  simp [rc, P.cart_apply]

/-- Uniqueness of the Gauss decomposition. -/
theorem gauss_unique (hμ : Rgl X.S μ) {v v' w w' g g' : Pr X F} (hv : v ∈ P.U (-μ))
    (hv' : v' ∈ P.U (-μ)) (hw : w ∈ P.U μ) (hw' : w' ∈ P.U μ) (hg : P.NC g) (hg' : P.NC g')
    (hup : ∀ x, UpV (X.dl μ) 1 x → UpV (X.dl μ) 1 (ac g x))
    (e : v * g * w = v' * g' * w') : v = v' ∧ g = g' ∧ w = w' := by
  have e1 : g' = v'⁻¹ * v * g * (w * w'⁻¹) := by
    calc g' = v'⁻¹ * (v' * g' * w') * w'⁻¹ := by group
      _ = _ := by rw [← e]; group
  have ha := mul_mem (inv_mem hv') hv
  have hb := mul_mem hw (inv_mem hw')
  set t0 := cst F (X.S.C *ᵥ μ)
  obtain ⟨t, et⟩ := hg.2 t0
  obtain ⟨t', et'⟩ := hg'.2 t0
  rw [e1, ac_mul, ac_mul] at et'
  set x := ac (w * w'⁻¹) (P.R.cart t0) - P.R.cart t0 with hx
  have x1 : UpV (X.dl μ) 1 x := upV_ac_sub hb (P.upV_cart _ μ)
  have x2 := upV_ac_sub (inv_mem ha) (P.upV_cart t' (-μ))
  rw [← et', ac_inv_ac, et', ← sub_add_cancel (ac (w * w'⁻¹) _) (P.R.cart t0), ← hx, ac_add,
    et] at x2
  have x0 : ac g x = 0 := funext fun l => by
    by_cases hl : X.dl μ l < 1
    · exact hup x x1 l hl
    have := x2 l (by rw [X.dl_neg]; simp; omega)
    have c0 : ∀ s, P.R.cart s l = 0 := fun s => P.upV_cart s (-μ) l (by rw [X.dl_neg]; simp; omega)
    simpa [c0] using this
  have hb1 : w * w'⁻¹ = 1 := eq_one_of_ac_cart (fun i _ => ev_H_ne hμ i) hb
    (sub_eq_zero.1 (ac_inj g (x0.trans (ac_zero _).symm)))
  rw [hb1, mul_one] at e1
  have ha1 : v'⁻¹ * v = 1 := NC.eq_one hμ.neg (by
    rw [← mul_inv_cancel_right (v'⁻¹ * v) g, ← e1]; exact hg'.mul hg.inv) ha
  rw [ha1, one_mul] at e1
  exact ⟨(inv_mul_eq_one.1 ha1).symm, e1.symm, mul_inv_eq_one.1 hb1⟩

end Rep

end

end LieArith.Cv
