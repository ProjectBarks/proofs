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

public import ThinPart.LevelTheory.Ultra
public import ThinPart.LieArith.Reg

@[expose] public section

set_option linter.all false

/-!
# Tori with walls in large characteristic

Over an algebraically closed field of large characteristic, the centralizer of an automorphism
passing `LieArith.regTest` is abelian and carries `D * D` walls, cut out by commutation with
fixed matrices, such that elements off the walls are conjugated into the centralizer by
boundedly many cosets.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Finset Matrix Filter ThinPart Module
open LieArith (hgram hank map_hgram regTest regTest_map lproj SBr RSys RFr DBas autGroup monoM)

noncomputable section

/-! ### Pinning the number of roots -/

section Rank
variable {D : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- The Hankel determinant of size `k` of a generic adjoint operator. -/
def genH (c : Bracket D R) (k : ℕ) : MvPolynomial (Fin D) R :=
  hgram k (ad (c.map MvPolynomial.C) MvPolynomial.X)

theorem eval_genH (c : Bracket D R) (k : ℕ) (x : Vec D R) :
    MvPolynomial.eval x (genH c k) = hgram k (ad c x) := by
  rw [genH, map_hgram, ← LieArith.ad_map]
  congr 2
  · ext i j l; simp [Bracket.map]
  · ext i; simp

theorem map_genH (f : R →+* S) (c : Bracket D R) (k : ℕ) :
    MvPolynomial.map f (genH c k) = genH (c.map f) k := by
  rw [genH, genH, map_hgram, ← LieArith.ad_map]
  congr 2
  · ext i j l; simp [Bracket.map]
  · ext i; simp

/-- No adjoint operator has more than `m + 1` distinct eigenvalues. -/
def NoMore (c : Bracket D R) (m : ℕ) : Prop :=
  ∀ k : Fin (D + 2), m + 1 < k → ∀ x, hgram k (ad c x) = 0

/-- The same as polynomial identities. -/
def NoMoreP (c : Bracket D R) (m : ℕ) : Prop := ∀ k : Fin (D + 2), m + 1 < k → genH c k = 0

theorem NoMoreP.map (f : R →+* S) {c : Bracket D R} {m : ℕ} (h : NoMoreP c m) :
    NoMoreP (c.map f) m := fun k hk => by rw [← map_genH, h k hk, map_zero]

theorem NoMoreP.of_map (f : R →+* S) (hf : Function.Injective f) {c : Bracket D R} {m : ℕ}
    (h : NoMoreP (c.map f) m) : NoMoreP c m := fun k hk =>
  MvPolynomial.map_injective f hf (by rw [map_genH, h k hk, map_zero])

theorem NoMoreP.noMore {c : Bracket D R} {m : ℕ} (h : NoMoreP c m) : NoMore c m :=
  fun k hk x => by rw [← eval_genH, h k hk, map_zero]

theorem NoMore.poly [IsDomain R] [Infinite R] {c : Bracket D R} {m : ℕ} (h : NoMore c m) :
    NoMoreP c m := fun k hk => MvPolynomial.funext fun x => by rw [eval_genH, h k hk x, map_zero]

/-- Invertible automorphisms. -/
def Aut (c : Bracket D R) (g : Mat D R) : Prop := PreservesBracket c g ∧ IsUnit g

/-- `u` conjugates `t` into the centralizer of `g`. -/
def Into (g t u : Mat D R) : Prop := u * t * u⁻¹ * g = g * (u * t * u⁻¹)

/-- `u` and `u'` lie in the same coset of the centralizer of `g`. -/
def SameC (g u u' : Mat D R) : Prop := u⁻¹ * u' * g = g * (u⁻¹ * u')

/-- The centralizer of `g` with its walls. -/
def Walls (c : Bracket D R) (g : Mat D R) : Prop :=
  (∀ t t', Aut c t → Aut c t' → t * g = g * t → t' * g = g * t' → t * t' = t' * t) ∧
  ∃ X : Fin (D * D) → Mat D R, (∀ i, g * X i ≠ X i * g) ∧
    ∀ t, Aut c t → t * g = g * t → (∀ i, t * X i ≠ X i * t) →
      ∀ u : Fin (D.factorial + 1) → Mat D R, (∀ i, Aut c (u i) ∧ Into g t (u i)) →
        ∃ i j, i ≠ j ∧ SameC g (u i) (u j)

end Rank

/-! ### Characteristic zero -/

section Char0
open LieAlgebra LieSubalgebra
variable {D : ℕ} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

theorem nr_le (B : SBr D K) {x : Vec D K} {k : ℕ} (h : hgram k (ad B.c x) ≠ 0) :
    k ≤ B.nr + 1 := by
  have h1 := LieArith.finrank_add_le (LieAlgebra.ad K (LieArith.LieOf B)
    ((LieArith.LieOf.vec B).symm x)) (m := k)
    (by rw [LieArith.LieOf.ad_eq]; rwa [LieArith.hgram_eq_egram] at h)
  have h2 : finrank K (LieArith.LieOf B) = D := finrank_fin_fun K
  have h3 := rank_le_finrank_engel K ((LieArith.LieOf.vec B).symm x)
  rw [h2] at h1
  change finrank K (engel K ((LieArith.LieOf.vec B).symm x)) + _ ≤ _ at h1
  unfold SBr.nr SBr.rk
  omega

theorem noMore_nr (B : SBr D K) : NoMore B.c B.nr := fun k hk x => by
  by_contra h; have := nr_le B h; omega

theorem nr_eq (B : SBr D K) (hD : 0 < D) {m : ℕ} (hm : NoMore B.c m) {x : Vec D K}
    (hx : hgram (m + 1) (ad B.c x) ≠ 0) : B.nr = m := by
  have h1 := nr_le B hx
  obtain ⟨S, R, hr, hm'⟩ := LieArith.exists_rfr B
  have h2 := (R.hgram_gen (hr ▸ SBr.rk_pos hD)).1
  have h3 : B.nr ≤ D := Nat.sub_le _ _
  rw [hm'] at h2
  by_contra hne
  exact h2 (hm ⟨B.nr + 1, by omega⟩ (by simp; omega) _)

omit [CharZero K] [IsAlgClosed K] in
theorem mu_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (B : DBas ι D K) (a b : ι)
    (x : Vec D K) : vecMulVec (B.v a) (B.w b) *ᵥ x = B.co b x • B.v a := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]; rfl

omit [CharZero K] [IsAlgClosed K] in
theorem mu_comm {ι : Type} [Fintype ι] [DecidableEq ι] (B : DBas ι D K) (d : ι → K) (a b : ι) :
    B.dg d * vecMulVec (B.v a) (B.w b) = vecMulVec (B.v a) (B.w b) * B.dg d ↔ d a = d b := by
  constructor
  · intro h
    have := congrArg (fun M => B.co a (M *ᵥ B.v b)) h
    simpa [← mulVec_mulVec, mu_mulVec] using this
  · intro h
    refine B.mat_ext fun e => ?_
    simp only [← mulVec_mulVec, mu_mulVec, mulVec_smul, B.dg_v, map_smul, smul_smul,
      B.co_v, smul_eq_mul]
    by_cases he : b = e
    · subst he; simp [h]
    · simp [he]

omit [CharZero K] [IsAlgClosed K] in
theorem exists_aut {c : Bracket D K} {g : Mat D K} (h : Aut c g) :
    ∃ u : (Mat D K)ˣ, u ∈ autGroup c ∧ (u : Mat D K) = g := ⟨h.2.unit, h.1, rfl⟩

omit [CharZero K] [IsAlgClosed K] in
theorem m_pos {S : RSys} (hr : 0 < S.r) : 0 < S.m := (S.s ⟨0, hr⟩).pos

omit [CharZero K] [IsAlgClosed K] in
theorem cls_iff {S : RSys} {z : Fin S.r → Kˣ} (hz : RFr.SReg (S := S) z) (a b : S.Ix) :
    ((RFr.tor z a : Kˣ) : K) = RFr.tor z b ↔ S.cls a = S.cls b := by
  refine ⟨fun h => ?_, fun h => by rw [RFr.tor, RFr.tor, S.wt_eq_of_cls h]⟩
  have h := Units.ext h
  rcases a with a | a <;> rcases b with b | b
  · rfl
  · exact absurd (h.symm.trans (RFr.tor_inl z a)) (hz.2 b)
  · exact absurd (h.trans (RFr.tor_inl z b)) (hz.2 a)
  · exact congrArg some (hz.1 h)

omit [CharZero K] [IsAlgClosed K] in
theorem sreg_of_cls {S : RSys} (hr : 0 < S.r) {z : Fin S.r → Kˣ}
    (h : ∀ a b : S.Ix, ((RFr.tor z a : Kˣ) : K) = RFr.tor z b → S.cls a = S.cls b) :
    RFr.SReg (S := S) z :=
  ⟨fun i j e => Option.some.inj (h (.inr i) (.inr j) (congrArg Units.val e)),
    fun i e => by simpa [RSys.cls] using h (.inr i) (.inl ⟨0, hr⟩) (by simp [show LieArith.mono z (S.A i) = 1 from e])⟩

omit [IsAlgClosed K] in
theorem sreg_conj {S : RSys} {c : Bracket D K} (R : RFr S c) (hr : 0 < S.r)
    {w w' : Fin S.r → Kˣ} (hw : RFr.SReg (S := S) w) {u : (Mat D K)ˣ}
    (hu : u * R.T w = R.T w' * u) : RFr.SReg (S := S) w' := by
  have e : hgram (S.m + 1) (R.T w' : Mat D K) = hgram (S.m + 1) (R.T w : Mat D K) := by
    unfold hgram
    congr 1; funext k
    have : R.T w' ^ k = u * R.T w ^ k * u⁻¹ := by
      rw [← conj_pow, hu, mul_inv_cancel_right]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, this, Units.val_mul,
      Units.val_mul, trace_units_conj]
  have h1 := (R.hgram_T_iff hr w).2 hw
  rw [← e] at h1
  exact (R.hgram_T_iff hr w').1 h1

omit [CharZero K] [IsAlgClosed K] in
theorem T_comm {S : RSys} {c : Bracket D K} (R : RFr S c) (z : Fin S.r → Kˣ) (a b : S.Ix) :
    (R.T z : Mat D K) * vecMulVec (R.v a) (R.w b) = vecMulVec (R.v a) (R.w b) * R.T z ↔
      ((RFr.tor z a : Kˣ) : K) = RFr.tor z b := mu_comm R.toDBas _ a b

theorem walls_of_charZero {c : Bracket D K} (hc : IsSemisimple c) (hD : 0 < D) {m : ℕ}
    (hm : NoMore c m) {g : Mat D K} (hg0 : Aut c g) (ht : regTest c m g ≠ 0) : Walls c g := by
  classical
  obtain rfl := nr_eq ⟨c, hc⟩ hD hm (mul_ne_zero_iff.1 ht).1
  obtain ⟨g, hg, e⟩ := exists_aut hg0
  subst e
  obtain ⟨S, R, z, hr, -, hz, rfl⟩ := LieArith.exists_rfr_of_regTest (B := ⟨c, hc⟩) hD hg ht
  have hr0 : 0 < S.r := hr ▸ SBr.rk_pos (B := ⟨c, hc⟩) hD
  have cen : ∀ t : (Mat D K)ˣ, t ∈ autGroup c → (t : Mat D K) * R.T z = R.T z * t →
      ∃ w, R.T w = t := fun t ht e => R.mem_range_T hc hz ht (Units.ext e)
  refine ⟨fun t t' ht ht' e e' => ?_, ?_⟩
  · obtain ⟨t, ht1, rfl⟩ := exists_aut ht
    obtain ⟨t', ht2, rfl⟩ := exists_aut ht'
    obtain ⟨w, rfl⟩ := cen t ht1 e
    obtain ⟨w', rfl⟩ := cen t' ht2 e'
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, mul_comm]
  have hcard : Fintype.card (S.Ix × S.Ix) = D * D := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, R.card_eq]
  let eq := Fintype.equivFinOfCardEq hcard
  let pr : Fin (D * D) → S.Ix × S.Ix := fun i =>
    if S.cls (eq.symm i).1 = S.cls (eq.symm i).2 then (.inl ⟨0, hr0⟩, .inr ⟨0, m_pos hr0⟩)
    else eq.symm i
  have hpr : ∀ i, S.cls (pr i).1 ≠ S.cls (pr i).2 := fun i => by
    simp only [pr]; split_ifs with h
    exacts [by simp [RSys.cls], h]
  refine ⟨fun i => vecMulVec (R.v (pr i).1) (R.w (pr i).2), fun i h =>
    hpr i ((cls_iff hz _ _).1 ((T_comm R _ _ _).1 h)), fun t ht e hX u hu => ?_⟩
  obtain ⟨t, ht1, rfl⟩ := exists_aut ht
  obtain ⟨w, rfl⟩ := cen t ht1 e
  have hw : RFr.SReg (S := S) w := sreg_of_cls hr0 fun a b hab => by
    by_contra hne
    refine hX (eq (a, b)) ((T_comm R _ _ _).2 ?_)
    simpa [pr, hne] using hab
  choose U hU hUe using fun i => exists_aut (hu i).1
  have hinto : ∀ i, ∃ w', RFr.SReg (S := S) w' ∧ U i * R.T w = R.T w' * U i := fun i => by
    have h := (hu i).2
    rw [← hUe i, Into, ← coe_units_inv, ← Units.val_mul, ← Units.val_mul] at h
    obtain ⟨w', e'⟩ := cen _ (mul_mem (mul_mem (hU i) (R.T_mem hc w)) (inv_mem (hU i))) h
    have e'' : U i * R.T w = R.T w' * U i := by rw [e', inv_mul_cancel_right]
    exact ⟨w', sreg_conj R hr0 hw e'', e''⟩
  choose W hW hWe using hinto
  let π : Fin (D.factorial + 1) → Equiv.Perm (Fin S.m) := fun i =>
    (R.trOf hw (hW i) (hU i) (hWe i)).perm
  obtain ⟨i, j, hij, eπ⟩ := Fintype.exists_ne_map_eq_of_card_lt π (by
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    have := R.card_eq
    exact Nat.lt_succ_of_le (Nat.factorial_le (by omega)))
  refine ⟨i, j, hij, ?_⟩
  have h1 := R.conj_T hc hw (hW i) (hU i) (hWe i) z
  have h2 := R.conj_T hc hw (hW j) (hU j) (hWe j) z
  change _ = R.T (fun l => monoM S.A z ((π i).symm (S.s l))) * _ at h1
  change _ = R.T (fun l => monoM S.A z ((π j).symm (S.s l))) * _ at h2
  rw [eπ] at h1
  have h3 : (U i)⁻¹ * U j * R.T z = R.T z * ((U i)⁻¹ * U j) := by
    refine mul_left_cancel (a := U i) ?_
    rw [← mul_assoc (U i), ← mul_assoc (U i), mul_inv_cancel, one_mul, h2, ← mul_assoc, h1,
      mul_assoc, mul_inv_cancel_left]
  rw [← hUe i, ← hUe j, SameC, ← coe_units_inv]
  exact congrArg Units.val h3

end Char0

/-! ### Transfer -/

/-- The polynomial with given coefficients. -/
def polOf {F : Type} [Field F] {k : ℕ} (a : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)

theorem eval_polOf {F : Type} [Field F] {k : ℕ} (a : Fin k → F) (x : F) :
    (polOf a).eval x = ∑ i : Fin k, a i * x ^ (i : ℕ) := by
  simp [polOf, Polynomial.eval_finsetSum]

theorem coeff_polOf {F : Type} [Field F] {k : ℕ} (a : Fin k → F) (j : ℕ) :
    (polOf a).coeff j = if h : j < k then a ⟨j, h⟩ else 0 := by
  simp only [polOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single ⟨j, h⟩ (fun i _ hi => ite_eq_right fun e => hi (Fin.ext e.symm))
      (by simp)]
    simp
  · exact sum_eq_zero fun i _ => ite_eq_right fun e => h (by rw [e]; exact i.2)

theorem exists_root_polOf {F : Type} [Field F] [IsAlgClosed F] {k : ℕ} (hk : 0 < k)
    (a : Fin (k + 1) → F) (ha : a (Fin.last k) = 1) : ∃ x, (polOf a).eval x = 0 := by
  have h1 : (polOf a).coeff k = 1 := by rw [coeff_polOf, dite_eq_left (Nat.lt_succ_self k)]; exact ha
  have h2 : (polOf a).natDegree = k := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
      rw [coeff_polOf, dite_eq_right (by omega)]) (by simp [h1])
  exact IsAlgClosed.exists_root _ (by
    rw [Polynomial.degree_eq_natDegree (fun e => by simp [e] at h1), h2]; exact_mod_cast hk.ne')

namespace UP
variable {W : UP} {D : ℕ}

theorem isAlgClosed (h : W.Ev fun n => IsAlgClosed (W.F n)) : IsAlgClosed W.K :=
  IsAlgClosed.of_exists_root _ fun p hp hirr => by
    obtain ⟨a, ha⟩ := v_surj (W := W) fun i : Fin (p.natDegree + 1) => p.coeff i
    have hlast : W.Ev fun n => a n (Fin.last _) = 1 := by
      have : W.π (fun n => a n (Fin.last _)) = W.π 1 := by
        rw [← v_apply, ha, map_one]; exact hp
      exact eq_iff.1 this
    obtain ⟨x, hx⟩ := ev_ex (P := fun n x => (polOf (a n)).eval x = 0)
      ((h.and hlast).mono fun n hn => @exists_root_polOf _ _ hn.1 _ hirr.natDegree_pos _ hn.2)
    refine ⟨W.π x, ?_⟩
    have := zero_iff.2 hx
    simp only [eval_polOf, π_sum, π_mul, π_pow, ← v_apply, ha] at this
    rwa [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]

theorem m_ne {a b : ∀ n, Mat D (W.F n)} :
    W.m D a ≠ W.m D b ↔ W.Ev fun n => a n ≠ b n := by
  rw [Ne, m_eq, ← Ultrafilter.eventually_not]

theorem aut_iff (c : ∀ n, Bracket D (W.F n)) (a : ∀ n, Mat D (W.F n)) :
    Aut (W.b c) (W.m D a) ↔ W.Ev fun n => Aut (c n) (a n) := by
  simp only [Aut, b_pres, m_unit, Ev, eventually_and]

theorem b_regTest (c : ∀ n, Bracket D (W.F n)) (k : ℕ) (a : ∀ n, Mat D (W.F n)) :
    W.π (fun n => regTest (c n) k (a n)) = regTest (W.b c) k (W.m D a) := by
  simp only [regTest, π_mul, m_hgram, b_ad, lproj, b_proj]

theorem noMore_of (c : ∀ n, Bracket D (W.F n)) {k : ℕ} (h : W.Ev fun n => NoMore (c n) k) :
    NoMore (W.b c) k := fun j hj x => by
  obtain ⟨x, rfl⟩ := v_surj x
  rw [← b_ad, ← m_hgram, zero_iff]
  exact h.mono fun n hn => hn j hj _

theorem comm_iff (a b : ∀ n, Mat D (W.F n)) :
    W.m D a * W.m D b = W.m D b * W.m D a ↔ W.Ev fun n => a n * b n = b n * a n := by
  rw [← m_mul, ← m_mul, m_eq]

theorem ncomm_iff (a b : ∀ n, Mat D (W.F n)) :
    W.m D a * W.m D b ≠ W.m D b * W.m D a ↔ W.Ev fun n => a n * b n ≠ b n * a n := by
  rw [← m_mul, ← m_mul, m_ne]

theorem into_iff (g t u : ∀ n, Mat D (W.F n)) :
    Into (W.m D g) (W.m D t) (W.m D u) ↔ W.Ev fun n => Into (g n) (t n) (u n) := by
  simp only [Into, ← m_inv, ← m_mul, m_eq]

theorem sameC_iff (g u u' : ∀ n, Mat D (W.F n)) :
    SameC (W.m D g) (W.m D u) (W.m D u') ↔ W.Ev fun n => SameC (g n) (u n) (u' n) := by
  simp only [SameC, ← m_inv, ← m_mul, m_eq]

theorem ev_walls (c : ∀ n, Bracket D (W.F n)) (g : ∀ n, Mat D (W.F n))
    (h : Walls (W.b c) (W.m D g)) : W.Ev fun n => Walls (c n) (g n) := by
  obtain ⟨h1, X, h2, h3⟩ := h
  have e1 : W.Ev fun n => ∀ t t', Aut (c n) t → Aut (c n) t' → t * g n = g n * t →
      t' * g n = g n * t' → t * t' = t' * t :=
    ev_all fun t => ev_all fun t' => ev_imp.1 fun a => ev_imp.1 fun a' => ev_imp.1 fun b =>
      ev_imp.1 fun b' => (comm_iff t t').1 (h1 _ _ ((aut_iff c t).2 a) ((aut_iff c t').2 a')
        ((comm_iff t g).2 b) ((comm_iff t' g).2 b'))
  choose Y hY using fun i => m_surj (X i)
  obtain rfl : X = fun i => W.m D (Y i) := funext fun i => (hY i).symm
  have e2 : W.Ev fun n => ∀ i, g n * Y i n ≠ Y i n * g n :=
    eventually_all.2 fun i => (ncomm_iff g (Y i)).1 (h2 i)
  have e3 : W.Ev fun n => ∀ t, Aut (c n) t → t * g n = g n * t →
      (∀ i, t * Y i n ≠ Y i n * t) →
      ∀ u : Fin (D.factorial + 1) → Mat D (W.F n), (∀ i, Aut (c n) (u i) ∧ Into (g n) t (u i)) →
        ∃ i j, i ≠ j ∧ SameC (g n) (u i) (u j) :=
    ev_all fun t => ev_imp.1 fun a => ev_imp.1 fun b => ev_imp.1 fun d => ev_all fun u =>
      ev_imp.1 fun f => by
        obtain ⟨i, j, hij, e⟩ := h3 _ ((aut_iff c t).2 a) ((comm_iff t g).2 b)
          (fun i => (ncomm_iff t (Y i)).2 (d.mono fun n hn => hn i))
          (fun i => W.m D fun n => u n i) fun i =>
            ⟨(aut_iff c _).2 (f.mono fun n hn => (hn i).1),
              (into_iff g t _).2 (f.mono fun n hn => (hn i).2)⟩
        exact ((sameC_iff g _ _).1 e).mono fun n hn => ⟨i, j, hij, hn⟩
  filter_upwards [e1, e2, e3] with n a b d using ⟨a, _, b, d⟩

end UP

open UP in
/-- **Tori with walls in large characteristic.** -/
theorem large_walls {D : ℕ} (hD : 0 < D) : Large fun F _ _ => IsAlgClosed F →
    ∀ (c : Bracket D F) (m : Fin (D + 1)), IsSemisimple c → NoMore c m →
      ∀ g, Aut c g → regTest c m g ≠ 0 → Walls c g :=
  large_of_up fun W => ev_imp.1 fun hK => ev_all fun c => eventually_all.2 fun m =>
    ev_imp.1 fun hc => ev_imp.1 fun hm => ev_all fun g => ev_imp.1 fun hg => ev_imp.1 fun ht => by
      have := isAlgClosed hK
      exact ev_walls c g (walls_of_charZero ((b_semi c).2 hc) hD (noMore_of c hm)
        ((aut_iff c g).2 hg) (b_regTest c m g ▸ ne_zero_iff.2 ht))

end

end LevelTheory.Loc
