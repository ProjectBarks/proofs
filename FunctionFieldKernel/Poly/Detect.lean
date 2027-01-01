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

public import FunctionFieldKernel.Poly.Pairs

/-!
# Choice of the detecting places and the arithmetic core of Lemma 5
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Polys

open Finset Real Polynomial CleanPairs Mon UniqueFactorizationMonoid
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-! ### Multiplicities and squarefree kernels -/

/-- The multiplicity of `w` in `b`. -/
def ord (w b : F[X]) : ℕ := (normalizedFactors b).count w

lemma ord_mul (w : F[X]) {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord w (a * b) = ord w a + ord w b := by
  rw [ord, normalizedFactors_mul ha hb, Multiset.count_add]; rfl

lemma ord_pos {w b : F[X]} (hb : b ≠ 0) (h : 0 < ord w b) : IsPl w ∧ w ∣ b := by
  obtain ⟨h1, h2, h3⟩ := (Polynomial.mem_normalizedFactors_iff hb).1 (Multiset.count_pos.1 h)
  exact ⟨⟨h1, h2⟩, h3⟩

lemma ord_eq_zero {w b : F[X]} (hb : b ≠ 0) (h : ¬ w ∣ b) : ord w b = 0 :=
  Nat.eq_zero_of_not_pos fun h' => h (ord_pos hb h').2

lemma ord_self {w : F[X]} (hw : IsPl w) : ord w w = 1 := by
  rw [ord, normalizedFactors_irreducible hw.1, hw.2.normalize_eq_self]; simp

lemma ord_pow (w : F[X]) (b : F[X]) (n : ℕ) : ord w (b ^ n) = n * ord w b := by
  rw [ord, normalizedFactors_pow, Multiset.count_nsmul]; rfl

lemma ord_le_one {w b : F[X]} (hs : Squarefree b) : ord w b ≤ 1 :=
  Multiset.nodup_iff_count_le_one.1 ((squarefree_iff_nodup_normalizedFactors hs.ne_zero).1 hs) w

/-- Splitting off a square from a multiset. -/
lemma split_ms {α : Type} (s : Multiset α) : ∃ k t : Multiset α, k.Nodup ∧ s = k + t + t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, Multiset.nodup_zero, rfl⟩
  | cons a s ih =>
    obtain ⟨k, t, hk, rfl⟩ := ih
    by_cases ha : a ∈ k
    · obtain ⟨k', rfl⟩ := Multiset.exists_cons_of_mem ha
      exact ⟨k', a ::ₘ t, (Multiset.nodup_cons.1 hk).2, by
        simp only [Multiset.cons_add, Multiset.add_cons]⟩
    · exact ⟨a ::ₘ k, t, Multiset.nodup_cons.2 ⟨ha, hk⟩, by simp⟩

lemma const_split {ε a : F} (hε : ¬ IsSquare ε) (ha : a ≠ 0) :
    ∃ (i : ℕ) (s : F), i ≤ 1 ∧ a = ε ^ i * (s * s) := by
  by_cases hs : IsSquare a
  · obtain ⟨s, rfl⟩ := hs; exact ⟨0, s, by simp⟩
  · let := Fintype.ofFinite F
    have hε0 : ε ≠ 0 := fun e => hε (e ▸ IsSquare.zero)
    have : IsSquare (a * ε) := by
      rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha hε0), map_mul,
        quadraticChar_neg_one_iff_not_isSquare.2 hs, quadraticChar_neg_one_iff_not_isSquare.2 hε]
      norm_num
    obtain ⟨s, hs'⟩ := this
    refine ⟨1, s / ε, le_rfl, ?_⟩
    rw [pow_one, div_mul_div_comm, ← hs']; field_simp

/-- `b = εⁱ · k · s²` with `k` monic squarefree. -/
lemma exists_kernel {ε : F} (hε : ¬ IsSquare ε) {b : F[X]} (hb : b ≠ 0) :
    ∃ (i : ℕ) (k s : F[X]), i ≤ 1 ∧ k.Monic ∧ Squarefree k ∧ b = C (ε ^ i) * k * (s * s) := by
  obtain ⟨i, s, hi, hs⟩ := const_split hε (leadingCoeff_ne_zero.2 hb)
  obtain ⟨k, t, hk, e⟩ := split_ms (normalizedFactors b)
  have hmem : ∀ p ∈ k, Irreducible p ∧ p.Monic := fun p hp => by
    have := (Polynomial.mem_normalizedFactors_iff hb).1 (show p ∈ normalizedFactors b by simp [e, hp])
    exact this.imp_right And.left
  have hm : k.prod.Monic := Multiset.prod_induction Monic _ (fun _ _ => Monic.mul) monic_one
    fun p hp => (hmem p hp).2
  refine ⟨i, k.prod, C s * t.prod, hi, hm, ?_, ?_⟩
  · rw [squarefree_iff_nodup_normalizedFactors hm.ne_zero,
      normalizedFactors_prod_eq _ fun p hp => (hmem p hp).1,
      Multiset.map_congr rfl (g := id) fun p hp => (hmem p hp).2.normalize_eq_self]
    simpa using hk
  · conv_lhs => rw [← leadingCoeff_mul_prod_normalizedFactors b, e, hs]
    simp only [Multiset.prod_add, C_mul]; ring

lemma odd_ord_kernel {ε : F} (hε : ε ≠ 0) {i : ℕ} {k s w : F[X]} (hk : k.Monic)
    (hks : Squarefree k) (hs : s ≠ 0) (hw : IsPl w) (hd : w ∣ k) :
    Odd (ord w (C (ε ^ i) * k * (s * s))) := by
  have hC : C (ε ^ i) ≠ 0 := C_ne_zero.2 (pow_ne_zero _ hε)
  have h0 : ord w (C (ε ^ i)) = 0 := ord_eq_zero hC fun h =>
    hw.1.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.2 (pow_ne_zero _ hε).isUnit))
  have h1 : ord w k = 1 := by
    have := ord_le_one (w := w) hks
    have : 0 < ord w k := Multiset.count_pos.2
      ((Polynomial.mem_normalizedFactors_iff hk.ne_zero).2 ⟨hw.1, hw.2, hd⟩)
    omega
  rw [ord_mul _ (mul_ne_zero hC hk.ne_zero) (mul_ne_zero hs hs), ord_mul _ hC hk.ne_zero,
    ord_mul _ hs hs, h0, h1]
  exact ⟨ord w s, by ring⟩

lemma dvd_of_primes {k e : F[X]} (hk : k.Monic) (hks : Squarefree k) (he : e ≠ 0)
    (h : ∀ w, IsPl w → w ∣ k → w ∣ e) : k ∣ e := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hk.ne_zero he,
    Multiset.le_iff_subset ((squarefree_iff_nodup_normalizedFactors hk.ne_zero).1 hks)]
  intro w hw
  obtain ⟨h1, h2, h3⟩ := (Polynomial.mem_normalizedFactors_iff hk.ne_zero).1 hw
  exact (Polynomial.mem_normalizedFactors_iff he).2 ⟨h1, h2, h w ⟨h1, h2⟩ h3⟩

lemma peel {P k : F[X]} (hP : IsPl P) (hk : k.Monic) (hks : Squarefree k) :
    ∃ (n : ℕ) (e : F[X]), n ≤ 1 ∧ e.Monic ∧ ¬ P ∣ e ∧ k = P ^ n * e := by
  by_cases h : P ∣ k
  · obtain ⟨e, rfl⟩ := h
    refine ⟨1, e, le_rfl, hP.2.of_mul_monic_left hk, fun ⟨e', he'⟩ => hP.1.not_isUnit (hks P ⟨e', ?_⟩),
      by rw [pow_one]⟩
    rw [he']; ring
  · exact ⟨0, k, by simp, hk, h, by simp⟩

/-! ### Separating sets of places -/

/-- The places of `Q` separate the square classes of `ε`, `P` and `ε P`. -/
def Separates (Q : Finset F[X]) (ε : F) (P : F[X]) : Prop :=
  (∃ v ∈ Q, chi v (C ε) = 1 ∧ chi v P = 0) ∧ ∃ v ∈ Q, chi v (C ε) = 0 ∧ chi v P = 1

/-- Places at which `ε` and `P` have the prescribed symbols. -/
def frob (ε : F) (P : F[X]) (x y : ZMod 2) : Set F[X] :=
  {v | IsPl v ∧ v ≠ P ∧ chi v (C ε) = x ∧ chi v P = y}

lemma choose_Q {ε : F} {P : F[X]} {Mov : Set F[X]} (h1 : (Mov ∩ frob ε P 1 0).Infinite)
    (h2 : (Mov ∩ frob ε P 0 1).Infinite) (m : ℕ) :
    ∃ Q : Finset F[X], m ≤ #Q ∧ (∀ v ∈ Q, v ∈ Mov ∧ IsPl v ∧ v ≠ P) ∧ Separates Q ε P := by
  obtain ⟨A, hA, hcard⟩ := h1.exists_subset_card_eq (m + 1)
  obtain ⟨v, hv⟩ := h2.nonempty
  obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < #A)
  refine ⟨insert v A, by have := card_le_card (subset_insert v A); omega, fun u hu => ?_,
    ⟨w, mem_insert_of_mem hw, (hA hw).2.2.2⟩, ⟨v, mem_insert_self _ _, hv.2.2.2⟩⟩
  rcases mem_insert.1 hu with rfl | hu
  · exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  · exact ⟨(hA hu).1, (hA hu).2.1, (hA hu).2.2.1⟩

lemma eps_ne {ε : F} (hε : ¬ IsSquare ε) : ε ≠ 0 := fun e => hε (e ▸ IsSquare.zero)

lemma not_dvd_C {v : F[X]} (hv : IsPl v) {a : F} (ha : a ≠ 0) : ¬ v ∣ C a := fun h =>
  hv.1.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.2 ha.isUnit))

lemma chi_pow {v a : F[X]} (hv : IsPl v) (ha : ¬ v ∣ a) {n : ℕ} (hn : n ≤ 1) :
    chi v (a ^ n) = n * chi v a := by
  interval_cases n <;> simp [chi_one]

lemma Separates.eq_zero {Q : Finset F[X]} {ε : F} {P : F[X]} (hS : Separates Q ε P)
    (hε : ¬ IsSquare ε) (hP : IsPl P) (hQ : ∀ v ∈ Q, IsPl v ∧ v ≠ P) {i n : ℕ} (hi : i ≤ 1)
    (hn : n ≤ 1) (h : ∀ v ∈ Q, chi v (C (ε ^ i) * P ^ n) = 0) : i = 0 ∧ n = 0 := by
  have key : ∀ v ∈ Q, (i : ZMod 2) * chi v (C ε) + n * chi v P = 0 := fun v hv => by
    obtain ⟨h1, h2⟩ := hQ v hv
    have a1 := not_dvd_C h1 (eps_ne hε)
    have a2 := h1.not_dvd hP h2
    have := h v hv
    rwa [C_pow, chi_mul h1.1 (h1.not_dvd_pow a1 i) (h1.not_dvd_pow a2 n), chi_pow h1 a1 hi,
      chi_pow h1 a2 hn] at this
  obtain ⟨⟨v, hv, a1, a2⟩, ⟨w, hw, b1, b2⟩⟩ := hS
  have c1 := key v hv
  have c2 := key w hw
  rw [a1, a2] at c1; rw [b1, b2] at c2
  interval_cases i <;> interval_cases n <;> simp_all

/-! ### The core of Lemma 5 -/

/-- Every prime other than `P` outside `Δ` has even multiplicity in `b`. -/
def InSel (P Δ b : F[X]) : Prop := b ≠ 0 ∧ ∀ w, IsPl w → w ≠ P → ¬ w ∣ Δ → Even (ord w b)

lemma isSquare_of_sep {Q : Finset F[X]} {ε : F} {P : F[X]} (hS : Separates Q ε P)
    (hε : ¬ IsSquare ε) (hP : IsPl P) (hQ : ∀ v ∈ Q, IsPl v ∧ v ≠ P) {b : F[X]}
    (hb : InSel P 1 b) (hc : ∀ v ∈ Q, ¬ v ∣ b) (h : ∀ v ∈ Q, chi v b = 0) : IsSquare b := by
  obtain ⟨i, k, s, hi, hk, hks, rfl⟩ := exists_kernel hε hb.1
  have hs : s ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hb.1)
  obtain ⟨n, e, hn, he, hPe, rfl⟩ := peel hP hk hks
  have he1 : e = 1 := eq_one_of_monic_natDegree_zero he (by
    by_contra h0
    obtain ⟨w, hw, hd⟩ := WfDvdMonoid.exists_irreducible_factor
      (fun u => h0 (natDegree_eq_zero_of_isUnit u)) he.ne_zero
    have hw' : IsPl (normalize w) := ⟨(normalize_associated w).symm.irreducible hw, monic_normalize hw.ne_zero⟩
    have hd' := (normalize_associated w).dvd.trans hd
    have hdk : normalize w ∣ P ^ n * e := hd'.trans (dvd_mul_left _ _)
    have := hb.2 _ hw' (fun e' => hPe (e' ▸ hd')) fun d1 => hw'.1.not_isUnit (isUnit_of_dvd_one d1)
    exact Nat.not_even_iff_odd.2 (odd_ord_kernel (eps_ne hε) hk hks hs hw' hdk) this)
  subst he1
  rw [mul_one] at h hc ⊢
  obtain ⟨rfl, rfl⟩ := hS.eq_zero hε hP hQ hi hn fun v hv => by
    have := h v hv
    rwa [chi_mul (hQ v hv).1.1 (fun d => hc v hv (d.mul_right _))
      fun d => hc v hv (d.mul_left _), chi_sq, add_zero] at this
  exact ⟨s, by simp⟩

namespace Cfg

variable {K : Cfg F} {H : K.Ok} {c g : F[X]} {j d : ℕ}

lemma Ok.hQ' (H : K.Ok) : ∀ v ∈ K.Q, IsPl v ∧ v ≠ K.P := fun v hv =>
  ⟨H.hQ v hv, fun e => H.P_Q (e ▸ hv)⟩

lemma Member.not_dvd₁ (M : Member H c j d g) {v : F[X]} (hv : v ∈ K.Q) : ¬ v ∣ g :=
  cop_modQ' H.hT M.cop₁ (mem_T_of_Q hv)

lemma Member.not_dvd₂ (M : Member H c j d g) {v : F[X]} (hv : v ∈ K.Q) :
    ¬ v ∣ f₂ (K.P ^ j) c g := cop_modQ' H.hT M.cop₂ (mem_T_of_Q hv)

lemma Member.chi_eq (M : Member H c j d g) {v : F[X]} (hv : v ∈ K.Q) :
    chi v g + chi v (f₂ (K.P ^ j) c g) = 0 := by
  rw [← chi_mul (H.hQ v hv).1 (M.not_dvd₁ hv) (M.not_dvd₂ hv)]
  exact chi_eq_zero.2 (M.split_Q v hv)

lemma Member.chi_tau (M : Member H c j d g) (V : K.Var c j d) {v : F[X]} (hv : v ∈ K.Q) :
    chi v (f₂ (K.P ^ j) c g) = chi v (K.P ^ j) := by
  refine chi_congr ?_
  rw [f₂, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left ((V.cdvd v (mem_union_right _ hv)).trans (dvd_pow_self _ two_ne_zero)) _

lemma Ok.not_dvd_pow (H : K.Ok) {v : F[X]} (hv : v ∈ K.Q) (n : ℕ) : ¬ v ∣ K.P ^ n :=
  (H.hQ v hv).not_dvd_pow ((H.hQ v hv).not_dvd H.hP (H.hQ' v hv).2) n

/-- If `b ∈ Sel` is a square at every place of `Q`, then `b` lies in the square class of
`1`, `g h`, `h Pʲ` or `g Pʲ`. -/
theorem Member.detect (M : Member H c j d g) (V : K.Var c j d) (hS : Separates K.Q K.ε K.P)
    {b : F[X]} (hb : InSel K.P (g * f₂ (K.P ^ j) c g) b) (hc : ∀ v ∈ K.Q, ¬ v ∣ b)
    (h : ∀ v ∈ K.Q, chi v b = 0) :
    IsSquare b ∨ IsSquare (b * (g * f₂ (K.P ^ j) c g)) ∨
      IsSquare (b * (f₂ (K.P ^ j) c g * K.P ^ j)) ∨ IsSquare (b * (g * K.P ^ j)) := by
  set h' := f₂ (K.P ^ j) c g with hh
  obtain ⟨i, k, s, hi, hk, hks, rfl⟩ := exists_kernel H.hε hb.1
  have hs : s ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hb.1)
  obtain ⟨n, e, hn, he, hPe, rfl⟩ := peel H.hP hk hks
  have hC : C (K.ε ^ i) ≠ 0 := C_ne_zero.2 (pow_ne_zero _ (eps_ne H.hε))
  have hPn : K.P ^ n ≠ 0 := pow_ne_zero _ H.hP.2.ne_zero
  have hed : e ∣ g * h' := dvd_of_primes he hks.of_mul_right M.sqf.ne_zero fun w hw hd => by
    by_contra hnd
    exact Nat.not_even_iff_odd.2 (odd_ord_kernel (eps_ne H.hε) hk hks hs hw (hd.mul_left _))
      (hb.2 w hw (fun e' => hPe (e' ▸ hd)) hnd)
  set β := C (K.ε ^ i) * K.P ^ n with hβ
  have hβ0 : β ≠ 0 := mul_ne_zero hC hPn
  have eb : C (K.ε ^ i) * (K.P ^ n * e) * (s * s) = β * e * (s * s) := by rw [hβ]; ring
  rw [eb] at hc h ⊢
  have hβv : ∀ v ∈ K.Q, ¬ v ∣ β := fun v hv d => hc v hv ((d.mul_right _).mul_right _)
  have hev : ∀ v ∈ K.Q, ¬ v ∣ e := fun v hv d => hc v hv ((d.mul_left _).mul_right _)
  have hchi : ∀ v ∈ K.Q, chi v β + chi v e = 0 := fun v hv => by
    have := h v hv
    rwa [chi_mul (H.hQ v hv).1 (fun d => hc v hv (d.mul_right _)) fun d => hc v hv (d.mul_left _),
      chi_sq, add_zero, chi_mul (H.hQ v hv).1 (hβv v hv) (hev v hv)] at this
  have hdet : H.det.det e = 0 := by
    refine (quadDet_eq_zero _ _ _).2 ?_
    have : chis K.Q e = chis K.Q β := funext fun v => by
      have := hchi v v.2
      change chi v e = chi v β
      rw [eq_neg_of_add_eq_zero_right this, neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)]
    rw [this]
    refine chis_mem_D0 H.hQ H.hε H.hP.2.ne_zero hβ0
      (fun v hv => (H.hQ v hv).not_dvd H.hP (H.hQ' v hv).2) fun p hp hd => ?_
    rcases hp.prime.dvd_or_dvd hd with hd | hd
    · exact absurd (isUnit_of_dvd_unit hd (isUnit_C.2 (pow_ne_zero _ (eps_ne H.hε)).isUnit))
        hp.not_isUnit
    · exact hp.prime.dvd_of_dvd_pow hd
  have hβord : ∀ w, IsPl w → w ≠ K.P → ord w β = 0 := fun w hw hne => ord_eq_zero hβ0 fun hd => by
    rcases hw.1.prime.dvd_or_dvd hd with hd | hd
    · exact not_dvd_C hw (pow_ne_zero _ (eps_ne H.hε)) hd
    · exact hw.not_dvd H.hP hne (hw.1.prime.dvd_of_dvd_pow hd)
  have hPord : ∀ w, IsPl w → w ≠ K.P → ord w (K.P ^ j) = 0 := fun w hw hne =>
    ord_eq_zero (pow_ne_zero _ H.hP.2.ne_zero) (hw.not_dvd_pow (hw.not_dvd H.hP hne) j)
  have hb0 : β * e * (s * s) ≠ 0 := mul_ne_zero (mul_ne_zero hβ0 he.ne_zero) (mul_ne_zero hs hs)
  have hA0 : K.P ^ j ≠ 0 := pow_ne_zero _ H.hP.2.ne_zero
  have fin : ∀ x y : F[X], x ≠ 0 → y ≠ 0 → (∀ v ∈ K.Q, ¬ v ∣ x ∧ ¬ v ∣ y) →
      (∀ v ∈ K.Q, chi v x + chi v y = 0) →
      (∀ w, IsPl w → w ≠ K.P → Even (ord w e + (ord w x + ord w y))) →
      IsSquare (β * e * (s * s) * (x * y)) := fun x y hx hy h1 h2 h3 => by
    have hxy : ∀ v ∈ K.Q, ¬ v ∣ x * y := fun v hv d =>
      ((H.hQ v hv).1.prime.dvd_or_dvd d).elim (h1 v hv).1 (h1 v hv).2
    refine isSquare_of_sep hS H.hε H.hP H.hQ' ⟨mul_ne_zero hb0 (mul_ne_zero hx hy),
      fun w hw hne _ => ?_⟩ (fun v hv d => ?_) fun v hv => ?_
    · rw [ord_mul _ hb0 (mul_ne_zero hx hy), ord_mul _ hx hy,
        ord_mul _ (mul_ne_zero hβ0 he.ne_zero) (mul_ne_zero hs hs), ord_mul _ hβ0 he.ne_zero,
        ord_mul _ hs hs, hβord w hw hne]
      obtain ⟨r, hr⟩ := h3 w hw hne
      exact ⟨r + ord w s, by omega⟩
    · exact ((H.hQ v hv).1.prime.dvd_or_dvd d).elim (hc v hv) (hxy v hv)
    · rw [chi_mul (H.hQ v hv).1 (hc v hv) (hxy v hv), h v hv,
        chi_mul (H.hQ v hv).1 (h1 v hv).1 (h1 v hv).2, h2 v hv, add_zero]
  have g0 := M.m₁.ne_zero
  have h0 : h' ≠ 0 := M.m₂.ne_zero
  rcases M.clean e he hed hdet with rfl | rfl | rfl | rfl
  · left
    simpa using fin 1 1 one_ne_zero one_ne_zero
      (fun v hv => ⟨by simpa using H.not_dvd_pow hv 0, by simpa using H.not_dvd_pow hv 0⟩)
      (fun v _ => by simp [chi_one]) fun w _ _ => by simp [ord]
  · refine Or.inr (Or.inr (Or.inr (fin e _ g0 hA0 (fun v hv => ⟨M.not_dvd₁ hv, H.not_dvd_pow hv j⟩)
      (fun v hv => ?_) fun w hw hne => ?_)))
    · rw [← M.chi_tau V hv]; exact M.chi_eq hv
    · rw [hPord w hw hne, add_zero]; exact ⟨_, rfl⟩
  · refine Or.inr (Or.inr (Or.inl (fin h' _ h0 hA0 (fun v hv => ⟨M.not_dvd₂ hv, H.not_dvd_pow hv j⟩)
      (fun v hv => ?_) fun w hw hne => ?_)))
    · rw [← M.chi_tau V hv]; exact CharTwo.add_self_eq_zero _
    · rw [hPord w hw hne, add_zero]; exact ⟨_, rfl⟩
  · refine Or.inr (Or.inl (fin g h' g0 h0 (fun v hv => ⟨M.not_dvd₁ hv, M.not_dvd₂ hv⟩)
      (fun v hv => M.chi_eq hv) fun w _ _ => ?_))
    rw [ord_mul _ g0 h0]; exact ⟨_, rfl⟩

end Cfg

end

end Polys
