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

public import Mathlib
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField

@[expose] public section

set_option linter.all false

/-!
# Finiteness of Kummer classes

Bounded denominators in a field algebraic over `ℚ`, and finiteness, up to factors in a
number field `E`, of the `n`-th roots of elements of `E` whose valuations outside a fixed
finite set of primes are divisible by `n`. Applied to matrices of determinant one that are
projectively integral over `E`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField IsDedekindDomain Finset Matrix

noncomputable section

/-! ### Bounded denominators -/

section Den

variable {F : Type} [Field F]

/-- `d x` is an algebraic integer. -/
def Den (d : ℕ) (x : F) : Prop := IsIntegral ℤ ((d : F) * x)

theorem den_one_iff {x : F} : Den 1 x ↔ IsIntegral ℤ x := by simp [Den]

theorem Den.of_int {x : F} (h : IsIntegral ℤ x) (d : ℕ) : Den d x :=
  (isIntegral_natCast d).mul h

theorem Den.add {d : ℕ} {x y : F} (hx : Den d x) (hy : Den d y) : Den d (x + y) := by
  unfold Den; rw [mul_add]; exact IsIntegral.add hx hy

theorem Den.neg {d : ℕ} {x : F} (hx : Den d x) : Den d (-x) := by
  unfold Den; rw [mul_neg]; exact IsIntegral.neg hx

theorem Den.mul {d e : ℕ} {x y : F} (hx : Den d x) (hy : Den e y) : Den (d * e) (x * y) := by
  unfold Den
  rw [show ((d * e : ℕ) : F) * (x * y) = d * x * (e * y) by push_cast; ring]
  exact IsIntegral.mul hx hy

theorem Den.mul_left {d : ℕ} {x : F} (hx : Den d x) (e : ℕ) : Den (e * d) x := by
  unfold Den; rw [Nat.cast_mul, mul_assoc]; exact (isIntegral_natCast e).mul hx

theorem Den.of_dvd {d e : ℕ} {x : F} (hx : Den d x) (h : d ∣ e) : Den e x := by
  obtain ⟨c, rfl⟩ := h; rw [mul_comm]; exact hx.mul_left c

theorem Den.pow {d : ℕ} {x : F} (hx : Den d x) (n : ℕ) : Den (d ^ n) (x ^ n) := by
  unfold Den; rw [Nat.cast_pow, ← mul_pow]; exact IsIntegral.pow hx n

theorem Den.sum {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → F} (h : ∀ i ∈ s, Den d (f i)) :
    Den d (∑ i ∈ s, f i) := by
  unfold Den; rw [mul_sum]; exact IsIntegral.sum _ h

theorem Den.of_pow {d n : ℕ} {x : F} (hn : 0 < n) (h : Den d (x ^ n)) : Den d x := by
  refine IsIntegral.of_pow hn ?_
  rw [mul_pow]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [pow_succ, mul_assoc]
  exact ((isIntegral_natCast d).pow n).mul h

theorem Den.det {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {A : Matrix ι ι F}
    (h : ∀ i j, Den d (A i j)) : Den (d ^ Fintype.card ι) A.det := by
  let B : Matrix ι ι (integralClosure ℤ F) := Matrix.of fun i j => ⟨d * A i j, h i j⟩
  have : B.map (integralClosure ℤ F).val = (d : F) • A := rfl
  have h2 := (B.det).2
  have h3 : ((B.det : integralClosure ℤ F) : F) = (d : F) ^ Fintype.card ι * A.det := by
    rw [← det_smul, ← this]
    exact (integralClosure ℤ F).val.map_det B
  unfold Den; rw [Nat.cast_pow, ← h3]; exact h2

theorem exists_den [CharZero F] [Algebra.IsAlgebraic ℚ F] (s : Finset F) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ s, Den d x := by
  have : Algebra.IsAlgebraic ℤ F :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := F)).2 inferInstance
  obtain ⟨d, hd, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ s
  refine ⟨d.natAbs, Int.natAbs_pos.2 hd, fun x hx => ?_⟩
  have := h x hx
  rw [zsmul_eq_mul] at this
  unfold Den
  rcases Int.natAbs_eq d with e | e
  · rwa [e, Int.cast_natCast] at this
  · rw [e, Int.cast_neg, Int.cast_natCast, neg_mul] at this
    simpa using this.neg

theorem exists_den_fintype [CharZero F] [Algebra.IsAlgebraic ℚ F] {ι : Type*} [Fintype ι]
    (f : ι → F) : ∃ d : ℕ, 0 < d ∧ ∀ i, Den d (f i) := by
  classical
  obtain ⟨d, hd, h⟩ := exists_den (univ.image f)
  exact ⟨d, hd, fun i => h _ (mem_image_of_mem f (mem_univ i))⟩

end Den

/-! ### Selmer classes -/

section Selmer

variable {E : Type} [Field E] [NumberField E]

/-- The condition on `a` forcing its valuations outside `d` to be divisible by `n`. -/
def Kum (n d : ℕ) (a : E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u w : ι → E), ∑ j, u j * w j = 1 ∧
    ∀ j, Den d (a * u j ^ n) ∧ Den d (a⁻¹ * w j ^ n)

theorem val_le_one_of_den {d : ℕ} {x : E} (hx : Den d x) (v : HeightOneSpectrum (𝓞 E))
    (hv : (d : 𝓞 E) ∉ v.asIdeal) : v.valuation E x ≤ 1 := by
  have h1 : v.valuation E (d : E) = 1 := by
    have := (v.valuation_eq_one_iff_notMem (K := E)).2 hv
    simpa using this
  have h2 := v.valuation_le_one (K := E) (⟨_, hx⟩ : 𝓞 E)
  change v.valuation E ((d : E) * x) ≤ 1 at h2
  rwa [map_mul, h1, one_mul] at h2

theorem valMod_eq_one {n : ℕ} (v : HeightOneSpectrum (𝓞 E)) (a : Eˣ)
    (h : v.valuation E a = 1) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk a : Eˣ ⧸ (powMonoidHom n : Eˣ →* Eˣ).range)
      = 1 := by
  have h1 : v.valuationOfNeZero a = 1 := by
    rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, h]; rfl
  have key : ∀ (N : Subgroup (Multiplicative ℤ)) (hle : (powMonoidHom n : Eˣ →* Eˣ).range ≤
      N.comap (v.valuationOfNeZero (K := E))),
      QuotientGroup.map _ N v.valuationOfNeZero hle (QuotientGroup.mk a) = 1 := fun N hle => by
    rw [QuotientGroup.map_mk, h1, QuotientGroup.mk_one]
  unfold HeightOneSpectrum.valuationOfNeZeroMod
  erw [MonoidHom.comp_apply, key, map_one]

theorem Kum.mem_selmer {n d : ℕ} (hn : 0 < n) {a : Eˣ} (ha : Kum n d (a : E)) :
    (QuotientGroup.mk a : Eˣ ⧸ (powMonoidHom n : Eˣ →* Eˣ).range) ∈
      selmerGroup (R := 𝓞 E) (K := E) (S := {v | (d : 𝓞 E) ∈ v.asIdeal}) (n := n) := by
  intro v hv
  obtain ⟨ι, _, u, w, hs, h⟩ := ha
  obtain ⟨j, hj⟩ : ∃ j, 1 ≤ v.valuation E (u j * w j) := by
    by_contra! H
    have : v.valuation E (∑ j, u j * w j) < 1 :=
      Valuation.map_sum_lt _ one_ne_zero fun j _ => H j
    rw [hs, map_one] at this
    exact lt_irrefl _ this
  have hu0 : u j ≠ 0 := fun e => by rw [e, zero_mul, map_zero] at hj; simp at hj
  have h1 := val_le_one_of_den (h j).1 v hv
  have h2 := val_le_one_of_den (h j).2 v hv
  have h3 : 1 ≤ v.valuation E (a * u j ^ n) := by
    have : 1 ≤ v.valuation E (a * u j ^ n) * v.valuation E ((a : E)⁻¹ * w j ^ n) := by
      rw [← map_mul, show (a : E) * u j ^ n * ((a : E)⁻¹ * w j ^ n) = (u j * w j) ^ n by
        field_simp; ring, map_pow]
      exact one_le_pow₀ hj
    exact this.trans (mul_le_of_le_one_right' h2)
  let b : Eˣ := Units.mk0 _ hu0
  have : (QuotientGroup.mk a : Eˣ ⧸ (powMonoidHom n : Eˣ →* Eˣ).range) =
      QuotientGroup.mk (a * b ^ n) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (N := (powMonoidHom n : Eˣ →* Eˣ).range)
      (b ^ n)).2 ⟨b, rfl⟩]
    exact (mul_one (QuotientGroup.mk a : Eˣ ⧸ (powMonoidHom n : Eˣ →* Eˣ).range)).symm
  rw [this]
  exact valMod_eq_one v _ (le_antisymm h1 h3)

/-- Finitely many classes. -/
theorem exists_finite_kum {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ∃ C : Set Eˣ, C.Finite ∧ ∀ a : Eˣ, Kum n d (a : E) → ∃ c ∈ C, ∃ b : Eˣ, a = c * b ^ n := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let S : Set (HeightOneSpectrum (𝓞 E)) := {v | (d : 𝓞 E) ∈ v.asIdeal}
  have hS : S.Finite := (Ideal.finite_factors (I := Ideal.span {(d : 𝓞 E)})
    (by simpa using hd.ne')).subset fun v hv => Ideal.dvd_span_singleton.2 hv
  have := finite_selmerGroup_of_numberField E S n hS
  let G := selmerGroup (R := 𝓞 E) (K := E) (S := S) (n := n)
  refine ⟨Set.range fun g : G => g.1.out, Set.finite_range _, fun a ha => ?_⟩
  let g : G := ⟨_, ha.mem_selmer hn⟩
  refine ⟨_, ⟨g, rfl⟩, ?_⟩
  have := QuotientGroup.eq.1 (QuotientGroup.out_eq' g.1)
  obtain ⟨b, hb⟩ := this
  refine ⟨b, ?_⟩
  rw [powMonoidHom_apply] at hb
  rw [hb, mul_inv_cancel_left]

end Selmer

/-! ### Roots in an extension -/

section Ext

variable {E F : Type} [Field E] [NumberField E] [Field F] [Algebra E F]

theorem den_algebraMap_iff {d : ℕ} {x : E} : Den d (algebraMap E F x) ↔ Den d x := by
  unfold Den
  rw [← map_natCast (algebraMap E F), ← map_mul]
  exact isIntegral_algebraMap_iff

/-- `x` is an `n`-th root of a Kummer element of `E`. -/
def KumRoot (E : Type) [Field E] [Algebra E F] (n d : ℕ) (x : F) : Prop :=
  ∃ a : E, algebraMap E F a = x ^ n ∧ x ≠ 0 ∧ ∃ (t : ℕ) (u w : Fin t → E),
    ∑ j, u j * w j = 1 ∧
      ∀ j, Den d ((x * algebraMap E F (u j)) ^ n) ∧ Den d ((algebraMap E F (w j) / x) ^ n)

theorem exists_finite_roots [IsAlgClosed F] {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ∃ Y : Set F, Y.Finite ∧ ∀ x : F, KumRoot E n d x →
      ∃ y ∈ Y, ∃ b : E, x = algebraMap E F b * y := by
  classical
  obtain ⟨C, hC, h⟩ := exists_finite_kum (E := E) hn hd
  choose y hy using fun c : Eˣ => IsAlgClosed.exists_pow_nat_eq (algebraMap E F c) hn
  have : NeZero n := ⟨hn.ne'⟩
  let Z : Set F := {z | z ^ n = 1}
  have hZ : Z.Finite := (Polynomial.nthRoots n (1 : F)).toFinset.finite_toSet.subset
    fun z hz => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hn).2 hz)
  refine ⟨Set.image2 (fun c z => y c * z) C Z, hC.image2 _ hZ, ?_⟩
  rintro x ⟨a, ha, hx, ι, u, w, hs, huw⟩
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact pow_ne_zero n hx ha.symm
  have hk : Kum n d a := ⟨Fin ι, _, u, w, hs, fun j => by
    rw [← den_algebraMap_iff (E := E) (F := F) (x := a * _),
      ← den_algebraMap_iff (E := E) (F := F)]
    simp only [map_mul, map_pow, map_inv₀, ha]
    have := huw j
    rwa [mul_pow, div_pow, div_eq_inv_mul] at this⟩
  obtain ⟨c, hc, b, e⟩ := h (Units.mk0 a ha0) hk
  have hy0 : y c ≠ 0 := fun e => by
    have := hy c; rw [e, zero_pow hn.ne'] at this
    exact c.ne_zero ((map_eq_zero _).1 this.symm)
  have hb0 : algebraMap E F b ≠ 0 := by simp
  refine ⟨_, ⟨c, hc, x / (algebraMap E F b * y c), ?_, rfl⟩, b, ?_⟩
  · change _ ^ n = 1
    have e' : a = c * b ^ n := congrArg Units.val e
    rw [div_pow, mul_pow, hy, ← ha, e', ← map_pow, map_mul, mul_comm (algebraMap E F c)]
    exact div_self (mul_ne_zero (by simp) (by simp))
  · field_simp

end Ext

/-! ### Matrices of determinant one -/

section Mat

variable {E F : Type} [Field E] [Field F] [Algebra E F] {r : ℕ}

/-- `x` lies in `E` and has denominator dividing `d`. -/
def Good' (E : Type) [Field E] [Algebra E F] (d : ℕ) (x : F) : Prop :=
  x ∈ (algebraMap E F).range ∧ Den d x

theorem Good'.det {d : ℕ} {A : Matrix (Fin r) (Fin r) F} (h : ∀ i j, Good' E d (A i j)) :
    Good' E (d ^ r) A.det := by
  refine ⟨?_, by simpa using Den.det fun i j => (h i j).2⟩
  choose B hB using fun i j => (h i j).1
  exact ⟨(Matrix.of B).det, by
    rw [RingHom.map_det]; congr 1; ext i j; exact hB i j⟩

/-- The entries of `M` and `M'` (its inverse) have products in `E` of bounded denominator. -/
def ProjInt (E : Type) [Field E] [Algebra E F] (d : ℕ) (M M' : Matrix (Fin r) (Fin r) F) :
    Prop := M * M' = 1 ∧ M.det = 1 ∧ ∀ a b c e, Good' E d (M a b * M' c e)

variable {d : ℕ} {M M' : Matrix (Fin r) (Fin r) F}

theorem ProjInt.det' (h : ProjInt E d M M') : M'.det = 1 := by
  have := congrArg Matrix.det h.1
  rwa [det_mul, h.2.1, one_mul, det_one] at this

theorem ProjInt.pow (h : ProjInt E d M M') (a b : Fin r) : Good' E (d ^ r) (M a b ^ r) := by
  have := Good'.det (E := E) (d := d) (A := M a b • M') fun i j => h.2.2 a b i j
  rwa [det_smul, h.det', mul_one, Fintype.card_fin] at this

theorem ProjInt.pow' (h : ProjInt E d M M') (a b : Fin r) : Good' E (d ^ r) (M' a b ^ r) := by
  have := Good'.det (E := E) (d := d) (A := M' a b • M) fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm]; exact h.2.2 i j a b
  rwa [det_smul, h.2.1, mul_one, Fintype.card_fin] at this

theorem ProjInt.exists_root (hr : 0 < r) (h : ProjInt E d M M') :
    ∃ x : F, KumRoot E r (d ^ r) x ∧ ∀ a b, M a b / x ∈ (algebraMap E F).range := by
  let a0 : Fin r := ⟨0, hr⟩
  have hrow : ∑ j, M a0 j * M' j a0 = 1 := by
    rw [← Matrix.mul_apply, h.1, one_apply_eq]
  obtain ⟨b0, hb0⟩ : ∃ b0, M a0 b0 ≠ 0 := by
    by_contra! H; simp [H] at hrow
  set x := M a0 b0 with hx
  -- ratios
  have hrat : ∀ a b, M a b / x ∈ (algebraMap E F).range := fun a b => by
    obtain ⟨c, hc⟩ : ∃ c, M' c a0 ≠ 0 := by
      by_contra! H; simp [H] at hrow
    have := (algebraMap E F).fieldRange.div_mem (h.2.2 a b c a0).1 (h.2.2 a0 b0 c a0).1
    rwa [mul_div_mul_right _ _ hc] at this
  obtain ⟨A, hA⟩ := (h.pow a0 b0).1
  choose u hu using fun j => hrat a0 j
  choose w hw using fun j => (h.2.2 a0 b0 j a0).1
  refine ⟨x, ⟨A, hA, hb0, r, u, w, ?_, fun j => ?_⟩, hrat⟩
  · apply (algebraMap E F).injective
    rw [map_sum, map_one, ← hrow]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, hu, hw, ← hx]; field_simp
  · rw [hu, hw, ← hx, mul_div_cancel₀ _ hb0, mul_div_cancel_left₀ _ hb0]
    exact ⟨(h.pow a0 j).2, (h.pow' j a0).2⟩

end Mat

end

end LieArith
