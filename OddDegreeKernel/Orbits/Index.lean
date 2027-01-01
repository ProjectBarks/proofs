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

public import OddDegreeKernel.Orbits.Core

/-! # Units modulo the index of a suborder

For a suborder `R` of index `c` in `𝓞 L` whose prime factors are large, the group
`(𝓞 L / c)ˣ / (R / c)ˣ` has at least `c / 2` elements. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.OR

open NumberField Finset UniqueFactorizationMonoid

attribute [local instance] Classical.propDecidable

noncomputable section

theorem split_coprime (m : ℕ) (d : ℕ) (hd : 0 < d) :
    ∃ s t, d = s * t ∧ Nat.Coprime s m ∧ t ∣ m ^ d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h : Nat.Coprime d m
    · exact ⟨d, 1, by simp, h, one_dvd _⟩
    obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
    obtain ⟨e, rfl⟩ := hpd
    have he : 0 < e := Nat.pos_of_mul_pos_left hd
    have hlt : e < p * e := lt_mul_left he hp.one_lt
    obtain ⟨s, t, rfl, hs, ht⟩ := ih e hlt he
    refine ⟨s, p * t, by ring, hs, (mul_dvd_mul hpm ht).trans ?_⟩
    rw [← pow_succ']
    exact pow_dvd_pow m hlt

variable {L : Type} [Field L] [NumberField L]

variable (L) in
/-- `𝓞 L / c`. -/
abbrev Qc (c : ℕ) : Type := 𝓞 L ⧸ Ideal.span {(c : 𝓞 L)}

/-- Reduction modulo `c`. -/
abbrev qc (c : ℕ) : 𝓞 L →+* Qc L c := Ideal.Quotient.mk _

theorem qc_eq {c : ℕ} {x y : 𝓞 L} : qc c x = qc c y ↔ (c : 𝓞 L) ∣ x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem span_ne {c : ℕ} (hc : c ≠ 0) : Ideal.span {(c : 𝓞 L)} ≠ ⊥ := by simpa using hc

theorem finite_qc {c : ℕ} (hc : c ≠ 0) : Finite (Qc L c) :=
  Ring.HasFiniteQuotients.finiteQuotient (span_ne hc)

theorem card_qc (c : ℕ) : Nat.card (Qc L c) = c ^ Module.finrank ℚ L := by
  rw [← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_natCast, RingOfIntegers.rank]

/-- `x` divides an integer prime to `c`. -/
def Gd (c : ℕ) (x : 𝓞 L) : Prop := ∃ s ∈ admN c, x ∣ (s : 𝓞 L)

theorem Gd.ne_zero {c : ℕ} {x : 𝓞 L} (h : Gd c x) : x ≠ 0 := by
  obtain ⟨s, hs, hd⟩ := h
  rintro rfl
  exact hs.1 (by simpa using hd)

theorem isUnit_qc {c s : ℕ} (hs : s ∈ admN c) : IsUnit (qc (L := L) c s) := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hs.2
  have h := congrArg (Int.cast : ℤ → 𝓞 L) hab
  push_cast at h
  refine IsUnit.of_mul_eq_one (qc c (a : 𝓞 L)) ?_
  rw [← map_mul, ← map_one (qc c), qc_eq]
  exact ⟨-b, by linear_combination h⟩

theorem Gd.isUnit {c : ℕ} {x : 𝓞 L} (h : Gd c x) : IsUnit (qc c x) := by
  obtain ⟨s, hs, hd⟩ := h
  exact isUnit_of_dvd_unit (map_dvd _ hd) (isUnit_qc hs)

theorem gd_of_isUnit {c : ℕ} {x : 𝓞 L} (hx : x ≠ 0) (h : IsUnit (qc c x)) : Gd c x := by
  obtain ⟨μ, hμ⟩ := h.exists_right_inv
  obtain ⟨μ, rfl⟩ := Ideal.Quotient.mk_surjective μ
  rw [← map_mul, ← map_one (qc c), qc_eq] at hμ
  obtain ⟨z, hz⟩ := hμ
  set N := Ideal.absNorm (Ideal.span {x}) with hN
  have hN0 : N ≠ 0 := by rwa [hN, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  have hxN : x ∣ (N : 𝓞 L) := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)
  obtain ⟨s, t, hst, hs, ht⟩ := split_coprime c N (Nat.pos_of_ne_zero hN0)
  refine ⟨s, ⟨left_ne_zero_of_mul (hst ▸ hN0), hs⟩, ?_⟩
  have h1 : x ∣ 1 - (-(c * z)) ^ N := by
    have : (c : 𝓞 L) * z = x * μ - 1 := hz.symm
    rw [this, show -(x * μ - 1) = 1 - x * μ by ring]
    have h := sub_dvd_pow_sub_pow (1 : 𝓞 L) (1 - x * μ) N
    rw [one_pow, sub_sub_cancel] at h
    exact (dvd_mul_right x μ).trans h
  have h2 : (t : 𝓞 L) ∣ (-(c * z)) ^ N := by
    rw [neg_mul_eq_mul_neg, mul_pow]
    exact dvd_mul_of_dvd_left (by exact_mod_cast Nat.cast_dvd_cast (α := 𝓞 L) ht) _
  obtain ⟨w, hw⟩ := h2
  rw [hw] at h1
  rw [hst] at hxN
  push_cast at hxN
  convert dvd_add (dvd_mul_of_dvd_right h1 (s : 𝓞 L)) (dvd_mul_of_dvd_left hxN w) using 1
  ring

/-- A nonzero representative. -/
def lift1 {c : ℕ} (a : Qc L c) : 𝓞 L :=
  if Quotient.out a = 0 then (c : 𝓞 L) else Quotient.out a

theorem qc_lift1 {c : ℕ} (a : Qc L c) : qc c (lift1 a) = a := by
  have h : qc c (Quotient.out a) = a := Ideal.Quotient.mk_out _
  unfold lift1
  split_ifs with h0
  · rw [← h, h0, map_zero, Ideal.Quotient.eq_zero_iff_dvd]
  · exact h

theorem lift1_ne {c : ℕ} (hc : c ≠ 0) (a : Qc L c) : lift1 a ≠ 0 := by
  unfold lift1; split_ifs with h0
  · exact_mod_cast hc
  · exact h0

/-! ### Most residues are units -/

theorem cardFactors_pow' (c k : ℕ) :
    ArithmeticFunction.cardFactors (c ^ k) = k * ArithmeticFunction.cardFactors c := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases k with _ | k <;> simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hc) hc, ih]; ring

theorem exists_prime_of_nonunit {c : ℕ} (hc : c ≠ 0) {x : 𝓞 L} (hx : ¬ IsUnit (qc c x)) :
    ∃ P ∈ normalizedFactors (Ideal.span {(c : 𝓞 L)}), x ∈ P := by
  have hne : Ideal.span {(c : 𝓞 L)} ⊔ Ideal.span {x} ≠ ⊤ := fun h ↦ hx (by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : (1 : 𝓞 L) ∈ _)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 hb
    refine IsUnit.of_mul_eq_one (qc c b) ?_
    rw [← map_mul, ← map_one (qc c), qc_eq, ← hab]
    simpa using Ideal.mem_span_singleton.1 ha)
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨P, (Ideal.mem_normalizedFactors_iff (span_ne hc)).2 ⟨hP.isPrime, le_sup_left.trans hle⟩,
    hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))⟩

/-- At least half of the residues modulo `c` are units. -/
theorem card_qc_le {c : ℕ} (hc : c ≠ 0)
    (hbig : ∀ p ∈ c.primeFactors,
      2 * (Module.finrank ℚ L * ArithmeticFunction.cardFactors c) ≤ p) :
    Nat.card (Qc L c) ≤ 2 * Nat.card (Qc L c)ˣ := by
  have := finite_qc (L := L) hc
  have := Fintype.ofFinite (Qc L c)
  set I : Ideal (𝓞 L) := Ideal.span {(c : 𝓞 L)}
  set F := (normalizedFactors I).toFinset
  set B := 2 * (Module.finrank ℚ L * ArithmeticFunction.cardFactors c) with hB
  have hI : Ideal.absNorm I = c ^ Module.finrank ℚ L := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hprod : ((normalizedFactors I).map Ideal.absNorm).prod = c ^ Module.finrank ℚ L := by
    rw [← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self (span_ne hc), hI]
  have hfac : ∀ P ∈ normalizedFactors I, 1 < Ideal.absNorm P ∧ Ideal.absNorm P ∣ c ^ Module.finrank ℚ L :=
    fun P hP ↦ by
      have hd : Ideal.absNorm P ∣ c ^ Module.finrank ℚ L := hprod ▸ Multiset.dvd_prod (Multiset.mem_map_of_mem _ hP)
      have h0 : Ideal.absNorm P ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero _ hc) hd
      have h1 : Ideal.absNorm P ≠ 1 := fun h ↦
        ((Ideal.mem_normalizedFactors_iff (span_ne hc)).1 hP).1.ne_top (Ideal.absNorm_eq_one_iff.1 h)
      exact ⟨by omega, hd⟩
  have hF : 2 * F.card ≤ B := by
    rw [hB, ← cardFactors_pow', ← hprod, ArithmeticFunction.cardFactors_multiset_prod
      (hprod ▸ pow_ne_zero _ hc)]
    refine Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans ?_)
    have := Multiset.card_nsmul_le_sum (s := ((normalizedFactors I).map Ideal.absNorm).map
      ArithmeticFunction.cardFactors) (a := 1) (fun k hk ↦ by
        obtain ⟨_, h, rfl⟩ := Multiset.mem_map.1 hk
        obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 h
        exact ArithmeticFunction.cardFactors_pos_iff_one_lt.2 (hfac P hP).1)
    simpa using this
  let S : Ideal (𝓞 L) → Finset (Qc L c) := fun P ↦ univ.filter fun a ↦ Quotient.out a ∈ P
  have hS : ∀ P ∈ F, B * (S P).card ≤ Fintype.card (Qc L c) := fun P hP ↦ by
    have hP' := Multiset.mem_toFinset.1 hP
    obtain ⟨h1, hd⟩ := hfac P hP'
    have hle : I ≤ P := ((Ideal.mem_normalizedFactors_iff (span_ne hc)).1 hP').2
    have hBP : B ≤ Ideal.absNorm P := by
      have hp := Nat.minFac_prime h1.ne'
      have hpc : (Ideal.absNorm P).minFac ∣ c := hp.dvd_of_dvd_pow ((Nat.minFac_dvd _).trans hd)
      exact (hbig _ (Nat.mem_primeFactors.2 ⟨hp, hpc, hc⟩)).trans
        (Nat.le_of_dvd (by omega) (Nat.minFac_dvd _))
    let H : AddSubgroup (Qc L c) := P.toAddSubgroup.map (qc c).toAddMonoidHom
    have hidx : H.index = Ideal.absNorm P := by
      rw [AddSubgroup.index_map_eq _ Ideal.Quotient.mk_surjective, Ideal.absNorm_eq_index]
      intro x hx
      exact hle (Ideal.Quotient.eq_zero_iff_mem.1 hx)
    have hcard : (S P).card ≤ Nat.card H := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_le_card_of_injective (fun a ↦ ⟨a.1, Quotient.out a.1,
        (mem_filter.1 a.2).2, Ideal.Quotient.mk_out _⟩) fun a b h ↦ ?_
      exact Subtype.ext (congrArg (fun z : H ↦ z.1) h)
    rw [← Nat.card_eq_fintype_card, ← H.index_mul_card, hidx]
    exact Nat.mul_le_mul hBP hcard
  have hcov : (univ : Finset (Qc L c)).card ≤ (univ.filter fun a : Qc L c ↦ IsUnit a).card +
      ∑ P ∈ F, (S P).card := by
    refine (card_le_card (t := (univ.filter fun a : Qc L c ↦ IsUnit a) ∪ F.biUnion S)
      fun a _ ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    by_cases ha : IsUnit a
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ha⟩)
    have ha' : qc c (Quotient.out a) = a := Ideal.Quotient.mk_out _
    obtain ⟨P, hP, hx⟩ := exists_prime_of_nonunit hc (ha' ▸ ha)
    exact mem_union_right _ (mem_biUnion.2 ⟨P, Multiset.mem_toFinset.2 hP,
      mem_filter.2 ⟨mem_univ _, hx⟩⟩)
  have hU : (univ.filter fun a : Qc L c ↦ IsUnit a).card ≤ Nat.card (Qc L c)ˣ := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun a ↦ (mem_filter.1 a.2).2.unit) fun a b h ↦
      Subtype.ext (congrArg Units.val h)
  have hsum : 2 * ∑ P ∈ F, (S P).card ≤ Fintype.card (Qc L c) := by
    rcases Nat.eq_zero_or_pos F.card with h0 | h0
    · simp [card_eq_zero.1 h0]
    refine Nat.le_of_mul_le_mul_left (c := F.card) ?_ h0
    calc F.card * (2 * ∑ P ∈ F, (S P).card) = ∑ P ∈ F, 2 * F.card * (S P).card := by
          rw [← mul_sum]; ring
      _ ≤ ∑ P ∈ F, Fintype.card (Qc L c) := sum_le_sum fun P hP ↦
          (Nat.mul_le_mul_right _ hF).trans (hS P hP)
      _ = _ := by simp
  rw [card_univ] at hcov
  rw [Nat.card_eq_fintype_card (α := Qc L c)]
  omega

/-! ### The quotient by the units coming from `R` -/

variable (R : Subalgebra ℤ (𝓞 L))

/-- The index of `R`. -/
abbrev ix : ℕ := R.toSubmodule.toAddSubgroup.index

theorem ix_mul_mem (y : 𝓞 L) : (ix R : 𝓞 L) * y ∈ R := by
  have := AddSubgroup.nsmul_index_mem R.toSubmodule.toAddSubgroup y
  rwa [nsmul_eq_mul] at this

theorem mem_of_qc_eq {x y : 𝓞 L} (h : qc (ix R) x = qc (ix R) y) (hy : y ∈ R) : x ∈ R := by
  obtain ⟨z, hz⟩ := qc_eq.1 h
  rw [← sub_add_cancel x y, hz]; exact add_mem (ix_mul_mem R z) hy

theorem mem_of_adm_mul {s : ℕ} (hs : s ∈ admN (ix R)) {x : 𝓞 L} (h : (s : 𝓞 L) * x ∈ R) :
    x ∈ R := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hs.2
  have h' := congrArg (Int.cast : ℤ → 𝓞 L) hab
  push_cast at h'
  rw [show x = a * (s * x) + ix R * (b * x) by linear_combination -x * h']
  exact add_mem (mul_mem (intCast_mem R a) h) (ix_mul_mem R _)

/-- The image of `R` in `𝓞 L / c`. -/
def imgA : AddSubgroup (Qc L (ix R)) := R.toSubmodule.toAddSubgroup.map (qc (ix R)).toAddMonoidHom

theorem qc_mem_imgA {x : 𝓞 L} : qc (ix R) x ∈ imgA R ↔ x ∈ R :=
  ⟨fun ⟨_, hy, h⟩ ↦ mem_of_qc_eq R h.symm hy, fun h ↦ ⟨x, h, rfl⟩⟩

theorem index_imgA : (imgA R).index = ix R := by
  refine AddSubgroup.index_map_eq _ Ideal.Quotient.mk_surjective fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 hx
  exact ix_mul_mem R z

/-- The units of a finite ring lying in a multiplicative set. -/
def unitsIn {A : Type} [CommRing A] [Finite A] (S : Submonoid A) : Subgroup Aˣ :=
  Subgroup.ofDiv {a | (a : A) ∈ S} ⟨1, S.one_mem⟩
    (by
      intro a ha a' ha'
      have hinv : a'⁻¹ = a' ^ (Nat.card Aˣ - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel Nat.card_pos,
          pow_card_eq_one']
      change ((a * a'⁻¹ : Aˣ) : A) ∈ S
      rw [hinv, Units.val_mul, Units.val_pow_eq_pow_val]
      exact S.mul_mem ha (S.pow_mem ha' _))

variable {R} in
/-- The units modulo `c` coming from `R`. -/
def imgU (hc : ix R ≠ 0) : Subgroup (Qc L (ix R))ˣ :=
  @unitsIn _ _ (finite_qc hc) (R.toSubmonoid.map (qc (ix R)).toMonoidHom)

theorem mem_imgU (hc : ix R ≠ 0) {a : (Qc L (ix R))ˣ} : a ∈ imgU hc ↔ (a : Qc L (ix R)) ∈ imgA R :=
  Iff.rfl

theorem card_imgU_le (hc : ix R ≠ 0) : Nat.card (imgU hc) ≤ Nat.card (imgA R) := by
  have := finite_qc (L := L) hc
  exact Nat.card_le_card_of_injective (fun a ↦ ⟨((a : (Qc L (ix R))ˣ) : Qc L (ix R)), a.2⟩)
    fun a b h ↦ Subtype.ext (Units.ext (congrArg (fun z : imgA R ↦ z.1) h))

theorem le_index_imgU (hc : ix R ≠ 0)
    (hbig : ∀ p ∈ (ix R).primeFactors,
      2 * (Module.finrank ℚ L * ArithmeticFunction.cardFactors (ix R)) ≤ p) :
    ix R ≤ 2 * (imgU hc).index := by
  have := finite_qc (L := L) hc
  have h1 := card_qc_le hc hbig
  rw [← (imgA R).index_mul_card, index_imgA, ← (imgU hc).index_mul_card] at h1
  have h2 : 0 < Nat.card (imgA R) := Nat.card_pos
  refine Nat.le_of_mul_le_mul_right (c := Nat.card (imgA R)) (h1.trans ?_) h2
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_imgU_le R hc))

/-- The units of norm one. -/
def N1 (L : Type) [Field L] [NumberField L] : Subgroup (𝓞 L)ˣ :=
  ((Units.map (Algebra.norm ℚ (S := L))).comp (Units.map (algebraMap (𝓞 L) L).toMonoidHom)).ker

theorem mem_N1 {s : (𝓞 L)ˣ} : s ∈ N1 L ↔ Algebra.norm ℚ ((s : 𝓞 L) : L) = 1 := by
  rw [N1, MonoidHom.mem_ker, Units.ext_iff]; rfl

theorem exists_N1 (hodd : Odd (Module.finrank ℚ L)) (l : (𝓞 L)ˣ) :
    ∃ l' ∈ N1 L, l' = l ∨ l' = -l := by
  rcases (abs_eq zero_le_one).1 (NumberField.Units.norm L l) with h | h
  · exact ⟨l, mem_N1.2 h, Or.inl rfl⟩
  refine ⟨-l, mem_N1.2 ?_, Or.inr rfl⟩
  have : (((-l : (𝓞 L)ˣ) : 𝓞 L) : L) = (-1) * (l : L) := by simp
  rw [this, map_mul, h, show (-1 : L) = algebraMap ℚ L (-1) by simp, Algebra.norm_algebraMap,
    hodd.neg_one_pow]; norm_num

/-- `x / y` lies in `R` up to a denominator prime to the index. -/
def Rel (x y : 𝓞 L) : Prop := ∃ s ∈ admN (ix R), ∃ w ∈ R, (s : 𝓞 L) * x = y * w

/-- Classes of `G / H` modulo the image of `N`. -/
theorem exists_classes_abs {X G : Type} [CommGroup X] [CommGroup G] [Finite G] (H : Subgroup G)
    (ρ : X →* G) (N : Subgroup X) (hN : ∀ l, ∃ l' ∈ N, ρ l' * (ρ l)⁻¹ ∈ H) :
    ∃ (Λ K : Type) (_ : Finite Λ) (_ : Finite K) (g : Λ → G) (σ : K → X),
      H.index = Nat.card K * Nat.card Λ ∧
      (∀ i j l, ∀ a ∈ H, ∀ d ∈ H, a * (ρ l * g j) = g i * d → i = j) ∧
      (∀ k, σ k ∈ N) ∧ ∀ k k', ρ ((σ k)⁻¹ * σ k') ∈ H → k = k' := by
  let φ : X →* G ⧸ H := (QuotientGroup.mk' H).comp ρ
  have hφ : ∀ l, φ l = 1 ↔ ρ l ∈ H := fun l ↦ QuotientGroup.eq_one_iff _
  have hσ : ∀ k : N.map φ, ∃ s ∈ N, φ s = k := fun k ↦ k.2
  choose σ hσ1 hσ2 using hσ
  let g : (G ⧸ H) ⧸ N.map φ → G := fun i ↦ (i.out : G ⧸ H).out
  have hg : ∀ i, (((g i : G ⧸ H)) : (G ⧸ H) ⧸ N.map φ) = i := fun i ↦ by
    simp only [g, QuotientGroup.out_eq']
  refine ⟨(G ⧸ H) ⧸ N.map φ, N.map φ, inferInstance, inferInstance, g, σ,
    (N.map φ).card_mul_index.symm, fun i j l a ha d hd h ↦ ?_, hσ1,
    fun k k' h ↦ ?_⟩
  · obtain ⟨l', hl', he⟩ := hN l
    have he' : φ l' = φ l := by
      change (ρ l' : G ⧸ H) = ρ l
      rwa [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
    have h1 : φ l * (g j : G ⧸ H) = g i := by
      have := congrArg (QuotientGroup.mk' H) h
      rwa [map_mul, map_mul, map_mul,
        show QuotientGroup.mk' H a = 1 from (QuotientGroup.eq_one_iff a).2 ha,
        show QuotientGroup.mk' H d = 1 from (QuotientGroup.eq_one_iff d).2 hd, one_mul,
        mul_one] at this
    rw [← hg i, ← hg j, ← h1, ← he', mul_comm,
      QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem φ hl')]
  · have := (hφ _).2 h
    rw [map_mul, map_inv, inv_mul_eq_one, hσ2, hσ2] at this
    exact Subtype.ext this

/-- Representatives of `(𝓞 L / c)ˣ / (𝓞 L)¹ (R / c)ˣ` and of `(𝓞 L)¹ / R¹`. -/
theorem exists_classes (hc : ix R ≠ 0) (hodd : Odd (Module.finrank ℚ L))
    (hbig : ∀ p ∈ (ix R).primeFactors,
      2 * (Module.finrank ℚ L * ArithmeticFunction.cardFactors (ix R)) ≤ p) :
    ∃ (Λ K : Type) (_ : Finite Λ) (_ : Finite K) (lam : Λ → 𝓞 L) (σ : K → (𝓞 L)ˣ),
      ix R ≤ 2 * (Nat.card K * Nat.card Λ) ∧ (∀ i, Gd (ix R) (lam i)) ∧
      (∀ i j (l : (𝓞 L)ˣ), Rel R (l * lam j) (lam i) → i = j) ∧
      (∀ k, Algebra.norm ℚ ((σ k : 𝓞 L) : L) = 1) ∧
      ∀ k k', ((((σ k)⁻¹ * σ k' : (𝓞 L)ˣ) : 𝓞 L)) ∈ R → k = k' := by
  have := finite_qc (L := L) hc
  let ρ : (𝓞 L)ˣ →* (Qc L (ix R))ˣ := Units.map (qc (L := L) (ix R)).toMonoidHom
  have hρ : ∀ s : (𝓞 L)ˣ, ρ s ∈ imgU hc ↔ (s : 𝓞 L) ∈ R := fun s ↦ qc_mem_imgA R
  have hN : ∀ l, ∃ l' ∈ N1 L, ρ l' * (ρ l)⁻¹ ∈ imgU hc := fun l ↦ by
    obtain ⟨l', hl', h⟩ := exists_N1 hodd l
    refine ⟨l', hl', ?_⟩
    rw [← map_inv, ← map_mul, hρ]
    rcases h with rfl | rfl <;> simp
  obtain ⟨Λ, K, _, _, g, σ, hcard, hg, hσ1, hσ2⟩ := exists_classes_abs (imgU hc) ρ (N1 L) hN
  refine ⟨Λ, K, inferInstance, inferInstance, fun i ↦ lift1 (g i : Qc L (ix R)), σ, ?_,
    fun i ↦ ?_, ?_, fun k ↦ mem_N1.1 (hσ1 k), fun k k' h ↦ hσ2 k k' ((hρ _).2 h)⟩
  · rw [← hcard]; exact le_index_imgU R hc hbig
  · exact gd_of_isUnit (lift1_ne hc _) (by rw [qc_lift1]; exact (g i).isUnit)
  · rintro i j l ⟨s, hs, w, hw, he⟩
    have he' := congrArg (qc (ix R)) he
    simp only [map_mul, qc_lift1] at he'
    have hwu : IsUnit (qc (ix R) w) := isUnit_of_mul_isUnit_right (he' ▸
      (isUnit_qc hs).mul ((l.isUnit.map _).mul (g j).isUnit))
    exact hg i j l (isUnit_qc (L := L) hs).unit ((qc_mem_imgA R).2 (natCast_mem R s)) hwu.unit
      ((qc_mem_imgA R).2 hw) (Units.ext (by simpa [ρ] using he'))

end

end CountPart.OR
