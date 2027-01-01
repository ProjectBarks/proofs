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

public import OddDegreeKernel.Prelude

/-!
# Square classes of units in a subring of finite odd index

Let `R` be a subring of finite odd index `I` in the ring of integers `O` of a number field.
The units of `O` fall into at most `4 ^ Ω(I)` classes such that two units in one class differ
by a square times a unit lying in `R`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.CongUnits

open NumberField Finset UniqueFactorizationMonoid

attribute [local instance] Classical.propDecidable

/-! ### Finite abelian groups -/

/-- If `G / G²` has at most `|Q|` elements, so has `Im / Im²` for the image of any `ψ`. -/
theorem exists_sq_classes {X G Q : Type} [CommGroup X] [CommGroup G] [Finite G] [Fintype Q]
    (ψ : X →* G) (χ : G → Q) (hχ : ∀ g g', χ g = χ g' → ∃ h, g = g' * h ^ 2) :
    ∃ (Q' : Type) (_ : Finite Q') (f : X → Q'), Nat.card Q' ≤ Fintype.card Q ∧
      ∀ x y, f x = f y → ∃ w, ψ x = ψ (y * w ^ 2) := by
  let sqG : G →* G := powMonoidHom 2
  let sqI : ψ.range →* ψ.range := powMonoidHom 2
  have h1 : sqG.range.index ≤ Fintype.card Q := by
    rw [Subgroup.index_eq_card, ← Nat.card_eq_fintype_card (α := Q)]
    refine Nat.card_le_card_of_injective (fun c : G ⧸ sqG.range => χ c.out) fun c c' e => ?_
    obtain ⟨h, hh⟩ := hχ _ _ e
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq_iff_div_mem, hh]
    exact ⟨h, by simp [sqG]⟩
  have h2 : Nat.card sqI.ker ≤ Nat.card sqG.ker := by
    refine Nat.card_le_card_of_injective (fun c => ⟨c.1.1, congrArg Subtype.val c.2⟩)
      fun c c' e => Subtype.ext (Subtype.ext (congrArg (fun z : sqG.ker => z.1) e))
  refine ⟨ψ.range ⧸ sqI.range, inferInstance, fun x => (ψ.rangeRestrict x : _), ?_, ?_⟩
  · rw [← Subgroup.index_eq_card, Subgroup.index_range]
    rw [Subgroup.index_range] at h1
    exact h2.trans h1
  · intro x y e
    obtain ⟨⟨_, w, rfl⟩, hw⟩ := QuotientGroup.eq_iff_div_mem.1 e
    refine ⟨w, ?_⟩
    have := congrArg Subtype.val hw
    simp only [sqI, powMonoidHom_apply, SubgroupClass.coe_pow, Subgroup.coe_div,
      MonoidHom.coe_rangeRestrict] at this
    rw [map_mul, map_pow, this, mul_div_cancel]

/-! ### Squares modulo the conductor -/

variable {L : Type} [Field L] [NumberField L]

/-- The conductor of `R` in `O`. -/
def cond (R : Subalgebra ℤ (𝓞 L)) : Ideal (𝓞 L) where
  carrier := {a | ∀ b, a * b ∈ R}
  add_mem' ha hb c := by rw [add_mul]; exact add_mem (ha c) (hb c)
  zero_mem' c := by simp
  smul_mem' c a ha b := by rw [smul_eq_mul, mul_comm c, mul_assoc]; exact ha _

theorem cond_le {R : Subalgebra ℤ (𝓞 L)} {a : 𝓞 L} (h : a ∈ cond R) : a ∈ R := by
  simpa using h 1

/-- The primes containing the conductor. -/
noncomputable def bad (R : Subalgebra ℤ (𝓞 L)) : Finset (Ideal (𝓞 L)) :=
  (normalizedFactors (cond R)).toFinset

/-- `P` and `P'` have the same trace on `R`. -/
def Same (R : Subalgebra ℤ (𝓞 L)) (P P' : Ideal (𝓞 L)) : Prop := ∀ b ∈ R, b ∈ P ↔ b ∈ P'

/-- `R` maps onto `O / P`. -/
def Onto (R : Subalgebra ℤ (𝓞 L)) (P : Ideal (𝓞 L)) : Prop := ∀ x, ∃ b ∈ R, x - b ∈ P

/-- `x` is a square modulo `P`. -/
def SqMod (P : Ideal (𝓞 L)) (x : 𝓞 L) : Prop := ∃ w, x - w ^ 2 ∈ P

/-- The primes at which a square class has to be recorded. -/
noncomputable def rel (R : Subalgebra ℤ (𝓞 L)) : Finset (Ideal (𝓞 L)) :=
  (bad R).filter fun P => ¬ Onto R P ∨ ∃ P' ∈ bad R, P' ≠ P ∧ Same R P P'

section
variable {R : Subalgebra ℤ (𝓞 L)} (hc : cond R ≠ ⊥)
include hc

theorem mem_bad {P : Ideal (𝓞 L)} : P ∈ bad R ↔ P.IsPrime ∧ cond R ≤ P := by
  rw [bad, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hc]

theorem bad_ne_bot {P : Ideal (𝓞 L)} (hP : P ∈ bad R) : P ≠ ⊥ := fun h =>
  hc (le_bot_iff.1 (h ▸ ((mem_bad hc).1 hP).2))

theorem bad_prime {P : Ideal (𝓞 L)} (hP : P ∈ bad R) : P.IsPrime := ((mem_bad hc).1 hP).1

theorem bad_max {P : Ideal (𝓞 L)} (hP : P ∈ bad R) : P.IsMaximal :=
  have := bad_prime hc hP; Ring.HasFiniteQuotients.maximalOfPrime (bad_ne_bot hc hP)

theorem finite_quot {P : Ideal (𝓞 L)} (hP : P ∈ bad R) : Finite (𝓞 L ⧸ P) :=
  Ring.HasFiniteQuotients.finiteQuotient (bad_ne_bot hc hP)

/-- Some positive power of an element outside `P` is `1` modulo `P`. -/
theorem exists_pow_sub_one {P : Ideal (𝓞 L)} (hP : P ∈ bad R) {x : 𝓞 L} (hx : x ∉ P) :
    ∃ k, 0 < k ∧ x ^ k - 1 ∈ P := by
  have := bad_max hc hP
  have := finite_quot hc hP
  let := Ideal.Quotient.field P
  have hx' : Ideal.Quotient.mk P x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.1 hx
  refine ⟨Nat.card (𝓞 L ⧸ P)ˣ, Nat.card_pos, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero]
  have := congrArg Units.val (pow_card_eq_one' (x := Units.mk0 _ hx'))
  rwa [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this

/-- Chinese remainders inside a subring `S`, for a family of primes with distinct traces. -/
theorem crt (S : Subalgebra ℤ (𝓞 L)) (T : Finset (Ideal (𝓞 L))) (hT : T ⊆ bad R)
    (hsep : ∀ P ∈ T, ∀ P' ∈ T, P ≠ P' → ∃ c ∈ S, c ∈ P' ∧ c ∉ P) (x : Ideal (𝓞 L) → 𝓞 L)
    (hx : ∀ P ∈ T, x P ∈ S) : ∃ y ∈ S, ∀ P ∈ T, y - x P ∈ P := by
  have key : ∀ P ∈ T, ∃ e ∈ S, e - 1 ∈ P ∧ ∀ P' ∈ T, P' ≠ P → e ∈ P' := by
    intro P hP
    have := bad_prime hc (hT hP)
    have : ∀ T' ⊆ T.erase P, ∃ e ∈ S, e ∉ P ∧ ∀ P' ∈ T', e ∈ P' := by
      intro T'
      induction T' using Finset.induction_on with
      | empty => exact fun _ => ⟨1, one_mem _, (Ideal.ne_top_iff_one P).1 (bad_prime hc (hT hP)).ne_top,
          by simp⟩
      | insert Q T' _ ih =>
        intro hsub
        obtain ⟨e, he, heP, he'⟩ := ih ((subset_insert _ _).trans hsub)
        obtain ⟨hQP, hQ⟩ := mem_erase.1 (hsub (mem_insert_self _ _))
        obtain ⟨c, hc, hcQ, hcP⟩ := hsep P hP Q hQ hQP.symm
        refine ⟨e * c, mul_mem he hc, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim heP hcP,
          fun P' hP' => ?_⟩
        rcases mem_insert.1 hP' with rfl | hP'
        · exact Ideal.mul_mem_left _ _ hcQ
        · exact Ideal.mul_mem_right _ _ (he' _ hP')
    obtain ⟨e, he, heP, he'⟩ := this _ subset_rfl
    obtain ⟨k, hk, hk1⟩ := exists_pow_sub_one hc (hT hP) heP
    exact ⟨e ^ k, pow_mem he k, hk1, fun P' hP' hne =>
      Ideal.pow_mem_of_mem _ (he' P' (mem_erase.2 ⟨hne, hP'⟩)) k hk⟩
  choose! e he he1 he0 using key
  refine ⟨∑ P ∈ T, x P * e P, sum_mem fun P hP => mul_mem (hx P hP) (he P hP), fun P hP => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [map_sub, map_sum, map_mul]
  rw [sum_eq_single_of_mem P hP fun P' hP' hne => by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (he0 P' hP' P hP hne.symm), mul_zero]]
  have := Ideal.Quotient.eq.2 (he1 P hP)
  rw [this]; simp

theorem crt_top (T : Finset (Ideal (𝓞 L))) (hT : T ⊆ bad R) (x : Ideal (𝓞 L) → 𝓞 L) :
    ∃ y, ∀ P ∈ T, y - x P ∈ P := by
  obtain ⟨y, -, hy⟩ := crt hc ⊤ T hT (fun P hP P' hP' hne => by
    have := bad_max hc (hT hP')
    obtain ⟨c, hc, hc'⟩ := IsConcreteLE.not_le_iff_exists.1 fun h : P' ≤ P =>
      hne (Ideal.IsMaximal.eq_of_le ‹_› (bad_prime hc (hT hP)).ne_top h).symm
    exact ⟨c, trivial, hc, hc'⟩) x fun _ _ => trivial
  exact ⟨y, hy⟩

/-! ### The number of relevant primes -/

/-- The additive group `R + ⋂ P ∈ T`. -/
def lay (R : Subalgebra ℤ (𝓞 L)) (T : Finset (Ideal (𝓞 L))) : AddSubgroup (𝓞 L) :=
  R.toSubmodule.toAddSubgroup ⊔ (⨅ P ∈ T, P).toAddSubgroup

omit hc in
theorem mem_inf {T : Finset (Ideal (𝓞 L))} {y : 𝓞 L} : y ∈ (⨅ P ∈ T, P) ↔ ∀ P ∈ T, y ∈ P := by
  simp [Submodule.mem_iInf]

omit hc in
theorem mem_lay {T : Finset (Ideal (𝓞 L))} {y : 𝓞 L} :
    y ∈ lay R T ↔ ∃ b ∈ R, ∀ P ∈ T, y - b ∈ P := by
  rw [lay, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨b, hb, z, hz, rfl⟩
    exact ⟨b, hb, by simpa using mem_inf.1 hz⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, y - b, mem_inf.2 h, by simp⟩

omit hc in
theorem card_le_of_steps (hI : R.toSubmodule.toAddSubgroup.index ≠ 0)
    (T0 S : Finset (Ideal (𝓞 L)))
    (hstep : ∀ S' ⊆ S, ∀ P ∈ S, P ∉ S' → ∃ y, (∀ P' ∈ T0 ∪ S', y ∈ P') ∧
      y ∉ lay R (insert P (T0 ∪ S'))) :
    ArithmeticFunction.cardFactors (lay R T0).index + S.card ≤
      ArithmeticFunction.cardFactors (lay R (T0 ∪ S)).index := by
  have hne : ∀ T, (lay R T).index ≠ 0 := fun T h =>
    hI (Nat.eq_zero_of_zero_dvd (h ▸ AddSubgroup.index_dvd_of_le le_sup_left))
  induction S using Finset.induction_on with
  | empty => simp
  | insert P S hP ih =>
    have ih := ih fun S' hS' Q hQ => hstep S' (hS'.trans (subset_insert _ _)) Q
      (mem_insert_of_mem hQ)
    obtain ⟨y, hy, hy'⟩ := hstep S (subset_insert _ _) P (mem_insert_self _ _) hP
    rw [union_insert, card_insert_of_notMem hP]
    have hle : lay R (insert P (T0 ∪ S)) ≤ lay R (T0 ∪ S) :=
      sup_le_sup_left (fun z hz => mem_inf.2 fun Q hQ =>
        mem_inf.1 hz Q (mem_insert_of_mem hQ)) _
    have hmul := AddSubgroup.relIndex_mul_index hle
    have h1 : (lay R (insert P (T0 ∪ S))).relIndex (lay R (T0 ∪ S)) ≠ 1 := fun h =>
      hy' (AddSubgroup.relIndex_eq_one.1 h (AddSubgroup.mem_sup_right (mem_inf.2 hy)))
    have h0 := hne (insert P (T0 ∪ S))
    rw [← hmul] at h0 ⊢
    rw [ArithmeticFunction.cardFactors_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
    have := ArithmeticFunction.cardFactors_pos_iff_one_lt.2
      (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨left_ne_zero_of_mul h0, h1⟩)
    omega

omit hc in
theorem Same.symm {P P' : Ideal (𝓞 L)} (h : Same R P P') : Same R P' P :=
  fun b hb => (h b hb).symm

omit hc in
theorem Same.trans {P P' P'' : Ideal (𝓞 L)} (h : Same R P P') (h' : Same R P' P'') :
    Same R P P'' := fun b hb => (h b hb).trans (h' b hb)

omit hc in
/-- A chosen prime with the same trace on `R` as `P`. -/
noncomputable def rep (R : Subalgebra ℤ (𝓞 L)) (P : Ideal (𝓞 L)) : Ideal (𝓞 L) :=
  Classical.epsilon fun Q => Q ∈ bad R ∧ Same R P Q

omit hc in
theorem rep_spec {P : Ideal (𝓞 L)} (hP : P ∈ bad R) : rep R P ∈ bad R ∧ Same R P (rep R P) :=
  Classical.epsilon_spec (p := fun Q => Q ∈ bad R ∧ Same R P Q) ⟨P, hP, fun _ _ => Iff.rfl⟩

omit hc in
theorem rep_eq {P P' : Ideal (𝓞 L)} (h : Same R P P') : rep R P = rep R P' := by
  unfold rep; congr 1; funext Q
  exact propext (and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩)

/-- An element of the primes in `K` congruent to `x` modulo `P`. -/
theorem exists_lift {K : Finset (Ideal (𝓞 L))} {P : Ideal (𝓞 L)} (hK : insert P K ⊆ bad R)
    (hP : P ∉ K) (x : 𝓞 L) : ∃ y, (∀ P' ∈ K, y ∈ P') ∧ y - x ∈ P := by
  obtain ⟨y, hy⟩ := crt_top hc _ hK fun Q => if Q = P then x else 0
  refine ⟨y, fun Q hQ => ?_, by simpa using hy P (mem_insert_self _ _)⟩
  have : Q ≠ P := fun e => hP (e ▸ hQ)
  simpa [this] using hy Q (mem_insert_of_mem hQ)

theorem card_rel_le (hI : R.toSubmodule.toAddSubgroup.index ≠ 0) :
    (rel R).card ≤ 2 * ArithmeticFunction.cardFactors R.toSubmodule.toAddSubgroup.index := by
  have hsub : ∀ P ∈ rel R, P ∈ bad R := fun P hP => (mem_filter.1 hP).1
  let T0 := (rel R).filter fun P => rep R P = P
  let S1 := T0.filter fun P => ¬ Onto R P
  let S2 := (rel R).filter fun P => ¬ rep R P = P
  have hT0 : T0 ⊆ bad R := fun P hP => hsub P (mem_filter.1 hP).1
  have hS1 : S1 ⊆ T0 := filter_subset _ _
  have h1 := card_le_of_steps hI ∅ S1 fun S' hS' P hP hPS => by
    rw [empty_union]
    have ho := (mem_filter.1 hP).2
    unfold Onto at ho; push Not at ho
    obtain ⟨x, hx⟩ := ho
    obtain ⟨y, hy, hyx⟩ := exists_lift hc (insert_subset (hT0 (hS1 hP))
      (hS'.trans (hS1.trans hT0))) hPS x
    refine ⟨y, hy, fun h => ?_⟩
    obtain ⟨b, hb, hb'⟩ := mem_lay.1 h
    exact hx b hb (by convert sub_mem (hb' P (mem_insert_self _ _)) hyx using 1; ring)
  rw [empty_union] at h1
  have hrep : ∀ P ∈ rel R, rep R P ∈ T0 := fun P hP => by
    by_cases hr : rep R P = P
    · rw [hr]; exact mem_filter.2 ⟨hP, hr⟩
    obtain ⟨hrb, hrs⟩ := rep_spec (hsub P hP)
    exact mem_filter.2 ⟨mem_filter.2 ⟨hrb, Or.inr ⟨P, hsub P hP, Ne.symm hr, hrs.symm⟩⟩,
      (rep_eq hrs).symm⟩
  have mono : ∀ {A B : Finset (Ideal (𝓞 L))}, A ⊆ B →
      ArithmeticFunction.cardFactors (lay R A).index ≤
        ArithmeticFunction.cardFactors (lay R B).index := fun {A B} hAB => by
    have hle : lay R B ≤ lay R A := sup_le_sup_left
      (fun z hz => mem_inf.2 fun Q hQ => mem_inf.1 hz Q (hAB hQ)) _
    have hne : (lay R B).index ≠ 0 := fun h =>
      hI (Nat.eq_zero_of_zero_dvd (h ▸ AddSubgroup.index_dvd_of_le le_sup_left))
    have hmul := AddSubgroup.relIndex_mul_index hle
    rw [← hmul] at hne ⊢
    rw [ArithmeticFunction.cardFactors_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]
    omega
  have h2 := card_le_of_steps hI T0 S2 fun S' hS' P hP hPS => by
    obtain ⟨hPr, hr⟩ := mem_filter.1 hP
    have hPb := hsub P hPr
    have hrs := (rep_spec hPb).2
    have hrK : rep R P ∈ T0 ∪ S' := mem_union_left _ (hrep P hPr)
    have hK : insert P (T0 ∪ S') ⊆ bad R := insert_subset hPb (union_subset hT0
      fun Q hQ => hsub Q (mem_filter.1 (hS' hQ)).1)
    have hPK : P ∉ T0 ∪ S' := fun h => (mem_union.1 h).elim
      (fun h => hr (mem_filter.1 h).2) hPS
    obtain ⟨y, hy, hyx⟩ := exists_lift hc hK hPK 1
    refine ⟨y, hy, fun h => ?_⟩
    obtain ⟨b, hb, hb'⟩ := mem_lay.1 h
    have h1 : b ∈ rep R P := by
      simpa using sub_mem (hy _ hrK) (hb' _ (mem_insert_of_mem hrK))
    have h2 : (1 : 𝓞 L) ∈ P := by
      convert sub_mem (add_mem (hb' P (mem_insert_self _ _)) ((hrs b hb).2 h1)) hyx using 1
      ring
    exact (Ideal.ne_top_iff_one P).1 (bad_prime hc hPb).ne_top h2
  have h3 := mono hS1
  have h4 : ArithmeticFunction.cardFactors (lay R (T0 ∪ S2)).index ≤
      ArithmeticFunction.cardFactors R.toSubmodule.toAddSubgroup.index := by
    have hmul := AddSubgroup.relIndex_mul_index
      (le_sup_left : R.toSubmodule.toAddSubgroup ≤ lay R (T0 ∪ S2))
    rw [← hmul] at hI
    rw [← hmul, ArithmeticFunction.cardFactors_mul (left_ne_zero_of_mul hI)
      (right_ne_zero_of_mul hI)]
    exact Nat.le_add_left _ _
  -- every free representative has a partner
  have h7 := card_filter_add_card_filter_not (s := T0) fun P => ¬ Onto R P
  have h5 : T0.card ≤ S1.card + S2.card := by
    rw [← h7]
    refine Nat.add_le_add_left ((card_le_card fun P hP => ?_).trans (card_image_le (f := rep R))) _
    obtain ⟨hP0, ho⟩ := mem_filter.1 hP
    obtain ⟨hPr, hr⟩ := mem_filter.1 hP0
    obtain ⟨Q, hQ, hne, hs⟩ := (mem_filter.1 hPr).2.resolve_left ho
    have hQr : rep R Q = P := (rep_eq hs).symm.trans hr
    exact mem_image.2 ⟨Q, mem_filter.2 ⟨mem_filter.2 ⟨hQ, Or.inr ⟨P, hsub P hPr, hne.symm,
      hs.symm⟩⟩, by rw [hQr]; exact hne.symm⟩, hQr⟩
  have h6 := card_filter_add_card_filter_not (s := rel R) fun P => rep R P = P
  change T0.card + S2.card = _ at h6
  omega

/-! ### Squares modulo the conductor -/

/-- `x` lies in no prime containing the conductor. -/
def Ok (R : Subalgebra ℤ (𝓞 L)) (x : 𝓞 L) : Prop := ∀ P ∈ bad R, x ∉ P

theorem isNilpotent_mk {x : 𝓞 L} (hx : ∀ P ∈ bad R, x ∈ P) :
    IsNilpotent (Ideal.Quotient.mk (cond R) x) := by
  obtain ⟨k, hk⟩ : x ∈ (cond R).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    exact fun P hP => hx P ((mem_bad hc).2 ⟨hP.2, hP.1⟩)
  exact ⟨k, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hk⟩

omit hc in
theorem mem_of_sub_mem {P : Ideal (𝓞 L)} {x y : 𝓞 L} (h : x - y ∈ P) : x ∈ P ↔ y ∈ P :=
  ⟨fun hx => by simpa using sub_mem hx h, fun hy => by simpa using add_mem h hy⟩

theorem Ok.congr {x y : 𝓞 L} (hy : Ok R y) (h : ∀ P ∈ bad R, x - y ∈ P) : Ok R x :=
  fun P hP => mt (mem_of_sub_mem (h P hP)).1 (hy P hP)

theorem Ok.mul {x y : 𝓞 L} (hx : Ok R x) (hy : Ok R y) : Ok R (x * y) := fun P hP h =>
  ((bad_prime hc hP).mem_or_mem h).elim (hx P hP) (hy P hP)

theorem Ok.pow {x : 𝓞 L} (hx : Ok R x) (k : ℕ) : Ok R (x ^ k) := fun P hP h =>
  hx P hP ((bad_prime hc hP).mem_of_pow_mem k h)

theorem exists_inv {x : 𝓞 L} (hx : Ok R x) : ∃ e, ∀ P ∈ bad R, x * e - 1 ∈ P := by
  have : ∀ P ∈ bad R, ∃ e, x * e - 1 ∈ P := fun P hP => by
    obtain ⟨k, hk, h⟩ := exists_pow_sub_one hc hP (hx P hP)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨x ^ k, by rwa [← pow_succ']⟩
  choose! e he using this
  obtain ⟨e', he'⟩ := crt_top hc _ subset_rfl e
  refine ⟨e', fun P hP => ?_⟩
  convert add_mem (Ideal.mul_mem_left P x (he' P hP)) (he P hP) using 1; ring

theorem Ok.isUnit {x : 𝓞 L} (hx : Ok R x) : IsUnit (Ideal.Quotient.mk (cond R) x) := by
  obtain ⟨e, he⟩ := exists_inv hc hx
  have := (isNilpotent_mk hc he).isUnit_add_one
  rw [map_sub, map_one, sub_add_cancel, map_mul] at this
  exact isUnit_of_mul_isUnit_left this

theorem ok_of_isUnit {x : 𝓞 L} (hx : IsUnit (Ideal.Quotient.mk (cond R) x)) : Ok R x :=
  fun P hP h => by
    have := bad_prime hc hP
    have := hx.map (Ideal.Quotient.factor ((mem_bad hc).1 hP).2)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.2 h] at this
    exact not_isUnit_zero this

omit hc in
theorem sqMod_iff {P : Ideal (𝓞 L)} {x : 𝓞 L} : SqMod P x ↔ IsSquare (Ideal.Quotient.mk P x) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨Ideal.Quotient.mk P w, by rw [Ideal.Quotient.eq.2 hw, map_pow, sq]⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨w, Ideal.Quotient.eq.1 (by rw [hw, map_pow, sq])⟩

omit hc in
theorem exists_sq_of_iff {K : Type} [Field K] [Finite K] (hK : ringChar K ≠ 2) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : IsSquare x ↔ IsSquare y) : ∃ w, x = y * w ^ 2 := by
  have := Fintype.ofFinite K
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  rw [FiniteField.isSquare_iff hK hx, FiniteField.isSquare_iff hK hy] at h
  have he : x ^ (Fintype.card K / 2) = y ^ (Fintype.card K / 2) := by
    rcases FiniteField.pow_dichotomy hK hx with h1 | h1
    · rw [h1, h.1 h1]
    rcases FiniteField.pow_dichotomy hK hy with h2 | h2
    · rw [h.2 h2, h2]
    · rw [h1, h2]
  obtain ⟨w, hw⟩ := (FiniteField.isSquare_iff hK hxy).2 (by
    rw [← mul_right_inj' (pow_ne_zero (Fintype.card K / 2) hy), ← mul_pow,
      mul_div_cancel₀ x hy, he, mul_one])
  exact ⟨w, by rw [sq, ← hw, mul_div_cancel₀ x hy]⟩

theorem exists_sqMod (h2 : Ok R 2) {P : Ideal (𝓞 L)} (hP : P ∈ bad R) {x y : 𝓞 L}
    (hx : x ∉ P) (hy : y ∉ P) (h : SqMod P x ↔ SqMod P y) : ∃ w, x - y * w ^ 2 ∈ P := by
  have := bad_max hc hP
  have := finite_quot hc hP
  let := Ideal.Quotient.field P
  have hK : ringChar (𝓞 L ⧸ P) ≠ 2 := fun e => h2 P hP (by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    exact_mod_cast (ringChar.spec (𝓞 L ⧸ P) 2).2 (e ▸ dvd_rfl))
  rw [sqMod_iff, sqMod_iff] at h
  obtain ⟨w, hw⟩ := exists_sq_of_iff hK (mt Ideal.Quotient.eq_zero_iff_mem.1 hx)
    (mt Ideal.Quotient.eq_zero_iff_mem.1 hy) h
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  exact ⟨w, Ideal.Quotient.eq.1 (by simpa using hw)⟩

omit hc in
/-- In a finite ring in which `2` is a unit, `1 + nilpotent` is a square. -/
theorem exists_sq_of_nil {A : Type} [CommRing A] [Finite A] (h2 : IsUnit (2 : A)) {c : A}
    (hc : IsNilpotent (c - 1)) : ∃ d, c = d ^ 2 := by
  let f : {z : A // IsNilpotent z} → {z : A // IsNilpotent z} := fun z =>
    ⟨2 * z + z * z, (Commute.all _ _).isNilpotent_add
      ((Commute.all _ _).isNilpotent_mul_left z.2) ((Commute.all _ _).isNilpotent_mul_left z.2)⟩
  have hinj : Function.Injective f := fun a b e => by
    have e' : 2 * (a : A) + a * a = 2 * b + b * b := congrArg Subtype.val e
    have hu := ((Commute.all _ _).isNilpotent_add a.2 b.2).isUnit_add_left_of_commute h2
      (Commute.all _ _)
    refine Subtype.ext (sub_eq_zero.1 (hu.mul_right_eq_zero.1 ?_))
    linear_combination e'
  obtain ⟨⟨d, _⟩, hd⟩ := Finite.surjective_of_injective hinj ⟨c - 1, hc⟩
  have hd' : 2 * d + d * d = c - 1 := congrArg Subtype.val hd
  exact ⟨1 + d, by linear_combination -hd'⟩

theorem exists_sep {P Q : Ideal (𝓞 L)} (hP : P ∈ bad R) (hQ : Q ∈ bad R) (h : ¬ Same R P Q) :
    ∃ c ∈ R, c ∈ Q ∧ c ∉ P := by
  unfold Same at h; push Not at h
  obtain ⟨c, hcR, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · obtain ⟨k, hk, hk1⟩ := exists_pow_sub_one hc hQ h2
    refine ⟨1 - c ^ k, sub_mem (one_mem _) (pow_mem hcR k), by simpa using neg_mem hk1,
      fun h => (Ideal.ne_top_iff_one P).1 (bad_prime hc hP).ne_top ?_⟩
    simpa using add_mem h (Ideal.pow_mem_of_mem _ h1 k hk)
  · exact ⟨c, hcR, h2, h1⟩

/-- An element of `R` correcting the square classes at the irrelevant primes. -/
theorem exists_corr {x y : 𝓞 L} (hx : Ok R x) (hy : Ok R y)
    (h : ∀ P ∈ rel R, SqMod P x ↔ SqMod P y) :
    ∃ b ∈ R, Ok R b ∧ ∀ P ∈ bad R, SqMod P x ↔ SqMod P (y * b) := by
  obtain ⟨e, he⟩ := exists_inv hc hy
  have hT : (bad R).image (rep R) ⊆ bad R := fun P hP => by
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hP; exact (rep_spec hQ).1
  have hirr : ∀ P ∈ bad R, P ∉ rel R → Onto R P ∧ rep R P = P := fun P hP hn => by
    simp only [rel, mem_filter, hP, true_and, not_or, not_not, not_exists, not_and] at hn
    exact ⟨hn.1, by_contra fun hne => hn.2 _ (rep_spec hP).1 hne (rep_spec hP).2⟩
  have hrel : ∀ P ∈ rel R, rep R P ∈ rel R := fun P hP => by
    have hPb := (mem_filter.1 hP).1
    by_cases hr : rep R P = P
    · rwa [hr]
    · exact mem_filter.2 ⟨(rep_spec hPb).1, Or.inr ⟨P, hPb, Ne.symm hr, (rep_spec hPb).2.symm⟩⟩
  have : ∀ P ∈ bad R, ∃ b ∈ R, (P ∈ rel R → b = 1) ∧ (P ∉ rel R → x * e - b ∈ P) :=
    fun P hP => by
    by_cases hr : P ∈ rel R
    · exact ⟨1, one_mem _, fun _ => rfl, fun h => absurd hr h⟩
    · obtain ⟨b, hb, hb'⟩ := (hirr P hP hr).1 (x * e)
      exact ⟨b, hb, fun h => absurd h hr, fun _ => hb'⟩
  choose! c hcR hc1 hc' using this
  obtain ⟨b, hbR, hb⟩ := crt hc R _ hT (fun P hP Q hQ hne => exists_sep hc (hT hP) (hT hQ)
    fun hs => hne (by
      obtain ⟨P', hP', rfl⟩ := mem_image.1 hP
      obtain ⟨Q', hQ', rfl⟩ := mem_image.1 hQ
      rw [rep_eq (rep_spec hP').2, rep_eq (rep_spec hQ').2, rep_eq hs])) c
    fun P hP => hcR P (hT hP)
  have key : ∀ P ∈ bad R, b ∉ P ∧ (SqMod P x ↔ SqMod P (y * b)) := fun P hP => by
    obtain ⟨hrb, hrs⟩ := rep_spec hP
    have hbP : b - c (rep R P) ∈ P := (hrs _ (sub_mem hbR (hcR _ hrb))).2
      (hb _ (mem_image_of_mem _ hP))
    by_cases hr : P ∈ rel R
    · rw [hc1 _ hrb (hrel P hr)] at hbP
      refine ⟨mt (mem_of_sub_mem hbP).1 ((Ideal.ne_top_iff_one P).1 (bad_prime hc hP).ne_top), ?_⟩
      rw [h P hr, sqMod_iff, sqMod_iff, map_mul, Ideal.Quotient.eq.2 hbP, map_one, mul_one]
    · rw [(hirr P hP hr).2] at hbP
      have : x - y * b ∈ P := by
        convert add_mem (Ideal.mul_mem_left P y (sub_mem (hc' P hP hr) hbP))
          (Ideal.mul_mem_left P (-x) (he P hP)) using 1
        ring
      refine ⟨fun h => hx P hP ((mem_of_sub_mem this).2 (Ideal.mul_mem_left _ _ h)), ?_⟩
      rw [sqMod_iff, sqMod_iff, Ideal.Quotient.eq.2 this]
  exact ⟨b, hbR, fun P hP => (key P hP).1, fun P hP => (key P hP).2⟩

/-- Two elements with the same square classes at the relevant primes differ modulo the
conductor by a square times an element of `R`. -/
theorem exists_sq_mul (h2 : Ok R 2) {x y : 𝓞 L} (hx : Ok R x) (hy : Ok R y)
    (h : ∀ P ∈ rel R, SqMod P x ↔ SqMod P y) :
    ∃ b ∈ R, ∃ w, Ok R b ∧ Ok R w ∧ x - y * b * w ^ 2 ∈ cond R := by
  obtain ⟨b, hbR, hb, hbs⟩ := exists_corr hc hx hy h
  have hyb := hy.mul hc hb
  choose! w hw using fun P (hP : P ∈ bad R) =>
    exists_sqMod hc h2 hP (hx P hP) (hyb P hP) (hbs P hP)
  obtain ⟨w', hw'⟩ := crt_top hc _ subset_rfl w
  have hz : ∀ P ∈ bad R, x - y * b * w' ^ 2 ∈ P := fun P hP => by
    convert sub_mem (hw P hP) (Ideal.mul_mem_left P (y * b * (w' + w P)) (hw' P hP)) using 1
    ring
  have hzok : Ok R (y * b * w' ^ 2) := hx.congr hc fun P hP => by simpa using neg_mem (hz P hP)
  have := Ring.HasFiniteQuotients.finiteQuotient hc
  obtain ⟨z, hzz⟩ := hzok.isUnit hc
  have hnil : IsNilpotent (Ideal.Quotient.mk (cond R) x * ↑z⁻¹ - 1) := by
    have := (Commute.all _ (↑z⁻¹ : 𝓞 L ⧸ cond R)).isNilpotent_mul_right (isNilpotent_mk hc hz)
    rwa [map_sub, ← hzz, sub_mul, Units.mul_inv] at this
  obtain ⟨d, hd⟩ := exists_sq_of_nil (A := 𝓞 L ⧸ cond R)
    (by simpa [map_ofNat] using h2.isUnit hc) hnil
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  have hfin : x - y * b * (w' * d) ^ 2 ∈ cond R := by
    rw [← Ideal.Quotient.eq, show y * b * (w' * d) ^ 2 = y * b * w' ^ 2 * d ^ 2 by ring,
      map_mul, ← hzz, map_pow, ← hd, mul_left_comm, Units.mul_inv, mul_one]
  refine ⟨b, hbR, w' * d, hb, fun P hP h => hx P hP ?_, hfin⟩
  refine (mem_of_sub_mem (((mem_bad hc).1 hP).2 hfin)).2 (Ideal.mul_mem_left _ _ ?_)
  exact Ideal.pow_mem_of_mem _ h 2 two_pos

/-- The units modulo the conductor coming from `R`. -/
def img : Subgroup (𝓞 L ⧸ cond R)ˣ :=
  Subgroup.ofDiv {a | ∃ b ∈ R, Ideal.Quotient.mk (cond R) b = a} ⟨1, 1, one_mem _, by simp⟩
    (by
      rintro a ⟨b, hb, hab⟩ a' ⟨b', hb', hab'⟩
      have := Ring.HasFiniteQuotients.finiteQuotient hc
      have hinv : a'⁻¹ = a' ^ (Nat.card (𝓞 L ⧸ cond R)ˣ - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel Nat.card_pos,
          pow_card_eq_one']
      exact ⟨b * b' ^ (Nat.card (𝓞 L ⧸ cond R)ˣ - 1), mul_mem hb (pow_mem hb' _), by
        rw [hinv, map_mul, map_pow, hab, hab']; simp⟩)

/-- A representative in `O` of a class modulo the conductor. -/
noncomputable def lft (R : Subalgebra ℤ (𝓞 L)) (a : (𝓞 L ⧸ cond R)ˣ) : 𝓞 L :=
  Quotient.out (a : 𝓞 L ⧸ cond R)

omit hc in
theorem mk_lft (a : (𝓞 L ⧸ cond R)ˣ) : Ideal.Quotient.mk (cond R) (lft R a) = a :=
  Ideal.Quotient.mk_out _

theorem ok_lft (a : (𝓞 L ⧸ cond R)ˣ) : Ok R (lft R a) :=
  ok_of_isUnit hc (by rw [mk_lft]; exact a.isUnit)

theorem exists_classes_aux (h2 : Ok R 2) :
    ∃ (Q' : Type) (_ : Finite Q') (f : (𝓞 L)ˣ → Q'), Nat.card Q' ≤ 2 ^ (rel R).card ∧
      ∀ x y, f x = f y → ∃ w : (𝓞 L)ˣ, ((x / (y * w ^ 2) : (𝓞 L)ˣ) : 𝓞 L) ∈ R := by
  have := Ring.HasFiniteQuotients.finiteQuotient hc
  let ψ : (𝓞 L)ˣ →* (𝓞 L ⧸ cond R)ˣ ⧸ img hc :=
    (QuotientGroup.mk' _).comp (Units.map (Ideal.Quotient.mk (cond R)).toMonoidHom)
  let χ : (𝓞 L ⧸ cond R)ˣ ⧸ img hc → rel R → Prop := fun g P => SqMod P.1 (lft R g.out)
  have hχ : ∀ g g', χ g = χ g' → ∃ h, g = g' * h ^ 2 := fun g g' e => by
      obtain ⟨b, hbR, w, hb, hw, hxy⟩ := exists_sq_mul hc h2 (ok_lft hc g.out)
        (ok_lft hc g'.out) fun P hP => Iff.of_eq (congrFun e ⟨P, hP⟩)
      refine ⟨((hw.isUnit hc).unit : (𝓞 L ⧸ cond R)ˣ), ?_⟩
      have : g.out = g'.out * (hb.isUnit hc).unit * (hw.isUnit hc).unit ^ 2 := Units.ext (by
        have := Ideal.Quotient.eq.2 hxy
        simp only [map_mul, map_pow, mk_lft] at this
        simpa using this)
      rw [← QuotientGroup.out_eq' g, ← QuotientGroup.out_eq' g', this, ← QuotientGroup.mk_pow,
        ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem]
      refine ⟨b, hbR, ?_⟩
      rw [mul_right_comm, mul_div_cancel_left]; rfl
  obtain ⟨Q', _, f, hcard, hf⟩ := exists_sq_classes ψ χ hχ
  refine ⟨Q', inferInstance, f, by simpa using hcard, fun x y e => ?_⟩
  obtain ⟨w, hw⟩ := hf x y e
  obtain ⟨b, hbR, hb⟩ : _ ∈ img hc := QuotientGroup.eq_iff_div_mem.1 hw
  refine ⟨w, ?_⟩
  rw [← map_div] at hb
  have : ((x / (y * w ^ 2) : (𝓞 L)ˣ) : 𝓞 L) - b ∈ cond R := Ideal.Quotient.eq.1 hb.symm
  simpa using add_mem (cond_le this) hbR

end

/-- The units of `O` fall into at most `4 ^ Ω(I)` classes, where `I` is the odd index of `R`,
such that two units in one class differ by a square times a unit lying in `R`. -/
theorem exists_classes (R : Subalgebra ℤ (𝓞 L))
    (hI : Odd R.toSubmodule.toAddSubgroup.index) :
    ∃ (Q' : Type) (_ : Finite Q') (f : (𝓞 L)ˣ → Q'),
      Nat.card Q' ≤ 4 ^ ArithmeticFunction.cardFactors R.toSubmodule.toAddSubgroup.index ∧
      ∀ x y, f x = f y → ∃ w : (𝓞 L)ˣ, ((x / (y * w ^ 2) : (𝓞 L)ˣ) : 𝓞 L) ∈ R := by
  set I := R.toSubmodule.toAddSubgroup.index with hIdef
  have h0 : I ≠ 0 := by rintro h; rw [h] at hI; simp at hI
  have hmem : (I : 𝓞 L) ∈ cond R := fun b => by
    have := AddSubgroup.nsmul_index_mem R.toSubmodule.toAddSubgroup b
    rw [nsmul_eq_mul] at this; exact this
  have hc : cond R ≠ ⊥ := fun h => h0 (by simpa [h] using hmem)
  have h2 : Ok R 2 := fun P hP h => by
    obtain ⟨k, hk⟩ := hI
    have := ((mem_bad hc).1 hP).2 hmem
    rw [hk] at this
    refine (Ideal.ne_top_iff_one P).1 (bad_prime hc hP).ne_top ?_
    convert sub_mem this (Ideal.mul_mem_right (k : 𝓞 L) P h) using 1
    push_cast; ring
  obtain ⟨Q', _, f, hcard, hf⟩ := exists_classes_aux hc h2
  refine ⟨Q', inferInstance, f, hcard.trans ?_, hf⟩
  rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (card_rel_le hc h0)

end LayerPart.CongUnits
