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

public import ThinPart.LevelTheory.Place

@[expose] public section

set_option linter.all false

/-!
# Places from discrete valuations and from primes of a number field

`Place.ofVal` builds a `Place F` from a normalized valuation `v : Valuation F ℤᵐ⁰` with finite
residue field. `Place.ofPrime v` is the place of a number field at a prime `v`; there
`P.Ds i a ↔ v a ≤ exp (-i)`, `P.q` is the norm of `v` and `P.e` is the ramification index.
-/

namespace LevelTheory

open Finset WithZero IsDedekindDomain NumberField

noncomputable section

namespace Place

section Val

variable {F : Type} [Field F] (v : Valuation F ℤᵐ⁰)

/-- The additive valuation. -/
def ord (a : F) : ℤ := -log (v a)

variable {v} {π a b : F} {i : ℤ}

theorem val_eq_exp (ha : a ≠ 0) : v a = exp (-ord v a) := by
  rw [ord, neg_neg, exp_log ((Valuation.ne_zero_iff v).2 ha)]

theorem ord_eq (h : v a = exp (-i)) : ord v a = i := by rw [ord, h, log_exp, neg_neg]

theorem val_le_exp (ha : a ≠ 0) : v a ≤ exp (-i) ↔ i ≤ ord v a := by
  rw [val_eq_exp ha, exp_le_exp, neg_le_neg_iff]

theorem ord_mul (ha : a ≠ 0) (hb : b ≠ 0) : ord v (a * b) = ord v a + ord v b :=
  ord_eq (by rw [map_mul, val_eq_exp ha, val_eq_exp hb, neg_add, exp_add])

theorem ord_inv (ha : a ≠ 0) : ord v a⁻¹ = -ord v a :=
  ord_eq (by rw [map_inv₀, val_eq_exp ha, inv_exp])

theorem ord_zpow (ha : a ≠ 0) (m : ℤ) : ord v (a ^ m) = m * ord v a :=
  ord_eq (by rw [map_zpow₀, val_eq_exp ha, ← exp_zsmul, smul_eq_mul, mul_neg])

theorem ord_pow (ha : a ≠ 0) (m : ℕ) : ord v (a ^ m) = m * ord v a := by
  rw [← zpow_natCast, ord_zpow ha]

theorem mem_int (ha : a ≠ 0) : v a ≤ 1 ↔ 0 ≤ ord v a := by
  rw [← val_le_exp ha, neg_zero, exp_zero]

theorem val_lt_one (ha : a ≠ 0) : v a < 1 ↔ 1 ≤ ord v a := by
  rw [val_eq_exp ha, exp_lt_one_iff]; omega

theorem ne_of_unif (hπ : v π = exp (-1)) : π ≠ 0 := fun h => exp_ne_zero (by rw [← hπ, h, map_zero])

theorem mul_inv_unif (hπ : v π = exp (-1)) : v (a * π⁻¹) ≤ 1 ↔ v a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h0 := ne_of_unif hπ
  rw [mem_int (mul_ne_zero ha (inv_ne_zero h0)), ord_mul ha (inv_ne_zero h0), ord_inv h0,
    ord_eq hπ, val_lt_one ha]
  omega

theorem dvd_of_val_lt_one {p : ℕ} (hp : p.Prime) (hvp : v (p : F) < 1) {m : ℕ}
    (hm : v (m : F) < 1) : p ∣ m := by
  by_contra h
  have hc : IsCoprime (p : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  obtain ⟨s, t, e⟩ := hc
  have e' : (s : F) * p + t * m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) e
  have key : ∀ (s : ℤ) (x : F), v x < 1 → v (s * x) < 1 := fun s x hx => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (intCast_mem v.integer s)).trans_lt hx
  have := v.map_add_lt (key s _ hvp) (key t _ hm)
  rw [e', map_one] at this
  exact lt_irrefl _ this

variable (v) in
/-- The place attached to a normalized discrete valuation with finite residue field. -/
def ofVal [CharZero F] (π : F) (hπ : v π = exp (-1)) (p : ℕ) (hp : p.Prime) (hvp : v (p : F) < 1)
    (q : ℕ) (hq : 2 ≤ q) (R : Fin q → F) (hR : ∀ r, v (R r) ≤ 1)
    (hinj : ∀ r r', v (R r - R r') < 1 → r = r') (hsurj : ∀ a, v a ≤ 1 → ∃ r, v (a - R r) < 1) :
    Place F where
  O := v.integer
  π := π
  π_ne := ne_of_unif hπ
  π_mem := show v π ≤ 1 by rw [hπ]; simp
  p := p
  prime := hp
  e := (ord v (p : F)).toNat
  p_inv := by
    have h0 := ne_of_unif hπ
    have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    change v _ ≤ 1
    rw [mem_int (mul_ne_zero (pow_ne_zero _ h0) (inv_ne_zero hp0)),
      ord_mul (pow_ne_zero _ h0) (inv_ne_zero hp0), ord_pow h0, ord_eq hπ, ord_inv hp0]
    omega
  unit m hm := by
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 fun h => hm (h ▸ dvd_zero p)
    change v _ ≤ 1
    have h1 := (mem_int (v := v) hm0).1 (natCast_mem v.integer m)
    have h2 : ¬ 1 ≤ ord v (m : F) := fun h => hm (dvd_of_val_lt_one hp hvp ((val_lt_one hm0).2 h))
    rw [mem_int (inv_ne_zero hm0), ord_inv hm0]
    omega
  factor a ha ha0 := by
    have h0 := ne_of_unif hπ
    have hi := (mem_int ha0).1 ha
    have hu : a * (π ^ (ord v a).toNat)⁻¹ ≠ 0 := mul_ne_zero ha0 (inv_ne_zero (pow_ne_zero _ h0))
    have ho : ord v (a * (π ^ (ord v a).toNat)⁻¹) = 0 := by
      rw [ord_mul ha0 (inv_ne_zero (pow_ne_zero _ h0)), ord_inv (pow_ne_zero _ h0), ord_pow h0,
        ord_eq hπ]
      omega
    exact ⟨_, _, (mem_int hu).2 ho.ge, (mem_int (inv_ne_zero hu)).2 (by rw [ord_inv hu, ho]; rfl),
      hu, (inv_mul_cancel_right₀ (pow_ne_zero _ h0) a).symm⟩
  q := q
  two_le := hq
  R := R
  R_mem := hR
  R_inj r r' h h' := h (hinj r r' ((mul_inv_unif hπ).1 h'))
  R_surj a ha := (hsurj a ha).imp fun _ h => (mul_inv_unif hπ).2 h

/-- `P` is the place of the valuation `v`. -/
structure OfVal (P : Place F) (v : Valuation F ℤᵐ⁰) : Prop where
  O_eq : P.O = v.integer
  unif : v P.π = exp (-1)

theorem ofVal_ofVal [CharZero F] (π : F) (hπ : v π = exp (-1)) (p : ℕ) (hp : p.Prime)
    (hvp : v (p : F) < 1) (q : ℕ) (hq : 2 ≤ q) (R : Fin q → F) (hR : ∀ r, v (R r) ≤ 1)
    (hinj : ∀ r r', v (R r - R r') < 1 → r = r') (hsurj : ∀ a, v a ≤ 1 → ∃ r, v (a - R r) < 1) :
    (ofVal v π hπ p hp hvp q hq R hR hinj hsurj).OfVal v := ⟨rfl, hπ⟩

theorem OfVal.ds_iff {P : Place F} (h : P.OfVal v) : P.Ds i a ↔ v a ≤ exp (-i) := by
  rw [Ds, h.O_eq, Valuation.mem_integer_iff]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [mem_int (mul_ne_zero (zpow_ne_zero _ P.π_ne) ha), ord_mul (zpow_ne_zero _ P.π_ne) ha,
    ord_zpow P.π_ne, ord_eq h.unif, val_le_exp ha]
  omega

theorem OfVal.mem_iff {P : Place F} (h : P.OfVal v) : a ∈ P.O ↔ v a ≤ 1 := by
  rw [h.O_eq]; rfl

theorem OfVal.ds_ord {P : Place F} (h : P.OfVal v) (ha : a ≠ 0) : P.Ds i a ↔ i ≤ ord v a :=
  h.ds_iff.trans (val_le_exp ha)

end Val

/-! ### Primes of a number field -/

section Prime

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The residue characteristic of `v`. -/
def resChar : ℕ := Ideal.absNorm (v.asIdeal.under ℤ)

omit [NumberField K] in
theorem resChar_prime : (resChar v).Prime :=
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  Nat.absNorm_under_prime _

omit [NumberField K] in
theorem natCast_mem_iff (m : ℕ) : (m : 𝓞 K) ∈ v.asIdeal ↔ resChar v ∣ m := by
  rw [← Int.cast_natCast, Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast, resChar]

theorem val_resChar_lt : v.valuation K (resChar v : K) < 1 := by
  rw [← map_natCast (algebraMap (𝓞 K) K), v.valuation_lt_one_iff_mem]
  exact Int.absNorm_under_mem _

theorem two_le_absNorm : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

/-- An enumeration of the residue field. -/
def resEquiv : Fin (Ideal.absNorm v.asIdeal) ≃ 𝓞 K ⧸ v.asIdeal :=
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  (Finite.equivFinOfCardEq (Ideal.absNorm_eq_natCard v.asIdeal).symm).symm

/-- Representatives of the residue classes. -/
def resRep (r : Fin (Ideal.absNorm v.asIdeal)) : 𝓞 K := (resEquiv v r).out

theorem val_sub_lt_iff (a b : 𝓞 K) : v.valuation K ((a : K) - b) < 1 ↔
    Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
  rw [← map_sub, v.valuation_lt_one_iff_mem, Ideal.Quotient.eq]

/-- The place of a number field at the prime `v`. -/
def ofPrime : Place K :=
  ofVal (v.valuation K) (v.valuation_exists_uniformizer K).choose
    (v.valuation_exists_uniformizer K).choose_spec (resChar v) (resChar_prime v)
    (val_resChar_lt v) _ (two_le_absNorm v) (fun r => (resRep v r : K))
    (fun r => v.valuation_le_one _)
    (fun r r' h => (resEquiv v).injective (by
      simpa [resRep] using (val_sub_lt_iff v _ _).1 h))
    (fun a ha => by
      obtain ⟨b, hb⟩ := v.exists_valuation_sub_lt_of_integer ha
        (Units.mk0 (1 : ℤᵐ⁰) one_ne_zero)
      refine ⟨(resEquiv v).symm (Ideal.Quotient.mk _ b), ?_⟩
      have h2 : v.valuation K ((b : K) - resRep v ((resEquiv v).symm (Ideal.Quotient.mk _ b))) < 1 :=
        (val_sub_lt_iff v _ _).2 (by simp [resRep])
      have h1 : v.valuation K (a - b) < 1 := by rwa [Valuation.map_sub_swap]
      simpa using (v.valuation K).map_add_lt h1 h2)

theorem ofVal_ofPrime : (ofPrime v).OfVal (v.valuation K) :=
  ⟨rfl, (v.valuation_exists_uniformizer K).choose_spec⟩

@[simp] theorem ofPrime_q : (ofPrime v).q = Ideal.absNorm v.asIdeal := rfl
@[simp] theorem ofPrime_p : (ofPrime v).p = resChar v := rfl

theorem ds_ofPrime {i : ℤ} {a : K} : (ofPrime v).Ds i a ↔ v.valuation K a ≤ exp (-i) :=
  (ofVal_ofPrime v).ds_iff

theorem coe_mem_ofPrime (a : 𝓞 K) : (a : K) ∈ (ofPrime v).O :=
  (ofVal_ofPrime v).mem_iff.2 (v.valuation_le_one a)

theorem ds_coe_ofPrime {a : 𝓞 K} {m : ℕ} : (ofPrime v).Ds m (a : K) ↔ a ∈ v.asIdeal ^ m := by
  rw [ds_ofPrime, v.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

theorem ord_coe {a : 𝓞 K} (ha : a ≠ 0) :
    ord (v.valuation K) (a : K) = multiplicity v.asIdeal (Ideal.span {a}) :=
  ord_eq (by rw [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha])

theorem ofPrime_e : (ofPrime v).e = multiplicity v.asIdeal (Ideal.span {(resChar v : 𝓞 K)}) := by
  change (ord (v.valuation K) (resChar v : K)).toNat = _
  rw [← map_natCast (algebraMap (𝓞 K) K), ord_coe v (Nat.cast_ne_zero.2 (resChar_prime v).ne_zero),
    Int.toNat_natCast]

/-- `P.e` is the ramification index of `v` over `ℤ`. -/
theorem ofPrime_e_eq : (ofPrime v).e = v.asIdeal.ramificationIdx ℤ := by
  have e : (v.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(resChar v : 𝓞 K)} := by
    conv_lhs => rw [← Int.ideal_span_absNorm_eq_self (v.asIdeal.under ℤ)]
    rw [Ideal.map_span, Set.image_singleton]; simp [resChar]
  rw [ofPrime_e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ)
    v.asIdeal (by rw [e]; simpa using (resChar_prime v).ne_zero), e]

theorem one_le_ofPrime_e : 1 ≤ (ofPrime v).e := by
  change 1 ≤ (ord (v.valuation K) (resChar v : K)).toNat
  have := (val_lt_one (Nat.cast_ne_zero.2 (resChar_prime v).ne_zero)).1 (val_resChar_lt v)
  omega

end Prime

end Place

end

end LevelTheory
