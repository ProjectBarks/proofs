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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Squares.Quad

@[expose] public section

set_option linter.all false

/-!
# `K(√F)` as a number field: integers and finite places
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped QuadraticAlgebra

namespace GapTheory.QF.Squares

open IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K] {F : K} [Fact (¬ IsSquare F)]

/-- `K(√F)` as a separate type, so that the usual instances for number fields apply. -/
structure QE (F : K) : Type where
  val : QF F

def QE.equiv : QE F ≃ QF F := ⟨QE.val, QE.mk, fun _ => rfl, fun _ => rfl⟩

noncomputable instance : Field (QE F) := QE.equiv.field

noncomputable def QE.ringEquiv : QE F ≃+* QF F :=
  { QE.equiv with map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }

noncomputable instance : _root_.Algebra K (QE F) :=
  ((QE.ringEquiv (F := F)).symm.toRingHom.comp (algebraMap K (QF F))).toAlgebra

/-- Coordinates. -/
noncomputable def toQ : QE F ≃ₐ[K] QF F := { QE.ringEquiv with commutes' := fun _ => rfl }

instance : Module.Finite K (QE F) := Module.Finite.equiv (toQ (F := F)).symm.toLinearEquiv
instance instNF : NumberField (QE F) := NumberField.of_module_finite K _

theorem F_ne_zero : F ≠ 0 := fun h => (Fact.out : ¬ IsSquare F) (h ▸ IsSquare.zero)

theorem nm_ne_zero {α : QF F} (h : α ≠ 0) : nm α ≠ 0 := by
  rwa [nm_eq, Ne, QuadraticAlgebra.norm_eq_zero_iff_eq_zero]

/-- Scalars in `QE F`. -/
noncomputable abbrev scE (c : K) : QE F := algebraMap K (QE F) c

theorem toQ_sc (c : K) : toQ (scE c : QE F) = sc c := rfl

/-- Conjugation. -/
noncomputable def cjE : QE F ≃ₐ[K] QE F := (toQ.trans QuadraticAlgebra.starAlgEquiv).trans toQ.symm

theorem toQ_cj (α : QE F) : toQ (cjE α) = star (toQ α) := rfl

theorem cjE_cjE (α : QE F) : cjE (cjE α) = α := toQ.injective (star_star _)

theorem cjE_sc (c : K) : cjE (scE c : QE F) = scE c := cjE.commutes c

theorem cjE_ne_zero {α : QE F} (h : α ≠ 0) : cjE α ≠ 0 := by simpa using h

theorem scE_ne_zero {c : K} (h : c ≠ 0) : (scE c : QE F) ≠ 0 := by simpa using h

theorem mul_cjE (α : QE F) : α * cjE α = scE (nm (toQ α)) := toQ.injective (mul_star_self (toQ α))

theorem add_cjE (α : QE F) : α + cjE α = scE (2 * (toQ α).re) :=
  toQ.injective (add_star_self (toQ α))

/-! ### Integers -/

theorem isIntegral_iff_up {x : K} : IsIntegral ℤ x ↔ ∃ a : 𝓞 K, up a = x :=
  ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, h⟩ => h ▸ a.2⟩

theorem up_mul (a b : 𝓞 K) : up (a * b) = up a * up b := rfl
theorem up_add (a b : 𝓞 K) : up (a + b) = up a + up b := rfl
theorem up_pow (a : 𝓞 K) (n : ℕ) : up (a ^ n) = up a ^ n := map_pow _ _ _
theorem up_zero : up (0 : 𝓞 K) = 0 := rfl

theorem int_iff (α : QE F) :
    IsIntegral ℤ α ↔ (∃ t : 𝓞 K, up t = 2 * (toQ α).re) ∧ ∃ n : 𝓞 K, up n = nm (toQ α) := by
  have key := QuadraticAlgebra.isIntegral_iff (R := 𝓞 K) (z := toQ α)
  rw [tr_eq, ← nm_eq] at key
  constructor
  · intro h
    exact key.1 ((h.tower_top (A := 𝓞 K)).map_of_comp_eq (RingHom.id _)
      (QE.ringEquiv (F := F)).toRingHom rfl)
  · intro h
    exact isIntegral_trans (A := 𝓞 K) α ((key.2 h).map_of_comp_eq (RingHom.id _)
      (QE.ringEquiv (F := F)).symm.toRingHom rfl)

theorem exists_tr_nm (β : 𝓞 (QE F)) :
    (∃ t : 𝓞 K, up t = 2 * (toQ (up β)).re) ∧ ∃ n : 𝓞 K, up n = nm (toQ (up β)) := (int_iff _).1 β.2

theorem exists_int {α : QE F} (ht : ∃ t : 𝓞 K, up t = 2 * (toQ α).re) (hn : ∃ n : 𝓞 K, up n = nm (toQ α)) :
    ∃ β : 𝓞 (QE F), up β = α := ⟨⟨α, (int_iff α).2 ⟨ht, hn⟩⟩, rfl⟩

/-- Scalars in the ring of integers. -/
noncomputable abbrev scO (a : 𝓞 K) : 𝓞 (QE F) := algebraMap (𝓞 K) (𝓞 (QE F)) a

theorem up_scO (a : 𝓞 K) : up (scO a : 𝓞 (QE F)) = scE (up a) := rfl

theorem scO_ne_zero {a : 𝓞 K} (h : a ≠ 0) : (scO a : 𝓞 (QE F)) ≠ 0 := fun e =>
  scE_ne_zero (F := F) (coe_ne_zero' h) (by rw [← up_scO, e, up_zero])

/-- The conjugate of an integer. -/
noncomputable def cj (β : 𝓞 (QE F)) : 𝓞 (QE F) :=
  ⟨cjE (up β), (int_iff _).2 (by rw [toQ_cj, nm_star]; simpa using exists_tr_nm β)⟩

@[simp] theorem up_cj (β : 𝓞 (QE F)) : up (cj β) = cjE (up β) := rfl

theorem up_inj {a b : 𝓞 K} (h : up a = up b) : a = b := RingOfIntegers.coe_injective h

/-! ### Finite places above a place -/

/-- `P` lies above `p`. -/
def Above (P : Pl (QE F)) (p : Pl K) : Prop := ∀ a : 𝓞 K, scO a ∈ P.asIdeal ↔ a ∈ p.asIdeal

theorem val_one {p : Pl K} {a : 𝓞 K} : p.valuation K (up a) = 1 ↔ a ∉ p.asIdeal :=
  HeightOneSpectrum.valuation_eq_one_iff_notMem p

theorem val_lt_one {p : Pl K} {a : 𝓞 K} : p.valuation K (up a) < 1 ↔ a ∈ p.asIdeal :=
  HeightOneSpectrum.valuation_lt_one_iff_mem p a

theorem Above.val_one_iff {P : Pl (QE F)} {p : Pl K} (hP : Above P p) (a : 𝓞 K) :
    P.valuation (QE F) (scE (up a)) = 1 ↔ a ∉ p.asIdeal :=
  (val_one (p := P) (a := scO a)).trans (hP a).not

theorem le_one_iff_of_mul {a b : WithZero (Multiplicative ℤ)} (hab : a * b = 1) (hb : b ≤ 1) :
    a ≤ 1 ↔ b = 1 := by
  constructor
  · intro ha; exact eq_one_of_one_le_mul_right ha hb hab.ge
  · rintro rfl; rw [mul_one] at hab; exact hab.le

theorem Above.intAt_iff {P : Pl (QE F)} {p : Pl K} (hP : Above P p) (x : K) :
    IntAt P (scE x : QE F) ↔ IntAt p x := by
  obtain ⟨n, ⟨d, hd⟩, e | e⟩ := p.exists_primeCompl_mul_eq_or_mul_eq x
  · have e : x * up d = up n := e
    have hd : d ∉ p.asIdeal := hd
    have e' : (scE x : QE F) * scE (up d) = scE (up n) := by rw [← map_mul, e]
    have i1 : IntAt p x := by
      have := intAt_coe p n
      rwa [← e, IntAt, map_mul, (val_one (p := p)).2 hd, mul_one] at this
    have i2 : IntAt P (scE x : QE F) := by
      have : IntAt P (scE (up n) : QE F) := intAt_coe P (scO n)
      rwa [← e', IntAt, map_mul, (hP.val_one_iff d).2 hd, mul_one] at this
    exact iff_of_true i2 i1
  · have e : x * up n = up d := e
    have hd : d ∉ p.asIdeal := hd
    have e' : (scE x : QE F) * scE (up n) = scE (up d) := by rw [← map_mul, e]
    have k1 : p.valuation K x * p.valuation K (up n) = 1 := by rw [← map_mul, e, val_one.2 hd]
    have k2 : P.valuation (QE F) (scE x) * P.valuation (QE F) (scE (up n)) = 1 := by
      rw [← map_mul, e', (hP.val_one_iff d).2 hd]
    rw [IntAt, IntAt, le_one_iff_of_mul k1 (intAt_coe p n),
      le_one_iff_of_mul k2 (intAt_coe P (scO n)), hP.val_one_iff, val_one]

theorem exists_above (p : Pl K) : ∃ P : Pl (QE F), Above P p := by
  obtain ⟨P, hPm, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (QE F)) p.asIdeal
  have hu : P.under (𝓞 K) = p.asIdeal := hPo.over.symm
  have hb : P ≠ ⊥ := by
    rintro rfl
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
    rw [← hu] at ha
    exact scO_ne_zero (F := F) ha0 ha
  refine ⟨⟨P, hPm.isPrime, hb⟩, fun a => ?_⟩
  rw [← hu]; rfl

/-! ### Split places -/

/-- `p` splits in `K(√F)`: `F` is close to a square. -/
def SplitAt (p : Pl K) (F : K) : Prop :=
  ∃ r : K, r ≠ 0 ∧ p.valuation K (r * r - F) < p.valuation K (4 * (r * r))

/-- An integral approximate idempotent above a split place. -/
theorem exists_idem {p : Pl K} (hp : SplitAt p F) :
    ∃ (δ : 𝓞 (QE F)) (d m : 𝓞 K), d ∉ p.asIdeal ∧ m ∈ p.asIdeal ∧ δ + cj δ = scO d ∧
      δ * cj δ = scO m := by
  obtain ⟨r, hr, hlt⟩ := hp
  have h4 : (4 : K) * (r * r) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hr hr)
  set n := (r * r - F) / (4 * (r * r)) with hn
  have hn1 : p.valuation K n < 1 := by
    rw [hn, map_div₀, div_lt_one₀ (zero_lt_iff.2 (val_ne_zero p h4))]; exact hlt
  obtain ⟨m, d, hd, e⟩ := exists_frac p hn1.le
  have hm : m ∈ p.asIdeal := by
    rw [← val_lt_one, ← e, map_mul, val_one.2 hd, mul_one]; exact hn1
  have hnm : nm (⟨up d / 2, up d / (2 * r)⟩ : QF F) = up (d * m) := by
    simp only [nm, up, map_mul]
    change _ = up d * up m
    rw [← e, hn]; field_simp; ring
  obtain ⟨δ, hδ⟩ := exists_int (α := toQ.symm (⟨up d / 2, up d / (2 * r)⟩ : QF F))
    ⟨d, by rw [AlgEquiv.apply_symm_apply]; simp; ring⟩ ⟨_, by rw [AlgEquiv.apply_symm_apply, hnm]⟩
  refine ⟨δ, d, d * m, hd, p.asIdeal.mul_mem_left d hm, up_inj ?_, up_inj ?_⟩
  · rw [up_add, up_cj, add_cjE, up_scO, hδ, AlgEquiv.apply_symm_apply]; congr 1; simp; ring
  · rw [up_mul, up_cj, mul_cjE, up_scO, hδ, AlgEquiv.apply_symm_apply, hnm]

/-- A place above a split place that differs from its conjugate. -/
theorem exists_split_above {p : Pl K} (hp : SplitAt p F) :
    ∃ P : Pl (QE F), Above P p ∧ ∃ δ : 𝓞 (QE F), δ ∈ P.asIdeal ∧ cj δ ∉ P.asIdeal := by
  obtain ⟨δ, d, m, hd, hm, e1, e2⟩ := exists_idem hp
  obtain ⟨P, hP⟩ := exists_above (F := F) p
  have hmem : δ * cj δ ∈ P.asIdeal := e2 ▸ (hP m).2 hm
  have hnot : ∀ {x y : 𝓞 (QE F)}, x + y = scO d → x ∈ P.asIdeal → y ∉ P.asIdeal :=
    fun e hx hy => hd ((hP d).1 (e ▸ add_mem hx hy))
  rcases P.isPrime.mem_or_mem hmem with h | h
  · exact ⟨P, hP, δ, h, hnot e1 h⟩
  · have : cj (cj δ) = δ := up_inj (cjE_cjE _)
    refine ⟨P, hP, cj δ, h, ?_⟩
    rw [this]; exact hnot (x := cj δ) (y := δ) (by rw [add_comm]; exact e1) h

/-! ### Generators at split places -/

theorem ord_add_ord_star (P : Pl (QE F)) {α : QE F} (h : α ≠ 0) :
    ord P α + ord P (cjE α) = ord P (scE (nm (toQ α)) : QE F) := by
  rw [← mul_cjE, ord_mul P h (cjE_ne_zero h)]

/-- If `β` divides a power of a scalar supported at `p`, its norm is supported at `p`. -/
theorem supp_nm' {π : 𝓞 K} (hπ : π ≠ 0)
    {β : 𝓞 (QE F)} {k : ℕ} (hd : β ∣ scO π ^ k) {n : 𝓞 K} (hn : up n = nm (toQ (up β))) :
    n ≠ 0 ∧ ∀ w : Pl K, π ∉ w.asIdeal → ord w (up n) = 0 := by
  obtain ⟨γ, hγ⟩ := hd
  obtain ⟨-, n', hn'⟩ := exists_tr_nm γ
  have e : π ^ (2 * k) = n * n' := up_inj (by
    have := congrArg (fun x => nm (toQ (up x))) hγ
    simp only [up_mul, up_pow, map_mul, map_pow, up_scO, nm_mul, toQ_sc] at this
    rw [← hn, ← hn'] at this
    simp only [map_mul, map_pow, ← this]
    rw [← map_pow (algebraMap K (QF F)), nm_sc, pow_mul', pow_two])
  have hn0 : n ≠ 0 := by rintro rfl; exact pow_ne_zero _ hπ (e.trans (zero_mul _))
  refine ⟨hn0, fun w hw => (ord_coe_eq_zero w hn0).2 fun hmem => hw ?_⟩
  apply w.isPrime.mem_of_pow_mem (2 * k)
  rw [e]; exact w.asIdeal.mul_mem_right _ hmem

theorem supp_nm {p : Pl K} {π : 𝓞 K} (hπ : π ≠ 0) (hs : ∀ w : Pl K, π ∈ w.asIdeal → w = p)
    {β : 𝓞 (QE F)} {k : ℕ} (hd : β ∣ scO π ^ k) {n : 𝓞 K} (hn : up n = nm (toQ (up β))) :
    n ≠ 0 ∧ ∀ w : Pl K, w ≠ p → ord w (up n) = 0 :=
  (supp_nm' hπ hd hn).imp_right fun h w hw => h w fun hm => hw (hs w hm)

/-- If an integer has norm supported at `p`, it is good for every `S ∋ p`. -/
theorem good_of_supp {S : Finset (Pl K)} {β : 𝓞 (QE F)} {n : 𝓞 K} (hn : up n = nm (toQ (up β)))
    (hn0 : n ≠ 0) (hs : ∀ w ∉ S, ord w (up n) = 0) : Good S (toQ (up β)) := by
  have h0 : nm (toQ (up β)) ≠ 0 := hn ▸ coe_ne_zero' hn0
  refine ⟨h0, fun w hw => ?_⟩
  obtain ⟨⟨t, ht⟩, -⟩ := exists_tr_nm (β * β)
  rw [up_mul, map_mul] at ht
  have : trq (toQ (up β)) = up t / up n := by
    rw [trq, quo, ht, hn, QuadraticAlgebra.re_smul, smul_eq_mul]; ring
  rw [this]
  by_cases ht0 : up t = 0
  · rw [ht0, zero_div]; exact intAt_zero w
  apply intAt_of_nonneg
  rw [ord_div w ht0 (coe_ne_zero' hn0), hs w hw, sub_zero]; exact ord_coe_nonneg w t

end GapTheory.QF.Squares
