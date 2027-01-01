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

public import OddDegreeKernel.Forms.CongUnits

/-!
# A nonexceptional unit in a subring

Let `L` be a totally real field of degree `2r+1 ≥ 5` and `R` a subring of `O_L` whose index
`I` is odd with `Ω(I) ≤ r-1`. For every unit `t` there is a norm-one unit `s ∈ R` such that
neither `s` nor `s / t` is a square in `L`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NonExc

open NumberField Module Finset

noncomputable section

variable {L : Type} [Field L] [NumberField L]

/-- Exponents of a unit in the fundamental system. -/
def uexp (x : (𝓞 L)ˣ) : Fin (NumberField.Units.rank L) → ℤ :=
  (NumberField.Units.exist_unique_eq_mul_prod L x).exists.choose.2

/-- Exponent of the `i`-th fundamental unit. -/
def uco (i : Fin (NumberField.Units.rank L)) (x : (𝓞 L)ˣ) : ℤ := uexp x i

theorem uexp_eq {x ζ : (𝓞 L)ˣ} {f : Fin (NumberField.Units.rank L) → ℤ}
    (hζ : ζ ∈ NumberField.Units.torsion L)
    (h : x = ζ * ∏ i, NumberField.Units.fundSystem L i ^ f i) : uexp x = f :=
  congrArg Prod.snd ((NumberField.Units.exist_unique_eq_mul_prod L x).unique
    (y₂ := (⟨ζ, hζ⟩, f)) (NumberField.Units.exist_unique_eq_mul_prod L x).exists.choose_spec h)

theorem exists_uexp (x : (𝓞 L)ˣ) : ∃ ζ ∈ NumberField.Units.torsion L,
    x = ζ * ∏ i, NumberField.Units.fundSystem L i ^ uexp x i :=
  ⟨_, (NumberField.Units.exist_unique_eq_mul_prod L x).exists.choose.1.2,
    (NumberField.Units.exist_unique_eq_mul_prod L x).exists.choose_spec⟩

theorem uco_mul (i : Fin (NumberField.Units.rank L)) (x y : (𝓞 L)ˣ) :
    uco i (x * y) = uco i x + uco i y := by
  obtain ⟨ζ, hζ, hx⟩ := exists_uexp x
  obtain ⟨η, hη, hy⟩ := exists_uexp y
  have : uexp (x * y) = uexp x + uexp y := uexp_eq (mul_mem hζ hη) (by
    simp only [Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm, ← hx, ← hy])
  simp [uco, this]

theorem uco_neg (i : Fin (NumberField.Units.rank L)) (x : (𝓞 L)ˣ) : uco i (-x) = uco i x := by
  have : (-1 : (𝓞 L)ˣ) ∈ NumberField.Units.torsion L := (CommGroup.mem_torsion _).2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩)
  have h : uco i (-1 : (𝓞 L)ˣ) = 0 := by
    rw [uco, uexp_eq (f := 0) this (by simp)]; rfl
  rw [← neg_one_mul, uco_mul, h, zero_add]

theorem uco_fund (i j : Fin (NumberField.Units.rank L)) :
    uco i (NumberField.Units.fundSystem L j) = if j = i then 1 else 0 := by
  rw [uco, uexp_eq (f := Pi.single j 1) (one_mem _) (by simp [Pi.single_apply])]
  simp [Pi.single_apply, eq_comm]

theorem even_uco {x : (𝓞 L)ˣ} (hx : IsSquare (x : L)) (i : Fin (NumberField.Units.rank L)) :
    Even (uco i x) := by
  obtain ⟨w, hw⟩ := hx
  have hint : IsIntegral ℤ w := IsIntegral.of_pow (n := 2) two_pos (by
    rw [sq, ← hw]; exact RingOfIntegers.isIntegral_coe _)
  let w' : 𝓞 L := ⟨w, hint⟩
  have hw' : (x : 𝓞 L) = w' * w' := RingOfIntegers.ext hw
  obtain ⟨y, hy⟩ : IsUnit w' := isUnit_of_mul_isUnit_left (hw' ▸ x.isUnit)
  have : x = y * y := Units.ext (by rw [Units.val_mul, hy, hw'])
  rw [this, uco_mul]; exact ⟨_, rfl⟩

/-- The parities of the exponents of a unit. -/
def par (x : (𝓞 L)ˣ) : Fin (NumberField.Units.rank L) → ZMod 2 := fun i => uco i x

theorem par_mul (x y : (𝓞 L)ˣ) : par (x * y) = par x + par y := by
  ext i; simp [par, uco_mul]

theorem par_neg (x : (𝓞 L)ˣ) : par (-x) = par x := by ext i; simp [par, uco_neg]

theorem par_sq (x : (𝓞 L)ˣ) : par (x ^ 2) = 0 := by
  rw [sq, par_mul]; ext i; exact CharTwo.add_self_eq_zero _

theorem par_div (x y : (𝓞 L)ˣ) : par (x / y) = par x - par y := by
  rw [eq_sub_iff_add_eq, ← par_mul, div_mul_cancel]

theorem par_of_sq {x : (𝓞 L)ˣ} (hx : IsSquare (x : L)) : par x = 0 := by
  ext i
  exact (ZMod.intCast_eq_zero_iff_even).2 (even_uco hx i)

/-- A unit with prescribed parities. -/
def ofPar (v : Fin (NumberField.Units.rank L) → ZMod 2) : (𝓞 L)ˣ :=
  ∏ i, NumberField.Units.fundSystem L i ^ ((v i).val : ℤ)

theorem par_ofPar (v : Fin (NumberField.Units.rank L) → ZMod 2) : par (ofPar v) = v := by
  ext i
  simp only [par, uco, ofPar]
  rw [uexp_eq (f := fun i => ((v i).val : ℤ)) (one_mem _) (one_mul _).symm]
  simp

theorem exists_norm_one {r : ℕ} (hL : finrank ℚ L = 2 * r + 1) (x : (𝓞 L)ˣ) :
    ∃ y : (𝓞 L)ˣ, Algebra.norm ℚ (y : L) = 1 ∧ par y = par x := by
  rcases (abs_eq zero_le_one).1 (NumberField.Units.norm L x) with h | h
  · exact ⟨x, h, rfl⟩
  · refine ⟨-x, ?_, par_neg x⟩
    have : ((-x : (𝓞 L)ˣ) : L) = algebraMap ℚ L (-1) * x := by simp
    rw [this, map_mul, Algebra.norm_algebraMap, hL, h, Odd.neg_one_pow ⟨r, rfl⟩]; norm_num

/-- A norm-one unit `s` in `R` such that neither `s` nor `s / t` is a square. -/
theorem exists_nonexc {r : ℕ} (hr : 2 ≤ r) (hL : finrank ℚ L = 2 * r + 1) [IsTotallyReal L]
    (R : Subalgebra ℤ (𝓞 L)) (hI : Odd R.toSubmodule.toAddSubgroup.index)
    (hΩ : ArithmeticFunction.cardFactors R.toSubmodule.toAddSubgroup.index ≤ r - 1)
    (t : (𝓞 L)ˣ) :
    ∃ s : (𝓞 L)ˣ, Algebra.norm ℚ (s : L) = 1 ∧ (s : 𝓞 L) ∈ R ∧ ¬ IsSquare (s : L) ∧
      ¬ IsSquare ((s : L) / (t : L)) := by
  classical
  have hrk : NumberField.Units.rank L = 2 * r := by
    have h1 := InfinitePlace.card_add_two_mul_card_eq_rank L
    have h2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces L
    have h3 := IsTotallyReal.nrComplexPlaces_eq_zero L
    rw [NumberField.Units.rank]; omega
  obtain ⟨Q, _, f, hcard, hf⟩ := CongUnits.exists_classes R hI
  have := Fintype.ofFinite Q
  choose y hy hy' using fun v => exists_norm_one hL (ofPar (L := L) v)
  by_contra hcon
  have key : ∀ v v', f (y v) = f (y v') → v - v' = 0 ∨ v - v' = par t := fun v v' e => by
    obtain ⟨w, hw⟩ := hf _ _ e
    set s := y v / (y v' * w ^ 2) with hs
    have hpar : par s = v - v' := by rw [hs, par_div, par_mul, par_sq, add_zero, hy', hy',
      par_ofPar, par_ofPar]
    have hn : Algebra.norm ℚ (s : L) = 1 := by
      have : s * (y v' * w ^ 2) = y v := div_mul_cancel _ _
      have := congrArg (fun z : (𝓞 L)ˣ => Algebra.norm ℚ (z : L)) this
      have hw2 : Algebra.norm ℚ (w : L) ^ 2 = 1 := by
        rw [← sq_abs, NumberField.Units.norm, one_pow]
      simpa [hy, hw2] using this
    rw [← hpar]
    by_cases h1 : IsSquare (s : L)
    · exact Or.inl (par_of_sq h1)
    · have h2 : IsSquare ((s : L) / (t : L)) := by
        by_contra h2; exact hcon ⟨s, hn, hw, h1, h2⟩
      have h3 : par (s / t) = 0 := par_of_sq (by simpa [div_eq_mul_inv] using h2)
      rw [par_div, sub_eq_zero] at h3
      exact Or.inr h3
  let V := Fin (NumberField.Units.rank L) → ZMod 2
  let base : Q → V := fun q => if h : ∃ v, f (y v) = q then h.choose else 0
  have hbase : ∀ v, f (y (base (f (y v)))) = f (y v) := fun v => by
    have h : ∃ v', f (y v') = f (y v) := ⟨v, rfl⟩
    simp only [base, h, ↓reduceDIte]
    exact h.choose_spec
  let enc : V → Q × Bool := fun v => (f (y v), decide (v = base (f (y v))))
  have hinj : Function.Injective enc := fun v v' e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [decide_eq_decide] at e2
    rw [← e1] at e2
    by_cases hv : v = base (f (y v))
    · exact hv.trans (e2.1 hv).symm
    · have k1 := (key v _ (hbase v).symm).resolve_left (sub_ne_zero.2 hv)
      have k2 := (key v' _ (e1.symm.trans (hbase v).symm)).resolve_left
        (sub_ne_zero.2 (mt e2.2 hv))
      exact sub_left_injective (k1.trans k2.symm)
  have hle := Fintype.card_le_of_injective enc hinj
  simp only [V, Fintype.card_fun, ZMod.card, Fintype.card_fin, hrk, Fintype.card_prod,
    Fintype.card_bool, ← Nat.card_eq_fintype_card (α := Q)] at hle
  have h4 : 4 ^ ArithmeticFunction.cardFactors R.toSubmodule.toAddSubgroup.index ≤
      4 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) hΩ
  have h5 : 2 ^ (2 * r) = 4 * 4 ^ (r - 1) := by
    rw [pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]; norm_num
  have h6 : 0 < 4 ^ (r - 1) := by positivity
  omega

end

end LayerPart.NonExc
