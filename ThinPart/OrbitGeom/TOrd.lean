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

import all Mathlib.Algebra.Homology.Factorizations.CM5a
import all Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
import all Mathlib.CategoryTheory.Limits.ConstructLimitMap
import all Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import all Mathlib.NumberTheory.FLT.Three
import all Mathlib.NumberTheory.LSeries.WienerIkehara
import all Mathlib.RingTheory.ClassGroup.Basic
import all Mathlib.RingTheory.Coalgebra.IsFrobenius
import all TauCeti.RingTheory.DedekindDomain.Factorization
public import Mathlib
public import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

/-- The primes of `K`. -/
abbrev Pr (K : Type) [Field K] : Type := HeightOneSpectrum (𝓞 K)

/-- `Kˣ` written additively. -/
abbrev Fld (K : Type) [Field K] : Type := Additive Kˣ

/-- The class group written additively. -/
abbrev Cl (K : Type) [Field K] [NumberField K] : Type := Additive (ClassGroup (𝓞 K))

variable {K : Type} [Field K] [NumberField K]

/-- The underlying element. -/
abbrev Fld.val (x : Fld K) : K := (x.toMul : Kˣ)

theorem val_ne_zero (w : Pr K) (x : Fld K) : w.valuation K x.val ≠ 0 :=
  (Valuation.ne_zero_iff _).2 x.toMul.ne_zero

/-- The order at `w`. -/
def ordH (w : Pr K) : Fld K →+ ℤ :=
  AddMonoidHom.mk' (fun x => -WithZero.log (w.valuation K x.val)) fun x y => by
    change -WithZero.log (w.valuation K (x.val * y.val)) = _
    rw [map_mul, WithZero.log_mul (val_ne_zero w x) (val_ne_zero w y), neg_add]

theorem ordH_app (w : Pr K) (x : Fld K) : ordH w x = -WithZero.log (w.valuation K x.val) := rfl

theorem count_prin (w : Pr K) (x : Fld K) :
    FractionalIdeal.count K w (toPrincipalIdeal (𝓞 K) K x.toMul : FractionalIdeal (𝓞 K)⁰ K) =
      ordH w x := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K w x.toMul

theorem finite_ord (x : Fld K) : {w : Pr K | ordH w x ≠ 0}.Finite := by
  simpa only [count_prin, Filter.eventually_cofinite] using
    FractionalIdeal.finite_factors (toPrincipalIdeal (𝓞 K) K x.toMul : FractionalIdeal (𝓞 K)⁰ K)

theorem valuation_le_one_of_ord {w : Pr K} {x : Fld K} (h : 0 ≤ ordH w x) :
    w.valuation K x.val ≤ 1 := by
  rw [ordH_app, neg_nonneg] at h
  rw [← WithZero.exp_log (val_ne_zero w x), ← WithZero.exp_zero, WithZero.exp_le_exp]; exact h

/-- Elements of order zero everywhere are units. -/
theorem exists_unit_of_ord {x : Fld K} (h : ∀ w, ordH w x = 0) :
    ∃ u : (𝓞 K)ˣ, (u : K) = x.val := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x.val
    fun w => valuation_le_one_of_ord (h w).ge
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (-x).val
    fun w => valuation_le_one_of_ord (by rw [map_neg, h, neg_zero])
  have : a * b = 1 := RingOfIntegers.coe_injective (by
    rw [map_mul, ha, hb, map_one]; exact x.toMul.mul_inv)
  exact ⟨⟨a, b, this, (mul_comm _ _).trans this⟩, ha⟩

/-- Units inside `Kˣ`. -/
def ofU : Additive (𝓞 K)ˣ →+ Fld K :=
  MonoidHom.toAdditive (Units.map (algebraMap (𝓞 K) K).toMonoidHom)

theorem ofU_val (u : (𝓞 K)ˣ) : (ofU (Additive.ofMul u)).val = u := rfl

theorem ofU_inj : Function.Injective (ofU (K := K)) := fun _ _ e =>
  Additive.toMul.injective (NumberField.Units.coe_injective K (congrArg Fld.val e))

theorem ordH_ofU (w : Pr K) (u : Additive (𝓞 K)ˣ) : ordH w (ofU u) = 0 := by
  have key : ∀ u : Additive (𝓞 K)ˣ, 0 ≤ ordH w (ofU u) := fun u => by
    have := w.valuation_le_one (K := K) (u.toMul : 𝓞 K)
    rw [← WithZero.exp_log (show w.valuation K (algebraMap (𝓞 K) K u.toMul) ≠ 0 from
      val_ne_zero w (ofU u)), ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    exact neg_nonneg.2 this
  have := key (-u)
  rw [map_neg, map_neg] at this
  linarith [key u]

theorem mem_ofU {x : Fld K} : x ∈ (ofU (K := K)).range ↔ ∀ w, ordH w x = 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨u, rfl⟩ w; exact ordH_ofU w u
  · obtain ⟨u, hu⟩ := exists_unit_of_ord h
    exact ⟨Additive.ofMul u, Additive.toMul.injective (Units.ext hu)⟩

variable {κ : Type} [Fintype κ] (w : κ → Pr K)

/-- The ideal of a divisor supported on the family `w`. -/
def idl (d : κ → ℤ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ := ∏ i, (w i).unitOfPrime K ^ d i

/-- The class of a divisor supported on the family `w`. -/
def clsD : (κ → ℤ) →+ Cl K :=
  AddMonoidHom.mk' (fun d => ∑ i, d i • Additive.ofMul (w i).classGroupMk) fun d e => by
    simp [add_smul, Finset.sum_add_distrib]

theorem clsD_single (i : κ) : clsD w (Pi.single i 1) = Additive.ofMul (w i).classGroupMk := by
  simp [clsD, Pi.single_apply]

theorem mk_idl (d : κ → ℤ) : Additive.ofMul (ClassGroup.mk K (idl w d)) = clsD w d := by
  change _ = ∑ i, d i • Additive.ofMul (w i).classGroupMk
  rw [idl, map_prod, ofMul_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zpow, ofMul_zpow, HeightOneSpectrum.classGroupMk_eq_mk K]; rfl

/-- The multiplicity as a homomorphism. -/
def cnt (v : Pr K) : Additive (FractionalIdeal (𝓞 K)⁰ K)ˣ →+ ℤ :=
  AddMonoidHom.mk' (fun I => FractionalIdeal.count K v (I.toMul : FractionalIdeal (𝓞 K)⁰ K))
    fun I J => FractionalIdeal.count_mul K v I.toMul.ne_zero J.toMul.ne_zero

theorem cnt_idl (d : κ → ℤ) (v : Pr K) :
    cnt v (Additive.ofMul (idl w d)) = ∑ i, if w i = v then d i else 0 := by
  rw [idl, ofMul_prod, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofMul_zpow, map_zsmul]
  change d i • FractionalIdeal.count K v ((w i).unitOfPrime K : FractionalIdeal (𝓞 K)⁰ K) = _
  rw [HeightOneSpectrum.coe_unitOfPrime, FractionalIdeal.count_maximal]
  split_ifs <;> simp

variable {w}

theorem cnt_idl_self (hw : Function.Injective w) (d : κ → ℤ) (i : κ) :
    cnt (w i) (Additive.ofMul (idl w d)) = d i := by
  simp [cnt_idl, hw.eq_iff]

theorem cnt_idl_out (d : κ → ℤ) {v : Pr K} (hv : v ∉ Set.range w) :
    cnt v (Additive.ofMul (idl w d)) = 0 := by
  rw [cnt_idl]; exact Finset.sum_eq_zero fun i _ => if_neg fun e => hv ⟨i, e⟩

/-- Principal divisors on the family `w`. -/
theorem clsD_eq_zero (hw : Function.Injective w) (d : κ → ℤ) :
    clsD w d = 0 ↔ ∃ x : Fld K, (∀ i, ordH (w i) x = d i) ∧ ∀ v ∉ Set.range w, ordH v x = 0 := by
  rw [← mk_idl, ofMul_eq_zero, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Additive.ofMul x, fun i => ?_, fun v hv => ?_⟩
    · rw [← count_prin, ← cnt_idl_self hw d i, ← hx]; rfl
    · rw [← count_prin, ← cnt_idl_out d hv, ← hx]; rfl
  · rintro ⟨x, h1, h2⟩
    refine ⟨x.toMul, FractionalIdeal.units_ext_count fun v => ?_⟩
    refine (count_prin v x).trans (Eq.trans ?_ rfl : _ = cnt v (Additive.ofMul (idl w d)))
    by_cases hv : v ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hv; rw [cnt_idl_self hw, h1]
    · rw [cnt_idl_out d hv, h2 v hv]

end

end OrbitGeom.Tor
