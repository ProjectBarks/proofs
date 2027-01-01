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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Div
public import TauCeti.FieldTheory.FunctionField.Place.Approximation

/-! Congruence subgroups of `Kˣ` at finite sets of places. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ClassField

open TauCeti

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- `x` vanishes to order at least `a` at `v`. -/
def Deep (v : Pl F K) (a : ℤ) (x : K) : Prop := v.valuation x ≤ WithZero.exp (-a)

variable {v : Pl F K} {a b : ℤ} {x y : K}

theorem deep_iff_mem : Deep v a x ↔ x ∈ v.filtration a := (v.mem_filtration_iff).symm

theorem deep_iff (hx : x ≠ 0) : Deep v a x ↔ a ≤ v.ord x :=
  deep_iff_mem.trans (v.mem_filtration_iff_le_ord hx)

theorem deep_zero : Deep v a 0 := by simp [Deep]

theorem Deep.mono (h : Deep v a x) (hb : b ≤ a) : Deep v b x :=
  le_trans h (WithZero.exp_le_exp.2 (neg_le_neg hb))

theorem Deep.add (hx : Deep v a x) (hy : Deep v a y) : Deep v a (x + y) :=
  v.valuation.map_add_le hx hy

theorem Deep.neg (hx : Deep v a x) : Deep v a (-x) := by rwa [Deep, Valuation.map_neg]

theorem Deep.sub (hx : Deep v a x) (hy : Deep v a y) : Deep v a (x - y) :=
  v.valuation.map_sub_le hx hy

theorem Deep.mul (hx : Deep v a x) (hy : Deep v b y) : Deep v (a + b) (x * y) :=
  deep_iff_mem.2 (v.mul_mem_filtration (deep_iff_mem.1 hx) (deep_iff_mem.1 hy))

theorem deep_ord (x : K) : Deep v (v.ord x) x := deep_iff_mem.2 (v.mem_filtration_ord x)

theorem deep_sum {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i ∈ s, Deep v a (f i)) :
    Deep v a (∑ i ∈ s, f i) := v.valuation.map_sum_le h

theorem deep_zero_iff : Deep v 0 x ↔ v.valuation x ≤ 1 := by simp [Deep]

theorem Deep.lt_one (hx : Deep v a x) (ha : 1 ≤ a) : v.valuation x < 1 :=
  lt_of_le_of_lt hx (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)

theorem deep_one_iff : Deep v 1 x ↔ v.valuation x < 1 :=
  deep_iff_mem.trans v.mem_filtration_one_iff

theorem not_deep_succ (hx : x ≠ 0) : ¬ Deep v (v.ord x + 1) x := by
  rw [deep_iff hx]; omega

theorem Deep.le (hx : Deep v a x) (h0 : x ≠ 0) : a ≤ v.ord x := (deep_iff h0).1 hx

theorem ord_eq_of_deep_sub (hy : y ≠ 0) (h : Deep v (v.ord y + 1) (x - y)) :
    x ≠ 0 ∧ v.ord x = v.ord y := by
  have hlt : v.valuation (x - y) < v.valuation y := by
    rw [v.valuation_eq_exp_neg_ord hy]
    exact lt_of_le_of_lt h (WithZero.exp_lt_exp.2 (by omega))
  have e := v.valuation.map_eq_of_sub_lt hlt
  have hx : x ≠ 0 := by rintro rfl; rw [map_zero] at e; exact hy ((Valuation.zero_iff _).1 e.symm)
  exact ⟨hx, by rw [v.ord_def, v.ord_def, e]⟩

theorem val_eq_one_of_deep (h : Deep v a (x - 1)) (ha : 1 ≤ a) : v.valuation x = 1 := by
  have := (ord_eq_of_deep_sub one_ne_zero (h.mono (by rw [v.ord_one]; omega)))
  rw [v.valuation_eq_exp_neg_ord this.1, this.2]; simp

theorem ord_eq_zero_of_deep (h : Deep v a (x - 1)) (ha : 1 ≤ a) : v.ord x = 0 := by
  simpa using (ord_eq_of_deep_sub one_ne_zero (h.mono (by rw [v.ord_one]; omega))).2

theorem deep_mul_sub_one (hx : Deep v a (x - 1)) (hy : Deep v a (y - 1)) (ha : 0 ≤ a) :
    Deep v a (x * y - 1) := by
  have := (hx.mul hy).mono (b := a) (by omega)
  convert (this.add hx).add hy using 1; ring

theorem deep_inv_sub_one (hx : Deep v a (x - 1)) (ha : 1 ≤ a) : Deep v a (x⁻¹ - 1) := by
  have h1 := val_eq_one_of_deep hx ha
  have h0 : x ≠ 0 := by rintro rfl; simp at h1
  have : x⁻¹ - 1 = -(x - 1) / x := by field_simp; ring
  rwa [this, Deep, map_div₀, h1, div_one, Valuation.map_neg]

theorem deep_prod_sub_one {ι : Type} (s : Finset ι) {f : ι → K} (ha : 0 ≤ a)
    (h : ∀ i ∈ s, Deep v a (f i - 1)) : Deep v a (∏ i ∈ s, f i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using deep_zero
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact deep_mul_sub_one (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) ha

/-- Elements congruent to `1` modulo `ϖ^e` at the places of `T`. -/
def cong (T : Finset (Pl F K)) (e : ℕ) : Subgroup Kˣ where
  carrier := {x | ∀ v ∈ T, Deep v (max e 1 : ℕ) ((x : K) - 1)}
  one_mem' v _ := by simpa using deep_zero
  mul_mem' hx hy v hv := deep_mul_sub_one (hx v hv) (hy v hv) (Int.natCast_nonneg _)
  inv_mem' hx v hv := by
    rw [Units.val_inv_eq_inv_val]
    exact deep_inv_sub_one (hx v hv) (by exact_mod_cast le_max_right e 1)

variable {T T' : Finset (Pl F K)} {e e' : ℕ}

theorem mem_cong {x : Kˣ} : x ∈ cong T e ↔ ∀ v ∈ T, Deep v (max e 1 : ℕ) ((x : K) - 1) := Iff.rfl

theorem cong_anti (hT : T ⊆ T') (he : e ≤ e') : cong T' e' ≤ cong T e := fun _ hx v hv =>
  (hx v (hT hv)).mono (by exact_mod_cast max_le_max he le_rfl)

theorem ord_of_mem_cong {x : Kˣ} (hx : x ∈ cong T e) (hv : v ∈ T) : v.ord x = 0 :=
  ord_eq_zero_of_deep (hx v hv) (by exact_mod_cast le_max_right e 1)

/-- Elements that are units at the places of `T`. -/
def unitsAt (T : Finset (Pl F K)) : Subgroup Kˣ where
  carrier := {x | ∀ v ∈ T, v.ord x = 0}
  one_mem' v _ := v.ord_one
  mul_mem' hx hy v hv := TauCeti.Place.ord_mul_eq_zero (hx v hv) (hy v hv)
  inv_mem' hx v hv := TauCeti.Place.ord_inv_eq_zero (hx v hv)

theorem mem_unitsAt {x : Kˣ} : x ∈ unitsAt T ↔ ∀ v ∈ T, v.ord x = 0 := Iff.rfl

theorem cong_le_unitsAt : cong T e ≤ unitsAt T := fun _ hx _ hv => ord_of_mem_cong hx hv

theorem div_mem_cong {x y : Kˣ}
    (h : ∀ v ∈ T, Deep v (v.ord y + (max e 1 : ℕ)) ((x : K) - y)) : x / y ∈ cong T e := by
  intro v hv
  have := (h v hv).mul (deep_ord (v := v) (y⁻¹ : K))
  rw [v.ord_inv] at this
  have e1 : ((x / y : Kˣ) : K) - 1 = ((x : K) - y) * (y : K)⁻¹ := by
    rw [Units.val_div_eq_div_val]; field_simp
  rw [e1]
  exact this.mono (by omega)

/-- Weak approximation in multiplicative form. -/
theorem exists_approx (T : Finset (Pl F K)) (e : ℕ) (f : Pl F K → Kˣ) :
    ∃ x : Kˣ, ∀ v ∈ T, x / f v ∈ cong {v} e := by
  obtain ⟨g, hg⟩ := TauCeti.Place.exists_forall_mem_valuation_sub_le T (fun v => f v)
    fun v => -(v.ord (f v) + (max e 1 : ℕ))
  by_cases h0 : g = 0
  · refine ⟨1, fun v hv => absurd ?_ (not_deep_succ (v := v) (f v).ne_zero)⟩
    have : Deep v (v.ord (f v) + (max e 1 : ℕ)) (g - f v) := hg v hv
    rw [h0, zero_sub] at this
    have h1 : (1 : ℤ) ≤ (max e 1 : ℕ) := by exact_mod_cast le_max_right e 1
    exact (by simpa using this.neg : Deep v _ (f v : K)).mono (by omega)
  · refine ⟨Units.mk0 g h0, fun v hv => div_mem_cong fun w hw => ?_⟩
    rw [Finset.mem_singleton.1 hw]
    exact hg v hv

theorem exists_ord_eq (T : Finset (Pl F K)) (r : Pl F K → ℤ) :
    ∃ x : Kˣ, ∀ v ∈ T, v.ord x = r v := by
  obtain ⟨g, h0, hg⟩ := TauCeti.Place.exists_ne_zero_forall_mem_ord_eq T r
  exact ⟨Units.mk0 g h0, hg⟩

variable [FF F K] [Finite F]

/-- The congruence subgroup has finite index in the units at `T`. -/
theorem relIndex_cong_ne_zero (T : Finset (Pl F K)) (e : ℕ) :
    (cong T e).relIndex (unitsAt T) ≠ 0 := by
  let Q := fun v : T => v.1.filtration 0 ⧸ (v.1.filtration (max e 1 : ℕ)).submoduleOf
    (v.1.filtration 0)
  have : ∀ v : T, Finite (Q v) := fun v => by
    have := v.1.finiteDimensional_residueField ff
    have := v.1.finiteDimensional_quotient_filtration 0 (max e 1 : ℕ)
    exact Module.finite_of_finite F
  let φ : unitsAt T → ∀ v : T, Q v := fun x v => Submodule.Quotient.mk
    ⟨(x.1 : K), (v.1.mem_filtration_iff_le_ord x.1.ne_zero).2 (x.2 v.1 v.2).ge⟩
  have key : ∀ x y : unitsAt T, φ x = φ y → x.1 / y.1 ∈ cong T e := fun x y h =>
    div_mem_cong fun v hv => by
      have := (Submodule.Quotient.eq _).1 (congrFun h ⟨v, hv⟩)
      rw [y.2 v hv, zero_add]
      exact deep_iff_mem.1 this
  have : Finite (unitsAt T ⧸ (cong T e).subgroupOf (unitsAt T)) :=
    Finite.of_injective (fun c => φ c.out) fun c d h => by
      rw [← c.out_eq, ← d.out_eq]
      exact QuotientGroup.eq_iff_div_mem.2 (key _ _ h)
  exact Subgroup.index_ne_zero_of_finite

end

end ClassField
