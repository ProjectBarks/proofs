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

public import FunctionFieldKernel.Quadratic.Br

/-! Criteria for local squares. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

namespace Inputs.Quadratic

open ClassField
open KernelCore.Embed (IsNorm Rep nrms mem_nrms isNorm_sq isNorm_of_isSquare isNorm_neg_self)

noncomputable section

open KernelCore (FFld Fq OInt RatF Place Kv LocSq ResSq OrdGe)
open scoped WithZero

variable {k : Type} [Field k] [FFld k]

/-- A nonzero integer as a unit of `k`. -/
def iu (x : OInt k) (hx : x ≠ 0) : kˣ := Units.mk0 x (KernelCore.OInt.coe_ne_zero_iff.2 hx)

@[simp] theorem coe_iu (x : OInt k) (hx : x ≠ 0) : (iu x hx : k) = x := rfl

theorem ne0 {v : Place k} {x : OInt k} (h : x ∉ v.asIdeal) : x ≠ 0 := fun h0 => h (h0 ▸ zero_mem _)

/-- An integer prime to `v` as a unit of `k`. -/
abbrev ju {v : Place k} (x : OInt k) (h : x ∉ v.asIdeal) : kˣ := iu x (ne0 h)

theorem val_one_iff {v : Place k} (x : kˣ) : v.valuation k x = 1 ↔ (pl v).ord x = 0 := by
  rw [← pl_val, (pl v).valuation_eq_exp_neg_ord x.ne_zero, ← WithZero.exp_zero,
    WithZero.exp_inj, neg_eq_zero]

theorem deep_succ_iff {v : Pl (Fq k) k} {y : k} (hy : y ≠ 0) (x : k) :
    Deep v (v.ord y + 1) x ↔ v.valuation x < v.valuation y := by
  rw [Deep, v.valuation_eq_exp_neg_ord hy]
  by_cases hx : x = 0
  · simp [hx]
  · rw [v.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp, WithZero.exp_lt_exp]; omega

theorem exists_int_cong {v : Place k} {x : k} (hx : Deep (pl v) 0 x) :
    ∃ c : OInt k, Deep (pl v) 1 ((c : k) - x) := by
  obtain ⟨c, hc⟩ := v.exists_valuation_sub_lt_of_integer (deep_zero_iff.1 hx) 1
  exact ⟨c, deep_one_iff.2 hc⟩

theorem resSq_iff {v : Place k} {b : OInt k} (hb : b ∉ v.asIdeal) :
    ResSq v b ↔ ju b hb ∈ lsq (pl v) := by
  have ho : (pl v).ord (ju b hb) = 0 := ord_int0 hb
  constructor
  · rintro ⟨x, hx⟩
    refine lpow_of_deep0 two_pos ho (r := x) ?_
    have := (deep_int1 v _).2 hx
    simpa [sq] using this
  · intro h
    obtain ⟨r, hr⟩ := deep_of_lpow0 ho h
    have hr0 : Deep (pl v) 0 r := by
      have := (ord_eq_of_deep_sub (ju b hb).ne_zero (by rwa [ho, zero_add])).2
      rw [(pl v).ord_pow, ho] at this
      exact deep_of_ord0 (by omega)
    obtain ⟨c, hc⟩ := exists_int_cong hr0
    refine ⟨c, (deep_int1 v _).1 ?_⟩
    have h1 := hc.mul ((deep_int0 v c).add hr0)
    rw [add_zero] at h1
    convert h1.add hr using 1
    simp; ring

theorem resSq_of_sq {v : Place k} {b : OInt k} (hb : b ∉ v.asIdeal) (h : IsSquare (b : k)) :
    ResSq v b := (resSq_iff hb).2 (pws_le_lpow (mem_pws_two.2 h))

theorem resSq_neg_one (v : Place k) : ResSq v (-1) :=
  resSq_of_sq (fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h)))
    (by simpa using mem_pws_two.1 (neg_one_sq (k := k)))

theorem frac_aux {v : Place k} (x : kˣ) {a d : OInt k} (hd : d ∉ v.asIdeal)
    (he : (x : k) * d = a) :
    ((pl v).ord x = 0 ↔ a ∉ v.asIdeal) ∧
      ∀ had : a * d ∉ v.asIdeal, ju (a * d) had ∈ lsq (pl v) ↔ x ∈ lsq (pl v) := by
  have ho' : (pl v).ord (ju d hd) = 0 := ord_int0 hd
  have e : (a : k) = ((x * ju d hd : kˣ) : k) := he.symm
  refine ⟨?_, fun had => ?_⟩
  · rw [notMem_iff, e, ord_mulU, ho', add_zero]; exact (and_iff_right (x * ju d hd).ne_zero).symm
  · have e' : ju (a * d) had = x * (ju d hd * ju d hd) :=
      Units.ext (by simp [← he]; ring)
    rw [e', Subgroup.mul_mem_cancel_right _ (pws_le_lpow (mul_self_mem_pws _))]

theorem unitSq_iff (v : Place k) (x : k) :
    KernelCore.UnitSq v x ↔ v.valuation k x = 1 ∧ LocSq v x := by
  constructor
  · rintro ⟨a, d, ha, hd, he, had⟩
    have had' : a * d ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim ha hd
    have hx : x ≠ 0 := fun h => (ju a ha).ne_zero (by rw [coe_iu, ← he, h, zero_mul])
    obtain ⟨h1, h2⟩ := frac_aux (Units.mk0 x hx) hd he
    exact ⟨(val_one_iff (Units.mk0 x hx)).2 (h1.2 ha),
      (locSq_iff v (Units.mk0 x hx)).2 ((h2 had').1 ((resSq_iff had').1 had))⟩
  · rintro ⟨h1, h2⟩
    have hx : x ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨a, ⟨d, hd⟩, he⟩ := v.exists_primeCompl_mul_eq_of_integer x h1.le
    obtain ⟨h3, h4⟩ := frac_aux (Units.mk0 x hx) (a := a) (d := d) hd he
    have ha := h3.1 ((val_one_iff (Units.mk0 x hx)).1 h1)
    have had' : a * d ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim ha hd
    exact ⟨a, d, ha, hd, he, (resSq_iff had').2 ((h4 had').2 ((locSq_iff v (Units.mk0 x hx)).1 h2))⟩

theorem sqAt_iff (v : Place k) (x : k) : KernelCore.SqAt v x ↔ x ≠ 0 ∧ LocSq v x := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨h1, h2⟩ := (unitSq_iff v _).1 h
    have hx : x ≠ 0 := by rintro rfl; simp at h1
    refine ⟨hx, (locSq_iff v (Units.mk0 x hx)).2 ?_⟩
    have := (locSq_iff v (Units.mk0 x hx * (Units.mk0 c hc * Units.mk0 c hc))).1 h2
    rwa [Subgroup.mul_mem_cancel_right _ (pws_le_lpow (mul_self_mem_pws _))] at this
  · rintro ⟨hx, h⟩
    have h' := (locSq_iff v (Units.mk0 x hx)).1 h
    obtain ⟨r, hr⟩ := exists_unit_of_evn (lsq_le_evn h')
    have e : Units.mk0 x hx / r ^ 2 = Units.mk0 x hx * (r⁻¹ * r⁻¹) := by
      rw [div_eq_mul_inv, sq, mul_inv]
    rw [e] at hr
    refine ⟨(r⁻¹ : kˣ), (r⁻¹).ne_zero, (unitSq_iff v _).2 ⟨(val_one_iff _).2 hr, ?_⟩⟩
    exact (locSq_iff v (Units.mk0 x hx * (r⁻¹ * r⁻¹))).2
      (mul_mem h' (pws_le_lpow (mul_self_mem_pws _)))

theorem hensel_iff (v : Place k) (d : k) (hd : d ≠ 0) :
    LocSq v d ↔ ∃ y : k, v.valuation k (d - y ^ 2) < v.valuation k (4 * d) := by
  have h4 : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)
  have key : ∀ y : k, v.valuation k (d - y ^ 2) < v.valuation k (4 * d) ↔
      Deep (pl v) ((pl v).ord d + 1) (y ^ 2 - d) := fun y => by
    have : v.valuation k 4 = 1 := (val_one_iff (Units.mk0 4 h4)).2 (ord_ofNat _ 4)
    rw [deep_succ_iff hd, pl_val, Valuation.map_sub_swap, map_mul, this, one_mul]
  simp only [key]
  refine (locSq_iff v (Units.mk0 d hd)).trans ⟨fun h => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨r, hr⟩ := mem_lpow.1 h
    have := deep_of_div_cong hr
    rw [← ord_of_div_cong hr, Units.val_pow_eq_pow_val] at this
    exact ⟨r, dswap (by simpa using this)⟩
  · have h0 := (ord_eq_of_deep_sub hd hy).1
    exact lpow_of_deep (r := Units.mk0 y fun h => h0 (by rw [h]; simp)) hy

theorem sqCriteria : KernelCore.SqCriteria k where
  unitSq v _ := unitSq_iff v
  sqAt v _ := sqAt_iff v
  hensel := hensel_iff
  four_mul v d y hy h := by
    have h' := (deep_int1 v _).2 ((Ideal.mul_le_right : _ * v.asIdeal ≤ _) h)
    have h0 := (notMem_iff.1 hy).1
    have ho := ord_int0 hy
    have h'' : Deep (pl v) ((pl v).ord ((y : k) ^ 2) + 1) ((d : k) - (y : k) ^ 2) := by
      rw [(pl v).ord_pow, ho]; simpa using h'
    obtain ⟨hd, -⟩ := ord_eq_of_deep_sub (pow_ne_zero 2 h0) h''
    exact (locSq_iff v (Units.mk0 d hd)).2 (mem_lpow.2 ⟨ju y hy, div_cong1 h''⟩)
  depth v d hd := ⟨((pl v).ord d + 1).toNat, fun d' h => by
    have h' : Deep (pl v) ((pl v).ord d + 1) (d' - d) := Deep.mono h (Int.self_le_toNat _)
    obtain ⟨hd', -⟩ := ord_eq_of_deep_sub hd h'
    exact (locSq_iff v (Units.mk0 d' hd')).trans ((lpow_iff_of_div (y := Units.mk0 d hd)
      (div_cong1 h')).trans (locSq_iff v (Units.mk0 d hd)).symm)⟩

end

end Inputs.Quadratic
