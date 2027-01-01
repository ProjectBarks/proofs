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

public import FunctionFieldKernel.Local.Adic
public import FunctionFieldKernel.Local.Shallow

/-!
# Criteria for local squares at odd places
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace LocalGroup

open IsDedekindDomain HeightOneSpectrum
open scoped WithZero
open WithZero (exp log)

theorem isSquare_iff_exists_sqrt {R : Type*} [Monoid R] (x : R) :
    IsSquare x ↔ ∃ z : R, z ^ 2 = x :=
  ⟨fun ⟨z, hz⟩ => ⟨z, by rw [hz, sq]⟩, fun ⟨z, hz⟩ => ⟨z, by rw [← hz, sq]⟩⟩

section Abstract

variable {F : Type} [Field F] [LField F]

/-- In odd residue characteristic, being a square depends only on the leading term. -/
theorem exists_sqrt_congr (hp : rc F ≠ 2) {d d' : F} (hd : d ≠ 0) (h : vl (d' - d) < vl d)
    (hs : ∃ z : F, z ^ 2 = d) : ∃ z : F, z ^ 2 = d' := by
  obtain ⟨z, rfl⟩ := hs
  obtain ⟨w, hw⟩ := exists_sqrt_of_sm_sub_one hp (d := d' / z ^ 2) (by
    rw [div_sub_one hd, sm_one_iff, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 (vl_ne_zero hd))).2 h)
  exact ⟨w * z, by rw [mul_pow, hw, div_mul_cancel₀ _ hd]⟩

theorem exists_sqrt_congr_iff (hp : rc F ≠ 2) {d d' : F} (hd : d ≠ 0)
    (h : vl (d' - d) < vl d) : (∃ z : F, z ^ 2 = d') ↔ ∃ z : F, z ^ 2 = d := by
  have e : vl d' = vl d := Valuation.map_eq_of_sub_lt _ h
  have hd' : d' ≠ 0 := vl_eq_zero.not.1 (e ▸ vl_ne_zero hd)
  refine ⟨exists_sqrt_congr hp hd' ?_, exists_sqrt_congr hp hd h⟩
  rwa [Valuation.map_sub_swap, e]

end Abstract

variable {R : Type} [CommRing R] [IsDedekindDomain R] {k : Type} [Field k] [Algebra R k]
  [IsFractionRing R k] (v : HeightOneSpectrum R)

/-- `b` is a square modulo `v`. -/
def ResSq (b : R) : Prop := ∃ x : R, x * x - b ∈ v.asIdeal

/-- `x` is a unit at `v` whose residue is a square. -/
def UnitSq (x : k) : Prop :=
  ∃ a d : R, a ∉ v.asIdeal ∧ d ∉ v.asIdeal ∧ x * algebraMap R k d = algebraMap R k a ∧
    ResSq v (a * d)

variable [Finite (R ⧸ v.asIdeal)]

theorem exists_int_sm {x : v.adicCompletion k} (hx : Sm 0 x) (n : ℕ) :
    ∃ a : R, Sm n (emb k v (algebraMap R k a) - x) := exists_int_near v hx.le_one n

theorem resSq_iff (b : R) : ResSq v b ↔ IsSquare (red (emb k v (algebraMap R k b))) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨red (emb k v (algebraMap R k x)), ?_⟩
    rw [← red_mul (sm_zero_emb_int v x) (sm_zero_emb_int v x), eq_comm,
      red_eq_iff ((sm_zero_emb_int v x).mul (sm_zero_emb_int v x)) (sm_zero_emb_int v b)]
    simpa using (sm_one_emb_int (k := k) v).2 hx
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := exists_int_sm v (sm_lift s) 1
    refine ⟨x, (sm_one_emb_int (k := k) v).1 ?_⟩
    have hx0 := sm_zero_emb_int (k := k) v x
    have e : red (emb k v (algebraMap R k x)) = s := by
      rw [← red_lift s]; exact (red_eq_iff hx0 (sm_lift s)).2 hx
    have := (red_eq_iff (hx0.mul hx0) (sm_zero_emb_int v b)).1 (by rw [red_mul hx0 hx0, e, hs])
    simpa using this

variable (hv : (2 : R) ∉ v.asIdeal)
include hv

theorem exists_sqrt_int_iff {b : R} (hb : b ∉ v.asIdeal) :
    (∃ z : v.adicCompletion k, z ^ 2 = emb k v (algebraMap R k b)) ↔ ResSq v b := by
  rw [resSq_iff (k := k), exists_sqrt_iff ((rc_ne_two_iff v).2 hv) ((vl_emb_int_eq_one v).2 hb)]

theorem unitSq_iff_of_eq {x : k} {a d : R} (ha : a ∉ v.asIdeal)
    (hd : d ∉ v.asIdeal) (hx : x * algebraMap R k d = algebraMap R k a) :
    (∃ z : v.adicCompletion k, z ^ 2 = emb k v x) ↔ ResSq v (a * d) := by
  have had : a * d ∉ v.asIdeal := fun h => (v.isPrime.mem_or_mem h).elim ha hd
  rw [← exists_sqrt_int_iff (k := k) v hv had]
  have hd0 : emb k v (algebraMap R k d) ≠ 0 := ne_zero_of_unit ((vl_emb_int_eq_one v).2 hd)
  have e : emb k v (algebraMap R k (a * d)) = emb k v x * emb k v (algebraMap R k d) ^ 2 := by
    rw [map_mul, ← hx, map_mul, map_mul]; ring
  rw [e]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z * emb k v (algebraMap R k d), by rw [mul_pow, hz]⟩
  · rintro ⟨z, hz⟩; exact ⟨z / emb k v (algebraMap R k d), by rw [div_pow, hz]; field_simp⟩

omit hv in
theorem vl_emb_of_eq {x : k} {a d : R} (hd : d ∉ v.asIdeal)
    (hx : x * algebraMap R k d = algebraMap R k a) :
    vl (emb k v x) = vl (emb k v (algebraMap R k a)) := by
  rw [← hx, map_mul, map_mul, (vl_emb_int_eq_one v).2 hd, mul_one]

/-- At an odd place, `UnitSq v x` says that `x` is a unit square in `k_v`. -/
theorem unitSq_iff (x : k) :
    UnitSq v x ↔ vl (emb k v x) = 1 ∧ ∃ z : v.adicCompletion k, z ^ 2 = emb k v x := by
  constructor
  · rintro ⟨a, d, ha, hd, hx, hs⟩
    exact ⟨(vl_emb_of_eq v hd hx).trans ((vl_emb_int_eq_one v).2 ha),
      (unitSq_iff_of_eq v hv ha hd hx).2 hs⟩
  · rintro ⟨hu, hs⟩
    obtain ⟨a, ⟨d, hd⟩, hx⟩ := v.exists_primeCompl_mul_eq_of_integer x
      (by rw [← val_emb]; exact hu.le)
    have hd' : d ∉ v.asIdeal := hd
    have ha : a ∉ v.asIdeal := (vl_emb_int_eq_one v).1 ((vl_emb_of_eq v hd' hx).symm.trans hu)
    exact ⟨a, d, ha, hd', hx, (unitSq_iff_of_eq v hv ha hd' hx).1 hs⟩

/-- At an odd place, an element of `K` with trace `t ∈ k` is shallow iff `UnitSq v (t² - 4)`. -/
theorem shal_iff_unitSq {g : G (v.adicCompletion k)}
    (hg : g ∈ K _) {t : k} (ht : trc g = emb k v t) : Shal g ↔ UnitSq v (t ^ 2 - 4) := by
  rw [shal_iff (two_ne_zero' ((rc_ne_two_iff v).2 hv)) hg, unitSq_iff v hv, ht,
    map_sub (emb k v), map_pow (emb k v), map_ofNat (emb k v)]

/-- At an odd place, the square class of `d ≠ 0` depends only on its leading term. -/
theorem isSquare_emb_congr {d d' : k} (hd : d ≠ 0)
    (h : v.valuation k (d' - d) < v.valuation k d) :
    IsSquare (emb k v d') ↔ IsSquare (emb k v d) := by
  rw [isSquare_iff_exists_sqrt, isSquare_iff_exists_sqrt]
  refine exists_sqrt_congr_iff ((rc_ne_two_iff v).2 hv) ((_root_.map_ne_zero _).2 hd) ?_
  simpa only [vl_adic, ← map_sub, val_emb] using h

end LocalGroup

end
