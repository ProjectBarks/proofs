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

public import QuaternionKernel.Squares.Basis
public import QuaternionKernel.Squares.Lemma5
public import QuaternionKernel.Iface.Family

/-!
# Translation to the shared vocabulary
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Classical

namespace QuaternionKernel.Squares

open IsDedekindDomain NumberField Ideal UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K] {T Q : Finset (Pl K)} {I : Ideal (𝓞 K)}

/-! ### Squares -/

theorem unitSq_iff {v : Pl K} {x : K} : QuaternionKernel.UnitSq v x ↔ UnitSq v x := by
  have key : ∀ a d : 𝓞 K, d ∉ v.asIdeal →
      (QuaternionKernel.ResSq v (a * d) ↔ IsSquare (red v a / red v d)) := fun a d hd => by
    change ResSq v _ ↔ _
    have := red_ne_zero v hd
    rw [resSq_iff, map_mul]
    constructor
    · rintro ⟨r, hr⟩; exact ⟨r / red v d, by field_simp; linear_combination hr⟩
    · rintro ⟨r, hr⟩; exact ⟨r * red v d, by field_simp at hr; linear_combination red v d * hr⟩
  constructor
  · rintro ⟨a, d, ha, hd, e, hs⟩
    change x * up d = up a at e
    have hr := res_eq v hd e
    have ha0 := ne_zero_of_notMem v ha
    have hd0 := ne_zero_of_notMem v hd
    have hx : x ≠ 0 := fun h => coe_ne_zero' ha0 (by rw [← e, h, zero_mul])
    have ho := (ord_coe_eq_zero v ha0).2 ha
    rw [← e, ord_mul v hx (coe_ne_zero' hd0), (ord_coe_eq_zero v hd0).2 hd, add_zero] at ho
    exact ⟨hx, ho, hr ▸ (key a d hd).1 hs⟩
  · rintro ⟨hx, ho, hs⟩
    obtain ⟨a, d, hd, e⟩ := exists_frac v (intAt_of_nonneg v ho.ge)
    have hd0 := ne_zero_of_notMem v hd
    have ha0 : a ≠ 0 := fun h => mul_ne_zero hx (coe_ne_zero' hd0) (by rw [e, h]; simp)
    refine ⟨a, d, (ord_coe_eq_zero v ha0).1 ?_, hd, e, (key a d hd).2 (res_eq v hd e ▸ hs)⟩
    rw [← e, ord_mul v hx (coe_ne_zero' hd0), (ord_coe_eq_zero v hd0).2 hd, ho, add_zero]

theorem sqAt_iff {v : Pl K} {x : K} : QuaternionKernel.SqAt v x ↔ SqAt v x :=
  exists_congr fun _ => and_congr_right fun _ => unitSq_iff

theorem shallowTr_of {v : Pl K} {t : K} (h : ShallowTr v t) : QuaternionKernel.ShallowTr v t := by
  rw [QuaternionKernel.ShallowTr, sq]; exact unitSq_iff.2 h

theorem sUnit_of {S : Finset (Pl K)} {F x y : K} (h : SUnit S F x y) : QuaternionKernel.SUnit S F x y := by
  rw [QuaternionKernel.SUnit, sq, sq]; exact h

theorem qpow_eq {F : K} (s : QF F) (n : ℕ) : qpow F (s.re, s.im) n = ((s ^ n).re, (s ^ n).im) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qpow, ih, pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    congr 1; ring

theorem splitAt_of {v : Pl K} {F y : K} (hF : F ≠ 0)
    (h : v.valuation K (F - y ^ 2) < v.valuation K (4 * F)) : SplitAt v F := by
  rw [sq] at h
  have h4 : (4 : K) ≠ 0 := by norm_num
  have hle : v.valuation K 4 ≤ 1 := intAt_ofNat v 4
  have hlt : v.valuation K (F - y * y) < v.valuation K F :=
    h.trans_le (by rw [map_mul]; exact mul_le_of_le_one_left' hle)
  have he : v.valuation K (y * y) = v.valuation K F := Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  refine ⟨y, fun h0 => ?_, ?_⟩
  · rw [h0, mul_zero, map_zero] at he; exact val_ne_zero v hF he.symm
  · rwa [Valuation.map_sub_swap, map_mul _ 4, he, ← map_mul]

/-! ### Ideals -/

theorem expo_eq (v : Pl K) (hI : I ≠ 0) : expo v I = ex v I :=
  HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hI v

theorem prodV_eq (s : Finset (Pl K)) : prodV s = rad s := by simp [prodV, rad, pp]

theorem prodV_le {s : Finset (Pl K)} {v : Pl K} : prodV s ≤ v.asIdeal ↔ v ∈ s := by
  rw [prodV_eq, ← dvd_iff_le, dvd_rad]

theorem primeTo_iff : PrimeTo T I ↔ Prime' T I :=
  and_congr_right fun hI => forall₂_congr fun v _ => by rw [ex_eq_zero v hI, dvd_iff_le]

theorem suppOn_iff : SuppOn T I ↔ I ≠ 0 ∧ ∀ v ∈ fac I, v ∈ T :=
  and_congr_right fun hI => forall_congr' fun v => by rw [mem_fac hI, dvd_iff_le]

theorem outIdl_eq (T : Finset (Pl K)) {b : 𝓞 K} (hb : b ≠ 0) : outIdl T b = out T b := by
  have hp : ∀ p ∈ (normalizedFactors (span {b})).filter
      (fun p => p ∉ T.image fun v => v.asIdeal), Prime p := fun p hp =>
    prime_of_normalized_factor p (Multiset.mem_of_mem_filter hp)
  have h0 : outIdl T b ≠ 0 := Multiset.prod_ne_zero fun h => not_prime_zero (hp 0 h)
  refine eq_of_ex h0 (out_ne T b) fun v => ?_
  rw [← expo_eq v h0, expo, outIdl, normalizedFactors_prod_of_prime hp, Multiset.count_filter]
  have hm : v.asIdeal ∈ T.image (fun v => v.asIdeal) ↔ v ∈ T :=
    Finset.mem_image.trans ⟨fun ⟨w, hw, e⟩ => HeightOneSpectrum.ext e ▸ hw, fun h => ⟨v, h, rfl⟩⟩
  by_cases hv : v ∈ T
  · rw [ite_eq_right (not_not.2 (hm.2 hv)), out, ex_outI_of_mem T hv]
  · rw [ite_eq_left (mt hm.1 hv), out, ex_outI_of_notMem T hv (span_ne hb)]
    exact HeightOneSpectrum.count_normalizedFactors_eq_multiplicity (span_ne hb) v

theorem supp_iff {a : 𝓞 K} : Supp (T : Set (Pl K)) a ↔ a ≠ 0 ∧ ∀ v ∉ T, a ∉ v.asIdeal :=
  and_congr_right fun _ => ⟨fun h v hv hm => hv (h v hm), fun h v hm => by
    by_contra hv; exact h v hv hm⟩

end QuaternionKernel.Squares
