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

public import ThinPart.Quaternion.Squares.Ideal
public import ThinPart.Quaternion.Squares.Detect

@[expose] public section

set_option linter.all false

/-!
# Finiteness of the Selmer group `B₀`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapTheory.QF.Squares

open IsDedekindDomain NumberField Ideal

variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}

/-! ### Square classes -/

theorem isSquare_trans {x y z : K} (hy : y ≠ 0) (h1 : IsSquare (x * y)) (h2 : IsSquare (y * z)) :
    IsSquare (x * z) := by
  rw [← isSquare_mul_iff hy, show x * z * (y * y) = x * y * (y * z) by ring]
  exact h1.mul h2

theorem isSquare_iff_of_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : IsSquare (x * y)) :
    IsSquare x ↔ IsSquare y := by
  constructor
  · intro h'; simpa using isSquare_trans (x := 1) hx (by simpa using h') h
  · intro h'; simpa using isSquare_trans (z := 1) hy h (by simpa using h')

theorem isSquare_mul_sq_self {x c : K} : IsSquare (x * (x * (c * c))) := ⟨x * c, by ring⟩

theorem isSquare_mul_div_sq {x c : K} (hc : c ≠ 0) : IsSquare (x * (x / (c * c))) :=
  ⟨x / c, by field_simp⟩

theorem even_ord_sq (v : Pl K) (x : K) : Even (ord v (x * x)) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ord_mul v hx hx]; exact ⟨_, rfl⟩

theorem inB_mul {x y : K} (hx : InB T x) (hy : InB T y) : InB T (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, fun q hq => by rw [ord_mul q hx.1 hy.1]; exact (hx.2 q hq).add (hy.2 q hq)⟩

theorem inB_sq {x : K} (hx : x ≠ 0) : InB T (x * x) := ⟨mul_ne_zero hx hx, fun q _ => even_ord_sq q x⟩

theorem inB_of_supp {a : 𝓞 K} (ha : a ≠ 0) (h : ∀ v ∉ T, a ∉ v.asIdeal) : InB T (up a) :=
  ⟨coe_ne_zero' ha, fun q hq => by rw [(ord_coe_eq_zero q ha).2 (h q hq)]; exact ⟨0, rfl⟩⟩

/-! ### Reduction -/

theorem exists_int_rep {b : K} (hb : b ≠ 0) : ∃ a : 𝓞 K, a ≠ 0 ∧ IsSquare (b * up a) := by
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) b
  have hd' : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have ha : a ≠ 0 := by rintro rfl; simp at hb
  have hd'' := coe_ne_zero' hd'
  refine ⟨a * d, mul_ne_zero ha hd', up a, ?_⟩
  change up a / up d * up (a * d) = _
  rw [show up (a * d) = up a * up d from rfl]; field_simp

/-- An integral element of `B₀` is, modulo squares, a unit outside `T`. -/
theorem exists_unit_outside (hT : GenCl T) {a : 𝓞 K} (ha : a ≠ 0) (hB : InB T (up a)) :
    ∃ c : K, c ≠ 0 ∧ IsSquare (up a * c) ∧ ∀ v ∉ T, ord v c = 0 := by
  obtain ⟨g, hg, hge⟩ := hT.exists_gen' (pp_ne (fac (span {a})) fun v => ex v (span {a}) / 2)
  have hg' := coe_ne_zero' hg
  have ha' := coe_ne_zero' ha
  have hgg := mul_ne_zero hg' hg'
  refine ⟨up a / (up g * up g), div_ne_zero ha' hgg, isSquare_mul_div_sq hg', fun v hv => ?_⟩
  rw [ord_div v ha' hgg, ord_mul v hg' hg', hge v hv, ex_pp, ord_eq_ex v ha]
  obtain ⟨i, hi⟩ := hB.2 v hv
  rw [ord_eq_ex v ha] at hi
  split_ifs with h
  · omega
  · rw [ex_eq_zero_of_notMem (span_ne ha) h]; simp

/-- Reduction of the exponents at the places of `U`. -/
theorem exists_reduced (π : Pl K → 𝓞 K) (hπ : ∀ v, π v ≠ 0) (hpos : ∀ v, 0 < ord v (up (π v)))
    (hsupp : ∀ v w, w ≠ v → ord w (up (π v)) = 0) (U : Finset (Pl K)) {c : K} (hc : c ≠ 0) :
    ∃ c' : K, c' ≠ 0 ∧ IsSquare (c * c') ∧ (∀ w ∉ U, ord w c' = ord w c) ∧
      ∀ w ∈ U, 0 ≤ ord w c' ∧ ord w c' ≤ 2 * ord w (up (π w)) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨c, hc, ⟨c, rfl⟩, fun _ _ => rfl, by simp⟩
  | insert v U hv ih =>
    obtain ⟨c', hc', hs, hout, hin⟩ := ih
    set n := ord v (up (π v))
    have hn : 0 < n := hpos v
    set k := ord v c' / (2 * n)
    have h1 := Int.emod_nonneg (ord v c') (show 2 * n ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (ord v c') (show 0 < 2 * n by omega)
    have h3 := Int.mul_ediv_add_emod (ord v c') (2 * n)
    set e := up (π v) ^ (-k)
    have he : e ≠ 0 := zpow_ne_zero _ (coe_ne_zero' (hπ v))
    have hee := mul_ne_zero he he
    have ho : ∀ w, ord w (c' * (e * e)) = ord w c' + 2 * (-k * ord w (up (π v))) := fun w => by
      rw [ord_mul w hc' hee, ord_mul w he he, ord_zpow]; ring
    refine ⟨c' * (e * e), mul_ne_zero hc' hee, isSquare_trans hc' hs isSquare_mul_sq_self,
      fun w hw => ?_, fun w hw => ?_⟩
    · rw [Finset.mem_insert, not_or] at hw
      rw [ho, hsupp v w hw.1, hout w hw.2]; ring
    · rw [ho]
      rcases Finset.mem_insert.1 hw with rfl | hw
      · change _ + 2 * (-k * n) ≥ 0 ∧ _ + 2 * (-k * n) ≤ 2 * n
        change 2 * n * k + _ = _ at h3
        constructor <;> nlinarith
      · rw [hsupp v w (fun e => hv (e ▸ hw))]; simpa using hin w hw

theorem exists_unit_reps : ∃ R : Finset (𝓞 K), (∀ r ∈ R, IsUnit r) ∧
    ∀ u : (𝓞 K)ˣ, ∃ r ∈ R, IsSquare ((u : K) * up r) := by
  classical
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (𝓞 K)ˣ two_ne_zero
  have := Fintype.ofFinite ((𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 2).range)
  refine ⟨Finset.univ.image fun q : (𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 2).range =>
    ((q.out : (𝓞 K)ˣ) : 𝓞 K), fun r hr => ?_, fun u => ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    exact (q.out).isUnit
  · set q : (𝓞 K)ˣ ⧸ (powMonoidHom (α := (𝓞 K)ˣ) 2).range := QuotientGroup.mk u
    obtain ⟨w, hw⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' q).symm
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ q), (u : K) * w, ?_⟩
    have : (q.out : (𝓞 K)ˣ) = u * w ^ 2 := by
      rw [show w ^ 2 = u⁻¹ * q.out from hw, mul_inv_cancel_left]
    change (u : K) * ((q.out : (𝓞 K)ˣ) : K) = _
    rw [this, Units.coe_mul, Units.coe_pow]; ring

/-- Finitely many representatives modulo squares for the elements whose ideal divides `D`. -/
theorem exists_reps_dvd {D : 𝓞 K} (hD : D ≠ 0) : ∃ R : Finset (𝓞 K),
    (∀ r ∈ R, r ∣ D) ∧ ∀ a : 𝓞 K, a ∣ D → ∃ r ∈ R, IsSquare (up a * up r) := by
  classical
  obtain ⟨U, hU, hUr⟩ := exists_unit_reps (K := K)
  let s : Set (Ideal (𝓞 K)) := {I | ∃ a : 𝓞 K, a ∣ D ∧ I = span {a}}
  have hs : s.Finite := by
    refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) (absNorm (span {D}))).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.1 (span_ne hD)))
      (map_dvd absNorm (span_singleton_dvd_span_singleton_iff_dvd.2 ha))
  let g : Ideal (𝓞 K) → 𝓞 K := fun I => if h : I ∈ s then h.choose else 1
  have hg : ∀ I ∈ s, g I ∣ D ∧ I = span {g I} := fun I h => by
    simp only [g, dite_eq_left h]; exact h.choose_spec
  refine ⟨(hs.toFinset ×ˢ U).image fun p => g p.1 * p.2, fun r hr => ?_, fun a ha => ?_⟩
  · obtain ⟨⟨I, u⟩, hp, rfl⟩ := Finset.mem_image.1 hr
    rw [Finset.mem_product] at hp
    exact (hU u hp.2).mul_right_dvd.2 (hg I (hs.mem_toFinset.1 hp.1)).1
  · have hI : span {a} ∈ s := ⟨a, ha, rfl⟩
    obtain ⟨u, hu⟩ := span_singleton_eq_span_singleton.1 (hg _ hI).2
    obtain ⟨r, hr, w, hw⟩ := hUr u
    refine ⟨g (span {a}) * r, Finset.mem_image.2 ⟨(span {a}, r),
      Finset.mem_product.2 ⟨hs.mem_toFinset.2 hI, hr⟩, rfl⟩, up a * w, ?_⟩
    rw [← hu]
    change up a * (up a * (u : K) * up r) = _
    linear_combination up a * up a * hw

/-- **Finiteness of `B₀`**: finitely many integers supported on `T` represent all classes. -/
theorem exists_reps (hT : GenCl T) : ∃ R : Finset (𝓞 K),
    (∀ r ∈ R, r ≠ 0 ∧ ∀ v ∉ T, r ∉ v.asIdeal) ∧ ∀ b, InB T b → ∃ r ∈ R, IsSquare (b * up r) := by
  choose π hπ hmem hsupp using fun v : Pl K => exists_supp v
  have hpos : ∀ v, 0 < ord v (up (π v)) := fun v => (ord_coe_pos v (hπ v)).2 (hmem v)
  have hs : ∀ v w, w ≠ v → ord w (up (π v)) = 0 := fun v w hw =>
    (ord_coe_eq_zero w (hπ v)).2 fun h => hw (hsupp v w h)
  set D : 𝓞 K := ∏ v ∈ T, π v ^ 2
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hπ v)
  obtain ⟨R, hR, hRr⟩ := exists_reps_dvd hD
  refine ⟨R, fun r hr => ⟨ne_zero_of_dvd_ne_zero hD (hR r hr), fun v hv hm => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨w, hw, hm'⟩ := (v.isPrime.prod_mem_iff).1 (mem_of_dvd _ (hR r hr) hm)
    exact hv (hsupp w v (v.isPrime.mem_of_pow_mem 2 hm') ▸ hw)
  obtain ⟨a, ha, hba⟩ := exists_int_rep hb.1
  have ha' := coe_ne_zero' ha
  have haB : InB T (up a) := ⟨ha', fun q hq => by
    obtain ⟨x, hx⟩ := hba
    have := even_ord_sq q x
    rw [← hx, ord_mul q hb.1 ha'] at this
    simpa using this.sub (hb.2 q hq)⟩
  obtain ⟨c, hc, hac, hco⟩ := exists_unit_outside hT ha haB
  obtain ⟨c', hc', hcc, hout, hin⟩ := exists_reduced π hπ hpos hs T hc
  obtain ⟨d, rfl⟩ := exists_coe_of_intAt (x := c') fun v => intAt_of_nonneg v (by
    by_cases hv : v ∈ T
    · exact (hin v hv).1
    · rw [hout v hv, hco v hv])
  have hd : d ≠ 0 := by rintro rfl; exact hc' rfl
  have hdD : d ∣ D := by
    rw [← span_singleton_dvd_span_singleton_iff_dvd, dvd_iff_ex (span_ne hd) (span_ne hD)]
    intro v
    rw [← Int.ofNat_le, ← ord_eq_ex v hd, ← ord_eq_ex v hD]
    by_cases hv : v ∈ T
    · obtain ⟨e, he⟩ : π v ^ 2 ∣ D := Finset.dvd_prod_of_mem _ hv
      have he0 : e ≠ 0 := right_ne_zero_of_mul (he ▸ hD)
      rw [he, show up (π v ^ 2 * e) = up (π v) ^ 2 * up e from rfl,
        ord_mul v (pow_ne_zero _ (coe_ne_zero' (hπ v))) (coe_ne_zero' he0), ord_pow]
      have := (hin v hv).2
      have := ord_coe_nonneg v e
      push_cast; omega
    · rw [hout v hv, hco v hv]; exact ord_coe_nonneg v D
  obtain ⟨r, hr, hdr⟩ := hRr d hdD
  exact ⟨r, hr, isSquare_trans ha' hba (isSquare_trans hc hac (isSquare_trans hc' hcc hdr))⟩

end GapTheory.QF.Squares
