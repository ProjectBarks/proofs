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

public import ThinPart.OrbitGeom.TFam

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

open NumberField IsDedekindDomain IntermediateField AddSubgroup NumberField.Chebotarev
open scoped nonZeroDivisors

section
variable {K : Type} [Field K] [NumberField K]

theorem exists_ordH (v : Pr K) (n : ℤ) : ∃ x : Fld K, ordH v x = n := by
  obtain ⟨x, hx⟩ := v.valuation_surjective K (WithZero.exp (-n))
  have : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact WithZero.exp_ne_zero hx.symm
  exact ⟨Additive.ofMul (Units.mk0 x this), by rw [ordH_app]; simp [Fld.val, hx]⟩

/-- The class of a finitely supported divisor. -/
def clv : (Pr K →₀ ℤ) →+ Cl K :=
  Finsupp.liftAddHom fun v => zmultiplesHom _ (Additive.ofMul v.classGroupMk)

theorem clv_single (v : Pr K) (n : ℤ) :
    clv (Finsupp.single v n) = n • Additive.ofMul v.classGroupMk := by simp [clv]

/-- The divisor of an element. -/
def dvl : Fld K →+ (Pr K →₀ ℤ) :=
  AddMonoidHom.mk' (fun x => Finsupp.ofSupportFinite (fun v => ordH v x) (finite_ord x))
    fun x y => Finsupp.ext fun v => map_add (ordH v) x y

theorem dvl_app (x : Fld K) (v : Pr K) : dvl x v = ordH v x := rfl

theorem clv_eq_zero (d : Pr K →₀ ℤ) : clv d = 0 ↔ ∃ x, dvl x = d := by
  let w : d.support → Pr K := Subtype.val
  have hw : Function.Injective w := Subtype.val_injective
  have out : ∀ v ∉ Set.range w, d v = 0 := fun v hv => by
    by_contra h; exact hv ⟨⟨v, Finsupp.mem_support_iff.2 h⟩, rfl⟩
  have : clv d = clsD w fun i => d i := by
    change ∑ v ∈ d.support, d v • Additive.ofMul v.classGroupMk = ∑ i : d.support, d i • _
    exact (Finset.sum_coe_sort d.support fun v => d v • Additive.ofMul v.classGroupMk).symm
  rw [this, clsD_eq_zero hw]
  refine exists_congr fun x => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨fun i => ?_, fun v hv => ?_⟩⟩
  · refine Finsupp.ext fun v => ?_
    rw [dvl_app]
    by_cases hv : v ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hv; exact h1 i
    · rw [h2 v hv, out v hv]
  · exact congrArg (· i.1) h
  · rw [← dvl_app, h, out v hv]

end

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

/-- The ramification index of `w` over the fixed field. -/
abbrev ram (H : Subgroup (L ≃ₐ[k] L)) (w : Pr L) : ℕ := w.asIdeal.ramificationIdx (𝓞 (FF H))

theorem ram_pos (H : Subgroup (L ≃ₐ[k] L)) (w : Pr L) : 0 < ram H w :=
  w.asIdeal.ramificationIdx_pos _

theorem ordH_incF' (H : Subgroup (L ≃ₐ[k] L)) (w : Pr L) (x : Fld (FF H)) :
    ordH w (incF H x) = ram H w * ordH (und H w) x := by
  have := HeightOneSpectrum.valuation_liesOver L (und H w) w x.val
  change -WithZero.log (w.valuation L (algebraMap (FF H) L x.val)) = _
  rw [← this, ordH_app, WithZero.log_pow, nsmul_eq_mul, mul_neg]

theorem ram_eq {H : Subgroup (L ≃ₐ[k] L)} {w w' : Pr L} (h : und H w' = und H w) :
    ram H w' = ram H w := by
  obtain ⟨x, hx⟩ := exists_ordH (und H w) 1
  obtain ⟨g, hg, rfl⟩ := (und_eq_iff H w w').1 h
  have := ordH_psm g w (incF H x)
  rw [(mem_incF H _).1 ⟨x, rfl⟩ g hg, ordH_incF', ordH_incF', h, hx] at this
  simpa using this

theorem ram_eq_one (H : Subgroup (L ≃ₐ[k] L)) {w : Pr L}
    (h : ¬ w.asIdeal ∣ differentIdeal (𝓞 k) (𝓞 L)) : ram H w = 1 := by
  have := not_dvd_differentIdeal_iff.1 h
  have h1 : w.asIdeal.ramificationIdx (𝓞 k) = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  exact Nat.dvd_one.1 (h1 ▸ Ideal.ramificationIdx_above_dvd (R := 𝓞 k) (und H w).asIdeal w.asIdeal)

variable (k L) in
/-- The primes of `L` ramified over `k`. -/
def ramS : Finset (Pr L) :=
  (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 k) (B := 𝓞 L))).toFinset

theorem mem_ramS (w : Pr L) : w ∈ ramS k L ↔ w.asIdeal ∣ differentIdeal (𝓞 k) (𝓞 L) :=
  Set.Finite.mem_toFinset _

/-- A prime above `v`. -/
def abv (H : Subgroup (L ≃ₐ[k] L)) (v : Pr (FF H)) : Pr L :=
  (HeightOneSpectrum.under_surjective (𝓞 (FF H)) (B := 𝓞 L) v).choose

theorem und_abv (H : Subgroup (L ≃ₐ[k] L)) (v : Pr (FF H)) : und H (abv H v) = v :=
  (HeightOneSpectrum.under_surjective (𝓞 (FF H)) (B := 𝓞 L) v).choose_spec

/-- Extension of divisors. -/
def extD (H : Subgroup (L ≃ₐ[k] L)) : (Pr (FF H) →₀ ℤ) →+ (Pr L → ℤ) :=
  AddMonoidHom.mk' (fun d w => ram H w * d (und H w)) fun d e => by ext; simp [mul_add]

theorem extD_app (H : Subgroup (L ≃ₐ[k] L)) (d : Pr (FF H) →₀ ℤ) (w : Pr L) :
    extD H d w = ram H w * d (und H w) := rfl

theorem extD_dvl (H : Subgroup (L ≃ₐ[k] L)) (x : Fld (FF H)) (w : Pr L) :
    extD H (dvl x) w = ordH w (incF H x) := (ordH_incF' H w x).symm

theorem extD_inj (H : Subgroup (L ≃ₐ[k] L)) : Function.Injective (extD H) := fun d e h => by
  refine Finsupp.ext fun v => ?_
  have := congrFun h (abv H v)
  rw [extD_app, extD_app, und_abv] at this
  exact mul_left_cancel₀ (by exact_mod_cast (ram_pos H _).ne') this

theorem mem_extD (H : Subgroup (L ≃ₐ[k] L)) {d : Pr L → ℤ} (hf : {w | d w ≠ 0}.Finite)
    (hi : ∀ g ∈ H, ∀ w, d (psm g w) = d w) (hd : ∀ w, (ram H w : ℤ) ∣ d w) :
    d ∈ (extD H).range := by
  refine ⟨Finsupp.ofSupportFinite (fun v => d (abv H v) / ram H (abv H v))
    ((hf.image (und H)).subset fun v hv => ⟨_, fun h => hv (by simp [h]), und_abv H v⟩), ?_⟩
  ext w
  obtain ⟨g, hg, e⟩ := (und_eq_iff H w _).1 (und_abv H (und H w))
  change (ram H w : ℤ) * (d (abv H (und H w)) / ram H (abv H (und H w))) = _
  rw [ram_eq (und_abv H _), ← e, hi g hg, Int.mul_ediv_cancel' (hd w)]

namespace Fam
variable {ι : Type} [Fintype ι] (F : Fam k L ι)

/-- The primes of the fixed field below the family. -/
def below (H : Subgroup (L ≃ₐ[k] L)) : Set (Pr (FF H)) := und H '' Set.range F.pr

theorem und_mem_below (H : Subgroup (L ≃ₐ[k] L)) (w : Pr L) :
    und H w ∈ F.below H ↔ w ∈ Set.range F.pr := by
  refine ⟨?_, fun h => ⟨w, h, rfl⟩⟩
  rintro ⟨w', hw', e⟩
  obtain ⟨g, -, rfl⟩ := (und_eq_iff H w' w).1 e.symm
  exact (F.range_psm _ g).2 hw'


/-- Restriction of divisors of the fixed field to the family. -/
def res (H : Subgroup (L ≃ₐ[k] L)) : (Pr (FF H) →₀ ℤ) →+ (ι → (L ≃ₐ[k] L) → ℤ) :=
  AddMonoidHom.mk' (fun d i g => extD H d (F.pr (i, g))) fun d e => by ext; simp

theorem res_dvl (H : Subgroup (L ≃ₐ[k] L)) (x : Fld (FF H)) :
    F.res H (dvl x) = F.dv (incF H x) := by ext; exact extD_dvl H x _

/-- Divisors of the fixed field supported on the family. -/
def onF (H : Subgroup (L ≃ₐ[k] L)) : AddSubgroup (Pr (FF H) →₀ ℤ) :=
  (Finsupp.supported ℤ ℤ (F.below H)).toAddSubgroup

theorem mem_onF (H : Subgroup (L ≃ₐ[k] L)) (d : Pr (FF H) →₀ ℤ) :
    d ∈ F.onF H ↔ ∀ w ∉ Set.range F.pr, d (und H w) = 0 := by
  change d ∈ Finsupp.supported ℤ ℤ (F.below H) ↔ _
  rw [Finsupp.mem_supported']
  refine ⟨fun h w hw => h _ (mt (F.und_mem_below H w).1 hw), fun h v hv => ?_⟩
  rw [← und_abv H v] at hv ⊢
  exact h _ (mt (F.und_mem_below H _).2 hv)

theorem dvl_mem_onF (H : Subgroup (L ≃ₐ[k] L)) (x : Fld (FF H)) :
    dvl x ∈ F.onF H ↔ incF H x ∈ F.SU := by
  simp only [mem_onF, mem_SU, ordH_incF_eq_zero, dvl_app]

theorem res_inj (H : Subgroup (L ≃ₐ[k] L)) {d : Pr (FF H) →₀ ℤ} (hd : d ∈ F.onF H)
    (h : F.res H d = 0) : d = 0 := extD_inj H (by
  rw [map_zero]; ext w
  by_cases hw : w ∈ Set.range F.pr
  · obtain ⟨q, rfl⟩ := hw; exact congrFun (congrFun h q.1) q.2
  · rw [extD_app, (F.mem_onF H d).1 hd w hw, mul_zero]; rfl)

theorem map_res (H : Subgroup (L ≃ₐ[k] L)) : (F.onF H).map (F.res H) = (fact _ ι).fix H := by
  refine le_antisymm ?_ fun d hd => ?_
  · rintro _ ⟨d, -, rfl⟩ g hg
    ext i h
    rw [fact_app]
    change extD H d (F.pr (i, g⁻¹ * h)) = extD H d (F.pr (i, h))
    have := und_psm (inv_mem hg) (F.pr (i, h))
    rw [extD_app, extD_app, pr_mul, ram_eq this, this]
  let e : Pr L → ℤ := Function.extend F.pr (Function.uncurry d) 0
  have e1 : ∀ q, e (F.pr q) = d q.1 q.2 := fun q => F.pr_inj.extend_apply _ _ q
  have e0 : ∀ w ∉ Set.range F.pr, e w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  obtain ⟨c, hc⟩ := mem_extD H (d := e) ((Set.finite_range F.pr).subset fun w hw =>
    by_contra fun h => hw (e0 w h)) (fun g hg w => by
      by_cases hw : w ∈ Set.range F.pr
      · obtain ⟨⟨i, h⟩, rfl⟩ := hw
        rw [← pr_mul, e1, e1]
        have := congrFun (congrFun (hd g hg) i) (g * h)
        rw [fact_app, inv_mul_cancel_left] at this; exact this.symm
      · rw [e0 w hw, e0 _ (mt (F.range_psm w g).1 hw)]) fun w => by
      by_cases hw : w ∈ Set.range F.pr
      · obtain ⟨q, rfl⟩ := hw
        obtain ⟨x, hx⟩ := exists_ordH (und H (F.pr q)) 1
        have := ordH_incF H (F.free_pr q) x
        rw [ordH_incF', hx, mul_one] at this
        rw [this]; exact one_dvd _
      · rw [e0 w hw]; exact dvd_zero _
  refine ⟨c, (F.mem_onF H c).2 fun w hw => ?_, funext fun i => funext fun g =>
    (congrFun hc _).trans (e1 (i, g))⟩
  have := (congrFun hc w).trans (e0 w hw)
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (ram_pos H w).ne')

/-- The classes of the fixed field represented on the family. -/
abbrev N (H : Subgroup (L ≃ₐ[k] L)) : AddSubgroup (Cl (FF H)) := (F.onF H).map clv

theorem mem_N (H : Subgroup (L ≃ₐ[k] L)) {v : Pr (FF H)} (hv : v ∈ F.below H) :
    Additive.ofMul v.classGroupMk ∈ F.N H :=
  ⟨Finsupp.single v 1, Finsupp.single_mem_supported ℤ _ hv, by rw [clv_single, one_smul]⟩

/-- `[D^H : P_H]` is the order of the subgroup of represented classes. -/
theorem idx_P (H : Subgroup (L ≃ₐ[k] L)) :
    (F.P H).relIndex ((fact _ ι).fix H) = Nat.card (F.N H) := by
  have e1 : F.P H = ((F.onF H) ⊓ (clv (K := FF H)).ker).map (F.res H) := by
    ext d
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := (mem_incF H x).2 hx.2
      exact ⟨_, ⟨(F.dvl_mem_onF H y).2 hx.1, (clv_eq_zero _).2 ⟨y, rfl⟩⟩, F.res_dvl H y⟩
    · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
      obtain ⟨y, rfl⟩ := (clv_eq_zero c).1 h2
      exact ⟨_, ⟨(F.dvl_mem_onF H y).1 h1, (mem_incF H _).1 ⟨y, rfl⟩⟩, (F.res_dvl H y).symm⟩
  rw [e1, ← map_res, idx_map_of_inj _ inf_le_left fun _ => F.res_inj H, inf_relIndex_left,
    relIndex_ker]

end Fam

end

end OrbitGeom.Tor
