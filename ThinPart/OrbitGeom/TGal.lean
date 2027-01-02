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

public import ThinPart.OrbitGeom.TOrd
public import ThinPart.OrbitGeom.TLat
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import TauCeti.NumberTheory.NumberField.FixedField
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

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

open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

variable (k L) in
/-- The Galois action on `Lˣ`. -/
def gact : Act (L ≃ₐ[k] L) (Fld L) where
  toFun g := MonoidHom.toAdditive (Units.map (g : L →* L))
  map_one' := AddMonoidHom.ext fun _ => rfl
  map_mul' _ _ := AddMonoidHom.ext fun _ => rfl

theorem gact_val (g : L ≃ₐ[k] L) (x : Fld L) : (gact k L g x).val = g x.val := rfl

theorem Fld.ext' {K : Type} [Field K] {x y : Fld K} (h : x.val = y.val) : x = y :=
  Additive.toMul.injective (Units.ext h)

/-- The translate of a prime. -/
def psm (g : L ≃ₐ[k] L) (w : Pr L) : Pr L :=
  ⟨g • w.asIdeal, inferInstance, fun h => w.ne_bot (by
    rw [← inv_smul_smul g w.asIdeal, h]; exact Ideal.map_bot)⟩

theorem psm_asIdeal (g : L ≃ₐ[k] L) (w : Pr L) : (psm g w).asIdeal = g • w.asIdeal := rfl

theorem psm_one (w : Pr L) : psm (1 : L ≃ₐ[k] L) w = w := HeightOneSpectrum.ext (one_smul _ _)

theorem psm_mul (g h : L ≃ₐ[k] L) (w : Pr L) : psm (g * h) w = psm g (psm h w) :=
  HeightOneSpectrum.ext (mul_smul _ _ _)

theorem ordH_psm (g : L ≃ₐ[k] L) (w : Pr L) (x : Fld L) :
    ordH (psm g w) (gact k L g x) = ordH w x := by
  let e := MulSemiringAction.toRingEquiv (L ≃ₐ[k] L) (𝓞 L) g
  have hσ : (IsFractionRing.ringEquivOfRingEquiv e : L ≃+* L) = g.toRingEquiv := by
    apply RingEquiv.toRingHom_injective
    refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 L)) (S := L) (RingHom.ext fun r ↦ ?_)
    simp [e]
  have hw : (psm g w).asIdeal = Ideal.map e w.asIdeal := by
    rw [psm_asIdeal, Ideal.pointwise_smul_def]; rfl
  have := HeightOneSpectrum.valuation_ringEquivOfRingEquiv (K := L) (K' := L) e hw x.val
  rw [hσ] at this
  rw [ordH_app, ordH_app, gact_val, ← this]; rfl

/-- `w` has trivial decomposition group. -/
def Free' (k : Type) [Field k] [Algebra k L] (w : Pr L) : Prop :=
  ∀ g : L ≃ₐ[k] L, g • w.asIdeal = w.asIdeal → g = 1

theorem free'_iff (w : Pr L) : Free' k w ↔ MulAction.stabilizer (L ≃ₐ[k] L) w.asIdeal = ⊥ :=
  ⟨fun h => eq_bot_iff.2 fun g hg => h g hg, fun h g hg => by
    have : g ∈ MulAction.stabilizer (L ≃ₐ[k] L) w.asIdeal := hg
    rwa [h] at this⟩

theorem Free'.psm {w : Pr L} (h : Free' k w) (g : L ≃ₐ[k] L) : Free' k (psm g w) := fun s hs => by
  have := h (g⁻¹ * s * g) (by rw [mul_smul, mul_smul, ← psm_asIdeal, hs, psm_asIdeal, inv_smul_smul])
  rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at this

/-- The fixed field. -/
abbrev FF (H : Subgroup (L ≃ₐ[k] L)) : Type := fixedField H

/-- Inclusion of the fixed field. -/
def incF (H : Subgroup (L ≃ₐ[k] L)) : Fld (FF H) →+ Fld L :=
  MonoidHom.toAdditive (Units.map (algebraMap (FF H) L).toMonoidHom)

theorem incF_inj (H : Subgroup (L ≃ₐ[k] L)) : Function.Injective (incF H) := fun _ _ e =>
  Fld.ext' (Subtype.ext (congrArg Fld.val e))

theorem mem_incF (H : Subgroup (L ≃ₐ[k] L)) (x : Fld L) :
    x ∈ (incF H).range ↔ x ∈ (gact k L).fix H := by
  constructor
  · rintro ⟨y, rfl⟩ g hg
    exact Fld.ext' ((mem_fixedField_iff H _).1 y.toMul.val.2 g hg)
  · intro h
    exact ⟨Additive.ofMul (Units.mk0 ⟨x.val, (mem_fixedField_iff H _).2 fun g hg =>
      congrArg Fld.val (h g hg)⟩ fun e => x.toMul.ne_zero (congrArg Subtype.val e)), Fld.ext' rfl⟩

/-- The prime below. -/
abbrev und (H : Subgroup (L ≃ₐ[k] L)) (w : Pr L) : Pr (FF H) := w.under (𝓞 (FF H))

theorem und_psm {H : Subgroup (L ≃ₐ[k] L)} {g : L ≃ₐ[k] L} (hg : g ∈ H) (w : Pr L) :
    und H (psm g w) = und H w :=
  HeightOneSpectrum.ext (Ideal.under_smul (𝓞 (FF H)) w.asIdeal (⟨g, hg⟩ : H))

theorem und_eq_iff (H : Subgroup (L ≃ₐ[k] L)) (w w' : Pr L) :
    und H w' = und H w ↔ ∃ g ∈ H, psm g w = w' := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 (FF H)) (𝓞 L) H w.asIdeal
      w'.asIdeal (congrArg HeightOneSpectrum.asIdeal h).symm
    exact ⟨g, g.2, HeightOneSpectrum.ext hg.symm⟩
  · rintro ⟨g, hg, rfl⟩; exact und_psm hg w

theorem card_primesOver (H : Subgroup (L ≃ₐ[k] L)) {w : Pr L} (h : Free' k w) :
    ((und H w).asIdeal.primesOver (𝓞 L)).ncard = finrank (FF H) L := by
  rw [ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot (FF H) L _ w.asIdeal, eq_bot_iff]
  intro g hg
  obtain ⟨g, rfl⟩ := (subgroupEquivAlgEquiv H).surjective g
  have : (g : L ≃ₐ[k] L) • w.asIdeal = w.asIdeal :=
    (Subgroup.subgroupEquivAlgEquiv_smul_ideal H g _).symm.trans hg
  rw [show g = 1 from Subtype.ext (h _ this), map_one]; exact one_mem _

theorem ordH_incF (H : Subgroup (L ≃ₐ[k] L)) {w : Pr L} (h : Free' k w) (x : Fld (FF H)) :
    ordH w (incF H x) = ordH (und H w) x := by
  have e := (ncard_primesOver_eq_finrank_iff_of_isGalois (FF H) L _).1 (card_primesOver H h)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal (L ≃ₐ[FF H] L)] at e
  have := HeightOneSpectrum.valuation_liesOver L (und H w) w x.val
  rw [e.1, pow_one] at this
  rw [ordH_app, ordH_app, this]; rfl

theorem ordH_incF_eq_zero (H : Subgroup (L ≃ₐ[k] L)) (w : Pr L) (x : Fld (FF H)) :
    ordH w (incF H x) = 0 ↔ ordH (und H w) x = 0 := by
  have := HeightOneSpectrum.valuation_liesOver L (und H w) w x.val
  change -WithZero.log (w.valuation L (algebraMap (FF H) L x.val)) = 0 ↔ _
  rw [← this, ordH_app, WithZero.log_pow]
  simp [(Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal (und H w).ne_bot).ne']

end

end OrbitGeom.Tor
