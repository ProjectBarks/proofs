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

public import ThinPart.OrbitGeom.TSub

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

/-- Index bound through a homomorphism to a finite group. -/
theorem idx_of_hom {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite B] {T S : AddSubgroup A}
    (f : A →+ B) (U : AddSubgroup B) (h : ∀ x ∈ S, f x ∈ U → x ∈ T) : IdxLe T S U.index :=
  IdxLe.of_map f (S' := ⊤) (by rw [IdxLe, relIndex_top_right]; exact ⟨index_ne_zero_of_finite, le_rfl⟩)
    (fun _ _ => trivial) h

/-- Index bound for a group of exponent `n` mapping to `κ → ℤ`. -/
theorem idx_of_exp {A κ : Type} [AddCommGroup A] [Fintype κ] {T S : AddSubgroup A}
    (f : A →+ (κ → ℤ)) (U : AddSubgroup (κ → ℤ)) {n : ℕ} (hn : n ≠ 0)
    (h1 : ∀ x ∈ S, n • f x ∈ U) (h2 : ∀ x ∈ S, f x ∈ U → x ∈ T) :
    IdxLe T S (n ^ Fintype.card κ) := by
  have : Free ℤ (S.map f) := inferInstanceAs (Free ℤ (S.map f).toIntSubmodule)
  have : Module.Finite ℤ (S.map f) := inferInstanceAs (Module.Finite ℤ (S.map f).toIntSubmodule)
  refine IdxLe.of_map f ((idxLe_of_nsmul (T := U) (S := S.map f) hn ?_).mono
    (Nat.pow_le_pow_right hn.bot_lt ((S.map f).toIntSubmodule.finrank_le.trans (by simp))))
    (fun x hx => ⟨x, hx, rfl⟩) h2
  rintro _ ⟨x, hx, rfl⟩; exact h1 x hx

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

namespace Fam
variable {ι : Type} [Fintype ι] (F : Fam k L ι)

theorem dvo_psm (g : L ≃ₐ[k] L) (w : Pr L) (x : Fld L) :
    F.dvo (gact k L g x) (psm g w) = F.dvo x w := by simp only [dvo_app, range_psm, ordH_psm]

theorem finite_dvo (x : Fld L) : {w | F.dvo x w ≠ 0}.Finite :=
  (finite_ord x).subset fun w hw h => hw (by simp [dvo_app, h])

/-- Divisors of the fixed field off the family. -/
def offF (H : Subgroup (L ≃ₐ[k] L)) : AddSubgroup (Pr (FF H) →₀ ℤ) :=
  (Finsupp.supported ℤ ℤ (F.below H)ᶜ).toAddSubgroup

theorem dvo_eq_extD (H : Subgroup (L ≃ₐ[k] L)) (x : Fld (FF H)) :
    F.dvo (incF H x) = extD H ((dvl x).filter (· ∉ F.below H)) := by
  ext w
  rw [dvo_app, extD_app, Finsupp.filter_apply, ordH_incF', dvl_app]
  by_cases h : w ∈ Set.range F.pr <;> simp [h, und_mem_below]

theorem offF_app (H : Subgroup (L ≃ₐ[k] L)) {c : Pr (FF H) →₀ ℤ} (hc : c ∈ F.offF H) {w : Pr L}
    (hw : w ∈ Set.range F.pr) : c (und H w) = 0 :=
  (Finsupp.mem_supported' ℤ c).1 hc _ (not_not.2 ((F.und_mem_below H w).2 hw))

/-- `[extended divisors off S : principal ones] ≤ [Cl : N]`. -/
theorem idx_off (H : Subgroup (L ≃ₐ[k] L)) :
    IdxLe (((gact k L).fix H).map F.dvo) ((F.offF H).map (extD H)) (F.N H).index := by
  refine IdxLe.of_surj (extD H) (idx_of_hom (T := (((gact k L).fix H).map F.dvo).comap (extD H)) (S := F.offF H) clv (F.N H) fun c hc ⟨c', hc', e⟩ => ?_) ?_
    fun _ _ h => h
  · obtain ⟨x, hx⟩ := (clv_eq_zero (c - c')).1 (by rw [map_sub, e, sub_self])
    refine ⟨incF H x, (mem_incF H _).1 ⟨x, rfl⟩, ?_⟩
    ext w
    rw [dvo_app, ← extD_dvl, hx, map_sub, Pi.sub_apply, extD_app, extD_app]
    split_ifs with hw
    · rw [F.offF_app H hc hw, mul_zero]
    · rw [(F.mem_onF H c').1 hc' w hw]; simp
  · rintro _ ⟨c, hc, rfl⟩; exact ⟨c, hc, by simp⟩

variable {F} {K H : Subgroup (L ≃ₐ[k] L)} {σ : L ≃ₐ[k] L} {p : ℕ}

theorem dvo_inv (S : Step K H σ p) {y : Fld L} (hy : y ∈ (gact k L).fix K)
    (hs : gact k L σ y - y ∈ F.SU) : ∀ g ∈ H, ∀ w, F.dvo y (psm g w) = F.dvo y w := by
  let Q : Subgroup (L ≃ₐ[k] L) :=
    { carrier := {g | F.dvo (gact k L g y) = F.dvo y}
      one_mem' := by change F.dvo (gact k L 1 y) = _; rw [Act.one_app]
      mul_mem' := fun {g h} hg hh => by
        change F.dvo (gact k L (g * h) y) = _
        have := F.stable_SU g _ (show gact k L h y - y ∈ F.SU by
          rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]; exact hh)
        rw [AddMonoidHom.mem_ker, map_sub, map_sub, sub_eq_zero] at this
        rw [Act.mul_app, this]; exact hg
      inv_mem' := fun {g} hg => by
        change F.dvo (gact k L g⁻¹ y) = _
        have := F.stable_SU g⁻¹ _ (show gact k L g y - y ∈ F.SU by
          rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]; exact hg)
        rw [AddMonoidHom.mem_ker, map_sub, Act.inv_app, map_sub, sub_eq_zero] at this
        exact this.symm }
  have hQ : H ≤ Q := fun g hg => by
    obtain ⟨i, -, hi⟩ := S.gen g hg
    have hσ : σ ∈ Q := by
      change F.dvo (gact k L σ y) = _; rw [← sub_eq_zero, ← map_sub]; exact hs
    have hk : (σ ^ i)⁻¹ * g ∈ Q := congrArg F.dvo (hy _ hi)
    simpa using mul_mem (pow_mem hσ i) hk
  intro g hg w
  rw [← F.dvo_psm g w y, show F.dvo (gact k L g y) = _ from hQ hg]

/-- Elements of `L^K` whose divisor off `S` is `H`-invariant. -/
def ambY (F : Fam k L ι) (K : Subgroup (L ≃ₐ[k] L)) (σ : L ≃ₐ[k] L) : AddSubgroup (Fld L) :=
  (gact k L).fix K ⊓ F.SU.comap (dif ((gact k L).op σ))

theorem idx_ambY (S : Step K H σ p) :
    IdxLe (F.SUH K ⊔ (gact k L).fix H) (F.ambY K σ)
      ((F.N H).index * p ^ (ramS k L).card) := by
  let a := gact k L
  have hfix : ∀ y ∈ F.ambY K σ, cn (a.op σ) p y ∈ a.fix H := fun y hy => by
    rw [S.fix_eq]; exact ⟨cn_mem (fun _ => S.stab a) p hy.1, mem_fx.2 (s_cn _ (S.per a hy.1))⟩
  have hcn : ∀ y ∈ F.ambY K σ, F.dvo (cn (a.op σ) p y) = p • F.dvo y := fun y hy => by
    have : ∀ i : ℕ, F.dvo (a (σ ^ i) y) = F.dvo y := fun i => funext fun v => by
      rw [← psm_psm_inv (σ ^ i) v, dvo_psm, dvo_inv S hy.1 hy.2 _ (pow_mem S.mem i)]
    rw [cn_app, map_sum]
    simp only [Act.it_app, this, Finset.sum_const, Finset.card_range]
  have hdvd : ∀ y ∈ a.fix H, ∀ w, (ram H w : ℤ) ∣ F.dvo y w := fun y hy w => by
    obtain ⟨x, rfl⟩ := (mem_incF H y).2 hy
    rw [dvo_app, ordH_incF']; split_ifs <;> simp
  let f : Fld L →+ (ramS k L → ℤ) := AddMonoidHom.mk' (fun y w => F.dvo y w) fun x y => by
    ext; simp
  let U : AddSubgroup (ramS k L → ℤ) := AddSubgroup.pi Set.univ fun w =>
    AddSubgroup.zmultiples (ram H w.1 : ℤ)
  have hU : ∀ c, c ∈ U ↔ ∀ w : ramS k L, (ram H w.1 : ℤ) ∣ c w := fun c =>
    ⟨fun h w => Int.mem_zmultiples_iff.1 (h w trivial), fun h w _ => Int.mem_zmultiples_iff.2 (h w)⟩
  have t1 : IdxLe (((F.offF H).map (extD H)).comap F.dvo) (F.ambY K σ)
      (p ^ (ramS k L).card) := by
    rw [← Fintype.card_coe]
    refine idx_of_exp f U S.pos.ne' (fun y hy => (hU _).2 fun w => ?_) fun y hy hf => ?_
    · change _ ∣ (p • F.dvo y) w
      rw [← hcn y hy]; exact hdvd _ (hfix y hy) w
    · obtain ⟨c, hc⟩ := mem_extD H (F.finite_dvo y) (dvo_inv S hy.1 hy.2) fun w => by
        by_cases hw : w ∈ ramS k L
        · exact (hU _).1 hf ⟨w, hw⟩
        · rw [ram_eq_one H (mt (mem_ramS w).2 hw)]; exact one_dvd _
      refine ⟨c, (Finsupp.mem_supported' ℤ c).2 fun v hv => ?_, hc⟩
      obtain ⟨w, hw, rfl⟩ := not_not.1 hv
      have := congrFun hc w
      rw [extD_app, dvo_app, if_pos hw] at this
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (ram_pos H w).ne')
  refine (((F.idx_off H).comap F.dvo).trans t1).up_inf ?_
  rintro y ⟨⟨z, hz, e⟩, hy⟩
  refine mem_sup.2 ⟨y - z, ⟨?_, (a.fix K).sub_mem hy.1 (a.fix_anti S.le hz)⟩, z, hz, sub_add_cancel _ _⟩
  change F.dvo (y - z) = 0
  rw [map_sub, e, sub_self]

end Fam

end

end OrbitGeom.Tor
