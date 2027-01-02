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

public import ThinPart.OrbitGeom.TAmb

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

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

variable (k L) in
/-- The size controlling the cohomology bounds. -/
def gmb : ℕ := Fintype.card (L ≃ₐ[k] L) ^ (finrank ℚ L + (ramS k L).card + 1)

theorem gmb_pos : 0 < gmb k L := pow_pos Fintype.card_pos _

namespace Fam
variable {ι : Type} [Fintype ι] {F : Fam k L ι}

/-- **Ambiguous classes.** -/
theorem amb {K H : Subgroup (L ≃ₐ[k] L)} {σ : L ≃ₐ[k] L} {p : ℕ} (S : Step K H σ p) :
    IdxLe ((fact _ ι).fix H ⊔ F.P K) ((fact _ ι).fix K ⊓ (F.P K).comap (dif ((fact _ ι).op σ)))
      ((F.N H).index * p ^ (ramS k L).card * p ^ finrank ℚ L) := by
  set a := gact k L
  set b := fact (L ≃ₐ[k] L) ι
  let n := cn (a.op σ) p
  let U := ofU.range ⊓ a.fix K
  have hU : IdxLe (U.map n) (ofU.range ⊓ a.fix H) (p ^ finrank ℚ L) :=
    idx_units inf_le_left S.pos.ne' fun u hu => ⟨u, ⟨hu.1, a.fix_anti S.le hu.2⟩,
      cn_of_fix p (hu.2 σ S.mem)⟩
  let f₁ := AddMonoidHom.fst (ι → (L ≃ₐ[k] L) → ℤ) (Fld L)
  let f₂ := AddMonoidHom.snd (ι → (L ≃ₐ[k] L) → ℤ) (Fld L)
  let R := (b.fix K).comap f₁ ⊓ (F.SUH K).comap f₂ ⊓
    ((dif (b.op σ)).comp f₁).eqLocus (F.dv.comp f₂)
  have hR : ∀ z ∈ R, z.1 ∈ b.fix K ∧ z.2 ∈ F.SUH K ∧ b σ z.1 - z.1 = F.dv z.2 :=
    fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩
  let A := (F.ambY K σ).map (dif (a.op σ)) ⊔ U
  have t1 : IdxLe (A.comap f₂) R (p ^ finrank ℚ L) := by
    refine IdxLe.of_map (n.comp f₂) hU (fun z hz => ?_) fun z hz ⟨v, hv, ev⟩ => ?_
    · obtain ⟨h1, h2, h3⟩ := hR z hz
      have hc : n z.2 ∈ F.SUH K := cn_mem (A := F.SUH K)
        (fun y hy => ⟨F.stable_SU σ y hy.1, S.stab a hy.2⟩) p h2
      refine ⟨F.mem_ofU_of_dv hc.1 ?_, ?_⟩
      · change F.dv (cn (a.op σ) p z.2) = 0
        rw [dv_cn, ← h3, map_sub, ← Act.op_app, cn_s _ (S.per b h1), sub_self]
      · change n z.2 ∈ a.fix H
        rw [S.fix_eq]; exact ⟨hc.2, mem_fx.2 (s_cn _ (S.per a h2.2))⟩
    · obtain ⟨y, hy, ey⟩ := S.h90 ((a.fix K).sub_mem (hR z hz).2.1.2 hv.2) (by
        rw [map_sub, ev]; exact sub_self _)
      exact mem_sup.2 ⟨_, ⟨y, ⟨hy, show dif (a.op σ) y ∈ F.SU by
        rw [dif_app, Act.op_app, ey]; exact F.SU.sub_mem (hR z hz).2.1.1 (F.ofU_le_SU hv.1)⟩, ey⟩, v, hv, sub_add_cancel _ _⟩
  let A' := (F.SUH K).map (dif (a.op σ)) ⊔ U
  have t2 : IdxLe A' A ((F.N H).index * p ^ (ramS k L).card) := by
    unfold IdxLe; rw [idx_sup_of_le' le_sup_right]
    refine IdxLe.of_surj _ (idx_ambY S) (fun _ ⟨y, hy, e⟩ => ⟨y, hy, by rw [e, sub_self]; simp⟩)
      fun y _ h => mem_sup_left ?_
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := mem_sup.1 h
    refine ⟨y₁, h₁, ?_⟩
    rw [map_add, show dif (a.op σ) y₂ = 0 from sub_eq_zero.2 (h₂ σ S.mem), add_zero]
  refine IdxLe.of_surj f₁ ((t2.comap f₂).trans t1) ?_ fun z hz h => ?_
  · rintro d ⟨h1, x, hx, ex⟩
    exact ⟨(d, x), ⟨⟨h1, hx⟩, ex.symm⟩, by rw [show f₁ (d, x) = d from rfl, sub_self]; simp⟩
  · obtain ⟨h1, -, h3⟩ := hR z hz
    obtain ⟨_, ⟨y, hy, rfl⟩, v, hv, e⟩ := mem_sup.1 h
    change dif (a.op σ) y + v = z.2 at e
    rw [← e, map_add, F.dv_of_ofU hv.1, add_zero, dif_app, map_sub, Act.op_app, F.dv_hom] at h3
    refine mem_sup.2 ⟨z.1 - F.dv y, ?_, _, ⟨y, hy, rfl⟩, sub_add_cancel _ _⟩
    rw [S.fix_eq]
    refine ⟨(b.fix K).sub_mem h1 (F.dv_fix hy.2), mem_fx.2 ?_⟩
    rw [Act.op_app, map_sub, ← sub_eq_zero, sub_sub_sub_comm, h3, sub_self]

theorem finrank_FF (H : Subgroup (L ≃ₐ[k] L)) : finrank (FF H) L = Nat.card H :=
  finrank_fixedField_eq_card H

/-- The family represents enough classes in every fixed field. -/
def Full (F : Fam k L ι) : Prop := ∀ H, (F.N H).index ≤ Fintype.card (L ≃ₐ[k] L)

theorem card_le_gal (H : Subgroup (L ≃ₐ[k] L)) : Nat.card H ≤ Fintype.card (L ≃ₐ[k] L) :=
  Nat.card_eq_fintype_card (α := L ≃ₐ[k] L) ▸ Subgroup.card_le_card_group H

/-- The dévissage data of the family. -/
def dev (F : Fam k L ι) (hF : F.Full) : Dev (L ≃ₐ[k] L) ι where
  B := F.SU.map F.dv
  P := F.P
  γ := gmb k L
  γ_pos := gmb_pos
  stab := by rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, F.stable_SU g x hx, F.dv_hom g x⟩
  fin := F.index_ne_zero
  P_le H := by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.1, rfl⟩, F.dv_fix hx.2⟩
  P_bot := map_mono fun x hx => ⟨hx, by rw [Dev.fix_bot]; trivial⟩
  nrm_le K := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨(gact k L).nrm K x, ⟨?_, (gact k L).nrm_mem K x⟩, by
      simp only [Act.nrm_app, map_sum, F.dv_hom _]⟩
    rw [Act.nrm_app]; exact sum_mem fun g _ => F.stable_SU g x hx
  P_stab K H σ p S := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ⟨F.stable_SU σ x hx.1, S.stab _ hx.2⟩, F.dv_hom σ x⟩
  amb K H σ p S _ := (amb S).mono (by
    have hp : p ≤ Fintype.card (L ≃ₐ[k] L) :=
      (Nat.le_of_dvd Nat.card_pos ⟨_, S.card⟩).trans (card_le_gal H)
    rw [gmb, pow_succ', pow_add, mul_comm (_ ^ finrank ℚ L), ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hF H)
      (Nat.pow_le_pow_left hp _)) (Nat.pow_le_pow_left hp _))
  gen K H σ p S _ := .of_le (fun d hd => by
    rw [S.fix_eq] at hd
    obtain ⟨θ, h1, h2⟩ := S.exists_avg (ι := ι)
    obtain ⟨y, hy, e⟩ := (cyc_of_avg (C := (fact _ ι).fix K) le_rfl (by simp) (fun x => S.stab _)
      (fun x => S.stab _) (fun x => S.per _) h1 h2).h0
      d hd.1 (mem_fx.1 hd.2)
    exact mem_sup_left ⟨y, hy, e⟩) gmb_pos

end Fam

end

end OrbitGeom.Tor
