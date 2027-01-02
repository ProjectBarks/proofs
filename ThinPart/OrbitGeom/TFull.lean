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

public import ThinPart.OrbitGeom.TCoh
public import ThinPart.OrbitGeom.TPerm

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

/-- A subgroup of the class group of `L^H` containing the classes of almost all primes of `L^H`
below completely split primes of `L` of absolute degree one has index at most `[L : k]`. -/
theorem index_le_of_free (H : Subgroup (L ≃ₐ[k] L)) (N : AddSubgroup (Cl (FF H)))
    {B : Set (Pr k)} (hB : B.Finite)
    (h : ∀ w : Pr L, Free' k w → (Ideal.absNorm (w.under (𝓞 k)).asIdeal).Prime →
      w.under (𝓞 k) ∉ B → Additive.ofMul (und H w).classGroupMk ∈ N) :
    N.index ≤ Fintype.card (L ≃ₐ[k] L) := by
  let S := (frobeniusPrimeSet k L 1 ∩ (TauCeti.higherDegreePrimes k)ᶜ) \ B
  have h1 : NumberField.Set.HasDirichletDensity S (1 / finrank k L) :=
    (TauCeti.hasDirichletDensity_inter_compl_higherDegreePrimes_iff.2
      (hasDirichletDensity_frobeniusPrimeSet_one k L)).of_finite_symmDiff (hB.subset fun v hv => by
      rw [Set.mem_symmDiff] at hv
      rcases hv with hv | hv
      · exact absurd hv.1.1 hv.2
      · exact not_not.1 ((not_and_or.1 hv.2).resolve_left (not_not.2 hv.1)))
  let u : Pr k → Pr L := Function.surjInv (HeightOneSpectrum.under_surjective (𝓞 k) (B := 𝓞 L))
  have hu : ∀ v, (u v).under (𝓞 k) = v := Function.surjInv_eq _
  have hu' : ∀ v, (und H (u v)).under (𝓞 k) = v := fun v => by
    rw [HeightOneSpectrum.under_under, hu]
  let T := (fun v => und H (u v)) '' S
  have h2 : NumberField.Set.HasDirichletDensity T (1 / finrank k L) := by
    refine (NumberField.Set.hasDirichletDensity_iff_of_card_fiber (S := S) (c := 1)
      (π := HeightOneSpectrum.under (𝓞 k)) ?_ ?_ one_ne_zero ?_).2 (by simpa using h1)
    · rintro _ ⟨v, hv, rfl⟩; rwa [hu']
    · rintro _ ⟨v, hv, rfl⟩
      refine HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one ?_
      have := inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one (L := L) (hu v ▸ hv.1.1) (u v).asIdeal
      rw [Ideal.inertiaDeg_tower (R := 𝓞 k) (und H (u v)).asIdeal (u v).asIdeal] at this
      exact Nat.eq_one_of_mul_eq_one_right this
    · intro v hv
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨?_⟩, ⟨⟨_, hu' v, v, hv, rfl⟩⟩⟩
      rintro ⟨_, e1, v1, -, rfl⟩ ⟨_, e2, v2, -, rfl⟩
      obtain rfl := (hu' v1).symm.trans (e1.trans (e2.symm.trans (hu' v2)))
      rfl
  have h3 := h2.mono (T := {v | v.classGroupMk ∈ AddSubgroup.toSubgroup' N}) (by
    rintro _ ⟨v, hv, rfl⟩
    have e := hu v
    exact h (u v) ((free'_iff_mem _).2 (by rw [e]; exact hv.1.1))
      (by rw [e]; exact not_not.1 (mt TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.2 hv.1.2))
      (by rw [e]; exact hv.2))
    (dens_sub (AddSubgroup.toSubgroup' N))
  have p1 : (0 : ℝ) < finrank k L := by exact_mod_cast finrank_pos
  have p2 : (0 : ℝ) < (AddSubgroup.toSubgroup' N).index := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  exact_mod_cast (one_div_le_one_div p1 p2).1 h3

theorem prime_absNorm_of_free {w : Pr L} (hw : Free' k w)
    (h : (Ideal.absNorm (w.under (𝓞 k)).asIdeal).Prime) : (Ideal.absNorm w.asIdeal).Prime := by
  rwa [HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one
    (inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one (L := L) ((free'_iff_mem w).1 hw) w.asIdeal)]

/-- **Choice of the family.** -/
theorem exists_full_fam {B : Set (Pr L)} (hB : B.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (F : Fam k L ι), F.Full ∧
      ∀ q, F.pr q ∉ B ∧ (Ideal.absNorm (F.pr q).asIdeal).Prime := by
  let B' : Set (Pr k) := HeightOneSpectrum.under (𝓞 k) '' B
  let ok : Pr L → Prop := fun w => Free' k w ∧ (Ideal.absNorm (w.under (𝓞 k)).asIdeal).Prime ∧
    w.under (𝓞 k) ∉ B'
  let Q := Σ H : Subgroup (L ≃ₐ[k] L), ClassGroup (𝓞 (FF H))
  let P : Q → Pr L → Prop := fun q w => ok w ∧ (und q.1 w).classGroupMk = q.2
  let W : Set (Pr L) := Set.range fun q : {q : Q // ∃ w, P q w} => q.2.choose
  have okW : ∀ w ∈ W, ok w := by rintro _ ⟨q, rfl⟩; exact q.2.choose_spec.1
  obtain ⟨ι, _, F, h1, h2⟩ := exists_fam (k := k) W (Set.finite_range _) fun w hw => (okW w hw).1
  refine ⟨ι, _, F, fun H => index_le_of_free H _ (B := B') (hB.image _) fun w hw hp hwB => ?_,
    fun q => ⟨fun hq => (okW _ (h1 q.1)).2.2 ⟨_, hq, undk_psm _ _⟩,
      prime_absNorm_of_free (F.free_pr q) (by rw [Fam.pr, undk_psm]; exact (okW _ (h1 q.1)).2.1)⟩⟩
  have h : ∃ w', P ⟨H, (und H w).classGroupMk⟩ w' := ⟨w, ⟨hw, hp, hwB⟩, rfl⟩
  obtain ⟨i, g, e⟩ := h2 _ ⟨⟨_, h⟩, rfl⟩
  have := F.mem_N H ⟨_, ⟨(i, g), e⟩, rfl⟩
  rwa [show (und H h.choose).classGroupMk = _ from h.choose_spec.2] at this

namespace Fam
variable {ι : Type} [Fintype ι] (F : Fam k L ι) (hF : F.Full)

theorem h_perm (H : Subgroup (L ≃ₐ[k] L)) :
    (F.dev hF).emb.h (perm H) = (F.SU.map F.dv).relIndex ((fact _ ι).fix H) := by
  rw [Emb.h_perm, ← inf_relIndex_right (F.SU.map F.dv)]
  congr 1; ext d
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, fun g hg => congrArg Subtype.val (hx g hg)⟩,
    fun ⟨h1, h2⟩ => ⟨⟨d, h1⟩, fun g hg => Subtype.ext (h2 g hg), rfl⟩⟩

/-- **Comparison of class numbers.** -/
theorem h_perm_cmp (H : Subgroup (L ≃ₐ[k] L)) :
    (F.dev hF).emb.h (perm H) ≤ classNumber (FF H) ∧
      classNumber (FF H) ≤ (F.dev hF).emb.h (perm H) *
        (Fintype.card (L ≃ₐ[k] L) * (F.dev hF).Bd ^ Fintype.card (L ≃ₐ[k] L)) := by
  have e := relIndex_inf_mul_relIndex (F.P H) (F.SU.map F.dv) ((fact _ ι).fix H)
  have le : F.P H ≤ F.SU.map F.dv := le_trans ((F.dev hF).P_le H) inf_le_left
  rw [inf_eq_left.2 le, idx_P] at e
  rw [h_perm, classNumber, ← Nat.card_eq_fintype_card,
    show Nat.card (ClassGroup (𝓞 (FF H))) = Nat.card (F.N H) * (F.N H).index from
      (F.N H).card_mul_index.symm, ← e]
  have b := ((F.dev hF).bound_all H).up ((F.dev hF).nrm_le H)
  refine ⟨(Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero b.1)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero index_ne_zero_of_finite)), ?_⟩
  rw [mul_comm _ ((F.SU.map F.dv).relIndex _), mul_assoc, mul_comm (Fintype.card _)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul b.2 (hF H))

end Fam

end

end OrbitGeom.Tor
