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

public import QuaternionKernel.Clean.Glue
public import QuaternionKernel.Contracts

/-!
# Proposition 10
-/

@[expose] public section

namespace QuaternionKernel.Clean

open Finset Real Filter
open scoped Finset
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

open NumberField Ideal IsDedekindDomain
set_option linter.unusedSectionVars false

variable {Z : Setup} {B : Fixed Z} {Qv : Finset (Place Z.k)} {M : Ideal (𝓞 Z.k)}

lemma dvd_mod (hM : B.GoodModulus Qv M) (D : B.Det Qv) (v : Place Z.k) :
    v.asIdeal ∣ M ↔ v ∈ D.excl := by rw [dvd_iff_le, hM.2.1, D.mem_excl]

lemma primeTo_iff (hM : B.GoodModulus Qv M) (D : B.Det Qv) {n : Ideal (𝓞 Z.k)} :
    PrimeTo D.excl n ↔ n ≠ 0 ∧ Disj n M := and_congr_right fun _ => (disj_iff_not_le (dvd_mod hM D)).symm

/-- The detector of an admissible set, on the ideals prime to `M`. -/
def detector (hM : B.GoodModulus Qv M) (D : B.Det Qv) : Detector M where
  G := D.D.G
  det := D.D.det
  mul _ _ ha hb h h' := D.D.det_mul _ _ ((primeTo_iff hM D).2 ⟨ha, h⟩)
    ((primeTo_iff hM D).2 ⟨hb, h'⟩)
  two := D.D.two

section
variable {A c z : 𝓞 Z.k}

lemma h_ne (hs : B.Shaped A c z) : famH A c z ≠ 0 := fun e =>
  hs.2.2.1 (span_singleton_eq_bot.2 e)

lemma cls_F (hs : B.Shaped A c z) : B.cls (radF A c z) = B.cls z * B.cls (famH A c z) :=
  outIdl_mul _ hs.1 (h_ne hs)

lemma notMem_Qv (hsp : FamSplits Qv A c z) {v : Place Z.k} (hv : v ∈ Qv) :
    z ∉ v.asIdeal ∧ famH A c z ∉ v.asIdeal :=
  have h := notMem_of_unitSq (hsp v hv).2
  ⟨fun h' => h (mul_mem_right _ _ h'), fun h' => h (mul_mem_left _ _ h')⟩

lemma cls_z_ne (hs : B.Shaped A c z) : B.cls z ≠ 0 :=
  right_ne_zero_of_mul (hs.2.1 ▸ fun e => hs.1 (span_singleton_eq_bot.1 e) :
    prodV B.q₀ * B.cls z ≠ 0)

lemma part_z (hM : B.GoodModulus Qv M) (hs : B.Shaped A c z) (hsp : FamSplits Qv A c z) :
    Inst.IsPart M (B.cls z) z := by
  have hr : ∀ q, Prime q → q ∣ prodV B.q₀ → q ∣ M := forall_prime fun v hv =>
    dvd_iff_le.2 ((hM.2.1 v).2 (Or.inl (B.q₀_sub v (dvd_prodV hv)).1))
  refine isPart_of hs.1 hs.2.1 hr ((disj_iff (T := fun v => v ∈ B.T₀ ∨ v ∈ Qv)
    fun v => dvd_iff_le.trans (hM.2.1 v)).2 fun v hv hd => ?_)
  rcases hv with hv | hv
  · obtain ⟨r, hr, hvr⟩ := v.prime.exists_mem_multiset_dvd hd
    obtain ⟨hr1, hr2⟩ := Multiset.mem_filter.1 hr
    have := UniqueFactorizationMonoid.prime_of_normalized_factor r hr1
    rw [← associated_iff_eq.1 (v.prime.associated_of_dvd this hvr)] at hr2
    exact hr2 (mem_image_of_mem _ hv)
  · exact (notMem_Qv hsp hv).1 (dvd_span.1 (hs.2.1 ▸ dvd_mul_of_dvd_right hd _))

lemma part_h (hM : B.GoodModulus Qv M) (hs : B.Shaped A c z) (hsp : FamSplits Qv A c z) :
    Inst.IsPart M (B.cls (famH A c z)) (famH A c z) := by
  rw [Fixed.cls, outIdl_eq hs.2.2]
  refine isPart_self (h_ne hs) ((disj_iff_not_le fun v => dvd_iff_le.trans (hM.2.1 v)).2
    fun v hv => ?_)
  rcases hv with hv | hv
  · exact hs.2.2.2 v hv
  · exact fun h => (notMem_Qv hsp hv).2 (dvd_span.1 (dvd_iff_le.2 h))

lemma inD₀_F (hs : B.Shaped A c z) (hsp : FamSplits Qv A c z) :
    B.InD₀ Qv (B.cls (radF A c z)) := by
  have hF : radF A c z ≠ 0 := mul_ne_zero hs.1 (h_ne hs)
  refine ⟨radF A c z, by exact_mod_cast hF, fun v hv => ⟨1, one_ne_zero, by
    simpa using (hsp v hv).2⟩, fun q hq => ?_⟩
  have e : span {radF A c z} = prodV B.q₀ * B.cls (radF A c z) := by
    rw [cls_F hs, ← mul_assoc, ← hs.2.1, Fixed.cls, outIdl_eq hs.2.2,
      span_singleton_mul_span_singleton]; rfl
  have hne : B.cls (radF A c z) ≠ 0 := by
    rw [cls_F hs, show B.cls (famH A c z) = _ from outIdl_eq hs.2.2]
    exact mul_ne_zero (cls_z_ne hs) hs.2.2.1
  rw [ordv_eq_expo q hF, e, expo_mul q (fun h => hq (B.q₀_sub q h).1) hne, sub_self]
  exact Even.zero

end

/-- **Proposition 10.** -/
theorem clean : QuaternionKernel.Contract.Clean := by
  intro Z _ hS hB hI B hApi
  obtain ⟨κ, hκ1, hκ⟩ := hS
  obtain ⟨cm, hcm, hm⟩ := hB.prod_ge
  obtain ⟨C, κ', hC, ha, hb, hc⟩ := hI
  obtain ⟨θ, c₉, η, hθ, hc₉, hη, H⟩ := clean_ideals (boxRegions Z.k) hκ1 hκ
    ⟨hcm, fun y y' hy hyy => hm y y' hy hyy 2 le_rfl⟩ hC ha hb
  obtain ⟨m, hmr, hmθ⟩ := exists_m (2 ^ B.r) B.r hθ
  refine ⟨m, hmr, c₉, η, 2 * Module.finrank ℚ Z.k, hc₉, hη, fun Qv hQ M hM => ?_⟩
  obtain ⟨D⟩ := hApi.2 m Qv hQ
  obtain ⟨E, hE, hc⟩ := hc D.excl D.D
  have hcard : 1 / (Fintype.card D.D.G : ℝ) ≤ θ := hmθ _ (by exact_mod_cast Fintype.card_pos)
    (by rw [← hQ.1]; exact_mod_cast D.card)
  obtain ⟨X₀, hX₀⟩ := H M (detector hM D) _ E (by positivity) hcard hE
    fun v w Y hv hvw hwY x F hF => hc v w Y hv hvw hwY x F fun n hn =>
      ⟨(hF n hn).1, (primeTo_iff hM D).2 ⟨(hF n hn).1.1, (hF n hn).2.1⟩, (hF n hn).2.2⟩
  refine ⟨X₀, fun A c z₀ Bx hX hP hΞ => ?_⟩
  have pz := fun z hz => part_z hM (hΞ z hz).1 (hΞ z hz).2.1
  have ph := fun z hz => part_h hM (hΞ z hz).1 (hΞ z hz).2.1
  obtain ⟨U, hU, hcard, hgood⟩ := hX₀ B.cls A c z₀ Bx hX
    { M_ne := hM.1
      small := forall_prime fun v h5 =>
        dvd_iff_le.2 ((hM.2.1 v).2 (Or.inl (B.small v (six_mem v.prime h5))))
      supp := suppM_of fun v hv => dvd_iff_le.2 ((hM.2.1 v).2 (Or.inl (B.S_sub (hP.1.2 v hv))))
      part_z := pz
      part_h := ph
      z_le := fun z hz => (hΞ z hz).2.2.2.1
      h_le := fun z hz => (hΞ z hz).2.2.2.2.2
      det_h := fun z hz => D.det_cof A c z hP (hΞ z hz).1 fun v hv => ((hΞ z hz).2.1 v hv).1
      det_F := fun z hz => by
        obtain ⟨hs, hsp, -⟩ := hΞ z hz
        change D.D.det (B.cls z * B.cls (famH A c z)) = 0
        rw [D.det_zero _ ((primeTo_iff hM D).2 ⟨mul_ne_zero (pz z hz).1 (ph z hz).1,
          (pz z hz).2.1.mul (ph z hz).2.1⟩), ← cls_F hs]
        exact inD₀_F hs hsp }
  refine ⟨U, hU, hcard, fun z hz => ?_⟩
  obtain ⟨hsq, hcl⟩ := hgood z hz
  have hs := (hΞ z (hU hz)).1
  change Squarefree (B.cls z * B.cls (famH A c z)) at hsq
  change CleanIdl D.D.det (B.cls z) (B.cls (famH A c z)) at hcl
  rw [← cls_F hs] at hsq
  refine ⟨hsq, fun e he h0 => ?_⟩
  have e0 : B.cls (z * famH A c z) = _ := cls_F hs
  rw [e0] at he ⊢
  have hne := mul_ne_zero (pz z (hU hz)).1 (ph z (hU hz)).1
  exact hcl e he ((D.det_zero e ((primeTo_iff hM D).2 ⟨ne_zero_of_dvd_ne_zero hne he,
    ((pz z (hU hz)).2.1.mul (ph z (hU hz)).2.1).left he⟩)).2 h0)

end

end QuaternionKernel.Clean
