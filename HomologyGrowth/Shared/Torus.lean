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

public import HomologyGrowth.Shared.Defs
public import HomologyGrowth.Shared.Lat
public import HomologyGrowth.FormTheory.Space
public import HomologyGrowth.ReductionTheory.NormOne
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
public import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal

@[expose] public section

/-!
# The central torus of Theorem A
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NumberField IsDedekindDomain HomologyGrowth Module
open scoped TensorProduct Matrix AdicCompletionExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Shared

theorem nontrivial_of_equiv_pi {A ι : Type} {B : ι → Type} [Ring A] [∀ i, Field (B i)]
    (e : A ≃+* ∀ i, B i) (h : ∃ x : A, x ≠ 0 ∧ ¬ IsUnit x) : ∃ i j : ι, i ≠ j := by
  obtain ⟨x, hx0, hx⟩ := h
  by_contra hc
  push Not at hc
  have : Subsingleton ι := ⟨hc⟩
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra hi
    rw [not_nonempty_iff] at hi
    exact hx0 (e.injective (Subsingleton.elim _ _))
  have : Unique ι := uniqueOfSubsingleton i
  let e' := e.trans (RingEquiv.piUnique B)
  exact hx (by simpa using (IsUnit.mk0 (e' x) (by simpa using hx0)).map e'.symm)

section Quad

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem exists_gal (hE : finrank F E = 2) :
    ∃ τ : E ≃ₐ[F] E, τ ≠ 1 ∧ (∀ ρ : E ≃ₐ[F] E, ρ = 1 ∨ ρ = τ) ∧ ∀ x, τ (τ x) = x := by
  have : Algebra.IsQuadraticExtension F E := ⟨hE⟩
  obtain ⟨τ, hτ, hu⟩ := (Nat.card_eq_two_iff' (1 : E ≃ₐ[F] E)).1
    ((IsGalois.card_aut_eq_finrank F E).trans hE)
  have hall : ∀ ρ : E ≃ₐ[F] E, ρ = 1 ∨ ρ = τ := fun ρ ↦ or_iff_not_imp_left.2 (hu ρ)
  refine ⟨τ, hτ, hall, fun x ↦ ?_⟩
  have : τ * τ = 1 := (hall _).resolve_right fun h ↦ hτ (mul_eq_left.1 h)
  exact congrArg (fun ρ : E ≃ₐ[F] E ↦ ρ x) this

variable (hE : finrank F E = 2) {τ : E ≃ₐ[F] E} (hτ : τ ≠ 1)
  (hall : ∀ ρ : E ≃ₐ[F] E, ρ = 1 ∨ ρ = τ) (hinv : ∀ x, τ (τ x) = x)
include hE hall

theorem exists_fixed {x : E} (hx : τ x = x) : ∃ c : F, algebraMap F E c = x := by
  have : Algebra.IsQuadraticExtension F E := ⟨hE⟩
  refine (IsGalois.mem_range_algebraMap_iff_fixed x).2 fun ρ ↦ ?_
  rcases hall ρ with rfl | rfl
  exacts [rfl, hx]

include hinv in
theorem exists_norm (a : 𝓞 E) : ∃ c : 𝓞 F, algebraMap F E (oi c) = oi a * τ (oi a) := by
  obtain ⟨c, hc⟩ := exists_fixed hE hall (x := oi a * τ (oi a)) (by rw [map_mul, hinv, mul_comm])
  have : IsIntegral ℤ c := (isIntegral_algebraMap_iff (B := E)).1
    (hc ▸ (isIntegral_oi a).mul ((isIntegral_oi a).map τ.toAlgHom))
  exact ⟨⟨c, this⟩, hc⟩

include hinv in
/-- A norm-one `S`-unit of infinite order, with a denominator supported in `S`. -/
theorem exists_sUnit (S : Finset (FinPlace F))
    (hS : ∃ v : Place F, InS S v ∧ Splits E v) :
    ∃ (z : E) (s : 𝓞 F), SuppIn S s ∧ z * τ z = 1 ∧ ¬ IsOfFinOrder z ∧
      InLoc (algebraMap F E (oi s)) z ∧ InLoc (algebraMap F E (oi s)) (τ z) := by
  obtain ⟨v | v, hv, hsp⟩ := hS
  · have : Algebra.IsQuadraticExtension F E := ⟨hE⟩
    obtain ⟨w, w', hne⟩ := nontrivial_of_equiv_pi
      (TauCeti.GlobalNumberFields.infiniteSemilocalEquiv E v).toRingEquiv hsp
    have := w.2; have := w'.2
    obtain ⟨ρ, hρ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := F) (w := w.1) (w' := w'.1)
      ((InfinitePlace.LiesOver.comap_eq w.1 v).trans (InfinitePlace.LiesOver.comap_eq w'.1 v).symm)
    rcases hall ρ with rfl | rfl
    · exact absurd (Subtype.ext (by rw [← hρ, one_smul])) hne
    have hmv : w.1.comap ((ρ.toRingEquiv : E ≃+* E) : E →+* E) ≠ w.1 := by
      intro h
      apply hne; apply Subtype.ext
      rw [← hρ]; ext x
      have : ρ.symm x = ρ x := (AlgEquiv.symm_apply_eq ρ).2 (hinv x).symm
      change w.1 x = w.1 (ρ.symm x)
      rw [this]; exact (congrArg (fun u : InfinitePlace E ↦ u x) h).symm
    obtain ⟨z, hz, hval, hfin⟩ :=
      ReductionTheory.exists_normOne_unit_of_infinitePlace ρ.toRingEquiv hinv w.1 hmv
    have hz' : z * ρ z = 1 := hz
    have hint : ∀ y : E, (∀ w : HeightOneSpectrum (𝓞 E), w.valuation E y = 1) →
        IsIntegral ℤ y := fun y hy ↦ by
      obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E y
        fun w ↦ (hy w).le
      exact a.2
    refine ⟨z, 1, suppIn_one, hz, hfin, .of_int (hint z hval), .of_int (hint _ fun w ↦ ?_)⟩
    have := hval w
    rw [eq_inv_of_mul_eq_one_right hz', map_inv₀, this, inv_one]
  · obtain ⟨w, w', hne⟩ := nontrivial_of_equiv_pi
      (v.adicCompletionSemilocalEquiv F (𝓞 E) E).toRingEquiv hsp
    obtain ⟨a, ha0, ha⟩ := ReductionTheory.exists_mem_unique_prime w.1
    obtain ⟨s, hs⟩ := exists_norm hE hall hinv a
    let b : 𝓞 E := RingOfIntegers.mapRingEquiv τ.toRingEquiv a
    have hb : oi b = τ (oi a) := rfl
    have hsab : algebraMap (𝓞 F) (𝓞 E) s = a * b := RingOfIntegers.ext hs
    have hmem : ∀ u : HeightOneSpectrum (𝓞 E),
        algebraMap (𝓞 F) (𝓞 E) s ∈ u.asIdeal ↔ a ∈ u.asIdeal ∨ b ∈ u.asIdeal := fun u ↦ by
      rw [hsab]; exact u.isPrime.mul_mem_iff_mem_or_mem
    have hover : ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal →
        (s ∈ v.asIdeal ↔ algebraMap (𝓞 F) (𝓞 E) s ∈ u.asIdeal) := fun u hu ↦ by
      rw [hu.over]; rfl
    have hsv : s ∈ v.asIdeal := (hover w.1 w.2).2 ((hmem _).2 (.inl ((ha _).2 rfl)))
    have hwne : w'.1 ≠ w.1 := fun h ↦ hne (Subtype.ext h.symm)
    have hbw' : b ∈ w'.1.asIdeal :=
      ((hmem _).1 ((hover _ w'.2).1 hsv)).resolve_left fun h ↦ hwne ((ha _).1 h)
    have hbw : b ∉ w.1.asIdeal := by
      intro h
      have h1 : w.1 = ReductionTheory.comapPrime τ.toRingEquiv w.1 := ((ha _).1 h).symm
      have h2 : ReductionTheory.comapPrime τ.toRingEquiv w'.1 = w.1 := (ha _).1 hbw'
      apply hwne
      rw [← ReductionTheory.comapPrime_comapPrime τ.toRingEquiv hinv w'.1, h2, ← h1]
    have ha0' : oi a ≠ 0 := by simpa using ha0
    have hb0' : τ (oi a) ≠ 0 := (map_ne_zero τ).2 ha0'
    have hsupp : SuppIn S s := by
      refine ⟨fun h ↦ mul_ne_zero ha0' hb0' (by rw [← hs, h]; simp), fun u hu ↦ ?_⟩
      have : u = v := by
        have key : ∀ u' : HeightOneSpectrum (𝓞 E), u'.asIdeal.LiesOver u.asIdeal →
            algebraMap (𝓞 F) (𝓞 E) s ∈ u'.asIdeal := fun u' h ↦ by rw [h.over] at hu; exact hu
        have := u.isMaximal
        obtain ⟨⟨P, hP, hPl⟩⟩ := u.asIdeal.nonempty_primesOver (S := 𝓞 E)
        let u' : HeightOneSpectrum (𝓞 E) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot P⟩
        have hP' : u'.asIdeal.LiesOver v.asIdeal := by
          rcases (hmem u').1 (key u' hPl) with h | h
          · rw [(ha _).1 h]; exact w.2
          · have : u' = w'.1 := by
              have h2 : ReductionTheory.comapPrime τ.toRingEquiv w'.1 = w.1 := (ha _).1 hbw'
              have h3 : ReductionTheory.comapPrime τ.toRingEquiv u' = w.1 := (ha _).1 h
              rw [← ReductionTheory.comapPrime_comapPrime τ.toRingEquiv hinv u', h3, ← h2,
                ReductionTheory.comapPrime_comapPrime τ.toRingEquiv hinv]
            rw [this]; exact w'.2
        exact HeightOneSpectrum.ext (hPl.over.trans hP'.over.symm)
      exact this ▸ hv
    refine ⟨oi a / τ (oi a), s, hsupp, ReductionTheory.div_conj_mul_conj τ.toRingEquiv hinv ha0', ?_,
      ⟨1, ?_⟩, ⟨1, ?_⟩⟩
    · refine ReductionTheory.not_isOfFinOrder_of_map (w.1.valuation E) fun n hn ↦ ?_
      rw [map_div₀, ← hb, ReductionTheory.valuation_eq_one_of_notMem hbw, div_one]
      exact (pow_lt_one₀ zero_le (ReductionTheory.valuation_lt_one_of_mem ((ha _).2 rfl)) hn.ne').ne
    · rw [hs, show (oi a * τ (oi a)) ^ 1 * (oi a / τ (oi a)) = oi a ^ 2 by field_simp]
      exact (isIntegral_oi a).pow 2
    · rw [hs, map_div₀, hinv,
        show (oi a * τ (oi a)) ^ 1 * (τ (oi a) / oi a) = τ (oi a) ^ 2 by field_simp]
      exact (isIntegral_oi b).pow 2

end Quad

/-- The involution restricts to the nontrivial automorphism of the centre. -/
theorem inv_eq_gal (X : Sp) (hmv : X.Moves) {τ : X.E ≃ₐ[X.F] X.E}
    (hall : ∀ ρ : X.E ≃ₐ[X.F] X.E, ρ = 1 ∨ ρ = τ) (e : X.E) :
    X.ι.toFun (algebraMap X.E X.D e) = algebraMap X.E X.D (τ e) := by
  have hc : ∀ e : X.E, ∃ c : X.E, X.ι.toFun (algebraMap X.E X.D e) = algebraMap X.E X.D c := by
    intro e
    refine (Algebra.IsCentral.mem_center_iff X.E).1 (Subalgebra.mem_center_iff.2 fun y ↦ ?_)
    rw [← X.ι.involutive y, ← X.ι.map_mul, ← X.ι.map_mul, Algebra.commutes]
  choose c hc using hc
  have inj := (algebraMap X.E X.D).injective
  let ρ : X.E →ₐ[X.F] X.E :=
    { toFun := c
      map_one' := inj (by rw [← hc, map_one, FormTheory.inv_one])
      map_mul' := fun x y ↦ inj (by
        rw [mul_comm x y, ← hc, map_mul, map_mul, ← hc, ← hc, X.ι.map_mul])
      map_zero' := inj (by rw [← hc, map_zero, FormTheory.inv_zero])
      map_add' := fun x y ↦ inj (by rw [← hc, map_add, map_add, ← hc, ← hc, X.ι.map_add])
      commutes' := fun x ↦ inj (by
        rw [← hc, ← IsScalarTower.algebraMap_apply, X.ι.map_algebraMap]) }
  have hρ : ∀ x, ρ x = c x := fun _ ↦ rfl
  rw [hc]
  rcases hall (AlgEquiv.ofBijective ρ (AlgHom.bijective ρ)) with h | h
  · obtain ⟨e', he'⟩ := hmv
    have : c e' = e' := congrArg (fun ρ : X.E ≃ₐ[X.F] X.E ↦ ρ e') h
    exact absurd (by rw [hc, this]) he'
  · rw [← h]; rfl

open FormTheory in
theorem torusC : TorusC := by
  rintro X ⟨hE, -, -, hmv, hε, -⟩ S hS Γ ⟨L, hLfg, hLsp, hcomm⟩ W hW hW0 hW1
  have : Eps X := ⟨.inl hε⟩
  obtain ⟨τ, hτ, hall, hinv⟩ := exists_gal hE
  obtain ⟨z, s, hs, hz, hfin, hzl, hzl'⟩ := exists_sUnit hE hall hinv S hS
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [eq_inv_of_mul_eq_one_right hz] at hzl'
  have hC := (nd_iff.1 hW).isCompl
  let y : X.Eˣ := Units.mk0 z hz0
  have hy : algebraMap X.E X.D y * X.ι.toFun (algebraMap X.E X.D y) = 1 := by
    rw [inv_eq_gal X hmv hall, ← map_mul, show (y : X.E) = z from rfl, hz, map_one]
  let g : X.Grp := ⟨ofAut (Form.torus hC y), torus_mem_G hC hy⟩
  let a := finrank X.Dᵐᵒᵖ ((fm X).perp W)
  let b := finrank X.Dᵐᵒᵖ W
  let p : X.V →ₗ[X.F] X.V := (W.projection _ hC).restrictScalars X.F
  let q : X.V →ₗ[X.F] X.V := (((fm X).perp W).projection W hC.symm).restrictScalars X.F
  have hpq : ∀ x, p x + q x = x := fun x ↦
    congrArg (fun f : EndV X.D X.m ↦ f x) (Submodule.projection_add_projection_eq_id hC)
  have hg : ∀ (k : ℕ) x, X.mv (g ^ k) x = (z ^ k) ^ a • p x + ((z ^ k) ^ b)⁻¹ • q x := by
    intro k x
    have : ((g ^ k : X.Grp) : GL (Fin X.m) X.D) = ofAut (Form.torus hC (y ^ k)) := by
      apply toAut_injective
      rw [SubgroupClass.coe_pow, map_pow, map_pow, toAut_ofAut, toAut_ofAut]
    rw [Sp.mv, this, coe_ofAut, ofEnd_mulVec]
    change ((((y ^ k) ^ a : X.Eˣ) : X.E)) • p x + (((((y ^ k) ^ b)⁻¹ : X.Eˣ)) : X.E) • q x = _
    simp [y]
  have hginv : ∀ (k : ℕ) x, X.mv (g ^ k)⁻¹ x = ((z ^ k) ^ a)⁻¹ • p x + (z ^ k) ^ b • q x := by
    intro k x
    apply (au X (g ^ k)).injective
    rw [au_apply, au_apply, mv_mv_inv, hg, map_add, map_add]
    obtain ⟨u, hu, v, hv, rfl⟩ := Form.exists_split hC x
    have pu : ∀ c : X.E, p (c • u) = c • u := fun c ↦
      Submodule.projection_apply_of_mem_left hC (W.smul_of_tower_mem c hu)
    have qu : ∀ c : X.E, q (c • u) = 0 := fun c ↦
      (Submodule.projection_apply_eq_zero_iff hC.symm).2 (W.smul_of_tower_mem c hu)
    have pv : ∀ c : X.E, p (c • v) = 0 := fun c ↦
      (Submodule.projection_apply_eq_zero_iff hC).2 (Submodule.smul_of_tower_mem _ c hv)
    have qv : ∀ c : X.E, q (c • v) = c • v := fun c ↦
      Submodule.projection_apply_of_mem_left hC.symm (Submodule.smul_of_tower_mem _ c hv)
    have pu1 : p u = u := by simpa using pu 1
    have qu1 : q u = 0 := by simpa using qu 1
    have pv1 : p v = 0 := by simpa using pv 1
    have qv1 : q v = v := by simpa using qv 1
    simp only [pu1, qu1, pv1, qv1, smul_zero, add_zero, zero_add, map_add, pu, qu, pv, qv,
      smul_smul]
    rw [mul_inv_cancel₀ (by positivity), inv_mul_cancel₀ (by positivity), one_smul, one_smul]
  obtain ⟨n1, hn1, hp⟩ := exists_nsmul_smul_map_mem (E := X.E) hLsp hLfg p
  obtain ⟨n2, hn2, hq⟩ := exists_nsmul_smul_map_mem (E := X.E) hLsp hLfg q
  have hn : n1 * n2 ≠ 0 := mul_ne_zero hn1 hn2
  have hsi : IsIntegral ℤ (algebraMap X.F X.E (oi s)) := (isIntegral_oi s).algebraMap
  obtain ⟨k, hk, hcong⟩ := exists_pow_congr_one (algebraMap (𝓞 X.F) (𝓞 X.E) s)
    (by simpa using hs.1) hzl hzl' hz0 hn
  have hcong' := congr_one_pow hsi (hzl.pow k) (by rw [← inv_pow]; exact hzl'.pow k)
    (pow_ne_zero k hz0) hcong
  have key : ∀ (c d : X.E), InLoc (algebraMap X.F X.E (oi s)) ((c - 1) / (n1 * n2 : ℕ)) →
      InLoc (algebraMap X.F X.E (oi s)) ((d - 1) / (n1 * n2 : ℕ)) →
      ∀ x ∈ L, InLS S L (c • p x + d • q x) := by
    intro c d hc hd x hx
    have h1 := inLS_smul_of_inLoc (f := p) hs hn (fun e x hx ↦ by
      rw [mul_comm, mul_smul]; exact nsmul_mem (hp e x hx) _) hc hx
    have h2 := inLS_smul_of_inLoc (f := q) hs hn (fun e x hx ↦ by
      rw [mul_smul]; exact nsmul_mem (hq e x hx) _) hd hx
    have : c • p x + d • q x = x + ((c - 1) • p x + (d - 1) • q x) := by
      rw [sub_smul, sub_smul, one_smul, one_smul]
      nth_rw 3 [← hpq x]
      abel
    rw [this]; exact inLS_add (inLS_of_mem hx) (inLS_add h1 h2)
  let lin : X.Grp → X.V →ₗ[X.F] X.V := fun g ↦ (au X g : EndV X.D X.m).restrictScalars X.F
  have hstab : g ^ k ∈ stab (G X.E X.d X.h) S L := fun x hx ↦
    ⟨inLS_map (lin (g ^ k)) (fun x hx ↦ by
        change InLS S L (X.mv (g ^ k) x); rw [hg]; exact key _ _ (hcong' a).1 (hcong' b).2 x hx) hx,
     inLS_map (lin (g ^ k)⁻¹) (fun x hx ↦ by
        change InLS S L (X.mv (g ^ k)⁻¹ x); rw [hginv]
        exact key _ _ (hcong' a).2 (hcong' b).1 x hx) hx⟩
  obtain ⟨l, hl, hmem⟩ := exists_pow_mem_of_commensurable hcomm hstab
  rw [← pow_mul] at hmem
  refine ⟨g ^ (k * l), hmem, not_isOfFinOrder_pow (fun h ↦ ?_) (Nat.mul_pos hk hl),
    (z ^ (k * l)) ^ a, ((z ^ (k * l)) ^ b)⁻¹, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have := (toAut.comp (G X.E X.d X.h).subtype).isOfFinOrder h
    change IsOfFinOrder (toAut (ofAut _)) at this
    rw [toAut_ofAut] at this
    exact Form.not_isOfFinOrder_torus hC hW0 hW1 (fun h ↦ hfin (Units.isOfFinOrder_val.2 h)) this
  · have h1 : p x = x := Submodule.projection_apply_of_mem_left hC hx
    have h2 : q x = 0 := (Submodule.projection_apply_eq_zero_iff hC.symm).2 hx
    rw [hg, h1, h2, smul_zero, add_zero]
  · have hx' := mem_perp_iff.2 hx
    have h1 : p x = 0 := (Submodule.projection_apply_eq_zero_iff hC).2 hx'
    have h2 : q x = x := Submodule.projection_apply_of_mem_left hC.symm hx'
    rw [hg, h1, h2, smul_zero, zero_add]

end Shared
