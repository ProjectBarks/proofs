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

public import ThinPart.OrbitGeom.Rigid
public import ThinPart.OrbitGeom.TupleVolC
public import ThinPart.GapTheory.AdjReduction

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace OrbitGeom

open Matrix Finset ThinPart Module LieArith Shared
open scoped Classical ENNReal

noncomputable section

/-! # Rich families of short elements

By Borel density the conjugation operators of the lattice span all derivations
`X ↦ [ad z, X]`. At a good point for `q ≥ 2` the same holds for products of at most `D⁴`
short elements, and a bounded subfamily suffices. -/

open GapTheory (coords cartanFam lieSpan_cartanFam latData countable_lat isMulRightInvariant_lat
  conjRep flat adMat conjRep_mulVec adMat_mulVec exists_form_real nonempty_pl env envTop
  env_eq_span_pow exists_linear_prod slotPos slotNeg wordRep)
open scoped Pointwise TensorProduct

/-! ### Linear forms on operators -/

section Forms

variable {D : ℕ} {F : Type} [Field F]

/-- The matrix unit. -/
def unitE (p : Fin D × Fin D) : Mat D F := single p.1 p.2 1

/-- The operator `X ↦ X p • Y`. -/
def tabUnit (p : Fin D × Fin D) : Mat D F →ₗ[F] Tab D F :=
  LinearMap.smulRightₗ (Matrix.entryLinearMap F F p.1 p.2)

theorem tab_eq_sum (t : Tab D F) : t = ∑ p, tabUnit p (t (unitE p)) := by
  refine LinearMap.ext fun X => ?_
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [LinearMap.sum_apply, tabUnit, LinearMap.smulRightₗ_apply, LinearMap.smulRight_apply,
    Matrix.entryLinearMap_apply, Fintype.sum_prod_type, map_sum, unitE]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← map_smul, smul_single, smul_eq_mul, mul_one]

theorem form_tab (ℓ : Tab D F →ₗ[F] F) (t : Tab D F) :
    ℓ t = ∑ p, (ℓ ∘ₗ tabUnit p) (t (unitE p)) := by
  conv_lhs => rw [tab_eq_sum t]
  simp

theorem finrank_tab : finrank F (Tab D F) = D * D * (D * D) := by
  rw [finrank_linearMap, finrank_matrix]; simp

end Forms

/-! ### Density -/

variable {A : Amb} {P : Arith A}

/-- Evaluation of an operator on real matrices. -/
def evalOp {n : ℕ} (X : Mat n ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ →ₗ[ℝ] Mat n ℝ where
  toFun M := (flat (Fin n)).symm (M *ᵥ flat (Fin n) X)
  map_add' M N := by rw [add_mulVec, map_add]
  map_smul' r M := by rw [smul_mulVec, map_smul]; rfl

/-- **Density for conjugation.** The conjugation operators of the lattice span the
derivations `X ↦ [ad z, X]`. -/
theorem derTab_mem_span (r : Rat P) (z : Vec P.D P.k) :
    derTab (ad P.ck z) ∈ envTop P.k (conjTab r.σ) := by
  have := A.haar.1
  have := countable_lat P.toLat
  have := isMulRightInvariant_lat P.toLat
  obtain ⟨σ⟩ := nonempty_pl P
  let K := coords A
  have hmem : adMat (K.adK (P.φ z)) ∈ envTop ℝ ((conjRep K.rep).comp P.Γ.subtype) :=
    (latData P.toLat).der_mem_envTop (cartanFam A) (GapTheory.Transport.conj K.rep)
      (GapTheory.measurable_conjRep K.measurable_rep)
      (by rw [lieSpan_cartanFam]; exact K.adK_mem _)
  by_contra hn
  obtain ⟨ℓ, hℓ, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  choose L hL using fun p => exists_form_real σ (ℓ ∘ₗ tabUnit p)
  let J : Mat P.D P.k →+* Mat A.n ℝ := K.cj.toRingHom.comp P.pr.real
  let L' := ∑ p, L p ∘ₗ evalOp (J (unitE p))
  have key : ∀ (M) (t : Tab P.D P.k), (∀ X, evalOp (J X) M = J (t X)) →
      L' M = (σ : P.k →+* ℂ) (ℓ t) := fun M t h => by
    rw [form_tab, map_sum]
    simp only [L', LinearMap.sum_apply, LinearMap.comp_apply, h]
    exact sum_congr rfl fun p _ => hL p _
  have hle : envTop ℝ ((conjRep K.rep).comp P.Γ.subtype) ≤ LinearMap.ker L' := by
    rw [envTop, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    have h0 : ℓ (conjTab r.σ g) = 0 := by
      rw [← Submodule.mem_bot P.k, ← hW]; exact ⟨_, GapTheory.mem_envTop g, rfl⟩
    change L' (conjRep K.rep g) = 0
    rw [key _ (conjTab r.σ g), h0, map_zero]
    intro X
    change (flat _).symm (_ *ᵥ _) = _
    rw [conjRep_mulVec, LinearEquiv.symm_apply_apply, GapTheory.conjLin_apply, conjTab_apply,
      map_mul, map_mul]
    change _ * _ * _ = K.cj (P.pr.real _) * _ * K.cj (P.pr.real _)
    rw [r.real_eq, r.real_eq]; rfl
  have h1 := hle hmem
  rw [LinearMap.mem_ker, key _ (derTab (ad P.ck z))] at h1
  · exact hℓ ((map_eq_zero _).1 h1)
  · intro X
    change (flat _).symm (_ *ᵥ _) = _
    rw [adMat_mulVec, LinearEquiv.symm_apply_apply, derTab_apply, map_sub, map_mul, map_mul]
    change _ = K.cj (P.pr.real _) * _ - _ * K.cj (P.pr.real _)
    rw [P.pr.real_ad]; rfl

/-! ### Transfer from the tensor power -/

section Transfer

variable {D : ℕ} {F Γ : Type} [Field F] [Group Γ] (ρ : Γ →* Mat D F)

theorem exists_linear_conjTab {q : ℕ} (hq : 2 ≤ q) :
    ∃ L : (⨂[F] _ : Fin q, GapTheory.Slot F (Mat D F)) →ₗ[F] Tab D F,
      ∀ g, L (wordRep F ρ q g) = conjTab ρ g := by
  choose L hL using fun p : Fin D × Fin D =>
    exists_linear_prod (F := F) ρ (N := q) [LinearMap.mulRight F (unitE p) ∘ₗ slotPos, slotNeg]
      (by simpa using hq)
  refine ⟨∑ p, tabUnit p ∘ₗ L p, fun g => ?_⟩
  rw [tab_eq_sum (conjTab ρ g), LinearMap.sum_apply]
  refine sum_congr rfl fun p _ => ?_
  simp [hL, slotPos, slotNeg, GapTheory.slotRep, conjTab_apply]

theorem exists_linear_rep {q : ℕ} (hq : 1 ≤ q) :
    ∃ L : (⨂[F] _ : Fin q, GapTheory.Slot F (Mat D F)) →ₗ[F] Mat D F,
      ∀ g, L (wordRep F ρ q g) = ρ g := by
  obtain ⟨L, hL⟩ := exists_linear_prod (F := F) ρ (N := q) [slotPos] (by simpa using hq)
  exact ⟨L, fun g => by simpa [slotPos, GapTheory.slotRep] using hL g⟩

/-- Fullness of an envelope passes to linear images. -/
theorem env_eq_of_linear {B B' : Type} [Ring B] [Algebra F B] [Ring B'] [Algebra F B']
    {τ : Γ →* B} {τ' : Γ →* B'} {S : Set Γ} (hS : env F τ S = envTop F τ) (L : B →ₗ[F] B')
    (hL : ∀ g, L (τ g) = τ' g) : env F τ' S = envTop F τ' := by
  have e : ∀ T : Set Γ, Submodule.span F (τ' '' T) = (Submodule.span F (τ '' T)).map L :=
    fun T => by rw [Submodule.map_span, Set.image_image]; simp only [hL]
  rw [env, envTop, e, ← Set.image_univ, e, Set.image_univ]
  exact congrArg _ hS

/-- A subfamily of size at most the dimension with the same span. -/
theorem exists_subfamily {V ι : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype ι] (hι : finrank F V ≤ Fintype.card ι) (v : Γ → V) {T : Set Γ} {g₀ : Γ}
    (h₀ : g₀ ∈ T) : ∃ f : ι → Γ, (∀ i, f i ∈ T) ∧
      Submodule.span F (v '' T) ≤ Submodule.span F (v '' Set.range f) := by
  obtain ⟨t, ht, hsp, hli⟩ := exists_linearIndependent F (v '' T)
  have := hli.finite
  have := Fintype.ofFinite t
  obtain ⟨e⟩ : Nonempty (t ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (hli.fintype_card_le_finrank.trans hι)
  have ht' : ∀ w : t, ∃ g ∈ T, v g = w := fun w => ht w.2
  choose g hg hgv using ht'
  refine ⟨Function.extend e g fun _ => g₀, fun i => ?_, ?_⟩
  · by_cases h : ∃ w, e w = i
    · obtain ⟨w, rfl⟩ := h
      rw [e.injective.extend_apply]; exact hg w
    · rw [Function.extend_apply' _ _ _ h]; exact h₀
  · rw [← hsp, Submodule.span_le]
    intro w hw
    exact Submodule.subset_span ⟨g ⟨w, hw⟩, ⟨e ⟨w, hw⟩, e.injective.extend_apply _ _ _⟩, hgv _⟩

end Transfer

/-! ### Labels -/

/-- Index type for the members of a family beyond the basis of `M_D(F)`. -/
abbrev Ext (D N : ℕ) : Type := ((Fin D × Fin D) × (Fin D × Fin D)) ⊕ Fin N

/-- An extended family: a basis of `M_D(F)` and further members. -/
abbrev EFam (D N : ℕ) (X : Type) : Type := (Fin D × Fin D) ⊕ Ext D N → X

/-- The matrices of the basis part of a family. -/
def baseMat {D N : ℕ} {F Γ : Type} [Field F] [Group Γ] (ρ : Γ →* Mat D F) (t : EFam D N Γ) :
    Fin D × Fin D → Mat D F := fun i => ρ (t (.inl i))

/-- The family has a basis part of nonzero discriminant and is rich. -/
def RichFam {D N : ℕ} {F Γ : Type} [Field F] [Group Γ] (c : Bracket D F) (ρ : Γ →* Mat D F)
    (t : EFam D N Γ) : Prop :=
  disc (baseMat ρ t) ≠ 0 ∧ Rich c ρ (Set.range t)

theorem span_of_disc_ne_zero {D : ℕ} {F : Type} [Field F] {b : Fin D × Fin D → Mat D F}
    (hb : disc b ≠ 0) : Submodule.span F (Set.range b) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  obtain ⟨w, rfl⟩ := comb_surj hb X
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem RichFam.mono {D N : ℕ} {F Γ : Type} [Field F] [Group Γ] {c : Bracket D F}
    {ρ : Γ →* Mat D F} {t t' : EFam D N Γ} (h : RichFam c ρ t) (hb : ∀ i, t' (.inl i) = t (.inl i))
    (hr : Set.range t ⊆ Set.range t') : RichFam c ρ t' := by
  refine ⟨?_, eq_top_iff.2 (h.2.1 ▸ Submodule.span_mono (Set.image_mono hr)), fun z =>
    Submodule.span_mono (Set.image_mono hr) (h.2.2 z)⟩
  have : baseMat ρ t' = baseMat ρ t := funext fun i => by simp only [baseMat, hb]
  rw [this]; exact h.1

/-- The length of the products of short elements used in a rich family. -/
def richLen (D : ℕ) : ℕ := D * D * (D * D)

/-- At a good point there is a rich family of elements moving the point by at most
`D⁴ R`. The further slots `.inr (.inr j)` are filled with `1` and may be replaced. -/
theorem exists_richFam (r : Rat P) {q N : ℕ} (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) {x : A.G}
    (hx : x ∈ r.good q R) : ∃ t : EFam P.D N P.Γ, RichFam P.ck r.σ t ∧
      (∀ j, t (.inr (.inr j)) = 1) ∧ ∀ i, displ (t i : A.G) x ≤ richLen P.D * R := by
  obtain ⟨L, hL⟩ := exists_linear_conjTab r.σ hq
  obtain ⟨L₁, hL₁⟩ := exists_linear_rep r.σ (q := q) (by omega)
  have h1 : (1 : P.Γ) ∈ P.short R x := by
    change (opLen A.c).len (x⁻¹ * (1 * x)) ≤ R
    simpa [(opLen A.c).len_one] using hR
  have hE := env_eq_of_linear hx L hL
  have hE₁ := env_eq_of_linear hx L₁ hL₁
  have hdim : finrank P.k (envTop P.k (conjTab r.σ)) ≤ richLen P.D :=
    (Submodule.finrank_le _).trans finrank_tab.le
  have hdim₁ : finrank P.k (envTop P.k r.σ) ≤ richLen P.D :=
    (Submodule.finrank_le _).trans (by
      rw [finrank_matrix]; simp only [Fintype.card_fin, finrank_self, mul_one]; exact Nat.le_mul_self _)
  rw [env_eq_span_pow h1 hdim] at hE
  rw [env_eq_span_pow h1 hdim₁, show envTop P.k r.σ = ⊤ from r.span] at hE₁
  obtain ⟨b, hb, hd⟩ := exists_disc_ne_zero hE₁
  choose g hg hgb using hb
  obtain ⟨f, hf, hfs⟩ := exists_subfamily (ι := (Fin P.D × Fin P.D) × (Fin P.D × Fin P.D))
    (by rw [finrank_tab]; simp) (conjTab r.σ) (Set.one_mem_pow (n := richLen P.D) h1)
  refine ⟨Sum.elim g (Sum.elim f fun _ => 1), ?_, fun _ => rfl, ?_⟩
  · have hd' : disc (fun i => r.σ (g i)) ≠ 0 := by simpa only [hgb] using hd
    refine ⟨hd', eq_top_iff.2 ((span_of_disc_ne_zero hd') ▸ Submodule.span_mono ?_),
      fun z => Submodule.span_mono (Set.image_mono ?_) (hfs (hE ▸ derTab_mem_span r z))⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨g i, ⟨.inl i, rfl⟩, rfl⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨.inr (.inl i), rfl⟩
  · have key : ∀ g ∈ P.short R x ^ richLen P.D, displ (g : A.G) x ≤ richLen P.D * R :=
      fun g hg => @GapTheory.dst_smul_pow_le P.Γ A.G _ A.pdist _
        (fun g => GapTheory.dst_mul_left (g : A.G)) _ _ _ (fun _ h => h) _ g hg
    rintro (i | i | j)
    · exact key _ (hg i)
    · exact key _ (hf i)
    · exact key _ (Set.one_mem_pow h1)

end

end OrbitGeom
