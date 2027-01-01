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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.BN.Desc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The binorm principle for two cubic fields, with control above `m` -/

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Polynomial
open IntermediateField
open scoped Pointwise AdicCompletionExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Ei.BN

noncomputable section
section Group

variable {B E : Type} [Field B] [NumberField B] [Field E] [NumberField E] [Algebra B E]
  [IsGalois B E] {f₁ f₂ : B[X]} (t₁ : Tri f₁ E) (t₂ : Tri f₂ E)

/-- The pair of signs. -/
def sgn : (E ≃ₐ[B] E) →* ℤˣ × ℤˣ :=
  (Equiv.Perm.sign.comp t₁.act).prod (Equiv.Perm.sign.comp t₂.act)

theorem mem_sgn {g : E ≃ₐ[B] E} : g ∈ (sgn t₁ t₂).ker ↔
    Equiv.Perm.sign (t₁.act g) = 1 ∧ Equiv.Perm.sign (t₂.act g) = 1 := by
  rw [MonoidHom.mem_ker, Prod.ext_iff]; rfl

theorem index_sgn : (sgn t₁ t₂).ker.index ∣ 4 := by
  rw [Subgroup.index_ker]
  have := Subgroup.card_subgroup_dvd_card (sgn t₁ t₂).range
  have h4 : Nat.card (ℤˣ × ℤˣ) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  rwa [h4] at this

variable {t₁ t₂}
variable (hfaith : ∀ g : E ≃ₐ[B] E, t₁.act g = 1 → t₂.act g = 1 → g = 1)
include hfaith

theorem sgn_comm {g h : E ≃ₐ[B] E} (hg : g ∈ (sgn t₁ t₂).ker) (hh : h ∈ (sgn t₁ t₂).ker) :
    g * h = h * g := by
  rw [mem_sgn] at hg hh
  rw [← mul_inv_eq_one]
  apply hfaith
  · rw [map_mul, map_inv, map_mul, map_mul, perm3_comm _ _ hg.1 hh.1, mul_inv_cancel]
  · rw [map_mul, map_inv, map_mul, map_mul, perm3_comm _ _ hg.2 hh.2, mul_inv_cancel]

omit hfaith in
theorem card_dvd_three {G : Type} [Group G] (ρ : G →* Equiv.Perm (Fin 3))
    (hρ : ∀ g, Equiv.Perm.sign (ρ g) = 1) : Nat.card ρ.range ∣ 3 := by
  have hle : ρ.range ≤ Equiv.Perm.sign.ker := by rintro _ ⟨g, rfl⟩; exact hρ g
  have h3 : Nat.card (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  exact (Subgroup.card_dvd_of_le hle).trans h3.dvd

theorem card_sgn : Nat.card (sgn t₁ t₂).ker ∣ 9 := by
  let ρ₁ := t₁.act.comp (sgn t₁ t₂).ker.subtype
  let ρ₂ := t₂.act.comp ((sgn t₁ t₂).ker.subtype.comp ρ₁.ker.subtype)
  have h1 : Nat.card ρ₁.range ∣ 3 := card_dvd_three ρ₁ fun g ↦ ((mem_sgn t₁ t₂).1 g.2).1
  have h2 : Nat.card ρ₂.range ∣ 3 := card_dvd_three ρ₂ fun g ↦ ((mem_sgn t₁ t₂).1 g.1.2).2
  have hinj : Function.Injective ρ₂ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    exact Subtype.ext (Subtype.ext (hfaith _ g.2 hg))
  have h3 : Nat.card ρ₁.ker = Nat.card ρ₂.range :=
    Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
  have h4 : Nat.card (sgn t₁ t₂).ker = Nat.card ρ₁.ker * Nat.card ρ₁.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  rw [h4, h3]
  exact mul_dvd_mul h2 h1

end Group

section Fields

variable {B E : Type} [Field B] [NumberField B] [Field E] [NumberField E] [Algebra B E]
  [IsGalois B E]

theorem finrank_fixed (H : Subgroup (E ≃ₐ[B] E)) :
    Module.finrank B (fixedField H) = H.index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]

theorem finrank_adjoin {F : Type} [Field F] [NumberField F] [Algebra B F] [Algebra F E]
    [IsScalarTower B F E] {f : B[X]} (hf : Irr3 f) (hd : Module.finrank B F ∣ 4) {θ : E}
    (hθ : aeval θ f = 0) : Module.finrank F F⟮θ⟯ = 3 := by
  have hg := hf.map (A := F) hd
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ),
    hg.minpoly_eq (by rwa [aeval_map_K]), hg.deg]

theorem loc_dvd (H : Subgroup (E ≃ₐ[B] E)) [H.Normal] (hd : H.index ∣ 4)
    (u : Pl (fixedField H)) :
    Module.finrank ((u.under (𝓞 B)).adicCompletion B) (u.adicCompletion (fixedField H)) ∣ 4 := by
  obtain ⟨w, _⟩ := exists_above E u
  have : w.asIdeal.LiesOver (u.under (𝓞 B)).asIdeal := Ideal.LiesOver.trans _ u.asIdeal _
  rw [finrank_adicCompletion_fixedField _ w H u]
  exact (Subgroup.relIndex_dvd_index_of_normal H _).trans hd

theorem aeval_gen {F : Type} [Field F] [NumberField F] [Algebra B F] [Algebra F E]
    [IsScalarTower B F E] {f : B[X]} {θ : E} (hθ : aeval θ f = 0) :
    aeval (AdjoinSimple.gen F θ) f = 0 := by
  apply (algebraMap F⟮θ⟯ E).injective
  rw [← aeval_algebraMap_apply, map_zero]; exact hθ

theorem binorm_fields {m k b : ℕ} (hm : m ≠ 0) (hb : Sm m 0 ((m : B) ^ b * (1 / 27)))
    {p₁ p₂ : C3 B} (h₁ : Irr3 p₁.poly) (h₂ : Irr3 p₂.poly) (d : Disc p₁)
    (t₁ : Tri p₁.poly E) (t₂ : Tri p₂.poly E)
    (hfaith : ∀ g : E ≃ₐ[B] E, t₁.act g = 1 → t₂.act g = 1 → g = 1)
    (hno : ∀ v : Pl B, Abv m v → ¬ p₁.RootAt v)
    {c : B} (hc0 : c ≠ 0) (hc : Nr m (b + (k + 1) + 1 + 3) c)
    (hT : ∀ v : Pl B, ¬ Abv m v → ¬ (vl v d.Δ = 1 ∧ vl v c = 1) → p₂.RootAt v) :
    ∃ (q₁ q₂ : B[X]) (N₁ N₂ : B), N₁ * N₂ = c ∧ Out p₁ m k q₁ N₁ ∧ Out p₂ m k q₂ N₂ := by
  have hd : Module.finrank B (fixedField (sgn t₁ t₂).ker) ∣ 4 := by
    rw [finrank_fixed]; exact index_sgn t₁ t₂
  have : IsAbelianGalois (fixedField (sgn t₁ t₂).ker) E :=
    { is_comm := ⟨fun x y ↦ by
        obtain ⟨x, rfl⟩ := (subgroupEquivAlgEquiv (sgn t₁ t₂).ker).surjective x
        obtain ⟨y, rfl⟩ := (subgroupEquivAlgEquiv (sgn t₁ t₂).ker).surjective y
        rw [← map_mul, ← map_mul, (Subtype.ext (sgn_comm hfaith x.2 y.2) : x * y = y * x)]⟩ }
  have hK := finrank_adjoin h₁ hd (t₁.aeval_r 0)
  have hM := finrank_adjoin h₂ hd (t₂.aeval_r 0)
  have hE : Module.finrank (fixedField (sgn t₁ t₂).ker) E = 3 ∨
      Module.finrank (fixedField (sgn t₁ t₂).ker) E = 9 := by
    have h9 := card_sgn hfaith
    have h3 : 3 ∣ Module.finrank (fixedField (sgn t₁ t₂).ker) E :=
      hK ▸ ⟨_, (Module.finrank_mul_finrank _ (fixedField (sgn t₁ t₂).ker)⟮t₁.r 0⟯ E).symm⟩
    rw [finrank_fixedField_eq_card] at h3 ⊢
    have hle := Nat.le_of_dvd (by norm_num) h9
    generalize Nat.card (sgn t₁ t₂).ker = n at h9 h3 hle
    interval_cases n <;> simp_all
  exact binorm_desc (F := fixedField (sgn t₁ t₂).ker)
    (K := (fixedField (sgn t₁ t₂).ker)⟮t₁.r 0⟯) (M := (fixedField (sgn t₁ t₂).ker)⟮t₂.r 0⟯)
    hm hb h₁ h₂ d t₁ (aeval_gen (t₁.aeval_r 0)) (aeval_gen (t₂.aeval_r 0)) hd hK hM hE
    (loc_dvd _ (index_sgn t₁ t₂)) hno hc0 hc hT

end Fields

section Top

variable {B : Type} [Field B] [NumberField B]

theorem binorm_top {m k b : ℕ} (hm : m ≠ 0) (hb : Sm m 0 ((m : B) ^ b * (1 / 27)))
    {p₁ p₂ : C3 B} (h₁ : Irr3 p₁.poly) (h₂ : Irr3 p₂.poly) (d : Disc p₁)
    (hno : ∀ v : Pl B, Abv m v → ¬ p₁.RootAt v)
    {c : B} (hc0 : c ≠ 0) (hc : Nr m (b + (k + 1) + 1 + 3) c)
    (hT : ∀ v : Pl B, ¬ Abv m v → ¬ (vl v d.Δ = 1 ∧ vl v c = 1) → p₂.RootAt v) :
    ∃ (q₁ q₂ : B[X]) (N₁ N₂ : B), N₁ * N₂ = c ∧ Out p₁ m k q₁ N₁ ∧ Out p₂ m k q₂ N₂ := by
  have hmon := h₁.monic.mul h₂.monic
  let E := (p₁.poly * p₂.poly).SplittingField
  have : IsGalois B E := ⟨⟩
  have hs : ((p₁.poly * p₂.poly).map (algebraMap B E)).Splits := SplittingField.splits _
  have hs0 := (hmon.map (algebraMap B E)).ne_zero
  obtain ⟨t₁⟩ := nonempty_tri h₁ (hs.of_dvd hs0 (Polynomial.map_dvd _ (dvd_mul_right _ _)))
  obtain ⟨t₂⟩ := nonempty_tri h₂ (hs.of_dvd hs0 (Polynomial.map_dvd _ (dvd_mul_left _ _)))
  refine binorm_fields hm hb h₁ h₂ d t₁ t₂ (fun g g1 g2 ↦ ?_) hno hc0 hc hT
  have fix : ∀ {f : B[X]} (t : Tri f E), t.act g = 1 → ∀ x, aeval x f = 0 → g x = x := by
    intro f t ht x hx
    obtain ⟨i, rfl⟩ := (t.root x).1 hx
    exact (t.act_eq_iff g i i).1 (by rw [ht]; rfl)
  apply AlgEquiv.coe_toAlgHom_injective
  refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet _) fun x hx ↦ ?_
  have hx' := (mem_rootSet.1 hx).2
  rw [map_mul, mul_eq_zero] at hx'
  exact hx'.elim (fix t₁ g1 x) (fix t₂ g2 x)

variable (B) in
/-- **Binorm principle** for two cubic extensions of `B`, with both factors `≡ 1 mod m^k`. -/
theorem exists_binorm {m : ℕ} (hm : m ≠ 0) (k : ℕ) : ∃ k' : ℕ,
    ∀ p₁ : C3 B, (∀ x : B, cval p₁.a p₁.b p₁.c x ≠ 0) →
    (∀ v : Pl B, Abv m v → ¬ p₁.RootAt v) →
    ∀ c : B, c ≠ 0 → Nr m k' c →
    ∃ T : Finset (Pl B), (∀ v ∈ T, ¬ Abv m v) ∧
      ∀ p₂ : C3 B, (∀ x : B, cval p₂.a p₂.b p₂.c x ≠ 0) → (∀ v ∈ T, p₂.RootAt v) →
      ∃ (q₁ q₂ : B[X]) (N₁ N₂ : B), N₁ * N₂ = c ∧ Out p₁ m k q₁ N₁ ∧ Out p₂ m k q₂ N₂ := by
  classical
  obtain ⟨b, hb⟩ := exists_sm_mul hm (1 / 27 : B)
  refine ⟨b + (k + 1) + 1 + 3, fun p₁ hp₁ hno c hc0 hc ↦ ?_⟩
  have h₁ := C3.irr3 hp₁
  obtain ⟨n, hn, ha, hb', hc'⟩ := exists_scale p₁
  let d : Disc p₁ := ⟨n, hn, ha, hb', hc'⟩
  refine ⟨((finite_not_unit (d.Δ_ne h₁)).union (finite_not_unit hc0)).toFinset.filter
    fun v ↦ ¬ Abv m v, fun v hv ↦ (Finset.mem_filter.1 hv).2, fun p₂ hp₂ hT ↦ ?_⟩
  refine binorm_top hm hb h₁ (C3.irr3 hp₂) d hno hc0 hc fun v hv h ↦ hT v ?_
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq]
  tauto

end Top

end

end LatticeDecay.Ei.BN
end
