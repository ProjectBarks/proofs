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

public import ThinPart.LieArith.Rational
public import ThinPart.LieArith.CongLat

@[expose] public section

set_option linter.all false

/-!
# Overgroups of congruence subgroups in the real adjoint group

Combining `Rational` and `CongLat`: if a subgroup `Γ` of the adjoint group contains, with
finite index, a subgroup `H` coming from a congruence subgroup, and the real span of every
subgroup of finite index in `Γ` contains the adjoint operators (Borel density), then `Γ` acts
on `k^D` by automorphisms of the Lie algebra, has integral traces and preserves a lattice.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField Module Finset Matrix ThinPart

noncomputable section

variable {k : Type} [Field k] {D n m : ℕ} {ck : Bracket D k}

/-! ### Fullness of subalgebras over `k` -/

/-- A subspace stable under the adjoint operators of an absolutely simple Lie algebra is
stable under all matrices. -/
theorem mulVec_mem_of_ad_stable (hc : IsAbsSimple ck) {I : Submodule k (Vec D k)}
    (hI : IsIdeal ck I) (a : Mat D k) : ∀ v ∈ I, a *ᵥ v ∈ I := by
  have ha : a ∈ AddSubgroup.closure (adWords ck) := by
    rw [closure_adWords_eq_top hc]; trivial
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    induction ha using Subsemigroup.closure_induction with
    | mem a ha => obtain ⟨z, rfl⟩ := ha; intro v hv; rw [ad_mulVec]; exact hI z v hv
    | mul a b _ _ ha hb => intro v hv; rw [← mulVec_mulVec]; exact ha _ (hb v hv)
  | zero => intro v _; rw [zero_mulVec]; exact I.zero_mem
  | add a b _ _ ha hb => intro v hv; rw [add_mulVec]; exact I.add_mem (ha v hv) (hb v hv)
  | neg a _ ha => intro v hv; rw [neg_mulVec]; exact I.neg_mem (ha v hv)

/-- An absolutely simple Lie algebra has no nontrivial ideals over `k`. -/
theorem eq_top_of_isIdeal_of_ne_bot (hc : IsAbsSimple ck) {I : Submodule k (Vec D k)}
    (hI : IsIdeal ck I) (h0 : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨a, rfl⟩ := exists_mulVec_eq hx0 y
  exact mulVec_mem_of_ad_stable hc hI a x hx

/-- A multiplicative subspace containing all adjoint operators is everything. -/
theorem eq_top_of_ad_mem (hc : IsAbsSimple ck) {W : Submodule k (Mat D k)}
    (hmul : ∀ a ∈ W, ∀ b ∈ W, a * b ∈ W) (had : ∀ x, ad ck x ∈ W) : W = ⊤ := by
  rw [eq_top_iff, ← span_adWords hc, Submodule.span_le]
  intro a ha
  induction ha using Subsemigroup.closure_induction with
  | mem a ha => obtain ⟨x, rfl⟩ := ha; exact had x
  | mul a b _ _ ha hb => exact hmul a ha b hb

/-- A multiplicative subspace of `M_D(k)` stable under brackets with adjoint operators and
containing a nontrivial automorphism with its inverse is everything. -/
theorem eq_top_of_stable (hc : IsAbsSimple ck) {W : Submodule k (Mat D k)}
    (hmul : ∀ a ∈ W, ∀ b ∈ W, a * b ∈ W)
    (hst : ∀ x, ∀ a ∈ W, ad ck x * a - a * ad ck x ∈ W) {g : (Mat D k)ˣ}
    (hg : PreservesBracket ck (g : Mat D k)) (hg1 : (g : Mat D k) ≠ 1)
    (hgW : (g : Mat D k) ∈ W) (hgW' : ((g⁻¹ : (Mat D k)ˣ) : Mat D k) ∈ W) : W = ⊤ := by
  have hI : W.comap (adL ck) = ⊤ := by
    refine eq_top_of_isIdeal_of_ne_bot hc (fun x y hy => ?_) fun h0 => hg1 ?_
    · change ad ck _ ∈ W
      rw [ad_br hc.2.1]; exact hst x _ hy
    · refine toLin'.injective (LinearMap.ext fun x => ?_)
      have : (g : Mat D k) *ᵥ x - x ∈ W.comap (adL ck) := by
        change adL ck _ ∈ W
        rw [map_sub, adL_apply, adL_apply, ad_mulVec_units hg]
        have e : (g : Mat D k) * ad ck x * (g⁻¹ : (Mat D k)ˣ) - ad ck x =
            -((ad ck x * g - g * ad ck x) * (g⁻¹ : (Mat D k)ˣ)) := by
          rw [sub_mul, mul_assoc (ad ck x), Units.mul_inv, mul_one, neg_sub]
        rw [e]; exact neg_mem (hmul _ (hst x _ hgW) _ hgW')
      rw [h0, Submodule.mem_bot, sub_eq_zero] at this
      simpa using this
  exact eq_top_of_ad_mem hc hmul fun x => (hI ▸ Submodule.mem_top : x ∈ W.comap (adL ck))

theorem mul_mem_span_of_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {S : Set A}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {a b : A} (ha : a ∈ Submodule.span R S)
    (hb : b ∈ Submodule.span R S) : a * b ∈ Submodule.span R S := by
  have : Submodule.span R S * Submodule.span R S ≤ Submodule.span R S := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.subset_span (hS a ha b hb)
  exact this (Submodule.mul_mem_mul ha hb)

/-! ### Over the reals -/

variable {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ}

namespace Proj

variable (P : Proj ck c φ)

/-- If the real span of the realizations of a multiplicative set contains all adjoint
operators, the set spans `M_D(k)`. -/
theorem span_eq_top_of_ad_mem (hn : 0 < n) {S : Set (Mat D k)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (had : ∀ x, ad c (φ x) ∈ Submodule.span ℝ (P.real '' S)) : Submodule.span k S = ⊤ :=
  eq_top_of_ad_mem P.simple (fun _ ha _ hb => mul_mem_span_of_mul hS ha hb) fun x =>
    P.mem_of_real_mem hn (by
      rw [P.real_ad]; exact Submodule.span_mono (Set.image_mono Submodule.subset_span) (had x))

variable [NumberField k]

/-- **Rationality and a common lattice for a finite-index overgroup.** Let `H` be a subgroup
of finite index in `Γ ≤ AdjointGroup c` whose elements realize adjoint images of elements of
a congruence subgroup. Assume that for every subgroup `H₀` of finite index in `Γ` the real
span of `H₀` contains the adjoint operators. Then `Γ` acts on `k^D` by automorphisms, with
integral traces, and preserves a lattice. -/
theorem exists_lattice_of_finiteIndex_real (hn : 0 < n) (hc : IsSemisimple c)
    {ρ : Vec D k →ₗ[k] Mat m k} (hρ : IsFaithfulRep ck ρ) (N : ℕ)
    (Γ : Subgroup (AdjointGroup c)) (H : Subgroup Γ) [H.FiniteIndex]
    (hH : ∀ γ ∈ H, ∃ h ∈ congruenceSet ρ N, ∃ g, IsAdjointImage ρ h g ∧
      Realizes φ g (mat (γ : AdjointGroup c)))
    (hdense : ∀ H₀ : Subgroup Γ, H₀.FiniteIndex → ∀ v,
      ad c v ∈ Submodule.span ℝ ((fun γ : Γ => mat (γ : AdjointGroup c)) '' H₀)) :
    ∃ σ : Γ →* Mat D k, (∀ γ, P.real (σ γ) = mat (γ : AdjointGroup c)) ∧
      (∀ γ, PreservesBracket ck (σ γ)) ∧ (∀ γ, IsIntegral ℤ (σ γ).trace) ∧ (repLat σ).FG ∧
      ∃ L : Submodule (𝓞 k) (Vec D k), L.FG ∧ Submodule.span k (L : Set (Vec D k)) = ⊤ ∧
        ∀ γ, ∀ v ∈ L, σ γ *ᵥ v ∈ L := by
  let H₁ : Subgroup (AdjointGroup c) := (H.normalCore).map Γ.subtype
  have hH₁ : ∀ h ∈ (H₁ : Set (AdjointGroup c)), ∃ a, P.real a = mat h := by
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨-, -, g, -, hg⟩ := hH γ (H.normalCore_le hγ)
    exact ⟨g, P.real_eq hg⟩
  have hspan : Submodule.span k (P.lifts H₁) = ⊤ := by
    refine P.span_eq_top_of_ad_mem hn ?_ fun x => ?_
    · rintro a ⟨h, hh, ha⟩ b ⟨h', hh', hb⟩
      exact ⟨h * h', mul_mem hh hh', by rw [map_mul, ha, hb]; rfl⟩
    · refine Submodule.span_mono ?_ (hdense H.normalCore inferInstance (φ x))
      rintro _ ⟨γ, hγ, rfl⟩
      have hm : (γ : AdjointGroup c) ∈ H₁ := ⟨γ, hγ, rfl⟩
      obtain ⟨a, ha⟩ := hH₁ _ hm
      exact ⟨a, ⟨_, hm, ha⟩, ha⟩
  have hconj : ∀ γ ∈ Γ, Submodule.span k
      (P.lifts {h | h ∈ (H₁ : Set (AdjointGroup c)) ∧ γ * h * γ⁻¹ ∈ (H₁ : Set _)}) = ⊤ := by
    intro γ hγ
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro a ⟨h, hh, ha⟩
    refine ⟨h, ⟨hh, ?_⟩, ha⟩
    obtain ⟨δ, hδ, rfl⟩ := hh
    let γ' : Γ := ⟨γ, hγ⟩
    have : γ' * δ * γ'⁻¹ ∈ H.normalCore := Subgroup.Normal.conj_mem δ hδ γ'
    exact ⟨_, this, rfl⟩
  obtain ⟨σ, hσ, haut⟩ := P.exists_liftHom hn hc hH₁ Γ hconj
  have hσs : Submodule.span k (Set.range σ) = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro a ⟨_, ⟨γ, -, rfl⟩, ha⟩
    exact ⟨γ, P.real_injective hn ((hσ γ).trans ha.symm)⟩
  refine ⟨σ, hσ, haut, ?_⟩
  refine exists_lattice_of_congruenceSet hρ N σ hσs H fun γ hγ => ?_
  obtain ⟨h, hh, g, hg, hr⟩ := hH γ hγ
  have e : σ γ = g := P.real_injective hn ((hσ γ).trans (P.real_eq hr).symm)
  exact ⟨h, hh, e ▸ hg⟩

end Proj

end

end LieArith
