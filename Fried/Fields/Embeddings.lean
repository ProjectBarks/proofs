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

public import Fried.Fields.Basic

/-! Embeddings and places of a real number field `K`. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace Fried.Fields

open Polynomial IntermediateField NumberField NumberField.InfinitePlace Finset
open scoped Classical

variable (K : IntermediateField ℚ ℝ) [NumberField K]

/-- The inclusion `K → ℂ`. -/
noncomputable def incl : K →+* ℂ := Complex.ofRealHom.comp (algebraMap K ℝ)

variable {K}

@[simp] lemma incl_apply (x : K) : incl K x = ((x : ℝ) : ℂ) := rfl

lemma incl_isReal : ComplexEmbedding.IsReal (incl K) :=
  ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => by simp)

lemma eq_incl_of_mk_eq {φ : K →+* ℂ} (h : mk φ = mk (incl K)) : φ = incl K := by
  rcases mk_eq_iff.1 h.symm with h | h
  · exact h.symm
  · rw [ComplexEmbedding.isReal_iff.1 incl_isReal] at h; exact h.symm

lemma exists_embedding {x : K} {z : ℂ} (hz : IsConj (x : ℝ) z) : ∃ φ : K →+* ℂ, φ x = z := by
  have : z ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet, IntermediateField.minpoly_eq]
    refine ⟨?_, hz⟩
    rw [← IntermediateField.minpoly_eq]
    exact minpoly.ne_zero (IsIntegral.of_finite ℚ x)
  rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ x] at this
  exact this

/-- If only the inclusion sends `x` to `x`, then `ℚ(x) = K`. -/
lemma adjoin_eq {x : K} (h : ∀ φ : K →+* ℂ, φ x = incl K x → φ = incl K) : ℚ⟮(x : ℝ)⟯ = K := by
  have htop : ℚ⟮x⟯ = ⊤ := by
    rw [Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ => IsAlgClosed.splits _) x
      (incl K).toRatAlgHom]
    intro ψ hψ
    exact AlgHom.ext fun y => congr($(h ψ.toRingHom hψ.symm) y).symm
  have := congrArg lift htop
  rwa [lift_adjoin_simple, lift_top] at this

lemma adjoin_eq_of_lt {x : K} (h : ∀ φ : K →+* ℂ, φ ≠ incl K → ‖φ x‖ < (x : ℝ)) :
    ℚ⟮(x : ℝ)⟯ = K := by
  refine adjoin_eq fun φ e => by_contra fun hne => ?_
  have := h φ hne
  rw [e, incl_apply, Complex.norm_real, Real.norm_eq_abs] at this
  exact absurd this (not_lt.2 (le_abs_self _))

lemma isIntegral_coe {x : K} (h : IsIntegral ℤ x) : IsIntegral ℤ (x : ℝ) :=
  map_isIntegral_int (algebraMap K ℝ) h

/-! ### The lattice of integers -/

variable (K) in
/-- Every point of `K ⊗ ℝ` is at bounded distance from an algebraic integer. -/
lemma exists_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : InfinitePlace K → ℝ, (∀ w, 0 ≤ f w) →
    ∃ x : K, IsIntegral ℤ x ∧ f (mk (incl K)) - C ≤ (x : ℝ) ∧
      ∀ w, |w x - f w| ≤ C := by
  let b := mixedEmbedding.latticeBasis K
  let C := ∑ i, ‖b i‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C, hC, fun f hf => ?_⟩
  let y := mixedEmbedding.mixedSpaceOfRealSpace f
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 K, mixedEmbedding K x = (ZSpan.floor b y : mixedEmbedding.mixedSpace K) :=
    (mixedEmbedding.mem_span_latticeBasis K).1 (ZSpan.floor b y).2
  let d := ZSpan.fract b y
  have hd : d = y - mixedEmbedding K x := by
    change y - _ = _; rw [hx]
  have hle : ∀ w, mixedEmbedding.normAtPlace w d ≤ C := fun w => by
    refine le_trans ?_ (ZSpan.norm_fract_le b y)
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact le_sup' (fun w => mixedEmbedding.normAtPlace w d) (mem_univ w)
  refine ⟨x, x.isIntegral_coe, ?_, fun w => ?_⟩
  · have hw : IsReal (mk (incl K)) := isReal_mk_iff.2 incl_isReal
    have h1 := hle (mk (incl K))
    rw [mixedEmbedding.normAtPlace_apply_of_isReal hw, Real.norm_eq_abs] at h1
    have h2 : embedding_of_isReal hw (x : K) = ((x : K) : ℝ) := by
      apply Complex.ofReal_injective
      rw [embedding_of_isReal_apply, eq_incl_of_mk_eq (mk_embedding _), incl_apply]
    have h3 : d.1 ⟨_, hw⟩ = f (mk (incl K)) - ((x : K) : ℝ) := by
      rw [hd, ← h2]; rfl
    rw [h3] at h1
    linarith [le_abs_self (f (mk (incl K)) - ((x : K) : ℝ))]
  · have h1 := hle w
    have hy : mixedEmbedding.normAtPlace w y = f w :=
      mixedEmbedding.normAtPlace_mixedSpaceOfRealSpace (hf w)
    have a1 := mixedEmbedding.normAtPlace_add_le w d (mixedEmbedding K x)
    have a2 := mixedEmbedding.normAtPlace_add_le w (-d) y
    rw [show d + mixedEmbedding K x = y by rw [hd]; abel, hy, mixedEmbedding.normAtPlace_apply] at a1
    rw [show -d + y = mixedEmbedding K x by rw [hd]; abel, hy, mixedEmbedding.normAtPlace_apply,
      mixedEmbedding.normAtPlace_neg] at a2
    rw [abs_le]; constructor <;> linarith

/-! ### Units -/

lemma prod_norm_unit (u : (𝓞 K)ˣ) : ∏ φ : K →+* ℂ, ‖φ (u : K)‖ = 1 := by
  have := congr(‖$(Algebra.norm_eq_prod_embeddings ℚ ℂ (u : K))‖)
  rw [norm_prod] at this
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f (u : K)‖)
    (fun φ => ‖φ (u : K)‖) fun _ => rfl, ← this]
  have h := NumberField.Units.norm K u
  rcases (abs_eq zero_le_one).1 h with h | h <;> simp [h]

lemma prod_lt_one' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hs : s.Nonempty)
    (h0 : ∀ i ∈ s, 0 < f i) (h1 : ∀ i ∈ s, f i < 1) : ∏ i ∈ s, f i < 1 := by
  have : ∑ i ∈ s, Real.log (f i) < 0 := sum_neg (fun i hi => Real.log_neg (h0 i hi) (h1 i hi)) hs
  rw [← Real.log_prod fun i hi => (h0 i hi).ne'] at this
  exact (Real.log_neg_iff (prod_pos h0)).1 this

variable (K) in
/-- A Pisot unit of `K` for the inclusion, from the construction behind Dirichlet's unit theorem. -/
lemma exists_pisot_unit (hK : 3 ≤ Module.finrank ℚ K) :
    ∃ x : K, IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ ∧ 1 < (x : ℝ) ∧
      ∀ φ : K →+* ℂ, φ ≠ incl K → (x : ℝ)⁻¹ < ‖φ x‖ ∧ ‖φ x‖ < 1 := by
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K (mk (incl K))
  let v := u ^ 2
  have hpos : ∀ φ : K →+* ℂ, 0 < ‖φ (v : K)‖ := fun φ =>
    norm_pos_iff.2 ((map_ne_zero φ).2 (NumberField.Units.coe_ne_zero v))
  have hlt : ∀ φ : K →+* ℂ, φ ≠ incl K → ‖φ (v : K)‖ < 1 := fun φ hφ => by
    have := (Real.log_neg_iff (NumberField.Units.pos_at_place u _)).1
      (hu (mk φ) fun e => hφ (eq_incl_of_mk_eq e))
    change ‖φ (u : K)‖ < 1 at this
    simp only [v, NumberField.Units.coe_pow, map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) this two_ne_zero
  have hv : 0 < ((v : K) : ℝ) := by
    simp only [v, NumberField.Units.coe_pow]
    push_cast
    exact sq_pos_of_ne_zero (by exact_mod_cast NumberField.Units.coe_ne_zero u)
  have hn : ‖incl K (v : K)‖ = ((v : K) : ℝ) := norm_ofReal_of_pos hv
  have hP := prod_norm_unit v
  rw [← mul_prod_erase _ _ (mem_univ (incl K)), hn] at hP
  have hcard : 1 < (univ.erase (incl K)).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, NumberField.Embeddings.card K ℂ]; omega
  have hlow : ∀ φ : K →+* ℂ, φ ≠ incl K → 1 < ((v : K) : ℝ) * ‖φ (v : K)‖ := fun φ hφ => by
    have hm : φ ∈ univ.erase (incl K) := mem_erase.2 ⟨hφ, mem_univ _⟩
    have hQ := hP
    rw [← mul_prod_erase _ _ hm, ← mul_assoc] at hQ
    have hlt1 := prod_lt_one' ((univ.erase (incl K)).erase φ) (fun ψ => ‖ψ (v : K)‖)
      (card_pos.1 (by rw [card_erase_of_mem hm]; omega)) (fun ψ _ => hpos ψ)
      (fun ψ hψ => hlt ψ (ne_of_mem_erase (mem_of_mem_erase hψ)))
    by_contra hc
    push Not at hc
    have := mul_le_of_le_one_left (prod_nonneg (s := (univ.erase (incl K)).erase φ)
      (f := fun ψ => ‖ψ (v : K)‖) fun ψ _ => (hpos ψ).le) hc
    linarith
  obtain ⟨φ, hφ⟩ := card_pos.1 (by omega : 0 < (univ.erase (incl K)).card)
  have hφ' := ne_of_mem_erase hφ
  refine ⟨v, (v : 𝓞 K).isIntegral_coe, ?_, ?_, fun ψ hψ => ⟨?_, hlt ψ hψ⟩⟩
  · have := ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K).isIntegral_coe
    rwa [show algebraMap (𝓞 K) K ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = (v : K)⁻¹ from
      map_units_inv (algebraMap (𝓞 K) K) v] at this
  · have := hlow φ hφ'
    nlinarith [hlt φ hφ']
  · rw [inv_lt_iff_one_lt_mul₀ hv, mul_comm]; exact hlow ψ hψ

end Fried.Fields
