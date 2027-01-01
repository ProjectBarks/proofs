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

public import QuaternionKernel.Ideals.Block

/-!
# Detectors and the classes they cut out
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped Finset Classical

noncomputable section

/-- A homomorphism `det` from the ideals prime to `W` to a finite abelian group `G`, induced on
principal ideals by a surjective homomorphism `chi` on `(𝓞 K ⧸ V)ˣ`. -/
structure Detector (K : Type*) [Field K] [NumberField K] (G : Type*) [AddCommGroup G] where
  /-- The modulus of `chi`. -/
  V : Ideal (𝓞 K)
  V_ne_zero : V ≠ 0
  /-- The excluded primes are the prime factors of `W`; they include those of `V`. -/
  W : Ideal (𝓞 K)
  W_ne_zero : W ≠ 0
  cop_of_cop : ∀ n, Cop n W → Cop n V
  det : Ideal (𝓞 K) → G
  chi : 𝓞 K → G
  det_mul : ∀ a b, a ≠ 0 → b ≠ 0 → Cop a W → Cop b W → det (a * b) = det a + det b
  chi_mul : ∀ a b, Cop (span {a}) V → Cop (span {b}) V → chi (a * b) = chi a + chi b
  chi_congr : ∀ a b, Cop (span {a}) V → a - b ∈ V → chi a = chi b
  chi_surj : ∀ ξ, ∃ a, Cop (span {a}) V ∧ chi a = ξ
  det_span : ∀ a, span {a} ≠ ⊥ → Cop (span {a}) W → det (span {a}) = chi a

variable {K : Type*} [Field K] [NumberField K]

lemma cop_of_sub_mem {V : Ideal (𝓞 K)} (hV : V ≠ 0) {a b : 𝓞 K} (ha : Cop (span {a}) V)
    (h : a - b ∈ V) : Cop (span {b}) V :=
  (cop_span_iff hV).2 fun q hq hb => (cop_span_iff hV).1 ha q hq
    ((per_mem (le_of_dvd (mem_pf.1 hq).2.1) _ _ h).2 hb)

lemma cop_span_mul {a b : 𝓞 K} {V : Ideal (𝓞 K)} :
    Cop (span {a * b}) V ↔ Cop (span {a}) V ∧ Cop (span {b}) V := by
  rw [← span_singleton_mul_span_singleton, cop_mul_left]

lemma span_ne_zero {a : 𝓞 K} (ha : a ≠ 0) : (span {a} : Ideal (𝓞 K)) ≠ 0 :=
  mt span_singleton_eq_bot.1 ha

/-- A partner: `s t` is principal with `t` prime to `W`. -/
lemma exists_partner {s W : Ideal (𝓞 K)} (hs : s ≠ 0) (hW : W ≠ 0) :
    ∃ (γ : 𝓞 K) (t : Ideal (𝓞 K)), γ ≠ 0 ∧ t ≠ 0 ∧ span {γ} = s * t ∧ Cop t W := by
  by_cases hW1 : W = 1
  · subst hW1
    obtain ⟨γ, hγs, hγ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
    obtain ⟨t, ht⟩ := dvd_span_singleton.2 hγs
    exact ⟨γ, t, hγ, right_ne_zero_of_mul (ht ▸ span_ne_zero hγ), ht, (cop_one_left t).symm⟩
  obtain ⟨γ, hγ⟩ := IsDedekindDomain.exists_sup_span_eq (I := s * W) (J := s)
    (dvd_iff_le.1 (dvd_mul_right _ _)) (mul_ne_zero hs hW)
  obtain ⟨t, ht⟩ : s ∣ span {γ} := dvd_iff_le.2 (hγ ▸ le_sup_right)
  have hcop : Cop t W := fun q hq h1 h2 => by
    have h3 : s * q ∣ span {γ} := by rw [ht]; exact mul_dvd_mul_left s h1
    have h4 : s ≤ s * q := hγ.symm.le.trans
      (sup_le (dvd_iff_le.1 (mul_dvd_mul_left s h2)) (dvd_iff_le.1 h3))
    have h5 : s * q ∣ s * 1 := by rw [mul_one]; exact dvd_iff_le.2 h4
    exact hq.not_dvd_one ((mul_dvd_mul_iff_left hs).1 h5)
  have ht0 : t ≠ 0 := fun e => by
    obtain ⟨q, hq, hd⟩ := exists_prime_dvd hW hW1
    exact hcop q hq (e ▸ dvd_zero q) hd
  refine ⟨γ, t, fun e => mul_ne_zero hs ht0 ?_, ht0, ht, hcop⟩
  rw [← ht, e]; exact span_singleton_eq_bot.2 rfl

/-- Choosing one representative per class. -/
lemma exists_sep (I : Ideal (𝓞 K)) (A : Finset (𝓞 K)) :
    ∃ R ⊆ A, Sep I R ∧ ∀ a ∈ A, InCos I R a := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp [Sep]⟩
  | insert a A _ ih =>
    obtain ⟨R, hRA, hR, hcov⟩ := ih
    by_cases h : InCos I R a
    · exact ⟨R, hRA.trans (subset_insert _ _), hR, forall_mem_insert _ _ _ |>.2 ⟨h, hcov⟩⟩
    · refine ⟨insert a R, insert_subset_insert _ hRA, fun r hr r' hr' e => ?_,
        forall_mem_insert _ _ _ |>.2 ⟨⟨a, mem_insert_self _ _, by simp⟩, fun b hb => ?_⟩⟩
      · rw [mem_insert] at hr hr'
        rcases hr with rfl | hr <;> rcases hr' with rfl | hr'
        · rfl
        · exact absurd ⟨r', hr', e⟩ h
        · exact absurd ⟨r, hr, by rw [← neg_sub]; exact I.neg_mem_iff.2 e⟩ h
        · exact hR r hr r' hr' e
      · obtain ⟨r, hr, e⟩ := hcov b hb
        exact ⟨r, mem_insert_of_mem hr, e⟩

namespace Detector

variable {G : Type*} [AddCommGroup G] [Fintype G] (D : Detector K G)

/-- `n` is a nonzero ideal prime to the excluded primes. -/
def Good (n : Ideal (𝓞 K)) : Prop := n ≠ 0 ∧ Cop n D.W

/-- Each fibre of `chi` has at most `N V ∏_{q ∣ V} (1 - 1/N q) / |G|` classes. -/
lemma card_fibre_le {ξ : G} {R : Finset (𝓞 K)} (hR : Sep D.V R)
    (hu : ∀ r ∈ R, Cop (span {r}) D.V ∧ D.chi r = ξ) :
    (#R : ℝ) * eu (pf D.V) ≤ 1 / Fintype.card G * nm D.V := by
  choose c hc using D.chi_surj
  set f : G × 𝓞 K → 𝓞 K := fun x => c x.1 * x.2
  have hf : ∀ x ∈ (univ : Finset G) ×ˢ R, Cop (span {f x}) D.V ∧ D.chi (f x) = x.1 + ξ := by
    rintro ⟨g, r⟩ hx
    obtain ⟨h1, h2⟩ := hu r (mem_product.1 hx).2
    exact ⟨cop_span_mul.2 ⟨(hc g).1, h1⟩, by simp only [f]; rw [D.chi_mul _ _ (hc g).1 h1,
      (hc g).2, h2]⟩
  have hsep : ∀ x ∈ (univ : Finset G) ×ˢ R, ∀ y ∈ (univ : Finset G) ×ˢ R,
      f x - f y ∈ D.V → x = y := by
    intro x hx y hy e
    have h1 : x.1 = y.1 := add_right_cancel
      ((hf x hx).2.symm.trans ((D.chi_congr _ _ (hf x hx).1 e).trans (hf y hy).2))
    obtain ⟨g, r⟩ := x
    obtain ⟨g', r'⟩ := y
    obtain rfl : g = g' := h1
    simp only [f, ← mul_sub, ← dvd_span_singleton, ← span_singleton_mul_span_singleton] at e
    rw [hR r (mem_product.1 hx).2 r' (mem_product.1 hy).2
      (dvd_span_singleton.1 (dvd_of_dvd_mul_of_disj D.V_ne_zero (hc g).1.symm e))]
  have h := card_units_le D.V_ne_zero (R := ((univ : Finset G) ×ˢ R).image f) ?_ ?_
  · rw [card_image_of_injOn fun x hx y hy e => hsep x hx y hy (by rw [e]; simp), card_product,
      card_univ] at h
    push_cast at h
    rw [one_div_mul_eq_div, le_div_iff₀' (by exact_mod_cast Fintype.card_pos)]
    linarith
  · intro u hu v hv e
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
    rw [hsep x hx y hy e]
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
    exact (hf x hx).1

/-- The ideals in one class of `det` are cut out by residue classes. -/
lemma cut (ξ : G) (F : Finset (Ideal (𝓞 K))) (hF : ∀ n ∈ F, D.Good n ∧ D.det n = ξ) :
    Cut D.V (1 / Fintype.card G) F := by
  intro s hs
  obtain ⟨γ, t, hγ, ht, hγt, htW⟩ := exists_partner hs D.W_ne_zero
  obtain ⟨α, u, _, hu, hαu, huW⟩ := exists_partner ht (mul_ne_zero hs D.W_ne_zero)
  have hus : Cop u s := fun q hq h h' => huW q hq h (h'.mul_right _)
  have huW' : Cop u D.W := fun q hq h h' => huW q hq h (h'.mul_left _)
  have husV : Cop u (s * D.V) := (cop_mul_left.2 ⟨hus.symm, (D.cop_of_cop u huW').symm⟩).symm
  have hsV := mul_ne_zero hs D.V_ne_zero
  -- `ε = α β / γ`
  have hcong : ∀ β β' ε ε', γ * ε = α * β → γ * ε' = α * β' →
      (ε - ε' ∈ D.V ↔ β - β' ∈ s * D.V) := fun β β' ε ε' h h' => by
    have e : s * t * span {ε - ε'} = t * u * span {β - β'} := by
      rw [← hγt, ← hαu, span_singleton_mul_span_singleton, span_singleton_mul_span_singleton,
        mul_sub, mul_sub, h, h']
    have e' : s * span {ε - ε'} = u * span {β - β'} :=
      mul_left_cancel₀ ht (by rw [← mul_assoc, mul_comm t s, e, mul_assoc])
    rw [← dvd_span_singleton, ← dvd_span_singleton, ← mul_dvd_mul_iff_left hs, e']
    exact ⟨dvd_of_dvd_mul_of_disj hsV husV.symm, fun h => h.mul_left _⟩
  set P : 𝓞 K → Prop := fun β => ∃ ε, γ * ε = α * β ∧ Cop (span {ε}) D.V ∧ D.chi ε = ξ + D.det u
  have hP : ∀ β β', P β → β - β' ∈ s * D.V → P β' := by
    rintro β β' ⟨ε, hε, hc, hχ⟩ hd
    obtain ⟨δ, hδ⟩ : γ ∣ α * (β - β') := by
      rw [← span_singleton_dvd_span_singleton_iff_dvd, hγt,
        ← span_singleton_mul_span_singleton, hαu]
      rw [mul_comm s t, mul_assoc]
      exact mul_dvd_mul_left t (((dvd_mul_right s D.V).trans (dvd_span_singleton.2 hd)).mul_left u)
    have hε' : γ * (ε - δ) = α * β' := by rw [mul_sub, hε, ← hδ]; ring
    have := (hcong _ _ _ _ hε hε').2 hd
    exact ⟨ε - δ, hε', cop_of_sub_mem D.V_ne_zero hc this,
      (D.chi_congr _ _ hc this).symm.trans hχ⟩
  obtain ⟨R, hRA, hR, hcov⟩ := exists_sep (s * D.V)
    (({x ∈ cube K (absNorm (s * D.V)) | P (pt 0 x)}).image (pt 0))
  have hRP : ∀ r ∈ R, P r := fun r hr => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (hRA hr); exact (mem_filter.1 hx).2
  refine ⟨R, hR, ?_, fun n hn β hβ => ?_⟩
  · choose! ε hε using hRP
    have hsep : ∀ r ∈ R, ∀ r' ∈ R, ε r - ε r' ∈ D.V → r = r' := fun r hr r' hr' e =>
      hR r hr r' hr' ((hcong _ _ _ _ (hε r hr).1 (hε r' hr').1).1 e)
    have := D.card_fibre_le (ξ := ξ + D.det u) (R := R.image ε)
      (fun a ha b hb e => by
        obtain ⟨r, hr, rfl⟩ := mem_image.1 ha
        obtain ⟨r', hr', rfl⟩ := mem_image.1 hb
        rw [hsep r hr r' hr' e])
      (fun a ha => by obtain ⟨r, hr, rfl⟩ := mem_image.1 ha; exact (hε r hr).2)
    rwa [card_image_of_injOn fun r hr r' hr' e => hsep r hr r' hr' (by rw [e]; simp)] at this
  · obtain ⟨⟨hn0, hnW⟩, rfl⟩ := hF n hn
    have e : span {α * β} = span {γ} * (n * u) := by
      rw [← span_singleton_mul_span_singleton, hαu, hβ, hγt]; ring
    obtain ⟨ε, hε⟩ : γ ∣ α * β := span_singleton_dvd_span_singleton_iff_dvd.1 ⟨_, e⟩
    rw [hε, ← span_singleton_mul_span_singleton] at e
    have e' := mul_left_cancel₀ (span_ne_zero hγ) e
    have hnu : Cop (span {ε}) D.W := e' ▸ cop_mul_left.2 ⟨hnW, huW'⟩
    have hPβ : P β := ⟨ε, hε.symm, D.cop_of_cop _ hnu, by
      rw [← D.det_span ε (e' ▸ mul_ne_zero hn0 hu) hnu, e', D.det_mul n u hn0 hu hnW huW']⟩
    obtain ⟨x, hx, hxβ⟩ := exists_pt hsV 0 β
    have hxβ' : β - pt 0 x ∈ s * D.V := by rw [← neg_sub]; exact neg_mem hxβ
    obtain ⟨r, hr, hxr⟩ := hcov _ (mem_image_of_mem _ (mem_filter.2 ⟨hx, hP _ _ hPβ hxβ'⟩))
    exact ⟨r, hr, by rw [← sub_add_sub_cancel]; exact add_mem hxβ' hxr⟩

end Detector

end

end QuaternionKernel.Ideals
