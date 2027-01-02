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

public import ThinPart.OrbitGeom.Orbits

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

/-! # Fixed cosets in a subgroup of the normalizer

Let `Λ` be a subgroup of `G` meeting the normalizer `normz r` in at most `I` cosets. If the
powers `t i ^ e` lie in `Λ` and fix at most `m` cosets of `Γ ⊓ Λ` in `Λ`, then inside one
orbit of the normalizer there are at most `I m` orbits of `Γ`. -/

variable {A : Amb} {P : Arith A} {N : ℕ}

/-- At most `m` cosets `δ K` meet `X`. -/
def SepLe (X : Set A.G) (K : Subgroup A.G) (m : ℝ) : Prop :=
  ∀ H : Finset A.G, (∀ δ ∈ H, δ ∈ X) → (∀ δ ∈ H, ∀ ε ∈ H, δ⁻¹ * ε ∈ K → δ = ε) →
    (H.card : ℝ) ≤ m

theorem fixLe_iff_sepLe {ι : Type} (r : Rat P) (t : ι → P.Γ) (m : ℝ) :
    FixLe r t m ↔ SepLe (fixSet r t) P.Γ m := Iff.rfl

/-- The elements `δ ∈ Λ` such that the coset `δ (Γ ⊓ Λ)` is fixed by the powers `t i ^ e`. -/
def fixIn {ι : Type} (Λ : Subgroup A.G) (e : ℕ) (t : ι → P.Γ) : Set A.G :=
  {δ | δ ∈ Λ ∧ ∀ i, δ⁻¹ * (t i : A.G) ^ e * δ ∈ P.Γ ⊓ Λ}

/-- Counting objects through a map into cosets. -/
theorem SepLe.card_le {α : Type} {X : Set A.G} {K : Subgroup A.G} {m : ℝ} (h : SepLe X K m)
    (H : Finset α) (f : α → A.G) (hf : ∀ a ∈ H, f a ∈ X)
    (hsep : ∀ a ∈ H, ∀ b ∈ H, (f a)⁻¹ * f b ∈ K → a = b) : (H.card : ℝ) ≤ m := by
  rw [← card_image_of_injOn (f := f) fun a ha b hb e =>
    hsep a ha b hb (by rw [e, inv_mul_cancel]; exact one_mem _)]
  refine h _ (forall_mem_image.2 hf) ?_
  simp only [forall_mem_image]
  exact fun a ha b hb e => congrArg f (hsep a ha b hb e)

/-- **Reduction to a subgroup of the normalizer.** -/
theorem OrbLe.of_subgroup {r : Rat P} {W : EFam P.D N P.Γ → Prop} {R I m : ℝ}
    (Λ : Subgroup A.G) (e : ℕ) (hI0 : 0 ≤ I) (hm0 : 0 ≤ m) (hI : SepLe (normz r) Λ I)
    (he : ∀ t, W t → ∀ i, (t i : A.G) ^ e ∈ Λ)
    (hm : ∀ t, W t → RichFam P.ck r.σ t → (famSet t R).Nonempty →
      SepLe (fixIn Λ e t) (P.Γ ⊓ Λ) m) : OrbLe r W R (I * m) := by
  intro H hH hsep hc
  rcases H.eq_empty_or_nonempty with rfl | ⟨t₀, h₀⟩
  · rw [card_empty, Nat.cast_zero]; positivity
  let δ : EFam P.D N P.Γ → A.G := fun t =>
    if h : ∃ δ ∈ normz r, ConjBy δ t₀ t then h.choose else 1
  have hδ : ∀ t ∈ H, δ t ∈ normz r ∧ ConjBy (δ t) t₀ t := fun t ht => by
    simp only [δ, dite_eq_left (hc t₀ h₀ t ht)]; exact (hc t₀ h₀ t ht).choose_spec
  have hcj : ∀ s ∈ H, ∀ t ∈ H, ConjBy (δ t * (δ s)⁻¹) s t := fun s hs t ht =>
    (hδ s hs).2.inv.trans (hδ t ht).2
  let cls : EFam P.D N P.Γ → A.G ⧸ Λ := fun t => ((δ t)⁻¹ : A.G)
  have hcls : ∀ s t, cls s = cls t ↔ δ t * (δ s)⁻¹ ∈ Λ := fun s t => by
    simp only [cls, QuotientGroup.eq, inv_inv]
    exact ⟨fun h => by simpa using inv_mem h, fun h => by simpa using inv_mem h⟩
  let rep : A.G ⧸ Λ → EFam P.D N P.Γ := fun q =>
    if h : ∃ t ∈ H, cls t = q then h.choose else t₀
  have hrep : ∀ t ∈ H, rep (cls t) ∈ H ∧ cls (rep (cls t)) = cls t := fun t ht => by
    have h : ∃ s ∈ H, cls s = cls t := ⟨t, ht, rfl⟩
    simp only [rep, dite_eq_left h]; exact h.choose_spec
  have hcard : ((H.image cls).card : ℝ) ≤ I := by
    refine hI.card_le _ (fun q => (δ (rep q))⁻¹) (fun q hq => ?_) fun q hq q' hq' e => ?_
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hq
      exact inv_mem (hδ _ (hrep t ht).1).1
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hq
      obtain ⟨t', ht', rfl⟩ := mem_image.1 hq'
      rw [← (hrep t ht).2, ← (hrep t' ht').2]
      exact QuotientGroup.eq.2 e
  calc (H.card : ℝ) = ∑ q ∈ H.image cls, ((H.filter fun t => cls t = q).card : ℝ) := by
        rw [card_eq_sum_card_image cls H]; push_cast; rfl
    _ ≤ ∑ _q ∈ H.image cls, m := sum_le_sum fun q hq => ?_
    _ = (H.image cls).card * m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ I * m := mul_le_mul_of_nonneg_right hcard hm0
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hq
  obtain ⟨hs, hsc⟩ := hrep u hu
  set s := rep (cls u)
  obtain ⟨hW, hr, hne⟩ := hH s hs
  refine (hm s hW hr hne).card_le _ (fun t => δ s * (δ t)⁻¹) (fun t ht => ?_)
    fun t ht t' ht' e' => ?_
  · obtain ⟨ht, htc⟩ := mem_filter.1 ht
    have hΛ : δ t * (δ s)⁻¹ ∈ Λ := (hcls s t).1 (hsc.trans htc.symm)
    refine ⟨by simpa using inv_mem hΛ, fun i => ?_⟩
    rw [show δ s * (δ t)⁻¹ = (δ t * (δ s)⁻¹)⁻¹ by group, inv_inv]
    refine Subgroup.mem_inf.2 ⟨?_, Λ.mul_mem (Λ.mul_mem hΛ (he s hW i)) (Λ.inv_mem hΛ)⟩
    rw [← conj_pow, hcj s hs t ht i]
    exact pow_mem (t i).2 e
  · have ht := (mem_filter.1 ht).1
    have ht' := (mem_filter.1 ht').1
    have hΓ : δ t * (δ t')⁻¹ ∈ P.Γ := by simpa [mul_assoc] using e'.1
    exact (hsep t' ht' t ht ⟨_, hΓ⟩ (funext fun i => Subtype.ext (hcj t' ht' t ht i))).symm

end

end OrbitGeom
