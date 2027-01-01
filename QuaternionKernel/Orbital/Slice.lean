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

public import QuaternionKernel.Orbital.Cover

/-!
# Counting conjugates along flats from one base point

For each element `g i` and each parameter `p` of its flat `pt i`, choose `h ∈ St` with
`h o` near `pt i p`. The conjugates `h⁻¹ g i h` are pairwise distinct.
-/

@[expose] public section

namespace QuaternionKernel.Orbital

theorem conj_of_conj_eq {Γ : Type} [Group Γ] {u u' g g' : Γ}
    (e : u⁻¹ * g * u = u'⁻¹ * g' * u') : u' * u⁻¹ * g * (u' * u⁻¹)⁻¹ = g' := by
  calc _ = u' * (u⁻¹ * g * u) * u'⁻¹ := by group
    _ = u' * (u'⁻¹ * g' * u') * u'⁻¹ := by rw [e]
    _ = g' := by group

/-- The abstract form of Lemma 17 for one base point `o`. -/
theorem exists_mass_on_slice {Γ X ι β : Type} [Group Γ] [MulAction Γ X] [Fintype ι]
    (d : ι → X → X → ℝ) (htri : ∀ w x y z, d w x z ≤ d w x y + d w y z)
    (hcomm : ∀ w x y, d w x y = d w y x) (hinv : ∀ w (h : Γ) x y, d w (h • x) (h • y) = d w x y)
    (o : X) (St : Γ → Prop) (hSt : ∀ h h', St h → St h' → St (h' * h⁻¹))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hcov : ∀ x, ∃ h, St h ∧ ∀ w, d w (h • o) x ≤ ρ)
    (I : Finset β) (g : β → Γ) (pt : β → (ι → ℝ) → X)
    (hpt : ∀ i ∈ I, ∀ w p q, d w (pt i p) (pt i q) = |p w - q w|)
    (hdist : ∀ i ∈ I, ∀ i' ∈ I, ∀ h, St h → h * g i * h⁻¹ = g i' → i = i')
    (Λ : Set (ι → ℝ))
    (hshift : ∀ i ∈ I, ∀ h, St h → h * g i * h⁻¹ = g i →
      ∃ l ∈ Λ, ∀ p, h • pt i p = pt i (p + l))
    (P : Finset (ι → ℝ)) (hP : Separated Λ (2 * ρ) P) (μ : Γ → ℝ) (κ : ℝ)
    (hκ : ∀ i ∈ I, ∀ h, St h → ∀ p, (∀ w, d w (h • o) (pt i p) ≤ ρ) → κ ≤ μ (h⁻¹ * g i * h)) :
    ∃ E : Finset Γ, (∀ e ∈ E, ∃ i ∈ I, ∃ h, St h ∧ e = h⁻¹ * g i * h) ∧
      I.card * P.card * κ ≤ ∑ e ∈ E, μ e := by
  classical
  choose h hh hr using hcov
  let e : β × (ι → ℝ) → Γ := fun a => (h (pt a.1 a.2))⁻¹ * g a.1 * h (pt a.1 a.2)
  have hinj : Set.InjOn e (I ×ˢ P : Finset _) := by
    rintro ⟨i, p⟩ ha ⟨i', q⟩ ha' he
    obtain ⟨hi, hp⟩ := Finset.mem_product.1 ha
    obtain ⟨hi', hq⟩ := Finset.mem_product.1 ha'
    set u := h (pt i p)
    set u' := h (pt i' q)
    have r1 : ∀ w, d w (u • o) (pt i p) ≤ ρ := hr _
    have r2 : ∀ w, d w (u' • o) (pt i' q) ≤ ρ := hr _
    have hs : St (u' * u⁻¹) := hSt u u' (hh _) (hh _)
    have hc := conj_of_conj_eq (u := u) (u' := u') he
    obtain rfl := hdist i hi i' hi' _ hs hc
    obtain ⟨l, hl, hsh⟩ := hshift i hi _ hs hc
    have hx : (u' * u⁻¹) • u • o = u' • o := by rw [smul_smul, inv_mul_cancel_right]
    obtain rfl : q = p := by
      by_contra hne
      refine (hP q hq p hp hne l hl).not_ge ((pi_norm_le_iff_of_nonneg (by linarith)).2
        fun w => ?_)
      have t1 := htri w (pt i q) (u' • o) (pt i (p + l))
      have t2 := hinv w (u' * u⁻¹) (u • o) (pt i p)
      rw [hpt i hi, hcomm w _ (u' • o), Pi.add_apply] at t1
      rw [hx, hsh] at t2
      rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, sub_sub]
      linarith [r1 w, r2 w]
    rfl
  refine ⟨(I ×ˢ P).image e, fun e' he' => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he'
    exact ⟨a.1, (Finset.mem_product.1 ha).1, _, hh _, rfl⟩
  rw [Finset.sum_image hinj]
  calc (I.card : ℝ) * P.card * κ = ∑ _a ∈ I ×ˢ P, κ := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ _ := Finset.sum_le_sum fun a ha => hκ _ (Finset.mem_product.1 ha).1 _ (hh _) _ (hr _)

end QuaternionKernel.Orbital
