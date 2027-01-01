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

public import OddDegreeKernel.Shell.Reg

/-! # Separated points in the coordinates of real embeddings -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sh

noncomputable section

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem Inputs

variable {n : ℕ} {L : Type} [Field L] [NumberField L]

/-- The place of a real embedding. -/
def plc (σ : L →+* ℝ) : InfinitePlace L := InfinitePlace.mk (Complex.ofRealHom.comp σ)

theorem plc_apply (σ : L →+* ℝ) (x : L) : plc σ x = |σ x| := by
  rw [plc, InfinitePlace.apply]; simp

theorem conj_plc (σ : L →+* ℝ) :
    ComplexEmbedding.conjugate (Complex.ofRealHom.comp σ) = Complex.ofRealHom.comp σ := by
  ext x; simp

theorem mult_plc (σ : L →+* ℝ) : (plc σ).mult = 1 :=
  (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 (conj_plc σ))).mult_eq_one

theorem plc_bij (hL : Module.finrank ℚ L = n) {σ : Fin n → L →+* ℝ} {t : L}
    (ht : Function.Injective fun i ↦ σ i t) : Function.Bijective fun i ↦ plc (σ i) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j e ↦ ht ?_, ?_⟩
  · have e' : Complex.ofRealHom.comp (σ i) = Complex.ofRealHom.comp (σ j) := by
      rcases InfinitePlace.mk_eq_iff.1 e with e | e
      · exact e
      · rwa [conj_plc] at e
    have : ((σ i t : ℝ) : ℂ) = σ j t := RingHom.congr_fun e' t
    exact Complex.ofReal_injective this
  · refine le_antisymm (Fintype.card_le_of_injective (fun i ↦ plc (σ i)) fun i j e ↦ ht ?_) ?_
    · have e' : Complex.ofRealHom.comp (σ i) = Complex.ofRealHom.comp (σ j) := by
        rcases InfinitePlace.mk_eq_iff.1 e with e | e
        · exact e
        · rwa [conj_plc] at e
      have : ((σ i t : ℝ) : ℂ) = σ j t := RingHom.congr_fun e' t
      exact Complex.ofReal_injective this
    · rw [Fintype.card_fin, ← hL, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        ← InfinitePlace.card_add_two_mul_card_eq_rank]
      omega

open scoped Classical in
/-- `exists_sep` in the coordinates given by `n` distinct real embeddings. -/
theorem exists_sep_co (n : ℕ) (r : ℝ) (hr : 0 ≤ r) : ∃ c : ℝ, 0 < c ∧
    ∀ (L : Type) [Field L] [NumberField L], Module.finrank ℚ L = n → Odd n →
      ∀ (σ : Fin n → L →+* ℝ) (t : L), (Function.Injective fun i ↦ σ i t) →
      ∀ U : Subgroup (𝓞 L)ˣ, (∀ u ∈ U, NormOne u) →
      ∀ (κ : Type) [Fintype κ] (s : κ → (𝓞 L)ˣ), (∀ i, NormOne (s i)) →
        (∀ i j, (s i)⁻¹ * s j ∈ U → i = j) →
      ∃ P : Finset (Fin n → ℝ), c * Fintype.card κ * regulator L ≤ P.card ∧
        (∀ p ∈ P, ∑ i, p i = 0) ∧
        ∀ p ∈ P, ∀ q ∈ P, ∀ u ∈ U,
          (∀ i, |p i - q i - Real.log (σ i ((u : 𝓞 L) : L))| ≤ r) → p = q := by
  obtain ⟨c, hc, H⟩ := exists_sep n r hr
  refine ⟨c, hc, fun L _ _ hL hodd σ t ht U hU κ _ s hs hinj ↦ ?_⟩
  obtain ⟨P, hP, hS⟩ := H L hL hodd U hU κ s hs hinj
  let e := Equiv.ofBijective _ (plc_bij hL ht)
  let co : logSpace L → Fin n → ℝ := fun p i ↦ ext3 p (plc (σ i))
  have hext : ∀ (z : logSpace L) (v : {w : InfinitePlace L // w ≠ w₀}), ext3 z v.1 = z v :=
    fun z v ↦ dif_pos v.2
  have hm : ∀ w : InfinitePlace L, w.mult = 1 := fun w ↦ by
    obtain ⟨i, rfl⟩ := e.surjective w; exact mult_plc _
  have hco : Function.Injective co := fun p q h ↦ funext fun v ↦ by
    obtain ⟨i, hi⟩ := e.surjective v.1
    rw [← hext p, ← hext q, ← hi]; exact congrFun h i
  refine ⟨P.image co, by rwa [Finset.card_image_of_injective _ hco], ?_, ?_⟩
  · intro p hp
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hp
    exact (e.sum_comp (ext3 p)).trans (sum_ext3 p)
  · intro p hp q hq u hu h
    obtain ⟨p, hp1, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q, hq1, rfl⟩ := Finset.mem_image.1 hq
    refine congrArg co (hS p hp1 q hq1 u hu fun v ↦ ?_)
    obtain ⟨i, hi⟩ := e.surjective v.1
    rw [← hext p, ← hext q, ← hext (lg u), ← hi]
    change |co p i - co q i - ext3 (logEmbedding L (Additive.ofMul u)) (plc (σ i))| ≤ r
    rw [ext3_log hm, plc_apply, Real.log_abs]
    exact h i

end

end LayerPart.Sh
