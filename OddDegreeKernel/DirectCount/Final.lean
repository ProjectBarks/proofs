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

public import OddDegreeKernel.DirectCount.Fixed
public import OddDegreeKernel.Density.Dens
public import OddDegreeKernel.Forms.Encode
import all OddDegreeKernel.DirectCount.Fixed
import all OddDegreeKernel.Density.Dens
import all OddDegreeKernel.Forms.Encode

/-! # The upper bound for bad members by a cell count in SL_n(Z) -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.A

open Matrix Finset Filter Inputs Inputs.BB

noncomputable section

variable {n : ℕ}

open DirectPart.K (GZ GQ mz mz_mul mz_one det_mz)

/-- The inner part of `CuspCount`. -/
def CuspHyp (n : ℕ) (θ : ℝ) : Prop :=
  ∀ ν : ℕ, 1 ≤ ν → ν ≤ rk n → ∀ κ : ℤ, κ ≠ 0 → ∀ C ε : ℝ, 0 < ε →
    ∃ K : ℝ, ∀ᶠ X in atTop, ∀ al : ℕ → ℝ,
      (∀ i < ν, 1 ≤ al i) → (∀ i, i + 1 < ν → al (i + 1) ≤ al i) →
      ∀ S : Finset (Mat n ℤ),
        (∀ M ∈ S, M.IsSymm ∧ M.det = κ ∧
          (∀ i j : Fin n, |(M i j : ℝ)| ≤ C * (cuspScale n ν al i * cuspScale n ν al j * X)) ∧
          Admissible (castM ℚ (Anu n ν)) (castM ℚ M)) →
        S.card * ∏ i ∈ Finset.range ν, (al i ^ (n - 2 - 2 * i))⁻¹ ≤
          K * X ^ ((pairs n : ℝ) + ε) * al 0 ^ (-θ)

lemma exists_pairBound (hdeg : Deg n) {θ : ℝ} (hθ : 0 < θ) (hcusp : CuspHyp n θ)
    {A B₀ : Mat n ℤ} (hA : Unimod A) (hB : Unimod B₀) : ∃ CP, PairBound A B₀ CP := by
  have side : ∀ {A : Mat n ℤ}, Unimod A → ∃ Z : Side n, Z.A = A ∧ Z.Cusp (θ / 2) := by
    intro A hA
    obtain ⟨ν, hν, H, hH1, hH⟩ := LayerPart.Reps.exists_anu hdeg.1 hA
    obtain ⟨Z, hZ⟩ := exists_side hdeg.1 hA hν hH1 hH
    refine ⟨Z, hZ, cuspFor _ Z.S.le Z.S.d0 ?_⟩
    rwa [mul_div_cancel₀ _ two_ne_zero]
  obtain ⟨Z, rfl, hZ⟩ := side hA
  obtain ⟨W, rfl, hW⟩ := side hB
  exact pairBound hdeg (by have := hdeg.2; omega) Z W (half_pos hθ) hZ hW

/-- The conclusion for one form. -/
def FormBound (A : Mat n ℤ) (Rep : Finset (Mat n ℤ)) (CA : ℝ) : Prop :=
  ∀ (q : ℕ) (Φ : Finset (Mat n (ZMod q))) (V : ℝ), q ≠ 0 → 0 < V → Stable A Φ →
    (∀ B₀ ∈ Rep, DirectPart.K.dens (Ev B₀ Φ) ≤ V) → ∀ᶠ X in atTop, ∀ S : Finset (Mat n ℤ),
      (∀ B ∈ S, Pt A Φ X B) → Set.InjOn (fun B => (A.adjugate * B).charpoly) S →
        (S.card : ℝ) ≤ CA * (V * X ^ pairs n)

lemma exists_formBound (hdeg : Deg n) {θ : ℝ} (hθ : 0 < θ) (hcusp : CuspHyp n θ)
    {A : Mat n ℤ} (hA : Unimod A) (Rep : Finset (Mat n ℤ)) (hRep : ∀ B ∈ Rep, Unimod B)
    (hcov : ∀ B : Mat n ℤ, Unimod B → ∃ B' ∈ Rep, ∃ γ : Mat n ℤ, γ.det = 1 ∧ pb γ B' = B) :
    ∃ CA, FormBound A Rep CA := by
  classical
  choose! CP hCP using fun B hB => exists_pairBound hdeg hθ hcusp hA (hRep B hB)

  refine ⟨∑ B ∈ Rep, CP B, fun q Φ V hq hV hΦ hd => ?_⟩
  filter_upwards [Rep.eventually_all.2 fun B hB => hCP B hB q Φ V hq hV hΦ (hd B hB)]
    with X hX S hS hinj
  have : ∀ B ∈ S, ∃ (B' : Mat n ℤ) (γ : GZ n), B' ∈ Rep ∧ pb (mz γ) B' = B := fun B hB => by
    obtain ⟨B', h, γ, h1, h2⟩ := hcov B (hS B hB).1
    exact ⟨B', mkZ γ h1, h, h2⟩
  choose! f g hf hg using this
  rw [sum_mul, card_eq_sum_card_fiberwise hf, Nat.cast_sum]
  refine sum_le_sum fun B₀ hB₀ => ?_
  have hm : ∀ B ∈ S.filter fun B => f B = B₀, B ∈ S ∧ pb (mz (g B)) B₀ = B := fun B h => by
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    exact ⟨h1, h2 ▸ hg B h1⟩
  have hcp : ∀ B ∈ S.filter fun B => f B = B₀, cp A B₀ (g B) = (A.adjugate * B).charpoly :=
    fun B h => by rw [cp, (hm B h).2]
  rw [← card_image_of_injOn (f := g) fun B h B' h' e =>
    hinj (hm B h).1 (hm B' h').1 ((hcp B h).symm.trans ((congrArg (cp A B₀) e).trans (hcp B' h')))]
  refine hX B₀ hB₀ _ (fun γ hγ => ?_) fun γ hγ γ' hγ' e => ?_
  · obtain ⟨B, h, rfl⟩ := mem_image.1 hγ
    rw [(hm B h).2]; exact hS B (hm B h).1
  · obtain ⟨B, h, rfl⟩ := mem_image.1 (mem_coe.1 hγ)
    obtain ⟨B', h', rfl⟩ := mem_image.1 (mem_coe.1 hγ')
    rw [hinj (hm B h).1 (hm B' h').1 ((hcp B h).symm.trans (e.trans (hcp B' h')))]

open LayerPart.Density (Phi q_pos stable_Phi) in
lemma badBound_aux {r : ℕ} (hr : 2 ≤ r) (hdeg : Deg (2 * r + 1))
    (hc : CuspCount (2 * r + 1)) : BadBound (2 * r + 1) := by
  obtain ⟨θc, hθc, hcusp⟩ := hc
  obtain ⟨Rep, hRep, hcov⟩ := LayerPart.Reps.exists_reps hdeg.1
  obtain ⟨η₀, hη₀, hroots⟩ := exists_roots hdeg.1 hdeg.2 (τ := 1 / 8) (by norm_num) (by norm_num)
  choose! CA hCA using fun A hA => exists_formBound hdeg hθc hcusp (hRep A hA) Rep hRep hcov
  refine ⟨η₀, hη₀, fun η _ hη => ⟨(∑ A ∈ Rep, CA A) * max (DirectPart.D.cst r : ℝ) 1, 1 / 2,
    by norm_num, by norm_num, fun R F => ?_⟩⟩
  have hv := vol_pos F
  have hW : 0 < max (DirectPart.D.cst r : ℝ) 1 * (1 / 2) ^ R.Qv.card * F.vol := by positivity
  have hall := Rep.eventually_all.2 fun A hA =>
    hCA A hA (DirectPart.D.qq F) (Phi F A) _ (q_pos F).ne' hW
      (fun _ _ _ hg hB h => stable_Phi (hRep A hA) hg hB h) fun B hB =>
        (DirectPart.D.dens_ev_le hr F (hRep A hA) (hRep B hB)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hv.le)
  filter_upwards [hall, hroots η hη] with X hX hrs S hS
  refine (card_le_sum (n := 2 * r + 1) F.fits.1 Rep S (fun A => Pt A (Phi F A) X)
    (fun A => CA A * (max (DirectPart.D.cst r : ℝ) 1 * (1 / 2) ^ R.Qv.card * F.vol *
      X ^ pairs (2 * r + 1))) (fun g hg => ?_) hX).trans (le_of_eq ?_)
  · obtain ⟨h1, h2, h3⟩ := hS g hg
    obtain ⟨A₀, B₀, hA₀, hB₀, hcd, hf, hadm⟩ := LayerPart.Enc.exists_pair hr F h1 h2 h3
    obtain ⟨A, hA, γ, hγ, hγA⟩ := hcov A₀ hA₀
    obtain ⟨B, u1, u2, hc, u3⟩ := LayerPart.Enc.move_pair F hA₀ hB₀ hcd hf hadm hγ hγA
    obtain ⟨ρ, hr1, hr2, -⟩ := hrs _ h2.region
    exact ⟨h2.deg, A, hA, B, ⟨u1, u2, u3, ρ, hr1, by rw [hc, hr2]⟩, hc⟩
  · rw [← sum_mul]; ring

end

end DirectPart.A
