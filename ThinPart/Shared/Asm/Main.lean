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

public import ThinPart.Shared.Asm.Kit

@[expose] public section

set_option linter.all false

/-! # `ShellC` from a construction of kits -/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Asm

open Matrix Finset Real NumberField ThinPart
open GapTheory.Lat (lieLat)
open LevelTheory (logN)
open LevelTheory.Sh (Shell ShellC)
open LieArith (TorOf SF)
open WeightModel.HW (nn can Fit)

noncomputable section

/-- A construction of kits over the model compatible with the Lie lattice. -/
def KitC (A : Amb) : Prop :=
  ∃ (e₀ p₀ : ℕ) (c : ℝ), 0 < e₀ ∧ 0 ≤ c ∧
    ∀ (P : Arith A) (r : Rat P) (γ : P.Γ) (G : TorOf r γ) (z : Fin G.S.r → (SF (r.σ γ))ˣ)
      (b : 𝓞 P.k), b ≠ 0 → Fit ((can G.C).twist z) (lieLat r) b →
      Nonempty (Kit r (SF (r.σ γ)) (nn G.S) G.S.r e₀ p₀ (c * bud (SF (r.σ γ)) b))

theorem arith {u l c c₁ C₁ C₂ C₃ d q lb la lL E : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (hc₁ : 0 ≤ c₁) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hb : lb ≤ C₁ * u) (ha : la ≤ C₂ * u) (hL : lL ≤ C₃ * u + d * l) {deg : ℝ} (hdeg : deg ≤ u)
    (hE : E = c * (lb + deg + lL)) :
    let E' := (C₂ + 2 * (c * (C₁ + 1 + C₃)) + c₁ * (C₂ + 3 * (c * (C₁ + 1 + C₃)) + q)) * u +
      (2 * (c * d) + c₁ * (3 * (c * d) + 1)) * l
    la + E + E ≤ E' ∧ c₁ * (la + E + E + E + q * u + l) ≤ E' ∧ E ≤ E' := by
  intro E'
  have e1 : E ≤ c * (C₁ + 1 + C₃) * u + c * d * l := by
    rw [hE]; nlinarith [mul_le_mul_of_nonneg_left (show lb + deg + lL ≤ C₁ * u + u + (C₃ * u + d * l) by linarith) hc]
  have e2 : 0 ≤ c * (C₁ + 1 + C₃) * u + c * d * l := by positivity
  have e3 : 0 ≤ c₁ * (C₂ + 3 * (c * (C₁ + 1 + C₃)) + q) * u + c₁ * (3 * (c * d) + 1) * l := by
    positivity
  have e4 : c₁ * (la + E + E + E + q * u + l) ≤
      c₁ * (C₂ + 3 * (c * (C₁ + 1 + C₃)) + q) * u + c₁ * (3 * (c * d) + 1) * l := by
    have := mul_le_mul_of_nonneg_left (show la + E + E + E + q * u + l ≤
      C₂ * u + 3 * (c * (C₁ + 1 + C₃) * u + c * d * l) + q * u + l by linarith) hc₁
    linarith
  have e5 : E' = C₂ * u + 2 * (c * (C₁ + 1 + C₃) * u + c * d * l) +
      (c₁ * (C₂ + 3 * (c * (C₁ + 1 + C₃)) + q) * u + c₁ * (3 * (c * d) + 1) * l) := by
    simp only [E']; ring
  have e6 : 0 ≤ C₂ * u := by positivity
  rw [e5]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **`ShellC` from kits.** -/
theorem shellC_of_kit {A : Amb} (h : KitC A) : ShellC A := by
  obtain ⟨e₀, p₀, c, he₀, hc, H⟩ := h
  obtain ⟨C₁, h₁, H₁⟩ := WeightModel.HW.coreModel A
  obtain ⟨C₂, h₂, H₂⟩ := GapTheory.Lat.exists_hasMod A
  obtain ⟨N, hN⟩ := WeightModel.HW.exists_bnd A.n
  obtain ⟨f, p₁, c₁, hf, hc₁, H₃⟩ := GapTheory.Flt.filtC N A.n A.n.factorial
  let d : ℝ := A.n.factorial
  let q : ℝ := 1 + log (max p₀ p₁).factorial
  have h₃ := LieArith.discC_nonneg A.n
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hq : 0 ≤ q := add_nonneg zero_le_one (log_natCast_nonneg _)
  let C₃ := LieArith.discC A.n
  refine ⟨GapTheory.Lat.regProbe A, e₀ * f * e₀, max p₀ p₁,
    C₂ + 2 * (c * (C₁ + 1 + C₃)) + c₁ * (C₂ + 3 * (c * (C₁ + 1 + C₃)) + q),
    2 * (c * d) + c₁ * (3 * (c * d) + 1), by positivity, by positivity, by positivity, ?_⟩
  rintro P r s R hR hs ⟨x, hx, hseen⟩
  let γ := s (0 : Fin 1)
  have hx : A.disp γ x ≤ R := hx _
  obtain ⟨G, -⟩ := LieArith.regTest_rat r γ hs
  obtain ⟨z, b, hb, hbE, hfit⟩ := H₁ P r γ G R x hR hx hseen
  obtain ⟨a, -, -, ha, -, haE, -, -, -, hoff⟩ := H₂ P r γ R x hR ⟨G⟩ hx hseen
  obtain ⟨K⟩ := H P r γ G z b hb hfit
  have hD : G.S.r + G.S.m ≤ A.n := G.R.card_eq.trans_le (GapTheory.dim_le_n P)
  have hdeg := LieArith.finrank_SF_le G
  have hl : 0 ≤ log P.dsc := log_nonneg P.one_le_dsc
  have hdeg1 : P.deg ≤ R + P.deg := by linarith
  have hdeg0 : 0 ≤ P.deg := Nat.cast_nonneg _
  have hL : log (LieArith.dsc (SF (r.σ γ))) ≤ C₃ * (R + P.deg) + d * log P.dsc := by
    rw [LieArith.log_dsc_eq (k := P.k)]
    exact add_le_add (LieArith.log_relDisc_le_of_displ G hR hx)
      (mul_le_mul_of_nonneg_right (by simp only [d]; exact_mod_cast hdeg) hl)
  obtain ⟨g1, g2, g3⟩ := arith (by linarith) hl hc hc₁ h₁ h₂ h₃ hd hq hbE haE hL hdeg1 rfl
  have hab : a * K.C.b ≠ 0 := mul_ne_zero ha K.C.b_ne
  have ha' : a * K.C.b * K.m ≠ 0 := mul_ne_zero hab K.m_ne
  have hla : logN (a * K.C.b * K.m) ≤
      logN a + c * bud (SF (r.σ γ)) b + c * bud (SF (r.σ γ)) b := by
    rw [logN_mul hab K.m_ne, logN_mul ha K.C.b_ne]; linarith [K.b_le, K.m_le]
  have hoff' : ∀ v : Plc P.k, a * K.C.b * K.m ∉ v.asIdeal → K.C.b ∉ v.asIdeal ∧
      K.m ∉ v.asIdeal ∧ SelfDualAt (lieLat r) v P.ck ∧ r.EndAt (lieLat r) v := fun v hv =>
    have hv' : a * K.C.b ∉ v.asIdeal := fun h => hv (v.asIdeal.mul_mem_right _ h)
    ⟨fun h => hv' (v.asIdeal.mul_mem_left _ h), fun h => hv (v.asIdeal.mul_mem_left _ h),
      hoff v fun h => hv' (v.asIdeal.mul_mem_right _ h)⟩
  have hsz : GapTheory.Flt.size (a * K.C.b * K.m) K.C.b (max p₀ p₁) ≤
      logN a + c * bud (SF (r.σ γ)) b + c * bud (SF (r.σ γ)) b + c * bud (SF (r.σ γ)) b +
        q * (R + P.deg) + log P.dsc := by
    have := mul_le_mul_of_nonneg_right hdeg1 hq
    rw [GapTheory.Flt.size]; change _ + _ + P.deg * q + _ ≤ _; linarith [K.b_le]
  obtain ⟨O⟩ := H₃ A P r _ _ _ K.C _ (max p₀ p₁) _ _ (hN _ hD (WeightModel.HW.sm_rsysOf G.C.b)).1
    (by omega) hdeg (by positivity)
    ((Nat.mul_dvd_mul_right K.e0_dvd f).mul_right e₀) (le_max_right _ _) ha'
    (fun v hv => (hoff' v hv).1) ((mul_le_mul_of_nonneg_left hsz hc₁).trans g2)
  exact ⟨K.shell O ⟨f, by ring⟩ (le_max_left _ _) ha' (hla.trans g1) g3 hoff'⟩

end

end Shared.Asm
