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

public import CubicKernel.Base
public import CubicKernel.KernelCount.Gap
public import CubicKernel.KernelCount.NoAtom

@[expose] public section

/-! # Mean-zero sections have no spectral mass at the origin -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open MeasureTheory Filter Topology Finset CubicKernel.Core.Sh

theorem atom_arith {W A B t M N ε β δ : ℝ} (hW : 0 < W) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hN : N - A ≤ M * M * t) (hB : |0 - B| ≤ M * t) (hv : 2 * (W * A - B * B) ≤ β * ε)
    (h1 : β * ε ≤ W * δ) (h2 : (M * t) ^ 2 ≤ W * (δ / 4)) (h3 : M * M * t ≤ δ / 4) : N ≤ δ := by
  have hB2 : B * B ≤ (M * t) ^ 2 := by
    rw [zero_sub, abs_neg] at hB
    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  have : W * A ≤ W * (3 * δ / 4) := by linarith
  have := le_of_mul_le_mul_left this hW
  linarith

namespace Lat

variable {Q : Type} [Group Q] {pr : GZ →* Q} [Fintype Q]

theorem exists_gap (hpr : Function.Surjective pr) (M : ℝ) (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : Set GR) (s : ℝ), IsCompact K ∧ 0 < s ∧ ∀ f : lat.sec pr, mean f = 0 →
      (∀ x q, |f.1 x q| ≤ M) → (∀ g ∈ K, D g f ≤ s ^ 2) → sip f f ≤ δ := by
  choose ρ hρ using hpr
  have hV : 0 < vol lat Q := vol_pos'
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  set V := vol lat Q
  set τ := min (min (V / 2) 1) (min (δ / 4) (V / 2 * (δ / 4)) / (M * M + 1))
  have hτ : 0 < τ := by positivity
  obtain ⟨r, hr⟩ := exists_cut (div_pos hτ hQ)
  set W := Fintype.card Q * ∫ x, cut r x ∂haar
  have ht : tail Q r ≤ τ := by
    have := (le_div_iff₀' hQ).1 hr
    unfold tail vol; linarith
  have ht0 : 0 ≤ tail Q r := by
    have := J_le_mean r (f := (cst 1 : lat.sec pr)) fun _ _ ↦ zero_le_one
    rwa [J_cst, mean_cst, one_mul, one_mul, ← sub_nonneg] at this
  have hW : V / 2 ≤ W := by
    have : τ ≤ V / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have : tail Q r = V - W := rfl
    linarith
  have hW0 : 0 < W := by linarith
  have ht1 : tail Q r ≤ 1 := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hMt : M * M * tail Q r ≤ min (δ / 4) (V / 2 * (δ / 4)) := by
    have := (le_div_iff₀ (by positivity)).1 (ht.trans (min_le_right _ _))
    linarith
  obtain ⟨R, hR⟩ := exists_cover r ρ
  set b := fun g ↦ (Fintype.card Q : ℝ) * plat R g
  have hb : Cc b := (cc_plat R).mul_left continuous_const
  have hb0 : ∀ g, 0 ≤ b g := fun g ↦ mul_nonneg hQ.le (plat_nonneg _ _)
  set β := ∫ g, b g ∂haar
  have hβ : 0 ≤ β := integral_nonneg hb0
  obtain ⟨S, hS⟩ := hb.supp
  refine ⟨ball S, √(W * δ / (β + 1)), isCompact_ball S, by positivity, fun f hf hfM hD ↦ ?_⟩
  rw [Real.sq_sqrt (by positivity)] at hD
  refine atom_arith hW0 ht0 hM (tail_le r (f := prod f f) fun x q ↦ ?_) ?_
    (var_le hρ hb hb0 hR f fun g hg ↦ hD g (hS g hg)) ?_ ?_ (hMt.trans (min_le_left _ _))
  · exact (le_abs_self _).trans (abs_mul_le' (hfM x q) (hfM x q))
  · rw [← hf]; exact abs_tail_le r hfM
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hW0 hδ]
  · calc (M * tail Q r) ^ 2 = M * M * tail Q r * tail Q r := by ring
      _ ≤ V / 2 * (δ / 4) * 1 := mul_le_mul (hMt.trans (min_le_right _ _)) ht1 ht0 (by positivity)
      _ ≤ W * (δ / 4) := by rw [mul_one]; gcongr

theorem ea_mean (f : lat.sec pr) (hf : mean f = 0) (c : Cb) :
    mean (((rep lat pr).res vHom).ev f c) = 0 := by
  have := ev_le (P := (rep lat pr).res vHom) mean (map_zero meanL) mean_add mean_smul (x := f)
    (M := 0) (fun v ↦ by change |mean (shift _ f)| ≤ 0; rw [mean_shift, hf, abs_zero]) c
  simpa using this

theorem ea_bdd (f : lat.sec pr) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x q, |f.1 x q| ≤ M) (n : ℕ)
    (x : GR) (q : Q) : |((rep lat pr).ea f n).1 x q| ≤ M :=
  (ev_le (P := (rep lat pr).res vHom) (fun h ↦ h.1 x q) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (x := f) (fun v ↦ hM _ q) (erg n)).trans (mul_le_of_le_one_left hM0 (wt_erg n))

theorem no_atom (hpr : Function.Surjective pr) (f : lat.sec pr) (hf : mean f = 0) :
    ((rep lat pr).res vHom).sm f {0} = 0 := by
  obtain ⟨M, hM0, hM⟩ := sec_bdd f
  refine sm_zero' cont_rep f fun δ hδ ↦ ?_
  obtain ⟨K, s, hK, hs, h⟩ := exists_gap hpr M hM0 hδ
  exact ⟨K, s, hK, hs, fun n ↦ h _ (ea_mean f hf _) (ea_bdd f hM0 hM n)⟩

end Lat

end

end CubicKernel.Core.BB
