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

public import OddDegreeKernel.Shell.Fld
public import OddDegreeKernel.Shell.Cnt
public import OddDegreeKernel.Shell.Coord
public import OddDegreeKernel.Shell.Equi
import all OddDegreeKernel.Shell.Fld
import all OddDegreeKernel.Shell.Cnt
import all OddDegreeKernel.Shell.Equi

/-! # The orbital count for `Γ` and the shell bound -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sh

noncomputable section

open NumberField Module Finset Filter Polynomial Inputs

open Matrix (diagonal)

variable {n : ℕ}

theorem three_le (Z : Setup) : 3 ≤ Z.n := le_trans (by norm_num) Z.five_le

theorem hy_yr (hn : 3 ≤ n) : ∀ i, i ≠ (Tri.std hn).k → 1 ≤ |BB.yr i| := fun i hi ↦
  BB.one_le_abs_yr fun e ↦ hi (Fin.ext e)

/-- The bound for the ratio of the roots to the reference diagonal. -/
def sB (n : ℕ) : ℝ := n + 2 ^ n * (1 + ∑ i : Fin n, ∏ j ∈ univ.erase i, |BB.yr j|)

theorem sB_nonneg (n : ℕ) : 0 ≤ sB n := by unfold sB; positivity

theorem ratio_le (hn : 3 ≤ n) {X : ℝ} (hX : 0 < X) {r : Fin n → ℝ} (hr : BB.Roots (1 / 4) X r)
    (hp : ∏ i, r i = 1) (i : Fin n) : |r i / dv (Tri.std hn).k BB.yr X i| ≤ sB n := by
  have hy := hy_yr hn
  have hyp : 0 ≤ yp (Tri.std hn).k BB.yr := zero_le_one.trans (one_le_yp hy)
  have h1 : yp (Tri.std hn).k BB.yr ≤ 1 + ∑ i : Fin n, ∏ j ∈ univ.erase i, |BB.yr j| :=
    (single_le_sum (f := fun i : Fin n ↦ ∏ j ∈ univ.erase i, |BB.yr j|)
      (fun _ _ ↦ by positivity) (mem_univ (Tri.std hn).k)).trans (le_add_of_nonneg_left zero_le_one)
  have h2 : 0 ≤ (2 : ℝ) ^ n * (1 + ∑ i : Fin n, ∏ j ∈ univ.erase i, |BB.yr j|) := by positivity
  rw [abs_div, sB]
  by_cases hi : i = (Tri.std hn).k
  · subst hi
    have := hr.small hX (by norm_num) hp (i := (Tri.std hn).k) rfl
    rw [abs_dv_self _ _ hX, div_inv_eq_mul, ← mul_assoc]
    refine le_add_of_nonneg_of_le (Nat.cast_nonneg _) (mul_le_mul (this.trans ?_) h1 hyp
      (by positivity))
    exact pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
  · rw [abs_dv_ne hi _ hX]
    refine le_add_of_le_of_nonneg ?_ h2
    rw [div_le_iff₀ (mul_pos hX (one_pos.trans_le (hy i hi)))]
    exact (hr.le hX.le (by norm_num) hn i).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hX.le (hy i hi)) (Nat.cast_nonneg _))

theorem mul_eq_of_fr {g h : SL n} {d : Fin n → ℝ} (e : mt g * mt h = mt h * diagonal d) :
    IsDg (dgm d) d ∧ g * h = h * dgm d := by
  have hd : ∏ i, d i = 1 := by
    have := congrArg Matrix.det e
    simpa [det_mt] using this.symm
  exact ⟨isDg_dgm hd, sl_ext (by rw [mt_mul, mt_mul, mt_dgm hd]; exact e)⟩

variable {Z : Setup}

/-- **The orbital count** for `Γ`. -/
theorem exists_orb (Λ : Lat (SL Z.n) Z.Gamma) (hΛ : Λ.ι = toSL Z) :
    ∃ η C c : ℝ, 0 < η ∧ 0 < c ∧ ∀ᶠ X in atTop, ∀ f : ℤ[X], InRegion Z.n η X f →
      Irreducible (castP ℚ f) →
      ∀ (L : Type) [Field L] [NumberField L] (t : L), finrank ℚ L = Z.n → aeval t f = 0 →
      ∀ (ψ : L →ₐ[ℚ] Z.D) (g : Z.Gamma), Z.elt g = ψ t →
        ∃ T : Finset Z.Gamma, c * centIdx Z ψ * Units.regulator L ≤ T.card ∧
          ∀ x ∈ T, (∃ k, k * g * k⁻¹ = x) ∧ ∃ c₁ ∈ ball C, ∃ c₂ ∈ ball C,
            Λ.ι x = c₁ * dX (Tri.std (three_le Z)).k BB.yr X * c₂ := by
  obtain ⟨η, hη, hroots⟩ := BB.exists_roots Z.odd Z.five_le (τ := 1 / 4) (by norm_num) le_rfl
  obtain ⟨C, B, K⟩ := exists_consts Z.n Λ.R (sB_nonneg Z.n)
  obtain ⟨c, hc, hsep⟩ := exists_sep_co Z.n B K.B0
  refine ⟨η, C, c, hη, hc, ?_⟩
  filter_upwards [hroots η le_rfl, eventually_ge_atTop (16 : ℝ)] with X hX' hX f hf hi L _ _ t
    hL ht ψ g hgt
  have hX0 : 0 < X := by linarith
  by_cases h0 : centIdx Z ψ = 0
  · exact ⟨∅, by simp [h0], by simp⟩
  obtain ⟨r, hr, hfr, hp⟩ := hX' f hf
  have hinj := hr.inj hX0 le_rfl
  obtain ⟨h, σ, hσ, hall⟩ := exists_fldfr ψ hL hf.1 hf.2.1 hi ht hinj hfr
  obtain ⟨κ, _, s, hκ, hs, hsi⟩ := exists_reps_uO ψ hL h0
  obtain ⟨P, hP, hP0, hPs⟩ := hsep L hL Z.odd σ t (by simpa only [hσ] using hinj) (uO ψ hL)
    (fun u hu ↦ hu.1) κ s hs hsi
  have hgen : (minpoly ℚ t).natDegree = finrank ℚ L := by
    rw [minpoly_eq hf.1 hi ht, castP, hf.1.natDegree_map, hf.2.1, hL]
  obtain ⟨hdr, hg⟩ := mul_eq_of_fr (g := Λ.ι g) (h := h) (d := r) (by
    rw [hΛ, mt_toSL, hgt]; simpa only [hσ] using hall t)
  obtain ⟨T, hT, hT'⟩ := orb_count Λ K hdr (isDg_dX (hy_yr (three_le Z)) hX0) hg
    (ratio_le _ hX0 hr hp) P hP0 fun p hp' q hq' m hm H ↦ by
      have hm' : Z.elt g * Z.elt m = Z.elt m * Z.elt g :=
        congrArg (fun n : Z.Gamma ↦ Z.elt n) hm
      rw [hgt] at hm'
      obtain ⟨w, hw, hwm⟩ := exists_unit ψ hL hgen m hm'
      obtain ⟨hd, hmd⟩ := mul_eq_of_fr (g := Λ.ι m) (h := h) (by
        rw [hΛ, mt_toSL, ← hwm]; exact hall _)
      refine hPs p hp' q hq' w⁻¹ (inv_mem hw) fun i ↦ ?_
      rw [show (((w⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) = (uv w)⁻¹ from uv_inv w, map_inv₀, Real.log_inv,
        sub_neg_eq_add]
      exact H _ hd hmd i
  exact ⟨T, by rwa [hT, ← hκ], hT'⟩

theorem shell_arith {Γ : Type} (μ : Γ →₀ ℝ) (hμ : ∀ g, 0 ≤ μ g) {A : Set Γ} (T : Finset Γ)
    {c reg κ k Y : ℝ} (hpos : 0 ≤ κ * k / Y) (hcard : c * reg ≤ T.card)
    (hA : ∀ h ∈ T, h ∈ A) (hT : ∀ h ∈ T, κ * k / Y ≤ μ h) :
    c * (κ * k) * reg / Y ≤ mass μ A :=
  calc _ = c * reg * (κ * k / Y) := by ring
    _ ≤ T.card * (κ * k / Y) := by gcongr
    _ = ∑ _h ∈ T, κ * k / Y := by simp
    _ ≤ ∑ h ∈ T, μ h := sum_le_sum hT
    _ ≤ _ := sum_le_mass _ hμ T hA

theorem two_mul_pairs (n : ℕ) : 2 * pairs n = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- The shell bound. -/
theorem shell (Z : Setup) : Shell Z := by
  obtain ⟨Λ, hΛ⟩ := exists_Lat Z
  obtain ⟨η, C, c, hη, hc, hT⟩ := exists_orb Λ hΛ
  obtain ⟨r, k, hr, hk, hge⟩ := exists_bump_X (Tri.std (three_le Z)) (three_le Z)
    (hy_yr (three_le Z)) C
  let T := shiftX (Tri.std (three_le Z)) (three_le Z) (hy_yr (three_le Z))
  have hA := int_plat_pos (G := SL Z.n) hr
  have hκ := Λ.kap_pos hA
  have h0 : ∀ X g, 0 ≤ Λ.mu (T X) (cc_plat r) g := fun X g ↦ by
    rw [Lat.mu_apply]; exact mul_nonneg hκ.le (kavg_nonneg _ (plat_nonneg r) _)
  refine ⟨η, fun X ↦ Λ.mu (T X) (cc_plat r), c * (Λ.kap (plat r) * k), hη, by positivity, h0,
    Λ.equidistributes T (cc_plat r) (plat_nonneg r) hA (shiftX_m _ _ _), ?_⟩
  filter_upwards [hT, eventually_ge_atTop (16 : ℝ)] with X hT hX f hf hi L _ _ t hL ht ψ g hg
  obtain ⟨S, hcard, hS⟩ := hT f hf hi L t hL ht ψ g hg
  rw [two_mul_pairs, mul_assoc _ _ (Units.regulator L)]
  refine shell_arith _ (h0 X) S (by positivity) (by rwa [← mul_assoc]) (fun h hh ↦ (hS h hh).1)
    fun h hh ↦ ?_
  obtain ⟨_, c₁, h1, c₂, h2, e⟩ := hS h hh
  rw [Lat.mu_apply, mul_div_assoc, e]
  exact mul_le_mul_of_nonneg_left (hge X hX _ h1 _ h2) hκ.le

end

end LayerPart.Sh
