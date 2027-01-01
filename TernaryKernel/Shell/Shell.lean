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

public import TernaryKernel.Measure.Emb
public import TernaryKernel.Measure.Low
public import TernaryKernel.Measure.Equi

/-! # The measure of Section 5 -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

open CoreLib OrbitLib TernaryKernel Filter

noncomputable section

variable {Z : Setup}

theorem ev_zetaOf {A : ℕ} (hA : A ≠ 0) (z : ℤ × ℤ) :
    ev1 Z (Z.loc Z.p (zetaOf Z.δ A z)) * A = z.1 + z.2 * rt Z ∧
    ev2 Z (Z.loc Z.p (zetaOf Z.δ A z)) * A = z.1 - z.2 * rt Z := by
  have hA' : (A : Kv Z.p) ≠ 0 := Nat.cast_ne_zero.2 hA
  simp only [evH_apply, loc_re, loc_im, zetaOf]
  push_cast
  constructor <;> field_simp
  ring

theorem zeta_facts {J : ℕ} {g : Z.Gamma} (h : Z.AdmZeta J (Z.zeta g)) :
    ∃ u ∈ (Dc.loc Z.p).O, ∃ w ∈ (Dc.loc Z.p).O,
      Dc.mat (emb Z g) 0 0 = u * (Dc.loc Z.p).pw (-J) ∧
      Dc.mat (emb Z g)⁻¹ 0 0 = w * (Dc.loc Z.p).pw (-J) ∧
      1 - Dc.mat (emb Z g) 0 0 * Dc.mat (emb Z g)⁻¹ 0 0 ≠ 0 := by
  obtain ⟨z, ⟨-, -, hz⟩, e⟩ := h
  have hA : Z.A J ≠ 0 := pow_ne_zero _ (prime_prime _).ne_zero
  have hA' : (Z.A J : Kv Z.p) ≠ 0 := Nat.cast_ne_zero.2 hA
  obtain ⟨e1, e2⟩ := ev_zetaOf (Z := Z) hA z
  have hinv : Z.elt g⁻¹ 0 0 = cjQ (Z.elt g 0 0) := ((inSU_mat (g : Z.G)).2.inv_row (elt_mul_inv g)).1
  have e' : Z.elt g 0 0 = zetaOf Z.δ (Z.A J) z := e
  have hpw : (Dc.loc Z.p).pw (-J) = (Z.A J : Kv Z.p)⁻¹ := by
    rw [Dc.Loc.pw_neg, Dc.Loc.pw_nat, Setup.A, Nat.cast_pow]; rfl
  rw [← map_inv, emb_apply, emb_apply, hinv, e', hpw]
  have hcj : Z.loc Z.p (cjQ (zetaOf Z.δ (Z.A J) z)) = cjQ (Z.loc Z.p (zetaOf Z.δ (Z.A J) z)) :=
    mapQ_cjQ _ _
  rw [hcj, evH_cj]
  refine ⟨_, vdeep_zero_iff.1 (VDeep.add (vdeep_intCast _) (VDeep.mul' (vdeep_intCast _) (vdeep_rt Z))),
    _, vdeep_zero_iff.1 (VDeep.sub (vdeep_intCast _) (VDeep.mul' (vdeep_intCast _) (vdeep_rt Z))),
    (eq_mul_inv_iff_mul_eq₀ hA').2 e1, (eq_mul_inv_iff_mul_eq₀ hA').2 e2, fun h0 ↦ ?_⟩
  have hprod : ((z.1 : Kv Z.p) + z.2 * rt Z) * (z.1 - z.2 * rt Z) = (nm Z.δ z : Kv Z.p) := by
    simp only [nm]; push_cast; linear_combination (-(z.2 : Kv Z.p) ^ 2) * rt_sq Z
  rw [← e1, ← e2] at hprod
  have h1 : ((nm Z.δ z : ℤ) : Kv Z.p) = (((Z.A J : ℤ) ^ 2 : ℤ) : Kv Z.p) := by
    rw [← hprod]; push_cast
    linear_combination (-(Z.A J : Kv Z.p) ^ 2) * h0
  have h2 := Int.cast_injective h1
  have h3 : (0 : ℤ) < (Z.A J : ℤ) ^ 2 := by positivity
  omega

theorem shell : CoreLib.Contract.Shell := fun Z _ ↦ by
  obtain ⟨Λ, hΛ⟩ := exists_lat Z
  obtain ⟨k, hk⟩ := exists_nearH Z
  obtain ⟨b, c, hc, hb⟩ := Sh.exists_bump_ge Z.p k
  have hκ := Λ.kap_pos b
  refine ⟨Λ.mu b, Λ.kap b * c, mul_pos hκ hc, Λ.mu_nonneg b, Λ.equidistributes b,
    Eventually.of_forall fun J g hg ↦ ?_⟩
  obtain ⟨u, hu, w, hw, h1, h2, h3⟩ := zeta_facts hg
  obtain ⟨x, hx, y, hy, c₁, c₂, hc₁, hc₂, e⟩ := Sh.exists_normal J hu hw h1 h2 h3
  obtain ⟨x₀, hx₀, bx⟩ := hk x hx
  obtain ⟨y₀, hy₀, by'⟩ := hk y⁻¹ (inv_mem hy)
  rw [inv_inv] at by'
  have key : emb Z (x₀ * g * y₀⁻¹) =
      emb Z x₀ * x⁻¹ * c₁ * Dc.dil (Dc.loc Z.p) J * (c₂ * (y⁻¹ * (emb Z y₀)⁻¹)) := by
    rw [show emb Z x₀ * x⁻¹ * c₁ * Dc.dil (Dc.loc Z.p) J * (c₂ * (y⁻¹ * (emb Z y₀)⁻¹)) =
      emb Z x₀ * x⁻¹ * (c₁ * Dc.dil (Dc.loc Z.p) J * c₂) * (y⁻¹ * (emb Z y₀)⁻¹) by group, ← e,
      map_mul, map_mul, map_inv]
    group
  have hlow := hb J _ _ ((bx.mul hc₁).mono (le_refl k)) ((hc₂.mul (show Sh.Bd _ k (y⁻¹ * (emb Z y₀)⁻¹) by
    have := by'.inv; rwa [mul_inv_rev] at this)).mono (by omega))
  rw [← key, ← hΛ] at hlow
  refine le_trans ?_ (Sh.sum_le_mass (Λ.mu b J) (Λ.mu_nonneg b J) {x₀ * g * y₀⁻¹} fun h hh ↦ by
    rw [Finset.mem_singleton.1 hh]; exact ⟨x₀, y₀⁻¹, hx₀, inH_inv hy₀, rfl⟩)
  rw [Finset.sum_singleton, Sh.Lat.mu_apply, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hlow hκ.le

end

end ShellLib
