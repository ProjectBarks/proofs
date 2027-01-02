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

public import ThinPart.Shared.Tm.Loss
public import ThinPart.Shared.Tm.Low2
public import ThinPart.Shared.Tm.Main
public import ThinPart.Shared.Tm.Gmb

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open OrbitGeom.Tor (pure)
open scoped Classical

noncomputable section

open NumberField Shared.Torus
open LieArith (card_place_le dsc dsc_eq_relDisc_mul dsc_pos lg one_le_relDisc relDisc)

section
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L] {ι : Type} [Fintype ι] (F : OrbitGeom.Tor.Fam k L ι) (hF : F.Full)

/-- The logarithmic mass `log (h R)`. -/
def tmass : Mass (L ≃ₐ[k] L) := addMass (hMass (F.dev hF).emb (F.dev hF).good) (regMass (urz k L))

theorem tmass_app {X : Type} [MulAction (L ≃ₐ[k] L) X] [Fintype X] (Z : AddSubgroup (X → ℤ)) :
    (tmass F hF).μ Z = log ((F.dev hF).emb.h Z) + log (reg (urz k L) Z) := rfl

theorem calib_tmass {n : ℕ} (hn : finrank k L ≤ n) {b : ℝ}
    (hb : log (Fintype.card (L ≃ₐ[k] L) * (F.dev hF).Bd ^ Fintype.card (L ≃ₐ[k] L) : ℕ) ≤ b) :
    Calib (tmass F hF) (b + (3 + n) * (n * finrank ℚ k)) := by
  have hb0 := (log_natCast_nonneg _).trans hb
  refine ⟨by positivity, fun H => ?_⟩
  obtain ⟨c1, c2⟩ := F.h_perm_cmp hF H
  have p1 := h_pos (F.dev hF).emb (perm H)
  have p2 : (0 : ℝ) < classNumber (FF H) := Nat.cast_pos.2 (classNumber_pos _)
  have l1 := log_le_log p1 (Nat.cast_le.2 c1)
  have l2 := log_le_log p2 (Nat.cast_le.2 c2)
  have p3 := right_ne_zero_of_mul (lt_of_lt_of_le (classNumber_pos (FF H)) c2).ne'
  rw [Nat.cast_mul, log_mul p1.ne' (Nat.cast_ne_zero.2 p3)] at l2
  have r1 := reg_perm_cmp H
  have g1 : (Fintype.card (L ≃ₐ[k] L) : ℝ) ≤ n := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]; exact_mod_cast hn
  have r2 : (finrank ℚ L : ℝ) * (3 + log (Fintype.card (L ≃ₐ[k] L))) ≤
      (3 + n) * (n * finrank ℚ k) := by
    rw [mul_comm (3 + (n : ℝ))]
    exact mul_le_mul (finrank_le_mul hn) (by linarith [log_le_self (Nat.cast_nonneg
      (α := ℝ) (Fintype.card (L ≃ₐ[k] L)))]) (by positivity) (by positivity)
  rw [tmass_app, lhr, log_mul p2.ne' (Units.regulator_pos _).ne']
  rw [abs_le] at r1 ⊢
  constructor <;> linarith [r1.1, r1.2]

theorem tmass_K {n : ℕ} (hn : finrank k L ≤ n) {b : ℝ}
    (hb : (kloss (L ≃ₐ[k] L) (4 * 3 ^ Fintype.card (L ≃ₐ[k] L) * Nat.clog 2 (gmb k L)) : ℝ) ≤ b) :
    (tmass F hF).K ≤ b + 2 * (n * finrank ℚ k) := by
  change (_ : ℝ) + ((finrank ℤ (InfinitePlace L → ℤ) + finrank ℤ (InfinitePlace L → ℤ) : ℕ) : ℝ) ≤ _
  rw [finrank_fintype_fun_eq_card]
  have : (Fintype.card (InfinitePlace L) : ℝ) ≤ finrank ℚ L := Nat.cast_le.2 card_place_le
  have := finrank_le_mul (k := k) (L := L) hn
  push_cast
  exact add_le_add hb (by linarith)

end

/-- The bookkeeping in logarithmic form. -/
theorem le_log_count {h h₁ hW e : ℕ} {R RW x D r q q' E₁ E₂ E₃ E₄ : ℝ} (hh : h ≠ 0)
    (hh₁ : h₁ ≠ 0) (hhW : hW ≠ 0) (he : e ≠ 0) (hR : 0 < R) (hl : h ≤ h₁ * (e * hW))
    (hD : 0 ≤ D) (hq : q' ≤ q)
    (b1 : D / 2 * r - E₁ ≤ log h + log R) (b2 : log hW + log RW ≤ D / 2 * q' + E₂)
    (b3 : -E₃ ≤ log RW) (b4 : log e ≤ E₄) (b5 : h₁ * R ≤ x) :
    D / 2 * (r - q) - (E₁ + E₂ + E₃ + E₄) ≤ log x := by
  have p0 : (0 : ℝ) < h := Nat.cast_pos.2 hh.bot_lt
  have p1 : (0 : ℝ) < h₁ := Nat.cast_pos.2 hh₁.bot_lt
  have p2 : (0 : ℝ) < hW := Nat.cast_pos.2 hhW.bot_lt
  have p3 : (0 : ℝ) < e := Nat.cast_pos.2 he.bot_lt
  have l1 := log_le_log p0 (Nat.cast_le.2 hl)
  rw [Nat.cast_mul, Nat.cast_mul, log_mul p1.ne' (by positivity), log_mul p3.ne' p2.ne'] at l1
  have l2 := log_le_log (by positivity) b5
  rw [log_mul p1.ne' hR.ne'] at l2
  have := mul_le_mul_of_nonneg_left hq (div_nonneg hD zero_le_two)
  linarith


/-- **The torus count**, given the passage from the mass to separated pairs. -/
theorem torusC_of_count (hC : CountC) (hR : ResidueC) : TorusC := by
  intro n ε hε
  obtain ⟨C₀, c, hC₀, hcnt⟩ := hC n
  obtain ⟨C₁, hC₁, hmb⟩ := exists_mass_bounds hR n n (half_pos hε)
  obtain ⟨C₂, hC₂, hgm⟩ := exists_gmb_le n
  obtain ⟨C₃, hC₃, hlow⟩ := exists_neg_le_log_reg n n
  set A : ℝ := C₁ * (C₂ + 2 * n + (C₂ + (3 + n) * n)) + C₁ with hA
  set C : ℝ := 2 * A + C₃ + n * n * C₂ + C₀ with hCd
  have hA0 : 0 ≤ A := by positivity
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, c, hC0, fun k L _ _ _ _ _ _ T hT B s hs => ?_⟩
  obtain ⟨ι, _, F, hF, hpr⟩ := exists_full_fam (k := k) B.finite_toSet
  obtain ⟨N, δ, u, h1, h2, h3⟩ := hcnt k L T hT B ι F hF hpr s hs
  refine ⟨N, δ, u, h1, h2, ?_⟩
  have hn := hT.deg_le
  obtain ⟨-, g2, g3⟩ := hgm k L hn
  set d : ℝ := (finrank ℚ k : ℝ) with hd
  set ρ := lrho k L
  set D := log (dsc k)
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  have ρ0 : 0 ≤ ρ := lrho_nonneg
  have D0 : 0 ≤ D := log_dsc_nonneg k
  have hcal := calib_tmass F hF hn (g3 F hF)
  have hK := tmass_K F hF hn g2
  set E := C₁ * ((tmass F hF).K + (C₂ * (d + ρ) + (3 + n) * (n * d))) + C₁ * (d + ρ) +
    ε / 2 * D with hE
  have hEle : E ≤ A * (d + ρ) + ε / 2 * D := by
    have : (tmass F hF).K + (C₂ * (d + ρ) + (3 + n) * (n * d)) ≤
        (C₂ + 2 * n + (C₂ + (3 + n) * n)) * (d + ρ) := by
      have : 0 ≤ (2 * n + (3 + n) * n : ℝ) * ρ := by positivity
      change (tmass F hF).K ≤ C₂ * (d + ρ) + 2 * (n * d) at hK
      linarith
    have := mul_le_mul_of_nonneg_left this hC₁
    rw [hE, hA]; linarith
  have rkY : rk (lat T) ≤ n := (rk_le le_top).trans (by
    rw [rk_top]; exact (Fintype.card_fin _).trans_le hT.m_le)
  have b1 := (hmb k L hn _ _ hcal (lat T) (stb_lat hT) rkY).1 (aniso_lat hT)
  obtain ⟨W, hW, hrW, hloss⟩ := exists_loss_dat (F.dev hF).emb (F.dev hF).good hT
  have b2 := (hmb k L hn _ _ hcal W hW (hrW.trans hT.q_le)).2
  have b3 := hlow k L hn W hW (hrW.trans hT.q_le)
  have gpos : 0 < Fintype.card (L ≃ₐ[k] L) := Fintype.card_pos
  have b4 : log ((Fintype.card (L ≃ₐ[k] L) ^ (finrank ℤ W * kloss (L ≃ₐ[k] L)
      (4 * 3 ^ Fintype.card (L ≃ₐ[k] L) * Nat.clog 2 (gmb k L))) : ℕ) : ℝ) ≤
      n * n * C₂ * (d + ρ) := by
    rw [Nat.cast_pow, log_pow, Nat.cast_mul]
    have lg : log (Fintype.card (L ≃ₐ[k] L)) ≤ n := by
      refine (log_le_self (Nat.cast_nonneg _)).trans ?_
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]; exact_mod_cast hn
    have lw : (finrank ℤ W : ℝ) ≤ n := Nat.cast_le.2 (hrW.trans hT.q_le)
    calc _ ≤ (n : ℝ) * (C₂ * (d + ρ)) * n := by gcongr
      _ = _ := by ring
  have key := le_log_count ((F.dev hF).emb.h_ne_zero _) ((F.dev hF).emb.h₁_ne_zero lat₁_le)
    ((F.dev hF).emb.h_ne_zero _) (pow_ne_zero _ gpos.ne') ((urz k L).reg_pos (stb_lat hT)) hloss
    D0 (Nat.cast_le.2 hrW) b1 b2 b3 b4 h3
  have hx : 0 < exp (C₀ * d) * (N * (1 + s) ^ c) :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.2 ((F.dev hF).emb.h₁_ne_zero lat₁_le).bot_lt)
      ((urz k L).reg_pos (stb_lat hT))) h3
  have hx' : 0 < (N : ℝ) * (1 + s) ^ c := pos_of_mul_pos_right hx (exp_pos _).le
  rw [log_mul (exp_pos _).ne' hx'.ne', log_exp] at key
  change _ * (dsc L / dsc k ^ finrank k L) ^ (-C) * dsc k ^ _ ≤ _
  have hD := dsc_pos (K := k)
  rw [dsc_eq_relDisc_mul (k := k) (L := L), mul_div_cancel_right₀ _ (pow_ne_zero _ hD.ne')]
  have hρ : (0 : ℝ) < relDisc k L := one_pos.trans_le one_le_relDisc
  rw [← log_le_log_iff (by positivity) hx', log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_rpow hρ, log_rpow hD]
  change -C * d + -C * ρ + (((rk (lat T) : ℝ) - T.q) / 2 - ε) * D ≤ _
  have f1 : 0 ≤ (C₃ + C₀) * ρ := by positivity
  have f2 : C * (d + ρ) = 2 * (A * (d + ρ)) + C₃ * d + n * n * C₂ * (d + ρ) + C₀ * d +
      (C₃ + C₀) * ρ := by rw [hCd]; ring
  change D / 2 * ((rk (lat T) : ℝ) - T.q) - (E + E + C₃ * d + n * n * C₂ * (d + ρ)) ≤ _ at key
  linarith

end

end Shared.Tm
