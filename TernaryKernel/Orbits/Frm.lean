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

public import TernaryKernel.Orbits.Comp
public import TernaryKernel.Witness.Frame

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # The frame at `v` -/

section Gen
variable {R : Type} [CommRing R] {δ b₁ b₂ : ℕ}

/-- The unscaled basis `e₀, io z, (io z)⊥`. -/
def bas (z : DQ R δ b₁ b₂) : M3 (QA R δ) := (frm R δ b₁ b₂).frame (va 1 z) (vb 1 z)

theorem frame_eq_bas (σ : R) (z : DQ R δ b₁ b₂) :
    (frm R δ b₁ b₂).frame (va σ z) (vb σ z) = bas z * top 1 0 0 (sc σ) (sc σ) := by
  rw [bas, Form.frame, Form.frame]
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [va, vb, blk, top, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem cancel_scale {σ τ : R} (h : σ * τ = 1) (z : DQ R δ b₁ b₂) {X : M3 (QA R δ)}
    {p q r s e p' q' r' s' e' : QA R δ}
    (hX : X * (frm R δ b₁ b₂).frame (va σ z) (vb σ z) =
      (frm R δ b₁ b₂).frame (va σ z) (vb σ z) * top p q r s e)
    (hY : top p q r s e * top 1 0 0 (sc τ) (sc τ) = top 1 0 0 (sc τ) (sc τ) * top p' q' r' s' e') :
    X * bas z = bas z * top p' q' r' s' e' := by
  have h1 : (sc σ * sc τ : QA R δ) = 1 := by rw [sc_mul_sc, h, sc_one]
  have hB : bas z = (frm R δ b₁ b₂).frame (va σ z) (vb σ z) * top 1 0 0 (sc τ) (sc τ) := by
    rw [frame_eq_bas, mul_assoc, top_mul_top]; simp [h1, top_one]
  rw [hB, ← mul_assoc, hX, mul_assoc, hY, ← mul_assoc]

theorem tt_mul_bas {σ τ : R} (h : σ * τ = 1) {ζ : QA R δ} {z : DQ R δ b₁ b₂}
    (hn : σ ^ 2 * b₁ * nd z = 1 - nq ζ) :
    tt σ ζ z * bas z = bas z * top (2 * sc (nq ζ) - 1) (-(2 * ζ * sc (σ * b₁ * nd z)))
      (sc σ * (2 * cjQ ζ)) (2 * sc (nq ζ) - 1) 1 := by
  have hn' : (frm R δ b₁ b₂).n2 (va σ z) (vb σ z) = 1 - (frm R δ b₁ b₂).nm ζ := by
    rw [n2_v, nm_eq, hn, sc_sub, sc_one]
  have hX := Form.tOf_mul_frame hn'
  rw [n2_v, nm_eq] at hX
  have h1 : (sc σ * sc τ : QA R δ) = 1 := by rw [sc_mul_sc, h, sc_one]
  refine cancel_scale h z hX ?_
  rw [top_mul_top, top_mul_top]
  simp only [frm_τ, sc_mul, sc_pow]
  congr 1 <;> try ring1
  · linear_combination (-(2 * ζ * sc σ * sc (b₁ : R) * sc (nd z))) * h1
  · linear_combination (-(2 * cjQ ζ)) * h1

theorem ss_mul_bas {σ τ : R} (h : σ * τ = 1) (z : DQ R δ b₁ b₂) {d κ : QA R δ}
    (hκ : κ * sc (σ ^ 2 * b₁ * nd z) = cjQ d - d ^ 2) :
    ss σ z d κ * bas z = bas z * top (cjQ d) 0 0 (cjQ d) (d ^ 2) := by
  have hX := Form.sOf_mul_frame (frm R δ b₁ b₂) (va σ z) (vb σ z) d κ
  rw [n2_v, hκ, add_sub_cancel] at hX
  refine cancel_scale h z hX ?_
  rw [top_mul_top, top_mul_top]
  congr 1 <;> ring

theorem det_bas (z : DQ R δ b₁ b₂) : (bas z).det = sc (b₁ * nd z) := by
  rw [bas, Form.det_frame, n2_v, one_pow, one_mul]

theorem half_mul_bas (z : DQ R δ b₁ b₂) : half * bas z = bas z * half := half_comm_blk _ _ _ _

end Gen

section Fld
variable {F : Type} [Field F] [CharZero F] {δ : ℕ} {r : F}

@[simp] theorem evH_sc (hr : r * r = -(δ : F)) (x : F) : evH r hr (sc x) = x := by
  simp [evH_apply]

theorem evH_mul_evH (hr : r * r = -(δ : F)) (x : QA F δ) :
    evH r hr x * evH r hr (cjQ x) = nq x := by rw [← map_mul, mul_cj, evH_sc]

theorem map_top' {S : Type} [CommRing S] {T : Type} [CommRing T] (f : S →+* T) (p q r s e : S) :
    (top p q r s e).map f = top (f p) (f q) (f r) (f s) (f e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [top]

end Fld

theorem map_half {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) :
    (half : M3 S).map f = half := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [half]

theorem conj_eq {F : Type} [CommRing F] {k X : SL3 F} {Y : M3 F}
    (h : (X : M3 F) * k = k * Y) : ((k⁻¹ * X * k : SL3 F) : M3 F) = Y := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, mul_assoc, h,
    ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
  simp

variable {Z : Setup}

/-- The first component at `v`. -/
abbrev ev1 (d : Datum Z) : Z.Kloc d.v →+* Kv d.v := evH d.M.r d.M.r_sq

theorem img_eq (d : Datum Z) (g : Z.Gamma) :
    (d.img g : M3 (Kv d.v)) = ((Z.elt g).map (kl d.v)).map (ev1 d) := by
  ext i j
  rw [Datum.img, d.M.e_eq, lval_toLoc d.adm.1.1]; rfl

theorem ldp_bas {v : Place} {δ b₁ b₂ : ℕ} {z : DQ (Kv v) δ b₁ b₂} (hz : DI z) : LDp 0 (bas z) :=
  have a := qdp_va i0_one hz
  have b := qdp_vb i0_one hz
  ldp_of qdp_one (qdp_zero _) (qdp_zero _) (qdp_zero _) a ((qdp_natCast _).mul' b.cj).neg
    (qdp_zero _) b ((qdp_natCast _).mul' a.cj)

/-- Lemma 3 in the form needed for `Good`. -/
theorem exists_frame_v (d : Datum Z) {σ : Kv d.v} {ζ : Z.Kloc d.v} {z : DZv Z d.v}
    (hσ : Valued.v σ = exp (-(d.k0 : ℤ))) (hn : U0 (nd z)) (hz : DI z) (hζ : QDp 0 ζ)
    (hν : σ ^ 2 * Z.b₁ * nd z = 1 - nq ζ) (hsq : ∃ r₀ : Kv d.v, r₀ * r₀ = -((Z.b₁ : Kv d.v) * nd z))
    {x κ : Z.Kloc d.v} (hκ : κ * sc (σ ^ 2 * Z.b₁ * nd z) = cjQ x - x ^ 2) :
    ∃ (k : SL3 (Kv d.v)) (l : Kv d.v), SLCong 0 k ∧
      (∀ X : SL3 (Kv d.v), (X : M3 (Kv d.v)) = half →
        ((k⁻¹ * X * k : SL3 (Kv d.v)) : M3 (Kv d.v)) = swapMat) ∧
      (∀ X : SL3 (Kv d.v), (X : M3 (Kv d.v)) = (tt σ ζ z).map (ev1 d) →
        IsDiag (k⁻¹ * X * k) ![l, l⁻¹, 1]) ∧
      VDeep d.v d.k0 (l - 1) ∧ ¬ VDeep d.v (d.k0 + 1) (l - 1) ∧
      ∀ X : SL3 (Kv d.v), (X : M3 (Kv d.v)) = (ss σ z x κ).map (ev1 d) →
        IsDiag (k⁻¹ * X * k) ![ev1 d (cjQ x), ev1 d (cjQ x), ev1 d x ^ 2] := by
  obtain ⟨g2, gδ, g1, -⟩ := good_facts d.adm.1
  have h2 : U0 (2 : Kv d.v) := valued_two g2
  have hr1 : U0 d.M.r := valued_root gδ d.M.r_sq
  have hk0 : (1 : ℤ) ≤ d.k0 := by exact_mod_cast d.k0_pos
  have hσd : VDeep d.v 1 σ := VDeep.mono (vdeep_of_valued hσ) hk0
  have hσ0 : σ ≠ 0 := by rintro rfl; rw [map_zero] at hσ; exact exp_ne_zero hσ.symm
  have hτ : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ0
  set c : Kv d.v := Z.b₁ * nd z with hc
  have hcu : U0 c := (u0_nat g1).mul hn
  obtain ⟨r₀, hr₀⟩ := hsq
  set r : Kv d.v := r₀⁻¹
  have hr : r * r = (-c)⁻¹ := by rw [← mul_inv, hr₀]
  have hru : U0 r := u0_of_sq (hr ▸ hcu.neg.inv)
  set π : Kv d.v := -(σ * c) with hπ
  set z₁ := ev1 d ζ
  set z₂ := ev1 d (cjQ ζ)
  have hz12 : z₁ * z₂ = nq ζ := evH_mul_evH _ _
  have hπc : π * r ^ 2 = σ := by
    rw [sq, hr, hπ]; field_simp [hcu.ne]
  have hπ2 : π ^ 2 * r ^ 2 = π * σ := by rw [← hπc]; ring
  have hmain : z₁ * z₂ - 1 = π ^ 2 * r ^ 2 := by
    rw [hz12, hπ2, hπ, hc]; linear_combination hν
  obtain ⟨ρ, hρ, hρ1⟩ := exists_sqrt1 h2 (c := z₁ * z₂) (by
    rw [hmain, hπ2, hπ, neg_mul]
    exact VDeep.neg (VDeep.mul0' (VDeep.mul0' hσd hcu.i0) (VDeep.mono hσd zero_le_one)))
  rw [← sq] at hρ
  have hρu : U0 ρ := u0_of_near u0_one hρ1
  have hz1 : U0 z₁ := by
    have hprod : U0 (z₁ * z₂) := by
      rw [← hρ]; exact hρu.pow 2
    have a1 : I0 z₁ := vdeep_evH d.M.r_sq hr1 hζ
    have a2 : I0 z₂ := vdeep_evH d.M.r_sq hr1 hζ.cj
    exact u0_of_not_deep a1 fun h => hprod.not_deep (VDeep.mul0' h a2)
  set B : M3 (Kv d.v) := (bas z).map (ev1 d) with hB
  have hBd : B.det = c := by rw [hB, det_map', det_bas, evH_sc]
  have hBi : MDp d.v 0 B := fun i j => vdeep_evH d.M.r_sq hr1 (ldp_bas hz i j)
  have hE : U0 (c * (-(2 * z₁ * (r * ρ)))) :=
    hcu.mul (((h2.mul hz1).mul (hru.mul hρu)).neg)
  set w : Kv d.v := (c * (-(2 * z₁ * (r * ρ))))⁻¹
  have hdet : (B * eig z₁ (r * ρ) w).det = 1 := by
    rw [Matrix.det_mul, hBd, ← mul_inv_cancel₀ hE.ne, Matrix.det_fin_three]
    simp [eig, w]; ring
  have hEi : MDp d.v 0 (eig z₁ (r * ρ) w) := by
    rw [← diag_mul_second]
    refine (mdp_diag hz1.i0 (hru.mul hρu).i0 hE.inv.i0).mul0 fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [second] <;>
      first | exact i0_one | exact i0_zero | exact i0_one.neg
  let k : SL3 (Kv d.v) := ⟨B * eig z₁ (r * ρ) w, hdet⟩
  have lift : ∀ {X : M3 (Kv d.v)} {Y Y' : M3 (Kv d.v)}, X * B = B * Y →
      Y * eig z₁ (r * ρ) w = eig z₁ (r * ρ) w * Y' → X * k = k * Y' := fun h1 h3 => by
    change _ * (B * _) = B * _ * _
    rw [← mul_assoc, h1, mul_assoc, h3, mul_assoc]
  have hinv : (lam π r ρ)⁻¹ = lam' π r ρ := inv_eq_of_mul_eq_one_right (lam_mul_lam' hmain hρ)
  have hfac : U0 (-c * (2 * r * (ρ + π * r))) := hcu.neg.mul ((h2.mul hru).mul
    (u0_of_near hρu (by rw [add_sub_cancel_left, hπ]; exact VDeep.mul0' (VDeep.neg (VDeep.mul0' hσd hcu.i0)) hru.i0)))
  have hl : lam π r ρ - 1 = σ * (-c * (2 * r * (ρ + π * r))) := by
    rw [lam_sub_one hmain hρ]; nth_rw 1 [hπ]; ring
  refine ⟨k, lam π r ρ, fun i j => ?_, fun X hX => conj_eq ?_, fun X hX => conj_eq ?_, ?_, ?_,
    fun X hX => conj_eq ?_⟩
  · exact (hBi.mul0 hEi).sub mdp_one i j
  · rw [hX]
    refine lift ?_ (halfTurn_mul_eig _ _)
    rw [show (halfT : M3 (Kv d.v)) = half from half_eq, hB, ← map_half (ev1 d),
      ← Matrix.map_mul (L := (half : M3 (Z.Kloc d.v))), ← Matrix.map_mul (L := bas z), half_mul_bas]
  · rw [hX, hinv]
    refine lift (Y := tMat z₁ z₂ π r) ?_ (tMat_mul_eig hmain hρ w)
    rw [hB, ← Matrix.map_mul (L := tt σ ζ z), tt_mul_bas hτ hν, Matrix.map_mul (L := bas z), map_top']
    congr 1
    have e1 : 2 * nq ζ - 1 = 1 + 2 * (π ^ 2 * r ^ 2) := by rw [← hmain, hz12]; ring
    have e2 : -(2 * z₁ * (σ * Z.b₁ * nd z)) = 2 * z₁ * π := by rw [hπ, hc]; ring
    have e3 : σ * (2 * z₂) = 2 * z₂ * (π * r ^ 2) := by rw [hπc]; ring
    simp only [map_sub, map_mul, map_neg, map_ofNat, map_one, evH_sc, e1]
    rw [tMat, top, ← e2, ← e3]
  · rw [hl, mul_comm, vdeep_unit_mul hfac]; exact vdeep_of_valued hσ
  · rw [hl, mul_comm, vdeep_unit_mul hfac, VDeep, hσ, exp_le_exp]; omega
  · rw [hX]
    refine lift (Y := sMat (ev1 d x) (ev1 d (cjQ x))) ?_ (sMat_mul_eig _ _ _ _)
    rw [hB, ← Matrix.map_mul (L := ss σ z x κ), ss_mul_bas hτ z hκ, Matrix.map_mul (L := bas z), map_top']
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [sMat, top]

end

end OrbitLib
