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

public import TernaryKernel.Orbits.Cls

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # Good elements over one value of `ζ` -/

variable {Z : Setup} {d : Datum Z}

/-- An element of `Γ` from a locally integral matrix. -/
theorem exists_elt {A : M3 Z.K} (h : (frm ℚ Z.δ Z.b₁ Z.b₂).InSU A)
    (hi : ∀ w, w ≠ Z.p → LDp 0 (A.map (kl w))) : ∃ g : Z.Gamma, Z.elt g = A := by
  refine ⟨⟨toSU A h, (Z.mem_Gam _).2 ⟨mint_iff.2 hi, mint_iff.2 fun w hw => ?_⟩⟩, rfl⟩
  rw [← lval_toLoc hw, map_inv]
  exact ldp_inv (by rw [show mat (Z.toLoc w (toSU A h)) = _ from lval_toLoc hw _]; exact hi w hw)

theorem elt_int (g : Z.Gamma) {w : Place} (hw : w ≠ Z.p) : LDp 0 ((Z.elt g).map (kl w)) :=
  mint_iff.1 ((Z.mem_Gam _).1 g.2).1 w hw

theorem c_half : Z.elt Z.c = half := Z.c_eq.trans half_eq

theorem elt_comm (g : Z.Gamma) : Z.elt (commElt g Z.c) =
    (frm ℚ Z.δ Z.b₁ Z.b₂).tOf (Z.elt g 0 0) (Z.elt g 1 0) (Z.elt g 2 0) := by
  have hc : Z.c⁻¹ = Z.c := inv_eq_of_mul_eq_one_right (Subtype.ext (mat_inj (by
    change Z.elt Z.c * Z.elt Z.c = 1
    rw [c_half]; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [half, Matrix.mul_apply, Fin.sum_univ_three])))
  rw [commElt, hc]
  change Z.elt g * Z.elt Z.c * Z.elt g⁻¹ * Z.elt Z.c = _
  rw [c_half]
  exact Form.Iso.comm_eq (inSU_mat (g : Z.G)).2 (mat_mul_inv (g : Z.G))

theorem col_aux {R : Type} [CommRing R] {F : Form R} {x y : M3 R} (hx : F.IsH x) (hy : F.IsH y)
    (g : M3 R) : (x * g * y) 0 0 = g 0 0 ∧
      (x * g * y) 1 0 = x 1 1 * g 1 0 + x 1 2 * g 2 0 ∧
      (x * g * y) 2 0 = x 2 1 * g 1 0 + x 2 2 * g 2 0 := by
  have hc : col (x * g * y) = x *ᵥ col g := by rw [hy.col_mul, col_mul]
  have h0 := congrFun hc 0
  rw [hx.mulVec_zero] at h0
  have e : x *ᵥ col g = blk (x 1 1) (x 1 2) (x 2 1) (x 2 2) *ᵥ col g := by rw [← hx.eq_blk]
  rw [e, blk_mulVec] at hc
  exact ⟨h0, congrFun hc 1, congrFun hc 2⟩

theorem col_orbit {g g' : Z.Gamma} (h : g' ∈ Z.orbit g) :
    ∃ x : Z.Gamma, InH (Z.elt x) ∧ Z.elt g' 0 0 = Z.elt g 0 0 ∧
      Z.elt g' 1 0 = Z.elt x 1 1 * Z.elt g 1 0 + Z.elt x 1 2 * Z.elt g 2 0 ∧
      Z.elt g' 2 0 = Z.elt x 2 1 * Z.elt g 1 0 + Z.elt x 2 2 * Z.elt g 2 0 := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h
  exact ⟨x, hx, col_aux (isH_mat hx) (isH_mat hy) (Z.elt g)⟩

namespace Mem

variable (X : Mem d)

/-- `g` has first column `(ζ, σ io z)`. -/
def HasCol (g : Z.Gamma) (z : DZ Z) : Prop :=
  Z.elt g 0 0 = X.ζ ∧ Z.elt g 1 0 = va (sig d X.J) z ∧ Z.elt g 2 0 = vb (sig d X.J) z

theorem nu_eq {z : DZ Z} (hz : nd z = NN Z X.M) :
    sig d X.J ^ 2 * Z.b₁ * nd z = nu d X.J X.M := by rw [hz, sig_sq, nu]

theorem inv_nu {z : DZ Z} (hz : nd z = NN Z X.M) :
    (nu d X.J X.M)⁻¹ * (sig d X.J ^ 2 * Z.b₁ * nd z) = 1 := by
  rw [X.nu_eq hz, inv_mul_cancel₀ (nu_ne _ X.M_ne)]

theorem exists_good {l : ℕ} {z : DZ Z} (hz : X.InCls l z) {x : Z.K} {lv : ℕ} (hx : nq x = 1)
    (hxi : GI Z x) (hκi : GI Z (kap d X.J X.M x)) (h1 : VDeep d.v 1 (ratio d x - 1))
    (h2 : ¬ VDeep d.v lv (ratio d x - 1)) : ∃ g ∈ d.Good lv, X.HasCol g z := by
  obtain ⟨z', hz', hint⟩ := X.exists_second hz
  have hm : (NN Z X.M : ℚ)⁻¹ * nd z = 1 := by rw [hz.norm, inv_mul_cancel₀ X.N_ne']
  have hn : sig d X.J ^ 2 * Z.b₁ * nd z = 1 - nq X.ζ := by rw [hz.norm, X.norm]
  have hm' := X.inv_nu hz.norm
  obtain ⟨g, hg⟩ := exists_elt (inSU_comp hm (div_mul_cancel₀ _ (Nat.cast_ne_zero.2
    Z.pos.2.1.ne')) (hz'.trans hz.norm.symm) hn hm') hint
  have hcol : X.HasCol g z := by rw [HasCol, hg]; exact ⟨rfl, rfl, rfl⟩
  have ht : Z.elt (commElt g Z.c) = tt (sig d X.J) X.ζ z := by
    rw [elt_comm, hcol.1, hcol.2.1, hcol.2.2]; rfl
  have hn' : (frm ℚ Z.δ Z.b₁ Z.b₂).n2 (va (sig d X.J) z) (vb (sig d X.J) z) =
      1 - (frm ℚ Z.δ Z.b₁ Z.b₂).nm X.ζ := by rw [n2_v, nm_eq, hn, sc_sub, sc_one]
  have hm1 : sc (nu d X.J X.M)⁻¹ *
      (frm ℚ Z.δ Z.b₁ Z.b₂).n2 (va (sig d X.J) z) (vb (sig d X.J) z) = 1 := by
    rw [n2_v, sc_mul_sc, hm', sc_one]
  have hκ : kap d X.J X.M x * sc (sig d X.J ^ 2 * Z.b₁ * nd z) = cjQ x - x ^ 2 := by
    rw [X.nu_eq hz.norm, kap_mul _ X.M_ne]
  obtain ⟨s, hs⟩ := exists_elt (A := ss (sig d X.J) z x (kap d X.J X.M x))
    (Form.inSU_sOf hm1 (by rw [frm_τ, mul_cj, hx, sc_one]) (by rw [n2_v, hκ]; rfl))
    fun w hw => by rw [map_ss]; exact ldp_ss (i0_sig d hw _) (hz.int w hw) (hxi w hw) (hκi w hw)
  refine ⟨g, ⟨fun w _ => ?_, ?_⟩, hcol⟩
  · by_cases hw : w = Z.p
    · subst hw; exact inK_p _ _
    · change LDp _ (Z.lval _ - 1)
      rw [lval_toLoc hw]
      change LDp _ ((Z.elt (commElt g Z.c)).map (kl w) - 1)
      rw [ht, map_tt]
      exact ldp_tt (Int.natCast_nonneg _) (X.norm_loc hz.norm) (vdeep_sig_mfix d hw _)
        (X.int w hw) (hz.int w hw)
  have hv := d.adm.1.1
  have hκv := congrArg (kl d.v) hκ
  rw [map_mul, mapQ_sc, map_mul, map_mul, map_pow, map_natCast, ← nd_mapD, map_sub, mapQ_cjQ,
    map_pow] at hκv
  obtain ⟨k, lam, hk, kc, kt, l1, l2, ks⟩ := exists_frame_v d (valued_sig d X.J)
    (by rw [nd_dl hz.norm]; exact X.u0_N hv (X.ok.not_dvd' (prime_prime _) (v_dvd_Qm d)))
    (hz.int _ hv) (X.int _ hv) (X.norm_loc hz.norm)
    (by rw [nd_dl hz.norm]; exact X.ok.sqrt_v) hκv
  refine ⟨s, k, lam, _, _, Subtype.ext (mat_inj ?_), hk, kc _ ?_, kt _ ?_, l1, l2, ks _ ?_, h1, h2⟩
  · change Z.elt (commElt g Z.c) * Z.elt s = Z.elt s * Z.elt (commElt g Z.c)
    rw [ht, hs]; exact (Form.sOf_comm_tOf hn' hm1 _ _).symm
  · rw [img_eq, c_half, map_half, map_half]
  · rw [img_eq, ht, map_tt]
  · rw [img_eq, hs, map_ss]

theorem eq_of_orbit {l l' : ℕ} (hl : l < X.M) (hl' : l' < X.M) {z z' : DZ Z} (hz : X.InCls l z)
    (hz' : X.InCls l' z') {g g' : Z.Gamma} (hg : X.HasCol g z) (hg' : X.HasCol g' z')
    (h : g' ∈ Z.orbit g) : l = l' := by
  obtain ⟨x, hx, -, e1, e2⟩ := col_orbit h
  rw [hg'.2.1, hg.2.1, hg.2.2] at e1
  rw [hg'.2.2, hg.2.1, hg.2.2] at e2
  have hm : (NN Z X.M : ℚ)⁻¹ * nd z = 1 := by rw [hz.norm, inv_mul_cancel₀ X.N_ne']
  have e := eq_act (isH_mat hx) hm (hz'.norm.trans hz.norm.symm) (X.inv_nu hz.norm) e1.symm e2.symm
  refine X.eq_of_cls hl hl' hz hz' fun w hw => ?_
  have hgd := X.ok.good X.np hw
  have := elt_int x hgd.1
  rw [show Z.elt x = _ from e, map_act, mapD_smul, map_mul, mapD_star, map_inv₀,
    map_natCast] at this
  exact di_of_act (u0_nat (good_facts hgd).2.2.1) this

/-- `M` good elements over `ζ` in distinct double cosets. -/
theorem exists_many (W : Wit d) {j : ℕ} (hj : 1 ≤ j)
    (hbad : ∀ q ∈ X.M.primeFactors, ¬ BadPrime d.v.prime j q) :
    ∃ R : Finset Z.Gamma, R.card = X.M ∧ (∀ g ∈ R, g ∈ d.Good (W.i0 + j) ∧ Z.zeta g = X.ζ) ∧
      ∀ g ∈ R, ∀ g' ∈ R, g' ∈ Z.orbit g → g = g' := by
  classical
  obtain ⟨x, hx, hxi, hκi, h1, h2⟩ := W.spec X.J X.M_ne X.ok X.np hj hbad
  obtain ⟨z₀, hz₀⟩ := exists_nd Z.pos.1 Z.pos.2.1 Z.pos.2.2 (M := NN Z X.M)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero X.N_ne))
  choose z hz using X.exists_cls hz₀
  choose g hg hcol using fun l => X.exists_good (hz l) hx hxi hκi h1 h2
  have key : ∀ l ∈ Finset.range X.M, ∀ l' ∈ Finset.range X.M, g l' ∈ Z.orbit (g l) → l = l' :=
    fun l hl l' hl' => X.eq_of_orbit (Finset.mem_range.1 hl) (Finset.mem_range.1 hl') (hz l)
      (hz l') (hcol l) (hcol l')
  refine ⟨(Finset.range X.M).image g, ?_, fun a ha => ?_, fun a ha b hb => ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro l hl l' hl' e
    refine key l hl l' hl' ⟨1, 1, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by rw [e]; simp⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨hg l, (hcol l).1⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hb
    exact fun h => congrArg g (key l hl l' hl' h)

end Mem

end

end OrbitLib
