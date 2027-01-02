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

public import ThinPart.LieArith.CvSplit

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # A stable Borel subgroup and torus for a semilinear action -/

section Comb
variable {S : RSys}

theorem ev_pos_of (hS : Sgn S) {w : Fin S.r → ℤ} (hw : ∀ j, 0 < w j) {i : Fin S.m}
    (hi : 0 < hgt S i) : 0 < S.ev w i := by
  rw [hgt_eq] at hi
  rw [ev_dot]
  exact hi.trans_le (sum_le_sum fun j _ => le_mul_of_one_le_right (hS.nonneg (by rwa [hgt_eq]) j)
    (hw j))

theorem ev_pos_iff (hS : Sgn S) {w : Fin S.r → ℤ} (hw : ∀ j, 0 < w j) (i : Fin S.m) :
    0 < S.ev w i ↔ 0 < hgt S i := by
  refine ⟨fun h => ?_, ev_pos_of hS hw⟩
  rcases lt_or_gt_of_ne (hS.ne i) with h' | h'
  · have := ev_pos_of hS hw (i := S.neg i) (by rw [hgt_neg]; omega)
    rw [S.ev_neg] at this; omega
  · exact h'

theorem hgt_le_of_pos (hS : Sgn S) {π : Equiv.Perm (Fin S.m)} (hπ : S.IsAut π)
    (h : ∀ i, 0 < hgt S i → 0 < hgt S (π i)) {i : Fin S.m} (hi : 0 < hgt S i) :
    hgt S i ≤ hgt S (π i) := by
  rw [show hgt S (π i) = _ from hπ.ev_pull (fun _ => 1) i, hgt_eq]
  exact sum_le_sum fun j _ => le_mul_of_one_le_right (hS.nonneg hi j) (h _ (by simp))

/-- An automorphism preserving the positive roots permutes the simple roots. -/
theorem simple_of_pos (hS : Sgn S) {π : Equiv.Perm (Fin S.m)} (hπ : S.IsAut π)
    (h : ∀ i, 0 < hgt S (π i) ↔ 0 < hgt S i) (j : Fin S.r) : ∃ l, π (S.s j) = S.s l := by
  have h1 : 0 < hgt S (π (S.s j)) := (h _).2 (by simp)
  have h2 := hgt_le_of_pos hS hπ.symm (fun i hi => (h _).1 (by rwa [Equiv.apply_symm_apply])) h1
  rw [Equiv.symm_apply_apply, hgt_s] at h2
  have h3 : hgt S (π (S.s j)) = 1 := by omega
  rw [hgt_eq] at h3
  obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero (h3.trans_ne one_ne_zero)
  have h4 := hS.nonneg h1 l
  rw [← add_sum_erase _ _ (mem_univ l)] at h3
  have h5 := sum_nonneg fun a (_ : a ∈ univ.erase l) => hS.nonneg h1 a
  have h6 := (sum_eq_zero_iff_of_nonneg fun a (_ : a ∈ univ.erase l) => hS.nonneg h1 a).1
    (by omega)
  refine ⟨l, S.inj (funext fun a => ?_)⟩
  rw [S.A_s]
  by_cases ha : a = l
  · subst ha; rw [Pi.single_eq_same]; omega
  · rw [Pi.single_eq_of_ne ha, h6 a (mem_erase.2 ⟨ha, mem_univ a⟩)]

end Comb

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F}

/-- A rational form of the Lie algebra fixed by a semilinear action. -/
structure Gal.Form (Γ : Gal P) (K : Type) [Field K] where
  f : K →+* F
  B : SBr X.D K
  C : (Mat X.D F)ˣ
  br' : ∀ x y, (C : Mat X.D F) *ᵥ (f ∘ br B.c x y) =
    br P.c ((C : Mat X.D F) *ᵥ (f ∘ x)) ((C : Mat X.D F) *ᵥ (f ∘ y))
  fix : ∀ x, Γ.θ ((C : Mat X.D F) *ᵥ (f ∘ x)) = (C : Mat X.D F) *ᵥ (f ∘ x)
  surj : ∀ y, Γ.θ y = y → ∃ x, (C : Mat X.D F) *ᵥ (f ∘ x) = y

namespace Gal
variable {Γ : Gal P} {K : Type} [Field K] [CharZero K] (Φ : Γ.Form K)

/-- The embedding of the form. -/
def Form.ι (x : Vec X.D K) : Vec X.D F := (Φ.C : Mat X.D F) *ᵥ (Φ.f ∘ x)

theorem Form.ι_br (x y : Vec X.D K) : Φ.ι (br Φ.B.c x y) = br P.c (Φ.ι x) (Φ.ι y) := Φ.br' x y
theorem Form.ι_add (x y : Vec X.D K) : Φ.ι (x + y) = Φ.ι x + Φ.ι y := by
  rw [Form.ι, comp_add', mulVec_add]; rfl
theorem Form.ι_smul (r : K) (x : Vec X.D K) : Φ.ι (r • x) = Φ.f r • Φ.ι x := by
  rw [Form.ι, comp_smul', mulVec_smul]; rfl
theorem Form.ι_zero : Φ.ι 0 = 0 := by rw [Form.ι, comp_zero', mulVec_zero]
theorem Form.ι_inj : Function.Injective Φ.ι := fun x y h =>
  comp_inj Φ.f (by simpa [Form.ι] using congrArg (fun z => ((Φ.C⁻¹ : (Mat X.D F)ˣ) : Mat X.D F) *ᵥ z) h)

theorem Form.ι_sum {ι : Type} (s : Finset ι) (g : ι → Vec X.D K) :
    Φ.ι (∑ i ∈ s, g i) = ∑ i ∈ s, Φ.ι (g i) :=
  map_sum (⟨⟨Φ.ι, Φ.ι_zero⟩, Φ.ι_add⟩ : Vec X.D K →+ Vec X.D F) g s

/-- The transport of a matrix over the form. -/
def Form.tr (A : Mat X.D K) : Mat X.D F := cju Φ.C (A.map Φ.f)

theorem Form.tr_ι (A : Mat X.D K) (x : Vec X.D K) : Φ.tr A *ᵥ Φ.ι x = Φ.ι (A *ᵥ x) := by
  rw [Form.tr, Form.ι, Form.ι, cju, ← mulVec_mulVec, ← mulVec_mulVec, mv_inv_mv, map_mv]

theorem Form.tr_sum {ι : Type} (s : Finset ι) (g : ι → Mat X.D K) :
    Φ.tr (∑ i ∈ s, g i) = ∑ i ∈ s, Φ.tr (g i) :=
  map_sum ((cjuHom Φ.C).toRingHom.comp (Φ.f.mapMatrix (m := Fin X.D))) g s

theorem Form.dec {h : Vec X.D K} {s : Finset ℤ} (H : Spn (ad Φ.B.c h) s) (x : Vec X.D F) :
    ∑ a ∈ s, Φ.tr (pj (ad Φ.B.c h) s a) *ᵥ x = x := by
  have : ∑ a ∈ s, pj (ad Φ.B.c h) s a = 1 := mat_ext' fun x => by
    rw [sum_mulVec, sum_pj H, one_mulVec]
  rw [← sum_mulVec, ← Φ.tr_sum, this, Form.tr, Matrix.map_one _ (map_zero _) (map_one _), cju_one,
    one_mulVec]

theorem Form.tr_ad (h : Vec X.D K) : Φ.tr (ad Φ.B.c h) = ad P.c (Φ.ι h) :=
  (cju_eq_iff Φ.C).2 (mat_ext' fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have : (toLin' (Φ.C : Mat X.D F) ∘ₗ toLin' ((ad Φ.B.c h).map Φ.f)) =
        toLin' (ad P.c (Φ.ι h)) ∘ₗ toLin' (Φ.C : Mat X.D F) :=
      (Pi.basisFun F _).ext fun i => by
        simp only [Pi.basisFun_apply, LinearMap.comp_apply, toLin'_apply]
        rw [← comp_single Φ.f, map_mv, ad_mulVec, ad_mulVec]; exact Φ.br' _ _
    exact LinearMap.congr_fun this y)

theorem Form.eig {h : Vec X.D K} {s : Finset ℤ} (H : Spn (ad Φ.B.c h) s) (a : ℤ)
    (x : Vec X.D F) : br P.c (Φ.ι h) (Φ.tr (pj (ad Φ.B.c h) s a) *ᵥ x) =
      (a : F) • (Φ.tr (pj (ad Φ.B.c h) s a) *ᵥ x) := by
  have : ad Φ.B.c h * pj (ad Φ.B.c h) s a = (a : K) • pj (ad Φ.B.c h) s a :=
    mat_ext' fun x => by rw [← mulVec_mulVec, pj_eig H, smul_mulVec]
  have e : Φ.tr (ad Φ.B.c h) * Φ.tr (pj (ad Φ.B.c h) s a) =
      (a : F) • Φ.tr (pj (ad Φ.B.c h) s a) := by
    rw [Form.tr, Form.tr, ← cju_mul, ← Matrix.map_mul, this, ← cju_smul]
    congr 1; ext; simp
  rw [← ad_mulVec, ← Φ.tr_ad, mulVec_mulVec, e, smul_mulVec]

theorem Form.grd {h : Vec X.D K} {s : Finset ℤ} (H : Spn (ad Φ.B.c h) s) : Grd P.c (Φ.ι h) :=
  eq_top_iff.2 fun x _ => Φ.dec H x ▸ Submodule.sum_mem _ fun a _ =>
    Submodule.subset_span ⟨a, Φ.eig H a x⟩

theorem Form.ab {h : Vec X.D K} {s : Finset ℤ} (H : Spn (ad Φ.B.c h) s)
    (hab : ∀ y z, br Φ.B.c h y = 0 → br Φ.B.c h z = 0 → br Φ.B.c y z = 0) (y z : Vec X.D F)
    (hy : br P.c (Φ.ι h) y = 0) (hz : br P.c (Φ.ι h) z = 0) : br P.c y z = 0 := by
  let π := pj (ad Φ.B.c h) s 0
  have hπ : ∀ x, br Φ.B.c h (π *ᵥ x) = 0 := fun x => by rw [← ad_mulVec, pj_eig H]; simp
  have self : ∀ x, br P.c (Φ.ι h) x = 0 → Φ.tr π *ᵥ x = x := fun x hx => by
    have : fc (ad Φ.B.c h) s (fun z => (z : K)⁻¹) * ad Φ.B.c h = 1 - π := H.ext fun z hz x e => by
      rw [← mulVec_mulVec, e, mulVec_smul, fc_mv _ hz e, sub_mulVec, one_mulVec, smul_smul]
      simp only [π, pj, fc_mv _ hz e]
      split_ifs with h0
      · simp [h0]
      · rw [mul_inv_cancel₀ (Int.cast_ne_zero.2 h0)]; simp
    have e : Φ.tr (fc (ad Φ.B.c h) s fun z => (z : K)⁻¹) * Φ.tr (ad Φ.B.c h) = 1 - Φ.tr π := by
      rw [Form.tr, Form.tr, ← cju_mul, ← Matrix.map_mul, this, Matrix.map_sub _ (map_sub _),
        Matrix.map_one _ (map_zero _) (map_one _), cju_sub, cju_one]; rfl
    have := congrArg (· *ᵥ x) e
    simp only [← mulVec_mulVec, Φ.tr_ad, ad_mulVec, hx, mulVec_zero, sub_mulVec, one_mulVec]
      at this
    exact (sub_eq_zero.1 this.symm).symm
  let L := toLin' (Φ.C : Mat X.D F)
  have : (brL P.c).compl₁₂ (toLin' (Φ.tr π) ∘ₗ L) (toLin' (Φ.tr π) ∘ₗ L) = 0 :=
    bilin_ext fun i j => by
      change br P.c (Φ.tr π *ᵥ ((Φ.C : Mat X.D F) *ᵥ _)) (Φ.tr π *ᵥ ((Φ.C : Mat X.D F) *ᵥ _)) = 0
      rw [← comp_single Φ.f, ← comp_single Φ.f, ← Form.ι, ← Form.ι, Φ.tr_ι, Φ.tr_ι, ← Φ.ι_br,
        hab _ _ (hπ _) (hπ _), Φ.ι_zero]
  have := LinearMap.congr_fun₂ this (((Φ.C⁻¹ : (Mat X.D F)ˣ) : Mat X.D F) *ᵥ y)
    (((Φ.C⁻¹ : (Mat X.D F)ˣ) : Mat X.D F) *ᵥ z)
  change br P.c (Φ.tr π *ᵥ ((Φ.C : Mat X.D F) *ᵥ _)) (Φ.tr π *ᵥ ((Φ.C : Mat X.D F) *ᵥ _)) = 0
    at this
  rwa [mv_mv_inv, mv_mv_inv, self y hy, self z hz] at this

end Gal

theorem pos_of_ab {w : Fin X.S.r → ℤ} (hw : ∀ j, 0 ≤ w j)
    (hab : ∀ y z, br P.c (P.R.cart (cst F w)) y = 0 → br P.c (P.R.cart (cst F w)) z = 0 →
      br P.c y z = 0) (j : Fin X.S.r) : 0 < w j := by
  refine (hw j).lt_of_ne fun e => ?_
  have h0 : X.S.ev (cst F w) (X.S.s j) = 0 := by rw [X.S.ev_s]; simp [← e]
  have := hab _ _ (by rw [P.R.br_cart_e, h0, zero_smul])
    (by rw [P.R.br_cart_e, X.S.ev_neg, h0, neg_zero, zero_smul])
  rw [P.R.br_opp] at this
  have h2 := congrArg (fun t => X.S.ev t (X.S.s j)) (P.R.cart_injective (this.trans
    (show (0 : Vec X.D F) = P.R.cart 0 by simp [RFr.cart])))
  rw [ev_cst, X.S.ev_cor] at h2
  rw [show X.S.ev (0 : Fin X.S.r → F) (X.S.s j) = 0 by simp] at h2; norm_num at h2

/-- The transport induced by an action fixing a strictly dominant coweight. -/
def Gal.trD (hS : Sgn X.S) (Γ : Gal P) {w : Fin X.S.r → ℤ} (hw : ∀ j, 0 < w j)
    (h : Γ.θ (P.R.cart (cst F w)) = P.R.cart (cst F w)) : RFr.Tr P.R P.R :=
  have hr : ∀ i, X.S.ev (cst F w) i ≠ 0 := fun i => by
    rw [ev_cst, Int.cast_ne_zero]
    rcases lt_or_gt_of_ne (hS.ne i) with h' | h'
    · have := ev_pos_of hS hw (i := X.S.neg i) (by rw [hgt_neg]; omega)
      rw [X.S.ev_neg] at this; omega
    · exact (ev_pos_of hS hw h').ne'
  Γ.tr hr hr h

theorem Gal.trD_simple (hS : Sgn X.S) (Γ : Gal P) {w : Fin X.S.r → ℤ} (hw : ∀ j, 0 < w j)
    (h : Γ.θ (P.R.cart (cst F w)) = P.R.cart (cst F w)) (j : Fin X.S.r) :
    ∃ l, (Γ.trD hS hw h).perm (X.S.s j) = X.S.s l := by
  have ha := (Γ.trD hS hw h).isAut P.hc P.hc
  have e := P.R.cart_injective (h.symm.trans ((Γ.trD hS hw h).map_cart_eq P.hc P.hc _))
  rw [show (fun j => (Γ.trD hS hw h).σ (cst F w j)) = cst F w from
    funext fun j => map_intCast _ _, cst_act] at e
  refine simple_of_pos hS ha (fun i => ?_) j
  rw [← ev_pos_iff hS hw, ← ev_pos_iff hS hw]
  have e' : w = RSys.act (Γ.trD hS hw h).perm w :=
    funext fun j => Int.cast_injective (α := F) (congrFun e j)
  rw [congrArg (fun w => X.S.ev w ((Γ.trD hS hw h).perm i)) e']
  simp only [ha.ev_act]

variable [IsAlgClosed F]

/-- **Stable Borel and torus.** After conjugation, the action preserves the standard Cartan
subalgebra and permutes the simple roots. -/
theorem Gal.exists_stable (hS : Sgn X.S) {Γ : Gal P} {K : Type} [Field K] [CharZero K]
    (Φ : Γ.Form K) (hC : WeightModel.CW X.D K) :
    ∃ v, ∃ hv : v ∈ P.G0, ∃ tr : RFr.Tr P.R P.R, tr.σ = Γ.σ.toRingHom ∧
      tr.f = (Γ.tw v (G0_le_Nrm hv)).θ ∧ ∀ j, ∃ l, tr.perm (X.S.s j) = X.S.s l := by
  obtain ⟨h, s, H, hab⟩ := exists_max Φ.B hC
  obtain ⟨u, hu, w, e⟩ := exists_conj_grd (P := P) (Φ.grd H)
  obtain ⟨u', hu', w', hw', e'⟩ := exists_dom (P := P) hS w
  have hv := mul_mem hu' (inv_mem hu)
  have e2 : ac (u' * u⁻¹) (Φ.ι h) = P.R.cart (cst F w') := by rw [ac_mul, ← e, ac_inv_ac, e']
  have hn := G0_le_Nrm hv
  have hw := pos_of_ab (P := P) hw' fun y z hy hz => by
    have key : ∀ y, br P.c (P.R.cart (cst F w')) y = 0 →
        br P.c (Φ.ι h) (ac (u' * u⁻¹)⁻¹ y) = 0 := fun y hy => ac_inj (u' * u⁻¹) (by
      rw [ac_br hn, e2, ac_ac_inv, hy, ac_zero])
    rw [← ac_ac_inv (u' * u⁻¹) y, ← ac_ac_inv (u' * u⁻¹) z, ← ac_br hn,
      Φ.ab H hab _ _ (key y hy) (key z hz), ac_zero]
  have hf : (Γ.tw _ hn).θ (P.R.cart (cst F w')) = P.R.cart (cst F w') := by
    rw [← e2, Gal.tw_θ, Form.ι, Φ.fix]
  exact ⟨_, hv, _, rfl, rfl, Gal.trD_simple hS _ hw hf⟩

end Rep

end

end LieArith.Cv
