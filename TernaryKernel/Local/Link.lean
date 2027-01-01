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

public import TernaryKernel.Local.Witt

/-!
# The stabilizer of `r` is `SL₂(F)`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LSm

open CoreLib (QA SUq cjQ)
open OrbitLib (Form blk_mulVec mat_inj top)
open PlaneLib (B2 Good2 act act_inv_act act_mul act_one bq bq_mul bq_one c1 c2 e0 emb embG emb_mul emb_mulVec emb_mul_frame emb_one exists_bq fix_of_act fix_zero fm good2_bq good2_row2 inSU inv_nP nP nP_smul nq nq_cj nq_mul nq_neg nq_sc nv nv3 nv_mulVec row2 sc_eq_zero sc_nat)
open V3
open scoped Matrix

noncomputable section

variable {F : Type} [Field F] [CharZero F] {δ b₁ b₂ : ℕ}

/-- `p`. -/
def vp : V3 (QA F δ) := ⟨1, 0, 0⟩
/-- `q`. -/
def vq : V3 (QA F δ) := ⟨0, 1, 0⟩
/-- `r`. -/
def vr : V3 (QA F δ) := ⟨0, 0, 1⟩

@[simp] theorem hw_vp (v : V3 (QA F δ)) : hw b₁ b₂ v vp = v.y := by simp [hw, vp]
@[simp] theorem hw_vq (v : V3 (QA F δ)) : hw b₁ b₂ v vq = v.x := by simp [hw, vq]
@[simp] theorem hw_vr (v : V3 (QA F δ)) : hw b₁ b₂ v vr = cc F δ b₁ b₂ * v.z := by simp [hw, vr]

theorem sm_vp (t : QA F δ) : sm t vp = ⟨t, 0, 0⟩ := by simp [sm, vp]
theorem sm_vq (t : QA F δ) : sm t vq = ⟨0, t, 0⟩ := by simp [sm, vq]
theorem sm_vr (t : QA F δ) : sm t vr = ⟨0, 0, t⟩ := by simp [sm, vr]

theorem hb1 : (1 : F) = -(1 * -1) := by ring

namespace Wf

variable (W : Wf F δ b₁ b₂)

include W in
theorem cc_eq_zero {x : QA F δ} (h : cc F δ b₁ b₂ * x = 0) : x = 0 :=
  (W.eq_zero_of_mul h).resolve_left fun e => W.cf_ne (sc_eq_zero.1 e)

theorem co_e0 : W.co ⟨hv, 1, 0⟩ = e0 := by
  rw [co_eq]; simp [e0, ← two_mul, two_hv]

theorem co_w : W.co ⟨hv, -1, 0⟩ = ![0, W.a, W.b] := by
  rw [co_eq]; simp [← two_mul, two_hv]

/-- An element fixing `e₀` and an anisotropic vector of `P` is trivial. -/
theorem eq_one_of_fix {g : SUq F δ b₁ b₂} {a' b' : QA F δ} (h0 : nP b₁ b₂ a' b' ≠ 0)
    (he : act g e0 = e0) (hw' : act g ![0, a', b'] = ![0, a', b']) : g = 1 := by
  have hH : (fm F δ b₁ b₂).IsH (CoreLib.mat g) := ⟨inSU g, (fix_zero _).1 (fix_of_act he)⟩
  have h1 : (fm F δ b₁ b₂).IsH (CoreLib.mat (1 : SUq F δ b₁ b₂)) :=
    ⟨inSU _, (fix_zero _).1 (fix_of_act (act_one _))⟩
  apply mat_inj
  refine hH.unique h1 (inv_nP h0) (z := 0) ?_ ?_ <;>
    rw [show CoreLib.mat g *ᵥ ![0, a', b'] = ![0, a', b'] from hw', OrbitLib.mat_one, Matrix.one_mulVec]

theorem eq_of_pq {g k : SUq F δ b₁ b₂} (hp : W.ap g vp = W.ap k vp)
    (hq : W.ap g vq = W.ap k vq) : g = k := by
  have hp' : W.ap (k⁻¹ * g) vp = vp := by rw [ap_mul, hp, ap_inv_ap]
  have hq' : W.ap (k⁻¹ * g) vq = vq := by rw [ap_mul, hq, ap_inv_ap]
  have key : ∀ x y, act (k⁻¹ * g) (W.co ⟨x, y, 0⟩) = W.co ⟨x, y, 0⟩ := fun x y => by
    rw [← co_ap]
    congr 1
    have e : (⟨x, y, 0⟩ : V3 (QA F δ)) = ad (sm x vp) (sm y vq) := by simp [ad, sm, vp, vq]
    rw [e, ap_ad, ap_sm, ap_sm, hp', hq']
  have := eq_one_of_fix W.hn0 (by rw [← W.co_e0, key]) (by rw [← W.co_w, key])
  exact (inv_mul_eq_one.1 this).symm

/-! ### The embedding -/

theorem good (u : Full.SL1 (-(δ : F)) 1) : Good2 1 (nP b₁ b₂ W.a W.b) (bq (δ := δ) 1 (-1) u.val) := by
  rw [W.hn]; exact good2_bq rfl hb1 u

/-- `SL₁(-δ, 1)` acting on `⟨p, q⟩`. -/
def hom1 : Full.SL1 (-(δ : F)) 1 →* SUq F δ b₁ b₂ where
  toFun u := embG W.hn0 _ (W.good u)
  map_one' := mat_inj (by
    change emb b₁ b₂ W.a W.b (bq 1 (-1) 1) = 1
    rw [bq_one, emb_one W.hn0])
  map_mul' u w := mat_inj (by
    change emb b₁ b₂ W.a W.b (bq 1 (-1) (u.val * w.val)) =
      emb b₁ b₂ W.a W.b (bq 1 (-1) u.val) * emb b₁ b₂ W.a W.b (bq 1 (-1) w.val)
    rw [bq_mul rfl hb1, emb_mul W.hn0])

include W in
/-- `SL₁(-δ, 1) ≃ SL₂(F)`. -/
def eqv : Full.SL1 (-(δ : F)) 1 ≃* Full.Local.G F :=
  Full.Algebra.slEquiv (Full.Algebra.splitEquiv (a := -(δ : F)) (b := 1)
    (neg_ne_zero.2 W.hδ) one_ne_zero 1 0 (by ring))

/-- `SL₂(F)` acting on `⟨p, q⟩`. -/
def hom : Full.Local.G F →* SUq F δ b₁ b₂ := W.hom1.comp W.eqv.symm.toMonoidHom

theorem act_emb_r (A : B2 (QA F δ)) : emb b₁ b₂ W.a W.b A *ᵥ W.co vr = W.co vr := by
  have e : W.co vr = (fm F δ b₁ b₂).frame W.a W.b *ᵥ ![0, 0, 1] := by
    rw [co_eq, OrbitLib.Form.frame, blk_mulVec]; simp [vr]
  rw [e, Matrix.mulVec_mulVec, emb_mul_frame W.hn0, ← Matrix.mulVec_mulVec]
  congr 1
  refine funext fun i => ?_
  fin_cases i <;> simp [top, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mem_range_hom {g : SUq F δ b₁ b₂} (hg : W.ap g vr = vr) : g ∈ W.hom.range := by
  have hr : act g (W.co vr) = W.co vr := by rw [← co_ap, hg]
  obtain ⟨X, Y, Z, hXY⟩ : ∃ X Y Z, W.ap g ⟨hv, 1, 0⟩ = ⟨X, Y, Z⟩ := ⟨_, _, _, rfl⟩
  have hZ : Z = 0 := by
    have := W.hw_ap g ⟨hv, 1, 0⟩ vr
    rw [hg, hXY, hw_vr, hw_vr] at this
    exact W.cc_eq_zero (by simpa using this)
  subst hZ
  set x := X + hv * Y with hx
  set y := X - hv * Y with hy
  have hge : act g e0 = ![x, y * W.a, y * W.b] := by
    rw [← W.co_e0, ← co_ap, hXY, co_eq]; simp [x, y]
  have hn : nq x + -1 * nq y = 1 := by
    have : nv b₁ b₂ (act g e0) = nv b₁ b₂ e0 := nv_mulVec g e0
    rw [hge, nv3, nP_smul, W.hn] at this
    have e : nv b₁ b₂ (e0 : Fin 3 → QA F δ) = 1 := by simp [nv, e0]
    rw [e] at this
    linear_combination this
  obtain ⟨u, hu⟩ := exists_bq (c₁ := 1) (c₂ := -1) rfl hb1 one_ne_zero (good2_row2 hn)
  have hk : CoreLib.mat (W.hom1 u) = emb b₁ b₂ W.a W.b (row2 (-1) x y) := by
    change emb b₁ b₂ W.a W.b (bq 1 (-1) u.val) = _
    rw [hu]
  have hke : act (W.hom1 u) e0 = act g e0 := by
    rw [hge, act, hk]
    have := emb_mulVec W.hn0 (row2 (-1) x y) 1 0
    simp only [zero_mul, PlaneLib.B2.app, row2, mul_one, mul_zero, add_zero] at this
    exact this
  have hkr : act (W.hom1 u) (W.co vr) = act g (W.co vr) := by
    rw [hr, act, hk, act_emb_r]
  have hr' : W.co vr = ![0, -((b₂ : QA F δ) * cjQ W.b), (b₁ : QA F δ) * cjQ W.a] := by
    rw [co_eq]; simp [vr]
  have hn2 : nP b₁ b₂ (-((b₂ : QA F δ) * cjQ W.b)) ((b₁ : QA F δ) * cjQ W.a) ≠ 0 := by
    have := W.hn
    have e : nP b₁ b₂ (-((b₂ : QA F δ) * cjQ W.b)) ((b₁ : QA F δ) * cjQ W.a) = cf F b₁ b₂ := by
      simp only [nP, cf, nq_mul, nq_neg, nq_cj] at this ⊢
      have c1 : nq (b₁ : QA F δ) = (b₁ : F) ^ 2 := by rw [← sc_nat, nq_sc]
      have c2 : nq (b₂ : QA F δ) = (b₂ : F) ^ 2 := by rw [← sc_nat, nq_sc]
      rw [c1, c2]
      linear_combination (b₁ * b₂ : F) * this
    rw [e]; exact W.cf_ne
  rw [hr'] at hkr
  have := eq_one_of_fix (g := (W.hom1 u)⁻¹ * g) hn2 (by rw [act_mul, ← hke, act_inv_act])
    (by rw [act_mul, ← hkr, act_inv_act])
  rw [← inv_mul_eq_one.1 this]
  exact ⟨W.eqv u, by simp [hom]⟩

end Wf

end

end LSm
