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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Hq.Place
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The double coset decomposition over `ℝ` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Hq

open Matrix TauCeti Quaternion LatticeDecay.Sh
open scoped Quaternion

noncomputable section
/-! ### Algebraic identities -/

/-- The invariant `(2 + t + t')/4` with `t = G c(G')`, `t' = c(G) G'`. -/
def hM (G G' : MH) : MH := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : MH) + G * cM G' + cM G * G')

theorem cM_pr (A B : MC) : cM (pr A B) = pr A (-B) := rfl

theorem sM_mul (M : MH) : sM * M = cM M * sM := sM_mul_pr (pa M) (pb M)

theorem sM_sq : sM * sM = -1 := by
  rw [sM_eq, pr_mul_l, ← pr_one, pr_neg]
  simp [smul_smul]

theorem cM_mul (M N : MH) : cM (M * N) = cM M * cM N := by
  rw [← pr_pa_pb M, ← pr_pa_pb N]
  simp only [pr_mul, cM_pr, cj_neg, mul_neg, neg_mul, neg_neg, neg_add]

theorem cM_one : cM 1 = 1 := by rw [← pr_one, cM_pr, neg_zero]

theorem pr_zero : pr 0 0 = 0 := Matrix.ext fun _ _ ↦ rfl

theorem exists_pr {M : MH} (h : M * sM = sM * M) : ∃ P, M = pr P 0 :=
  ⟨pa M, by rw [← pb_eq_zero (A := pa M) (B := pb M) h, pr_pa_pb]⟩

theorem pr_comm (P : MC) : pr P 0 * sM = sM * pr P 0 := by rw [sM_mul, cM_pr, neg_zero]

theorem hM_pr (A B A' B' : MC) (h : pr A B * pr A' B' = 1) :
    hM (pr A B) (pr A' B') = pr (A * A') 0 ∧ A * A' - B * cj B' = 1 ∧ A * B' + B * cj A' = 0 := by
  rw [pr_mul, ← pr_one] at h
  obtain ⟨h1, h2⟩ := pr_inj h
  refine ⟨?_, h1, h2⟩
  have e2 : A * -B' + (B * cj A' + (A * B' + -B * cj A')) = 0 := by
    simp only [mul_neg, neg_mul]; abel
  have e1 : (2 : ℂ) • (1 : MC) + (A * A' - B * -cj B') + (A * A' - -B * cj B') =
      (4 : ℂ) • (A * A') := by
    rw [← h1]; simp only [mul_neg, neg_mul]; module
  rw [hM, cM_pr, cM_pr, pr_mul, pr_mul, ← pr_one, pr_smul, pr_add, pr_add, pr_smul]
  simp only [cj_neg, smul_zero, zero_add, add_assoc (A * -B'), e2, smul_zero]
  congr 1
  push_cast
  rw [e1, smul_smul]; norm_num

/-! ### The cubic relation -/

/-- The cubic `z³ - a z² + b z - c` evaluated at `M`. -/
def cubM (a b c : ℝ) (M : MH) : MH := M * (M * M) - a • (M * M) + b • M - c • (1 : MH)

theorem cubM_pr {P : MC} {a b c r : ℝ} {w : ℂ}
    (ha : (a : ℂ) = r + (w + starRingEnd ℂ w))
    (hb : (b : ℂ) = r * (w + starRingEnd ℂ w) + w * starRingEnd ℂ w)
    (hc : (c : ℂ) = r * (w * starRingEnd ℂ w)) (h : cubM a b c (pr P 0) = 0) :
    (P - sc r) * ((P - sc w) * (P - sc (starRingEnd ℂ w))) = 0 := by
  simp only [cubM, pr_mul_l, pr_smul, pr_sub, pr_add, ← pr_one, smul_zero, sub_zero, add_zero] at h
  rw [← pr_zero] at h
  rw [← (pr_inj h).1, sub_mul_sub, ha, hb, hc]
  simp only [quad, sub_mul, mul_add, sc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

theorem quad_pr (P : MC) (a b c : ℝ) : quad (pr P 0) a b c = pr (quad P a b c) 0 := by
  simp only [quad, pr_mul_l, pr_smul, pr_add, ← pr_one, smul_zero, add_zero, mul_zero]; rfl

/-! ### Coordinates in a frame -/

theorem Fr.rep_zero (F : Fr) (a : T3) : F.rep a 0 = pr (F.ca (diagonal a)) 0 := by
  rw [Fr.rep, Fr.dzero, Fr.cb_zero]

theorem Fr.rep_quad (F : Fr) (d : T3) (a b c : ℝ) :
    quad (F.rep d 0) a b c = F.rep ((a : ℂ) • 1 + (b : ℂ) • d + (c : ℂ) • (d * d)) 0 := by
  simp only [quad, F.rep_mul_l, F.rep_smul, F.rep_add, ← F.rep_one, smul_zero, add_zero, mul_zero]

theorem Fr.rep_one_add (F : Fr) (d : T3) : 1 + F.rep d 0 = F.rep (1 + d) 0 := by
  rw [← F.rep_one, F.rep_add, add_zero]

theorem Fr.hM_rep (F : Fr) {a b a' b' h : T3} (e : F.rep a b * F.rep a' b' = 1)
    (hh : hM (F.rep a b) (F.rep a' b') = F.rep h 0) :
    a * a' = h ∧ b * sg b' = h - 1 ∧ a * b' + b * sg a' = 0 := by
  rw [Fr.rep_mul, ← F.rep_one] at e
  obtain ⟨e1, e2⟩ := F.rep_inj e
  have h4 : hM (F.rep a b) (F.rep a' b') = F.rep (a * a') 0 := by
    simp only [hM, cM_rep, F.rep_mul, F.rep_add, F.rep_smul, ← F.rep_one]
    congr 1 <;> funext i
    · have : a i * a' i - b i * sg b' i = 1 := congrFun e1 i
      simp only [sg_neg, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply,
        Pi.one_apply, smul_eq_mul]
      push_cast
      linear_combination (-1 / 2 : ℂ) * this
    · simp; ring
  have h5 := (F.rep_inj (h4.symm.trans hh)).1
  refine ⟨h5, ?_, e2⟩
  rw [← h5, ← e1]; ring

theorem tri_ne {r : ℝ} {w : ℂ} (hr : r ≠ 0) (hw : w ≠ 0) (i : Fin 3) : tri r w i ≠ 0 := by
  fin_cases i
  exacts [hw, Complex.ofReal_ne_zero.2 hr, by simpa using hw]

/-- Every `sg`-fixed triple is a real quadratic polynomial in `tri r w`. -/
theorem exists_quad {r : ℝ} {w : ℂ} (hw : w.im ≠ 0) (s : ℝ) (z : ℂ) :
    ∃ a b c : ℝ, (a : ℂ) • (1 : T3) + (b : ℂ) • tri r w + (c : ℂ) • (tri r w * tri r w) =
      tri s z := by
  set d : ℂ := w - r
  have hd : d ≠ 0 := fun e ↦ hw (by simpa [d] using congrArg Complex.im e)
  set q : ℂ := (z - s) / d
  have hq : q * d = z - s := div_mul_cancel₀ _ hd
  set c : ℝ := q.im / w.im
  set b : ℝ := q.re - c * (w.re + r)
  have hc : c * w.im = q.im := div_mul_cancel₀ _ hw
  have hb : (b : ℂ) + c * (w + r) = q := by
    apply Complex.ext
    · simp [b]
    · simpa using hc
  refine ⟨s - b * r - c * (r * r), b, c, ?_⟩
  rw [← tri_one_one, tri_mul, tri_smul, tri_smul, tri_smul, tri_add, tri_add]
  congr 1
  · ring
  · simp only [d] at hq
    push_cast
    linear_combination hq + (w - r) * hb

/-! ### The decomposition -/

/-- Elements of `SL₃(ℍ)` commuting with `i`. -/
def cenS : Set SLH := {g | mt g * sM = sM * mt g}

theorem cenS_mul {g h : SLH} (hg : g ∈ cenS) (hh : h ∈ cenS) : g * h ∈ cenS :=
  (Commute.mul_left (a := mt g) hg hh).eq

theorem cenS_inv {g : SLH} (hg : g ∈ cenS) : g⁻¹ ∈ cenS := by
  change mt g⁻¹ * sM = sM * mt g⁻¹
  calc mt g⁻¹ * sM = mt g⁻¹ * (sM * mt g) * mt g⁻¹ := by rw [mul_assoc, mul_assoc, mt_mul_inv,
        mul_one]
    _ = sM * mt g⁻¹ := by rw [← hg, ← mul_assoc, mt_inv_mul, one_mul]

theorem line_cenS (l : ℝ) : line.at' l ∈ cenS := by
  change mt _ * sM = sM * mt _
  rw [mt_line, ← std_emb]; exact std.comm_of_rep _

theorem mt_mkS (A B : MH) (h1 : A * B = 1) (h2 : B * A = 1) (h : rdet A = 1) :
    mt (mkS A B h1 h2 h) = A := rfl

theorem exists_fourth_root {d : ℝ} (hd : 0 < d) : ∃ t : ℝ, 0 < t ∧ d * t ^ 4 = 1 := by
  refine ⟨(√√d)⁻¹, by positivity, ?_⟩
  rw [inv_pow, show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt hd.le, mul_inv_cancel₀ hd.ne']

theorem std_inv {x : T3} (hx : ∀ i, x i ≠ 0) : std.rep x 0 * std.rep x⁻¹ 0 = 1 := by
  rw [std.rep_mul_l, t3_inv hx, mul_zero, std.rep_one]

theorem std_inv' {x : T3} (hx : ∀ i, x i ≠ 0) : std.rep x⁻¹ 0 * std.rep x 0 = 1 := by
  rw [std.rep_mul_l, mul_comm, t3_inv hx, mul_zero, std.rep_one]

theorem Fr.tr_inv (F : Fr) {x : T3} (hx : ∀ i, x i ≠ 0) :
    F.tr * std.rep x 0 * (std.rep x⁻¹ 0 * F.tr') = 1 := by
  rw [mul_assoc, ← mul_assoc (std.rep x 0), std_inv hx, one_mul, F.tr_tr']

theorem Fr.tr_inv' (F : Fr) {x : T3} (hx : ∀ i, x i ≠ 0) :
    std.rep x⁻¹ 0 * F.tr' * (F.tr * std.rep x 0) = 1 := by
  rw [mul_assoc, ← mul_assoc F.tr', F.tr'_tr, one_mul, std_inv' hx]

/-- A change of frame in `SL₃(ℍ)` carrying `std.rep α β` to `F.rep a b`. -/
theorem exists_x0 (F : Fr) {a b x y α β : T3} (hx : ∀ i, x i ≠ 0)
    (h1 : x * α = a * y) (h2 : x * β = b * sg y) :
    ∃ x₀ : SLH, x₀ ∈ cenS ∧ (∀ c, F.rep c 0 * mt x₀ = mt x₀ * std.rep c 0) ∧
      ∃ y', mt x₀ * std.rep α β = F.rep a b * (F.tr * std.rep y' 0) := by
  obtain ⟨t, ht, hdet⟩ := exists_fourth_root
    (gdet_pos ⟨F.tr * std.rep x 0, std.rep x⁻¹ 0 * F.tr', F.tr_inv hx, F.tr_inv' hx⟩)
  change rdet (F.tr * std.rep x 0) * t ^ 4 = 1 at hdet
  set k := tri t 1 with hk
  have hx' : ∀ i, (x * k) i ≠ 0 := fun i ↦ mul_ne_zero (hx i) (tri_ne ht.ne' one_ne_zero i)
  have hdet' : rdet (F.tr * std.rep (x * k) 0) = 1 := by
    rw [← rdet_scale, ← map_mul, mul_assoc, std.rep_mul_l, mul_zero] at hdet
    exact hdet
  refine ⟨mkS _ _ (F.tr_inv hx') (F.tr_inv' hx') hdet', ?_, fun c ↦ ?_, y * k, ?_⟩
  · change F.tr * std.rep (x * k) 0 * sM = sM * (F.tr * std.rep (x * k) 0)
    rw [mul_assoc, std.comm_of_rep, ← mul_assoc, ← mul_assoc, Fr.tr, pr_comm]
  · rw [mt_mkS, ← mul_assoc, ← F.tr_rep, mul_assoc, mul_assoc, std.rep_mul_l, std.rep_mul_l,
      mul_comm c, mul_zero, mul_zero]
  · rw [mt_mkS, ← mul_assoc, ← F.tr_rep, mul_assoc, mul_assoc, std.rep_mul_l, std.rep_mul_r]
    congr 2
    · rw [mul_right_comm, h1, mul_assoc]
    · rw [mul_right_comm, h2, sg_mul, hk, sg_tri, mul_assoc]

theorem std_model (h₁ : ℝ) (z z' : ℂ) :
    mdl (g1 h₁) z z' = std.rep (tri √h₁ z) (tri √(1 - h₁) z') := (std_rep ..).symm

/-- The eigenframe of `W`. -/
theorem exists_frame {G G' W W' : MH} {r : ℝ} {w : ℂ} (hw : w.im ≠ 0)
    (hG : G * G' = 1) (hh : hM G G' = 1 + W) (hW : W * sM = sM * W) (hGW : G * W = W * G)
    (hW' : W * W' = 1)
    (hP : (pa W - sc r) * ((pa W - sc w) * (pa W - sc (starRingEnd ℂ w))) = 0)
    (hind : ∀ a b c : ℝ, quad W a b c = 0 → c = 0) : ∃ F : Fr, W = F.rep (tri r w) 0 := by
  obtain ⟨P, rfl⟩ := exists_pr hW
  rw [← pr_pa_pb G] at hG hh hGW
  rw [← pr_pa_pb G'] at hG hh
  obtain ⟨e, e1, -⟩ := hM_pr _ _ _ _ hG
  rw [e, ← pr_one, pr_add] at hh
  have hB : pb G * (cj (pb G') * pa W') = 1 := by
    have : pb G * cj (pb G') = P := by
      rw [(pr_inj hh).1, add_sub_assoc, add_eq_left, sub_eq_zero] at e1; exact e1.symm
    rw [← mul_assoc, this]
    rw [← pr_pa_pb W', pr_mul_l, ← pr_one] at hW'
    exact (pr_inj hW').1
  rw [pr_mul_l, pr_mul_r] at hGW
  exact exists_fr hw hP (fun a b c h ↦ hind a b c (by rw [quad_pr, h, pr_zero])) hB
    (pr_inj hGW).2.symm

theorem comm_inv {G G' W : MH} (h1 : G * G' = 1) (h2 : G' * G = 1) (h : G * W = W * G) :
    G' * W = W * G' := by
  calc G' * W = G' * (W * G) * G' := by rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = W * G' := by rw [← h, ← mul_assoc, h2, one_mul]

/-- **Lemma 2 over `ℝ`.** -/
theorem exists_decomp (g g₀ : SLH) {W W' : MH} {r : ℝ} {w z z' : ℂ} (hw : w.im ≠ 0)
    (r0 : 0 < 1 + r) (r1 : r < 0) (hh : hM (mt g) (mt g⁻¹) = 1 + W) (hW : W * sM = sM * W)
    (hGW : mt g * W = W * mt g) (hW' : W * W' = 1)
    (hP : (pa W - sc r) * ((pa W - sc w) * (pa W - sc (starRingEnd ℂ w))) = 0)
    (hind : ∀ a b c : ℝ, quad W a b c = 0 → c = 0)
    (hz : z ^ 2 = 1 + w) (hz' : z ^ 2 + z' ^ 2 = 1) (hg₀ : mt g₀ = mdl (g1 (1 + r)) z z') :
    ∃ (x₀ y₀ : SLH) (F : Fr), W = F.rep (tri r w) 0 ∧ g = x₀ * g₀ * y₀ ∧ x₀ ∈ cenS ∧ y₀ ∈ cenS ∧
      ∀ c, F.rep c 0 * mt x₀ = mt x₀ * std.rep c 0 := by
  obtain ⟨F, rfl⟩ := exists_frame hw (mt_mul_inv g) hh hW hGW hW' hP hind
  obtain ⟨a, b, ha⟩ := F.exists_rep (tri_injective hw) (sg_tri r w) hGW
  obtain ⟨a', b', ha'⟩ := F.exists_rep (tri_injective hw) (sg_tri r w)
    (comm_inv (mt_mul_inv g) (mt_inv_mul g) hGW)
  have hG := mt_mul_inv g
  rw [ha, ha'] at hG hh
  have eH : (1 : T3) + tri r w = tri (1 + r) (1 + w) := by rw [← tri_one_one, tri_add]
  rw [F.rep_one_add, eH] at hh
  obtain ⟨e1, e2, e3⟩ := F.hM_rep hG hh
  have hw0 : w ≠ 0 := fun e ↦ hw (by rw [e]; rfl)
  have hw1 : 1 + w ≠ 0 := fun e ↦ hw (by simpa using congrArg Complex.im e)
  obtain ⟨x, y, hx, h1, h2⟩ := match_t3 (α := tri √(1 + r) z) (β := tri √(1 - (1 + r)) z')
    (sg_tri _ _) (tri_ne r0.ne' hw1)
    (by rw [← eH, add_sub_cancel_left]; exact tri_ne r1.ne hw0) e1 e2 e3 (sg_tri _ _) (sg_tri _ _)
    (by rw [tri_mul, Real.mul_self_sqrt r0.le, ← sq, hz])
    (by
      rw [tri_mul, Real.mul_self_sqrt (by linarith), ← sq, eq_sub_of_add_eq' hz', hz, ← tri_one_one,
        tri_sub])
  obtain ⟨x₀, hx₀, hc, y', hy⟩ := exists_x0 F hx h1 h2
  refine ⟨x₀, g₀⁻¹ * x₀⁻¹ * g, F, rfl, by group, hx₀, ?_, hc⟩
  have : mt (g₀⁻¹ * x₀⁻¹ * g)⁻¹ = F.tr * std.rep y' 0 := by
    rw [← std_model, ← hg₀, ← ha, ← mt_mul] at hy
    have e : (g₀⁻¹ * x₀⁻¹ * g)⁻¹ = g⁻¹ * (x₀ * g₀) := by group
    rw [e, mt_mul, hy, ← mul_assoc, mt_inv_mul, one_mul]
  rw [← inv_inv (g₀⁻¹ * x₀⁻¹ * g)]
  refine cenS_inv ?_
  change mt _ * sM = sM * mt _
  rw [this, mul_assoc, std.comm_of_rep, ← mul_assoc, ← mul_assoc, Fr.tr, pr_comm]

end

end LatticeDecay.Hq
end
