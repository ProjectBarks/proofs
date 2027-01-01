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
public import DegreeSixKernel.LatticeDecay.Hq.Match
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Placing an element in the double coset of the model -/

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
/-! ### Solving in coordinates -/

/-- Hilbert's Theorem 90 for `sg`. -/
theorem hilb90 {u : T3} (hu : u * sg u = 1) : ∃ y : T3, (∀ i, y i ≠ 0) ∧ sg y = u * y := by
  have h0 : u 0 * starRingEnd ℂ (u 2) = 1 := congrFun hu 0
  have h1 : u 1 * starRingEnd ℂ (u 1) = 1 := congrFun hu 1
  have h2 : u 2 * starRingEnd ℂ (u 0) = 1 := congrFun hu 2
  have hu0 : u 0 ≠ 0 := left_ne_zero_of_mul_eq_one h0
  obtain ⟨y, hy, hy'⟩ : ∃ y : ℂ, y ≠ 0 ∧ starRingEnd ℂ y = u 1 * y := by
    by_cases e : u 1 = -1
    · exact ⟨Complex.I, Complex.I_ne_zero, by simp [e]⟩
    · refine ⟨1 + starRingEnd ℂ (u 1), fun h ↦ e ?_, ?_⟩
      · have : u 1 * (1 + starRingEnd ℂ (u 1)) = 0 := by rw [h, mul_zero]
        rw [mul_add, h1, mul_one] at this
        exact eq_neg_of_add_eq_zero_left this
      · rw [map_add, map_one, Complex.conj_conj, mul_add, h1, mul_one, add_comm]
  refine ⟨![1, y, starRingEnd ℂ (u 0)], fun i ↦ ?_, t3_ext ?_ hy' ?_⟩
  · fin_cases i
    exacts [one_ne_zero, hy, by simpa using hu0]
  · simp
  · simp [h2]

theorem t3_ne {a b c : T3} (h : a * b = c) (hc : ∀ i, c i ≠ 0) (i : Fin 3) : a i ≠ 0 :=
  left_ne_zero_of_mul (a := a i) (b := b i) (by rw [← Pi.mul_apply, h]; exact hc i)

theorem t3_inv {a : T3} (ha : ∀ i, a i ≠ 0) : a * a⁻¹ = 1 := funext fun i ↦ mul_inv_cancel₀ (ha i)

/-- **Lemma 2 in coordinates.** -/
theorem match_t3 {a b a' b' h α β : T3} (hs : sg h = h) (h0 : ∀ i, h i ≠ 0)
    (h1 : ∀ i, (h - 1) i ≠ 0) (e1 : a * a' = h) (e2 : b * sg b' = h - 1)
    (e3 : a * b' + b * sg a' = 0) (hα : sg α = α) (hβ : sg β = β) (hα2 : α * α = h)
    (hβ2 : β * β = 1 - h) :
    ∃ x y : T3, (∀ i, x i ≠ 0) ∧ x * α = a * y ∧ x * β = b * sg y := by
  have f1 : sg a * sg a' = h := by rw [← sg_mul, e1, hs]
  have f2 : sg b * b' = h - 1 := by rw [← hs, ← sg_one, ← sg_sub, ← e2, sg_mul, sg_sg]
  have na := t3_ne e1 h0
  have nb := t3_ne e2 h1
  have nα := t3_ne hα2 h0
  obtain ⟨y, ny, hy⟩ := hilb90 (u := β * a / (α * b)) (by
    rw [sg_div, sg_mul, sg_mul, hα, hβ]
    funext i
    have hd : α i * b i * (α i * sg b i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (nα i) (nb i)) (mul_ne_zero (nα i) (t3_ne f2 h1 i))
    change β i * a i / (α i * b i) * (β i * sg a i / (α i * sg b i)) = 1
    rw [div_mul_div_comm, div_eq_one_iff_eq hd]
    have e1 : a i * a' i = h i := congrFun e1 i
    have e3 : a i * b' i + b i * sg a' i = 0 := congrFun e3 i
    have f1 : sg a i * sg a' i = h i := congrFun f1 i
    have f2 : sg b i * b' i = h i - 1 := congrFun f2 i
    calc β i * a i * (β i * sg a i) = (β * β) i * (a i * sg a i) := by rw [Pi.mul_apply]; ring
      _ = -(sg b i * b' i) * (a i * sg a i) := by rw [hβ2, f2, Pi.sub_apply, Pi.one_apply]; ring
      _ = (sg a i * sg a' i) * (b i * sg b i) - (sg a i * sg b i) * (a i * b' i + b i * sg a' i) := by
        ring
      _ = (α * α) i * (b i * sg b i) := by rw [f1, e3, hα2]; ring
      _ = _ := by rw [Pi.mul_apply]; ring)
  refine ⟨a * y / α, y, fun i ↦ div_ne_zero (mul_ne_zero (na i) (ny i)) (nα i),
    funext fun i ↦ div_mul_cancel₀ _ (nα i), ?_⟩
  rw [hy]; funext i
  have := nα i; have := nb i
  change a i * y i / α i * β i = b i * (β i * a i / (α i * b i) * y i)
  field_simp

/-! ### Transport -/

/-- The change from the standard frame to `F`. -/
def Fr.tr (F : Fr) : MH := pr (F.X * std.Y) 0
/-- Its inverse. -/
def Fr.tr' (F : Fr) : MH := pr (std.X * F.Y) 0

theorem pr_mul_l (C A B : MC) : pr C 0 * pr A B = pr (C * A) (C * B) := by simp [pr_mul]
theorem pr_mul_r (C A B : MC) : pr A B * pr C 0 = pr (A * C) (B * cj C) := by simp [pr_mul]

theorem Fr.tr_rep (F : Fr) (a b : T3) : F.tr * std.rep a b = F.rep a b * F.tr := by
  simp [Fr.tr, Fr.rep, Fr.ca, Fr.cb, pr_mul_l, pr_mul_r, mul_assoc]

theorem Fr.tr_tr' (F : Fr) : F.tr * F.tr' = 1 := by
  rw [← pr_one]; simp [Fr.tr, Fr.tr', pr_mul_l, mul_assoc, F.xy]

theorem Fr.tr'_tr (F : Fr) : F.tr' * F.tr = 1 := by
  rw [← pr_one]; simp [Fr.tr, Fr.tr', pr_mul_l, mul_assoc, std.xy]

theorem Fr.rep_mul_l (F : Fr) (x a b : T3) : F.rep x 0 * F.rep a b = F.rep (x * a) (x * b) := by
  simp [Fr.rep_mul]
theorem Fr.rep_mul_r (F : Fr) (x a b : T3) : F.rep a b * F.rep x 0 = F.rep (a * x) (b * sg x) := by
  simp [Fr.rep_mul]

theorem Fr.comm_of_rep (F : Fr) (x : T3) : F.rep x 0 * sM = sM * F.rep x 0 := by
  rw [Fr.sM_mul_rep, neg_zero]

theorem Fr.pb_rep (F : Fr) {x b : T3} (h : F.rep x b * sM = sM * F.rep x b) : b = 0 := by
  have := pb_eq_zero h
  exact diagonal_injective (F.cb_inj (this.trans (by rw [Fr.dzero, Fr.cb_zero])))

/-- Conjugation by `i`. -/
def cM (M : MH) : MH := pr (pa M) (-pb M)

theorem cM_rep (F : Fr) (a b : T3) : cM (F.rep a b) = F.rep a (-b) := by
  rw [cM, Fr.rep, Fr.rep, pa_pr, pb_pr, Fr.cb_neg, Fr.dneg]

/-! ### Elements of `SL₃(ℍ)` -/

/-- The element with given matrix and inverse. -/
def mkS (A B : MH) (h1 : A * B = 1) (h2 : B * A = 1) (h : rdet A = 1) : SLH :=
  ⟨⟨A, B, h1, h2⟩, mem_slH.2 h⟩

theorem exists_gdet_eq {n A M : Type} [Fintype n] [DecidableEq n] [DivisionRing A] [Monoid M]
    (o : n) (ν : GL n A →* M) (hν : ∀ g ∈ El n A, ν g = 1) (g : GL n A) :
    ∃ a : Aˣ, ν g = ν (dg o a) := by
  obtain ⟨a, ha⟩ := exists_dg_inv_mul_mem o g
  exact ⟨a, by rw [← mul_one (ν (dg o a)), ← hν _ ha, ← map_mul, mul_inv_cancel_left]⟩

theorem gdet_pos (g : GH) : 0 < gdet g := by
  obtain ⟨a, ha⟩ := exists_gdet_eq (n := Fin 3) (A := ℍ) 0 gdet.toHomUnits
    (fun _ h ↦ el_le_slH h) g
  have e : gdet g = normSq (a : ℍ) ^ 2 := (congrArg Units.val ha).trans (gdet_dg 0 a)
  rw [e]
  exact pow_pos (lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.2 a.ne_zero))) 2

theorem rdet_scale (t : ℝ) : rdet (std.rep (tri t 1) 0) = t ^ 4 := by
  have : emb t 1 = rdiag ![1, t, 1] := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [emb, blk, rdiag, Matrix.diagonal_apply]
  rw [std_emb, this, rdet_rdiag]; simp [Fin.prod_univ_three]

/-- The elements `emb (±1) w` with `‖w‖ = 1`. -/
def kset : Set SLH := {k | ∃ (r : ℝ) (w : ℂ), |r| = 1 ∧ ‖w‖ = 1 ∧ mt k = emb r w}

theorem emb_mid (r : ℝ) (w : ℂ) : emb r w 1 1 = r := rfl

theorem mt_inv_of {g : SLH} {M : MH} (h : mt g * M = 1) : mt g⁻¹ = M := by
  rw [← mul_one (mt g⁻¹), ← h, ← mul_assoc, mt_inv_mul, one_mul]

theorem emb_one : emb 1 1 = 1 := by rw [← std_emb, tri_one_one, Fr.rep_one]

theorem kset_sub : kset ⊆ unit0 := by
  rintro k ⟨r, w, hr, hw, hk⟩
  have hr2 : r * r = 1 := by rw [← abs_mul_abs_self r, hr, one_mul]
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  have hi : mt k⁻¹ = emb r w⁻¹ := mt_inv_of (by
    rw [hk, emb_mul, hr2, mul_inv_cancel₀ hw0, emb_one])
  refine ⟨?_, ?_⟩ <;> simp only [hk, hi, emb_mid, norm_coe, Real.norm_eq_abs, hr]

theorem emb_comm (r r' : ℝ) (w w' : ℂ) : emb r w * emb r' w' = emb r' w' * emb r w := by
  rw [emb_mul, emb_mul, mul_comm, mul_comm w]

theorem kset_comm : ∀ k ∈ kset, ∀ l, k * line.at' l = line.at' l * k := by
  rintro k ⟨r, w, -, -, hk⟩ l
  exact ext_mt (by rw [mt_mul, mt_mul, hk, mt_line, emb_comm])

end

end LatticeDecay.Hq
end
