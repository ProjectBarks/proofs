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

public import HyperbolicWaveMap.Interface

/-!
# Nondegeneracy of the connection coefficient

No solution of the forced linear system is regular at both ends.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## The connection coefficient `K` is nonzero (Proposition 6.1)

No solution `(ξ, h)` of the forced linear
system `Λ ξ_s = -(1+z²) h + z²`, `Λ h_s = 2ξ - Λ h - z²` on `(0,1)` can tend to `(0,0)` at `z = 0`
and to `(1/2, 1/2)` at `z = 1`.

In the variables `ψ = z h`, `w = 2ξ - z²`, `D = (1-z²) d/dz` the system is `Dψ = w`,
`Dw = 2z³ - Vψ`, `V = 2(1+z²)/z²`. Two explicit polynomial test functions are compared with a
hypothetical solution at `z = 3/4`:
* forward from `0`, the test function `2z⁷/5` and the weighted energy `(1-z²)(Δw² + V Δψ²)`;
* backward from `1`, the test function `3z³/4 - z⁵/4` and the energy `(Δw²/V + Δψ²)/(2-z)`.
Each weighted energy grows at most by the integral of the squared residual. The two bounds on
`ψ(3/4)` are incompatible. -/

open Set Filter Topology

namespace WaveMapProof.Bwd

noncomputable section

/-! ### Small helpers for derivatives -/

lemma hd_add {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := hf.add hg

lemma hd_sub {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y - g y) (f' - g') x := hf.sub hg

lemma hd_mul {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (f' * g x + f x * g') x := hf.mul hg

lemma hd_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => f y ^ 2) (2 * f x * f') x :=
  (hf.pow 2).congr_deriv (by norm_num)

/-- Value of a sparse polynomial. -/
def peval : List (ℝ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (c, n) :: p, z => c * z ^ n + peval p z

/-- Derivative of a sparse polynomial. -/
def pder : List (ℝ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (c, n) :: p, z => c * (n * z ^ (n - 1)) + pder p z

lemma hasDerivAt_peval (p : List (ℝ × ℕ)) (z : ℝ) : HasDerivAt (peval p) (pder p z) z := by
  induction p with
  | nil => exact hasDerivAt_const z 0
  | cons t p ih =>
    obtain ⟨c, n⟩ := t
    exact hd_add ((hasDerivAt_pow n z).const_mul c) ih

lemma continuous_peval (p : List (ℝ × ℕ)) : Continuous (peval p) :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_peval p z).continuousAt

/-- Comparison of endpoint values from the sign of the derivative. -/
lemma le_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h' : ∀ x ∈ Icc a b, 0 ≤ f' x) : f a ≤ f b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h' x (interior_subset hx)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-! ### The certificate -/

def cu1 : List (ℝ × ℕ) := [(2/5, 6)]
def cw1 : List (ℝ × ℕ) := [(-14/5, 8), (14/5, 6)]
def cs1 : List (ℝ × ℕ) := [(-112/5, 8), (192/5, 6), (-88/5, 4), (2, 2)]
def cq1 : List (ℝ × ℕ) := [(3136/225, 18), (-1344/25, 16), (14144/175, 14), (-4504/75, 12),
  (2896/125, 10), (-22/5, 8), (1/3, 6)]
def cg2 : List (ℝ × ℕ) := [(-1/4, 5), (3/4, 3)]
def cw2 : List (ℝ × ℕ) := [(5/4, 6), (-7/2, 4), (9/4, 2)]
def cp2 : List (ℝ × ℕ) := [(-15/2, 5), (27/2, 3), (-6, 1)]
def cq2 : List (ℝ × ℕ) := [(225/176, 11), (-45/8, 9), (1089/112, 7), (-81/10, 5), (3, 3)]

lemma cert1 (z : ℝ) :
    (1 - z ^ 2) * (peval cu1 z + z * pder cu1 z) = peval cw1 z ∧
    z * ((1 - z ^ 2) * pder cw1 z) =
      z * (2 * z ^ 3 - z * peval cs1 z) - 2 * (1 + z ^ 2) * peval cu1 z ∧
    pder cq1 z = z * peval cs1 z ^ 2 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cu1, cw1, cs1, cq1, peval, pder] <;> push_cast <;> ring

lemma cert2 (z : ℝ) :
    (1 - z ^ 2) * pder cg2 z = peval cw2 z ∧
    z ^ 2 * ((1 - z ^ 2) * pder cw2 z) =
      z ^ 2 * (2 * z ^ 3 - (1 - z ^ 2) * peval cp2 z) - 2 * (1 + z ^ 2) * peval cg2 z ∧
    pder cq2 z = peval cp2 z ^ 2 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cg2, cw2, cp2, cq2, peval, pder] <;> push_cast <;> ring

/-- Solutions of the forced linear system on `(0,1)`, in the variable `z`. -/
structure IsForced (ξ h : ℝ → ℝ) : Prop where
  dξ : ∀ z ∈ Ioo (0 : ℝ) 1,
    HasDerivAt ξ ((-(1 + z ^ 2) * h z + z ^ 2) / (z * (1 - z ^ 2))) z
  dh : ∀ z ∈ Ioo (0 : ℝ) 1,
    HasDerivAt h ((2 * ξ z - (1 - z ^ 2) * h z - z ^ 2) / (z * (1 - z ^ 2))) z

/-- `w = 2ξ - z²`. -/
def wOf (ξ : ℝ → ℝ) (z : ℝ) : ℝ := 2 * ξ z - z ^ 2

lemma IsForced.dw {ξ h : ℝ → ℝ} (H : IsForced ξ h) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (wOf ξ) ((2 * z ^ 3 - 2 * (1 + z ^ 2) * h z / z) / (1 - z ^ 2)) z := by
  have h0 : z ≠ 0 := hz.1.ne'
  have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  refine (hd_sub ((H.dξ z hz).const_mul 2) (hd_sq (hasDerivAt_id' z))).congr_deriv ?_
  field_simp
  ring

lemma IsForced.du {ξ h : ℝ → ℝ} (H : IsForced ξ h) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt h ((wOf ξ z - (1 - z ^ 2) * h z) / (z * (1 - z ^ 2))) z :=
  (H.dh z hz).congr_deriv (by unfold wOf; ring)

/-! ### Forward estimate -/

def fwdF (z x y : ℝ) : ℝ :=
  (1 - z ^ 2) * ((2 * x - z ^ 2 - peval cw1 z) ^ 2 + 2 * (1 + z ^ 2) * (y - peval cu1 z) ^ 2)
    - peval cq1 z

def fwd (ξ h : ℝ → ℝ) (z : ℝ) : ℝ := fwdF z (ξ z) (h z)

lemma fwd_aux {W U W' U' s z : ℝ} (hz : 0 < z)
    (hU : z * (1 - z ^ 2) * U' = W - (1 - z ^ 2) * U)
    (hW : z * (1 - z ^ 2) * W' = z ^ 2 * s - 2 * (1 + z ^ 2) * U) :
    -(2 * z * 1) * (W ^ 2 + 2 * (1 + z ^ 2) * U ^ 2) +
      (1 - z ^ 2) * (2 * W * W' + (2 * (2 * z * 1) * U ^ 2 + 2 * (1 + z ^ 2) * (2 * U * U')))
      - z * s ^ 2 / 2 ≤ 0 := by
  have key : z * (-(2 * z * 1) * (W ^ 2 + 2 * (1 + z ^ 2) * U ^ 2) +
      (1 - z ^ 2) * (2 * W * W' + (2 * (2 * z * 1) * U ^ 2 + 2 * (1 + z ^ 2) * (2 * U * U')))
      - z * s ^ 2 / 2) = -((2 * W - s) ^ 2 * z ^ 2 / 2) - 4 * (1 + z ^ 4) * U ^ 2 := by
    linear_combination 2 * W * hW + 4 * (1 + z ^ 2) * U * hU
  have : -((2 * W - s) ^ 2 * z ^ 2 / 2) - 4 * (1 + z ^ 4) * U ^ 2 ≤ 0 := by
    have h2 : 0 ≤ (2 * W - s) ^ 2 * z ^ 2 / 2 := by positivity
    have h3 : 0 ≤ 4 * (1 + z ^ 4) * U ^ 2 := by positivity
    linarith
  rw [← key] at this
  exact nonpos_of_mul_nonpos_right this hz

lemma fwd_le {ξ h : ℝ → ℝ} (H : IsForced ξ h) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    fwd ξ h b ≤ fwd ξ h a := by
  have mem : ∀ z ∈ Icc a b, z ∈ Ioo (0 : ℝ) 1 := fun z hz => ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
  have hd : ∀ z ∈ Icc a b, ∃ d ≤ 0, HasDerivAt (fwd ξ h) d z := by
    intro z hz
    have hz' := mem z hz
    have h0 : z ≠ 0 := hz'.1.ne'
    have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz'.1, hz'.2]
    obtain ⟨c1, c2, c3⟩ := cert1 z
    have hW := hd_sub (H.dw hz') (hasDerivAt_peval cw1 z)
    have hU := hd_sub (H.du hz') (hasDerivAt_peval cu1 z)
    have hsq := hd_sq (hasDerivAt_id' z)
    have hF := hd_sub (hd_mul (hsq.const_sub 1)
      (hd_add (hd_sq hW) (hd_mul ((hsq.const_add 1).const_mul 2) (hd_sq hU))))
      ((hasDerivAt_peval cq1 z).congr_deriv c3)
    refine ⟨_, fwd_aux (s := peval cs1 z) hz'.1 ?_ ?_, hF⟩
    · rw [mul_sub, mul_div_cancel₀ _ (mul_ne_zero h0 h1)]
      linear_combination -c1
    · rw [mul_sub, mul_assoc, mul_div_cancel₀ _ h1]
      have : z * (2 * z ^ 3 - 2 * (1 + z ^ 2) * h z / z) = z * (2 * z ^ 3) - 2 * (1 + z ^ 2) * h z := by
        field_simp
      linear_combination this - c2
  choose! d hd0 hd using hd
  have := le_of_deriv_nonneg (f := fun z => -fwd ξ h z) (f' := fun z => -d z) hab
    (fun z hz => (hd z hz).neg) (fun z hz => neg_nonneg.2 (hd0 z hz))
  linarith

/-! ### Backward estimate -/

def bwdF (z x y : ℝ) : ℝ :=
  (z ^ 2 * (2 * x - z ^ 2 - peval cw2 z) ^ 2 / (2 * (1 + z ^ 2)) + (z * y - peval cg2 z) ^ 2) /
    (2 - z) + peval cq2 z

def bwd (ξ h : ℝ → ℝ) (z : ℝ) : ℝ := bwdF z (ξ z) (h z)

lemma bwd_aux {W V W' V' P z : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (hV : (1 - z ^ 2) * V' = W)
    (hW : z ^ 2 * ((1 - z ^ 2) * W') = z ^ 2 * ((1 - z ^ 2) * P) - 2 * (1 + z ^ 2) * V) :
    0 ≤ ((((2 * z * 1 * W ^ 2 + z ^ 2 * (2 * W * W')) * (2 * (1 + z ^ 2)) -
        z ^ 2 * W ^ 2 * (2 * (2 * z * 1))) / (2 * (1 + z ^ 2)) ^ 2 + 2 * V * V') * (2 - z) -
        (z ^ 2 * W ^ 2 / (2 * (1 + z ^ 2)) + V ^ 2) * -1) / (2 - z) ^ 2
      + P ^ 2 / 4 := by
  have h1 : 0 < 1 - z ^ 2 := by nlinarith
  have h2 : 0 < 2 - z := by linarith
  have hV' : V' = W / (1 - z ^ 2) := by rw [eq_div_iff h1.ne']; linarith
  have hW' : W' = P - 2 * (1 + z ^ 2) * V / (z ^ 2 * (1 - z ^ 2)) := by
    have : z ^ 2 * (1 - z ^ 2) ≠ 0 := by positivity
    field_simp
    linear_combination hW
  subst hV' hW'
  have key : ((((2 * z * 1 * W ^ 2 + z ^ 2 * (2 * W * (P - 2 * (1 + z ^ 2) * V / (z ^ 2 * (1 - z ^ 2))))) * (2 * (1 + z ^ 2)) -
        z ^ 2 * W ^ 2 * (2 * (2 * z * 1))) / (2 * (1 + z ^ 2)) ^ 2 + 2 * V * (W / (1 - z ^ 2))) * (2 - z) -
        (z ^ 2 * W ^ 2 / (2 * (1 + z ^ 2)) + V ^ 2) * -1) / (2 - z) ^ 2
      + P ^ 2 / 4 =
      z * W ^ 2 / ((1 + z ^ 2) ^ 2 * (2 - z)) + V ^ 2 / (2 - z) ^ 2 +
      z ^ 2 / (2 * (1 + z ^ 2)) * (W / (2 - z) + P) ^ 2 + (1 - z ^ 2) / (1 + z ^ 2) * P ^ 2 / 4 := by
    field_simp
    ring
  rw [key]
  positivity

lemma bwd_le {ξ h : ℝ → ℝ} (H : IsForced ξ h) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    bwd ξ h a ≤ bwd ξ h b := by
  have mem : ∀ z ∈ Icc a b, z ∈ Ioo (0 : ℝ) 1 := fun z hz => ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
  have hd : ∀ z ∈ Icc a b, ∃ d, 0 ≤ d ∧ HasDerivAt (bwd ξ h) d z := by
    intro z hz
    have hz' := mem z hz
    have h0 : z ≠ 0 := hz'.1.ne'
    have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz'.1, hz'.2]
    have h2 : 2 - z ≠ 0 := by linarith [hz'.2]
    obtain ⟨c1, c2, c3⟩ := cert2 z
    have hW := hd_sub (H.dw hz') (hasDerivAt_peval cw2 z)
    have hV := hd_sub (hd_mul (hasDerivAt_id' z) (H.du hz')) (hasDerivAt_peval cg2 z)
    have hsq := hd_sq (hasDerivAt_id' z)
    have hE := hd_add ((hd_mul hsq (hd_sq hW)).fun_div ((hsq.const_add 1).const_mul 2)
      (by positivity)) (hd_sq hV)
    have hF := hd_add (hE.fun_div ((hasDerivAt_id' z).const_sub 2) h2)
      ((hasDerivAt_peval cq2 z).congr_deriv c3)
    refine ⟨_, bwd_aux (P := peval cp2 z) hz'.1 hz'.2 ?_ ?_, hF⟩
    · have : z * ((wOf ξ z - (1 - z ^ 2) * h z) / (z * (1 - z ^ 2))) * (1 - z ^ 2) =
          wOf ξ z - (1 - z ^ 2) * h z := by field_simp
      linear_combination this - c1
    · have : (1 - z ^ 2) * ((2 * z ^ 3 - 2 * (1 + z ^ 2) * h z / z) / (1 - z ^ 2)) =
          2 * z ^ 3 - 2 * (1 + z ^ 2) * h z / z := mul_div_cancel₀ _ h1
      have e : z ^ 2 * (2 * z ^ 3 - 2 * (1 + z ^ 2) * h z / z) =
          z ^ 2 * (2 * z ^ 3) - 2 * (1 + z ^ 2) * (z * h z) := by field_simp
      linear_combination z ^ 2 * this + e - c2
  choose! d hd0 hd using hd
  exact le_of_deriv_nonneg hab hd hd0

/-! ### Conclusion -/

lemma fwd_bound {x y : ℝ} (H : fwdF (3/4) x y ≤ 1/500) : 3/4 * y ≤ 11/100 := by
  simp only [fwdF, cw1, cu1, cq1, peval] at H
  norm_num at H
  nlinarith [sq_nonneg (2 * x - (3/4) ^ 2 - (-14/5 * (3/4) ^ 8 + 14/5 * (3/4) ^ 6)),
    sq_nonneg (2 * x)]

lemma bwd_bound {x y : ℝ} (H : bwdF (3/4) x y ≤ peval cq2 1 + 1/500) : 15/100 ≤ 3/4 * y := by
  simp only [bwdF, cw2, cg2, cq2, peval] at H
  norm_num at H
  nlinarith [sq_nonneg (2 * x - (3/4) ^ 2 - (5/4 * (3/4) ^ 6 + (-7/2 * (3/4) ^ 4 + 9/4 * (3/4) ^ 2)))]

lemma tendsto_peval (p : List (ℝ × ℕ)) {l : Filter ℝ} {c : ℝ}
    (hz : Tendsto (fun z : ℝ => z) l (𝓝 c)) : Tendsto (peval p) l (𝓝 (peval p c)) :=
  ((continuous_peval p).tendsto c).comp hz

lemma tendsto_fwd {ξ h : ℝ → ℝ} (hξ : Tendsto ξ (𝓝[>] 0) (𝓝 0)) (hh : Tendsto h (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fwd ξ h) (𝓝[>] 0) (𝓝 (fwdF 0 0 0)) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsq := hz.pow 2
  exact (((tendsto_const_nhds (x := (1:ℝ))).sub hsq).mul
    (((((hξ.const_mul 2).sub hsq).sub (tendsto_peval cw1 hz)).pow 2).add
      ((((tendsto_const_nhds (x := (1:ℝ))).add hsq).const_mul 2).mul
        ((hh.sub (tendsto_peval cu1 hz)).pow 2)))).sub (tendsto_peval cq1 hz)

lemma tendsto_bwd {ξ h : ℝ → ℝ} (hξ : Tendsto ξ (𝓝[<] 1) (𝓝 (1/2)))
    (hh : Tendsto h (𝓝[<] 1) (𝓝 (1/2))) :
    Tendsto (bwd ξ h) (𝓝[<] 1) (𝓝 (bwdF 1 (1/2) (1/2))) := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsq := hz.pow 2
  exact ((((hsq.mul ((((hξ.const_mul 2).sub hsq).sub (tendsto_peval cw2 hz)).pow 2)).div
    (((tendsto_const_nhds (x := (1:ℝ))).add hsq).const_mul 2) (by norm_num)).add
    (((hz.mul hh).sub (tendsto_peval cg2 hz)).pow 2)).div
    ((tendsto_const_nhds (x := (2:ℝ))).sub hz) (by norm_num)).add (tendsto_peval cq2 hz)

/-- **Proposition 6.1.** No solution of the forced linear system
`Λ ξ_s = -(1+z²) h + z²`, `Λ h_s = 2ξ - Λ h - z²` on `(0,1)` tends to `(0,0)` as `z → 0` and to
`(1/2,1/2)` as `z → 1`. -/
theorem no_connecting_solution {ξ h : ℝ → ℝ} (H : IsForced ξ h)
    (hξ0 : Tendsto ξ (𝓝[>] 0) (𝓝 0)) (hh0 : Tendsto h (𝓝[>] 0) (𝓝 0))
    (hξ1 : Tendsto ξ (𝓝[<] 1) (𝓝 (1/2))) (hh1 : Tendsto h (𝓝[<] 1) (𝓝 (1/2))) : False := by
  have e0 : fwdF 0 0 0 = 0 := by simp [fwdF, cw1, cu1, cq1, peval]
  have e1 : bwdF 1 (1/2) (1/2) = peval cq2 1 := by norm_num [bwdF, cw2, cg2, peval]
  have t0 := tendsto_fwd hξ0 hh0
  have t1 := tendsto_bwd hξ1 hh1
  rw [e0] at t0; rw [e1] at t1
  obtain ⟨a, ha, ha'⟩ := ((t0.eventually (gt_mem_nhds (show (0:ℝ) < 1/500 by norm_num))).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 3/4 by norm_num))).exists
  obtain ⟨b, hb, hb'⟩ := ((t1.eventually (gt_mem_nhds (show peval cq2 1 < peval cq2 1 + 1/500 by
    linarith))).and (Ioo_mem_nhdsLT (show (3/4:ℝ) < 1 by norm_num))).exists
  have A := fwd_bound ((fwd_le H ha'.1 ha'.2.le (by norm_num)).trans ha.le)
  have B := bwd_bound ((bwd_le H (by norm_num) hb'.1.le hb'.2).trans hb.le)
  linarith

end
end WaveMapProof.Bwd
end

end
