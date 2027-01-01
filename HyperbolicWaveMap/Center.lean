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

public import HyperbolicWaveMap.Shadowing

/-!
# Solutions regular at the center

A Volterra solver, the family of solutions regular at the center, continuous continuation of
solutions and global existence for the inner system.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-!
## A contraction solver for `v i x = x ∫₀¹ s^(k i) f(s x, v (s x)) i ds`

This is the integral form of `x v_x = -k v + x f(x, v)` with `v 0 = 0`.
-/

open Set Filter Topology Metric

namespace WaveMapProof.Fwd


noncomputable section

/-- `∫₀¹ s^k g(s x) ds`. -/
def avg (k : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s ^ k * g (s * x)

theorem continuous_avg (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) : Continuous (avg k g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x s => s ^ k * g (s * x)) (by fun_prop) 0 1

theorem abs_avg_le (k : ℕ) {g : ℝ → ℝ} {x M : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, |g (s * x)| ≤ M) : |avg k g x| ≤ M := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M)
    (f := fun s => s ^ k * g (s * x)) (fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.1.le k)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.1.le hs.2)).trans
        (h s ⟨hs.1.le, hs.2⟩))
  simpa [avg] using this

theorem avg_sub (k : ℕ) {g g' : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g') (x : ℝ) :
    avg k g x - avg k g' x = avg k (fun y => g y - g' y) x := by
  unfold avg
  rw [← intervalIntegral.integral_sub]
  · simp only [mul_sub]
  · exact (by fun_prop : Continuous fun s : ℝ => s ^ k * g (s * x)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun s : ℝ => s ^ k * g' (s * x)).intervalIntegrable _ _

theorem pow_mul_avg (k : ℕ) (g : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    x ^ (k + 1) * avg k g x = ∫ y in (0 : ℝ)..x, y ^ k * g y := by
  have := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1) (fun y => y ^ k * g y) hx
  simp only [zero_mul, one_mul, smul_eq_mul] at this
  have e : avg k g x = (x ^ k)⁻¹ * ∫ s in (0 : ℝ)..1, (s * x) ^ k * g (s * x) := by
    rw [avg, ← intervalIntegral.integral_const_mul]
    congr 1; funext s; rw [mul_pow]; field_simp
  rw [e, this]; field_simp; ring

/-- Derivative of `x^(k+1) avg k g x`. -/
theorem hasDerivAt_pow_mul_avg (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun x => x ^ (k + 1) * avg k g x) (x ^ k * g x) x := by
  have hc : Continuous fun y => y ^ k * g y := by fun_prop
  refine ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ?_)
  by_cases hy : y = 0
  · simp [hy]
  · exact pow_mul_avg k g hy

variable {ι : Type} [Fintype ι]

/-- The Volterra operator. -/
def vop (k : ι → ℕ) (g : ℝ → ι → ℝ) (x : ℝ) : ι → ℝ := fun i => x * avg (k i) (fun y => g y i) x

theorem continuous_vop (k : ι → ℕ) {g : ℝ → ι → ℝ} (hg : Continuous g) : Continuous (vop k g) :=
  continuous_pi fun i => continuous_id.mul (continuous_avg (k i) ((continuous_apply i).comp hg))

theorem norm_vop_le (k : ι → ℕ) {g : ℝ → ι → ℝ} {x M ρ : ℝ} (hx : x ∈ Icc 0 ρ) (hM : 0 ≤ M)
    (h : ∀ y ∈ Icc 0 ρ, ‖g y‖ ≤ M) : ‖vop k g x‖ ≤ ρ * M := by
  have hρ : 0 ≤ ρ := hx.1.trans hx.2
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [vop, norm_mul, Real.norm_of_nonneg hx.1, Real.norm_eq_abs]
  refine mul_le_mul hx.2 (abs_avg_le _ fun s hs => ?_) (abs_nonneg _) hρ
  have hy : s * x ∈ Icc 0 ρ :=
    ⟨mul_nonneg hs.1 hx.1, (mul_le_of_le_one_left hx.1 hs.2).trans hx.2⟩
  exact (norm_le_pi_norm (g (s * x)) i).trans (h _ hy)

theorem vop_sub (k : ι → ℕ) {g g' : ℝ → ι → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (x : ℝ) : vop k g x - vop k g' x = vop k (fun y => g y - g' y) x := by
  funext i
  simp only [vop, Pi.sub_apply, ← mul_sub]
  rw [avg_sub _ (by fun_prop) (by fun_prop)]

/-- Clamp to `[0, ρ]`. -/
def cl (ρ x : ℝ) : ℝ := max 0 (min ρ x)

theorem cl_mem {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) : cl ρ x ∈ Icc 0 ρ :=
  ⟨le_max_left _ _, max_le hρ (min_le_left _ _)⟩

theorem cl_eq {ρ x : ℝ} (hx : x ∈ Icc 0 ρ) : cl ρ x = x := by
  rw [cl, min_eq_right hx.2, max_eq_right hx.1]

theorem continuous_cl (ρ : ℝ) : Continuous (cl ρ) := by unfold cl; fun_prop

/-- **Existence and stability for the Volterra equation.** For a family of fields `f θ` that is
bounded by `M` and `L`-Lipschitz in the state on the unit ball, and `L`-Lipschitz in `θ`, the
equation `v = vop k (f θ · (v ·))` on `[0, ρ]` has a solution depending Lipschitz continuously
on `θ`. -/
theorem exists_volterra_family {Θ : Type} [PseudoMetricSpace Θ] (k : ι → ℕ) (S : Set Θ)
    (f : Θ → ℝ → (ι → ℝ) → ι → ℝ) {ρ M L : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hρM : ρ * M ≤ 1 / 2) (hρL : ρ * L ≤ 1 / 4)
    (hc : ∀ θ ∈ S, Continuous fun p : ℝ × (ι → ℝ) => f θ (cl ρ p.1) (TauCeti.radialRetraction 1 p.2))
    (hb : ∀ θ ∈ S, ∀ x ∈ Icc 0 ρ, ∀ v, ‖v‖ ≤ 1 → ‖f θ x v‖ ≤ M)
    (hl : ∀ θ ∈ S, ∀ θ' ∈ S, ∀ x ∈ Icc 0 ρ, ∀ v v', ‖v‖ ≤ 1 → ‖v'‖ ≤ 1 →
      ‖f θ x v - f θ' x v'‖ ≤ L * (dist θ θ' + ‖v - v'‖)) :
    ∃ v : Θ → ℝ → ι → ℝ,
      (∀ θ ∈ S, Continuous (v θ) ∧ ∀ x ∈ Icc 0 ρ, ‖v θ x‖ ≤ 1 / 2 ∧
        v θ x = vop k (fun y => f θ (cl ρ y) (v θ y)) x) ∧
      ∀ θ ∈ S, ∀ θ' ∈ S, ∀ x, ‖v θ x - v θ' x‖ ≤ dist θ θ' := by
  classical
  let ret : (ι → ℝ) → ι → ℝ := TauCeti.radialRetraction 1
  have hret : ∀ v, ‖ret v‖ ≤ 1 := fun v =>
    mem_closedBall_zero_iff.1 (TauCeti.radialRetraction_mem_closedBall zero_le_one v)
  have hretl : LipschitzWith 2 ret := TauCeti.lipschitzWith_radialRetraction zero_le_one
  let ext : C(Icc (0 : ℝ) ρ, ι → ℝ) → ℝ → ι → ℝ := fun v y => v (projIcc 0 ρ hρ.le y)
  let src : Θ → C(Icc (0 : ℝ) ρ, ι → ℝ) → ℝ → ι → ℝ := fun θ v y => f θ (cl ρ y) (ret (ext v y))
  have cext : ∀ v, Continuous (ext v) := fun v => v.continuous.comp continuous_projIcc
  have csrc : ∀ θ ∈ S, ∀ v, Continuous (src θ v) := fun θ hθ v =>
    (hc θ hθ).comp (continuous_id.prodMk (cext v))
  let T : Θ → C(Icc (0 : ℝ) ρ, ι → ℝ) → C(Icc (0 : ℝ) ρ, ι → ℝ) := fun θ v =>
    if hθ : θ ∈ S then ⟨fun x => vop k (src θ v) x,
      (continuous_vop k (csrc θ hθ v)).comp continuous_subtype_val⟩ else v
  have Tapp : ∀ θ ∈ S, ∀ v (x : Icc (0 : ℝ) ρ), T θ v x = vop k (src θ v) x := by
    intro θ hθ v x; simp only [T, dite_eq_left hθ]; rfl
  have Tdiff : ∀ θ ∈ S, ∀ θ' ∈ S, ∀ v v', dist (T θ v) (T θ' v') ≤
      ρ * (L * (dist θ θ' + 2 * dist v v')) := by
    intro θ hθ θ' hθ' v v'
    refine (ContinuousMap.dist_le (by positivity)).2 fun x => ?_
    rw [Tapp θ hθ, Tapp θ' hθ', dist_eq_norm, vop_sub k (csrc θ hθ v) (csrc θ' hθ' v')]
    refine norm_vop_le k x.2 (by positivity) fun y _ => (hl θ hθ θ' hθ' _ (cl_mem hρ.le y) _ _
      (hret _) (hret _)).trans ?_
    gcongr
    have h1 := hretl.dist_le_mul (ext v y) (ext v' y)
    rw [dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (by norm_num))
  have contr : ∀ θ ∈ S, ContractingWith (1 / 2) (T θ) := by
    intro θ hθ
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v v' => (Tdiff θ hθ θ hθ v v').trans ?_⟩
    simp only [dist_self, zero_add]
    push_cast
    nlinarith [dist_nonneg (x := v) (y := v')]
  let sol : Θ → C(Icc (0 : ℝ) ρ, ι → ℝ) := fun θ =>
    if hθ : θ ∈ S then ContractingWith.fixedPoint (T θ) (contr θ hθ) else 0
  have fix : ∀ θ ∈ S, T θ (sol θ) = sol θ := by
    intro θ hθ; simp only [sol, dite_eq_left hθ]; exact (contr θ hθ).fixedPoint_isFixedPt
  have solEq : ∀ θ ∈ S, ∀ x : Icc (0 : ℝ) ρ, sol θ x = vop k (src θ (sol θ)) x := by
    intro θ hθ x; rw [← Tapp θ hθ, fix θ hθ]
  have solB : ∀ θ ∈ S, ∀ x, ‖sol θ x‖ ≤ 1 / 2 := by
    intro θ hθ x; rw [solEq θ hθ]
    exact (norm_vop_le k x.2 hM fun y _ => hb θ hθ _ (cl_mem hρ.le y) _ (hret _)).trans hρM
  refine ⟨fun θ => ext (sol θ), fun θ hθ => ⟨cext _, fun x hx => ⟨solB θ hθ _, ?_⟩⟩, ?_⟩
  · have e : src θ (sol θ) = fun y => f θ (cl ρ y) (ext (sol θ) y) := by
      funext y; simp only [src, ret, ext]
      rw [TauCeti.radialRetraction_of_norm_le (r := 1) ((solB θ hθ _).trans (by norm_num))]
    rw [← e]
    simp only [ext, projIcc_of_mem hρ.le hx]
    exact solEq θ hθ _
  · intro θ hθ θ' hθ' x
    have := (contr θ hθ).dist_fixedPoint_fixedPoint_of_dist_le' (T θ') (fix θ hθ) (fix θ' hθ')
      (C := 1 / 4 * dist θ θ') fun z => (Tdiff θ hθ θ' hθ' z z).trans (by
        simp only [dist_self, mul_zero, add_zero]
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hρL dist_nonneg)
    rw [← dist_eq_norm]
    refine (ContinuousMap.dist_apply_le_dist _).trans (this.trans ?_)
    norm_num; linarith [dist_nonneg (x := θ) (y := θ')]

end

end WaveMapProof.Fwd
end

section
/-!
## Solutions regular at the center (Lemma 3.1)

In the variable `x = exp σ` the unknowns are `v = (X / x - 1, q / x, P / x)`.
-/

open Set Filter Topology Real Metric

namespace WaveMapProof.Fwd

noncomputable section

/-- Admissible parameters `(e, δ)`, `w = 1 + δ`. -/
def parSet : Set (ℝ × ℝ) := Icc 0 (1 / 4) ×ˢ Icc (-(1 / 2)) (1 / 2)

def cker : Fin 3 → ℕ := ![0, 2, 2]

/-- The field of the center problem, with `r = 1 / (1 - e x²)` supplied. -/
def cfieldR (e w x r a m n : ℝ) : Fin 3 → ℝ :=
  ![-(1 + a) * m - e * (n + x * (1 + a)) * r * (2 * x * m - w - 1),
    (1 + a) ^ 2 + e * r * (x ^ 2 * (1 + a) ^ 2 - w - n ^ 2),
    m * n + ((1 + a) + e * x * n) * r * (2 * x * m - w - 1)]

def cfield (θ : ℝ × ℝ) (x : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cfieldR θ.1 (1 + θ.2) x (1 - θ.1 * x ^ 2)⁻¹ (v 0) (v 1) (v 2)

def cdom : Set ((ℝ × ℝ) × ℝ × (Fin 3 → ℝ)) := parSet ×ˢ Icc 0 1 ×ˢ closedBall 0 1

theorem cdom_pos {θ : ℝ × ℝ} {x : ℝ} (hθ : θ ∈ parSet) (hx : x ∈ Icc (0 : ℝ) 1) :
    1 - θ.1 * x ^ 2 ≠ 0 := by
  obtain ⟨⟨e0, e1⟩, -⟩ := hθ
  have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have : θ.1 * x ^ 2 ≤ 1 / 4 := (mul_le_of_le_one_right e0 this).trans e1
  intro h; linarith

theorem contDiff_cfieldR {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {e w x r a m n : A → ℝ} (he : ContDiff ℝ 1 e) (hw : ContDiff ℝ 1 w) (hx : ContDiff ℝ 1 x)
    (hr : ContDiff ℝ 1 r) (ha : ContDiff ℝ 1 a) (hm : ContDiff ℝ 1 m) (hn : ContDiff ℝ 1 n) :
    ContDiff ℝ 1 fun p => cfieldR (e p) (w p) (x p) (r p) (a p) (m p) (n p) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [cfieldR] <;> fun_prop

theorem contDiffOn_cfield :
    ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ × (Fin 3 → ℝ) => cfield p.1 p.2.1 p.2.2) cdom := by
  have hd : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ × (Fin 3 → ℝ) => 1 - p.1.1 * p.2.1 ^ 2) := by
    fun_prop
  have hr : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ × (Fin 3 → ℝ) => (1 - p.1.1 * p.2.1 ^ 2)⁻¹) cdom :=
    hd.contDiffOn.inv fun p hp => cdom_pos hp.1 hp.2.1
  have hF := contDiff_cfieldR (A := ((ℝ × ℝ) × ℝ × (Fin 3 → ℝ)) × ℝ) (e := fun p => p.1.1.1)
    (w := fun p => 1 + p.1.1.2) (x := fun p => p.1.2.1) (r := fun p => p.2)
    (a := fun p => p.1.2.2 0) (m := fun p => p.1.2.2 1) (n := fun p => p.1.2.2 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)
  exact hF.comp_contDiffOn (f := fun p : (ℝ × ℝ) × ℝ × (Fin 3 → ℝ) =>
    (p, (1 - p.1.1 * p.2.1 ^ 2)⁻¹)) (contDiffOn_id.prodMk hr)

theorem cfield_bounds : ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
    (∀ θ ∈ parSet, ∀ x ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ 1 → ‖cfield θ x v‖ ≤ M) ∧
    ∀ θ ∈ parSet, ∀ θ' ∈ parSet, ∀ x ∈ Icc (0 : ℝ) 1, ∀ v v', ‖v‖ ≤ 1 → ‖v'‖ ≤ 1 →
      ‖cfield θ x v - cfield θ' x v'‖ ≤ L * (dist θ θ' + ‖v - v'‖) := by
  have hK : IsCompact cdom :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hC : Convex ℝ cdom :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).prod ((convex_Icc _ _).prod (convex_closedBall _ _))
  obtain ⟨L, hL⟩ := contDiffOn_cfield.exists_lipschitzOnWith one_ne_zero hC hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn contDiffOn_cfield.continuousOn
  refine ⟨max M 0, L, le_max_right _ _, L.2, fun θ hθ x hx v hv => ?_,
    fun θ hθ θ' hθ' x hx v v' hv hv' => ?_⟩
  · exact (hM (θ, x, v) ⟨hθ, hx, mem_closedBall_zero_iff.2 hv⟩).trans (le_max_left _ _)
  · have := hL.dist_le_mul (θ, x, v) ⟨hθ, hx, mem_closedBall_zero_iff.2 hv⟩ (θ', x, v')
      ⟨hθ', hx, mem_closedBall_zero_iff.2 hv'⟩
    rw [dist_eq_norm] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    rw [← dist_eq_norm]
    have h1 := dist_nonneg (x := θ) (y := θ')
    have h2 := dist_nonneg (x := v) (y := v')
    show max (dist θ θ') (max (dist x x) (dist v v')) ≤ _
    rw [dist_self]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))

theorem continuous_cfield {A : Type} [TopologicalSpace A] {θ : ℝ × ℝ} (hθ : θ ∈ parSet) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {x : A → ℝ} {v : A → Fin 3 → ℝ} (hx0 : Continuous x)
    (hv : Continuous v) : Continuous fun y => cfield θ (cl ρ (x y)) (v y) := by
  have hx : Continuous fun y => cl ρ (x y) := (continuous_cl ρ).comp hx0
  have hr : Continuous fun y => (1 - θ.1 * cl ρ (x y) ^ 2)⁻¹ :=
    Continuous.inv₀ (f := fun y => 1 - θ.1 * cl ρ (x y) ^ 2) (by fun_prop) fun y =>
      cdom_pos hθ ⟨(cl_mem hρ _).1, (cl_mem hρ _).2.trans hρ1⟩
  have h0 : Continuous fun y => v y 0 := (continuous_apply 0).comp hv
  have h1 : Continuous fun y => v y 1 := (continuous_apply 1).comp hv
  have h2 : Continuous fun y => v y 2 := (continuous_apply 2).comp hv
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [cfield, cfieldR] <;> fun_prop

/-- Algebra linking the center field to the system. -/
theorem cfield_eq (e w x r a m n : ℝ) :
    x * (1 + a) + x * (x * cfieldR e w x r a m n 0) = fX e w x r (x * (1 + a)) (x * m) (x * n) ∧
    x ^ 2 * cfieldR e w x r a m n 1 - x * m = fQ e w x r (x * (1 + a)) (x * m) (x * n) ∧
    x ^ 2 * cfieldR e w x r a m n 2 - x * n = fP e w x r (x * (1 + a)) (x * m) (x * n) := by
  simp [cfieldR, fX, fQ, fP, pX, pQ]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The curves attached to a continuous source `g`. -/
def cX (g : ℝ → Fin 3 → ℝ) (σ : ℝ) : ℝ :=
  exp σ * (1 + exp σ ^ (0 + 1) * avg 0 (fun y => g y 0) (exp σ))
def cY (g : ℝ → Fin 3 → ℝ) (i : Fin 3) (σ : ℝ) : ℝ :=
  exp (-σ) * (exp σ ^ (2 + 1) * avg 2 (fun y => g y i) (exp σ))

theorem exp_mul_exp_neg (σ : ℝ) : exp (-σ) * exp σ = 1 := by rw [← exp_add]; simp

theorem cX_eq (g : ℝ → Fin 3 → ℝ) (σ : ℝ) : cX g σ = exp σ * (1 + vop cker g (exp σ) 0) := by
  simp [cX, vop, cker]

theorem cY_eq (g : ℝ → Fin 3 → ℝ) {i : Fin 3} (hi : cker i = 2) (σ : ℝ) :
    cY g i σ = exp σ * vop cker g (exp σ) i := by
  simp only [cY, vop, hi]
  linear_combination (exp σ ^ 2 * avg 2 (fun y => g y i) (exp σ)) * exp_mul_exp_neg σ

theorem hasDerivAt_cY {g : ℝ → Fin 3 → ℝ} (hg : Continuous g) (i : Fin 3) (σ : ℝ) :
    HasDerivAt (cY g i) (exp σ ^ 2 * g (exp σ) i - cY g i σ) σ := by
  have h := (hasDerivAt_pow_mul_avg 2 (g := fun y => g y i) ((continuous_apply i).comp hg)
    (exp σ)).comp σ
    (hasDerivAt_exp σ)
  refine ((hasDerivAt_neg σ).exp.mul h).congr_deriv ?_
  simp only [cY, Function.comp_apply]
  linear_combination (exp σ ^ 2 * g (exp σ) i) * exp_mul_exp_neg σ

theorem solAt_center {θ : ℝ × ℝ} {g : ℝ → Fin 3 → ℝ} (hg : Continuous g) {σ : ℝ}
    (hσ : g (exp σ) = cfield θ (exp σ) (vop cker g (exp σ))) :
    SolAt θ.1 (1 + θ.2) (cX g) (cY g 1) (cY g 2) σ := by
  have h := (hasDerivAt_pow_mul_avg 0 (g := fun y => g y 0) ((continuous_apply 0).comp hg)
    (exp σ)).comp σ
    (hasDerivAt_exp σ)
  have dX := (hasDerivAt_exp σ).mul (h.const_add 1)
  have dq := hasDerivAt_cY hg 1 σ
  have dP := hasDerivAt_cY hg 2 σ
  obtain ⟨e1, e2, e3⟩ := cfield_eq θ.1 (1 + θ.2) (exp σ) (rr θ.1 σ) (vop cker g (exp σ) 0)
    (vop cker g (exp σ) 1) (vop cker g (exp σ) 2)
  have hσ' : g (exp σ) = cfieldR θ.1 (1 + θ.2) (exp σ) (rr θ.1 σ) (vop cker g (exp σ) 0)
    (vop cker g (exp σ) 1) (vop cker g (exp σ) 2) := hσ
  rw [← hσ'] at e1 e2 e3
  unfold SolAt
  rw [cX_eq, cY_eq g (i := 1) rfl, cY_eq g (i := 2) rfl]
  rw [cY_eq g (i := 1) rfl] at dq
  rw [cY_eq g (i := 2) rfl] at dP
  refine ⟨dX.congr_deriv ?_, dq.congr_deriv e2, dP.congr_deriv e3⟩
  rw [← e1, ← cX_eq]
  simp only [cX, Function.comp_apply]; ring

/-- Limits at the center in inner variables. -/
def CenterLim (X q P : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, Tendsto (fun σ => X σ / exp σ) atBot (𝓝 a) ∧
    Tendsto (fun σ => q σ / exp σ ^ 2) atBot (𝓝 b) ∧
    Tendsto (fun σ => P σ / exp σ ^ 2) atBot (𝓝 c)

theorem centerLim_c {g : ℝ → Fin 3 → ℝ} (hg : Continuous g) : CenterLim (cX g) (cY g 1) (cY g 2) := by
  have lim : ∀ (k : ℕ) (i : Fin 3), Tendsto (fun σ => avg k (fun y => g y i) (exp σ)) atBot
      (𝓝 (avg k (fun y => g y i) 0)) := fun k i =>
    ((continuous_avg k ((continuous_apply i).comp hg)).tendsto 0).comp tendsto_exp_atBot
  have eY : ∀ i σ, cY g i σ / exp σ ^ 2 = avg 2 (fun y => g y i) (exp σ) := by
    intro i σ
    rw [div_eq_iff (by positivity), cY]
    linear_combination (exp σ ^ 2 * avg 2 (fun y => g y i) (exp σ)) * exp_mul_exp_neg σ
  refine ⟨1 + 0 ^ (0 + 1) * avg 0 (fun y => g y 0) 0, _, _, ?_,
    (lim 2 1).congr fun σ => (eY 1 σ).symm, (lim 2 2).congr fun σ => (eY 2 σ).symm⟩
  refine (((tendsto_exp_atBot.pow (0 + 1)).mul (lim 0 0)).const_add 1).congr fun σ => ?_
  rw [cX, mul_div_cancel_left₀ _ (exp_pos σ).ne']

/-- **Lemma 3.1.** A family of solutions regular at the center on `σ ≤ σ0`, depending
Lipschitz continuously on the parameters `(e, δ)`. -/
theorem exists_center : ∃ σ0 : ℝ, exp σ0 ≤ 1 / 4 ∧ ∃ X q P : ℝ × ℝ → ℝ → ℝ,
    (∀ θ ∈ parSet, (∀ σ ≤ σ0, SolAt θ.1 (1 + θ.2) (X θ) (q θ) (P θ) σ) ∧
      CenterLim (X θ) (q θ) (P θ) ∧
      exp σ0 / 2 ≤ X θ σ0 ∧ X θ σ0 ≤ 2 * exp σ0 ∧ |q θ σ0| ≤ exp σ0 ∧ |P θ σ0| ≤ exp σ0) ∧
    ∀ θ ∈ parSet, ∀ θ' ∈ parSet, |X θ σ0 - X θ' σ0| ≤ dist θ θ' ∧
      |q θ σ0 - q θ' σ0| ≤ dist θ θ' ∧ |P θ σ0 - P θ' σ0| ≤ dist θ θ' := by
  obtain ⟨M, L, hM, hL, hb, hl⟩ := cfield_bounds
  set ρ := 1 / (2 * M + 4 * L + 4) with hρdef
  have hD : 0 < 2 * M + 4 * L + 4 := by positivity
  have hρ : 0 < ρ := by positivity
  have hρD : ρ * (2 * M + 4 * L + 4) = 1 := by rw [hρdef]; field_simp
  have hρ4 : ρ ≤ 1 / 4 := by nlinarith
  have hρ1 : ρ ≤ 1 := by linarith
  have sub : Icc 0 ρ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hρ1
  obtain ⟨v, hv, hvl⟩ := exists_volterra_family cker parSet cfield hρ hM hL (by nlinarith)
    (by nlinarith)
    (fun θ hθ => continuous_cfield hθ hρ.le hρ1 continuous_fst
      ((TauCeti.lipschitzWith_radialRetraction zero_le_one).continuous.comp continuous_snd))
    (fun θ hθ x hx => hb θ hθ x (sub hx))
    (fun θ hθ θ' hθ' x hx => hl θ hθ θ' hθ' x (sub hx))
  let g : ℝ × ℝ → ℝ → Fin 3 → ℝ := fun θ y => cfield θ (cl ρ y) (v θ y)
  have h0 : (ρ : ℝ) ∈ Icc 0 ρ := right_mem_Icc.2 hρ.le
  have val : ∀ θ ∈ parSet, cX (g θ) (log ρ) = ρ * (1 + v θ ρ 0) ∧
      cY (g θ) 1 (log ρ) = ρ * v θ ρ 1 ∧ cY (g θ) 2 (log ρ) = ρ * v θ ρ 2 := by
    intro θ hθ
    rw [cX_eq, cY_eq _ (i := 1) rfl, cY_eq _ (i := 2) rfl, exp_log hρ, ((hv θ hθ).2 ρ h0).2]
    exact ⟨rfl, rfl, rfl⟩
  have comp : ∀ (u : Fin 3 → ℝ) (i : Fin 3) (c : ℝ), ‖u‖ ≤ c → |u i| ≤ c :=
    fun u i c h => (norm_le_pi_norm u i).trans h
  refine ⟨log ρ, by rwa [exp_log hρ], fun θ => cX (g θ), fun θ => cY (g θ) 1,
    fun θ => cY (g θ) 2, fun θ hθ => ?_, fun θ hθ θ' hθ' => ?_⟩
  · have cg : Continuous (g θ) := continuous_cfield hθ hρ.le hρ1 continuous_id (hv θ hθ).1
    obtain ⟨a1, a2, a3⟩ := val θ hθ
    have bnd := fun i => abs_le.1 (comp _ i _ ((hv θ hθ).2 ρ h0).1)
    simp only [a1, a2, a3, exp_log hρ]
    refine ⟨fun σ hσ => solAt_center cg ?_, centerLim_c cg, ?_, ?_, ?_, ?_⟩
    · have hx : exp σ ∈ Icc 0 ρ := ⟨(exp_pos σ).le, (le_log_iff_exp_le hρ).1 hσ⟩
      rw [← ((hv θ hθ).2 _ hx).2]
      simp only [g, cl_eq hx]
    · nlinarith [bnd 0]
    · nlinarith [bnd 0]
    · rw [abs_mul, abs_of_pos hρ]; nlinarith [bnd 1, abs_nonneg (v θ ρ 1),
        comp _ 1 _ ((hv θ hθ).2 ρ h0).1]
    · rw [abs_mul, abs_of_pos hρ]; nlinarith [abs_nonneg (v θ ρ 2),
        comp _ 2 _ ((hv θ hθ).2 ρ h0).1]
  · obtain ⟨a1, a2, a3⟩ := val θ hθ
    obtain ⟨b1, b2, b3⟩ := val θ' hθ'
    have key : ∀ i, |ρ * (v θ ρ i - v θ' ρ i)| ≤ dist θ θ' := fun i => by
      rw [abs_mul, abs_of_pos hρ]
      exact (mul_le_of_le_one_left (abs_nonneg _) hρ1).trans (comp _ i _ (hvl θ hθ θ' hθ' ρ))
    simp only [a1, a2, a3, b1, b2, b3]
    refine ⟨?_, ?_, ?_⟩
    · convert key 0 using 2; ring
    · convert key 1 using 2; ring
    · convert key 2 using 2; ring

end

end WaveMapProof.Fwd
end

section
/-! ## Continuous continuation of the system in inner variables -/

open Set Filter Topology Real Metric

namespace WaveMapProof.Fwd

noncomputable section

theorem eq_add_mul_of_hasDerivAt_const {y : ℝ → ℝ} {c : ℝ} (h : ∀ t, HasDerivAt y c t) (t : ℝ) :
    y t = y 0 + c * t := by
  have hd : ∀ t, HasDerivAt (fun t => y t - c * t) 0 t := fun t =>
    ((h t).fun_sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp at this; linarith

theorem dist_proj_le {a b : ℝ} (h : a ≤ b) (x y : ℝ) :
    dist (projIcc a b h x : ℝ) (projIcc a b h y) ≤ dist x y := by
  have := (LipschitzWith.projIcc h).dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at this
  exact this

abbrev V3 := ℝ × ℝ × ℝ

/-- The field in inner variables, with `r` supplied. -/
def efieldR (e w ζ r : ℝ) (y : V3) : V3 :=
  (fX e w ζ r y.1 y.2.1 y.2.2, fQ e w ζ r y.1 y.2.1 y.2.2, fP e w ζ r y.1 y.2.1 y.2.2)

/-- The field at `((σ, (e, w)), y)`. -/
def efield (p : (ℝ × ℝ × ℝ) × V3) : V3 :=
  efieldR p.1.2.1 p.1.2.2 (exp p.1.1) (rr p.1.2.1 p.1.1) p.2

theorem contDiff_efieldR {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {e w ζ r : A → ℝ} {y : A → V3} (he : ContDiff ℝ 1 e) (hw : ContDiff ℝ 1 w)
    (hz : ContDiff ℝ 1 ζ) (hr : ContDiff ℝ 1 r) (hy : ContDiff ℝ 1 y) :
    ContDiff ℝ 1 fun p => efieldR (e p) (w p) (ζ p) (r p) (y p) := by
  unfold efieldR fX fQ fP pX pQ; fun_prop

theorem hasDerivAt_fst3 {f : ℝ → V3} {f' : V3} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).1) f'.1 t ∧ HasDerivAt (fun t => (f t).2.1) f'.2.1 t ∧
      HasDerivAt (fun t => (f t).2.2) f'.2.2 t := by
  have h2 : HasDerivAt (fun t => (f t).2) f'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2⟩

/-- Initial data `((e, w), (X, q, P))`. -/
abbrev Init := (ℝ × ℝ) × V3

/-- A jointly continuous family continuing every initial datum from `σ0`. It solves the system
at each time in `[σ0, σ1]` at which the state is bounded by `B`. -/
theorem exists_extension {σ0 σ1 B emax : ℝ} (h01 : σ0 ≤ σ1) (hB : 0 ≤ B) (he : 0 ≤ emax)
    (hs : emax * exp σ1 ^ 2 ≤ 1 / 2) :
    ∃ X q P : Init → ℝ → ℝ,
      Continuous (fun p : Init × ℝ => (X p.1 p.2, q p.1 p.2, P p.1 p.2)) ∧
      (∀ d, X d σ0 = d.2.1 ∧ q d σ0 = d.2.2.1 ∧ P d σ0 = d.2.2.2) ∧
      ∀ d, d.1 ∈ Icc 0 emax ×ˢ Icc (0 : ℝ) 2 → ∀ σ ∈ Icc σ0 σ1,
        |X d σ| ≤ B → |q d σ| ≤ B → |P d σ| ≤ B → SolAt d.1.1 d.1.2 (X d) (q d) (P d) σ := by
  let Θ : Set (ℝ × ℝ) := Icc 0 emax ×ˢ Icc (0 : ℝ) 2
  let D : Set ((ℝ × ℝ × ℝ) × V3) := (Icc σ0 σ1 ×ˢ Θ) ×ˢ closedBall 0 B
  have hK : IsCompact D :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod (isCompact_closedBall _ _)
  have hC : Convex ℝ D :=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).prod (convex_closedBall _ _)
  have hsm : ContDiffOn ℝ 1 efield D := by
    have hd : ContDiff ℝ 1 fun p : (ℝ × ℝ × ℝ) × V3 => 1 - p.1.2.1 * exp p.1.1 ^ 2 := by fun_prop
    have hr : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ × ℝ) × V3 => rr p.1.2.1 p.1.1) D := by
      refine hd.contDiffOn.inv fun p hp => ?_
      obtain ⟨⟨⟨-, h1⟩, ⟨h2, h3⟩, -⟩, -⟩ := hp
      have : p.1.2.1 * exp p.1.1 ^ 2 ≤ emax * exp σ1 ^ 2 := by gcongr
      intro h; linarith
    have hF := contDiff_efieldR (A := ((ℝ × ℝ × ℝ) × V3) × ℝ) (e := fun p => p.1.1.2.1)
      (w := fun p => p.1.1.2.2) (ζ := fun p => exp p.1.1.1) (r := fun p => p.2)
      (y := fun p => p.1.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    exact hF.comp_contDiffOn (f := fun p : (ℝ × ℝ × ℝ) × V3 => (p, rr p.1.2.1 p.1.1))
      (contDiffOn_id.prodMk hr)
  obtain ⟨K, hKl⟩ := hsm.exists_lipschitzOnWith one_ne_zero hC hK
  -- retraction onto `D`
  have hΘ : (0 : ℝ) ≤ 2 := by norm_num
  let ret : V3 × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × V3 := fun u =>
    (((projIcc σ0 σ1 h01 u.2.1 : ℝ), ((projIcc 0 emax he u.2.2.1 : ℝ),
      (projIcc 0 2 hΘ u.2.2.2 : ℝ))), TauCeti.radialRetraction B u.1)
  have lret : LipschitzWith 2 ret := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    have key : ∀ {x y : ℝ}, dist x y ≤ dist u v → dist x y ≤ ((2 : NNReal) : ℝ) * dist u v :=
      fun h => by push_cast; linarith [dist_nonneg (x := u) (y := v)]
    have d1 : dist u.2 v.2 ≤ dist u v := by rw [Prod.dist_eq (x := u)]; exact le_max_right _ _
    have d2 : dist u.2.2 v.2.2 ≤ dist u v :=
      le_trans (by rw [Prod.dist_eq (x := u.2)]; exact le_max_right _ _) d1
    have d3 : dist u.1 v.1 ≤ dist u v := by rw [Prod.dist_eq (x := u)]; exact le_max_left _ _
    show max (max _ (max _ _)) _ ≤ _
    refine max_le (max_le (key ?_) (max_le (key ?_) (key ?_))) ?_
    · exact (dist_proj_le h01 _ _).trans
        (le_trans (by rw [Prod.dist_eq (x := u.2)]; exact le_max_left _ _) d1)
    · exact (dist_proj_le he _ _).trans
        (le_trans (by rw [Prod.dist_eq (x := u.2.2)]; exact le_max_left _ _) d2)
    · exact (dist_proj_le hΘ _ _).trans
        (le_trans (by rw [Prod.dist_eq (x := u.2.2)]; exact le_max_right _ _) d2)
    · exact ((TauCeti.lipschitzWith_radialRetraction (E := V3) hB).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left d3 (by positivity))
  have mret : ∀ u, ret u ∈ D := fun u =>
    ⟨⟨(projIcc σ0 σ1 h01 _).2, (projIcc 0 emax he _).2, (projIcc 0 2 hΘ _).2⟩,
      TauCeti.radialRetraction_mem_closedBall hB _⟩
  let g : V3 × (ℝ × ℝ × ℝ) → V3 × (ℝ × ℝ × ℝ) := fun u => (efield (ret u), (1, 0))
  have lg : LipschitzWith (K * 2) g := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    have := (hKl.dist_le_mul _ (mret u) _ (mret v)).trans
      (mul_le_mul_of_nonneg_left (lret.dist_le_mul u v) K.2)
    simpa [g, Prod.dist_eq, mul_assoc] using this
  let Φ : Init → ℝ → V3 × (ℝ × ℝ × ℝ) := fun d t => ODE.globalSolution g lg (d.2, (σ0, d.1)) (t - σ0)
  have cΦ : Continuous fun p : Init × ℝ => Φ p.1 p.2 :=
    (ODE.continuous_globalSolution g lg).comp
      (f := fun p : Init × ℝ => (p.2 - σ0, (p.1.2, (σ0, p.1.1)))) (by fun_prop)
  refine ⟨fun d t => (Φ d t).1.1, fun d t => (Φ d t).1.2.1, fun d t => (Φ d t).1.2.2,
    cΦ.fst, fun d => by simp [Φ], ?_⟩
  intro d hd σ hσ h1 h2 h3
  let γ := ODE.globalSolution g lg (d.2, (σ0, d.1))
  have dγ : ∀ t, HasDerivAt γ (g (γ t)) t := ODE.hasDerivAt_globalSolution g lg _
  have daux : ∀ t, _ := fun t => hasDerivAt_fst3 (f := fun t => (γ t).2) (f' := (g (γ t)).2)
    ((ContinuousLinearMap.snd ℝ V3 V3).hasFDerivAt.comp_hasDerivAt t (dγ t))
  have a1 := eq_add_mul_of_hasDerivAt_const (c := 1) (fun t => (daux t).1) (σ - σ0)
  have a2 := eq_add_mul_of_hasDerivAt_const (c := 0) (fun t => (daux t).2.1) (σ - σ0)
  have a3 := eq_add_mul_of_hasDerivAt_const (c := 0) (fun t => (daux t).2.2) (σ - σ0)
  simp only [γ, ODE.globalSolution_zero] at a1 a2 a3
  have haux : (γ (σ - σ0)).2 = (σ, d.1) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [a1]; ring
    · rw [a2]; simp
    · rw [a3]; simp
  have hy : ‖(γ (σ - σ0)).1‖ ≤ B := by
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs]; exact ⟨h1, h2, h3⟩
  have hret : ret (γ (σ - σ0)) = ((σ, d.1), (γ (σ - σ0)).1) := by
    simp only [ret, haux, projIcc_of_mem h01 hσ, projIcc_of_mem he hd.1, projIcc_of_mem hΘ hd.2,
      TauCeti.radialRetraction_of_norm_le hy]
  have dy : HasDerivAt (fun t => (γ t).1) (g (γ (σ - σ0))).1 (σ - σ0) :=
    (ContinuousLinearMap.fst ℝ V3 V3).hasFDerivAt.comp_hasDerivAt _ (dγ (σ - σ0))
  have := hasDerivAt_fst3 (HasDerivAt.comp_sub_const σ σ0 dy)
  simp only [g, hret] at this
  exact this

end

end WaveMapProof.Fwd
end

section
/-!
## Totalized flows of `C¹` vector fields

`Φ` is a global, jointly continuous flow of a Lipschitz extension of `v` from a closed ball.
Inside the ball it solves `x' = v x`, and every solution of `x' = v x` inside the ball agrees
with it. Time dependence and parameters are handled by adjoining them to the state.
-/

open Set Filter Topology Metric

namespace WaveMapProof.Fwd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Properties of a totalized flow of `v` relative to the set `S`. -/
structure IsFlowOn (v : E → E) (S : Set E) (Φ : E → ℝ → E) : Prop where
  zero : ∀ x, Φ x 0 = x
  add : ∀ x t s, Φ x (t + s) = Φ (Φ x t) s
  cont : Continuous fun p : E × ℝ => Φ p.1 p.2
  deriv : ∀ x t, Φ x t ∈ S → HasDerivAt (Φ x) (v (Φ x t)) t
  uniq : ∀ (γ : ℝ → E) (a b t₀ : ℝ), t₀ ∈ Icc a b →
    (∀ t ∈ Icc a b, HasDerivAt γ (v (γ t)) t ∧ γ t ∈ S) →
    ∀ t ∈ Icc a b, γ t = Φ (γ t₀) (t - t₀)

theorem IsFlowOn.continuous {v : E → E} {S : Set E} {Φ : E → ℝ → E} (h : IsFlowOn v S Φ) (x : E) :
    Continuous (Φ x) :=
  h.cont.comp (continuous_const.prodMk continuous_id)

/-- Uniqueness for a globally Lipschitz autonomous field on a closed interval. -/
theorem eqOn_of_lipschitz {g : E → E} {K : NNReal} (hg : LipschitzWith K g) {f₁ f₂ : ℝ → E}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (h₁ : ∀ t ∈ Icc a b, HasDerivAt f₁ (g (f₁ t)) t)
    (h₂ : ∀ t ∈ Icc a b, HasDerivAt f₂ (g (f₂ t)) t) (he : f₁ t₀ = f₂ t₀) :
    EqOn f₁ f₂ (Icc a b) := by
  intro t ht
  rcases le_total t₀ t with h | h
  · have hs : Icc t₀ t ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht.2
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => g) (s := fun _ => univ)
      (fun _ _ => hg.lipschitzOnWith)
      (fun s hs' => (h₁ s (hs hs')).continuousAt.continuousWithinAt)
      (fun s hs' => (h₁ s (hs (Ico_subset_Icc_self hs'))).hasDerivWithinAt) (fun _ _ => trivial)
      (fun s hs' => (h₂ s (hs hs')).continuousAt.continuousWithinAt)
      (fun s hs' => (h₂ s (hs (Ico_subset_Icc_self hs'))).hasDerivWithinAt) (fun _ _ => trivial)
      he (right_mem_Icc.2 h)
  · have hs : Icc t t₀ ⊆ Icc a b := Icc_subset_Icc ht.1 ht₀.2
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => g) (s := fun _ => univ)
      (fun _ _ => hg.lipschitzOnWith)
      (fun s hs' => (h₁ s (hs hs')).continuousAt.continuousWithinAt)
      (fun s hs' => (h₁ s (hs (Ioc_subset_Icc_self hs'))).hasDerivWithinAt) (fun _ _ => trivial)
      (fun s hs' => (h₂ s (hs hs')).continuousAt.continuousWithinAt)
      (fun s hs' => (h₂ s (hs (Ioc_subset_Icc_self hs'))).hasDerivWithinAt) (fun _ _ => trivial)
      he (left_mem_Icc.2 h)

/-- A field that is `C¹` on a closed ball of a finite-dimensional space has a totalized flow. -/
theorem exists_isFlowOn [FiniteDimensional ℝ E] {v : E → E} {c : E} {r : ℝ} (hr : 0 ≤ r)
    (hv : ContDiffOn ℝ 1 v (closedBall c r)) : ∃ Φ, IsFlowOn v (closedBall c r) Φ := by
  obtain ⟨K, hK⟩ := hv.exists_lipschitzOnWith one_ne_zero (convex_closedBall c r)
    (isCompact_closedBall c r)
  set g := v ∘ TauCeti.centeredRadialRetraction c r with hgdef
  have hg : LipschitzWith (K * 2) g := hK.comp_centeredRadialRetraction hr
  have hgv : ∀ x ∈ closedBall c r, g x = v x := fun x hx => by
    simp only [hgdef, Function.comp_apply, TauCeti.centeredRadialRetraction_of_mem_closedBall hx]
  refine ⟨ODE.globalSolution g hg, ODE.globalSolution_zero g hg, ODE.globalSolution_add g hg,
    (ODE.continuous_globalSolution g hg).comp continuous_swap, ?_, ?_⟩
  · intro x t hx
    rw [← hgv _ hx]
    exact ODE.hasDerivAt_globalSolution g hg x t
  · intro γ a b t₀ ht₀ hγ t ht
    refine eqOn_of_lipschitz hg (f₂ := fun t => ODE.globalSolution g hg (γ t₀) (t - t₀)) ht₀
      (fun s hs => by rw [hgv _ (hγ s hs).2]; exact (hγ s hs).1) (fun s _ => ?_) (by simp) ht
    exact HasDerivAt.comp_sub_const s t₀ (ODE.hasDerivAt_globalSolution g hg (γ t₀) (s - t₀))

end WaveMapProof.Fwd
end

section
/-! ## Forward global existence for the inner system (3.1) -/

open Set Filter Topology Real Metric

namespace WaveMapProof.Fwd

theorem hasDerivAt_fst' {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_snd' {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- Every solution of (3.1) starting with `G > 0` exists for all later times. -/
theorem exists_inner (a G0 q0 : ℝ) (hG0 : 0 < G0) :
    ∃ G q : ℝ → ℝ, G a = G0 ∧ q a = q0 ∧ ∀ t, a ≤ t → InnerAt G q t ∧ 0 < G t := by
  set E := energy G0 q0 with hEdef
  have hE : 0 ≤ E := energy_nonneg _ hG0
  obtain ⟨Φ, hΦ⟩ := exists_isFlowOn (v := fun p : ℝ × ℝ => (p.1 * (1 - p.2), p.1 ^ 2 - p.2))
    (c := 0) (r := E + 10) (by positivity) (by fun_prop)
  let G := fun t => (Φ (G0, q0) (t - a)).1
  let q := fun t => (Φ (G0, q0) (t - a)).2
  have cG : Continuous G := ((hΦ.continuous _).comp (continuous_sub_right a)).fst
  have cq : Continuous q := ((hΦ.continuous _).comp (continuous_sub_right a)).snd
  have Ga : G a = G0 := by simp [G, hΦ.zero]
  have qa : q a = q0 := by simp [q, hΦ.zero]
  set lo := exp (-(E + 1)) / 2 with hlo
  have hlo0 : 0 < lo := by positivity
  -- gauge: `g t ≤ 0` means `lo ≤ G ≤ E + 3` and `|q - 1| ≤ E + 2`
  let g := fun t => max (max (lo - G t) (G t - (E + 3))) (|q t - 1| - (E + 2))
  have cg : Continuous g := by fun_prop
  have inside : ∀ t, g t ≤ 0 → InnerAt G q t ∧ 0 < G t := by
    intro t ht
    simp only [g, max_le_iff, sub_nonpos, abs_le] at ht
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ht
    have hmem : Φ (G0, q0) (t - a) ∈ closedBall (0 : ℝ × ℝ) (E + 10) := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_le, abs_le]
      change (-(E + 10) ≤ G t ∧ G t ≤ E + 10) ∧ (-(E + 10) ≤ q t ∧ q t ≤ E + 10)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have d := HasDerivAt.comp_sub_const t a (hΦ.deriv _ _ hmem)
    exact ⟨⟨hasDerivAt_fst' d, hasDerivAt_snd' d⟩, hlo0.trans_le h1⟩
  have strict : ∀ t, 0 < G t → energy (G t) (q t) ≤ E → g t < 0 := by
    intro t hpos hle
    obtain ⟨h1, h2, h3⟩ := box_of_energy_le hpos hle
    have := exp_pos (-(E + 1))
    simp only [g, max_lt_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  have ga : g a < 0 := strict a (by rwa [Ga]) (by rw [Ga, qa])
  refine ⟨G, q, Ga, qa, fun t ht => inside t (bootstrap_lt (b := t) cg.continuousOn ga.le ?_ t
    ⟨ht, le_rfl⟩).le⟩
  intro s hs hin
  exact strict s (inside s (hin s ⟨hs.1, le_rfl⟩)).2
    (le_of_deriv_nonpos (f := fun u => energy (G u) (q u)) hs.1
      (fun u hu => (inside u (hin u hu)).1.energy (inside u (hin u hu)).2)
      (fun u _ => neg_nonpos.2 (sq_nonneg _)) |>.trans (by rw [Ga, qa]))

end WaveMapProof.Fwd
end

end
