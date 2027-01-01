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

public import HyperbolicWaveMap.Continuation

/-!
# The singular endpoints of the profile system

Quadratic singular systems, the profile system in `s = z²`, and uniqueness at its endpoints.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## Quadratic singular systems `(1 - x) x V' = F(x, V)` -/

open Set Filter Topology Metric Real
open WaveMapProof.Bwd (V3 cx re mkL RKernel Smooth2 Real2 realSol hd1 hd2 hd3 hdmk)

namespace WaveMapProof.Frame


noncomputable section

/-- Data of `F(x, V0 + W) = x f(x) + J W + x L x W + b W W + x c x W W`. -/
structure QS (𝕜 : Type) where
  V0 : V3 𝕜
  J : V3 𝕜 → V3 𝕜
  b : V3 𝕜 → V3 𝕜 → V3 𝕜
  f : 𝕜 → V3 𝕜
  L : 𝕜 → V3 𝕜 → V3 𝕜
  c : 𝕜 → V3 𝕜 → V3 𝕜 → V3 𝕜

namespace QS
section alg
variable {𝕜 : Type} [Field 𝕜] (S : QS 𝕜)

def F (x : 𝕜) (W : V3 𝕜) : V3 𝕜 := x • S.f x + S.J W + x • S.L x W + S.b W W + x • S.c x W W

def H (x : 𝕜) (u : V3 𝕜) : V3 𝕜 := S.J u + S.L x u + S.b u u + x • S.c x u u

def H' (x : 𝕜) (u : V3 𝕜) : V3 𝕜 := (1 - x)⁻¹ • S.H x u

def G (x : 𝕜) (u : V3 𝕜) : V3 𝕜 := (1 - x)⁻¹ • (S.f x + x • S.H x u)

end alg

theorem one_sub_ne {x : ℂ} (hx : ‖x‖ < 1 / 2) : (1 : ℂ) - x ≠ 0 := by
  intro h; rw [← sub_eq_zero.1 h] at hx; norm_num at hx

/-- Algebraic identities, checked per instance. -/
structure Laws {𝕜 : Type} [Field 𝕜] (S : QS 𝕜) : Prop where
  scale : ∀ x u, S.F x (x • u) = (1 - x) • S.J (x • u) + x • (S.f x + x • S.H x u)
  diff : ∀ x W W', S.F x W - S.F x W' = S.J (W - W') + x • S.L x (W - W') + S.b W (W - W') +
    S.b (W - W') W' + x • (S.c x W (W - W') + S.c x (W - W') W')

theorem scale' {𝕜 : Type} [Field 𝕜] (S : QS 𝕜) (hl : S.Laws) {x : 𝕜} (u : V3 𝕜)
    (hx : 1 - x ≠ 0) : S.F x (x • u) = (1 - x) • (S.J (x • u) + x • S.G x u) := by
  rw [hl.scale, G, smul_add (1 - x), smul_comm x (1 - x)⁻¹, smul_smul (1 - x) (1 - x)⁻¹,
    mul_inv_cancel₀ hx, one_smul]

end QS

/-- `V` solves `(1 - x) x V' = F(x, V)` at `x`. -/
def SSol (F : ℝ → V3 ℝ → V3 ℝ) (V : ℝ → V3 ℝ) (x : ℝ) : Prop :=
  HasDerivAt V (((1 - x) * x)⁻¹ • F x (V x)) x

/-- Existence of an analytic solution through `V0`. -/
theorem exists_ssol {Sr : QS ℝ} {Sc : QS ℂ} {F : ℝ → V3 ℝ → V3 ℝ}
    {K : ℝ → V3 ℂ →L[ℂ] V3 ℂ} {A : V3 ℂ →L[ℂ] V3 ℂ} {M : ℝ}
    (hK : RKernel K A M) (hA : ∀ v, A v = Sc.J v) (hz : ∀ x, Sc.H x 0 = 0)
    (hG : Smooth2 (1 / 2) Sc.G) (hH : Smooth2 (1 / 2) Sc.H')
    (hcx : ∀ x u, cx (Sr.G x u) = Sc.G x (cx u)) (hJ : ∀ u, cx (Sr.J u) = Sc.J (cx u))
    (hF : ∀ x W, F x (Sr.V0 + W) = Sr.F x W) (hlr : Sr.Laws) :
    ∃ r V, 0 < r ∧ r < 1 / 2 ∧ V 0 = Sr.V0 ∧ (∀ x, |x| < r → AnalyticAt ℝ V x) ∧
      ∀ x, |x| < r → x ≠ 0 → SSol F V x := by
  obtain ⟨r, R, u, hr, hr', hu⟩ := WaveMapProof.Bwd.exists_bb_smooth hK (by norm_num) hG hH
    (fun t u => by rw [← hcx]; exact WaveMapProof.Bwd.cx_mem _)
    (fun x _ u => by rw [QS.G, QS.G, hz, smul_zero, add_zero, smul_add, QS.H', smul_comm x (1 - x)⁻¹])
  refine ⟨r, realSol Sr.V0 u, hr, hr', by simp [realSol],
    fun x hx => WaveMapProof.Bwd.analyticAt_realSol hu.disc _ hx, fun x hx hx0 => ?_⟩
  obtain ⟨d, hd, he⟩ := hu.real Sr.V0 hx
  have h1 : (1 : ℝ) - x ≠ 0 := by have := (abs_lt.1 hx).2; intro h; linarith
  have he' : x • d = Sr.J (x • re (u x)) + x • Sr.G x (re (u x)) := by
    rw [hA, ← WaveMapProof.Bwd.cx_smul, ← WaveMapProof.Bwd.cx_smul, ← hJ, ← hcx, ← WaveMapProof.Bwd.cx_smul,
      ← WaveMapProof.Bwd.cx_add] at he
    exact congrArg re he
  refine hd.congr_deriv ?_
  symm
  rw [inv_smul_eq_iff₀ (mul_ne_zero h1 hx0), mul_smul, he', realSol, hF, Sr.scale' hlr _ h1]


/-! ### Bounds for homogeneous maps -/

theorem hom_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {g : ℝ → X → V3 ℝ} (hc : Continuous fun p : ℝ × X => g p.1 p.2)
    (hh : ∀ x (k : ℝ) u, g x (k • u) = k • g x u) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ u, ‖g x u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0:X) 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · have := hh x 0 0; simp at this; simp [this]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have := hC (x, ‖u‖⁻¹ • u) ⟨hx, by simp [norm_smul, hn.ne']⟩
  simp only [hh, norm_smul, norm_inv, norm_norm] at this
  rw [inv_mul_le_iff₀ hn, mul_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le)

theorem bihom_bound {g : ℝ → V3 ℝ → V3 ℝ → V3 ℝ}
    (hc : Continuous fun p : ℝ × V3 ℝ × V3 ℝ => g p.1 p.2.1 p.2.2)
    (h1 : ∀ x (k : ℝ) u v, g x (k • u) v = k • g x u v)
    (h2 : ∀ x (k : ℝ) u v, g x u (k • v) = k • g x u v) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ u v, ‖g x u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    ((isCompact_closedBall (0 : V3 ℝ) 1).prod
      (isCompact_closedBall (0 : V3 ℝ) 1))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx u v => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · have := h1 x 0 0 v; simp at this; simp [this]
  rcases eq_or_ne v 0 with rfl | hv
  · have := h2 x 0 u 0; simp at this; simp [this]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hm : 0 < ‖v‖ := norm_pos_iff.2 hv
  have := hC (x, ‖u‖⁻¹ • u, ‖v‖⁻¹ • v) ⟨hx, by simp [norm_smul, hn.ne'], by simp [norm_smul, hm.ne']⟩
  simp only [h1, h2, norm_smul, norm_inv, norm_norm] at this
  rw [inv_mul_le_iff₀ hn, inv_mul_le_iff₀ hm] at this
  calc ‖g x u v‖ ≤ ‖v‖ * (‖u‖ * C) := this
    _ ≤ ‖v‖ * (‖u‖ * max C 0) := by gcongr; exact le_max_left _ _
    _ = _ := by ring

/-- Regularity of the real data. -/
structure QS.Reg (S : QS ℝ) : Prop where
  cJ : Continuous S.J
  hJ : ∀ (k : ℝ) u, S.J (k • u) = k • S.J u
  cL : Continuous fun p : ℝ × V3 ℝ => S.L p.1 p.2
  hL : ∀ x (k : ℝ) u, S.L x (k • u) = k • S.L x u
  cb : Continuous fun p : V3 ℝ × V3 ℝ => S.b p.1 p.2
  hb1 : ∀ (k : ℝ) u v, S.b (k • u) v = k • S.b u v
  hb2 : ∀ (k : ℝ) u v, S.b u (k • v) = k • S.b u v
  cc : Continuous fun p : ℝ × V3 ℝ × V3 ℝ => S.c p.1 p.2.1 p.2.2
  hc1 : ∀ x (k : ℝ) u v, S.c x (k • u) v = k • S.c x u v
  hc2 : ∀ x (k : ℝ) u v, S.c x u (k • v) = k • S.c x u v

/-- The difference of the right sides is `J e` up to a small error. -/
theorem QS.rem_bound {S : QS ℝ} (hl : S.Laws) (hr : S.Reg) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Ioc (0:ℝ) (1 / 2), ∀ W W', ‖W‖ ≤ K * x → ‖W'‖ ≤ K * x →
      ‖x • (((1 - x) * x)⁻¹ • S.F x W - ((1 - x) * x)⁻¹ • S.F x W') - S.J (W - W')‖ ≤
        C * x * ‖W - W'‖ := by
  obtain ⟨c1, h1, b1⟩ := hom_bound (g := fun _ => S.J) (hr.cJ.comp continuous_snd) fun _ => hr.hJ
  obtain ⟨c2, h2, b2⟩ := hom_bound hr.cL hr.hL
  obtain ⟨c3, h3, b3⟩ := bihom_bound (g := fun _ => S.b) (hr.cb.comp continuous_snd)
    (fun _ => hr.hb1) (fun _ => hr.hb2)
  obtain ⟨c4, h4, b4⟩ := bihom_bound hr.cc hr.hc1 hr.hc2
  refine ⟨2 * (c1 + c2 + 2 * c3 * K + 2 * c4 * K), by positivity, fun x hx W W' hW hW' => ?_⟩
  have hx0 := hx.1
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx0.le, by linarith [hx.2]⟩
  have hm : 1 / 2 ≤ 1 - x := by linarith [hx.2]
  set e := W - W'
  have he : 0 ≤ ‖e‖ := norm_nonneg _
  have e1 : x • (((1 - x) * x)⁻¹ • S.F x W - ((1 - x) * x)⁻¹ • S.F x W') - S.J e =
      (1 - x)⁻¹ • (x • S.J e + x • S.L x e + S.b W e + S.b e W' +
        x • (S.c x W e + S.c x e W')) := by
    rw [← smul_sub, smul_smul, hl.diff, show x * ((1 - x) * x)⁻¹ = (1 - x)⁻¹ by field_simp]
    have : S.J e = (1 - x)⁻¹ • ((1 - x) • S.J e) := by
      rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    conv_lhs => rhs; rw [this]
    rw [← smul_sub]; congr 1
    simp only [sub_smul, one_smul]; abel
  rw [e1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  have hinv : (1 - x)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have t1 : ‖x • S.J e‖ ≤ c1 * x * ‖e‖ := by
    rw [norm_smul, Real.norm_of_nonneg hx0.le]
    nlinarith [mul_le_mul_of_nonneg_left (b1 x hxI e) hx0.le]
  have t2 : ‖x • S.L x e‖ ≤ c2 * x * ‖e‖ := by
    rw [norm_smul, Real.norm_of_nonneg hx0.le]
    nlinarith [mul_le_mul_of_nonneg_left (b2 x hxI e) hx0.le]
  have t3 : ‖S.b W e‖ ≤ c3 * K * x * ‖e‖ :=
    (b3 x hxI W e).trans (by nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW h3) he])
  have t4 : ‖S.b e W'‖ ≤ c3 * K * x * ‖e‖ :=
    (b3 x hxI e W').trans (by nlinarith [mul_le_mul_of_nonneg_left hW' (mul_nonneg h3 he)])
  have t5 : ‖x • (S.c x W e + S.c x e W')‖ ≤ 2 * c4 * K * x * ‖e‖ := by
    rw [norm_smul, Real.norm_of_nonneg hx0.le]
    have a1 : ‖S.c x W e‖ ≤ c4 * K * ‖e‖ := (b4 x hxI W e).trans (by
      have : ‖W‖ ≤ K := by nlinarith [hx.2]
      gcongr)
    have a2 : ‖S.c x e W'‖ ≤ c4 * K * ‖e‖ := (b4 x hxI e W').trans (by
      have : ‖W'‖ ≤ K := by nlinarith [hx.2]
      calc c4 * ‖e‖ * ‖W'‖ ≤ c4 * ‖e‖ * K := by gcongr
        _ = _ := by ring)
    have := (norm_add_le _ _).trans (add_le_add a1 a2)
    nlinarith [mul_le_mul_of_nonneg_left this hx0.le]
  have tot := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5)
  calc _ ≤ 2 * (c1 * x * ‖e‖ + c2 * x * ‖e‖ + c3 * K * x * ‖e‖ + c3 * K * x * ‖e‖ +
        2 * c4 * K * x * ‖e‖) := mul_le_mul hinv tot (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-! ### Energy -/

def dot (u v : V3 ℝ) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

theorem dot_self_nonneg (u : V3 ℝ) : 0 ≤ dot u u := by
  unfold dot; nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2.1, mul_self_nonneg u.2.2]

theorem sq_norm_le_dot (u : V3 ℝ) : ‖u‖ ^ 2 ≤ dot u u := by
  have h0 := dot_self_nonneg u
  have : ‖u‖ ≤ Real.sqrt (dot u u) := by
    refine WaveMapProof.Bwd.norm3_le ?_ ?_ ?_ <;> rw [Real.norm_eq_abs] <;> apply Real.abs_le_sqrt <;>
      unfold dot <;> nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2.1, mul_self_nonneg u.2.2]
  calc ‖u‖ ^ 2 ≤ Real.sqrt (dot u u) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt h0

theorem dot_le (u v : V3 ℝ) : dot u v ≤ 3 * ‖u‖ * ‖v‖ := by
  obtain ⟨a1, a2, a3⟩ := WaveMapProof.Bwd.abs_le_norm3 u
  obtain ⟨b1, b2, b3⟩ := WaveMapProof.Bwd.abs_le_norm3 v
  have k : ∀ {p q : ℝ}, ‖p‖ ≤ ‖u‖ → ‖q‖ ≤ ‖v‖ → p * q ≤ ‖u‖ * ‖v‖ := fun hp hq =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) (norm_nonneg _))
  unfold dot; linarith [k a1 b1, k a2 b2, k a3 b3]

theorem hd_dot {f : ℝ → V3 ℝ} {f' : V3 ℝ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => dot (f x) (f x)) (2 * dot (f x) f') x :=
  ((((hd1 h).mul (hd1 h)).add ((hd2 h).mul (hd2 h))).add ((hd3 h).mul (hd3 h))).congr_deriv
    (by unfold dot; ring)

/-- A nonnegative function vanishing at `0` with `E' ≤ C E` vanishes. -/
theorem energy_zero {E E' : ℝ → ℝ} {r C : ℝ}
    (hd : ∀ x ∈ Ioc 0 r, HasDerivAt E (E' x) x) (hle : ∀ x ∈ Ioc 0 r, E' x ≤ C * E x)
    (h0 : ∀ x ∈ Ioc 0 r, 0 ≤ E x) (hlim : Tendsto E (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Ioc 0 r, E x = 0 := by
  intro x hx
  refine le_antisymm ?_ (h0 x hx)
  have hl : Tendsto (fun y => E y * exp (C * x - C * y)) (𝓝[>] 0) (𝓝 (0 * exp (C * x - C * 0))) :=
    hlim.mul (((continuous_const.sub (continuous_const.mul continuous_id)).rexp.tendsto 0).mono_left
      nhdsWithin_le_nhds)
  rw [zero_mul] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioc_mem_nhdsGT hx.1] with y hy
  have sub : Icc y x ⊆ Ioc 0 r := fun z hz => ⟨hy.1.trans_le hz.1, hz.2.trans hx.2⟩
  exact WaveMapProof.Fwd.le_mul_exp_of_deriv_le hy.2 (fun z hz => hd z (sub hz))
    (fun z _ => (hasDerivAt_id' z).const_mul C) fun z hz => by simpa using hle z (sub hz)

/-- A linear change of coordinates. -/
structure Coord (T : V3 ℝ → V3 ℝ) : Prop where
  add : ∀ u v, T (u + v) = T u + T v
  smul : ∀ (k : ℝ) u, T (k • u) = k • T u
  cont : Continuous T
  der : ∀ (f : ℝ → V3 ℝ) f' x, HasDerivAt f f' x → HasDerivAt (fun x => T (f x)) (T f') x

/-- Uniqueness among solutions approaching `V0` at a linear rate. -/
theorem QS.unique {S : QS ℝ} (hl : S.Laws) (hr : S.Reg) {F : ℝ → V3 ℝ → V3 ℝ}
    (hF : ∀ x W, F x (S.V0 + W) = S.F x W) {T : V3 ℝ → V3 ℝ} (hT : Coord T)
    (hJ : ∀ e, dot (T e) (T (S.J e)) ≤ 0) {κ : ℝ} (hκ : ∀ e, ‖e‖ ^ 2 ≤ κ * dot (T e) (T e))
    {V V' : ℝ → V3 ℝ} {r K : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 1 / 2) (hK : 0 ≤ K)
    (hV : ∀ x ∈ Ioc 0 r, SSol F V x ∧ ‖V x - S.V0‖ ≤ K * x)
    (hV' : ∀ x ∈ Ioc 0 r, SSol F V' x ∧ ‖V' x - S.V0‖ ≤ K * x) :
    ∀ x ∈ Ioc 0 r, V x = V' x := by
  obtain ⟨C, hC, hrem⟩ := QS.rem_bound hl hr hK
  obtain ⟨c, hc, hcT⟩ := hom_bound (g := fun _ => T) (hT.cont.comp continuous_snd) fun _ => hT.smul
  set e : ℝ → V3 ℝ := fun x => V x - V' x
  set d : ℝ → V3 ℝ := fun x => ((1 - x) * x)⁻¹ • F x (V x) - ((1 - x) * x)⁻¹ • F x (V' x)
  have hd : ∀ x ∈ Ioc 0 r, HasDerivAt (fun x => dot (T (e x)) (T (e x)))
      (2 * dot (T (e x)) (T (d x))) x := fun x hx =>
    hd_dot (hT.der e (d x) x ((hV x hx).1.sub (hV' x hx).1))
  have key := energy_zero (C := 2 * (3 * c * c * C * κ)) hd (fun x hx => ?_)
    (fun x _ => dot_self_nonneg _) ?_
  · intro x hx
    have := hκ (e x)
    rw [key x hx, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (e x)]))
  · have hx0 := hx.1
    have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx0.le, by linarith [hx.2]⟩
    have hR := hrem x ⟨hx0, hx.2.trans hr2⟩ _ _ (hV x hx).2 (hV' x hx).2
    rw [← hF, ← hF, add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right] at hR
    change ‖x • d x - S.J (e x)‖ ≤ C * x * ‖e x‖ at hR
    have split : x • T (d x) = T (S.J (e x)) + T (x • d x - S.J (e x)) := by
      rw [← hT.smul, ← hT.add, add_sub_cancel]
    have hdot : x * dot (T (e x)) (T (d x)) =
        dot (T (e x)) (T (S.J (e x))) + dot (T (e x)) (T (x • d x - S.J (e x))) := by
      have : dot (T (e x)) (x • T (d x)) = x * dot (T (e x)) (T (d x)) := by
        simp [dot]; ring
      rw [← this, split]; simp [dot]; ring
    have b1 : dot (T (e x)) (T (x • d x - S.J (e x))) ≤ 3 * (c * ‖e x‖) * (c * (C * x * ‖e x‖)) :=
      (dot_le _ _).trans (mul_le_mul (by gcongr; exact hcT x hxI _)
        ((hcT x hxI _).trans (by gcongr)) (norm_nonneg _) (by positivity))
    have b2 : 3 * c * c * C * x * ‖e x‖ ^ 2 ≤ 3 * c * c * C * x * (κ * dot (T (e x)) (T (e x))) :=
      mul_le_mul_of_nonneg_left (hκ _) (by positivity)
    refine le_of_mul_le_mul_left ?_ hx0
    nlinarith [hJ (e x)]
  · have hl2 : Tendsto (fun x : ℝ => 3 * (c * (2 * K * x)) * (c * (2 * K * x))) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => 3 * (c * (2 * K * x)) * (c * (2 * K * x)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => dot_self_nonneg _) ?_ hl2
    filter_upwards [Ioc_mem_nhdsGT hr0] with x hx
    have hx0 := hx.1
    have he : ‖e x‖ ≤ 2 * K * x := by
      have := norm_sub_le (V x - S.V0) (V' x - S.V0)
      rw [sub_sub_sub_cancel_right] at this
      exact this.trans (by linarith [(hV x hx).2, (hV' x hx).2])
    have : ‖T (e x)‖ ≤ c * (2 * K * x) :=
      (hcT x ⟨hx0.le, by linarith [hx.2]⟩ _).trans (by gcongr)
    exact (dot_le _ _).trans (by gcongr)

end

end WaveMapProof.Frame
end

section
/-! ## The profile system in `s = z²` and its two singular endpoints -/

open Set Filter Topology Metric Real
open WaveMapProof.Bwd (V3 cx re mkL RKernel Smooth2 Real2 realSol hd1 hd2 hd3 hdmk)

namespace WaveMapProof.Frame


noncomputable section

section alg
variable {𝕜 : Type} [Field 𝕜]

/-- `A' = nA`, `s (1 - s) B' = nB`, `s (1 - s) C' = nC` for `(A, B, C) = (G/z, q/s, p/s)`. -/
def nA (w : 𝕜) (v : V3 𝕜) : 𝕜 := (w * v.2.2 - v.1 * v.2.1) / 2
def nB (w s : 𝕜) (v : V3 𝕜) : 𝕜 :=
  (v.1 ^ 2 - w - 2 * s * v.1 * v.2.2 - (1 - s) * (s * v.2.2 ^ 2 + 3 * v.2.1)) / 2
def nC (w s : 𝕜) (v : V3 𝕜) : 𝕜 :=
  (v.1 * (2 * s * v.2.1 - w - 1) - (1 - s) * (3 * v.2.2 - s * v.2.1 * v.2.2)) / 2

/-- A quadratic map. -/
structure Qm (𝕜 : Type) where
  k : V3 𝕜
  l : V3 𝕜 → V3 𝕜
  b : V3 𝕜 → V3 𝕜 → V3 𝕜

def Qm.ev (Q : Qm 𝕜) (v : V3 𝕜) : V3 𝕜 := Q.k + Q.l v + Q.b v v
def Qm.lin (Q : Qm 𝕜) (V0 u : V3 𝕜) : V3 𝕜 := Q.l u + Q.b V0 u + Q.b u V0

def QS.of (V0 : V3 𝕜) (Q0 : Qm 𝕜) (Q1 : 𝕜 → Qm 𝕜) : QS 𝕜 where
  V0 := V0
  J := Q0.lin V0
  b := Q0.b
  f x := (Q1 x).ev V0
  L x := (Q1 x).lin V0
  c x := (Q1 x).b

/-! Center: `x = s`. -/

def Fc (w x : 𝕜) (v : V3 𝕜) : V3 𝕜 := ((1 - x) * x * nA w v, nB w x v, nC w x v)

def cen0 (w : 𝕜) : Qm 𝕜 where
  k := (0, -w / 2, 0)
  l u := (0, -3 * u.2.1 / 2, -(w + 1) * u.1 / 2 - 3 * u.2.2 / 2)
  b u v := (0, u.1 * v.1 / 2, 0)

def cen1 (w x : 𝕜) : Qm 𝕜 where
  k := 0
  l u := ((1 - x) * w * u.2.2 / 2, 3 * u.2.1 / 2, 3 * u.2.2 / 2)
  b u v := (-(1 - x) * u.1 * v.2.1 / 2, -u.1 * v.2.2 - (1 - x) * u.2.2 * v.2.2 / 2,
    u.1 * v.2.1 + (1 - x) * u.2.1 * v.2.2 / 2)

def cenV (w a : 𝕜) : V3 𝕜 := (a, (a ^ 2 - w) / 3, -(w + 1) * a / 3)

def cen (w a : 𝕜) : QS 𝕜 := QS.of (cenV w a) (cen0 w) (cen1 w)

/-! Cone: `x = 1 - s`. -/

def Fk (w x : 𝕜) (v : V3 𝕜) : V3 𝕜 :=
  (-((1 - x) * x * nA w v), -nB w (1 - x) v, -nC w (1 - x) v)

def con0 (w : 𝕜) : Qm 𝕜 where
  k := (0, w / 2, 0)
  l u := (0, 0, (w + 1) * u.1 / 2)
  b u v := (0, -u.1 * v.1 / 2 + u.1 * v.2.2, -u.1 * v.2.1)

def con1 (w x : 𝕜) : Qm 𝕜 where
  k := 0
  l u := (-(1 - x) * w * u.2.2 / 2, 3 * u.2.1 / 2, 3 * u.2.2 / 2)
  b u v := ((1 - x) * u.1 * v.2.1 / 2, -u.1 * v.2.2 + (1 - x) * u.2.2 * v.2.2 / 2,
    u.1 * v.2.1 - (1 - x) * u.2.1 * v.2.2 / 2)

def conV (w a c1 : 𝕜) : V3 𝕜 := (a, (1 + w) / 2, c1)

def con (w a c1 : 𝕜) : QS 𝕜 := QS.of (conV w a c1) (con0 w) (con1 w)

variable [CharZero 𝕜]

theorem cen_laws (w a : 𝕜) : (cen w a).Laws := by
  constructor <;> intros <;> ext <;>
    simp [cen, cen0, cen1, cenV, QS.of, QS.F, QS.H, Qm.ev, Qm.lin] <;> ring

theorem con_laws (w a c1 : 𝕜) : (con w a c1).Laws := by
  constructor <;> intros <;> ext <;>
    simp [con, con0, con1, conV, QS.of, QS.F, QS.H, Qm.ev, Qm.lin] <;> ring

theorem cen_F (w a x : 𝕜) (W : V3 𝕜) : Fc w x ((cen w a).V0 + W) = (cen w a).F x W := by
  ext <;> simp [cen, cen0, cen1, cenV, QS.of, QS.F, Qm.ev, Qm.lin, Fc, nA, nB, nC] <;> ring

theorem con_F (a c1 x : 𝕜) (W : V3 𝕜) :
    Fk (a ^ 2 - 2 * a * c1) x ((con (a ^ 2 - 2 * a * c1) a c1).V0 + W) =
      (con (a ^ 2 - 2 * a * c1) a c1).F x W := by
  ext <;> simp [con, con0, con1, conV, QS.of, QS.F, Qm.ev, Qm.lin, Fk, nA, nB, nC] <;> ring

end alg

theorem cen_reg (w a : ℝ) : (cen w a).Reg := by
  constructor <;> unfold cen QS.of Qm.lin cen0 cen1 <;> dsimp only <;>
    first | fun_prop | (intros; ext <;> simp <;> ring)

theorem con_reg (w a c1 : ℝ) : (con w a c1).Reg := by
  constructor <;> unfold con QS.of Qm.lin con0 con1 <;> dsimp only <;>
    first | fun_prop | (intros; ext <;> simp <;> ring)

/-! ### Kernels -/

def cenJ (w a : ℝ) : V3 ℂ →L[ℂ] V3 ℂ :=
  mkL (cen (w : ℂ) a).J (fun u v => by ext <;> simp [cen, cen0, QS.of, Qm.lin] <;> ring)
    (fun k u => by ext <;> simp [cen, cen0, QS.of, Qm.lin] <;> ring)

def conJ (w a c1 : ℝ) : V3 ℂ →L[ℂ] V3 ℂ :=
  mkL (con (w : ℂ) a c1).J (fun u v => by ext <;> simp [con, con0, QS.of, Qm.lin] <;> ring)
    (fun k u => by ext <;> simp [con, con0, QS.of, Qm.lin] <;> ring)

theorem cx_cenJ (w a : ℝ) (u : V3 ℝ) : cx ((cen w a).J u) = (cen (w : ℂ) a).J (cx u) := by
  ext <;> simp [cen, cen0, cenV, QS.of, Qm.lin]

theorem cx_conJ (w a c1 : ℝ) (u : V3 ℝ) :
    cx ((con w a c1).J u) = (con (w : ℂ) a c1).J (cx u) := by
  ext <;> simp [con, con0, conV, QS.of, Qm.lin]

theorem cenJ_sq (w a : ℝ) (v : V3 ℂ) : cenJ w a (cenJ w a v) = (-(3 / 2) : ℂ) • cenJ w a v := by
  ext <;> simp [cenJ, cen, cen0, QS.of, Qm.lin] <;> ring

/-- Kernel for `J² = -(3/2) J`. -/
theorem exists_cenK (w a : ℝ) : ∃ K M, RKernel K (cenJ w a) M := by
  set J := cenJ w a
  let P1 : V3 ℂ →L[ℂ] V3 ℂ := (-(2 / 3) : ℂ) • J
  let P0 : V3 ℂ →L[ℂ] V3 ℂ := ContinuousLinearMap.id ℂ _ - P1
  have hP1 : ∀ v, P1 v = (-(2 / 3) : ℂ) • J v := fun v => rfl
  have hP0 : ∀ v, P0 v = v - P1 v := fun v => rfl
  have hJr : ∀ v ∈ WaveMapProof.Bwd.Re3, P1 v ∈ WaveMapProof.Bwd.Re3 := fun v hv => by
    rw [← WaveMapProof.Bwd.cx_re hv, hP1]
    change (-(2 / 3) : ℂ) • (cen (w : ℂ) a).J (cx _) ∈ _
    rw [← cx_cenJ, show (-(2 / 3) : ℂ) = ((-(2 / 3) : ℝ) : ℂ) by push_cast; rfl,
      ← WaveMapProof.Bwd.cx_smul]
    exact WaveMapProof.Bwd.cx_mem _
  have hpow : ∀ θ : ℝ, 0 < θ → θ ^ (3 / 2 : ℝ) = θ * √θ := fun θ hθ => by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hθ, rpow_one]
  refine ⟨_, _, RKernel.ofSum (n := 2) (f := ![fun _ => 1, fun θ => θ ^ (3 / 2 : ℝ)])
    (f' := ![fun _ => 1, fun θ => 5 / 2 * θ ^ (3 / 2 : ℝ)]) (P := ![P0, P1]) (C := ![1, 1])
    ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i; fin_cases i
    · exact continuousOn_const
    · exact (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).continuousOn
  · intro i θ hθ; fin_cases i
    · simp
    · change |θ ^ (3 / 2 : ℝ)| ≤ 1
      rw [abs_of_nonneg (rpow_nonneg hθ.1.le _)]
      exact rpow_le_one hθ.1.le hθ.2 (by norm_num)
  · intro v; simp [WaveMapProof.Bwd.sumKer_apply, Fin.sum_univ_two, hP0]
  · intro i θ hθ; fin_cases i
    · simpa using hasDerivAt_id' θ
    · have := Real.hasDerivAt_rpow_const (x := θ) (p := 5 / 2) (Or.inl hθ.1.ne')
      rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] at this
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hθ.1] with t ht
      change t * t ^ (3 / 2 : ℝ) = _
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, rpow_add ht, rpow_one]
  · intro θ _ v
    simp only [WaveMapProof.Bwd.sumKer_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hP0, hP1, map_add, map_sub, map_smul]
    rw [show J (J v) = _ from cenJ_sq w a v]
    push_cast
    match_scalars <;> ring
  · intro i v hv; fin_cases i
    · change P0 v ∈ _
      rw [hP0]
      have h1 : WaveMapProof.Bwd.imL v = 0 := hv
      have h2 : WaveMapProof.Bwd.imL (P1 v) = 0 := hJr v hv
      change WaveMapProof.Bwd.imL _ = 0
      rw [map_sub, h1, h2, sub_zero]
    · exact hJr v hv

theorem exists_conK (w c1 : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ M, RKernel (WaveMapProof.Bwd.rotK (conJ w a c1) a) (conJ w a c1) M := by
  refine WaveMapProof.Bwd.exists_rotK ha (fun v => ?_) (fun v hv => ?_)
  · ext <;> simp [conJ, con, con0, conV, QS.of, Qm.lin] <;> ring
  · rw [← WaveMapProof.Bwd.cx_re hv]
    change (con (w : ℂ) a c1).J (cx _) ∈ _
    rw [← cx_conJ]; exact WaveMapProof.Bwd.cx_mem _

/-! ### Existence -/

theorem exists_cen (w a : ℝ) : ∃ r V, 0 < r ∧ r < 1 / 2 ∧ V 0 = cenV w a ∧
    (∀ x, |x| < r → AnalyticAt ℝ V x) ∧ ∀ x, |x| < r → x ≠ 0 → SSol (Fc w) V x := by
  obtain ⟨K, M, hK⟩ := exists_cenK w a
  refine exists_ssol (Sr := cen w a) (Sc := cen (w : ℂ) a) hK (fun _ => rfl) ?_ ?_ ?_ ?_
    (cx_cenJ w a) (cen_F w a) (cen_laws w a)
  · intro x; ext <;> simp [cen, cen0, cen1, QS.of, QS.H, Qm.lin]
  · intro x hx u
    have := QS.one_sub_ne (mem_ball_zero_iff.1 hx)
    unfold QS.G QS.H cen QS.of Qm.lin Qm.ev cen0 cen1; dsimp only
    fun_prop (disch := assumption)
  · intro x hx u
    have := QS.one_sub_ne (mem_ball_zero_iff.1 hx)
    unfold QS.H' QS.H cen QS.of Qm.lin cen0 cen1; dsimp only
    fun_prop (disch := assumption)
  · intro x u; ext <;> simp [cen, cen0, cen1, cenV, QS.of, QS.G, QS.H, Qm.ev, Qm.lin]

theorem exists_con {w a c1 : ℝ} (ha : 0 < a) (hw : w = a ^ 2 - 2 * a * c1) :
    ∃ r V, 0 < r ∧ r < 1 / 2 ∧ V 0 = conV w a c1 ∧
    (∀ x, |x| < r → AnalyticAt ℝ V x) ∧ ∀ x, |x| < r → x ≠ 0 → SSol (Fk w) V x := by
  obtain ⟨M, hK⟩ := exists_conK w c1 ha
  refine exists_ssol (Sr := con w a c1) (Sc := con (w : ℂ) a c1) hK (fun _ => rfl) ?_ ?_ ?_ ?_
    (cx_conJ w a c1) (by subst hw; exact con_F a c1) (con_laws w a c1)
  · intro x; ext <;> simp [con, con0, con1, QS.of, QS.H, Qm.lin]
  · intro x hx u
    have := QS.one_sub_ne (mem_ball_zero_iff.1 hx)
    unfold QS.G QS.H con QS.of Qm.lin Qm.ev con0 con1; dsimp only
    fun_prop (disch := assumption)
  · intro x hx u
    have := QS.one_sub_ne (mem_ball_zero_iff.1 hx)
    unfold QS.H' QS.H con QS.of Qm.lin con0 con1; dsimp only
    fun_prop (disch := assumption)
  · intro x u; ext <;> simp [con, con0, con1, conV, QS.of, QS.G, QS.H, Qm.ev, Qm.lin]

end

end WaveMapProof.Frame
end

section
/-! ## Uniqueness at the singular endpoints -/

open Set Filter Topology Metric Real
open WaveMapProof.Bwd (V3 hd1 hd2 hd3 hdmk norm3_le abs_le_norm3)

namespace WaveMapProof.Frame


noncomputable section

/-! ### Scalar tools -/

/-- If `f → L` at `0` and `|f'| ≤ M` then `|f x - L| ≤ M x`. -/
theorem rate_of_deriv_le {f f' : ℝ → ℝ} {r M L : ℝ}
    (hd : ∀ x ∈ Ioc 0 r, HasDerivAt f (f' x) x) (hM : ∀ x ∈ Ioc 0 r, |f' x| ≤ M)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 L)) : ∀ x ∈ Ioc 0 r, |f x - L| ≤ M * x := by
  intro x hx
  have hl : Tendsto (fun y => |f x - f y| - M * (x - y)) (𝓝[>] 0) (𝓝 (|f x - L| - M * (x - 0))) :=
    ((tendsto_const_nhds.sub hlim).abs).sub
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub nhdsWithin_le_nhds))
  rw [sub_zero] at hl
  refine sub_nonpos.1 (le_of_tendsto hl ?_)
  filter_upwards [Ioc_mem_nhdsGT hx.1] with y hy
  have sub : Icc y x ⊆ Ioc 0 r := fun z hz => ⟨hy.1.trans_le hz.1, hz.2.trans hx.2⟩
  have := WaveMapProof.Fwd.norm_sub_le_of_deriv_le hy.2 (fun z hz => hd z (sub hz))
    (ψ := fun z => M * z) (ψ' := fun _ => M)
    (fun z _ => by simpa using (hasDerivAt_id' z).const_mul M) fun z hz => hM z (sub hz)
  rw [Real.norm_eq_abs] at this
  linarith

/-- A damped component forced at size `C x` has size `C x`. -/
theorem rate_damped {d d' : ℝ → ℝ} {r C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x ∈ Ioc 0 r, HasDerivAt d (d' x) x)
    (hM : ∀ x ∈ Ioc 0 r, |x * d' x + 3 / 2 * d x| ≤ C * x)
    (hlim : Tendsto d (𝓝[>] 0) (𝓝 0)) : ∀ x ∈ Ioc 0 r, |d x| ≤ C * x := by
  intro x hx
  set ψ : ℝ → ℝ := fun y => y * (d y ^ 2 - C ^ 2 * y ^ 2)
  have hψ : ∀ y ∈ Ioc 0 r, HasDerivAt ψ
      (1 * (d y ^ 2 - C ^ 2 * y ^ 2) + y * (2 * d y * d' y - C ^ 2 * (2 * y))) y := fun y hy =>
    (hasDerivAt_id' y).mul ((((hd y hy).pow 2).sub (((hasDerivAt_id' y).pow 2).const_mul
      (C ^ 2))).congr_deriv (by simp))
  have hl : Tendsto ψ (𝓝[>] 0) (𝓝 (0 * (0 ^ 2 - C ^ 2 * 0 ^ 2))) :=
    Tendsto.mul nhdsWithin_le_nhds ((hlim.pow 2).sub
      (tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)))
  have hle : ψ x ≤ 0 * (0 ^ 2 - C ^ 2 * 0 ^ 2) := by
    refine ge_of_tendsto hl ?_
    filter_upwards [Ioc_mem_nhdsGT hx.1] with y hy
    have sub : Icc y x ⊆ Ioc 0 r := fun z hz => ⟨hy.1.trans_le hz.1, hz.2.trans hx.2⟩
    refine WaveMapProof.Fwd.le_of_deriv_nonpos hy.2 (fun z hz => hψ z (sub hz)) fun z hz => ?_
    obtain ⟨m1, m2⟩ := abs_le.1 (hM z (sub hz))
    nlinarith [sq_nonneg (d z - (z * d' z + 3 / 2 * d z)), sq_nonneg (C * z),
      mul_nonneg (sub_nonneg.2 m2) (show 0 ≤ z * d' z + 3 / 2 * d z + C * z by linarith)]
  have : d x ^ 2 - C ^ 2 * x ^ 2 ≤ 0 := by
    by_contra h; exact absurd hle (not_le.2 (by simpa [ψ] using mul_pos hx.1 (not_le.1 h)))
  exact abs_le_of_sq_le_sq' (by nlinarith) (mul_nonneg hC hx.1.le) |> abs_le.2

theorem nonpos_of_log_deriv {f f' : ℝ → ℝ} {r L l : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ Ioc 0 r, HasDerivAt f (f' x) x)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 l)) (hL : Tendsto (fun x => x * f' x) (𝓝[>] 0) (𝓝 L)) :
    L ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨r1, hr1, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((hL.eventually (lt_mem_nhds (half_lt_self hpos))).and (Ioc_mem_nhdsGT hr))
  have hr1 : 0 < r1 := hr1
  have hlog : Tendsto (fun y => f r1 - L / 2 * log r1 + L / 2 * log y) (𝓝[>] 0) atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_log_nhdsGT_zero.const_mul_atBot (half_pos hpos))
  have : ∀ᶠ y in 𝓝[>] (0:ℝ), l - 1 < f r1 - L / 2 * log r1 + L / 2 * log y := by
    filter_upwards [Ioc_mem_nhdsGT hr1, hlim.eventually (lt_mem_nhds (show l - 1 < l by linarith))]
      with y hy hfy
    have sub : Icc y r1 ⊆ Ioc 0 r1 := fun z hz => ⟨hy.1.trans_le hz.1, hz.2⟩
    have mono := WaveMapProof.Fwd.le_of_deriv_nonneg (f := fun z => f z - L / 2 * log z)
      (f' := fun z => f' z - L / 2 * z⁻¹) hy.2
      (fun z hz => (hd z (h (sub hz)).2).sub ((hasDerivAt_log (sub hz).1.ne').const_mul _))
      (fun z hz => by
        have hz0 := (sub hz).1
        have : L / 2 < z * f' z := (h (sub hz)).1
        rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hz0]; linarith)
    linarith
  obtain ⟨y, h1, h2⟩ := (this.and (hlog.eventually (eventually_lt_atBot (l - 1)))).exists
  linarith

/-- If `x f' → L` and `f` converges at `0`, then `L = 0`. -/
theorem eq_zero_of_log_deriv {f f' : ℝ → ℝ} {r L l : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ Ioc 0 r, HasDerivAt f (f' x) x)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 l)) (hL : Tendsto (fun x => x * f' x) (𝓝[>] 0) (𝓝 L)) :
    L = 0 := by
  refine le_antisymm (nonpos_of_log_deriv hr hd hlim hL) ?_
  have := nonpos_of_log_deriv (f := fun x => -f x) (f' := fun x => -f' x) hr
    (fun x hx => (hd x hx).neg) hlim.neg (L := -L) (by simpa using hL.neg)
  linarith

/-! ### Helpers -/

theorem exists_Ioc {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] (0:ℝ), P x) :
    ∃ r > 0, ∀ x ∈ Ioc 0 r, P x := by
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨r, hr, fun x hx => h hx⟩

/-- A continuous expression along a convergent curve is bounded near `0`. -/
theorem bdd_near {V : ℝ → V3 ℝ} {V0 : V3 ℝ} (hlim : Tendsto V (𝓝[>] 0) (𝓝 V0))
    {g : ℝ → V3 ℝ → ℝ} (hg : Continuous fun p : ℝ × V3 ℝ => g p.1 p.2) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), |g x (V x)| ≤ M := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have := (hg.tendsto (0, V0)).comp (hid.prodMk_nhds hlim)
  exact ⟨|g 0 V0| + 1, by positivity,
    (this.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩

theorem tendsto_comp3 {V : ℝ → V3 ℝ} {V0 : V3 ℝ} (hlim : Tendsto V (𝓝[>] 0) (𝓝 V0))
    {g : ℝ → V3 ℝ → ℝ} (hg : Continuous fun p : ℝ × V3 ℝ => g p.1 p.2) :
    Tendsto (fun x => g x (V x)) (𝓝[>] 0) (𝓝 (g 0 V0)) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact (hg.tendsto (0, V0)).comp (hid.prodMk_nhds hlim)

/-- An analytic curve leaves its value at `0` at a linear rate. -/
theorem rate_analytic {V : ℝ → V3 ℝ} (hV : AnalyticAt ℝ V 0) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), ‖V x - V 0‖ ≤ K * x := by
  obtain ⟨K, t, ht, hK⟩ := (hV.contDiffAt (n := 1)).exists_lipschitzOnWith
  refine ⟨K, K.2, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with x hx hx0
  have := hK.norm_sub_le hx (mem_of_mem_nhds ht)
  rwa [sub_zero, Real.norm_of_nonneg (le_of_lt hx0)] at this

theorem norm3_le' {v : V3 ℝ} {C : ℝ} (h1 : |v.1| ≤ C) (h2 : |v.2.1| ≤ C) (h3 : |v.2.2| ≤ C) :
    ‖v‖ ≤ C := norm3_le h1 h2 h3

theorem sq_norm_le {v : V3 ℝ} {C : ℝ} (hC : 0 ≤ C) (h1 : v.1 ^ 2 ≤ C) (h2 : v.2.1 ^ 2 ≤ C)
    (h3 : v.2.2 ^ 2 ≤ C) : ‖v‖ ^ 2 ≤ C := by
  have : ‖v‖ ≤ √C := norm3_le' (abs_le_sqrt h1) (abs_le_sqrt h2) (abs_le_sqrt h3)
  calc ‖v‖ ^ 2 ≤ (√C) ^ 2 := by gcongr
    _ = C := sq_sqrt hC

/-! ### The cone -/

theorem sq_add_le (p k q : ℝ) : (p + k * q) ^ 2 ≤ 2 * (1 + k ^ 2) * (p ^ 2 + q ^ 2) := by
  nlinarith [sq_nonneg (p - k * q), sq_nonneg (k * p), sq_nonneg q]

def conT (k : ℝ) (e : V3 ℝ) : V3 ℝ := (e.1, k * e.1 - e.2.2, e.2.1)

theorem conT_coord (k : ℝ) : Coord (conT k) where
  add u v := by ext <;> simp [conT]; ring
  smul k u := by ext <;> simp [conT]; ring
  cont := by unfold conT; fun_prop
  der _ _ _ h := hdmk (hd1 h) (((hd1 h).const_mul k).sub (hd3 h)) (hd2 h)

theorem con_unique {w a c1 : ℝ} (ha : 0 < a) (hw : w = a ^ 2 - 2 * a * c1) {V V' : ℝ → V3 ℝ}
    {r K : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 1 / 2) (hK : 0 ≤ K)
    (hV : ∀ x ∈ Ioc 0 r, SSol (Fk w) V x ∧ ‖V x - conV w a c1‖ ≤ K * x)
    (hV' : ∀ x ∈ Ioc 0 r, SSol (Fk w) V' x ∧ ‖V' x - conV w a c1‖ ≤ K * x) :
    ∀ x ∈ Ioc 0 r, V x = V' x := by
  subst hw
  obtain ⟨k, hk⟩ : ∃ k, a * k = a - c1 := ⟨(a - c1) / a, by field_simp⟩
  refine QS.unique (con_laws _ a c1) (con_reg _ a c1) (con_F a c1) (conT_coord k)
    (κ := 2 * (1 + k ^ 2)) (fun e => le_of_eq ?_) (fun e => ?_) hr0 hr2 hK hV hV'
  · simp [conT, dot, con, con0, conV, QS.of, Qm.lin]
    linear_combination (e.1 * e.2.1) * hk
  · have h0 := dot_self_nonneg (conT k e)
    have k3 := sq_add_le (-(k * e.1 - e.2.2)) k e.1
    rw [show -(k * e.1 - e.2.2) + k * e.1 = e.2.2 by ring] at k3
    have s4 := mul_nonneg (sq_nonneg k) h0
    have s5 := mul_nonneg (sq_nonneg k) (sq_nonneg e.2.1)
    refine sq_norm_le (by positivity) ?_ ?_ ?_ <;> simp only [conT, dot] at * <;>
      nlinarith [sq_nonneg e.1, sq_nonneg e.2.1, sq_nonneg (k * e.1 - e.2.2)]

/-! ### The center -/

def cenT (w a : ℝ) (e : V3 ℝ) : V3 ℝ :=
  (e.1, e.2.1 - 2 * a / 3 * e.1, e.2.2 + (w + 1) / 3 * e.1)

theorem cenT_coord (w a : ℝ) : Coord (cenT w a) where
  add u v := by ext <;> simp [cenT] <;> ring
  smul k u := by ext <;> simp [cenT] <;> ring
  cont := by unfold cenT; fun_prop
  der _ _ _ h := hdmk (hd1 h) ((hd2 h).sub ((hd1 h).const_mul _))
    ((hd3 h).add ((hd1 h).const_mul _))

theorem cen_unique (w a : ℝ) {V V' : ℝ → V3 ℝ} {r K : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 1 / 2) (hK : 0 ≤ K)
    (hV : ∀ x ∈ Ioc 0 r, SSol (Fc w) V x ∧ ‖V x - cenV w a‖ ≤ K * x)
    (hV' : ∀ x ∈ Ioc 0 r, SSol (Fc w) V' x ∧ ‖V' x - cenV w a‖ ≤ K * x) :
    ∀ x ∈ Ioc 0 r, V x = V' x := by
  refine QS.unique (cen_laws w a) (cen_reg w a) (cen_F w a) (cenT_coord w a)
    (κ := 2 * (1 + (2 * a / 3) ^ 2) + 2 * (1 + ((w + 1) / 3) ^ 2)) (fun e => ?_) (fun e => ?_)
    hr0 hr2 hK hV hV'
  · have : dot (cenT w a e) (cenT w a ((cen w a).J e)) =
        -3 / 2 * ((cenT w a e).2.1 ^ 2 + (cenT w a e).2.2 ^ 2) := by
      simp [cenT, dot, cen, cen0, cenV, QS.of, Qm.lin]; ring
    rw [this]; nlinarith [sq_nonneg (cenT w a e).2.1, sq_nonneg (cenT w a e).2.2]
  · have h0 := dot_self_nonneg (cenT w a e)
    set D := dot (cenT w a e) (cenT w a e)
    have hD : D = e.1 ^ 2 + (cenT w a e).2.1 ^ 2 + (cenT w a e).2.2 ^ 2 := by
      simp [D, cenT, dot]; ring
    have k2 := sq_add_le (cenT w a e).2.1 (2 * a / 3) e.1
    have k3 := sq_add_le (cenT w a e).2.2 (-((w + 1) / 3)) e.1
    rw [show (cenT w a e).2.1 + 2 * a / 3 * e.1 = e.2.1 by simp [cenT]] at k2
    rw [show (cenT w a e).2.2 + -((w + 1) / 3) * e.1 = e.2.2 by simp [cenT], neg_sq] at k3
    have s1 := sq_nonneg e.1
    have s2 := sq_nonneg (cenT w a e).2.1
    have s3 := sq_nonneg (cenT w a e).2.2
    have s4 := mul_nonneg (sq_nonneg (2 * a / 3)) h0
    have s5 := mul_nonneg (sq_nonneg ((w + 1) / 3)) h0
    refine sq_norm_le (by positivity) (by nlinarith) ?_ ?_
    · nlinarith [mul_nonneg (sq_nonneg (2 * a / 3)) s3]
    · nlinarith [mul_nonneg (sq_nonneg ((w + 1) / 3)) s2]

/-- Components of a solution near the center. -/
theorem cen_comp {w : ℝ} {V : ℝ → V3 ℝ} {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1 / 2))
    (h : SSol (Fc w) V x) :
    HasDerivAt (fun y => (V y).1) (nA w (V x)) x ∧
    HasDerivAt (fun y => (V y).2.1) (nB w x (V x) / ((1 - x) * x)) x ∧
    HasDerivAt (fun y => (V y).2.2) (nC w x (V x) / ((1 - x) * x)) x := by
  have h0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  refine ⟨(hd1 h).congr_deriv ?_, (hd2 h).congr_deriv ?_, (hd3 h).congr_deriv ?_⟩ <;>
    simp only [Fc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp

/-- Forcing of the damped components. -/
def cenR2 (w a x : ℝ) (v : V3 ℝ) : ℝ :=
  (((cen1 w x).ev v).2.1 - 3 / 2 * (cenT w a (v - cenV w a)).2.1) / (1 - x) - 2 * a / 3 * nA w v
def cenR3 (w a x : ℝ) (v : V3 ℝ) : ℝ :=
  (((cen1 w x).ev v).2.2 - 3 / 2 * (cenT w a (v - cenV w a)).2.2) / (1 - x) + (w + 1) / 3 * nA w v

theorem cont_cenR2 (w a : ℝ) :
    Continuous fun p : ℝ × V3 ℝ => cenR2 w a (min p.1 (1 / 2)) p.2 := by
  have : ∀ p : ℝ × V3 ℝ, 1 - min p.1 (1 / 2) ≠ 0 := fun p => by
    have := min_le_right p.1 (1 / 2); intro h; linarith
  unfold cenR2 cen1 Qm.ev cenT cenV nA; dsimp only; fun_prop (disch := exact this)

theorem cont_cenR3 (w a : ℝ) :
    Continuous fun p : ℝ × V3 ℝ => cenR3 w a (min p.1 (1 / 2)) p.2 := by
  have : ∀ p : ℝ × V3 ℝ, 1 - min p.1 (1 / 2) ≠ 0 := fun p => by
    have := min_le_right p.1 (1 / 2); intro h; linarith
  unfold cenR3 cen1 Qm.ev cenT cenV nA; dsimp only; fun_prop (disch := exact this)

theorem cen_rate {w a r0 : ℝ} {V : ℝ → V3 ℝ} (hr0 : 0 < r0)
    (hV : ∀ x ∈ Ioc 0 r0, SSol (Fc w) V x) (hlim : Tendsto V (𝓝[>] 0) (𝓝 (cenV w a))) :
    ∃ r K, 0 < r ∧ r ≤ r0 ∧ r ≤ 1 / 2 ∧ 0 ≤ K ∧ ∀ x ∈ Ioc 0 r, ‖V x - cenV w a‖ ≤ K * x := by
  obtain ⟨M1, hM1, e1⟩ := bdd_near hlim (g := fun _ => nA w) (by unfold nA; fun_prop)
  obtain ⟨M2, hM2, e2⟩ := bdd_near hlim (g := fun x => cenR2 w a (min x (1 / 2))) (cont_cenR2 w a)
  obtain ⟨M3, hM3, e3⟩ := bdd_near hlim (g := fun x => cenR3 w a (min x (1 / 2))) (cont_cenR3 w a)
  have e4 : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioc 0 r0 ∧ x ∈ Ioc 0 (1 / 2) :=
    Eventually.and (Ioc_mem_nhdsGT hr0) (Ioc_mem_nhdsGT (by norm_num))
  obtain ⟨r, hr, h⟩ := exists_Ioc (e1.and (e2.and (e3.and e4)))
  have hrr := h r ⟨hr, le_rfl⟩
  have comp := fun x (hx : x ∈ Ioc 0 r) => cen_comp (h x hx).2.2.2.2 (hV x (h x hx).2.2.2.1)
  have lim : ∀ g : V3 ℝ → ℝ, Continuous g → Tendsto (fun x => g (V x)) (𝓝[>] 0) (𝓝 (g (cenV w a))) :=
    fun g hg => (hg.tendsto _).comp hlim
  have r1 := rate_of_deriv_le (fun x hx => (comp x hx).1) (fun x hx => (h x hx).1)
    (lim _ continuous_fst)
  change ∀ x ∈ Ioc 0 r, |(V x).1 - a| ≤ M1 * x at r1
  have z2 : (cenT w a (cenV w a - cenV w a)).2.1 = 0 := by simp [cenT]
  have z3 : (cenT w a (cenV w a - cenV w a)).2.2 = 0 := by simp [cenT]
  have r2 := rate_damped (C := M2 + M1 ^ 2)
    (d := fun x => (cenT w a (V x - cenV w a)).2.1) (by positivity)
    (fun x hx => ((comp x hx).2.1.sub_const (cenV w a).2.1).sub
      (((comp x hx).1.sub_const a).const_mul (2 * a / 3)))
    (fun x hx => ?_) (z2 ▸ lim (fun v => (cenT w a (v - cenV w a)).2.1) (by unfold cenT; fun_prop))
  · have r3 := rate_damped (C := M3)
      (d := fun x => (cenT w a (V x - cenV w a)).2.2) hM3
      (fun x hx => ((comp x hx).2.2.sub_const (cenV w a).2.2).add
        (((comp x hx).1.sub_const a).const_mul ((w + 1) / 3)))
      (fun x hx => ?_)
      (z3 ▸ lim (fun v => (cenT w a (v - cenV w a)).2.2) (by unfold cenT; fun_prop))
    · refine ⟨r, M1 + (M2 + M1 ^ 2) + |2 * a / 3| * M1 + M3 + |(w + 1) / 3| * M1, hr,
        hrr.2.2.2.1.2, hrr.2.2.2.2.2, by positivity, fun x hx => ?_⟩
      have hx0 := hx.1
      have a1 := r1 x hx
      have a2 := r2 x hx
      have a3 := r3 x hx
      have p2 : |(V x).2.1 - (cenV w a).2.1| ≤ (M2 + M1 ^ 2) * x + |2 * a / 3| * (M1 * x) := by
        have : (V x).2.1 - (cenV w a).2.1 =
            (cenT w a (V x - cenV w a)).2.1 + 2 * a / 3 * ((V x).1 - a) := by simp [cenT, cenV]
        rw [this]
        exact (abs_add_le _ _).trans (add_le_add a2 (by rw [abs_mul]; gcongr))
      have p3 : |(V x).2.2 - (cenV w a).2.2| ≤ M3 * x + |(w + 1) / 3| * (M1 * x) := by
        have : (V x).2.2 - (cenV w a).2.2 =
            (cenT w a (V x - cenV w a)).2.2 - (w + 1) / 3 * ((V x).1 - a) := by simp [cenT, cenV]
        rw [this]
        exact (abs_sub _ _).trans (add_le_add a3 (by rw [abs_mul]; gcongr))
      have q1 : 0 ≤ M1 * x := by positivity
      have q2 : 0 ≤ (M2 + M1 ^ 2) * x := by positivity
      have q3 : 0 ≤ |2 * a / 3| * (M1 * x) := by positivity
      have q4 : 0 ≤ M3 * x := by positivity
      have q5 : 0 ≤ |(w + 1) / 3| * (M1 * x) := by positivity
      refine norm3_le' ?_ ?_ ?_ <;> simp only [Prod.fst_sub, Prod.snd_sub]
      · exact a1.trans (by nlinarith)
      · exact p2.trans (by nlinarith)
      · exact p3.trans (by nlinarith)
    · obtain ⟨-, -, b3, -, hx0, hx2⟩ := h x hx
      rw [min_eq_left hx2] at b3
      have h1 : 1 - x ≠ 0 := by linarith
      have : x * (nC w x (V x) / ((1 - x) * x) + (w + 1) / 3 * nA w (V x)) +
          3 / 2 * (cenT w a (V x - cenV w a)).2.2 = x * cenR3 w a x (V x) := by
        simp [cenR3, cen1, Qm.ev, cenT, cenV, nC]; field_simp; ring
      rw [this, abs_mul, abs_of_pos hx0, mul_comm]; gcongr
  · obtain ⟨-, b2, -, -, hx0, hx2⟩ := h x hx
    rw [min_eq_left hx2] at b2
    have h1 : 1 - x ≠ 0 := by linarith
    have : x * (nB w x (V x) / ((1 - x) * x) - 2 * a / 3 * nA w (V x)) +
        3 / 2 * (cenT w a (V x - cenV w a)).2.1 =
        x * cenR2 w a x (V x) + ((V x).1 - a) ^ 2 / (2 * (1 - x)) := by
      simp [cenR2, cen1, Qm.ev, cenT, cenV, nB]; field_simp; ring
    rw [this]
    have hpos : 0 < 2 * (1 - x) := by linarith
    have sq : ((V x).1 - a) ^ 2 / (2 * (1 - x)) ≤ M1 ^ 2 * x := by
      rw [div_le_iff₀ hpos]
      have : ((V x).1 - a) ^ 2 ≤ (M1 * x) ^ 2 := sq_le_sq' (abs_le.1 (r1 x hx)).1 (abs_le.1 (r1 x hx)).2
      have : 0 ≤ M1 ^ 2 * x := by positivity
      nlinarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hx0, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
    nlinarith [mul_le_mul_of_nonneg_left b2 hx0.le]

end

end WaveMapProof.Frame
end

end
