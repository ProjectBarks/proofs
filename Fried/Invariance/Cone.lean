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

public import Fried.Invariance.Flat

/-! Local control of flat Lipschitz functions near regular points and cone points. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology Metric

noncomputable section

/-! ### Comparison of norms -/

def toC (p : Plane) : ℂ := ⟨p.1, p.2⟩
@[simp] lemma toC_ofC (z : ℂ) : toC (ofC z) = z := rfl
@[simp] lemma ofC_toC (p : Plane) : ofC (toC p) = p := rfl
@[simp] lemma ofC_zero : ofC 0 = 0 := rfl
@[simp] lemma toC_zero : toC 0 = 0 := rfl
lemma ofC_add (z w : ℂ) : ofC (z + w) = ofC z + ofC w := rfl
lemma ofC_sub (z w : ℂ) : ofC (z - w) = ofC z - ofC w := rfl
lemma ofC_smul (r : ℝ) (z : ℂ) : ofC (r • z) = r • ofC z := by simp [ofC]
@[fun_prop] lemma continuous_ofC : Continuous ofC := Complex.equivRealProdCLM.continuous
@[fun_prop] lemma continuous_toC : Continuous toC := Complex.equivRealProdCLM.symm.continuous

lemma l1_le_norm {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : ℂ) :
    l1 α β (ofC z) ≤ (α + β) * ‖z‖ := by
  have := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) hα
  have := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hβ
  simp only [l1, ofC]; linarith

lemma norm_le_l1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : ℂ) :
    ‖z‖ ≤ (α⁻¹ + β⁻¹) * l1 α β (ofC z) := by
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have h1 : 0 ≤ α⁻¹ * (β * |z.im|) := by positivity
  have h2 : 0 ≤ β⁻¹ * (α * |z.re|) := by positivity
  have e1 : α⁻¹ * (α * |z.re|) = |z.re| := inv_mul_cancel_left₀ hα.ne' _
  have e2 : β⁻¹ * (β * |z.im|) = |z.im| := inv_mul_cancel_left₀ hβ.ne' _
  simp only [l1, ofC]; nlinarith

lemma l1_act_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (M : Mat2) (z : ℂ) :
    l1 α β (act M (ofC z)) ≤ (α * (|M 0 0| + |M 0 1|) + β * (|M 1 0| + |M 1 1|)) * ‖z‖ := by
  have key : ∀ a b : ℝ, |a * z.re + b * z.im| ≤ (|a| + |b|) * ‖z‖ := fun a b => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    gcongr
    exacts [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]
  have := mul_le_mul_of_nonneg_left (key (M 0 0) (M 0 1)) hα
  have := mul_le_mul_of_nonneg_left (key (M 1 0) (M 1 1)) hβ
  simp only [l1, act, ofC]; linarith

lemma exists_l1_act {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {L : Mat2} (hL : L.det ≠ 0) :
    ∃ C > 0, ∀ z : ℂ, l1 α β (act L (ofC z)) ≤ C * ‖z‖ ∧ ‖z‖ ≤ C * l1 α β (act L (ofC z)) := by
  let A : Mat2 → ℝ := fun M => α * (|M 0 0| + |M 0 1|) + β * (|M 1 0| + |M 1 1|)
  have hA : ∀ M, 0 ≤ A M := fun M => by positivity
  have hB : 0 < α⁻¹ + β⁻¹ := by positivity
  let B := α⁻¹ + β⁻¹
  have hC : 0 ≤ B * A L⁻¹ * B := by have := hA L⁻¹; positivity
  have h5 := hA L
  have h6 := hA L⁻¹
  refine ⟨A L + B * A L⁻¹ * B + 1, by positivity, fun z => ⟨(l1_act_le hα.le hβ.le L z).trans ?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (show A L ≤ _ by linarith) (norm_nonneg _)
  · have e : act L⁻¹ (ofC (toC (act L (ofC z)))) = ofC z := by
      rw [ofC_toC, ← act_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit hL), act_one]
    have h1 := l1_act_le hα.le hβ.le L⁻¹ (toC (act L (ofC z)))
    rw [e] at h1
    have h2 := norm_le_l1 hα hβ z
    have h3 := norm_le_l1 hα hβ (toC (act L (ofC z)))
    rw [ofC_toC] at h3
    have h4 := l1_nonneg hα.le hβ.le (act L (ofC z))
    calc ‖z‖ ≤ B * (A L⁻¹ * ‖toC (act L (ofC z))‖) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 hB.le)
      _ ≤ B * (A L⁻¹ * (B * l1 α β (act L (ofC z)))) := by gcongr
      _ = B * A L⁻¹ * B * l1 α β (act L (ofC z)) := by ring
      _ ≤ _ := by gcongr; linarith

/-! ### Local control -/

variable {S : Surface} {F : FlatStructure S} {α β : ℝ}

/-- Uniform local control of flat Lipschitz functions at `u`: they vary little near `u`, and
one of them separates a neighborhood of `u` from the complement of a given neighborhood. -/
structure LocCtl (F : FlatStructure S) (α β : ℝ) (u : Cov S) : Prop where
  small : ∀ ε > 0, ∀ᶠ v in 𝓝 u, ∀ φ, FLip F α β φ → |φ v - φ u| ≤ ε
  barrier : ∀ N ∈ 𝓝 u, ∃ φ, FLip F α β φ ∧ ∃ r > 0, ∀ᶠ v in 𝓝 u, ∀ w, φ w - φ v < r → w ∈ N

/-- A barrier from a radial function on an open set. -/
lemma barrier_of_radial (hα : 0 ≤ α) (hβ : 0 ≤ β) {u : Cov S} {U : Set (Cov S)} (hU : IsOpen U)
    {ρ : Cov S → ℝ} (hρ : ContinuousOn ρ U) {r : ℝ}
    (hK : IsClosed {v | v ∈ U ∧ ρ v ≤ r})
    (hlip : ∀ v ∈ U, ρ v ≤ r → v ≠ u → FLipAt F α β ρ v) :
    ∃ φ, FLip F α β φ ∧ (∀ v ∈ U, φ v = min r (ρ v)) ∧ ∀ v ∉ U, φ v = r := by
  classical
  let φ : Cov S → ℝ := fun v => if v ∈ U then min r (ρ v) else r
  have hin : ∀ v ∈ U, φ v = min r (ρ v) := fun v hv => ite_eq_left hv
  have hout : ∀ v ∉ U, φ v = r := fun v hv => ite_eq_right hv
  have hconst : ∀ v, v ∉ {v | v ∈ U ∧ ρ v ≤ r} → ∀ᶠ w in 𝓝 v, φ w = r := fun v hv => by
    filter_upwards [hK.isOpen_compl.mem_nhds hv] with w hw
    by_cases hwU : w ∈ U
    · rw [hin w hwU]; exact min_eq_left (not_le.1 fun h => hw ⟨hwU, h⟩).le
    · exact hout w hwU
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun v => by
    by_cases hv : v ∈ U
    · exact (ContinuousAt.congr (continuousAt_const.min (hρ.continuousAt (hU.mem_nhds hv)))
        (eventually_of_mem (hU.mem_nhds hv) fun w hw => (hin w hw).symm))
    · exact ContinuousAt.congr continuousAt_const ((hconst v fun h => hv h.1).mono fun w hw => hw.symm)
  refine ⟨φ, FLip.of_seg hc (K := {pr u}) (finite_singleton _) fun c a b γ hs t ht htK => ?_,
    hin, hout⟩
  have ht' := Ioo_subset_Icc_self ht
  by_cases hv : γ t ∈ {v | v ∈ U ∧ ρ v ≤ r}
  · have hvu : γ t ≠ u := fun e => htK (by rw [e]; rfl)
    obtain ⟨V, hV, hV'⟩ := (hlip _ hv.1 hv.2 hvu).in_chart hs.mem (hs.src ht')
    filter_upwards [(hs.contAt ht).eventually (inter_mem hV (hU.mem_nhds hv.1)),
      Icc_mem_nhds ht.1 ht.2] with s h1 h2
    have := hV' _ (mem_of_mem_nhds hV) _ h1.1
    rw [hs.coord ht', hs.coord h2, l1_seg] at this
    rw [hin _ h1.2, hin _ hv.1]
    refine le_trans ?_ this
    simpa using abs_min_sub_min_le_max r (ρ (γ s)) r (ρ (γ t))
  · filter_upwards [(hs.contAt ht).eventually (hconst _ hv)] with s h1
    rw [h1, (hconst _ hv).self_of_nhds, sub_self, abs_zero]
    exact mul_nonneg (l1_nonneg hα hβ _) (abs_nonneg _)

/-- Local control from a chart `E` at `u`, a radial coordinate `ρ` in that chart vanishing
exactly at the center, and an upper bound `C ρ` for the variation. -/
lemma locCtl_of_chart (hα : 0 ≤ α) (hβ : 0 ≤ β) {u : Cov S} {E : Chart (Cov S)}
    (hu : u ∈ E.source) {ρ : Plane → ℝ} (hρc : Continuous ρ) (hρ0 : ρ (E u) = 0)
    {R : ℝ} (hR : 0 < R)
    (hcomp : ∀ r, 0 < r → r ≤ R → IsCompact {p | ρ p ≤ r})
    (hsmall : ∀ N ∈ 𝓝 (E u), ∃ r > 0, ∀ p, ρ p ≤ r → p ∈ N)
    {C : ℝ} (hC : 0 < C)
    (hup : ∀ p, ρ p ≤ R → ∀ φ, FLip F α β φ → |φ (E.symm p) - φ u| ≤ C * ρ p)
    (hlip : ∀ v ∈ E.source, ρ (E v) ≤ R → v ≠ u → FLipAt F α β (fun w => ρ (E w)) v) :
    LocCtl F α β u := by
  have hEc : ContinuousAt (fun v => ρ (E v)) u := hρc.continuousAt.comp (E.continuousAt hu)
  constructor
  · intro ε hε
    have hpos : 0 < min R (ε / C) := lt_min hR (div_pos hε hC)
    have : ∀ᶠ v in 𝓝 u, ρ (E v) < min R (ε / C) :=
      hEc.eventually (gt_mem_nhds (by simpa [hρ0] using hpos))
    filter_upwards [this, E.open_source.mem_nhds hu] with v hv hvE φ hφ
    have := hup _ (hv.le.trans (min_le_left _ _)) φ hφ
    rw [E.left_inv hvE] at this
    refine this.trans ?_
    rw [← le_div_iff₀' hC]; exact hv.le.trans (min_le_right _ _)
  · intro N hN
    obtain ⟨r₀, hr₀, hsub⟩ := hsmall _ (inter_mem (E.open_target.mem_nhds (E.map_source hu))
      (chart_tendsto_symm E hu hN))
    set r := min r₀ R
    have hr : 0 < r := lt_min hr₀ hR
    have hsub' : ∀ p, ρ p ≤ r → p ∈ E.target ∧ E.symm p ∈ N := fun p hp =>
      hsub p (hp.trans (min_le_left _ _))
    have hK : IsClosed {v | v ∈ E.source ∧ ρ (E v) ≤ r} := by
      have : {v | v ∈ E.source ∧ ρ (E v) ≤ r} = E.symm '' {p | ρ p ≤ r} := by
        ext v; constructor
        · rintro ⟨h1, h2⟩; exact ⟨E v, h2, E.left_inv h1⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨E.map_target (hsub' p hp).1, by rwa [E.right_inv (hsub' p hp).1]⟩
      rw [this]
      exact ((hcomp r hr (min_le_right _ _)).image_of_continuousOn
        (E.continuousOn_symm.mono fun p hp => (hsub' p hp).1)).isClosed
    obtain ⟨φ, hφ, hin, hout⟩ := barrier_of_radial hα hβ E.open_source
      (ρ := fun v => ρ (E v)) (hρc.comp_continuousOn E.continuousOn) hK
      fun v hv hvr => hlip v hv (hvr.trans (min_le_right _ _))
    refine ⟨φ, hφ, r / 2, half_pos hr, ?_⟩
    have : ∀ᶠ v in 𝓝 u, ρ (E v) < r / 2 :=
      hEc.eventually (gt_mem_nhds (by simpa [hρ0] using half_pos hr))
    filter_upwards [this, E.open_source.mem_nhds hu] with v hv hvE w hw
    rw [hin v hvE, min_eq_right (by linarith)] at hw
    have hw' : w ∈ E.source ∧ ρ (E w) ≤ r := by
      by_contra hn
      have : φ w = r := by
        by_cases hwE : w ∈ E.source
        · rw [hin w hwE]; exact min_eq_left (not_le.1 fun h => hn ⟨hwE, h⟩).le
        · exact hout w hwE
      linarith
    have := (hsub' _ hw'.2).2
    rwa [E.left_inv hw'.1] at this

lemma locCtl_regular (hα : 0 < α) (hβ : 0 < β) {u : Cov S} (hu : pr u ∉ F.sing) :
    LocCtl F α β u := by
  obtain ⟨c, hc, E, r, hr, hE, hL, hball⟩ := exists_fball hu
  have hball' : ball (E u) r ⊆ E.target := ball_subset_closedBall.trans hball
  set m := min α β
  have hm : 0 < m := lt_min hα hβ
  have hlow : ∀ p, m * dist p (E u) ≤ l1 α β (p - E u) := fun p => by
    rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_right (min_le_left α β) (abs_nonneg (p - E u).1)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right α β) (abs_nonneg (p - E u).2)
    have h3 := mul_nonneg hα.le (abs_nonneg (p - E u).1)
    have h4 := mul_nonneg hβ.le (abs_nonneg (p - E u).2)
    unfold l1
    rcases le_total |(p - E u).1| |(p - E u).2| with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hcont : Continuous fun p => l1 α β (p - E u) := (continuous_l1 α β).comp (by fun_prop)
  have hin : ∀ p, l1 α β (p - E u) ≤ m * (r / 2) → p ∈ ball (E u) r := fun p hp => by
    have := le_of_mul_le_mul_left ((hlow p).trans hp) hm
    rw [mem_ball]; linarith
  refine locCtl_of_chart hα.le hβ.le hE hcont (by simp)
    (R := m * (r / 2)) (by positivity) (C := 1) (hC := one_pos)
    (fun s _ hs => ?_) (fun N hN => ?_) (fun p hp φ hφ => ?_) (fun v hv _ _ => ?_)
  · refine (isCompact_closedBall (E u) r).of_isClosed_subset (isClosed_le hcont continuous_const)
      fun p hp => ball_subset_closedBall (hin p (le_trans hp hs))
  · obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨m * (δ / 2), by positivity, fun p hp => hδN ?_⟩
    have := le_of_mul_le_mul_left ((hlow p).trans hp) hm
    rw [mem_ball]; linarith
  · have := hφ.onBall hL hc hball' (mem_ball_self hr) (hin p hp)
    rwa [E.left_inv hE, ← one_mul (l1 α β _)] at this
  · refine ⟨c, hc, (hL v hv).1, E.source, E.open_source.mem_nhds hv, fun x hx y hy => ?_⟩
    rw [← (hL x hx).2, ← (hL y hy).2]
    have a1 := l1_add_le hα.le hβ.le (E y - E x) (E x - E u)
    have a2 := l1_add_le hα.le hβ.le (E x - E y) (E y - E u)
    rw [sub_add_sub_cancel] at a1 a2
    rw [l1_sub_comm α β (E x) (E y)] at a2
    rw [abs_sub_le_iff]; constructor <;> linarith


/-! ### Cone points -/

/-- The data of a cone point. -/
structure Cone (F : FlatStructure S) (s : S) where
  e : Chart S
  R : ℝ
  L : Mat2
  k : ℕ
  two_le : 2 ≤ k
  mem : s ∈ e.source
  zero : e s = 0
  det : 0 < L.det
  tgt : ∀ w : ℂ, ‖w‖ < Real.exp R → ofC w ∈ e.target
  loc : ∀ z : ℂ, z.re < R → ∃ c ∈ F.atlas, e.symm (ofC (Complex.exp z)) ∈ c.source ∧
      ∃ (ε : ℝ) (t : Plane), (ε = 1 ∨ ε = -1) ∧ ∀ᶠ z' in 𝓝 z,
        c (e.symm (ofC (Complex.exp z'))) = ε • act L (ofC (Complex.exp ((k : ℂ) / 2 * z'))) + t

lemma nonempty_cone {s : S} (hs : s ∈ F.sing) : Nonempty (Cone F s) := by
  obtain ⟨k, hk, e, R, L, h1, h2, h3, h4, h5⟩ := F.cone s hs
  exact ⟨⟨e, R, L, k, hk, h1, h2, h3, h4, h5⟩⟩

/-- A local branch of the logarithm near `exp z`. -/
def blog (z w : ℂ) : ℂ := z + Complex.log (w / Complex.exp z)

lemma exp_blog (z : ℂ) {w : ℂ} (hw : w ≠ 0) : Complex.exp (blog z w) = w := by
  rw [blog, Complex.exp_add, Complex.exp_log (div_ne_zero hw (Complex.exp_ne_zero z)),
    mul_div_cancel₀ _ (Complex.exp_ne_zero z)]

@[simp] lemma blog_exp (z : ℂ) : blog z (Complex.exp z) = z := by
  simp [blog, Complex.exp_ne_zero]

lemma tendsto_blog (z : ℂ) : Tendsto (blog z) (𝓝 (Complex.exp z)) (𝓝 z) := by
  have h : ContinuousAt (blog z) (Complex.exp z) := by
    refine continuousAt_const.add (ContinuousAt.clog (f := fun w => w / Complex.exp z)
      (by fun_prop) ?_)
    simp [Complex.exp_ne_zero]
  simpa using h.tendsto

namespace Cone
variable {s : S} (K : Cone F s)

/-- The exponent `k / 2`. -/
def q : ℝ := K.k / 2

lemma q_pos : 0 < K.q := by
  have : (2 : ℝ) ≤ K.k := by exact_mod_cast K.two_le
  unfold q; linarith

/-- The point of the surface with logarithmic coordinate `z`. -/
def at' (z : ℂ) : S := K.e.symm (ofC (Complex.exp z))

/-- The developed coordinate. -/
def dv (z : ℂ) : ℂ := Complex.exp ((K.q : ℂ) * z)

lemma dv_eq (z : ℂ) : K.dv z = Complex.exp ((K.k : ℂ) / 2 * z) := by simp [dv, q]

lemma norm_dv (z : ℂ) : ‖K.dv z‖ = Real.exp (K.q * z.re) := by simp [dv, Complex.norm_exp]

@[fun_prop] lemma continuous_dv : Continuous K.dv := by unfold dv; fun_prop

/-- The flat radius. -/
def rad (w : ℂ) : ℝ := ‖w‖ ^ K.q

lemma rad_exp (z : ℂ) : K.rad (Complex.exp z) = ‖K.dv z‖ := by
  rw [rad, norm_dv, Complex.norm_exp, ← Real.exp_mul, mul_comm]

lemma rad_zero : K.rad 0 = 0 := by simp [rad, Real.zero_rpow K.q_pos.ne']

lemma continuous_rad : Continuous K.rad :=
  (Real.continuous_rpow_const K.q_pos.le).comp continuous_norm

lemma rad_nonneg (w : ℂ) : 0 ≤ K.rad w := Real.rpow_nonneg (norm_nonneg _) _

lemma rad_le_iff {w : ℂ} {r : ℝ} (hr : 0 ≤ r) : K.rad w ≤ r ^ K.q ↔ ‖w‖ ≤ r :=
  Real.rpow_le_rpow_iff (norm_nonneg _) hr K.q_pos

lemma tgt_exp {z : ℂ} (hz : z.re < K.R) : ofC (Complex.exp z) ∈ K.e.target :=
  K.tgt _ (by rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 hz)

lemma continuousAt_at' {z : ℂ} (hz : z.re < K.R) : ContinuousAt K.at' z :=
  ContinuousAt.comp (f := fun z => ofC (Complex.exp z)) (K.e.continuousAt_symm (K.tgt_exp hz))
    (by fun_prop)

/-- Local flat coordinates in logarithmic form. -/
lemma loc' {z : ℂ} (hz : z.re < K.R) : ∃ c ∈ F.atlas, K.at' z ∈ c.source ∧
    ∃ (ε : ℝ) (t : Plane), (ε = 1 ∨ ε = -1) ∧ ∀ᶠ z' in 𝓝 z,
      K.at' z' ∈ c.source ∧ c (K.at' z') = ε • act K.L (ofC (K.dv z')) + t := by
  obtain ⟨c, hc, h1, ε, t, hε, h2⟩ := K.loc z hz
  refine ⟨c, hc, h1, ε, t, hε, ?_⟩
  filter_upwards [(K.continuousAt_at' hz).eventually (c.open_source.mem_nhds h1), h2] with z' a b
  exact ⟨a, by rw [dv_eq]; exact b⟩

/-- Local flat coordinates on the surface. -/
lemma loc_surf {z : ℂ} (hz : z.re < K.R) : ∃ c ∈ F.atlas, K.at' z ∈ c.source ∧
    ∃ (ε : ℝ) (t : Plane), (ε = 1 ∨ ε = -1) ∧ ∀ᶠ x in 𝓝 (K.at' z),
      x ∈ K.e.source ∧ toC (K.e x) ≠ 0 ∧ x ∈ c.source ∧
      c x = ε • act K.L (ofC (K.dv (blog z (toC (K.e x))))) + t ∧
      K.rad (toC (K.e x)) = ‖K.dv (blog z (toC (K.e x)))‖ := by
  obtain ⟨c, hc, h1, ε, t, hε, h2⟩ := K.loc' hz
  refine ⟨c, hc, h1, ε, t, hε, ?_⟩
  have hsrc : K.at' z ∈ K.e.source := K.e.map_target (K.tgt_exp hz)
  have he : toC (K.e (K.at' z)) = Complex.exp z := by rw [at', K.e.right_inv (K.tgt_exp hz)]; rfl
  have hT : Tendsto (fun x => toC (K.e x)) (𝓝 (K.at' z)) (𝓝 (Complex.exp z)) := by
    rw [← he]; exact continuous_toC.continuousAt.comp (K.e.continuousAt hsrc)
  filter_upwards [K.e.open_source.mem_nhds hsrc, hT.eventually (eventually_ne_nhds
    (Complex.exp_ne_zero z)), ((tendsto_blog z).comp hT).eventually h2] with x a b d
  have hx : K.at' (blog z (toC (K.e x))) = x := by
    rw [at', exp_blog z b, ofC_toC, K.e.left_inv a]
  simp only [Function.comp, hx] at d
  exact ⟨a, b, d.1, d.2, by rw [← rad_exp, exp_blog z b]⟩

/-- Logarithmic coordinate at flat radius `ρ` and angle `θ`. -/
def ray (θ ρ : ℝ) : ℂ := ⟨Real.log ρ / K.q, θ⟩

lemma dv_ray (θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : K.dv (K.ray θ ρ) = ρ • K.dv ⟨0, θ⟩ := by
  have : (K.q : ℂ) * K.ray θ ρ = (Real.log ρ : ℂ) + (K.q : ℂ) * ⟨0, θ⟩ := by
    apply Complex.ext <;> simp [ray]
    field_simp [K.q_pos.ne']
  rw [dv, this, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, Complex.real_smul]; rfl

lemma ray_log (w : ℂ) : K.ray (Complex.log w).im (K.rad w) = Complex.log w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [ray, rad_zero]; rfl
  apply Complex.ext
  · simp only [ray, rad]
    rw [Real.log_rpow (norm_pos_iff.2 hw), Complex.log_re]; field_simp [K.q_pos.ne']
  · rfl

lemma continuousAt_ray (θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ContinuousAt (K.ray θ) ρ := by
  have : ContinuousAt (fun ρ => toC (Real.log ρ / K.q, θ)) ρ :=
    continuous_toC.continuousAt.comp (f := fun ρ => (Real.log ρ / K.q, θ))
      (((Real.continuousAt_log hρ.ne').div_const _).prodMk continuousAt_const)
  exact this

end Cone

lemma l1_sign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (v : Plane) : l1 α β (ε • v) = l1 α β v := by
  rcases hε with rfl | rfl <;> simp


/-- Along a path whose flat coordinates are locally affine in the parameter, flat Lipschitz
functions are Lipschitz. -/
lemma FLip.along {φ : Cov S → ℝ} (hφ : FLip F α β φ) {γ : ℝ → Cov S} {a b C : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ c ∈ F.atlas, ∃ o d : Plane, l1 α β d ≤ C ∧
      ∀ᶠ s in 𝓝 t, pr (γ s) ∈ c.source ∧ c (pr (γ s)) = o + s • d) :
    |φ (γ b) - φ (γ a)| ≤ C * (b - a) := by
  refine abs_sub_le_of_cofinite (g := fun t => φ (γ t)) hab (hφ.1.comp_continuousOn hγ)
    finite_empty fun t ht _ => ?_
  obtain ⟨c, hc, o, d, hd, hev⟩ := h t ht
  have hct : ContinuousAt γ t := hγ.continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨E, hE, hL⟩ := exists_isLiftOf hev.self_of_nhds.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (E.open_target.mem_nhds (E.map_source hE))
  have hEc : ContinuousAt (fun s => E (γ s)) t :=
    ContinuousAt.comp (f := γ) (E.continuousAt hE) hct
  have hev2 : ∀ᶠ s in 𝓝 t, γ s ∈ E.source ∧ E (γ s) ∈ ball (E (γ t)) r ∧ E (γ s) = o + s • d := by
    filter_upwards [hev, hct.eventually (E.open_source.mem_nhds hE),
      hEc.eventually (ball_mem_nhds _ hr)] with s h1 h2 h3
    exact ⟨h2, h3, by rw [(hL _ h2).2, h1.2]⟩
  filter_upwards [hev2] with s hs
  have := hφ.onBall hL hc hball (mem_ball_self hr) hs.2.1
  rw [E.left_inv hs.1, E.left_inv hE, hs.2.2, hev2.self_of_nhds.2.2, add_sub_add_left_eq_sub,
    ← sub_smul, l1_smul, mul_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

lemma locCtl_cone (hα : 0 < α) (hβ : 0 < β) {u : Cov S} (K : Cone F (pr u)) :
    LocCtl F α β u := by
  obtain ⟨E, hE, hL⟩ := exists_isLiftOf K.mem
  have hE0 : E u = 0 := by rw [(hL u hE).2, K.zero]
  obtain ⟨C, hC, hCb⟩ := exists_l1_act hα hβ K.det.ne'
  -- a disc in the lifted chart
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ w : ℂ, ‖w‖ ≤ δ → ofC w ∈ E.target ∧ ‖w‖ < Real.exp K.R := by
    have h1 : ∀ᶠ w : ℂ in 𝓝 0, ofC w ∈ E.target ∧ ‖w‖ < Real.exp K.R := by
      have := E.open_target.mem_nhds (E.map_source hE)
      rw [hE0] at this
      exact (continuous_ofC.tendsto 0).eventually this |>.and
        (continuous_norm.tendsto 0 |>.eventually (gt_mem_nhds (by simpa using Real.exp_pos K.R)))
    obtain ⟨δ, hδ, h⟩ := nhds_basis_closedBall.mem_iff.1 h1
    exact ⟨δ, hδ, fun w hw => h (by simpa using hw)⟩
  set R := δ ^ K.q with hRdef
  have hR : 0 < R := Real.rpow_pos_of_pos hδ _
  have hre : ∀ z : ℂ, ‖K.dv z‖ ≤ R → z.re < K.R ∧ ofC (Complex.exp z) ∈ E.target := fun z hz => by
    rw [← K.rad_exp, hRdef, K.rad_le_iff hδ.le] at hz
    obtain ⟨a, b⟩ := hδs _ hz
    rw [Complex.norm_exp, Real.exp_lt_exp] at b
    exact ⟨b, a⟩
  let ρ : Plane → ℝ := fun p => K.rad (toC p) / C
  have hρc : Continuous ρ := (K.continuous_rad.comp continuous_toC).div_const _
  have hρle : ∀ p r, 0 ≤ r → (ρ p ≤ r ^ K.q / C ↔ ‖toC p‖ ≤ r) := fun p r hr => by
    simp only [ρ]; rw [div_le_div_iff_of_pos_right hC, K.rad_le_iff hr]
  have hsymm0 : E.symm 0 = u := by rw [← hE0, E.left_inv hE]
  refine locCtl_of_chart hα.le hβ.le hE hρc (by simp [ρ, hE0, K.rad_zero]) (R := R / C)
    (by positivity) (C := C * C) (hC := by positivity) ?_ ?_ ?_ ?_
  · intro r hr hrR
    have hcl : IsClosed {p | ρ p ≤ r} := isClosed_le hρc continuous_const
    refine ((isCompact_closedBall (0 : ℂ) δ).image continuous_ofC).of_isClosed_subset hcl
      fun p hp => ⟨toC p, ?_, rfl⟩
    simpa using (hρle p δ hδ.le).1 (le_trans hp hrR)
  · intro N hN
    rw [hE0] at hN
    obtain ⟨δ', hδ', h⟩ := nhds_basis_closedBall.mem_iff.1
      (show ofC ⁻¹' N ∈ 𝓝 (0 : ℂ) from continuous_ofC.tendsto 0 hN)
    exact ⟨δ' ^ K.q / C, by have := Real.rpow_pos_of_pos hδ' K.q; positivity,
      fun p hp => h (show toC p ∈ closedBall 0 δ' by simpa using (hρle p δ' hδ'.le).1 hp)⟩
  · intro p hp φ hφ
    have hpR : K.rad (toC p) ≤ R := (div_le_div_iff_of_pos_right hC).1 hp
    rw [show C * C * ρ p = C * K.rad (toC p) by simp only [ρ]; field_simp]
    rcases eq_or_ne (toC p) 0 with h0 | h0
    · obtain rfl : p = 0 := congrArg ofC h0
      simp [hsymm0, K.rad_zero]
    set w := toC p
    set θ := (Complex.log w).im
    have hw : 0 < K.rad w := Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _
    let γ : ℝ → Cov S := fun s => E.symm (ofC (Complex.exp (K.ray θ s)))
    have hdv : ∀ s, 0 < s → ‖K.dv (K.ray θ s)‖ = s := fun s hs => by
      rw [K.dv_ray θ hs, norm_smul, K.norm_dv]; simp [abs_of_pos hs]
    have hγw : γ (K.rad w) = E.symm p := by simp only [γ, θ, K.ray_log, Complex.exp_log h0]; rfl
    have hin : ∀ s ∈ Ioc 0 (K.rad w), (K.ray θ s).re < K.R ∧
        ofC (Complex.exp (K.ray θ s)) ∈ E.target := fun s hs =>
      hre _ (by rw [hdv s hs.1]; exact hs.2.trans hpR)
    have hγc : ∀ s ∈ Ioc 0 (K.rad w), ContinuousAt γ s := fun s hs =>
      ContinuousAt.comp (f := fun s => ofC (Complex.exp (K.ray θ s)))
        (E.continuousAt_symm (hin s hs).2)
        (continuous_ofC.continuousAt.comp (f := fun s => Complex.exp (K.ray θ s))
          (Complex.continuous_exp.continuousAt.comp (K.continuousAt_ray θ hs.1)))
    have hbound : ∀ s ∈ Ioc 0 (K.rad w), |φ (γ (K.rad w)) - φ (γ s)| ≤ C * (K.rad w - s) :=
      fun s hs => hφ.along hs.2 (fun s' hs' => (hγc s' ⟨hs.1.trans_le hs'.1, hs'.2⟩).continuousWithinAt)
        fun t ht => by
          have ht0 : 0 < t := hs.1.trans ht.1
          obtain ⟨c, hc, -, ε, o, hε, hev⟩ := K.loc' (hin t ⟨ht0, ht.2.le⟩).1
          refine ⟨c, hc, o, ε • act K.L (ofC (K.dv ⟨0, θ⟩)), ?_, ?_⟩
          · rw [l1_sign hε]; simpa [K.norm_dv] using (hCb (K.dv ⟨0, θ⟩)).1
          · filter_upwards [(K.continuousAt_ray θ ht0).eventually hev, Ioo_mem_nhds ht0 ht.2]
              with s' h1 h2
            simp only [γ]
            rw [hL.pr_symm (hin s' ⟨h2.1, h2.2.le⟩).2]
            refine ⟨h1.1, ?_⟩
            change c (K.at' _) = _
            rw [h1.2, K.dv_ray θ h2.1, ofC_smul, act_smul, smul_comm, add_comm]
    have hlim : Tendsto γ (𝓝[>] 0) (𝓝 u) := by
      have hn : Tendsto (fun s => ‖Complex.exp (K.ray θ s)‖) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun s : ℝ => s ^ K.q⁻¹) (𝓝[>] 0) (𝓝 0) := by
          have := ((Real.continuous_rpow_const (inv_pos.2 K.q_pos).le).tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))
          rwa [Real.zero_rpow (inv_pos.2 K.q_pos).ne'] at this
        refine this.congr' (eventually_mem_nhdsWithin.mono fun s hs => ?_)
        dsimp only; rw [Complex.norm_exp, Real.rpow_def_of_pos hs]; rfl
      have h2 : Tendsto (fun s => ofC (Complex.exp (K.ray θ s))) (𝓝[>] 0) (𝓝 (E u)) := by
        rw [hE0]; exact (continuous_ofC.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.2 hn)
      exact (chart_tendsto_symm E hE).comp h2
    rw [← hγw]
    have l1' : Tendsto (fun s => |φ (γ (K.rad w)) - φ (γ s)|) (𝓝[>] 0)
        (𝓝 |φ (γ (K.rad w)) - φ u|) := (tendsto_const_nhds.sub ((hφ.1.tendsto u).comp hlim)).abs
    have l2' : Tendsto (fun s => C * (K.rad w - s)) (𝓝[>] 0) (𝓝 (C * (K.rad w - 0))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)).mono_left nhdsWithin_le_nhds
    rw [sub_zero] at l2'
    exact le_of_tendsto_of_tendsto l1' l2' (mem_of_superset (Ioc_mem_nhdsGT hw) hbound)
  · intro v hv hvR hvu
    have hvR : K.rad (toC (E v)) ≤ R := (div_le_div_iff_of_pos_right hC).1 hvR
    have h0 : toC (E v) ≠ 0 := fun h0 => hvu (E.injOn hv hE (by rw [hE0]; exact congrArg ofC h0))
    set z := Complex.log (toC (E v))
    have hz : Complex.exp z = toC (E v) := Complex.exp_log h0
    have hzR : z.re < K.R := (hre z (by rwa [← K.rad_exp, hz])).1
    have hat : K.at' z = pr v := by rw [Cone.at', hz, ofC_toC, ← hL.pr_symm (E.map_source hv),
      E.left_inv hv]
    obtain ⟨c, hc, h1, ε, o, hε, hev⟩ := K.loc_surf hzR
    rw [hat] at h1 hev
    refine ⟨c, hc, h1, E.source ∩ pr ⁻¹' {x | _}, inter_mem (E.open_source.mem_nhds hv)
      (continuous_pr.tendsto v hev), fun x hx y hy => ?_⟩
    obtain ⟨-, -, -, hx1, hx2⟩ := hx.2
    obtain ⟨-, -, -, hy1, hy2⟩ := hy.2
    simp only [ρ]
    rw [(hL x hx.1).2, (hL y hy.1).2, hx2, hy2, hx1, hy1, add_sub_add_right_eq_sub, ← smul_sub,
      l1_sign hε, ← act_sub, ← ofC_sub, ← sub_div, abs_div, abs_of_pos hC, div_le_iff₀' hC]
    exact (abs_norm_sub_norm_le _ _).trans (hCb _).2

lemma locCtl (hα : 0 < α) (hβ : 0 < β) (u : Cov S) : LocCtl F α β u := by
  by_cases hu : pr u ∈ F.sing
  · exact locCtl_cone hα hβ (nonempty_cone hu).some
  · exact locCtl_regular hα hβ hu

end
end Fried.Invariance
