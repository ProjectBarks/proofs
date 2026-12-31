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

public import Fried.Invariance.Spin
public import Fried.Invariance.Darts

/-! The map from a quarter cell in corner coordinates onto one sector of the unit disc. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Real
open Fried.Surface (polar continuous_polar norm_polar polar_zero polar_add polar_inj exists_polar
  sqA sqB sq_spec sq_inj sq_surj sq_cases)
open Fried.Thurston (cplx cx LocEmb LocDeg continuous_cplx continuous_ofC)

noncomputable section

/-- The angle in `[0, 1]` of the point `(a, b)` of a quarter cell. -/
def ang (a b : ℝ) : ℝ := 1 / 2 + (b - a) / (2 * max a b)

lemma ang_sq {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Icc (0 : ℝ) 1) : ang (sqA ρ θ) (sqB ρ θ) = θ := by
  rw [ang]
  rcases sq_cases ρ θ with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1, e2]
  · rw [max_eq_left (mul_le_of_le_one_right hρ.le (by linarith))]; field_simp; ring
  · rw [max_eq_right (mul_le_of_le_one_right hρ.le (by linarith))]; field_simp; ring

lemma sq_ang {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ang a b ∈ Icc (0 : ℝ) 1 ∧ sqA (max a b) (ang a b) = a ∧ sqB (max a b) (ang a b) = b := by
  obtain ⟨θ, hθ, e1, e2⟩ := sq_surj ha hb
  rcases (ha.trans (le_max_left a b)).eq_or_lt with h0 | h0
  · obtain rfl : a = 0 := le_antisymm (h0 ▸ le_max_left a b) ha
    obtain rfl : b = 0 := le_antisymm (h0 ▸ le_max_right 0 b) hb
    simp [ang, sqA, sqB]; norm_num
  · have := ang_sq h0 hθ
    rw [e1, e2] at this
    rw [this]; exact ⟨hθ, e1, e2⟩

lemma ang_zero (a : ℝ) (ha : 0 < a) : ang a 0 = 0 := by
  rw [ang, max_eq_left ha.le]; field_simp; ring
lemma ang_one (b : ℝ) (hb : 0 < b) : ang 0 b = 1 := by
  rw [ang, max_eq_right hb.le]; field_simp; ring

/-- The point of the unit disc for `(a, b)` in sector `k` of `N`. -/
def secPt (N : ℕ) (k : ℝ) (q : Plane) : ℂ := polar N (max q.1 q.2, k + ang q.1 q.2)

lemma norm_secPt (N : ℕ) (k : ℝ) {q : Plane} (hq : 0 ≤ q.1) : ‖secPt N k q‖ = max q.1 q.2 :=
  norm_polar N (hq.trans (le_max_left _ _))

lemma continuousOn_secPt (N : ℕ) (k : ℝ) : ContinuousOn (secPt N k) unitSq := by
  intro q hq
  rcases (hq.1.1.trans (le_max_left q.1 q.2)).eq_or_lt with h0 | h0
  · have e : secPt N k q = 0 := by simp [secPt, polar, ← h0]
    rw [ContinuousWithinAt, e]
    refine squeeze_zero_norm' (a := fun r : Plane => max r.1 r.2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr using (norm_secPt N k hr.1.1).le
    · rw [h0]
      exact ((continuous_fst.max continuous_snd).tendsto q).mono_left nhdsWithin_le_nhds
  · refine ContinuousAt.continuousWithinAt ?_
    have hm : Continuous fun r : Plane => max r.1 r.2 := continuous_fst.max continuous_snd
    have ha : ContinuousAt (fun r : Plane => ang r.1 r.2) q :=
      continuousAt_const.add ((continuous_snd.sub continuous_fst).continuousAt.div
        (continuousAt_const.mul hm.continuousAt) (mul_pos two_pos h0).ne')
    exact (continuous_polar N).continuousAt.comp (hm.continuousAt.prodMk
      (continuousAt_const.add ha))

lemma secPt_sq (N : ℕ) (k : ℝ) {ρ θ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    secPt N k (sqA ρ θ, sqB ρ θ) = polar N (ρ, k + θ) := by
  rw [secPt, (sq_spec hρ hθ).2.2.2.2]
  rcases hρ.1.eq_or_lt with rfl | h
  · exact polar_zero _ _ _
  · rw [ang_sq h hθ]

/-- Equality of polar points. -/
lemma polar_eq {N : ℕ} (hN : 0 < N) {ρ t ρ' t' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (h : polar N (ρ, t) = polar N (ρ', t')) : ρ = ρ' ∧ (0 < ρ → ∃ m : ℤ, t = t' + m * N) := by
  have e := congrArg norm h
  rw [norm_polar N hρ, norm_polar N hρ'] at e
  simp only at e; subst e
  refine ⟨rfl, fun hρ => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold polar at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (by exact_mod_cast hρ.ne') h)
  have hm' : 2 * π * t / N = 2 * π * t' / N + m * (2 * π) := by
    simpa using congrArg Complex.im hm
  refine ⟨m, ?_⟩
  field_simp at hm'
  linarith

/-- The open part of a quarter cell below its diagonal. -/
def lowTri : Set Plane := {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < 1}

lemma isOpen_lowTri : IsOpen lowTri :=
  (isOpen_lt continuous_const continuous_snd).and
    ((isOpen_lt continuous_snd continuous_fst).and (isOpen_lt continuous_fst continuous_const))

lemma int_eq_zero_of_abs_lt {m : ℤ} {c : ℝ} (h : |(m : ℝ) * c| < c) : m = 0 := by
  by_contra hm
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hc : 0 < c := (abs_nonneg _).trans_lt h
  rw [abs_mul, abs_of_pos hc] at h
  nlinarith

lemma ang_eq_low {r : Plane} (hr : r ∈ lowTri) : ang r.1 r.2 = r.2 / (2 * r.1) := by
  have ha : 0 < r.1 := hr.1.trans hr.2.1
  rw [ang, max_eq_left hr.2.1.le]; field_simp; ring

lemma ang_low {r : Plane} (hr : r ∈ lowTri) : ang r.1 r.2 ∈ Ioo (0 : ℝ) (1 / 2) := by
  have ha : 0 < r.1 := hr.1.trans hr.2.1
  rw [ang_eq_low hr]
  exact ⟨div_pos hr.1 (by positivity), (div_lt_iff₀ (by positivity)).2 (by linarith [hr.2.1])⟩

lemma locDeg_secPt {N : ℕ} (hN : 0 < N) (k : ℝ) {q : Plane} (hq : q ∈ lowTri) :
    LocEmb (fun r => ofC (secPt N k r)) lowTri ∧
      LocDeg (fun r => ofC (secPt N k r)) lowTri q 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let κ : ℝ := 2 * π / N
  have hκ : 0 < κ := by positivity
  let f : ℝ → ℝ := log
  let h : ℝ → ℝ → ℝ := fun a b => κ * (k + b / (2 * a))
  let T : Plane → Plane := fun r => (f r.1, h r.1 r.2)
  have eT : ∀ r ∈ lowTri, secPt N k r = Complex.exp (cplx (T r)) := by
    intro r hr
    have ha : 0 < r.1 := hr.1.trans hr.2.1
    rw [secPt, ang_eq_low hr, max_eq_left hr.2.1.le, polar]
    simp only [T, f, h, κ]
    rw [show 2 * π / N * (k + r.2 / (2 * r.1)) = 2 * π * (k + r.2 / (2 * r.1)) / N by ring]
    generalize 2 * π * (k + r.2 / (2 * r.1)) / N = φ
    rw [show cplx (log r.1, φ) = (log r.1 : ℂ) + (φ : ℂ) * Complex.I by
        apply Complex.ext <;> simp [cplx], Complex.exp_add, ← Complex.ofReal_exp, exp_log ha]
  have cT : ContinuousOn T lowTri := by
    intro r hr
    have ha : 0 < r.1 := hr.1.trans hr.2.1
    refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ ?_)
    · exact continuous_fst.continuousAt.log ha.ne'
    · exact continuousAt_const.mul (continuousAt_const.add (continuous_snd.continuousAt.div
        (continuousAt_const.mul continuous_fst.continuousAt) (mul_pos two_pos ha).ne'))
  have iT : InjOn T lowTri := by
    rintro r ⟨h1, h2, -⟩ r' ⟨h1', h2', -⟩ e
    have ha : 0 < r.1 := h1.trans h2
    simp only [T, f, h, Prod.mk.injEq] at e
    have e1 := log_injOn_pos ha (h1'.trans h2') e.1
    have e2 := e.2
    rw [← e1] at e2
    have e3 := add_left_cancel (mul_left_cancel₀ hκ.ne' e2)
    exact Prod.ext e1 ((div_left_inj' (by positivity)).1 e3)
  let V : Set Plane := {w | |w.2 - h q.1 q.2| < 1}
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hqV : T q ∈ V := by simp [V, T]
  let X : Plane → Plane := fun w => ofC (Complex.exp (cplx w))
  have EX : LocEmb X V := ⟨(continuous_ofC.comp (Complex.continuous_exp.comp
    continuous_cplx)).continuousOn, fun w hw w' hw' e => by
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg cplx e)
      have hm' : w.2 = w'.2 + m * (2 * π) := by simpa [cplx] using congrArg Complex.im hm
      have hw : |w.2 - h q.1 q.2| < 1 := hw
      have hw' : |w'.2 - h q.1 q.2| < 1 := hw'
      rw [abs_lt] at hw hw'
      obtain rfl := int_eq_zero_of_abs_lt (m := m) (c := 2 * π) (by
        rw [abs_lt]; constructor <;> linarith [pi_gt_three])
      have := congrArg ofC hm
      simpa using this⟩
  have ET : LocEmb T lowTri := ⟨cT, iT⟩
  have ha : 0 < q.1 := hq.1.trans hq.2.1
  have dT : LocDeg T lowTri q 1 := locDeg_tri (f := f) (h := h) ET (isOpen_lowTri.mem_nhds hq)
    (pos_mul_of_strictMonoOn (Ioi_mem_nhds ha) strictMonoOn_log)
    (pos_mul_of_strictMonoOn univ_mem fun x _ y _ hxy => by
      simp only [h]; gcongr)
  have sub : lowTri ⊆ unitSq := fun r hr => ⟨⟨(hr.1.trans hr.2.1).le, hr.2.2.le⟩,
    hr.1.le, (hr.2.1.trans hr.2.2).le⟩
  refine ⟨⟨continuous_ofC.comp_continuousOn ((continuousOn_secPt N k).mono sub),
    fun r hr r' hr' e => ?_⟩, ?_⟩
  · have e := congrArg cplx e
    simp only [Thurston.cplx_ofC, secPt, max_eq_left hr.2.1.le, max_eq_left hr'.2.1.le] at e
    have hr0 : 0 < r.1 := hr.1.trans hr.2.1
    obtain ⟨e1, e2⟩ := polar_eq hN hr0.le (hr'.1.trans hr'.2.1).le e
    obtain ⟨m, hm⟩ := e2 hr0
    have b1 := ang_low hr; have b2 := ang_low hr'
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    obtain rfl := int_eq_zero_of_abs_lt (m := m) (c := N) (by
      rw [abs_lt]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2])
    have e3 : ang r.1 r.2 = ang r'.1 r'.2 := by simpa using hm
    obtain ⟨-, -, a2⟩ := sq_ang hr0.le hr.1.le
    obtain ⟨-, -, c2⟩ := sq_ang (hr'.1.trans hr'.2.1).le hr'.1.le
    rw [max_eq_left hr.2.1.le, e3, e1] at a2
    rw [max_eq_left hr'.2.1.le] at c2
    exact Prod.ext e1 (a2.symm.trans c2)
  · have := NormalForm.deg_comp_move (c := fun r => ofC (secPt N k r)) ET EX dT
      (locDeg_exp EX (hV.mem_nhds hqV)) (isOpen_lowTri.mem_nhds hq)
      (mem_of_superset (isOpen_lowTri.mem_nhds hq) fun r hr => congrArg ofC (eT r hr))
      (isOpen_lowTri.mem_nhds hq)
    rwa [mul_one] at this

end
end Fried.Invariance
