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

public import CubicKernel.Base
public import CubicKernel.KernelCount.Base

@[expose] public section

/-! # Absence of spectral mass at the origin, per vector -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open Finset Filter Topology MeasureTheory CubicKernel.Core.Sh CubicKernel.Core.Sh.Rep

variable {E : Type} [AddCommGroup E] [Module ℝ E] {R : Rep GR E}

/-- No atom at the origin for a vector whose almost invariant averages are small. -/
theorem sm_zero' (hcont : ∀ x y, Continuous fun g ↦ R.ip (R.act g x) y) (x : E)
    (hC : ∀ δ > 0, ∃ (K : Set GR) (r : ℝ), IsCompact K ∧ 0 < r ∧ ∀ n,
      (∀ g ∈ K, R.dsp g (R.ea x n) ≤ r ^ 2) → R.n2 (R.ea x n) ≤ δ) :
    (R.res vHom).sm x {0} = 0 := by
  have hc := cont_res hcont
  have hz : ∀ g, Tendsto (fun n ↦ R.dn g (R.ea x n)) (hyperfilter ℕ) (𝓝 0) := fun g ↦ by
    have h0 : limDn x hc g = 0 := nu_eq_zero (limDn_cont hcont x) (fun t ↦ by
      rw [← CubicKernel.Layers.un_left]; exact limDn_v x hc (pt t 0)) g
    exact h0 ▸ tendsto_dn x hc g
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (sm_nonneg _ _)
  obtain ⟨K, r, hK, hr, hC⟩ := hC δ hδ
  have hr4 : 0 < r / 4 := by positivity
  have hloc : ∀ g ∈ K, ∃ U ∈ 𝓝 g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∀ h ∈ U, R.dn h (R.ea x n) ≤ r := by
    intro g _
    have t2 := (tendsto_dist0 (R := R.res vHom) x).mono_left Nat.hyperfilter_le_atTop
    have t3 : Tendsto (fun n ↦ √(4 * (R.res vHom).dist0 x (erg n))) (hyperfilter ℕ) (𝓝 0) :=
      (tendsto_sqrt_dist0 (R := R) x).mono_left Nat.hyperfilter_le_atTop
    obtain ⟨m, hm⟩ := (t3.eventually (gt_mem_nhds hr4)).exists
    refine ⟨_, ((tendsto_dn_one hcont (R.ea x m)).comp
      ((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g))).eventually
      (gt_mem_nhds hr4), ?_⟩
    filter_upwards [(hz g).eventually (gt_mem_nhds hr4), t3.eventually (gt_mem_nhds hr4)]
      with n h1 h2 h hh
    have h3 : R.nm (R.ea x n - R.ea x m) ≤ r / 4 := by
      have := n2_ev_sub_le hc x (erg n) (erg m)
      have a1 := (Real.sqrt_lt' hr4).1 h2
      have a2 := (Real.sqrt_lt' hr4).1 hm
      exact Real.sqrt_le_iff.2 ⟨hr4.le, this.trans (by linarith)⟩
    have h4 := R.dn_mul_le g (g⁻¹ * h) (R.ea x n)
    rw [mul_inv_cancel_left] at h4
    have h5 := R.dn_le (g⁻¹ * h) (R.ea x n) (R.ea x m)
    have h6 : R.dn (g⁻¹ * h) (R.ea x m) < r / 4 := hh
    linarith
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun g hg ↦ (hloc g hg).choose)
    fun g hg ↦ (hloc g hg).choose_spec.1
  have hall := (eventually_all_finset t).2 fun g _ ↦ (hloc g g.2).choose_spec.2
  have hfin : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (R.res vHom).sm x {0} ≤ δ := by
    filter_upwards [hall, (eventually_gt_atTop 0).filter_mono Nat.hyperfilter_le_atTop]
      with n hn hn0
    have h1 : R.n2 (R.ea x n) ≤ δ := hC _ fun h hh ↦ by
      obtain ⟨g, hg, hh⟩ := Set.mem_iUnion₂.1 (ht hh)
      rw [dsp, ← nm_sq]
      exact pow_le_pow_left₀ (R.nm_nonneg _) (hn g hg h hh) 2
    have h2 : (R.res vHom).sm x {0} ≤ R.n2 (R.ea x n) := by
      change _ ≤ (R.res vHom).n2 _
      rw [ea, n2_ev hc]
      have hi : Integrable (fun ξ ↦ ‖Cb.mul (erg n) ξ‖ ^ 2) ((R.res vHom).spec x) :=
        Integrable.of_bound ((Cb.cont_mul _).norm.pow 2).aestronglyMeasurable 1
          (ae_of_all _ fun ξ ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact pow_le_one₀ (norm_nonneg _) (norm_erg_le ξ n))
      have := setIntegral_le_integral (s := {0}) hi (ae_of_all _ fun _ ↦ by positivity)
      rwa [integral_singleton, mul_erg_zero hn0, norm_one, one_pow, smul_eq_mul, mul_one] at this
    linarith
  rw [zero_add]
  exact hfin.exists.choose_spec

/-- Decay of the averaged coefficient. -/
theorem decayX' (hcont : ∀ x y, Continuous fun g ↦ R.ip (R.act g x) y)
    {X : ℝ} (hX : 16 ≤ X) (x y : E) (hy : (R.res vHom).sm y {0} = 0) :
    ((mX X ^ 2 : ℕ) : ℝ)⁻¹ ^ 2 * ∑ i ∈ range (mX X ^ 2), ∑ j ∈ range (mX X ^ 2),
      R.ip y (R.act (mm X i j) x) ≤ (R.n2 x + R.n2 y) / mX X := by
  obtain ⟨hm, -, hαβ⟩ := mX_spec hX
  have hd := Rep.decay shears (Rep.cont_res hcont) hm hαβ (by norm_num)
    (v_mul_dX (by linarith)) x y hy
  rw [Rep.ip_avg] at hd
  refine le_trans (le_of_eq ?_) hd
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [R.symm, Rep.ip_act_act, ← Rep.act_mul]; rfl

theorem wt_cons (p : Pl × ℝ) (c : Cb) : Cb.wt (p :: c) = |p.2| + Cb.wt c := rfl

theorem wt_append (c d : Cb) : Cb.wt (c ++ d) = Cb.wt c + Cb.wt d := by simp [Cb.wt]

theorem wt_map (c : Cb) (f : Pl → Pl) (a : ℝ) :
    Cb.wt (c.map fun q ↦ (f q.1, a * q.2)) = |a| * Cb.wt c := by
  induction c with
  | nil => simp [Cb.wt]
  | cons p c ih => rw [List.map_cons, wt_cons, wt_cons, ih, abs_mul, mul_add]

theorem wt_comp (c d : Cb) : Cb.wt (Cb.comp c d) = Cb.wt c * Cb.wt d := by
  induction c with
  | nil => simp [Cb.wt, Cb.comp]
  | cons p c ih =>
    rw [Cb.comp, List.flatMap_cons, wt_append, ← Cb.comp, ih, wt_map, wt_cons, add_mul]

theorem wt_geo (u : Pl) (N : ℕ) : Cb.wt (geo u N) = N := by
  induction N with
  | zero => simp [geo, Cb.wt]
  | succ N ih => rw [geo, wt_cons, ih]; simp [add_comm]

theorem wt_ces (u : Pl) (n : ℕ) : Cb.wt (ces u n) ≤ 1 := by
  rw [ces, Cb.sc, wt_map _ (fun v ↦ v), wt_geo]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [abs_of_nonneg (by positivity)]; push_cast
  rw [inv_mul_cancel₀ (by positivity)]

theorem wt_nonneg (c : Cb) : 0 ≤ Cb.wt c :=
  List.sum_nonneg fun _ h ↦ by obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact abs_nonneg _

theorem wt_erg (n : ℕ) : Cb.wt (erg n) ≤ 1 := by
  rw [erg, wt_comp]; exact mul_le_one₀ (wt_ces _ _) (wt_nonneg _) (wt_ces _ _)

theorem ev_le {P : PRep E} (L : E → ℝ) (h0 : L 0 = 0) (hadd : ∀ x y, L (x + y) = L x + L y)
    (hsmul : ∀ (c : ℝ) x, L (c • x) = c * L x) {x : E} {M : ℝ} (hM : ∀ v, |L (P.tr v x)| ≤ M)
    (c : Cb) : |L (P.ev x c)| ≤ Cb.wt c * M := by
  induction c with
  | nil => simp [h0, Cb.wt]
  | cons p c ih =>
    rw [ev_cons, hadd, hsmul, wt_cons, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (abs_mul_le' le_rfl (hM _)) ih)

end

end CubicKernel.Core.BB
