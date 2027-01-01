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
public import DegreeSixKernel.LatticeDecay.Sh.Erg
public import DegreeSixKernel.LatticeDecay.Sh.Decay
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Absence of an atom at the origin -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Sh

noncomputable section

open Finset Filter Topology MeasureTheory

namespace Rep

variable {G E : Type} [Group G] [AddCommGroup E] [Module ℝ E] (R : Rep G E)

/-- The norm. -/
def nm (x : E) : ℝ := √(R.n2 x)

theorem nm_nonneg (x : E) : 0 ≤ R.nm x := Real.sqrt_nonneg _

theorem nm_sq (x : E) : R.nm x ^ 2 = R.n2 x := Real.sq_sqrt (R.n2_nonneg x)

theorem ip_le_nm (x y : E) : R.ip x y ≤ R.nm x * R.nm y := by
  have key : ∀ l : ℝ, 0 < l → 2 * l * R.ip x y ≤ l ^ 2 * R.nm x ^ 2 + R.nm y ^ 2 := fun l hl ↦ by
    have h := R.n2_nonneg (l • x - y)
    rw [n2_sub, n2_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [nm_sq, nm_sq]; linarith
  by_contra hc
  rw [not_le] at hc
  have ha := R.nm_nonneg x
  have hb := R.nm_nonneg y
  have hp : 0 < R.ip x y := (mul_nonneg ha hb).trans_lt hc
  rcases ha.eq_or_lt with h | h
  · have := key ((R.nm y ^ 2 + 1) / R.ip x y) (by positivity)
    rw [← h, mul_assoc, div_mul_cancel₀ _ hp.ne'] at this
    nlinarith [sq_nonneg (R.nm y)]
  rcases hb.eq_or_lt with h' | h'
  · have := key (R.ip x y / R.nm x ^ 2) (by positivity)
    rw [← h'] at this
    have e : (R.ip x y / R.nm x ^ 2) ^ 2 * R.nm x ^ 2 = R.ip x y ^ 2 / R.nm x ^ 2 := by field_simp
    have e2 : 2 * (R.ip x y / R.nm x ^ 2) * R.ip x y = 2 * (R.ip x y ^ 2 / R.nm x ^ 2) := by ring
    have : 0 < R.ip x y ^ 2 / R.nm x ^ 2 := by positivity
    linarith
  · have := key (R.nm y / R.nm x) (by positivity)
    have e : (R.nm y / R.nm x) ^ 2 * R.nm x ^ 2 = R.nm y ^ 2 := by field_simp
    rw [e] at this
    have : R.nm y ^ 2 < R.nm y / R.nm x * R.ip x y := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ h]; nlinarith
    linarith

theorem nm_add_le (x y : E) : R.nm (x + y) ≤ R.nm x + R.nm y := by
  refine (pow_le_pow_iff_left₀ (R.nm_nonneg _) (add_nonneg (R.nm_nonneg _) (R.nm_nonneg _))
    two_ne_zero).1 ?_
  rw [nm_sq, add_sq, nm_sq, nm_sq, n2_add]; linarith [R.ip_le_nm x y]

theorem nm_neg (x : E) : R.nm (-x) = R.nm x := by rw [nm, n2_neg]; rfl

theorem nm_act (g : G) (x : E) : R.nm (R.act g x) = R.nm x := by rw [nm, n2_act]; rfl

/-- Displacement. -/
def dn (g : G) (x : E) : ℝ := R.nm (R.act g x - x)

theorem dn_mul_le (g h : G) (x : E) : R.dn (g * h) x ≤ R.dn g x + R.dn h x := by
  have := R.nm_add_le (R.act g x - x) (R.act g (R.act h x - x))
  rw [nm_act, map_sub, ← act_mul, show R.act g x - x + (R.act (g * h) x - R.act g x) =
    R.act (g * h) x - x by abel] at this
  exact this

theorem dn_inv (g : G) (x : E) : R.dn g⁻¹ x = R.dn g x := congrArg Real.sqrt (R.dsp_inv g x)

theorem dn_le (g : G) (x y : E) : R.dn g x ≤ R.dn g y + 2 * R.nm (x - y) := by
  have e : R.act g x - x = (R.act g y - y) + (R.act g (x - y) + -(x - y)) := by
    rw [map_sub]; abel
  have h1 := R.nm_add_le (R.act g y - y) (R.act g (x - y) + -(x - y))
  have h2 := R.nm_add_le (R.act g (x - y)) (-(x - y))
  rw [nm_act, nm_neg] at h2
  rw [← e] at h1
  unfold dn; linarith

theorem dn_le_two (g : G) (x : E) : R.dn g x ≤ 2 * R.nm x := by
  have := R.nm_add_le (R.act g x) (-x)
  rw [nm_act, nm_neg, ← sub_eq_add_neg] at this
  unfold dn; linarith

theorem nm_sub_comm (x y : E) : R.nm (x - y) = R.nm (y - x) := by rw [← neg_sub, nm_neg]

end Rep

/-- Limit of a bounded sequence along a fixed ultrafilter. -/
def ulim (f : ℕ → ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) f

theorem tendsto_ulim {f : ℕ → ℝ} {M : ℝ} (h : ∀ n, f n ∈ Set.Icc 0 M) :
    Tendsto f (hyperfilter ℕ) (𝓝 (ulim f)) := by
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map f)
    (Ultrafilter.mem_map.2 (univ_mem' h))
  exact tendsto_nhds_limUnder ⟨a, ha⟩

namespace Rep

variable {G E : Type} [Group G] [AddCommGroup E] [Module ℝ E] {R : Rep G E}
  {vHom : Multiplicative Pl →* G}

/-- The ergodic averages of `x`. -/
def ea (R : Rep G E) (vHom : Multiplicative Pl →* G) (x : E) (n : ℕ) : E := (R.res vHom).ev x (erg n)

theorem nm_ev_le {P : PRep E} (hc : P.Cont) (x : E) (n : ℕ) : P.nm (P.ev x (erg n)) ≤ P.nm x := by
  refine Real.sqrt_le_sqrt ?_
  rw [n2_ev hc, ← sm_univ hc]
  calc _ ≤ ∫ _, (1 : ℝ) ∂P.spec x := MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
        (MeasureTheory.integrable_const _) (ae_of_all _ fun ξ ↦
          pow_le_one₀ (norm_nonneg _) (norm_erg_le ξ n))
    _ = _ := by simp [sm]

theorem tendsto_dn (x : E) (hc : (R.res vHom).Cont) (g : G) :
    Tendsto (fun n ↦ R.dn g (R.ea vHom x n)) (hyperfilter ℕ) (𝓝 (ulim fun n ↦ R.dn g (R.ea vHom x n))) :=
  tendsto_ulim (M := 2 * R.nm x) fun n ↦ ⟨R.nm_nonneg _, (R.dn_le_two _ _).trans
    (mul_le_mul_of_nonneg_left (nm_ev_le hc x n) zero_le_two)⟩

/-- The limit displacement. -/
def limDn (x : E) (hc : (R.res vHom).Cont) : GroupSeminorm G where
  toFun g := ulim fun n ↦ R.dn g (R.ea vHom x n)
  map_one' := tendsto_nhds_unique (tendsto_dn x hc 1) (tendsto_const_nhds.congr fun n ↦ by
    simp [dn, nm, n2])
  inv' g := by simp only [dn_inv]
  mul_le' g h := le_of_tendsto_of_tendsto' (tendsto_dn x hc _)
    ((tendsto_dn x hc g).add (tendsto_dn x hc h)) fun n ↦ R.dn_mul_le g h _

theorem tendsto_sqrt_dist0 (x : E) :
    Tendsto (fun n ↦ √(4 * (R.res vHom).dist0 x (erg n))) atTop (𝓝 0) := by
  simpa using ((tendsto_dist0 (R := R.res vHom) x).const_mul 4).sqrt

theorem limDn_v (x : E) (hc : (R.res vHom).Cont) (v : Pl) : limDn x hc (vHom (.ofAdd v)) = 0 := by
  refine tendsto_nhds_unique (tendsto_dn x hc _) (squeeze_zero (fun _ ↦ R.nm_nonneg _)
    (fun n ↦ Real.sqrt_le_sqrt ?_) ((tendsto_sqrt_dist0 (R := R) (vHom := vHom) x).mono_left Nat.hyperfilter_le_atTop))
  have := n2_ev_sub_le hc x (Cb.comp [(v, 1)] (erg n)) (erg n)
  rw [dist0_shift, ev_comp] at this
  simp only [ev_cons, ev_nil, one_smul, add_zero] at this
  refine this.trans (le_of_eq (by ring))

theorem limDn_le (x : E) (hc : (R.res vHom).Cont) (g : G) (m : ℕ) :
    limDn x hc g ≤ R.dn g (R.ea vHom x m) + 2 * √(2 * (R.res vHom).dist0 x (erg m)) := by
  refine le_of_tendsto_of_tendsto' (tendsto_dn x hc g) (g := fun n ↦ R.dn g (R.ea vHom x m) +
    2 * √(2 * (R.res vHom).dist0 x (erg n) + 2 * (R.res vHom).dist0 x (erg m))) ?_
    fun n ↦ (R.dn_le g _ (R.ea vHom x m)).trans ?_
  · have := ((((tendsto_dist0 (R := R.res vHom) x).const_mul 2).add_const
      (2 * (R.res vHom).dist0 x (erg m))).sqrt.const_mul 2).const_add (R.dn g (R.ea vHom x m))
    simp only [mul_zero, zero_add] at this
    exact this.mono_left Nat.hyperfilter_le_atTop
  · gcongr; exact Real.sqrt_le_sqrt (n2_ev_sub_le hc x _ _)

theorem tendsto_dn_one [TopologicalSpace G] (hcont : ∀ x y, Continuous fun g ↦ R.ip (R.act g x) y) (y : E) :
    Tendsto (fun g ↦ R.dn g y) (𝓝 1) (𝓝 0) := by
  have : (fun g ↦ R.dn g y) = fun g ↦ √(2 * R.n2 y - 2 * R.ip (R.act g y) y) :=
    funext fun g ↦ congrArg Real.sqrt (R.dsp_eq g y)
  rw [this]
  have hc : Continuous fun g ↦ √(2 * R.n2 y - 2 * R.ip (R.act g y) y) :=
    (continuous_const.sub (continuous_const.mul (hcont y y))).sqrt
  exact hc.tendsto' _ _ (by simp [n2])

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem cont_res (hv : Continuous fun v : Pl ↦ vHom (.ofAdd v))
    (hcont : ∀ x y, Continuous fun g ↦ R.ip (R.act g x) y) : (R.res vHom).Cont :=
  fun x y ↦ (hcont x y).comp hv

theorem limDn_cont (hcont : ∀ x y, Continuous fun g ↦ R.ip (R.act g x) y) (x : E)
    (hc : (R.res vHom).Cont) : Tendsto (limDn x hc) (𝓝 1) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun g ↦ ha.trans_le (apply_nonneg ..),
    fun a ha ↦ ?_⟩
  have h1 : Tendsto (fun m ↦ 2 * √(2 * (R.res vHom).dist0 x (erg m))) atTop (𝓝 0) := by
    simpa using ((tendsto_dist0 (R := R.res vHom) x).const_mul 2).sqrt.const_mul 2
  obtain ⟨m, hm⟩ := (h1.eventually (gt_mem_nhds ha)).exists
  have h2 := (tendsto_dn_one hcont (R.ea vHom x m)).add_const
    (2 * √(2 * (R.res vHom).dist0 x (erg m)))
  rw [zero_add] at h2
  exact (h2.eventually (gt_mem_nhds hm)).mono fun g hg ↦ (limDn_le x _ g m).trans_lt hg

/-- No atom at the origin for a vector whose almost invariant averages are small. -/
theorem sm_zero' (hv : Continuous fun v : Pl ↦ vHom (.ofAdd v))
    (hM : ∀ ν : GroupSeminorm G, Tendsto ν (𝓝 1) (𝓝 0) → (∀ v, ν (vHom v) = 0) → ∀ g, ν g = 0)
    (hcont : ∀ x y, Continuous fun g ↦ R.ip (R.act g x) y) (x : E)
    (hC : ∀ δ > 0, ∃ (K : Set G) (r : ℝ), IsCompact K ∧ 0 < r ∧ ∀ n,
      (∀ g ∈ K, R.dsp g (R.ea vHom x n) ≤ r ^ 2) → R.n2 (R.ea vHom x n) ≤ δ) :
    (R.res vHom).sm x {0} = 0 := by
  have hc := cont_res hv hcont
  have hz : ∀ g, Tendsto (fun n ↦ R.dn g (R.ea vHom x n)) (hyperfilter ℕ) (𝓝 0) := fun g ↦ by
    have h0 : limDn x hc g = 0 := hM _ (limDn_cont hcont x hc) (fun v ↦ limDn_v x hc v.toAdd) g
    exact h0 ▸ tendsto_dn x hc g
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (sm_nonneg _ _)
  obtain ⟨K, r, hK, hr, hC⟩ := hC δ hδ
  have hr4 : 0 < r / 4 := by positivity
  have hloc : ∀ g ∈ K, ∃ U ∈ 𝓝 g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∀ h ∈ U, R.dn h (R.ea vHom x n) ≤ r := by
    intro g _
    have t2 := (tendsto_dist0 (R := R.res vHom) x).mono_left Nat.hyperfilter_le_atTop
    have t3 : Tendsto (fun n ↦ √(4 * (R.res vHom).dist0 x (erg n))) (hyperfilter ℕ) (𝓝 0) :=
      (tendsto_sqrt_dist0 (R := R) (vHom := vHom) x).mono_left Nat.hyperfilter_le_atTop
    obtain ⟨m, hm⟩ := (t3.eventually (gt_mem_nhds hr4)).exists
    refine ⟨_, ((tendsto_dn_one hcont (R.ea vHom x m)).comp
      ((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g))).eventually
      (gt_mem_nhds hr4), ?_⟩
    filter_upwards [(hz g).eventually (gt_mem_nhds hr4), t3.eventually (gt_mem_nhds hr4)]
      with n h1 h2 h hh
    have h3 : R.nm (R.ea vHom x n - R.ea vHom x m) ≤ r / 4 := by
      have := n2_ev_sub_le hc x (erg n) (erg m)
      have a1 := (Real.sqrt_lt' hr4).1 h2
      have a2 := (Real.sqrt_lt' hr4).1 hm
      exact Real.sqrt_le_iff.2 ⟨hr4.le, this.trans (by linarith)⟩
    have h4 := R.dn_mul_le g (g⁻¹ * h) (R.ea vHom x n)
    rw [mul_inv_cancel_left] at h4
    have h5 := R.dn_le (g⁻¹ * h) (R.ea vHom x n) (R.ea vHom x m)
    have h6 : R.dn (g⁻¹ * h) (R.ea vHom x m) < r / 4 := hh
    linarith
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun g hg ↦ (hloc g hg).choose)
    fun g hg ↦ (hloc g hg).choose_spec.1
  have hall := (eventually_all_finset t).2 fun g _ ↦ (hloc g g.2).choose_spec.2
  have hfin : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (R.res vHom).sm x {0} ≤ δ := by
    filter_upwards [hall, (eventually_gt_atTop 0).filter_mono Nat.hyperfilter_le_atTop]
      with n hn hn0
    have h1 : R.n2 (R.ea vHom x n) ≤ δ := hC _ fun h hh ↦ by
      obtain ⟨g, hg, hh⟩ := Set.mem_iUnion₂.1 (ht hh)
      rw [dsp, ← nm_sq]
      exact pow_le_pow_left₀ (R.nm_nonneg _) (hn g hg h hh) 2
    have h2 : (R.res vHom).sm x {0} ≤ R.n2 (R.ea vHom x n) := by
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

/-- **No atom at the origin.** If vectors that are almost fixed by a compact set are small,
no vector has spectral mass at the origin for `V`. -/
theorem sm_zero (hv : Continuous fun v : Pl ↦ vHom (.ofAdd v))
    (hM : ∀ ν : GroupSeminorm G, Tendsto ν (𝓝 1) (𝓝 0) → (∀ v, ν (vHom v) = 0) → ∀ g, ν g = 0)
    (hcont : ∀ x y, Continuous fun g ↦ R.ip (R.act g x) y) {K : Set G} {C : ℝ}
    (hK : IsCompact K) (hC : ∀ y ε, 0 ≤ ε → (∀ g ∈ K, R.dsp g y ≤ ε) → R.n2 y ≤ C * ε) (x : E) :
    (R.res vHom).sm x {0} = 0 := by
  refine sm_zero' hv hM hcont x fun δ hδ ↦ ⟨K, √(δ / (|C| + 1)), hK,
    Real.sqrt_pos.2 (by positivity), fun n hn ↦ (hC _ _ (sq_nonneg _) hn).trans ?_⟩
  rw [Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

end Rep

section
open Rep
variable {E : Type} [AddCommGroup E] [Module ℝ E]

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
    exact (abs_add_le _ _).trans (add_le_add ((by rw [abs_mul]; gcongr; exact hM _)) ih)

end

end

end LatticeDecay.Sh
end
