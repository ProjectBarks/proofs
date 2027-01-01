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

public import GapLabelling.Sobolev.Interp

@[expose] public section

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace GapLabelling.Sobolev

open GapLabelling.Oper GapLabelling.Shared MeasureTheory Set Filter Topology ContinuousLinearMap Prof Finset
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Weak convergence from a total family -/

/-- Vectors against which `v` tends to zero. -/
def wsub (v : ℕ → L2s) : Submodule ℂ L2s where
  carrier := {w | Tendsto (fun m => ⟪w, v m⟫_ℂ) atTop (𝓝 0)}
  add_mem' ha hb := by simpa [inner_add_left] using Tendsto.add ha hb
  zero_mem' := by simp
  smul_mem' r w h := by simpa [inner_smul_left] using Tendsto.const_mul (conj r) h

theorem isClosed_wsub {v : ℕ → L2s} {M : ℝ} (hM : ∀ m, ‖v m‖ ≤ M) :
    IsClosed (wsub v : Set L2s) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  change Tendsto _ _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨w', hw', hd⟩ := Metric.mem_closure_iff.1 hw (ε / 2 / (M + 1)) (by positivity)
  obtain ⟨m0, hm0⟩ := Metric.tendsto_atTop.1 hw' (ε / 2) (by positivity)
  refine ⟨m0, fun m hm => ?_⟩
  have h1 := hm0 m hm
  rw [dist_zero_right] at h1 ⊢
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hd
  have h2 : ‖⟪w - w', v m⟫_ℂ‖ ≤ ‖w - w'‖ * M :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM m) (norm_nonneg _))
  have h3 := norm_add_le ⟪w - w', v m⟫_ℂ ⟪w', v m⟫_ℂ
  rw [← inner_add_left, sub_add_cancel] at h3
  linarith [norm_nonneg (w - w')]

/-! ### Rectangles with rational corners -/

/-- Indicator of `(-∞, r)`. -/
def cq (r : ℚ) : Bf := Bf.ind (Iio (r : ℝ)) measurableSet_Iio

theorem L2s_eq_zero_of_cq {w : L2s} (h : ∀ r s : ℚ, pr (cq r) (cq s) w = 0) : w = 0 := by
  have g : MeasurableSpace.generateFrom (⋃ a : ℚ, {Iio (a : ℝ)}) =
      (inferInstance : MeasurableSpace ℝ) :=
    Real.borel_eq_generateFrom_Iio_rat.symm.trans BorelSpace.measurable_eq.symm
  have c : IsCountablySpanning (⋃ a : ℚ, {Iio (a : ℝ)}) :=
    ⟨fun n => Iio ((n : ℚ) : ℝ), fun n => mem_iUnion.2 ⟨n, rfl⟩, iUnion_eq_univ_iff.2 fun x => by
      obtain ⟨n, hn⟩ := exists_nat_gt x; exact ⟨n, by simpa using hn⟩⟩
  have h' : ∀ r s : ℚ, ∫ z in Iio (r : ℝ) ×ˢ Iio (s : ℝ), w z ∂mu2 = 0 := fun r s =>
    (pr_ind _ _ w).symm.trans (h r s)
  refine L2s_eq_zero_of_pi (generateFrom_eq_prod g g c c).symm (Real.isPiSystem_Iio_rat.prod Real.isPiSystem_Iio_rat) ?_ ?_
  · have e : ∀ x ∈ Icc (0 : ℝ) 1, cq 2 x = o1 x := fun x hx => by
      have : x < 2 := by linarith [hx.2]
      simp [cq, Bf.ind_apply, this]
    rw [← pr_one, ← h 2 2, pr_def, pr_def, tp_congr fun x hx y hy => by rw [e x hx, e y hy]]
  · rintro _ ⟨_, hs, _, ht, rfl⟩
    obtain ⟨r, rfl⟩ := mem_iUnion.1 hs
    obtain ⟨s, rfl⟩ := mem_iUnion.1 ht
    exact h' r s

/-- Grid sizes. -/
def NN (m : ℕ) : ℕ := (m + 2).factorial

instance (m : ℕ) : NeZero (NN m) := ⟨Nat.factorial_ne_zero _⟩

theorem two_le_NN (m : ℕ) : 2 ≤ NN m :=
  (Nat.le_add_left 2 m).trans (Nat.self_le_factorial _)

theorem tendsto_NN : Tendsto (fun m => (NN m : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
    (fun m => (Nat.le_add_right m 2).trans (Nat.self_le_factorial _)) tendsto_id)

theorem exists_pre {N : ℕ} [NeZero N] (r : ℚ) (hr : r.den ∣ N) :
    ∃ k ≤ N, ∀ t ∈ Ico (0 : ℝ) 1, pre N k t = cq r t := by
  have cq_apply : ∀ t, cq r t = if t < r then 1 else 0 := fun t => by
    simp [cq, Bf.ind_apply, indicator_apply]
  simp only [cq_apply]
  rcases le_or_gt r 0 with h0 | h0
  · refine ⟨0, Nat.zero_le _, fun t ht => ?_⟩
    have : (r : ℝ) ≤ 0 := by exact_mod_cast h0
    rw [pre_apply' (Nat.zero_le _) ht.2, pt_zero, ite_eq_right (not_lt.2 ht.1),
      ite_eq_right (not_lt.2 (this.trans ht.1))]
  rcases le_or_gt 1 r with h1 | h1
  · refine ⟨N, le_rfl, fun t ht => ?_⟩
    have : (1 : ℝ) ≤ r := by exact_mod_cast h1
    rw [pre_apply, ite_eq_left (Or.inl le_rfl), ite_eq_left (ht.2.trans_le this)]
  obtain ⟨d, hd⟩ := hr
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 h0.le)
  have er : (r : ℝ) = a / r.den := by rw [Rat.cast_def, ha]; simp
  have hden : (0 : ℝ) < r.den := Nat.cast_pos.2 r.den_pos
  have had : a < r.den := by
    have : (r : ℝ) < 1 := by exact_mod_cast h1
    rw [er, div_lt_one hden] at this; exact_mod_cast this
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => NeZero.ne N (by simp [hd, h])
  have hk : a * d ≤ N := hd ▸ Nat.mul_le_mul_right d had.le
  have ep : pt N (a * d) = r := by
    rw [er, pt, hd]; push_cast; field_simp
  exact ⟨a * d, hk, fun t ht => by rw [pre_apply' hk ht.2, ep]⟩

theorem ae_Ico : ∀ᵐ x ∂mu1, x ∈ Ico (0 : ℝ) 1 := by
  filter_upwards [ae_mu1, ae_ne_mu1 1] with x hx h1 using ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩

theorem tp_congr_Ico {a b a' b' : Bf} (ha : ∀ x ∈ Ico (0 : ℝ) 1, a x = a' x)
    (hb : ∀ x ∈ Ico (0 : ℝ) 1, b x = b' x) : tp a b = tp a' b' := by
  refine MemLp.toLp_congr _ _ ?_
  have h1 : ∀ᵐ z ∂mu2, z.1 ∈ Ico (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae ae_Ico
  have h2 : ∀ᵐ z ∂mu2, z.2 ∈ Ico (0 : ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae ae_Ico
  filter_upwards [h1, h2] with z hz1 hz2
  rw [ha _ hz1, hb _ hz2]

/-- A bounded sequence whose integrals over grid rectangles vanish in the limit tends weakly
to zero. -/
theorem weak_tendsto {v : ℕ → L2s} {M K : ℝ} (hM : ∀ m, ‖v m‖ ^ 2 ≤ M)
    (hK : ∀ m k l, k ≤ NN m → l ≤ NN m →
      ‖pr (pre (NN m) k) (pre (NN m) l) (v m)‖ ^ 2 ≤ K / NN m) (w : L2s) :
    Tendsto (fun m => ⟪w, v m⟫_ℂ) atTop (𝓝 0) := by
  have hc : IsClosed (wsub v : Set L2s) := isClosed_wsub (M := M + 1) fun m => by
    nlinarith [hM m, sq_nonneg (‖v m‖ - 1)]
  have := hc.completeSpace_coe
  have hK' : Tendsto (fun m => K / (NN m : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_NN
  have top : wsub v = ⊤ := Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2
    fun w hw => L2s_eq_zero_of_cq fun r s => hw _ (show Tendsto _ _ _ from by
      refine squeeze_zero_norm' (a := fun m => √(K / NN m)) ?_ (by simpa using hK'.sqrt)
      filter_upwards [eventually_ge_atTop (r.den + s.den)] with m hm
      obtain ⟨k, hk, ek⟩ := exists_pre (N := NN m) r (Nat.dvd_factorial r.den_pos (by omega))
      obtain ⟨l, hl, el⟩ := exists_pre (N := NN m) s (Nat.dvd_factorial s.den_pos (by omega))
      rw [← tp_congr_Ico ek el]
      exact Real.le_sqrt_of_sq_le (hK m k l hk hl)))
  exact (top ▸ Submodule.mem_top : w ∈ wsub v)

end
end GapLabelling.Sobolev
end
