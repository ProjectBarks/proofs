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
public import DegreeSixKernel.LatticeDecay.Dn.ZSum
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Cutting a prime zeta sum at a height

At `s = 1 + 1/L` the places with `log N(v) > L` contribute a bounded amount, and any `k`
places contribute at most `e ∑_v N(v)^{-(1+t)} + k e^{-1/t}`. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace LatticeDecay.Dn

open NumberField IsDedekindDomain Filter Real
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

/-- `log N(v)`. -/
def lg (v : Plc K) : ℝ := log (Ideal.absNorm v.asIdeal)

theorem norm_pos' (v : Plc K) : (0 : ℝ) < Ideal.absNorm v.asIdeal :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))

theorem lg_nonneg (v : Plc K) : 0 ≤ lg v := log_natCast_nonneg _

theorem zw_eq (s : ℝ) (v : Plc K) : zw s v = exp (lg v * -s) := rpow_def_of_pos (norm_pos' v) _

theorem zw_anti {s t : ℝ} (h : s ≤ t) (v : Plc K) : zw t v ≤ zw s v := by
  rw [zw_eq, zw_eq]; exact exp_le_exp.2 (by nlinarith [lg_nonneg v])

theorem zall_eq (s : ℝ) : zall K s = ∑' v : Plc K, zw s v := by rw [zall, zs_eq]; simp

theorem lam_add {u : ℝ} : lam (1 + u) = log (1 / u) := by simp [lam]

/-- Any finite set of places contributes little. -/
theorem sum_zw_le (F : Finset (Plc K)) {s t : ℝ} (hs : 1 ≤ s) (ht : 0 < t) :
    ∑ v ∈ F, zw s v ≤ exp 1 * zall K (1 + t) + F.card * exp (-(1 / t)) := by
  have h1 : ∑ v ∈ F, zw (1 + t) v ≤ zall K (1 + t) :=
    sum_zw_le_zs (fun _ _ => Set.mem_univ _) (by linarith)
  have h2 : ∀ v ∈ F, zw s v ≤ exp 1 * zw (1 + t) v + exp (-(1 / t)) := fun v _ => by
    have hl := lg_nonneg v
    have hz := zw_nonneg (1 + t) v
    rw [zw_eq]
    by_cases h : lg v * t ≤ 1
    · refine le_add_of_le_of_nonneg ?_ (exp_pos _).le
      rw [zw_eq, ← exp_add]; exact exp_le_exp.2 (by nlinarith)
    · refine le_add_of_nonneg_of_le (by positivity) (exp_le_exp.2 ?_)
      have : 1 / t ≤ lg v := (div_le_iff₀ ht).2 (not_le.1 h).le
      nlinarith
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  gcongr

/-- The places above `e^{1/u}` contribute at most a constant times the drop of the total sum
between `1 + u` and `1 + 2u`. -/
theorem zs_tail_le {A : Set (Plc K)} {u : ℝ} (hu : 0 < u) (hA : ∀ v ∈ A, 1 ≤ lg v * u) :
    zs A (1 + u) ≤ 2 * (zall K (1 + u) - zall K (1 + (u + u))) := by
  have h1 : Summable (zw (K := K) (1 + u)) := summable_zw (by linarith)
  have h2 : Summable (zw (K := K) (1 + (u + u))) := summable_zw (by linarith)
  rw [zs_eq, zall_eq, zall_eq, ← h1.tsum_sub h2, ← tsum_mul_left]
  refine (h1.indicator A).tsum_le_tsum (fun v => ?_) ((h1.sub h2).mul_left 2)
  by_cases hv : v ∈ A
  · rw [Set.indicator_of_mem hv]
    have : zw (1 + (u + u)) v ≤ zw (1 + u) v * (1 / 2) := by
      rw [zw_eq, zw_eq, show lg v * -(1 + (u + u)) = lg v * -(1 + u) + -(lg v * u) by ring,
        exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      rw [exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [add_one_le_exp (lg v * u), hA v hv])
    linarith
  · rw [Set.indicator_of_notMem hv]
    have := zw_anti (s := 1 + u) (t := 1 + (u + u)) (by linarith) v
    linarith

theorem tendsto_one_add : Tendsto (fun L : ℝ => 1 + 1 / L) atTop (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simpa using hL

theorem lam_one_add (L : ℝ) : lam (1 + 1 / L) = log L := by rw [lam_add, one_div_one_div]

/-- If `P` has positive density and `W` has upper density zero, then for every `A` and all
large `L` there are at least `A L` places of `P` outside `W` and a finite set `E` with
`log N(v) ≤ L`. -/
theorem eventually_many {P W : Set (Plc K)} (E : Finset (Plc K)) {δ : ℝ} (hδ : 0 < δ)
    (hP : NumberField.Set.HasDirichletDensity P δ)
    (hW : ∀ c : ℝ, 0 < c → ∀ᶠ s in 𝓝[>] (1 : ℝ), zs W s < c * lam s) (A : ℝ) :
    ∀ᶠ L in atTop, ∃ F : Finset (Plc K), A * L ≤ F.card ∧
      ∀ v ∈ F, v ∈ P ∧ v ∉ W ∧ v ∉ E ∧ lg v ≤ L := by
  classical
  obtain ⟨M, hM⟩ := exists_abs_zall_sub_lam_le (K := K)
  have hP' := ((NumberField.Set.hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one _ _).1
    hP).eventually_const_lt (half_lt_self hδ)
  have hlog := tendsto_log_atTop
  set B : ℝ := E.card + exp 1 * M + max A 0 + 2 * (2 * M + log 2)
  have hsmall := (isLittleO_log_id_atTop.bound (show 0 < δ / 8 / exp 1 by positivity))
  filter_upwards [tendsto_one_add.eventually (hM.and (hP'.and (hW _ (show 0 < δ / 8 by positivity)))),
    (tendsto_id.atTop_div_const two_pos).eventually (tendsto_one_add.eventually hM),
    hlog.eventually (tendsto_one_add.eventually hM),
    hlog.eventually (hsmall.and (eventually_gt_atTop (max 0 (8 * B / δ)))),
    eventually_gt_atTop (0 : ℝ)] with L ⟨hM1, hP1, hW1⟩ hM2 hM3 ⟨hsm, hbig⟩ hL
  set l := log L
  have hl0 : 0 < l := (le_max_left _ _).trans_lt hbig
  have hlB : B < δ / 8 * l := by
    have := (div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hbig); linarith
  change _ < zs P _ / lam _ at hP1
  rw [lam_one_add] at hM1 hP1 hW1
  rw [lam_one_add] at hM2 hM3
  change _ < zs P _ / l at hP1
  rw [lt_div_iff₀ hl0] at hP1
  have hs : 1 < 1 + 1 / L := by simpa using hL
  have hfin : {v : Plc K | lg v ≤ L}.Finite :=
    ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌈exp L⌉₊).preimage
      HeightOneSpectrum.asIdeal_injective.injOn).subset fun v hv => by
        change Ideal.absNorm v.asIdeal ≤ _
        have : (Ideal.absNorm v.asIdeal : ℝ) ≤ exp L := (log_le_iff_le_exp (norm_pos' v)).1 hv
        exact_mod_cast this.trans (Nat.le_ceil _)
  let F := hfin.toFinset.filter fun v => v ∈ P ∧ v ∉ W ∧ v ∉ E
  have hF : ∀ v ∈ F, v ∈ P ∧ v ∉ W ∧ v ∉ E ∧ lg v ≤ L := fun v hv => by
    obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hv
    exact ⟨h2, h3, h4, hfin.mem_toFinset.1 h1⟩
  refine ⟨F, not_lt.1 fun hlt => ?_, hF⟩
  let T : Set (Plc K) := {v | L < lg v}
  have hsplit := zs_le_add_sum P W Finset.univ
    (fun i : Fin 3 => ![(E : Set (Plc K)), (F : Set (Plc K)), T] i) (fun v hv => by
      by_cases h1 : v ∈ W
      · exact Or.inl h1
      by_cases h2 : v ∈ E
      · exact Or.inr ⟨0, by simp, h2⟩
      by_cases h3 : lg v ≤ L
      · exact Or.inr ⟨1, by simp, Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨hfin.mem_toFinset.2 h3, hv, h1, h2⟩)⟩
      · exact Or.inr ⟨2, by simp, not_le.1 h3⟩) hs
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hsplit
  have hE := zs_finset_le E (s := 1 + 1 / L) (by linarith)
  have hhead := sum_zw_le F hs.le (one_div_pos.2 hl0)
  rw [show zs (F : Set (Plc K)) (1 + 1 / L) = ∑ v ∈ F, zw (1 + 1 / L) v by
    rw [zs_eq, tsum_eq_sum (s := F) fun v hv => Set.indicator_of_notMem hv _]
    exact Finset.sum_congr rfl fun v hv => Set.indicator_of_mem hv _] at hsplit
  have hcard : F.card * exp (-(1 / (1 / l))) ≤ max A 0 := by
    rw [one_div_one_div, exp_neg, exp_log hL, ← div_eq_mul_inv, div_le_iff₀ hL]
    exact hlt.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le)
  have htail := zs_tail_le (A := T) (one_div_pos.2 hL) fun v hv => by
    rw [mul_one_div, le_div_iff₀ hL, one_mul]; exact le_of_lt hv
  rw [show 1 + (1 / L + 1 / L) = 1 + 1 / (L / 2) by field_simp; ring] at htail
  simp only [id] at hM2
  rw [log_div hL.ne' two_ne_zero] at hM2
  have hsm' : exp 1 * log l ≤ δ / 8 * l := by
    simp only [Real.norm_eq_abs, id, abs_of_pos hl0] at hsm
    have := (le_abs_self _).trans hsm
    rw [div_mul_eq_mul_div, le_div_iff₀ (exp_pos 1)] at this
    linarith
  have h3 : exp 1 * zall K (1 + 1 / l) ≤ exp 1 * (log l + M) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hM3).2]) (exp_pos _).le
  have h4 := (abs_le.1 hM1).2
  have h5 := (abs_le.1 hM2).1
  have : zs W (1 + 1 / L) + zs (E : Set (Plc K)) (1 + 1 / L) + ∑ v ∈ F, zw (1 + 1 / L) v +
      zs T (1 + 1 / L) ≤ δ / 8 * l + δ / 8 * l + B := by
    simp only [B]; linarith
  nlinarith

end LatticeDecay.Dn

end
end
