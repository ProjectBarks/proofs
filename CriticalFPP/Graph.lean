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

public import CriticalFPP.Limit

/-!
# Bernoulli and Poisson weights

The graph inequality for the measures `bernoulliWeights` and `poissonWeights`, and the two
examples with parallel edges.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP

/-- `m` parallel undirected edges between the two vertices `false` and `true`. -/
def parallelEdges (m : ℕ) : Multigraph Bool (Fin m) := ⟨fun _ => false, fun _ => true, false⟩

end CriticalFPP

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology
open Classical

noncomputable section

section Bridge
variable {E : Type*} [Fintype E]

lemma coe_proj {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((Set.projIcc (0 : ℝ) 1 zero_le_one p : unitInterval) : ℝ) = p := by
  rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]

lemma coin_real {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    (bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)).real {b} =
      if b then p else 1 - p := by
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl,
      coe_proj h0 h1]; rfl
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp),
      coe_proj h0 h1]; rfl

lemma pi_real {α : Type*} [MeasurableSpace α] (μ : E → Measure α) [∀ e, SigmaFinite (μ e)]
    (x : E → α) : (Measure.pi μ).real {x} = ∏ e, (μ e).real {x e} := by
  simp [measureReal_def, ENNReal.toReal_prod]

/-- Product of coins as a measure. -/
def coins (r : E → ℝ) : Measure (E → Bool) :=
  Measure.pi fun e => bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (r e))

instance (r : E → ℝ) : IsProbabilityMeasure (coins r) := by unfold coins; infer_instance

lemma int_coins {r : E → ℝ} (hr : Bias r) (f : (E → Bool) → ℝ) : ∫ ω, f ω ∂coins r = ex r f := by
  rw [integral_fintype Integrable.of_finite, ex_eq_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [coins, pi_real, smul_eq_mul]
  congr 1
  exact prod_congr rfl fun e _ => coin_real (hr e).1 (hr e).2 _

lemma bern_eq (r : E → ℝ) : bernoulliWeights r = (coins r).map bw := by
  symm
  refine (Measure.pi_map_pi (f := fun _ (b : Bool) => if b then (0 : ℕ) else 1)
    fun _ => (measurable_of_countable _).aemeasurable).trans ?_
  unfold bernoulliWeights
  congr 1; ext1 e
  rw [map_bernoulliMeasure]; rfl

lemma int_bern {r : E → ℝ} (hr : Bias r) (f : (E → ℕ) → ℝ) :
    Integrable f (bernoulliWeights r) ∧ ∫ w, f w ∂bernoulliWeights r = ex r fun ω => f (bw ω) := by
  rw [bern_eq]
  exact ⟨(integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).2 Integrable.of_finite, by
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, int_coins hr]⟩

instance (r : E → ℝ) : IsProbabilityMeasure (bernoulliWeights r) := by
  unfold bernoulliWeights; infer_instance
instance (r : E → ℝ) : IsProbabilityMeasure (poissonWeights r) := by
  unfold poissonWeights; infer_instance

lemma real_bern {r : E → ℝ} (hr : Bias r) (T : (E → ℕ) → ℕ) :
    (bernoulliWeights r).real {w | T w = 0} = ex r fun ω => ind (T (bw ω) = 0) := by
  rw [← (int_ind _ (measurable_of_countable T) fun n => n = 0).2, (int_bern hr _).2]

end Bridge

section Bern
variable {V E : Type*} [Fintype E] {G : Multigraph V E} {S A : Set V}

lemma genB_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    GenB P (fun _ => 0) 1 :=
  ⟨fun z _ _ => by simp, fun z _ => by simp⟩

lemma bern_graph {r : E → ℝ} (hr : ∀ e, 0 < r e ∧ r e ≤ 1) :
    GraphBounds (bernoulliWeights r) fun w => passageTime G w S A := by
  have hb : Bias r := fun e => ⟨(hr e).1.le, (hr e).2⟩
  simp only [passageTime_eq]
  refine bounds_of_gen (measurable_of_countable _) fun hg => ?_
  rw [real_bern hb] at hg ⊢
  by_cases h : Conn G A S
  · refine ⟨fun z hz hz1 => ⟨(int_bern hb _).1, ?_⟩, fun z hz1 => ⟨(int_bern hb _).1, ?_⟩⟩
    · rw [(int_bern hb _).2]
      have := bern_bound hr h hg hz hz1.ne
      rw [sgn_lt hz1] at this
      simp only [T] at this ⊢; linarith
    · rw [(int_bern hb _).2]
      have := bern_bound hr h hg (by linarith) hz1.ne'
      rw [sgn_gt hz1] at this
      simpa [T] using this
  · simp only [dist_of_not_conn h, ind, ite_true, ex_const]
    exact genB_zero _

end Bern

/-! ### Poisson weights -/

def pois (l : ℝ) (k : ℕ) : ℝ := exp (-l) * l ^ k / k.factorial

lemma pois_nonneg {l : ℝ} (hl : 0 ≤ l) (k : ℕ) : 0 ≤ pois l k := by unfold pois; positivity

lemma tendsto_nq {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun N : ℕ => N * (1 - exp (-l / N))) atTop (𝓝 l) := by
  have hlow : Tendsto (fun N : ℕ => l / (1 + l / N)) atTop (𝓝 (l / (1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat l))
      (by norm_num)
  rw [add_zero, div_one] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun N => nq_le (lam := fun _ : Unit => l) (fun _ => hl) N ())
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ht : 0 ≤ l / N := by positivity
  have h1 : exp (-l / N) * (1 + l / N) ≤ 1 := by
    calc _ ≤ exp (-l / N) * exp (l / N) := by gcongr; linarith [add_one_le_exp (l / N)]
      _ = 1 := by rw [← exp_add]; ring_nf; simp
  rw [div_le_iff₀ (by positivity)]
  have : (N : ℝ) * (l / N) = l := by field_simp
  nlinarith

lemma tendsto_binom {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    Tendsto (fun N : ℕ => binom N (exp (-l / N)) k) atTop (𝓝 (pois l k)) := by
  have := tendsto_choose_mul_pow_of_tendsto_mul_atTop k (tendsto_nq hl)
  simpa [binom, pois] using this

lemma binom_le {l : ℝ} (hl : 0 ≤ l) (N k : ℕ) :
    binom N (exp (-l / N)) k ≤ l ^ k / k.factorial := by
  have hr : exp (-l / N) ≤ 1 := rb_le (lam := fun _ : Unit => l) (fun _ => hl) N ()
  have hq : 0 ≤ 1 - exp (-l / N) := by linarith
  have hnq : N * (1 - exp (-l / N)) ≤ l := nq_le (lam := fun _ : Unit => l) (fun _ => hl) N ()
  unfold binom
  calc _ ≤ N.choose k * (1 - exp (-l / N)) ^ k * 1 := by
        gcongr; exact pow_le_one₀ (exp_pos _).le hr
    _ ≤ (N : ℝ) ^ k / k.factorial * (1 - exp (-l / N)) ^ k := by
        rw [mul_one]; gcongr; exact Nat.choose_le_pow_div k N
    _ = (N * (1 - exp (-l / N))) ^ k / k.factorial := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

section Pois
variable {V E : Type*} [Fintype E] {G : Multigraph V E} {S A : Set V}

lemma summable_prod (b : E → ℕ → ℝ) (hb : ∀ e k, 0 ≤ b e k) (hs : ∀ e, Summable (b e)) :
    Summable fun x : E → ℕ => ∏ e, b e (x e) := by
  refine summable_of_sum_le (c := ∏ e, ∑' k, b e k) (fun x => prod_nonneg fun e _ => hb e _)
    fun u => ?_
  rw [prod_congr rfl fun e _ => (rfl : ∑' k, b e k = _)]
  calc ∑ x ∈ u, ∏ e, b e (x e)
      ≤ ∑ x ∈ Fintype.piFinset fun e => u.image fun x => x e, ∏ e, b e (x e) :=
        sum_le_sum_of_subset_of_nonneg
          (fun x hx => Fintype.mem_piFinset.2 fun e => mem_image_of_mem _ hx)
          fun x _ _ => prod_nonneg fun e _ => hb e _
    _ = ∏ e, ∑ k ∈ u.image fun x => x e, b e k := (prod_univ_sum _ _).symm
    _ ≤ _ := prod_le_prod₀ (fun e _ => sum_nonneg fun k _ => hb e k)
        fun e _ => (hs e).sum_le_tsum _ fun k _ => hb e k

lemma bex_tsum (lam : E → ℝ) (N : ℕ) (f : (E → ℕ) → ℝ) :
    bex lam N f = ∑' x : E → ℕ, (∏ e, binom N (rb lam N e) (x e)) * f x := by
  refine (tsum_eq_sum fun x hx => ?_).symm
  simp only [Fintype.mem_piFinset, mem_range, not_forall, not_lt] at hx
  obtain ⟨e, he⟩ := hx
  rw [prod_eq_zero (mem_univ e) (by simp [binom, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le he)]),
    zero_mul]

lemma pois_real {lam : E → ℝ} (hl : ∀ e, 0 ≤ lam e) (x : E → ℕ) :
    (poissonWeights lam).real {x} = ∏ e, pois (lam e) (x e) := by
  unfold poissonWeights
  rw [pi_real]
  exact prod_congr rfl fun e _ => by
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (hl e)]; rfl

lemma pow_le_prod {z : ℝ} (hz : 0 < z) (x : E → ℕ) :
    z ^ dist (gstep G x) S A ≤ ∏ e, max 1 z ^ x e := by
  rw [prod_pow_eq_pow_sum]
  exact (pow_le_pow_left₀ hz.le (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (dist_le_sum x))

lemma int_pois {lam : E → ℝ} {z : ℝ} (hz : 0 < z) :
    Integrable (fun x => z ^ dist (gstep G x) S A) (poissonWeights lam) := by
  have : Integrable (fun x : E → ℕ => ∏ e, max 1 z ^ x e) (poissonWeights lam) := by
    refine Integrable.fintype_prod (f := fun _ k => max 1 z ^ k) fun e => ?_
    rw [integrable_poissonMeasure_iff]
    refine ((summable_pow_div_factorial ((lam e).toNNReal * max 1 z)).mul_left
      (exp (-(lam e).toNNReal))).congr fun k => ?_
    rw [Real.norm_of_nonneg (by positivity), mul_pow]; ring
  refine this.mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_prod hz x

lemma tendsto_bex {lam : E → ℝ} (hl : ∀ e, 0 ≤ lam e) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun N => bex lam N fun x => z ^ dist (gstep G x) S A) atTop
      (𝓝 (∫ x, z ^ dist (gstep G x) S A ∂poissonWeights lam)) := by
  simp_rw [bex_tsum]
  rw [integral_countable (int_pois hz)]
  simp only [pois_real hl, smul_eq_mul]
  refine tendsto_tsum_of_dominated_convergence
    (summable_prod (fun e k => (lam e * max 1 z) ^ k / k.factorial)
      (fun e k => by have := hl e; positivity) fun e => summable_pow_div_factorial _)
    (fun x => (tendsto_finsetProd _ fun e _ => tendsto_binom (hl e) (x e)).mul_const _)
    (Eventually.of_forall fun N x => ?_)
  have hnn : 0 ≤ ∏ e, binom N (rb lam N e) (x e) :=
    prod_nonneg fun e _ => binom_nonneg N (rb_pos _ _ _).le (rb_le hl _ _) _
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (∏ e, lam e ^ x e / (x e).factorial) * ∏ e, max 1 z ^ x e :=
        mul_le_mul (prod_le_prod₀ (fun e _ => binom_nonneg N (rb_pos _ _ _).le (rb_le hl _ _) _)
          fun e _ => binom_le (hl e) N _) (pow_le_prod hz x) (by positivity)
          (prod_nonneg fun e _ => by have := hl e; positivity)
    _ = _ := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun e _ => by rw [mul_pow]; ring

lemma g_pois {lam : E → ℝ} (hl : ∀ e, 0 ≤ lam e) :
    (poissonWeights lam).real {x | dist (gstep G x) S A = 0} = g0 G S A lam := by
  rw [← (int_ind _ (measurable_of_countable fun x => dist (gstep G x) S A) fun n => n = 0).2]
  have : ∀ x : E → ℕ, ind (dist (gstep G x) S A = 0) =
      ∑ ω : E → Bool, ind (T G A ω S = 0) * ∏ e, ind (thr x e = ω e) := by
    intro x
    simp only [prod_ind]
    simp [ind, dist_zero_iff]
  simp_rw [this]
  have hi : ∀ ω : E → Bool, Integrable (fun x : E → ℕ => ∏ e, ind (thr x e = ω e))
      (poissonWeights lam) := fun ω =>
    Integrable.fintype_prod (f := fun e k => ind (decide (k = 0) = ω e)) fun e =>
      Integrable.of_bound (C := 1) (measurable_of_countable _).aestronglyMeasurable
        (Eventually.of_forall fun k => by
          rw [Real.norm_of_nonneg (ind_nonneg _)]; exact ind_le_one _)
  rw [integral_finsetSum _ fun ω _ => (hi ω).const_mul _, g0, ex_eq_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [integral_const_mul, mul_comm]
  congr 1
  refine (integral_fintype_prod_eq_prod (μ := fun e => poissonMeasure (lam e).toNNReal)
    fun e k => ind (decide (k = 0) = ω e)).trans (prod_congr rfl fun e _ => ?_)
  have h0 : (poissonMeasure (lam e).toNNReal).real {k | k = 0} = exp (-lam e) := by
    rw [Set.ofPred_eq_eq_singleton, poissonMeasure_real_singleton, Real.coe_toNNReal _ (hl e)]
    simp
  cases ω e
  · have : (fun k : ℕ => ind (decide (k = 0) = false)) = fun k => 1 - ind (k = 0) := by
      ext k; by_cases h : k = 0 <;> simp [ind, h]
    obtain ⟨h1, h2⟩ := int_ind (poissonMeasure (lam e).toNNReal) measurable_id fun n => n = 0
    simp only [id] at h1 h2
    rw [this, integral_sub (integrable_const _) h1, h2, h0]; simp
  · simpa using ((int_ind (poissonMeasure (lam e).toNNReal) measurable_id fun n => n = 0).2).trans h0

lemma pois_graph {lam : E → ℝ} (hl : ∀ e, 0 ≤ lam e) :
    GraphBounds (poissonWeights lam) fun w => passageTime G w S A := by
  simp only [passageTime_eq]
  refine bounds_of_gen (measurable_of_countable _) fun hg => ?_
  rw [g_pois hl] at hg ⊢
  by_cases h : Conn G A S
  · refine ⟨fun z hz hz1 => ⟨int_pois hz, ?_⟩, fun z hz1 => ⟨int_pois (by linarith), ?_⟩⟩
    · have := lim_bound hl h hg hz (Or.inl ((tendsto_bex hl hz).const_mul _))
      rw [sgn_lt hz1] at this; linarith
    · have hz : 0 < z := by linarith
      have := lim_bound hl h hg hz (Or.inl ((tendsto_bex hl hz).const_mul _))
      rwa [sgn_gt hz1, one_mul, one_mul] at this
  · simp only [g0, T, dist_of_not_conn h, ind, ite_true, ex_const]
    exact genB_zero _

end Pois

lemma finite_graph.{u, v} :
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] (G : Multigraph V E) (S A : Set V),
    (∀ p : E → ℝ, (∀ e, 0 < p e ∧ p e ≤ 1) →
      GraphBounds (bernoulliWeights p) (fun w => passageTime G w S A)) ∧
    (∀ lam : E → ℝ, (∀ e, 0 ≤ lam e) →
      GraphBounds (poissonWeights lam) (fun w => passageTime G w S A)) :=
  fun _ _ _ _ _ _ _ => ⟨fun _ => bern_graph, fun _ => pois_graph⟩

/-! ### Sanity checks -/

lemma T_par {m : ℕ} (hm : 0 < m) (ω : Fin m → Bool) :
    T (parallelEdges m) {true} ω {false} = if ∃ e, ω e = true then 0 else 1 := by
  have hc : Conn (parallelEdges m) {true} {false} :=
    ⟨0, false, rfl, true, rfl, 0, le_rfl, Path.single ⟨⟨0, hm⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact Nat.le_zero.1 (dist_le (S := {false}) (A := {true}) rfl rfl
      (Path.single (w := 0) ⟨e, Or.inl ⟨rfl, rfl⟩, by simp [bw, he]⟩))
  · have hall : bw ω = fun _ => 1 := funext fun e => by
      have : ω e = false := by simpa using fun h' => h ⟨e, h'⟩
      simp [bw, this]
    refine le_antisymm (dist_le (S := {false}) (A := {true}) rfl rfl
      (Path.single (w := 1) ⟨⟨0, hm⟩, Or.inl ⟨rfl, rfl⟩, by simp [hall]⟩)) ?_
    rw [Nat.one_le_iff_ne_zero, Ne, T_zero_iff hc]
    rintro ⟨y, ⟨x, hx, hr⟩, hy⟩
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    rcases hr.cases_head with h' | ⟨_, ⟨e, _, he, _⟩, _⟩
    · simp at h'
    · exact h ⟨e, he⟩

lemma half_bias (m : ℕ) : Bias fun _ : Fin m => (1 / 2 : ℝ) := fun _ => by norm_num

lemma sanity :
  let P1 := bernoulliWeights (fun _ : Fin 1 => (1 / 2 : ℝ))
  let T1 := fun w => passageTime (parallelEdges 1) w {false} {true}
  let P2 := bernoulliWeights (fun _ : Fin 2 => (1 / 2 : ℝ))
  let T2 := fun w => passageTime (parallelEdges 2) w {false} {true}
  (∫ w, (T1 w : ℝ) ∂P1) = 1 / 2 ∧ P1.real {w | T1 w = 0} = 1 / 2 ∧
  (∫ w, (T2 w : ℝ) ∂P2) = 1 / 4 ∧ P2.real {w | T2 w = 0} = 3 / 4 := by
  simp only [passageTime_eq, real_bern (half_bias _), (int_bern (half_bias _) _).2]
  change ex _ (fun ω => (T _ _ ω _ : ℝ)) = _ ∧ ex _ (fun ω => ind (T _ _ ω _ = 0)) = _ ∧
    ex _ (fun ω => (T _ _ ω _ : ℝ)) = _ ∧ ex _ (fun ω => ind (T _ _ ω _ = 0)) = _
  simp only [T_par one_pos, T_par two_pos, ex_eq_sum]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp,
    ← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, ← (piFinTwoEquiv fun _ => Bool).symm.sum_comp]
  simp [wt, ind, Fintype.sum_prod_type, Fin.exists_fin_two, piFinTwoEquiv]
  norm_num

end
end CriticalFPP.Proof

