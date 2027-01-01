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

public import CriticalFPP.Main

/-!
# Sanity checks

Checks that the definitions mean what they should, and that the lattice theorem gives the upper
half of Question 19 of arXiv:1511.03262v2 and the earlier theorem of Chayes. Nothing here is a
compared theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace CriticalFPP.Sanity

/-- The three laws are probability measures. -/
example (d : ℕ) (p : ℝ) : IsProbabilityMeasure (perc d p) := by
  unfold perc; infer_instance
example {E : Type} [Fintype E] (p : E → ℝ) : IsProbabilityMeasure (bernoulliWeights p) := by
  unfold bernoulliWeights; infer_instance
example {E : Type} [Fintype E] (l : E → ℝ) : IsProbabilityMeasure (poissonWeights l) := by
  unfold poissonWeights; infer_instance

/-- An edge is open (`true`, weight 0) with probability `p`. -/
theorem open_prob (d : ℕ) (e : Edge d) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (perc d p).real {ω | ω e = true} = p := by
  have hm : (perc d p).map (fun ω => ω e) =
      bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p) :=
    Measure.infinitePi_map_eval _ e
  have : (perc d p).real {ω | ω e = true} = ((perc d p).map (fun ω => ω e)).real {true} := by
    rw [map_measureReal_apply (measurable_pi_apply e) (measurableSet_singleton true)]; rfl
  rw [this, hm, bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
    rfl (by simp)]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩)

/-- Edges are unordered pairs. -/
example {d : ℕ} {x y : Site d} (h : Adj x y) (h' : Adj y x) :
    (⟨s(x, y), x, y, rfl, h⟩ : Edge d) = ⟨s(y, x), y, x, rfl, h'⟩ := Subtype.ext Sym2.eq_swap

/-- `box d n` is the box `[-n, n]^d`. -/
theorem mem_box {d n : ℕ} (x : Site d) : x ∈ box d n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  change (Finset.univ.sup fun i => (x i).natAbs) ≤ n ↔ _
  rw [Finset.sup_le_iff]
  exact ⟨fun h i => by have := h i (Finset.mem_univ i); omega,
    fun h i _ => by have := h i; omega⟩

/-- `boundary d n` is `box d n` minus `box d (n - 1)`. -/
theorem mem_boundary {d n : ℕ} (hn : 1 ≤ n) (x : Site d) :
    x ∈ boundary d n ↔ x ∈ box d n ∧ x ∉ box d (n - 1) := by
  change supNorm x = n ↔ supNorm x ≤ n ∧ ¬ supNorm x ≤ n - 1
  omega

/-- One step changes the sup norm by at most one. -/
theorem supNorm_step {d : ℕ} {x y : Site d} (h : Adj x y) : supNorm y ≤ supNorm x + 1 := by
  refine Finset.sup_le fun i _ => ?_
  have h1 : (x i - y i).natAbs ≤ 1 :=
    (Finset.single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans h.le
  have h2 : (x i).natAbs ≤ supNorm x :=
    Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
  omega

theorem closed_ge {d : ℕ} {x y : Site d} {c : ℕ} (h : LatticeWalk (fun _ => false) x y c) :
    supNorm y ≤ supNorm x + c := by
  induction h with
  | nil x => simp
  | cons ha _ ih => have := supNorm_step ha; simp; omega

def ax (n : ℕ) : Site 3 := fun i => if i = 0 then n else 0

theorem ax_adj (n : ℕ) : Adj (ax n) (ax (n + 1)) := by
  simp [Adj, ax, Fin.sum_univ_three]

theorem ax_norm (n : ℕ) : supNorm (ax n) = n := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · unfold ax; split_ifs <;> simp
  · have h : (ax n 0).natAbs ≤ supNorm (ax n) :=
      Finset.le_sup (f := fun i => (ax n i).natAbs) (Finset.mem_univ 0)
    simpa [ax] using h

theorem ax_walk (m n : ℕ) : LatticeWalk (fun _ => false) (ax m) (ax (m + n)) n := by
  induction n generalizing m with
  | zero => exact LatticeWalk.nil _
  | succ n ih =>
    have := LatticeWalk.cons (ω := fun _ => false) (ax_adj m) (ih (m + 1))
    rw [show m + 1 + n = m + (n + 1) by omega] at this
    simpa [add_comm] using this

/-- With all edges closed, `T_n = n` on `ℤ^3`. -/
theorem closed_boxTime (n : ℕ) : boxTime (d := 3) n (fun _ => false) = n := by
  have h0 : ax 0 = 0 := by funext i; simp [ax]
  have hmem : n ∈ {c | ∃ y ∈ boundary 3 n, LatticeWalk (fun _ => false) 0 y c} :=
    ⟨ax n, ax_norm n, by simpa [h0] using ax_walk 0 n⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨y, hy, hw⟩ := Nat.sInf_mem ⟨n, hmem⟩
  have := closed_ge hw
  have hz : supNorm (0 : Site 3) = 0 := by rw [← h0]; exact ax_norm 0
  change supNorm y = n at hy
  change n ≤ sInf _
  omega

/-- The upper half of Question 19 of arXiv:1511.03262v2 follows: on `ℤ^3`, `E T_n ≤ K log n`. -/
theorem upper_half :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      Integrable (fun ω => (boxTime (d := 3) n ω : ℝ)) (perc 3 (pc 3)) ∧
      ∫ ω, (boxTime (d := 3) n ω : ℝ) ∂(perc 3 (pc 3)) ≤ K * Real.log n := by
  obtain ⟨_, _, C, _, ha, _⟩ := Proof.lattice 3 (by norm_num)
  refine ⟨1 + 2 * |C|, by positivity, fun n hn => ?_⟩
  obtain ⟨_, hi, h1, h2⟩ := ha n hn
  refine ⟨hi, ?_⟩
  have hl : (1 / 2 : ℝ) ≤ Real.log n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.log_two_gt_d9, Real.log_le_log two_pos this]
  have := mul_le_mul_of_nonneg_left hl (abs_nonneg C)
  have := le_abs_self C
  push_cast at h2
  nlinarith

/-- On `ℤ^3`, almost surely `T_n ≤ (1 + ε) log n` for all large `n`. -/
theorem ae_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂(perc 3 (pc 3)), ∀ᶠ n : ℕ in atTop, (boxTime n ω : ℝ) ≤ (1 + ε) * Real.log n := by
  obtain ⟨_, _, C, _, _, _, ⟨_, _, hl, hc⟩, _⟩ := Proof.lattice 3 (by norm_num)
  exact hc 1 (by norm_num at hl; exact hl) ε hε

/-- Chayes's theorem (Theorem 3.42 of arXiv:1511.03262v2) follows from clause (e). -/
theorem chayes {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂(perc d (pc d)),
      Tendsto (fun n : ℕ => (siteTime (fun i : Fin d => if i.val = 0 then (n : ℤ) else 0) ω : ℝ)
        / (n : ℝ) ^ ε) atTop (nhds 0) := by
  obtain ⟨_, _, C, C', _, _, _, _, he⟩ := Proof.lattice d (by omega)
  filter_upwards [he] with ω hω
  set x : ℕ → Site d := fun n i => if i.val = 0 then (n : ℤ) else 0 with hx
  have hinj : Function.Injective x := fun a b h => by
    have := congrFun h ⟨0, by omega⟩
    simpa [hx] using this
  have hnorm : ∀ n, supNorm (x n) = n := fun n => by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · simp only [hx]; split_ifs <;> simp
    · have h : (x n ⟨0, by omega⟩).natAbs ≤ supNorm (x n) :=
        Finset.le_sup (f := fun i => (x n i).natAbs) (Finset.mem_univ _)
      simpa [hx] using h
  have hev : ∀ᶠ n : ℕ in atTop, (siteTime (x n) ω : ℝ) ≤ C' * Real.log n := by
    have := (hω.preimage hinj.injOn).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at this
    filter_upwards [this] with n hn
    simpa [hnorm] using hn
  have hlim : Tendsto (fun n : ℕ => C' * (Real.log n / (n : ℝ) ^ ε)) atTop (nhds 0) := by
    simpa using ((isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul C'
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [hev] with n hn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn (by positivity)

/-- If no walk joins the two sets, `passageTime` is `0` for every weighting. -/
theorem passageTime_of_no_walk (w : Fin 0 → ℕ) : passageTime (parallelEdges 0) w {false} {true} = 0 := by
  have h : {c | ∃ x ∈ ({false} : Set Bool), ∃ y ∈ ({true} : Set Bool),
      (parallelEdges 0).Walk w x y c} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro c ⟨_, rfl, _, rfl, hw⟩
    cases hw with
    | @cons e _ _ _ _ hs _ => exact e.elim0
  unfold passageTime
  rw [h, Nat.sInf_empty]

/-- **Two examples.** With each edge open with probability `1/2`, a single edge has
`E T = 1/2` and `P(T = 0) = 1/2`, and two parallel edges have `E T = 1/4` and `P(T = 0) = 3/4`. -/
theorem parallel_edges_examples :
  let P1 := bernoulliWeights (fun _ : Fin 1 => (1 / 2 : ℝ))
  let T1 := fun w => passageTime (parallelEdges 1) w {false} {true}
  let P2 := bernoulliWeights (fun _ : Fin 2 => (1 / 2 : ℝ))
  let T2 := fun w => passageTime (parallelEdges 2) w {false} {true}
  (∫ w, (T1 w : ℝ) ∂P1) = 1 / 2 ∧ P1.real {w | T1 w = 0} = 1 / 2 ∧
  (∫ w, (T2 w : ℝ) ∂P2) = 1 / 4 ∧ P2.real {w | T2 w = 0} = 3 / 4 := Proof.sanity

end CriticalFPP.Sanity
