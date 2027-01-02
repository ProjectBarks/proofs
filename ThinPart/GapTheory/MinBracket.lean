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

public import ThinPart.GapTheory.Rigidity
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

set_option linter.all false

/-!
# Self-adjoint coordinates on a real semisimple Lie algebra

Minimizing the squared norm of the structure constants over the orbit of a semisimple bracket
under changes of basis of determinant `±1` gives coordinates in which the transpose of every
inner derivation is an inner derivation (after Mostow, Kempf–Ness and Lauret).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom Filter Topology
open NormedSpace (exp)

variable {n : ℕ}

/-! ### Closedness -/

theorem continuous_br' (x y : Vec n ℝ) : Continuous fun c : Bracket n ℝ => br c x y := by
  unfold br; fun_prop

theorem continuous_br₂ {f g : Bracket n ℝ → Vec n ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun c : Bracket n ℝ => br c (f c) (g c) := by
  unfold br; fun_prop

theorem isClosed_isLie : IsClosed {c : Bracket n ℝ | IsLie c} := by
  simp only [IsLie, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun x => isClosed_eq (continuous_br' x x) continuous_const).inter
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_eq (continuous_br₂ continuous_const (continuous_br' y z))
        ((continuous_br₂ (continuous_br' x y) continuous_const).add
          (continuous_br₂ continuous_const (continuous_br' x z))))

theorem continuous_det_killingMat : Continuous fun c : Bracket n ℝ => (killingMat c).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  change Continuous fun c : Bracket n ℝ => (ad c (eb i) * ad c (eb j)).trace
  have : ∀ x : Vec n ℝ, Continuous fun c : Bracket n ℝ => ad c x := fun x =>
    continuous_matrix fun l k => by
      change Continuous fun c : Bracket n ℝ => ∑ i, x i * c i k l
      fun_prop
  exact ((this _).matrix_mul (this _)).matrix_trace

theorem continuous_bdot_self : Continuous fun c : Bracket n ℝ => bdot c c := by
  unfold bdot; fun_prop

theorem abs_le_bdot (c : Bracket n ℝ) (i j l : Fin n) : |c i j l| ≤ 1 + bdot c c := by
  have h : c i j l * c i j l ≤ bdot c c := by
    refine (single_le_sum (f := fun l => c i j l * c i j l) (fun _ _ => mul_self_nonneg _)
      (mem_univ l)).trans ?_
    refine (single_le_sum (f := fun j => ∑ l, c i j l * c i j l)
      (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ j)).trans ?_
    exact single_le_sum (f := fun i => ∑ j, ∑ l, c i j l * c i j l)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ i)
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (c i j l - 1), sq_nonneg (c i j l + 1)]

theorem exists_min_bdot {S : Set (Bracket n ℝ)} (hS : IsClosed S) {c : Bracket n ℝ}
    (hc : c ∈ S) : ∃ d ∈ S, ∀ e ∈ S, bdot d d ≤ bdot e e := by
  set T := S ∩ {e | bdot e e ≤ bdot c c}
  have hT : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded
      (hS.inter (isClosed_le continuous_bdot_self continuous_const)) ?_
    have h0 : 0 ≤ 1 + bdot c c := by linarith [bdot_self_nonneg c]
    refine (Metric.isBounded_closedBall (x := (0 : Bracket n ℝ)) (r := 1 + bdot c c)).subset
      fun e he => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h0]
    intro i; rw [pi_norm_le_iff_of_nonneg h0]
    intro j; rw [pi_norm_le_iff_of_nonneg h0]
    intro l
    have h1 : bdot e e ≤ bdot c c := he.2
    rw [Real.norm_eq_abs]; linarith [abs_le_bdot e i j l]
  obtain ⟨d, hd, hmin⟩ := hT.exists_isMinOn ⟨c, hc, le_refl (bdot c c)⟩
    continuous_bdot_self.continuousOn
  refine ⟨d, hd.1, fun e he => ?_⟩
  by_cases h : bdot e e ≤ bdot c c
  · exact hmin ⟨he, h⟩
  · exact le_trans hd.2 (le_of_not_ge h)

/-! ### The orbit -/

/-- Brackets isomorphic to `c` with the same Killing determinant. -/
def borb (c : Bracket n ℝ) : Set (Bracket n ℝ) :=
  {d | (∃ g : Mat n ℝ, IsUnit g.det ∧ IsHom c d g) ∧ (killingMat d).det = (killingMat c).det}

theorem self_mem_borb (c : Bracket n ℝ) : c ∈ borb c :=
  ⟨⟨1, by simp, preserves_one⟩, rfl⟩

theorem isClosed_borb {c : Bracket n ℝ} (hc : IsSemisimple c) : IsClosed (borb c) := by
  refine isClosed_of_closure_subset fun d hd => ?_
  have hX : IsClosed {e : Bracket n ℝ | IsLie e ∧ (killingMat e).det = (killingMat c).det} :=
    isClosed_isLie.inter (isClosed_eq continuous_det_killingMat continuous_const)
  have hdX : IsLie d ∧ (killingMat d).det = (killingMat c).det := by
    refine closure_minimal ?_ hX hd
    rintro e ⟨⟨g, hg, H⟩, he⟩
    exact ⟨H.isLie (mul_nonsing_inv _ hg) (isLie_of hc), he⟩
  have hds : IsSemisimple d := ⟨hdX.1.1, hdX.1.2, hdX.2 ▸ hc.nondeg⟩
  obtain ⟨e, ⟨⟨g, hg, H⟩, he⟩, hiso⟩ :=
    ((mem_closure_iff_frequently.1 hd).and_eventually (eventually_iso hds)).exists
  obtain ⟨k, hk, K⟩ := hiso (H.isLie (mul_nonsing_inv _ hg) (isLie_of hc))
  exact ⟨⟨k * g, by rw [det_mul]; exact hk.mul hg, K.comp H⟩, hdX.2⟩

/-! ### First variation -/

/-- Derivative of a curve of brackets at `0`, entrywise. -/
def BDer (f : ℝ → Bracket n ℝ) (f' : Bracket n ℝ) : Prop :=
  ∀ i j l, HasDerivAt (fun t => f t i j l) (f' i j l) 0

theorem hasDerivAt_sum_mul {u v : Fin n → ℝ → ℝ} {u' v' : Fin n → ℝ}
    (hu : ∀ m, HasDerivAt (u m) (u' m) 0) (hv : ∀ m, HasDerivAt (v m) (v' m) 0) :
    HasDerivAt (fun t => ∑ m, u m t * v m t) (∑ m, u' m * v m 0 + ∑ m, u m 0 * v' m) 0 := by
  rw [← sum_add_distrib]
  exact HasDerivAt.fun_sum fun m _ => (hu m).mul (hv m)

theorem BDer.exp_sOut (A : Mat n ℝ) {f : ℝ → Bracket n ℝ} {f' : Bracket n ℝ} (hf : BDer f f') :
    BDer (fun t => sOut (exp (t • A)) (f t)) (sOut A (f 0) + sOut 1 f') := fun i j l => by
  have := hasDerivAt_sum_mul (u := fun m t => exp (t • A) l m) (v := fun m t => f t i j m)
    (fun m => hasDerivAt_exp_smul_apply A l m) (fun m => hf i j m)
  simp only [zero_smul, NormedSpace.exp_zero] at this
  exact this

theorem BDer.exp_sIn1 (A : Mat n ℝ) {f : ℝ → Bracket n ℝ} {f' : Bracket n ℝ} (hf : BDer f f') :
    BDer (fun t => sIn1 (exp (t • A)) (f t)) (sIn1 A (f 0) + sIn1 1 f') := fun i j l => by
  have := hasDerivAt_sum_mul (u := fun m t => exp (t • A) m i) (v := fun m t => f t m j l)
    (fun m => hasDerivAt_exp_smul_apply A m i) (fun m => hf m j l)
  simp only [zero_smul, NormedSpace.exp_zero] at this
  exact this

theorem BDer.exp_sIn2 (A : Mat n ℝ) {f : ℝ → Bracket n ℝ} {f' : Bracket n ℝ} (hf : BDer f f') :
    BDer (fun t => sIn2 (exp (t • A)) (f t)) (sIn2 A (f 0) + sIn2 1 f') := fun i j l => by
  have := hasDerivAt_sum_mul (u := fun m t => exp (t • A) m j) (v := fun m t => f t i m l)
    (fun m => hasDerivAt_exp_smul_apply A m j) (fun m => hf i m l)
  simp only [zero_smul, NormedSpace.exp_zero] at this
  exact this

theorem bder_curve (A : Mat n ℝ) (d : Bracket n ℝ) :
    BDer (fun t => chg (exp (t • A)) (exp (t • -A)) d) (bact A d) := by
  have h0 : BDer (fun _ => d) 0 := fun i j l => hasDerivAt_const _ _
  have := ((h0.exp_sIn2 (-A)).exp_sIn1 (-A)).exp_sOut A
  have e : sOut A (sIn1 (exp ((0 : ℝ) • -A)) (sIn2 (exp ((0 : ℝ) • -A)) d)) +
      sOut 1 (sIn1 (-A) (sIn2 (exp ((0 : ℝ) • -A)) d) + sIn1 1 (sIn2 (-A) d + sIn2 1 0)) =
      bact A d := by
    simp only [zero_smul, NormedSpace.exp_zero, sOut_one, sIn1_one, sIn2_one, map_zero,
      add_zero, map_neg, LinearMap.neg_apply, bact_apply]
    abel
  simp only [chg_eq]
  rwa [e] at this

theorem BDer.bdot_self {f : ℝ → Bracket n ℝ} {f' : Bracket n ℝ} (hf : BDer f f') :
    HasDerivAt (fun t => bdot (f t) (f t)) (2 * bdot f' (f 0)) 0 := by
  have e : 2 * bdot f' (f 0) = ∑ i, ∑ j, ∑ l, (f' i j l * f 0 i j l + f 0 i j l * f' i j l) := by
    simp only [bdot, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun l _ => (hf i j l).mul (hf i j l)

theorem chg_curve_mem_borb {c d : Bracket n ℝ} (hd : d ∈ borb c) (X Y : Mat n ℝ) (t : ℝ) :
    chg (exp (t • brk X Y)) (exp (t • -brk X Y)) d ∈ borb c := by
  obtain ⟨⟨g, hg, H⟩, hdet⟩ := hd
  have htr : (t • brk X Y).trace = 0 := by
    rw [trace_smul, brk, trace_sub, trace_mul_comm, sub_self, smul_zero]
  have h1 : (exp (t • brk X Y)).det = 1 := by
    rw [det_exp, htr, ← Real.exp_eq_exp_ℝ, Real.exp_zero]
  rw [smul_neg]
  have K := isHom_chg (mexp_neg_add (t • brk X Y)) d
  refine ⟨⟨_, by rw [det_mul, h1, one_mul]; exact hg, K.comp H⟩, ?_⟩
  rw [← hdet, ← K.det_killingMat (mexp_add_neg _) (mexp_neg_add _), h1]; simp

/-- **Self-adjoint coordinates.**  Every real semisimple bracket is isomorphic to one in which
the transpose of every inner derivation is an inner derivation. -/
theorem exists_selfAdj_coords {c : Bracket n ℝ} (hc : IsSemisimple c) :
    ∃ (d : Bracket n ℝ) (g : Mat n ℝ), IsUnit g.det ∧ IsHom c d g ∧
      ∀ x, ∃ y, (ad d x)ᵀ = ad d y := by
  obtain ⟨d, hd, hmin⟩ := exists_min_bdot (isClosed_borb hc) (self_mem_borb c)
  obtain ⟨g, hg, H⟩ := hd.1
  have hds := H.isSemisimple (mul_nonsing_inv _ hg) hc
  refine ⟨d, g, hg, H, fun x => (isDer_transpose (fun X Y => ?_) (isDer_ad hds x)).exists_ad hds⟩
  have hder := (bder_curve (brk X Y) d).bdot_self
  have h0 : chg (exp ((0 : ℝ) • brk X Y)) (exp ((0 : ℝ) • -brk X Y)) d = d := by
    simp [chg_eq, sOut_one, sIn1_one, sIn2_one]
  have hlm : IsLocalMin (fun t : ℝ => bdot (chg (exp (t • brk X Y)) (exp (t • -brk X Y)) d)
      (chg (exp (t • brk X Y)) (exp (t • -brk X Y)) d)) 0 :=
    Eventually.of_forall fun t => by
      simp only [h0]; exact hmin _ (chg_curve_mem_borb hd X Y t)
  have := hlm.hasDerivAt_eq_zero hder
  rw [h0] at this
  linarith

end GapTheory
