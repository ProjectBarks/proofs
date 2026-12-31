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

public import Fried.Algebra

/-! Combinations of vectors compatible with complex conjugation, integral combinations of
generators, and Vandermonde interpolation. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.all false

namespace Fried.Core.Build

open Finset Filter Topology
open scoped Classical

/-! ### Stable solvability of linear systems -/

section Lin
variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def comb (g : I → J → ℂ) (c : I → ℂ) : J → ℂ := ∑ i, c i • g i

noncomputable def rcomb (g : I → J → ℂ) (c : I → ℝ) : J → ℂ := ∑ i, (c i : ℂ) • g i

lemma comb_add (g : I → J → ℂ) (c d : I → ℂ) : comb g (c + d) = comb g c + comb g d := by
  simp [comb, add_smul, sum_add_distrib]

lemma comb_sub_left (g h : I → J → ℂ) (c : I → ℂ) : comb g c - comb h c = comb (g - h) c := by
  simp [comb, smul_sub, sum_sub_distrib]

lemma rcomb_add (g : I → J → ℂ) (c d : I → ℝ) : rcomb g (c + d) = rcomb g c + rcomb g d := by
  simp [rcomb, add_smul, sum_add_distrib]

lemma rcomb_sub (g : I → J → ℂ) (c d : I → ℝ) : rcomb g (c - d) = rcomb g c - rcomb g d := by
  simp [rcomb, sub_smul, sum_sub_distrib]

lemma rcomb_smul (g : I → J → ℂ) (a : ℝ) (c : I → ℝ) : rcomb g (a • c) = (a : ℂ) • rcomb g c := by
  simp [rcomb, smul_sum, mul_smul]

lemma rcomb_sub_left (g h : I → J → ℂ) (c : I → ℝ) : rcomb g c - rcomb h c = rcomb (g - h) c := by
  simp [rcomb, smul_sub, sum_sub_distrib]

lemma norm_comb_le (g : I → J → ℂ) (c : I → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ i, ‖c i‖ ≤ a) (hg : ∀ i, ‖g i‖ ≤ b) : ‖comb g c‖ ≤ Fintype.card I * (a * b) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖c i • g i‖ ≤ ∑ _i : I, a * b := sum_le_sum fun i _ => by
        rw [norm_smul]; exact mul_le_mul (hc i) (hg i) (norm_nonneg _) ha
    _ = _ := by simp

lemma norm_rcomb_le (g : I → J → ℂ) (c : I → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ i, |c i| ≤ a) (hg : ∀ i, ‖g i‖ ≤ b) : ‖rcomb g c‖ ≤ Fintype.card I * (a * b) :=
  norm_comb_le g (fun i => c i) ha hb (fun i => by simpa using hc i) hg

/-- Symmetrization with respect to an involution. -/
noncomputable def symm (σ : J → J) (w : J → ℂ) : J → ℂ := fun j => (w j + starRingEnd ℂ (w (σ j))) / 2

def Sym (σ : J → J) (w : J → ℂ) : Prop := ∀ j, w (σ j) = starRingEnd ℂ (w j)

lemma symm_of_sym {σ : J → J} {w : J → ℂ} (h : Sym σ w) : symm σ w = w := by
  ext1 j; simp [symm, h j]

lemma rcomb_re {σ : J → J} (g : I → J → ℂ) (hg : ∀ i, Sym σ (g i)) (c : I → ℂ) :
    rcomb g (fun i => (c i).re) = symm σ (comb g c) := by
  ext1 j
  simp only [rcomb, comb, symm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [hg i j, Complex.conj_conj, ← add_mul, Complex.add_conj]
  push_cast; ring

lemma Sym.rcomb {σ : J → J} (g : I → J → ℂ) (hg : ∀ i, Sym σ (g i)) (c : I → ℝ) :
    Sym σ (rcomb g c) := by
  intro j; simp [Fried.Core.Build.rcomb, hg _ j]

lemma Sym.sub {σ : J → J} {w w' : J → ℂ} (h : Sym σ w) (h' : Sym σ w') : Sym σ (w - w') := by
  intro j; simp [h j, h' j]

lemma Sym.smul {σ : J → J} {w : J → ℂ} (h : Sym σ w) (a : ℝ) : Sym σ ((a : ℂ) • w) := by
  intro j; simp [h j]

noncomputable def combL (g : I → J → ℂ) : (I → ℂ) →ₗ[ℂ] (J → ℂ) := Fintype.linearCombination ℂ g

lemma combL_apply (g : I → J → ℂ) (c : I → ℂ) : combL g c = comb g c := rfl

/-- A surjective system stays solvable with bounded solutions under small perturbations. -/
lemma stable (σ : J → J) (g0 : I → J → ℂ) (hs : ∀ w, ∃ c, comb g0 c = w) :
    ∃ κ > 0, ∃ ε > 0, ∀ g : I → J → ℂ, (∀ i, ‖g i - g0 i‖ ≤ ε) → (∀ i, Sym σ (g i)) →
      ∀ w, Sym σ w → ∃ c : I → ℝ, rcomb g c = w ∧ ‖c‖ ≤ κ * ‖w‖ := by
  obtain ⟨R, hR⟩ := (combL g0).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun w => hs w)
  have hR' : ∀ w, comb g0 (R w) = w := fun w => LinearMap.congr_fun hR w
  let R' := LinearMap.toContinuousLinearMap R
  set K := ‖R'‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKb : ∀ w, ‖R w‖ ≤ K * ‖w‖ := fun w =>
    (R'.le_opNorm w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  set N : ℝ := Fintype.card I + 1 with hN
  have hN0 : 0 < N := by positivity
  refine ⟨2 * K, by positivity, 1 / (2 * N * K), by positivity, fun g hg hgs w hw => ?_⟩
  let A : (J → ℂ) →ₗ[ℂ] (J → ℂ) := combL g ∘ₗ R
  have hA : ∀ u, ‖A u - u‖ ≤ ‖u‖ / 2 := by
    intro u
    have : A u - u = comb (g - g0) (R u) := by
      rw [← comb_sub_left, hR']; rfl
    rw [this]
    refine (norm_comb_le _ _ (by positivity) (by positivity)
      (fun i => (norm_le_pi_norm _ i).trans (hKb u)) hg).trans ?_
    calc (Fintype.card I : ℝ) * (K * ‖u‖ * (1 / (2 * N * K))) ≤ N * (K * ‖u‖ * (1 / (2 * N * K))) := by
          gcongr; linarith
      _ = ‖u‖ / 2 := by field_simp
  have hA2 : ∀ u, ‖u‖ ≤ 2 * ‖A u‖ := by
    intro u
    have := norm_sub_norm_le u (A u)
    rw [norm_sub_rev] at this
    linarith [hA u]
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have := hA2 u
    rw [hu, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj w
  refine ⟨fun i => (R u i).re, ?_, ?_⟩
  · rw [rcomb_re g hgs]
    have : comb g (R u) = w := hu
    rw [this, symm_of_sym hw]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    calc ‖(R u i).re‖ ≤ ‖R u i‖ := Complex.abs_re_le_norm _
      _ ≤ K * ‖u‖ := (norm_le_pi_norm _ i).trans (hKb u)
      _ ≤ 2 * K * ‖w‖ := by have := hA2 u; rw [hu] at this; nlinarith

end Lin
/-! ### Abstract multi-scale rounding -/

section Abs
variable {Cl I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V]

noncomputable def val (G : Cl → V) (f : Cl →₀ ℤ) : V := f.sum fun c k => k • G c

lemma val_add (G : Cl → V) (f g : Cl →₀ ℤ) : val G (f + g) = val G f + val G g :=
  Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _)

lemma val_sub (G : Cl → V) (f g : Cl →₀ ℤ) : val G (f - g) = val G f - val G g := by
  rw [eq_sub_iff_add_eq, ← val_add, sub_add_cancel]

lemma val_zero (G : Cl → V) : val G 0 = 0 := by simp [val]

lemma val_single (G : Cl → V) (c : Cl) (k : ℤ) : val G (Finsupp.single c k) = k • G c :=
  Finsupp.sum_single_index (by simp)

lemma val_sum {ι : Type} (G : Cl → V) (S : Finset ι) (f : ι → Cl →₀ ℤ) :
    val G (∑ i ∈ S, f i) = ∑ i ∈ S, val G (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [val_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, val_add, ih]

noncomputable def blk {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) : Cl →₀ ℤ :=
  ∑ i ∈ S, Finsupp.single (col i) (z i)

lemma val_blk {ι : Type} (G : Cl → V) (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) :
    val G (blk S col z) = ∑ i ∈ S, z i • G (col i) := by
  simp [blk, val_sum, val_single]

lemma blk_add {ι : Type} (S : Finset ι) (col : ι → Cl) (z z' : ι → ℤ) :
    blk S col (z + z') = blk S col z + blk S col z' := by
  simp [blk, sum_add_distrib]

lemma blk_apply {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) (c : Cl) :
    blk S col z c = ∑ i ∈ S, if col i = c then z i else 0 := by
  simp [blk, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma blk_nonneg {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) (hz : ∀ i ∈ S, 0 ≤ z i)
    (c : Cl) : 0 ≤ blk S col z c := by
  rw [blk_apply]; exact sum_nonneg fun i hi => by split_ifs <;> simp [hz i hi]

lemma blk_pos {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) (hz : ∀ i ∈ S, 0 ≤ z i)
    {i : ι} (hi : i ∈ S) (h : 0 < z i) : 0 < blk S col z (col i) := by
  rw [blk_apply]
  refine lt_of_lt_of_le (by simpa using h) (single_le_sum (f := fun i' => if col i' = col i then z i' else 0)
    (fun i' hi' => ?_) hi)
  split_ifs <;> simp [hz i' hi']

lemma blk_supp {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) {c : Cl}
    (h : blk S col z c ≠ 0) : ∃ i ∈ S, col i = c := by
  rw [blk_apply] at h
  obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at h with e
  · exact ⟨i, hi, e⟩
  · exact absurd rfl h

lemma supp_add {f g : Cl →₀ ℤ} {c : Cl} (h : (f + g) c ≠ 0) : f c ≠ 0 ∨ g c ≠ 0 := by
  by_contra! H; simp [H.1, H.2] at h

def Lat (G : Cl → V) (Z : V) : Prop := ∃ f, val G f = Z

lemma Lat.add {G : Cl → V} {Z W : V} (h : Lat G Z) (h' : Lat G W) : Lat G (Z + W) := by
  obtain ⟨f, rfl⟩ := h; obtain ⟨g, rfl⟩ := h'; exact ⟨f + g, val_add _ _ _⟩

lemma Lat.sub {G : Cl → V} {Z W : V} (h : Lat G Z) (h' : Lat G W) : Lat G (Z - W) := by
  obtain ⟨f, rfl⟩ := h; obtain ⟨g, rfl⟩ := h'; exact ⟨f - g, val_sub _ _ _⟩

lemma lat_val (G : Cl → V) (f : Cl →₀ ℤ) : Lat G (val G f) := ⟨f, rfl⟩

lemma lat_gen (G : Cl → V) (c : Cl) : Lat G (G c) := ⟨Finsupp.single c 1, by simp [val_single]⟩

end Abs

/-- Vandermonde interpolation. -/
lemma vander {Θ : Type} [Fintype Θ] (a : Θ → ℂ) (ha : Function.Injective a) (w : Θ → ℂ) :
    ∃ c : Fin (Fintype.card Θ) → ℂ, ∀ θ, ∑ s : Fin (Fintype.card Θ), c s * a θ ^ (s : ℕ) = w θ := by
  let e := Fintype.equivFin Θ
  have hu : IsUnit (Matrix.vandermonde (a ∘ e.symm)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
      (Matrix.det_vandermonde_ne_zero_iff.2 (ha.comp e.symm.injective)))
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu (w ∘ e.symm)
  refine ⟨c, fun θ => ?_⟩
  have := congrFun hc (e θ)
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

end Fried.Core.Build
