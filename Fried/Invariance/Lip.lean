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

public import Fried.Invariance.Gauge
public import Fried.Final.Orient

/-! Local-to-global Lipschitz bounds along intervals, and the weighted `ℓ¹` norm. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology Metric

noncomputable section

/-! ### One dimension -/

/-- A continuous function on `[a, b]` whose increments to the right are locally at most
`L * Δ` grows by at most `L * (b - a)`. -/
lemma sub_le_of_right {g : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, g s - g t ≤ L * (s - t)) : g b - g a ≤ L * (b - a) := by
  let S : Set ℝ := {t | g t - g a ≤ L * (t - a)}
  have hS : IsClosed (S ∩ Icc a b) := by
    have : ContinuousOn (fun t => g t - g a - L * (t - a)) (Icc a b) := by fun_prop
    convert this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ))) using 1
    ext t; simp [S, and_comm]
  have := hS.Icc_subset_of_forall_mem_nhdsWithin (s := S) (by simp [S]) fun t ht => by
    filter_upwards [h t ht.2] with s hs
    have : g t - g a ≤ L * (t - a) := ht.1
    change g s - g a ≤ L * (s - a)
    linarith
  exact this ⟨hab, le_rfl⟩

/-- The same when the bound is only known on the open interval. -/
lemma sub_le_of_Ioo {g : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∀ᶠ s in 𝓝[>] t, g s - g t ≤ L * (s - t)) : g b - g a ≤ L * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have inner : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → g y - g x ≤ L * (y - x) :=
    fun x hx y hy hxy => sub_le_of_right hxy (hg.mono (Icc_subset_Icc hx.1.le hy.2.le))
      fun t ht => h t ⟨hx.1.trans_le ht.1, ht.2.trans hy.2⟩
  have cl : ∀ (F : ℝ → ℝ) (x y : ℝ), x < y → Icc x y ⊆ Icc a b → ContinuousOn F (Icc x y) →
      (∀ t ∈ Ioo x y, F t ≤ 0) → ∀ t ∈ Icc x y, F t ≤ 0 := fun F x y hxy _ hF hF0 t ht => by
    rw [← closure_Ioo hxy.ne] at ht
    have hc : IsClosed (Icc x y ∩ F ⁻¹' Iic 0) :=
      hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    exact (hc.closure_subset_iff.2 (fun s hs => ⟨Ioo_subset_Icc_self hs, hF0 s hs⟩) ht).2
  have g1 := hg.mono (Icc_subset_Icc_left hm.1.le)
  have g2 := hg.mono (Icc_subset_Icc_right hm.2.le)
  have h1 := cl (fun t => g t - g m - L * (t - m)) m b hm.2 (Icc_subset_Icc_left hm.1.le)
    ((g1.sub continuousOn_const).sub (by fun_prop))
    (fun t ht => by have := inner m hm t ⟨hm.1.trans ht.1, ht.2⟩ ht.1.le; linarith) b ⟨hm.2.le, le_rfl⟩
  have h2 := cl (fun t => g m - g t - L * (m - t)) a m hm.1 (Icc_subset_Icc_right hm.2.le)
    ((continuousOn_const.sub g2).sub (by fun_prop))
    (fun t ht => by have := inner t ⟨ht.1, ht.2.trans hm.2⟩ m hm ht.2.le; linarith) a ⟨le_rfl, hm.1.le⟩
  linarith

/-- Finitely many exceptional points do not matter. -/
lemma sub_le_of_cofinite {g : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    {B : Set ℝ} (hB : B.Finite)
    (h : ∀ t ∈ Ioo a b, t ∉ B → ∀ᶠ s in 𝓝[>] t, g s - g t ≤ L * (s - t)) :
    g b - g a ≤ L * (b - a) := by
  classical
  obtain ⟨B, rfl⟩ := hB.exists_finset_coe
  induction B using Finset.induction_on generalizing a b with
  | empty => exact sub_le_of_Ioo hab hg fun t ht => h t ht (by simp)
  | insert c B _ ih =>
    by_cases hc : c ∈ Ioo a b
    · have h1 := ih hc.1.le (hg.mono (Icc_subset_Icc_right hc.2.le)) B.finite_toSet fun t ht htB =>
        h t ⟨ht.1, ht.2.trans hc.2⟩ (by simp [htB, ht.2.ne])
      have h2 := ih hc.2.le (hg.mono (Icc_subset_Icc_left hc.1.le)) B.finite_toSet fun t ht htB =>
        h t ⟨hc.1.trans ht.1, ht.2⟩ (by simp [htB, ht.1.ne'])
      linarith
    · exact ih hab hg B.finite_toSet fun t ht htB => h t ht (by
        simp only [Finset.coe_insert, mem_insert_iff, not_or]
        exact ⟨fun e => hc (e ▸ ht), htB⟩)

/-- Two-sided version with a local two-sided hypothesis. -/
lemma abs_sub_le_of_cofinite {g : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) {B : Set ℝ} (hB : B.Finite)
    (h : ∀ t ∈ Ioo a b, t ∉ B → ∀ᶠ s in 𝓝 t, |g s - g t| ≤ L * |s - t|) :
    |g b - g a| ≤ L * (b - a) := by
  have key : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
      (∀ t ∈ Ioo a b, t ∉ B → ∀ᶠ s in 𝓝 t, |g s - g t| ≤ L * |s - t|) →
      g b - g a ≤ L * (b - a) := fun g hg h =>
    sub_le_of_cofinite hab hg hB fun t ht htB => by
      filter_upwards [nhdsWithin_le_nhds (h t ht htB), self_mem_nhdsWithin] with s hs hst
      rw [abs_of_pos (sub_pos.2 (mem_Ioi.1 hst))] at hs
      exact (le_abs_self _).trans hs
  rw [abs_sub_le_iff]
  refine ⟨key g hg h, ?_⟩
  have := key (fun t => -g t) hg.neg fun t ht htB => (h t ht htB).mono fun s hs => by
    rwa [show -g s - -g t = -(g s - g t) by ring, abs_neg]
  linarith

/-- A local bound on an interval, in the form used along segments. -/
lemma abs_sub_le_of_local {g : ℝ → ℝ} {a b L : ℝ} (hg : ContinuousOn g (uIcc a b))
    (h : ∀ t ∈ uIcc a b, ∀ᶠ s in 𝓝 t, |g s - g t| ≤ L * |s - t|) :
    |g b - g a| ≤ L * |b - a| := by
  have key : ∀ a b, a ≤ b → ContinuousOn g (Icc a b) →
      (∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, |g s - g t| ≤ L * |s - t|) → |g b - g a| ≤ L * (b - a) :=
    fun a b hab hg h => abs_sub_le_of_cofinite hab hg finite_empty fun t ht _ =>
      h t (Ioo_subset_Icc_self ht)
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at hg h
    rw [abs_of_nonneg (sub_nonneg.2 hab)]; exact key a b hab hg h
  · rw [uIcc_of_ge hab] at hg h
    rw [abs_sub_comm, abs_sub_comm b]; rw [abs_of_nonneg (sub_nonneg.2 hab)]
    exact key b a hab hg h

/-! ### The norm -/

/-- The weighted `ℓ¹` norm. -/
def l1 (α β : ℝ) (v : Plane) : ℝ := α * |v.1| + β * |v.2|

@[simp] lemma l1_zero (α β : ℝ) : l1 α β 0 = 0 := by simp [l1]
@[simp] lemma l1_neg (α β : ℝ) (v : Plane) : l1 α β (-v) = l1 α β v := by simp [l1]
lemma l1_sub_comm (α β : ℝ) (v w : Plane) : l1 α β (v - w) = l1 α β (w - v) := by
  rw [← l1_neg, neg_sub]
lemma l1_smul (α β t : ℝ) (v : Plane) : l1 α β (t • v) = |t| * l1 α β v := by
  simp only [l1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]; ring
lemma l1_add_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (v w : Plane) :
    l1 α β (v + w) ≤ l1 α β v + l1 α β w := by
  simp only [l1, Prod.fst_add, Prod.snd_add]
  nlinarith [abs_add_le v.1 w.1, abs_add_le v.2 w.2]
lemma l1_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (v : Plane) : 0 ≤ l1 α β v := by
  unfold l1; positivity
lemma l1_scale (μ α β : ℝ) (v : Plane) : l1 (μ * α) (μ * β) v = μ * l1 α β v := by
  unfold l1; ring
lemma continuous_l1 (α β : ℝ) : Continuous (l1 α β) := by unfold l1; fun_prop

/-- The point at parameter `t` on the segment from `a` to `b`. -/
def seg (a b : Plane) (t : ℝ) : Plane := a + t • (b - a)

@[simp] lemma seg_zero (a b : Plane) : seg a b 0 = a := by simp [seg]
@[simp] lemma seg_one (a b : Plane) : seg a b 1 = b := by simp [seg]
@[fun_prop] lemma continuous_seg (a b : Plane) : Continuous (seg a b) := by unfold seg; fun_prop
lemma seg_sub (a b : Plane) (s t : ℝ) : seg a b s - seg a b t = (s - t) • (b - a) := by
  simp only [seg, sub_smul]; abel
lemma l1_seg (α β : ℝ) (a b : Plane) (s t : ℝ) :
    l1 α β (seg a b s - seg a b t) = l1 α β (b - a) * |s - t| := by
  rw [seg_sub, l1_smul, mul_comm]
lemma seg_seg (a b : Plane) (s t r : ℝ) :
    seg (seg a b s) (seg a b t) r = seg a b (s + r * (t - s)) := by
  rw [seg, seg_sub, seg, seg, add_smul, mul_smul, add_assoc]
lemma seg_mem_ball {a b c : Plane} {r t : ℝ} (ha : a ∈ ball c r) (hb : b ∈ ball c r)
    (ht : t ∈ Icc (0 : ℝ) 1) : seg a b t ∈ ball c r :=
  (convex_ball c r).add_smul_sub_mem ha hb ht

end
end Fried.Invariance
