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

public import Fried.Anosov.Band

/-! Adapted coordinates for one lane: if every side of the lane makes a positive angle with
both crossing sides `e` and `e - k V`, some linear coordinates put the sides in the quadrant
`(+, +)` and both crossing sides in the quadrant `(+, -)`. -/

@[expose] public section


namespace Fried.Full.Twists

open Set Filter Topology Finset Fried.Anosov

noncomputable section

/-- The determinant `det(u, v)`. -/
def wedge (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The linear map with rows `r` and `t`. -/
def lin (r t : Plane) : Plane →ₗ[ℝ] Plane where
  toFun z := (r.1 * z.1 + r.2 * z.2, t.1 * z.1 + t.2 * z.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

lemma lin_apply (r t z : Plane) : lin r t z = (r.1 * z.1 + r.2 * z.2, t.1 * z.1 + t.2 * z.2) := rfl

/-- Finitely many strict inequalities survive a small perturbation. -/
lemma exists_small {n : ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ a, Continuous (f a))
    (h0 : ∀ a < n, 0 < f a 0) : ∃ ε > 0, ∀ a < n, 0 < f a ε := by
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a ∈ range n, 0 < f a ε :=
    (eventually_all_finset _).2 fun a ha =>
      continuousAt_const.eventually_lt (hf a).continuousAt (h0 a (mem_range.1 ha))
  obtain ⟨ε, hε, hpos⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, hpos, fun a ha => hε a (mem_range.2 ha)⟩

/-- Adapted coordinates for one lane. `s` fixes the orientation. -/
theorem exists_frame {n : ℕ} (hn : 0 < n) (d : ℕ → Plane) (e V : Plane) (k s : ℝ)
    (hV : V = ∑ a ∈ range n, d a)
    (h1 : ∀ a < n, 0 < s * wedge e (d a))
    (h2 : ∀ a < n, 0 < s * wedge (e - k • V) (d a)) :
    ∃ ad : Plane ≃ₗ[ℝ] Plane, (∀ a < n, 0 < (ad (d a)).1 ∧ 0 < (ad (d a)).2) ∧
      Cross (ad e) ∧ Cross (ad (e - k • V)) := by
  -- `u` measures along `V` and `w` along `e`, both scaled by `D`.
  set u : Plane → ℝ := fun z => s * wedge e z with hu
  set w : Plane → ℝ := fun z => s * wedge z V with hw
  set D := s * wedge e V with hD
  have hDpos : 0 < D := by
    have : D = ∑ a ∈ range n, s * wedge e (d a) := by
      rw [hD, hV]; simp only [wedge, Prod.fst_sum, Prod.snd_sum, mul_sum, ← sum_sub_distrib]
    rw [this]; exact sum_pos (fun a ha => h1 a (mem_range.1 ha)) ⟨0, mem_range.2 hn⟩
  have ue : u e = 0 := by simp only [hu, wedge]; ring
  have we : w e = D := rfl
  have ue' : u (e - k • V) = -k * D := by
    simp only [hu, hD, wedge, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have we' : w (e - k • V) = D := by
    simp only [hw, hD, wedge, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have h2' : ∀ a < n, 0 < u (d a) + k * w (d a) := fun a ha => by
    convert h2 a ha using 1
    simp only [hu, hw, wedge, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  set α := max k 0
  set β := max (-k) 0
  have hα0 : 0 ≤ α := le_max_right _ _
  have hαk : k ≤ α := le_max_left _ _
  have hβ0 : 0 ≤ β := le_max_right _ _
  have hβk : -k ≤ β := le_max_left _ _
  obtain ⟨ε, hε, hside⟩ := exists_small (n := n)
    (f := fun a ε => min (u (d a) + (α + ε) * w (d a)) (u (d a) - (β + ε) * w (d a)))
    (fun a => by fun_prop) fun a ha => by
      have p1 : 0 < u (d a) := h1 a ha
      have p2 := h2' a ha
      simp only [add_zero, lt_min_iff]
      rcases le_total k 0 with hk | hk
      · have e1 : α = 0 := max_eq_right hk
        have e2 : β = -k := max_eq_left (neg_nonneg.2 hk)
        rw [e1, e2]; constructor <;> linarith
      · have e1 : α = k := max_eq_left hk
        have e2 : β = 0 := max_eq_right (neg_nonpos.2 hk)
        rw [e1, e2]; constructor <;> linarith
  set a := α + ε with ha
  set b := β + ε with hb
  -- rows of `u` and `w`
  set ru : Plane := (-s * e.2, s * e.1)
  set rw' : Plane := (s * V.2, -s * V.1)
  set f := lin (ru + a • rw') (ru - b • rw') with hf
  have hfz : ∀ z, f z = (u z + a * w z, u z - b * w z) := fun z => by
    ext <;> simp only [hf, lin_apply, ru, rw', hu, hw, wedge, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hab : 0 < a + b := by linarith
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [hfz, Prod.mk_eq_zero] at hz
    have wz : w z = 0 := by
      have : (a + b) * w z = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hab.ne'
    have uz : u z = 0 := by rw [wz] at hz; linarith
    apply smul_right_injective Plane hDpos.ne'
    have : D • z = u z • V + w z • e := by
      ext <;> simp only [hD, hu, hw, wedge, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> ring
    simp only [this, uz, wz, zero_smul, add_zero, smul_zero]
  refine ⟨LinearEquiv.ofInjectiveEndo f hinj, fun i hi => ?_, ?_, ?_⟩
  · change 0 < (f _).1 ∧ 0 < (f _).2
    rw [hfz]; exact lt_min_iff.1 (hside i hi)
  · change Cross (f _)
    rw [hfz, ue, we]
    exact ⟨by simp only [zero_add]; exact mul_pos (by linarith) hDpos,
      by simp only [zero_sub, neg_lt_zero]; exact mul_pos (by linarith) hDpos⟩
  · change Cross (f _)
    rw [hfz, ue', we']
    constructor
    · change 0 < -k * D + a * D
      nlinarith [mul_pos (show 0 < a - k by linarith) hDpos]
    · change -k * D - b * D < 0
      nlinarith [mul_pos (show 0 < b + k by linarith) hDpos]

end

end Fried.Full.Twists
