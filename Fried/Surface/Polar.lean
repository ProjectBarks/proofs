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

public import Fried.Surface.Atlas

/-! Discs parametrized in polar coordinates by a cyclic sequence of sectors. -/

@[expose] public section


namespace Fried.Surface

open Set Filter Topology Real

noncomputable section

/-- The closed unit square of polar parameters `(ρ, θ)` of one sector. -/
def secK : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- A cyclic sequence of `N` sectors forming a disc. -/
structure Fan (X : Type) [TopologicalSpace X] where
  N : ℕ
  pos : 0 < N
  sec : ℕ → ℝ × ℝ → X
  cont : ∀ k, ContinuousOn (sec k) secK
  glue : ∀ k, ∀ ρ ∈ Icc (0 : ℝ) 1, sec k (ρ, 1) = sec (k + 1) (ρ, 0)
  per : ∀ k, sec (k + N) = sec k
  center : ∀ k, ∀ θ ∈ Icc (0 : ℝ) 1, sec k (0, θ) = sec 0 (0, 0)
  inj : ∀ k < N, ∀ l < N, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ ρ' ∈ Icc (0 : ℝ) 1,
    ∀ θ ∈ Ico (0 : ℝ) 1, ∀ θ' ∈ Ico (0 : ℝ) 1,
    sec k (ρ, θ) = sec l (ρ', θ') → k = l ∧ ρ = ρ' ∧ θ = θ'
  ne_center : ∀ l < N, ∀ ρ' ∈ Ioc (0 : ℝ) 1, ∀ θ' ∈ Ico (0 : ℝ) 1,
    sec l (ρ', θ') ≠ sec 0 (0, 0)
  isOpen : IsOpen {x | ∃ k < N, ∃ ρ ∈ Ico (0 : ℝ) 1, ∃ θ ∈ Ico (0 : ℝ) 1, sec k (ρ, θ) = x}

/-- Polar coordinates with `N` units per turn. -/
def polar (N : ℕ) (p : ℝ × ℝ) : ℂ := p.1 * Complex.exp ((2 * π * p.2 / N : ℝ) * Complex.I)

lemma continuous_polar (N : ℕ) : Continuous (polar N) := by unfold polar; fun_prop

lemma norm_polar (N : ℕ) {p : ℝ × ℝ} (h : 0 ≤ p.1) : ‖polar N p‖ = p.1 := by
  rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h]

lemma polar_zero (N : ℕ) (t s : ℝ) : polar N (0, t) = polar N (0, s) := by simp [polar]

lemma polar_add (N : ℕ) (hN : 0 < N) (ρ t : ℝ) (m : ℤ) : polar N (ρ, t + m * N) = polar N (ρ, t) := by
  have : (N : ℝ) ≠ 0 := by positivity
  unfold polar; congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  have e : 2 * π * (t + m * N) / N = 2 * π * t / N + m * (2 * π) := by field_simp
  simp only [e]; push_cast; ring

lemma polar_inj {N : ℕ} (hN : 0 < N) {ρ t s : ℝ} (hρ : 0 < ρ) (ht : t ∈ Ico (0 : ℝ) N)
    (hs : s ∈ Ico (0 : ℝ) N) (h : polar N (ρ, t) = polar N (ρ, s)) : t = s := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold polar at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (by exact_mod_cast hρ.ne') h)
  have hm' : 2 * π * t / N = 2 * π * s / N + m * (2 * π) := by
    have := congrArg Complex.im hm
    simpa using this
  have e : t = s + m * N := by
    field_simp at hm'
    linarith
  have : m = 0 := by
    rcases lt_trichotomy m 0 with h | h | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [ht.1, hs.2]
    · exact h
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [ht.2, hs.1]
  subst this; simpa using e

lemma exists_polar {N : ℕ} (hN : 0 < N) (w : ℂ) : ∃ t ∈ Ico (0 : ℝ) N, polar N (‖w‖, t) = w := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set u := Complex.arg w / (2 * π)
  refine ⟨Int.fract u * N, ⟨mul_nonneg (Int.fract_nonneg _) hN'.le, ?_⟩, ?_⟩
  · exact mul_lt_of_lt_one_left hN' (Int.fract_lt_one _)
  · rw [Int.fract, show (u - ⌊u⌋) * N = u * N + ((-⌊u⌋ : ℤ) : ℝ) * N by push_cast; ring,
      polar_add N hN]
    unfold polar
    rw [show 2 * π * (u * N) / N = Complex.arg w by simp only [u]; field_simp]
    exact Complex.norm_mul_exp_arg_mul_I w

namespace Fan
variable {X : Type} [TopologicalSpace X] (F : Fan X)

lemma N_pos : (0 : ℝ) < F.N := by exact_mod_cast F.pos

/-- The global polar parametrization. -/
def f (p : ℝ × ℝ) : X := F.sec ⌊p.2⌋₊ (p.1, p.2 - ⌊p.2⌋₊)

def K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc 0 (F.N : ℝ)

lemma f_nat (k : ℕ) (ρ : ℝ) : F.f (ρ, k) = F.sec k (ρ, 0) := by simp [f]

lemma f_sec (k : ℕ) {ρ θ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    F.f (ρ, k + θ) = F.sec k (ρ, θ) := by
  rcases hθ.2.eq_or_lt with rfl | h
  · rw [F.glue k ρ hρ, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, f_nat]
  · have : ⌊(k : ℝ) + θ⌋₊ = k := by
      rw [Nat.floor_eq_iff (by linarith [hθ.1])]; constructor <;> linarith [hθ.1]
    simp [f, this]

lemma decomp {t : ℝ} (ht : t ∈ Ico (0 : ℝ) F.N) :
    ⌊t⌋₊ < F.N ∧ t - ⌊t⌋₊ ∈ Ico (0 : ℝ) 1 ∧ (⌊t⌋₊ : ℝ) + (t - ⌊t⌋₊) = t := by
  refine ⟨(Nat.floor_lt ht.1).2 ht.2, ⟨sub_nonneg.2 (Nat.floor_le ht.1), ?_⟩, by ring⟩
  linarith [Nat.lt_floor_add_one t]

lemma f_N {ρ : ℝ} : F.f (ρ, F.N) = F.f (ρ, 0) := by
  have := F.f_nat 0 ρ
  rw [Nat.cast_zero] at this
  rw [f_nat, this, ← F.per 0, zero_add]

lemma continuousOn_f : ContinuousOn F.f F.K := by
  have : F.K = ⋃ k : Fin F.N, Icc (0 : ℝ) 1 ×ˢ Icc (k : ℝ) (k + 1) := by
    ext ⟨ρ, t⟩
    simp only [K, mem_prod, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨hρ, h0, h1⟩
      rcases h1.eq_or_lt with rfl | h1
      · refine ⟨⟨F.N - 1, Nat.sub_lt F.pos one_pos⟩, hρ, ?_⟩
        have : ((F.N - 1 : ℕ) : ℝ) + 1 = F.N := by exact_mod_cast Nat.sub_add_cancel F.pos
        simp only; constructor <;> linarith
      · obtain ⟨a, b, -⟩ := F.decomp ⟨h0, h1⟩
        exact ⟨⟨_, a⟩, hρ, by simp; linarith [b.1], by simp; linarith [b.2]⟩
    · rintro ⟨k, hρ, h0, h1⟩
      have : (k : ℝ) + 1 ≤ F.N := by exact_mod_cast k.2
      exact ⟨hρ, le_trans (Nat.cast_nonneg _) h0, by linarith⟩
  rw [this]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun k => isClosed_Icc.prod isClosed_Icc) fun k => ?_
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ => F.sec k (p.1, p.2 - k))
    ((F.cont k).comp (by fun_prop) fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    fun p hp => ?_
  have := F.f_sec k hp.1 (θ := p.2 - k) ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  rwa [add_sub_cancel] at this

/-- Normalize the angle into `[0, N)`. -/
lemma reduce {p : ℝ × ℝ} (hp : p ∈ F.K) :
    ∃ t ∈ Ico (0 : ℝ) F.N, F.f (p.1, t) = F.f p ∧ polar F.N (p.1, t) = polar F.N p := by
  obtain ⟨ρ, t⟩ := p
  rcases hp.2.2.eq_or_lt with h | h
  · simp only at h; subst h
    refine ⟨0, ⟨le_rfl, F.N_pos⟩, F.f_N.symm, ?_⟩
    simpa using (polar_add F.N F.pos ρ 0 1).symm
  · exact ⟨t, ⟨hp.2.1, h⟩, rfl, rfl⟩

lemma f_center {t : ℝ} (ht : t ∈ Ico (0 : ℝ) F.N) : F.f (0, t) = F.sec 0 (0, 0) :=
  F.center _ _ (Ico_subset_Icc_self (F.decomp ht).2.1)

lemma f_of_polar {p p' : ℝ × ℝ} (hp : p ∈ F.K) (hp' : p' ∈ F.K)
    (h : polar F.N p = polar F.N p') : F.f p = F.f p' := by
  obtain ⟨t, ht, e1, e2⟩ := F.reduce hp
  obtain ⟨s, hs, e3, e4⟩ := F.reduce hp'
  rw [← e1, ← e3]; rw [← e2, ← e4] at h
  have hr : p.1 = p'.1 := by
    have := congrArg norm h
    rwa [norm_polar _ (p := (p.1, t)) hp.1.1, norm_polar _ (p := (p'.1, s)) hp'.1.1] at this
  rw [← hr] at h ⊢
  rcases hp.1.1.eq_or_lt with h0 | h0
  · rw [← h0, F.f_center ht, F.f_center hs]
  · rw [polar_inj F.pos h0 ht hs h]

lemma polar_of_f {p p' : ℝ × ℝ} (hp : p ∈ F.K) (hp' : p' ∈ F.K) (hlt : p.1 < 1)
    (h : F.f p = F.f p') : polar F.N p = polar F.N p' := by
  obtain ⟨t, ht, e1, e2⟩ := F.reduce hp
  obtain ⟨s, hs, e3, e4⟩ := F.reduce hp'
  rw [← e1, ← e3] at h; rw [← e2, ← e4]
  obtain ⟨a1, a2, a3⟩ := F.decomp ht
  obtain ⟨b1, b2, b3⟩ := F.decomp hs
  rcases hp.1.1.eq_or_lt with h0 | h0
  · rw [← h0, F.f_center ht] at h
    rw [← h0]
    rcases hp'.1.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact polar_zero _ _ _
    · exact absurd h.symm (F.ne_center _ b1 _ ⟨h1, hp'.1.2⟩ _ b2)
  · obtain ⟨c1, c2, c3⟩ := F.inj _ a1 _ b1 _ ⟨h0, hlt⟩ _ hp'.1 _ a2 _ b2 h
    rw [← a3, ← b3, c3, c1, c2]

/-- The descended map on the disc. -/
def g (w : ℂ) : X := F.f (‖w‖, (exists_polar F.pos w).choose)

lemma g_polar {p : ℝ × ℝ} (hp : p ∈ F.K) : F.g (polar F.N p) = F.f p := by
  unfold g
  obtain ⟨ht, e⟩ := (exists_polar F.pos (polar F.N p)).choose_spec
  refine F.f_of_polar ⟨?_, Ico_subset_Icc_self ht⟩ hp e
  simp only [norm_polar _ hp.1.1]; exact hp.1

lemma mem_K {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (‖w‖, (exists_polar F.pos w).choose) ∈ F.K :=
  ⟨⟨norm_nonneg _, hw⟩, Ico_subset_Icc_self (exists_polar F.pos w).choose_spec.1⟩

lemma polar_choose (w : ℂ) : polar F.N (‖w‖, (exists_polar F.pos w).choose) = w :=
  (exists_polar F.pos w).choose_spec.2

lemma isCompact_K : IsCompact F.K := isCompact_Icc.prod isCompact_Icc

lemma continuousOn_g : ContinuousOn F.g (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨polar F.N '' (F.K ∩ F.f ⁻¹' C), ?_, ?_⟩
  · exact ((F.isCompact_K.of_isClosed_subset
      (F.continuousOn_f.preimage_isClosed_of_isClosed F.isCompact_K.isClosed hC)
      inter_subset_left).image (continuous_polar _)).isClosed
  · ext w
    simp only [mem_inter_iff, mem_preimage, mem_image, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨_, ⟨F.mem_K h2, h1⟩, F.polar_choose w⟩, h2⟩
    · rintro ⟨⟨p, ⟨hp, hc⟩, rfl⟩, h2⟩; exact ⟨by rwa [F.g_polar hp], h2⟩

lemma image_g : F.g '' Metric.ball 0 1 =
    {x | ∃ k < F.N, ∃ ρ ∈ Ico (0 : ℝ) 1, ∃ θ ∈ Ico (0 : ℝ) 1, F.sec k (ρ, θ) = x} := by
  ext x
  simp only [mem_image, Metric.mem_ball, dist_zero_right, mem_setOf_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, b, -⟩ := F.decomp (exists_polar F.pos w).choose_spec.1
    exact ⟨_, a, _, ⟨norm_nonneg _, hw⟩, _, b, rfl⟩
  · rintro ⟨k, hk, ρ, hρ, θ, hθ, rfl⟩
    have hK : (ρ, (k : ℝ) + θ) ∈ F.K := by
      have : (k : ℝ) + 1 ≤ F.N := by exact_mod_cast hk
      exact ⟨Ico_subset_Icc_self hρ, by have := Nat.cast_nonneg (α := ℝ) k; simp; linarith [hθ.1],
        by simp; linarith [hθ.2]⟩
    refine ⟨polar F.N (ρ, (k : ℝ) + θ), by rw [norm_polar _ hK.1.1]; exact hρ.2, ?_⟩
    rw [F.g_polar hK]; exact F.f_sec k hK.1 (Ico_subset_Icc_self hθ)

/-- The disc as a parametrization. -/
def param : Param ℂ X where
  g := F.g
  U := Metric.ball 0 1
  K := Metric.closedBall 0 1
  isOpen := Metric.isOpen_ball
  isCompact := isCompact_closedBall _ _
  sub := Metric.ball_subset_closedBall
  cont := F.continuousOn_g
  inj u hu k hk h := by
    rw [mem_ball_zero_iff] at hu; rw [mem_closedBall_zero_iff] at hk
    rw [← F.polar_choose u, ← F.polar_choose k]
    exact (F.polar_of_f (F.mem_K hu.le) (F.mem_K hk) hu h.symm).symm
  isOpen_image := F.image_g ▸ F.isOpen

lemma g_zero : F.g 0 = F.sec 0 (0, 0) := by
  have hK : ((0 : ℝ), (0 : ℝ)) ∈ F.K := ⟨zero_mem01, le_rfl, F.N_pos.le⟩
  have := F.g_polar hK
  rw [show polar F.N (0, 0) = 0 by simp [polar]] at this
  rw [this]; exact F.f_center ⟨le_rfl, F.N_pos⟩

lemma zero_mem : F.sec 0 (0, 0) ∈ F.g '' Metric.ball 0 1 :=
  ⟨0, Metric.mem_ball_self one_pos, F.g_zero⟩

/-- The disc as a chart. -/
def chart [T2Space X] : Chart X :=
  (F.param.oph.symm).trans Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph

lemma mem_chart [T2Space X] : F.sec 0 (0, 0) ∈ F.chart.source := ⟨F.zero_mem, trivial⟩

/-- The image is homeomorphic to the open disc. -/
def homeo [T2Space X] : (F.g '' Metric.ball 0 1 : Set X) ≃ₜ Metric.ball (0 : ℂ) 1 :=
  F.param.oph.toHomeomorphSourceTarget.symm

end Fan
end
end Fried.Surface
