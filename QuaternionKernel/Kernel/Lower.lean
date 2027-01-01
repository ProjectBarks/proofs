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

public import QuaternionKernel.Kernel.Drift

/-!
# Lemma 12 for a sandwiched radial walk

`sandwich H kin P kout T = kin * k^{*T} * kout` for `T ≥ 1`.
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic MeasureTheory Real Finset
open scoped ENNReal

noncomputable section

variable {𝕜 X : Type} [RCLike 𝕜] [MeasurableSpace X]

namespace Step

variable {H : Space 𝕜 X} (P : Step H)

theorem iter_congr_left (n : ℕ) {x x' : X} (e : H.d x x' = 0) (y : X) :
    iter H.μ P.k n x y = iter H.μ P.k n x' y := by
  have h0 : ∀ y, P.k x y = P.k x' y := fun y => by simp only [k, Space.radial, H.d_congr_left e]
  cases n with
  | zero => exact h0 y
  | succ n => rw [iter_succ' P.kmeas]; simp only [comp, h0]

theorem iter_congr_right (n : ℕ) (x : X) {y y' : X} (e : H.d y y' = 0) :
    iter H.μ P.k n x y = iter H.μ P.k n x y' := by
  rw [iter_symm P.kmeas P.k_symm, P.iter_congr_left n e, iter_symm P.kmeas P.k_symm]

/-- The profile of the iterated kernel. -/
def prof (n : ℕ) (t : ℝ) : ℝ≥0∞ := iter H.μ P.k n H.o (H.pt (transl t))

theorem iter_eq_radial (n : ℕ) : iter H.μ P.k n = H.radial (P.prof n) :=
  (P.inv.iter n).eq_radial (fun _ _ y e => P.iter_congr_left n e y) (P.iter_congr_right n)

end Step

/-- Lower bound for a composition from a lower bound on a set. -/
theorem le_comp {μ : Measure X} {k l : X → X → ℝ≥0∞} {x z : X} {S : Set X}
    (hS : MeasurableSet S) (hk : Measurable (k x)) {c : ℝ≥0∞} (h : ∀ y ∈ S, c ≤ l y z) :
    (∫⁻ y in S, k x y ∂μ) * c ≤ comp μ k l x z := by
  rw [← lintegral_mul_const _ hk]
  refine (setLIntegral_mono' hS fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
  gcongr; exact h y hy

theorem lintegral_cover_le {ι : Type} (S : Finset ι) (t : ι → Set X) (μ : Measure X)
    (f : X → ℝ≥0∞) : ∫⁻ y in ⋃ i ∈ S, t i, f y ∂μ ≤ ∑ i ∈ S, ∫⁻ y in t i, f y ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [set_biUnion_insert, sum_insert hi]
    exact (lintegral_union_le _ _ _).trans (by gcongr)

/-- Moving the first point of a pair to the origin. -/
theorem Space.exists_act (H : Space 𝕜 X) (x y : X) :
    ∃ g z, H.act g H.o = x ∧ H.act g z = y := by
  obtain ⟨z, hz⟩ := (H.act (H.rep x)).surjective y
  exact ⟨_, z, by rw [H.act_o, H.pt_rep], hz⟩

/-- The mass of a radial law on a shell is controlled by its mass on one ball. -/
theorem exists_shell_le_ball (H : Space 𝕜 X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ≥0∞) (R : ℕ) (x : X) (ρ : ℝ),
      7 + |H.d H.o x - (R + 1 / 2)| ≤ ρ →
      H.massOn (H.radial f) H.o (Step.shell H R) ≤
        ENNReal.ofReal (C * exp (growth 𝕜 * R)) * H.massOn (H.radial f) H.o (H.ball x ρ) := by
  obtain ⟨C, hC, hcov⟩ := exists_cover_shell 𝕜 1
  refine ⟨C * exp (growth 𝕜 / 2), by positivity, fun f R x ρ hρ => ?_⟩
  set r : ℝ := R + 1 / 2
  have hr : 0 ≤ r := by positivity
  obtain ⟨S, hS, hSr, hSc⟩ := hcov r hr
  obtain ⟨c, hc, hcx⟩ := exists_on_sphere 1 (H.rep x) hr
  simp only [hdist_one_left] at hc hcx
  have hsub : H.ball (H.pt c) (1 + 6) ⊆ H.ball x ρ := fun y hy => by
    have h1 : H.d (H.pt c) y ≤ 1 + 6 := hy
    have h2 : H.d x (H.pt c) = |H.d H.o x - r| := by rw [H.d_pt_right, hdist_comm, hcx, H.d_o]
    have := H.d_triangle x (H.pt c) y
    show H.d x y ≤ ρ
    linarith
  have hcover : Step.shell H R ⊆ ⋃ z ∈ S, H.ball (H.pt z) (1 + 6) := fun y hy => by
    obtain ⟨h1, h2⟩ := Step.mem_shell hy
    rw [H.d_o] at h1 h2
    obtain ⟨z, hz, hd⟩ := hSc (H.rep y) (abs_le.2 ⟨by simp only [r]; linarith,
      by simp only [r]; linarith⟩)
    refine Set.mem_biUnion hz ?_
    show H.d (H.pt z) y ≤ _
    rwa [H.d_pt_left, hdist_comm]
  have hcard : (S.card : ℝ≥0∞) ≤ ENNReal.ofReal (C * exp (growth 𝕜 / 2) * exp (growth 𝕜 * R)) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (hS.trans_eq ?_)
    rw [mul_assoc, ← exp_add]; congr 2; simp only [r]; ring
  calc H.massOn (H.radial f) H.o (Step.shell H R)
      ≤ ∑ z ∈ S, H.massOn (H.radial f) H.o (H.ball (H.pt z) (1 + 6)) :=
        (lintegral_mono_set hcover).trans (lintegral_cover_le S _ _ _)
    _ = S.card * H.massOn (H.radial f) H.o (H.ball (H.pt c) (1 + 6)) := by
        rw [sum_congr rfl fun z hz => Space.massOn_radial_eq f (c' := H.pt c)
          (by rw [H.d_o_pt, H.d_o_pt, hSr z hz, hc]) _, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact lintegral_mono_set hsub

/-- The sandwiched walk kernel `kin * k^{*T} * kout` (for `T ≥ 1`). -/
def sandwich (H : Space 𝕜 X) (kin : X → X → ℝ≥0∞) (P : Step H) (kout : X → X → ℝ≥0∞) (T : ℕ) :
    X → X → ℝ≥0∞ := comp H.μ kin (comp H.μ (iter H.μ P.k (T - 1)) kout)

/-- Conclusion of Lemma 12 for a family of kernels, with window of width `W` and a fixed
choice `R` of radii. -/
def WindowBound (H : Space 𝕜 X) (K : ℕ → X → X → ℝ≥0∞) (W : ℝ) (R : ℕ → ℕ) : Prop :=
  ∃ c₂ c₃ C : ℝ, ∃ T₀ : ℕ, 0 < c₂ ∧ 0 < c₃ ∧ ∀ T, T₀ ≤ T →
    c₂ * T ≤ R T ∧ R T ≤ C * T ∧ ∀ x y, R T ≤ H.d x y → H.d x y ≤ R T + W →
      ENNReal.ofReal (c₃ * exp (-(growth 𝕜 * R T)) / T) ≤ K T x y

theorem WindowBound.congr {H : Space 𝕜 X} {K K' : ℕ → X → X → ℝ≥0∞} {W : ℝ} {R : ℕ → ℕ}
    (h : WindowBound H K W R) (e : ∀ T, 1 ≤ T → K T = K' T) : WindowBound H K' W R := by
  obtain ⟨c₂, c₃, C, T₀, h2, h3, h⟩ := h
  exact ⟨c₂, c₃, C, max T₀ 1, h2, h3, fun T hT =>
    e T (le_of_max_le_right hT) ▸ h T (le_of_max_le_left hT)⟩

/-- **Lemma 12** for a sandwiched radial walk. The input kernel has mass at least `a` on the
ball of radius `ρin`, and the output kernel is at least `b` up to distance `8 + ρin + W`. -/
theorem exists_windowBound {H : Space 𝕜 X} (P : Step H) {kin kout : X → X → ℝ≥0∞}
    (hin : H.Inv kin) (hout : H.Inv kout) (hmin : KMeas kin) {W ρin a b : ℝ}
    (hW : 0 ≤ W) (ha : 0 < a) (hb : 0 < b)
    (hA : ENNReal.ofReal a ≤ H.massOn kin H.o (H.ball H.o ρin))
    (hB : ∀ y z, H.d y z ≤ 8 + ρin + W → ENNReal.ofReal b ≤ kout y z) :
    ∃ R : ℕ → ℕ, WindowBound H (sandwich H kin P kout) W R := by
  classical
  obtain ⟨c₂, c₃, C, T₀, h2, h3, hR⟩ := P.exists_heavy_shell
  obtain ⟨D, hD, hball⟩ := exists_shell_le_ball H
  let R : ℕ → ℕ := fun T => if h : T₀ ≤ T then (hR T h).choose else 0
  refine ⟨R, c₂, a * b * c₃ / D, C, T₀, h2, by positivity, fun T hT => ?_⟩
  have hRT : R T = (hR T hT).choose := dite_eq_left hT
  obtain ⟨-, hR2, hR3, hR4⟩ := (hR T hT).choose_spec
  rw [← hRT] at hR2 hR3 hR4
  refine ⟨hR2, hR3, fun x y hx1 hx2 => ?_⟩
  set E := exp (growth 𝕜 * R T)
  have hE : 0 < E := exp_pos _
  set q := c₃ / T / (D * E)
  have hq : 0 ≤ q := by positivity
  -- transport to the origin
  obtain ⟨g, z, rfl, rfl⟩ := H.exists_act x y
  rw [H.d_act] at hx1 hx2
  unfold sandwich
  rw [(hin.comp ((P.inv.iter (T - 1)).comp hout)) g]
  have hmid : ∀ w ∈ H.ball H.o ρin, ENNReal.ofReal q ≤
      H.massOn (iter H.μ P.k (T - 1)) w (H.ball z (8 + ρin + W)) := fun w hw => by
    have hw' : H.d H.o w ≤ ρin := hw
    have h1 := H.d_triangle H.o w z
    have h1' := H.d_triangle w H.o z
    rw [H.d_comm w H.o] at h1'
    obtain ⟨g', z', rfl, rfl⟩ := H.exists_act w z
    rw [H.d_act] at h1 h1'
    rw [(P.inv.iter (T - 1)).massOn_ball, P.iter_eq_radial]
    rw [P.iter_eq_radial] at hR4
    have h5 := hR4.trans (hball (P.prof (T - 1)) (R T) z' (8 + ρin + W) (by
      have : |H.d H.o z' - (R T + 1 / 2)| ≤ 1 + ρin + W := abs_le.2 ⟨by linarith, by linarith⟩
      linarith))
    have h6 : ENNReal.ofReal (c₃ / T) = ENNReal.ofReal (D * E) * ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [q]; field_simp
    rw [h6] at h5
    exact (ENNReal.mul_le_mul_iff_right (by simpa using mul_pos hD hE)
      ENNReal.ofReal_ne_top).1 h5
  calc ENNReal.ofReal (a * b * c₃ / D * exp (-(growth 𝕜 * R T)) / T)
      = ENNReal.ofReal a * (ENNReal.ofReal q * ENNReal.ofReal b) := by
        rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul ha.le, exp_neg]
        congr 1; simp only [q, E]; field_simp
    _ ≤ H.massOn kin H.o (H.ball H.o ρin) * (ENNReal.ofReal q * ENNReal.ofReal b) := by gcongr
    _ ≤ _ := le_comp (H.meas_ball _ _) (hmin.left _) fun w hw =>
        le_trans (mul_le_mul' (hmid w hw) le_rfl)
          (le_comp (H.meas_ball z _) ((P.kmeas.iter (T - 1)).left w) fun v hv =>
            hB v z (by rw [H.d_comm]; exact hv))

end

end QuaternionKernel.Kernel
