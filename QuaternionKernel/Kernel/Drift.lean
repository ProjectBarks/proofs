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

public import QuaternionKernel.Kernel.Space
public import QuaternionKernel.Kernel.Shell

/-!
# Drift of a radial walk away from the origin
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic MeasureTheory Real Finset
open scoped ENNReal

noncomputable section

/-- A radial Markov step of range `L` with mass at least `m` outside the ball of radius `δ`. -/
structure Step {𝕜 X : Type} [RCLike 𝕜] [MeasurableSpace X] (H : Space 𝕜 X) where
  f : ℝ → ℝ≥0∞
  meas : Measurable f
  mass : ∫⁻ y, f (H.d H.o y) ∂H.μ = 1
  L : ℝ
  reach : ∀ t, f t ≠ 0 → t ≤ L
  δ : ℝ
  δ_pos : 0 < δ
  m : ℝ
  m_pos : 0 < m
  far : ENNReal.ofReal m ≤ ∫⁻ y in {y | δ ≤ H.d H.o y}, f (H.d H.o y) ∂H.μ

theorem gain_ge {𝕜 : Type} [RCLike 𝕜] {g : SL2 𝕜} {δ : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ disp g) :
    1 - 1 / cosh δ ≤ gain g := by
  rw [gain, ← cosh_disp]
  gcongr
  exact cosh_le_cosh.2 (by rwa [abs_of_nonneg hδ, abs_of_nonneg (disp_nonneg g)])

theorem gain_floor_pos {δ : ℝ} (hδ : 0 < δ) : 0 < 1 - 1 / cosh δ := by
  rw [sub_pos, div_lt_one (cosh_pos δ), one_lt_cosh]; exact hδ.ne'

namespace Step

variable {𝕜 X : Type} [RCLike 𝕜] [MeasurableSpace X] {H : Space 𝕜 X} (P : Step H)

/-- The one-step kernel. -/
def k : X → X → ℝ≥0∞ := H.radial P.f

theorem kmeas : KMeas P.k := H.kmeas_radial P.meas
theorem inv : H.Inv P.k := H.inv_radial P.f
theorem k_mass (x : X) : ∫⁻ y, P.k x y ∂H.μ = 1 := (P.inv.mass x).trans P.mass
theorem k_range (x y : X) (h : P.k x y ≠ 0) : H.d x y ≤ P.L := P.reach _ h
theorem k_symm (x y : X) : P.k x y = P.k y x := H.radial_symm _ x y

theorem k_o_act {g : SL2 𝕜} (hg : IsK g) (y : X) : P.k H.o (H.act g y) = P.k H.o y := by
  simp only [k, Space.radial, H.d_o_act hg]

theorem app_o_act {g : SL2 𝕜} (hg : IsK g) (f : X → ℝ≥0∞) :
    app H.μ P.k (fun y => f (H.act g y)) H.o = app H.μ P.k f H.o := by
  unfold app
  rw [(H.pres g).lintegral_map_equiv (fun y => P.k H.o y * f y) (H.act g)]
  simp only [P.k_o_act hg]

theorem app_pt (s : ℝ) (x : X) :
    app H.μ P.k (H.phi s) x = app H.μ P.k (H.phi s) H.o * H.phi s x := by
  rw [← H.pt_rep x, P.inv.app]
  obtain ⟨g, hg, h⟩ := exists_isK_lyap_mul s (H.rep x)
  rw [← P.app_o_act hg (H.phi s), mul_comm]
  unfold app
  rw [← lintegral_const_mul' _ _ (by rw [H.phi_pt]; exact ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun y => ?_
  obtain ⟨z, rfl⟩ : ∃ z, H.pt z = y := ⟨_, H.pt_rep y⟩
  simp only [H.act_pt, H.phi_pt, h, ENNReal.ofReal_mul (lyap_pos s _).le]
  ring

/-- The mean gain guaranteed by `P`. -/
def beta : ℝ := (1 - 1 / cosh P.δ) * P.m

theorem beta_pos : 0 < P.beta := mul_pos (gain_floor_pos P.δ_pos) P.m_pos

/-- The integrated four-rotation bound. -/
theorem app_o_add_le {s : ℝ} (hs : 0 ≤ s) (hsL : s * P.L ≤ 1) :
    4 * app H.μ P.k (H.phi s) H.o + ENNReal.ofReal (2 * s * P.beta) ≤
      ENNReal.ofReal (4 * (1 + s ^ 2 * P.L ^ 2)) := by
  set γ := 1 - 1 / cosh P.δ
  have hγ : 0 < γ := gain_floor_pos P.δ_pos
  set F : Set X := {y | P.δ ≤ H.d H.o y}
  have hF : MeasurableSet F := measurableSet_le measurable_const (H.meas_d_left H.o)
  set u : Fin 4 → X → ℝ≥0∞ := fun i y => P.k H.o y * H.phi s (H.act (rot4 i) y)
  have hu : ∀ i, Measurable (u i) := fun i =>
    (P.kmeas.left H.o).mul ((H.meas_phi s).comp (H.act _).measurable)
  set v : X → ℝ≥0∞ := F.indicator fun y => ENNReal.ofReal (2 * s * γ) * P.k H.o y
  have hv : Measurable v := ((P.kmeas.left H.o).const_mul _).indicator hF
  have h1 : 4 * app H.μ P.k (H.phi s) H.o = ∫⁻ y, ∑ i, u i y ∂H.μ := by
    rw [lintegral_finsetSum _ fun i _ => hu i]
    have : ∀ i, ∫⁻ y, u i y ∂H.μ = app H.μ P.k (H.phi s) H.o := fun i =>
      P.app_o_act (isK_rot4 i) _
    simp [this]
  have h2 : ENNReal.ofReal (2 * s * P.beta) ≤ ∫⁻ y, v y ∂H.μ := by
    rw [lintegral_indicator hF, lintegral_const_mul _ (P.kmeas.left H.o), beta, ← mul_assoc,
      ENNReal.ofReal_mul (by positivity)]
    gcongr; exact P.far
  have h3 : ∫⁻ y, P.k H.o y * ENNReal.ofReal (4 * (1 + s ^ 2 * P.L ^ 2)) ∂H.μ =
      ENNReal.ofReal (4 * (1 + s ^ 2 * P.L ^ 2)) := by
    rw [lintegral_mul_const _ (P.kmeas.left H.o), P.k_mass, one_mul]
  rw [h1, ← h3, add_comm]
  refine (add_le_add_left h2 _).trans ?_
  rw [← lintegral_add_left hv]
  refine lintegral_mono fun y => H.ind (P := fun y => v y + ∑ i, u i y ≤
    P.k H.o y * ENNReal.ofReal (4 * (1 + s ^ 2 * P.L ^ 2))) (fun g => ?_) y
  by_cases hk : P.k H.o (H.pt g) = 0
  · simp [u, v, hk, Set.indicator]
  have hg : disp g ≤ P.L := by simpa using P.k_range _ _ hk
  have key := lyap_rot4_le hs hsL hg
  have hsum : ∑ i, u i (H.pt g) =
      P.k H.o (H.pt g) * ENNReal.ofReal (∑ i, lyap s (rot4 i * g)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (lyap_pos s _).le, mul_sum]
    simp only [u, H.act_pt, H.phi_pt]
  rw [hsum]
  by_cases hF' : H.pt g ∈ F
  · have hδ : P.δ ≤ disp g := by simpa [F] using hF'
    have hgg : s * γ ≤ s * gain g := mul_le_mul_of_nonneg_left (gain_ge P.δ_pos.le hδ) hs
    simp only [v, Set.indicator_of_mem hF']
    rw [mul_comm _ (P.k H.o _), ← mul_add, ← ENNReal.ofReal_add (by positivity)
      (sum_nonneg fun i _ => (lyap_pos s _).le)]
    gcongr; linarith
  · simp only [v, Set.indicator_of_notMem hF', zero_add]
    have := mul_nonneg hs (gain_nonneg g)
    gcongr; linarith

/-- One step contracts the Lyapunov function. -/
theorem exists_contraction :
    ∃ s lam : ℝ, 0 < s ∧ 0 ≤ lam ∧ lam < 1 ∧
      ∀ x, app H.μ P.k (H.phi s) x ≤ ENNReal.ofReal lam * H.phi s x := by
  obtain ⟨s, hs, -, hsL, hlt⟩ := exists_exponent (L := |P.L|) P.beta_pos (abs_nonneg _)
  rw [sq_abs] at hlt
  have hsL' : s * P.L ≤ 1 := (mul_le_mul_of_nonneg_left (le_abs_self _) hs.le).trans hsL
  refine ⟨s, max (1 + s ^ 2 * P.L ^ 2 - s / 2 * P.beta) 0, hs, le_max_right _ _,
    max_lt hlt one_pos, fun x => ?_⟩
  rw [P.app_pt]
  gcongr
  have h := P.app_o_add_le hs.le hsL'
  have hb : 0 ≤ 2 * s * P.beta := by have := P.beta_pos; positivity
  replace h := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h
  rw [← ENNReal.ofReal_sub _ hb] at h
  have h4 : ENNReal.ofReal (4 * (1 + s ^ 2 * P.L ^ 2) - 2 * s * P.beta) ≤
      4 * ENNReal.ofReal (max (1 + s ^ 2 * P.L ^ 2 - s / 2 * P.beta) 0) := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := le_max_left (1 + s ^ 2 * P.L ^ 2 - s / 2 * P.beta) 0
    linarith
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 (h.trans h4)

/-! ## Shells -/

/-- The shell `{n ≤ d(o, y) < n + 1}`. -/
def shell (H : Space 𝕜 X) (n : ℕ) : Set X := {y | ⌊H.d H.o y⌋₊ = n}

theorem meas_shell (n : ℕ) : MeasurableSet (shell H n) :=
  (H.meas_d_left H.o).nat_floor (measurableSet_singleton n)

theorem mem_shell {n : ℕ} {y : X} (h : y ∈ shell H n) :
    (n : ℝ) ≤ H.d H.o y ∧ H.d H.o y < n + 1 := (Nat.floor_eq_iff (H.d_nonneg _ _)).1 h

/-- Mass of the `(T+1)`-step law on the shell `n`. -/
def shellMass (T n : ℕ) : ℝ := (H.massOn (iter H.μ P.k T) H.o (shell H n)).toReal

theorem sum_shellMass (T N : ℕ) :
    ∑ n ∈ range N, H.massOn (iter H.μ P.k T) H.o (shell H n) =
      H.massOn (iter H.μ P.k T) H.o {y | ⌊H.d H.o y⌋₊ < N} := by
  unfold Space.massOn
  rw [← lintegral_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2 fun y h1 h2 =>
    hij (Eq.trans (Eq.symm h1) h2)) fun n _ => meas_shell n]
  congr 2; ext y; simp [shell]

theorem massOn_le_one (T : ℕ) (S : Set X) : H.massOn (iter H.μ P.k T) H.o S ≤ 1 :=
  (setLIntegral_le_lintegral _ _).trans (iter_mass P.kmeas P.k_mass T _).le

theorem sum_shellMass' (T N : ℕ) : ∑ n ∈ range N, P.shellMass T n =
    (H.massOn (iter H.μ P.k T) H.o {y | ⌊H.d H.o y⌋₊ < N}).toReal := by
  rw [← sum_shellMass, ENNReal.toReal_sum fun n _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (P.massOn_le_one T _)]
  rfl

/-- For large `T` some shell of the `T`-step law `iter (T-1)` at linear distance carries mass
of order `1/T`. -/
theorem exists_heavy_shell : ∃ c₂ c₃ C : ℝ, ∃ T₀ : ℕ, 0 < c₂ ∧ 0 < c₃ ∧ ∀ T, T₀ ≤ T →
    ∃ R : ℕ, 1 ≤ R ∧ c₂ * T ≤ R ∧ R ≤ C * T ∧ ENNReal.ofReal (c₃ / T) ≤
      H.massOn (iter H.μ P.k (T - 1)) H.o (shell H R) := by
  obtain ⟨s, lam, hs, hlam0, hlam, hcon⟩ := P.exists_contraction
  set L := ⌈P.L⌉₊ + 1 with hLdef
  have hL : P.L ≤ ⌈P.L⌉₊ := Nat.le_ceil _
  have htot : ∀ T, 1 ≤ ∑ n ∈ range (L * (T + 1)), P.shellMass (T - 1) n := fun T => by
      rw [sum_shellMass']
      have : H.massOn (iter H.μ P.k (T - 1)) H.o {y | ⌊H.d H.o y⌋₊ < L * (T + 1)} = 1 := by
        rw [← iter_mass P.kmeas P.k_mass (T - 1) H.o]
        refine setLIntegral_eq_of_support_subset fun y hy => ?_
        have hr := iter_range H.d_triangle P.k_range (T - 1) hy
        have hT1 : ((T - 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
        have hL0 : (0 : ℝ) ≤ ⌈P.L⌉₊ := Nat.cast_nonneg _
        have hL' : H.d H.o y < ((L * (T + 1) : ℕ) : ℝ) := by
          rw [hLdef]; push_cast
          nlinarith [(Nat.cast_nonneg (T - 1) : (0 : ℝ) ≤ (T - 1 : ℕ))]
        exact (Nat.floor_lt (H.d_nonneg _ _)).2 hL'
      rw [this]; simp
  have hnear : ∀ T N : ℕ, ∑ n ∈ range N, P.shellMass (T - 1) n ≤ 1 * lam ^ T * exp (s * N) :=
    fun T N => by
      rw [sum_shellMass']
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      set S : Set X := {y | ⌊H.d H.o y⌋₊ < N}
      have hS : MeasurableSet S := (H.meas_d_left H.o).nat_floor (measurableSet_Iio (a := N))
      have hcon' := app_iter_le P.kmeas (H.meas_phi s) hcon (T - 1) H.o
      rw [H.phi_o, mul_one, ← ENNReal.ofReal_pow hlam0] at hcon'
      have hlow : ENNReal.ofReal (exp (-(s * N))) * H.massOn (iter H.μ P.k (T - 1)) H.o S ≤
          ENNReal.ofReal (lam ^ T) := by
        refine le_trans ?_ (hcon'.trans (ENNReal.ofReal_le_ofReal
          (pow_le_pow_of_le_one hlam0 hlam.le (by omega : T ≤ T - 1 + 1))))
        rw [Space.massOn, ← lintegral_const_mul _ ((P.kmeas.iter (T - 1)).left H.o)]
        refine (setLIntegral_mono' hS fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
        rw [mul_comm]
        gcongr
        have hy' : H.d H.o y ≤ N := ((Nat.floor_lt (H.d_nonneg _ _)).1 hy).le
        rw [H.d_o] at hy'
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ (exp_le_lyap hs.le (H.rep y)))
        rw [exp_le_exp, neg_le_neg_iff]; gcongr
      calc H.massOn (iter H.μ P.k (T - 1)) H.o S
          = ENNReal.ofReal (exp (s * N)) *
            (ENNReal.ofReal (exp (-(s * N))) * H.massOn (iter H.μ P.k (T - 1)) H.o S) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; simp
        _ ≤ ENNReal.ofReal (exp (s * N)) * ENNReal.ofReal (lam ^ T) := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (exp_pos _).le]; congr 1; ring

  obtain ⟨c₂, c₃, T₀, h2, h3, hR⟩ := exists_shell (mass := fun T => P.shellMass (T - 1)) (a := s) (A := 1)
    (L := L) hlam0 hlam hs.le (Nat.le_add_left 1 _) htot hnear
  refine ⟨c₂, c₃, 2 * L, T₀, h2, h3, fun T hT => ?_⟩
  obtain ⟨R, hR1, hR2, hR3, hR4⟩ := hR T hT
  exact ⟨R, hR1, hR2, by exact_mod_cast hR3, ENNReal.ofReal_le_of_le_toReal hR4⟩

end Step

end

end QuaternionKernel.Kernel
