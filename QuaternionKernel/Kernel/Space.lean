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

public import QuaternionKernel.Hyperbolic.Cover
public import QuaternionKernel.Kernel.Calc
public import QuaternionKernel.Kernel.Cocycle

/-!
# A measured model of hyperbolic space

`Space 𝕜 X` is any measured space `X` on which `SL2 𝕜` acts transitively, preserving the
measure. Both `SL2 𝕜` with Haar measure and the upper half space in coordinates are instances.
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic MeasureTheory Real
open scoped ENNReal

noncomputable section

/-- A measured model of hyperbolic space. -/
structure Space (𝕜 X : Type) [RCLike 𝕜] [MeasurableSpace X] where
  μ : Measure X
  sfinite : SFinite μ
  /-- `pt g = g • o`. -/
  pt : SL2 𝕜 → X
  rep : X → SL2 𝕜
  pt_rep : ∀ x, pt (rep x) = x
  d : X → X → ℝ
  d_pt : ∀ g h, d (pt g) (pt h) = hdist g h
  act : SL2 𝕜 → X ≃ᵐ X
  act_pt : ∀ g h, act g (pt h) = pt (g * h)
  pres : ∀ g, MeasurePreserving (act g) μ μ
  meas_d : Measurable fun p : X × X => d p.1 p.2
  vol_pos : ∀ r : ℝ, 0 < r → μ {x | d (pt 1) x ≤ r} ≠ 0
  vol_ne_top : ∀ r : ℝ, μ {x | d (pt 1) x ≤ r} ≠ ∞

namespace Space

attribute [instance] Space.sfinite

variable {𝕜 X : Type} [RCLike 𝕜] [MeasurableSpace X] (H : Space 𝕜 X)

/-- The origin. -/
def o : X := H.pt 1

theorem ind {P : X → Prop} (h : ∀ g, P (H.pt g)) (x : X) : P x := H.pt_rep x ▸ h _

theorem hdist_rep_pt (g : SL2 𝕜) : hdist (H.rep (H.pt g)) g = 0 := by
  rw [← H.d_pt, H.pt_rep, H.d_pt, hdist_self]

theorem d_pt_left (g : SL2 𝕜) (x : X) : H.d (H.pt g) x = hdist g (H.rep x) := by
  rw [← H.d_pt, H.pt_rep]

theorem d_pt_right (x : X) (g : SL2 𝕜) : H.d x (H.pt g) = hdist (H.rep x) g := by
  rw [← H.d_pt, H.pt_rep]

theorem d_o (x : X) : H.d H.o x = disp (H.rep x) := by rw [o, d_pt_left, hdist_one_left]

@[simp] theorem d_o_pt (g : SL2 𝕜) : H.d H.o (H.pt g) = disp g := by
  rw [o, H.d_pt, hdist_one_left]

theorem d_comm (x y : X) : H.d x y = H.d y x := by
  rw [← H.pt_rep x, ← H.pt_rep y, H.d_pt, H.d_pt, hdist_comm]

theorem d_nonneg (x y : X) : 0 ≤ H.d x y := by
  rw [← H.pt_rep x, d_pt_left]; exact hdist_nonneg _ _

theorem d_triangle (x y z : X) : H.d x z ≤ H.d x y + H.d y z := by
  rw [← H.pt_rep x, ← H.pt_rep y, ← H.pt_rep z, H.d_pt, H.d_pt, H.d_pt]
  exact hdist_triangle _ _ _

theorem d_act (g : SL2 𝕜) (x y : X) : H.d (H.act g x) (H.act g y) = H.d x y := by
  rw [← H.pt_rep x, ← H.pt_rep y, H.act_pt, H.act_pt, H.d_pt, H.d_pt, hdist_mul_left]

theorem act_o (g : SL2 𝕜) : H.act g H.o = H.pt g := by rw [o, H.act_pt, mul_one]

theorem d_congr_left {x x' : X} (e : H.d x x' = 0) (y : X) : H.d x y = H.d x' y := by
  apply le_antisymm
  · have := H.d_triangle x x' y; linarith
  · have := H.d_triangle x' x y; rw [H.d_comm x' x] at this; linarith

theorem d_congr_right {y y' : X} (e : H.d y y' = 0) (x : X) : H.d x y = H.d x y' := by
  rw [H.d_comm, H.d_congr_left e, H.d_comm]

theorem d_o_act {k : SL2 𝕜} (hk : IsK k) (x : X) : H.d H.o (H.act k x) = H.d H.o x := by
  rw [← H.pt_rep x, H.act_pt, d_o_pt, d_o_pt, hk.disp_mul_left]

theorem meas_d_left (x : X) : Measurable (H.d x) := Measurable.of_uncurry_left H.meas_d

theorem meas_d_right (y : X) : Measurable fun x => H.d x y :=
  Measurable.of_uncurry_right H.meas_d

/-! ## Balls -/

def ball (x : X) (r : ℝ) : Set X := {y | H.d x y ≤ r}

theorem meas_ball (x : X) (r : ℝ) : MeasurableSet (H.ball x r) :=
  measurableSet_le (H.meas_d_left x) measurable_const

theorem preimage_ball (g : SL2 𝕜) (x : X) (r : ℝ) :
    H.act g ⁻¹' H.ball (H.act g x) r = H.ball x r := by
  ext y; simp [ball, d_act]

theorem vol_ball (x : X) (r : ℝ) : H.μ (H.ball x r) = H.μ (H.ball H.o r) := by
  rw [← H.pt_rep x, ← act_o, ← (H.pres (H.rep x)).measure_preimage
    (H.meas_ball _ r).nullMeasurableSet, preimage_ball]

theorem vol_ball_pos (x : X) {r : ℝ} (hr : 0 < r) : H.μ (H.ball x r) ≠ 0 := by
  rw [vol_ball]; exact H.vol_pos r hr

theorem vol_ball_ne_top (x : X) (r : ℝ) : H.μ (H.ball x r) ≠ ∞ := by
  rw [vol_ball]; exact H.vol_ne_top r

/-! ## Invariant and radial kernels -/

/-- Invariance of a kernel under the action. -/
def Inv (k : X → X → ℝ≥0∞) : Prop := ∀ g x y, k (H.act g x) (H.act g y) = k x y

/-- A radial kernel. -/
def radial (f : ℝ → ℝ≥0∞) (x y : X) : ℝ≥0∞ := f (H.d x y)

variable {H}

theorem Inv.comp {k l : X → X → ℝ≥0∞} (hk : H.Inv k) (hl : H.Inv l) :
    H.Inv (comp H.μ k l) := fun g => comp_inv _ (H.pres g) (hk g) (hl g)

theorem Inv.iter {k : X → X → ℝ≥0∞} (hk : H.Inv k) (n : ℕ) : H.Inv (iter H.μ k n) :=
  fun g => iter_inv _ (H.pres g) (hk g) n

theorem Inv.app {k : X → X → ℝ≥0∞} (hk : H.Inv k) (f : X → ℝ≥0∞) (g : SL2 𝕜) :
    app H.μ k f (H.pt g) = app H.μ k (fun y => f (H.act g y)) H.o := by
  rw [← act_o]; exact app_inv _ (H.pres g) (hk g) f _

theorem Inv.mass {k : X → X → ℝ≥0∞} (hk : H.Inv k) (x : X) :
    ∫⁻ y, k x y ∂H.μ = ∫⁻ y, k H.o y ∂H.μ := by
  rw [← app_one, ← app_one (x := H.o), ← H.pt_rep x, hk.app]

variable (H)

theorem inv_radial (f : ℝ → ℝ≥0∞) : H.Inv (H.radial f) := fun g x y => by
  simp only [radial, d_act]

theorem kmeas_radial {f : ℝ → ℝ≥0∞} (hf : Measurable f) : KMeas (H.radial f) :=
  hf.comp H.meas_d

theorem radial_symm (f : ℝ → ℝ≥0∞) (x y : X) : H.radial f x y = H.radial f y x := by
  simp only [radial, H.d_comm x y]

/-- The mass of `k x` on a set. -/
def massOn (k : X → X → ℝ≥0∞) (x : X) (S : Set X) : ℝ≥0∞ := ∫⁻ y in S, k x y ∂H.μ

variable {H}

theorem Inv.massOn {k : X → X → ℝ≥0∞} (hk : H.Inv k) (g : SL2 𝕜) (x : X) (S : Set X) :
    H.massOn k (H.act g x) S = H.massOn k x (H.act g ⁻¹' S) := by
  unfold Space.massOn
  rw [((H.pres g).restrict_preimage_emb (H.act g).measurableEmbedding S).lintegral_map_equiv
    (k (H.act g x)) (H.act g)]
  simp only [hk g]

theorem Inv.massOn_ball {k : X → X → ℝ≥0∞} (hk : H.Inv k) (g : SL2 𝕜) (x y : X) (r : ℝ) :
    H.massOn k (H.act g x) (H.ball (H.act g y) r) = H.massOn k x (H.ball y r) := by
  rw [hk.massOn, preimage_ball]

variable (H)

theorem ball_congr {x x' : X} (e : H.d x x' = 0) (r : ℝ) : H.ball x r = H.ball x' r := by
  ext y; simp only [ball, Set.mem_ofPred_eq, H.d_congr_left e]

variable {H}

/-- For a radial kernel the mass on a ball depends only on the distance to its center. -/
theorem massOn_radial_eq (f : ℝ → ℝ≥0∞) {c c' : X} (e : H.d H.o c = H.d H.o c') (r : ℝ) :
    H.massOn (H.radial f) H.o (H.ball c r) = H.massOn (H.radial f) H.o (H.ball c' r) := by
  rw [d_o, d_o] at e
  obtain ⟨k, hk, h⟩ := exists_isK_of_disp_eq e
  have h0 : H.d (H.act k H.o) H.o = 0 := by
    rw [act_o, H.d_comm, d_o_pt, disp_eq_zero_iff]; exact hk
  have h1 : H.d (H.act k c) c' = 0 := by
    rw [← H.pt_rep c, H.act_pt, d_pt_left]; exact h
  rw [← (H.inv_radial f).massOn_ball k, H.ball_congr h1]
  unfold massOn radial
  simp only [H.d_congr_left h0]

/-- An invariant kernel that depends only on the points is radial. -/
theorem Inv.eq_radial {k : X → X → ℝ≥0∞} (hk : H.Inv k)
    (hl : ∀ x x' y, H.d x x' = 0 → k x y = k x' y)
    (hr : ∀ x y y', H.d y y' = 0 → k x y = k x y') :
    k = H.radial fun t => k H.o (H.pt (transl t)) := by
  funext x y
  obtain ⟨g, h1, h2⟩ := exists_mul_of_hdist_eq (a := H.rep x) (b := H.rep y) (c := 1)
    (d := transl (H.d x y)) (by
      rw [hdist_one_left, disp_transl, abs_of_nonneg (H.d_nonneg x y), ← H.d_pt, H.pt_rep,
        H.pt_rep])
  rw [← H.d_pt, ← H.act_pt, H.pt_rep] at h1 h2
  rw [← hk g, hl _ _ _ h1, hr _ _ _ h2]; rfl

/-! ## The Lyapunov function on the space -/

variable (H)

/-- `rowC` on the space. -/
def rc (x : X) : ℝ := rowC (H.rep x)

theorem rc_pt (g : SL2 𝕜) : H.rc (H.pt g) = rowC g :=
  (rows_of_hdist_eq_zero (H.hdist_rep_pt g)).2.1

theorem rc_eq (x : X) :
    H.rc x = 2 * (cosh (H.d (H.pt (transl 1)) x) - exp (-1) * cosh (H.d H.o x)) /
      (exp 1 - exp (-1)) := by
  have hne : exp 1 - exp (-1) ≠ 0 := sub_ne_zero.2 (exp_lt_exp.2 (by norm_num)).ne'
  rw [d_pt_left, d_o, cosh_hdist, cosh_disp, eq_div_iff hne]
  simp only [rowA_transl, rowC_transl, rowB_transl, zero_mul, map_zero, sub_zero, frob, rc]
  generalize rowA (H.rep x) = a
  generalize rowC (H.rep x) = c
  rw [exp_neg]; field_simp; ring

theorem meas_rc : Measurable H.rc := by
  rw [show H.rc = _ from funext H.rc_eq]
  have h1 := H.meas_d_left (H.pt (transl 1))
  have h2 := H.meas_d_left H.o
  fun_prop

/-- The Lyapunov function on the space. -/
def phi (s : ℝ) (x : X) : ℝ≥0∞ := ENNReal.ofReal (H.rc x ^ (-s))

theorem phi_pt (s : ℝ) (g : SL2 𝕜) : H.phi s (H.pt g) = ENNReal.ofReal (lyap s g) := by
  rw [phi, rc_pt, lyap]

theorem meas_phi (s : ℝ) : Measurable (H.phi s) :=
  (H.meas_rc.pow_const _).ennreal_ofReal

theorem phi_o (s : ℝ) : H.phi s H.o = 1 := by simp [o, phi_pt]

end Space

end

end QuaternionKernel.Kernel
