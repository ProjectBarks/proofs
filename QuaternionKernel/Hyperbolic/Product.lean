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

public import QuaternionKernel.Hyperbolic.Torus

/-!
# Products of hyperbolic spaces over a finite family of archimedean fields
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real MeasureTheory
open scoped ENNReal

noncomputable section

/-! ## Eigenvalues from a large trace -/

section Root

variable {𝕜 : Type} [RCLike 𝕜]

/-- Every element of `𝕜` of norm `> 0` that is real and positive, or any element when
`𝕜` is complex, has a square root. -/
theorem exists_sq_eq (x : 𝕜) (hx : (I : 𝕜) = 0 → 0 ≤ re x) : ∃ d : 𝕜, d ^ 2 = x := by
  rcases I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · refine ⟨(√(re x) : ℝ), ?_⟩
    rw [← ofReal_pow, sq_sqrt (hx hI)]
    conv_rhs => rw [← re_add_im x, hI]
    simp
  · have hI2 : (I : 𝕜) ^ 2 = -1 := by
      rw [sq, I_mul_I_of_ne_zero]; intro h; rw [h] at hI; simp at hI
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((re x : ℂ) + im x * Complex.I) (n := 2) two_pos
    have h1 := congrArg Complex.re hc
    have h2 := congrArg Complex.im hc
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
    refine ⟨(c.re : 𝕜) + c.im * I, ?_⟩
    have e1 : re x = c.re * c.re - c.im * c.im := by linarith
    have e2 : im x = 2 * c.re * c.im := by linarith
    conv_rhs => rw [← re_add_im x, e1, e2]
    push_cast
    linear_combination ((c.im : ℝ) : 𝕜) ^ 2 * hI2

/-- An element whose trace has norm `> 2` has two distinct eigenvalues in `𝕜`. -/
theorem exists_root_of_two_lt {τ : 𝕜} (hτ : 2 < ‖τ‖) :
    ∃ u : 𝕜, u ≠ 0 ∧ u ^ 2 ≠ 1 ∧ τ = u + u⁻¹ := by
  obtain ⟨d, hd⟩ := exists_sq_eq (τ ^ 2 - 4) fun hI => by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, τ = t := ⟨re τ, by conv_lhs => rw [← re_add_im τ, hI]
                                                  simp⟩
    have hτ : 2 < |t| := by simpa using hτ
    rw [show (t : 𝕜) ^ 2 - 4 = ((t ^ 2 - 4 : ℝ) : 𝕜) by push_cast; rfl, ofReal_re]
    nlinarith [sq_abs t]
  refine exists_root_of_sq (d := d) ?_ two_ne_zero hd
  rintro rfl
  have : τ ^ 2 = 2 ^ 2 := by linear_combination -hd
  have := congrArg norm this
  rw [norm_pow, norm_pow] at this
  have h2 : ‖(2 : 𝕜)‖ = 2 := by simp
  rw [h2] at this
  nlinarith

theorem exists_frame_of_two_lt {g : SL2 𝕜} (hg : 2 < ‖tr2 g‖) :
    ∃ h : SL2 𝕜, InTorus h g ∧ ∀ m, m * g = g * m → InTorus h m := by
  obtain ⟨u, hu, h2, htr⟩ := exists_root_of_two_lt hg
  obtain ⟨h, H, -, hm⟩ := exists_frame hu h2 htr
  exact ⟨h, H, hm⟩

end Root

/-! ## Archimedean fields indexed by a boolean -/

/-- `ℝ` for `true`, `ℂ` for `false`. -/
def ArchF : Bool → Type
  | true => ℝ
  | false => ℂ

/-- The `RCLike` structure of `ArchF b`, passed on through a subclass. -/
class ArchRC (K : Type) extends RCLike K

@[instance_reducible] def instRCLikeArchF : ∀ b, RCLike (ArchF b)
  | true => inferInstanceAs (RCLike ℝ)
  | false => inferInstanceAs (RCLike ℂ)

instance (b : Bool) : ArchRC (ArchF b) := @ArchRC.mk _ (instRCLikeArchF b)

@[simp] theorem growth_archF_true : growth (ArchF true) = 1 := growth_real
@[simp] theorem growth_archF_false : growth (ArchF false) = 2 := growth_complex

variable {ι : Type} (A : ι → Bool)

/-- The product group `∏ SL(2, k_w)`. -/
abbrev GInf : Type := ∀ w, SL2 (ArchF (A w))

/-- The product of hyperbolic spaces `∏ H_w`. -/
abbrev HInf : Type := ∀ w, Hyp (ArchF (A w))

namespace HInf

variable {A}

/-- The origin. -/
def o : HInf A := fun _ => Hyp.o

/-- The point `g • o`. -/
def pt (g : GInf A) : HInf A := fun w => Hyp.pt (g w)

/-- A representative. -/
def lift (x : HInf A) : GInf A := fun w => (x w).lift

@[simp] theorem smul_apply (g : GInf A) (x : HInf A) (w : ι) : (g • x) w = g w • x w := rfl

@[simp] theorem smul_pt (g h : GInf A) : g • pt h = pt (g * h) := funext fun _ => Hyp.smul_pt _ _

@[simp] theorem pt_lift (x : HInf A) : pt (lift x) = x := funext fun _ => Hyp.pt_lift _

@[simp] theorem smul_o (g : GInf A) : g • (o : HInf A) = pt g := funext fun _ => Hyp.smul_o _

/-- Distance in the factor `w`. -/
def d (x y : HInf A) (w : ι) : ℝ := dist (x w) (y w)

@[simp] theorem d_smul (g : GInf A) (x y : HInf A) (w : ι) : d (g • x) (g • y) w = d x y w :=
  Hyp.dist_smul_smul _ _ _

@[simp] theorem d_pt (g h : GInf A) (w : ι) : d (pt g) (pt h) w = hdist (g w) (h w) :=
  Hyp.dist_pt _ _

/-- The box `{y | ∀ w, d x y w ≤ r w}`. -/
def box (x : HInf A) (r : ι → ℝ) : Set (HInf A) := Set.univ.pi fun w => Metric.closedBall (x w) (r w)

@[simp] theorem mem_box {x y : HInf A} {r : ι → ℝ} : y ∈ box x r ↔ ∀ w, d y x w ≤ r w := by
  simp [box, d]

theorem measurableSet_box [Countable ι] (x : HInf A) (r : ι → ℝ) : MeasurableSet (box x r) :=
  MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet

/-! ### Flats -/

/-- The flat of the torus diagonalized by `h`. -/
def flat (h : GInf A) (p : ι → ℝ) : HInf A := fun w => Hyp.axis (h w) (p w)

/-- The translation vector of `g` along `flat h`. -/
def lg (h g : GInf A) : ι → ℝ := fun w => tlen (eig (h w) (g w))

/-- `g` lies in the torus diagonalized by `h`. -/
def InFlatTorus (h g : GInf A) : Prop := ∀ w, InTorus (h w) (g w)

@[simp] theorem d_flat (h : GInf A) (p q : ι → ℝ) (w : ι) :
    d (flat h p) (flat h q) w = |q w - p w| := Hyp.dist_axis _ _ _

theorem smul_flat {h g : GInf A} (H : InFlatTorus h g) (p : ι → ℝ) :
    g • flat h p = flat h (p + lg h g) := funext fun w => Hyp.smul_axis_of_inTorus (H w) _

theorem lg_mul {h g g' : GInf A} (H : InFlatTorus h g) (H' : InFlatTorus h g') :
    lg h (g * g') = lg h g + lg h g' := funext fun w => by
  simp only [lg, Pi.mul_apply, Pi.add_apply]
  rw [(H w).eig_mul (H' w), tlen_mul (H w).ne_zero (H' w).ne_zero]

@[simp] theorem lg_one (h : GInf A) : lg h 1 = 0 := funext fun w => by simp [lg]

/-- Displacement near the flat. -/
theorem d_smul_near_flat {h g : GInf A} (H : InFlatTorus h g) {x : HInf A} {p : ι → ℝ} {ρ : ℝ}
    (hx : ∀ w, d x (flat h p) w ≤ ρ) (w : ι) :
    |lg h g w| ≤ d x (g • x) w ∧ d x (g • x) w ≤ |lg h g w| + 2 * ρ :=
  Hyp.dist_smul_of_inTorus (H w) (hx w)

/-- A frame for the centralizer of an element with large trace in every factor. -/
theorem exists_flat {g : GInf A} (hg : ∀ w, 2 < ‖tr2 (g w)‖) :
    ∃ h : GInf A, InFlatTorus h g ∧ ∀ m : GInf A, m * g = g * m → InFlatTorus h m := by
  choose h H hm using fun w => exists_frame_of_two_lt (hg w)
  exact ⟨h, H, fun m e w => hm w _ (congrFun e w)⟩

/-- A frame in which `g` has prescribed eigenvalues. -/
theorem exists_flat_of_eig {g : GInf A} (u : ∀ w, (ArchF (A w))) (hu : ∀ w, u w ≠ 0)
    (h2 : ∀ w, u w ^ 2 ≠ 1) (htr : ∀ w, tr2 (g w) = u w + (u w)⁻¹) :
    ∃ h : GInf A, InFlatTorus h g ∧ (∀ w, eig (h w) (g w) = u w) ∧
      ∀ m : GInf A, m * g = g * m → InFlatTorus h m := by
  choose h H he hm using fun w => exists_frame (hu w) (h2 w) (htr w)
  exact ⟨h, H, he, fun m e w => hm w _ (congrFun e w)⟩

/-! ### Measure -/

variable [Fintype ι]

theorem dist_eq_le_iff {x y : HInf A} {r : ℝ} (hr : 0 ≤ r) : dist x y ≤ r ↔ ∀ w, d x y w ≤ r :=
  dist_pi_le_iff hr

@[simp] theorem dist_smul (g : GInf A) (x y : HInf A) : dist (g • x) (g • y) = dist x y :=
  le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun w => (d_smul g x y w).trans_le (dist_le_pi_dist x y w))
    ((dist_pi_le_iff dist_nonneg).2 fun w => (d_smul g x y w).symm.trans_le
      (dist_le_pi_dist (g • x) (g • y) w))


/-- The product measure. -/
def vol (A : ι → Bool) : Measure (HInf A) := Measure.pi fun w => Hyp.vol (ArchF (A w))

instance : SigmaFinite (vol A) := by unfold vol; infer_instance

theorem vol_box (x : HInf A) (r : ι → ℝ) :
    vol A (box x r) = ∏ w, Hyp.vol (ArchF (A w)) (Metric.closedBall (x w) (r w)) :=
  Measure.pi_pi _ _

theorem vol_box_pos (x : HInf A) {r : ι → ℝ} (hr : ∀ w, 0 < r w) : 0 < vol A (box x r) := by
  rw [vol_box]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun w _ => (Hyp.vol_closedBall_pos _ (hr w)).ne')

theorem vol_box_ne_top (x : HInf A) (r : ι → ℝ) : vol A (box x r) ≠ ∞ := by
  rw [vol_box]; exact ENNReal.prod_ne_top fun w _ => Hyp.vol_closedBall_ne_top _ _

theorem measurePreserving_smul' (g : GInf A) : MeasurePreserving (g • · : HInf A → HInf A) (vol A) (vol A) :=
  measurePreserving_pi _ _ fun w => measurePreserving_smul (g w) (Hyp.vol (ArchF (A w)))

instance : SMulInvariantMeasure (GInf A) (HInf A) (vol A) :=
  ⟨fun g _ hs => (measurePreserving_smul' g).measure_preimage hs.nullMeasurableSet⟩

end HInf

end

end QuaternionKernel.Hyperbolic
