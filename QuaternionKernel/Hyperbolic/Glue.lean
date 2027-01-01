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

public import QuaternionKernel.Hyperbolic.Mixed

/-!
# Convenience lemmas for the assembly of the walk on `HArch Q`
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real MeasureTheory NumberField
open scoped ENNReal

noncomputable section

namespace HInf

variable {ι : Type} {A : ι → Bool}

theorem d_def (x y : HInf A) (w : ι) : d x y w = hdist (lift x w) (lift y w) := rfl

theorem d_nonneg (x y : HInf A) (w : ι) : 0 ≤ d x y w := dist_nonneg

@[simp] theorem d_self (x : HInf A) (w : ι) : d x x w = 0 := dist_self (x w)

theorem d_comm (x y : HInf A) (w : ι) : d x y w = d y x w := dist_comm (x w) (y w)

theorem d_triangle (x y z : HInf A) (w : ι) : d x z w ≤ d x y w + d y z w := dist_triangle _ _ _

@[simp] theorem d_o_pt (g : GInf A) (w : ι) : d o (pt g) w = disp (g w) := Hyp.dist_o_pt _

@[simp] theorem hdist_lift_pt (g : GInf A) (w : ι) : hdist (lift (pt g) w) (g w) = 0 := by
  simp [lift, pt]

@[simp] theorem hdist_lift_smul (g : GInf A) (x : HInf A) (w : ι) :
    hdist (lift (g • x) w) (g w * lift x w) = 0 := by
  simp [lift, Hyp.smul_def]

theorem abs_lg_le_d {h g : GInf A} (H : InFlatTorus h g) (x : HInf A) (w : ι) :
    |lg h g w| ≤ d x (g • x) w := Hyp.abs_tlen_le_dist (H w).ne_zero (H w).eq _

theorem continuous_flat (h : GInf A) : Continuous (flat h) :=
  continuous_pi fun w => (Hyp.continuous_axis (h w)).comp (continuous_apply w)

variable [Fintype ι]

theorem d_le_dist (x y : HInf A) (w : ι) : d x y w ≤ dist x y := dist_le_pi_dist x y w

theorem setOf_dist_le_eq_box (x : HInf A) {r : ℝ} (hr : 0 ≤ r) :
    {y : HInf A | dist x y ≤ r} = box x fun _ => r := by
  ext y
  simp only [Set.mem_ofPred_eq, mem_box, dist_eq_le_iff hr, d_comm x y]

theorem measurableSet_dist_le (x : HInf A) (r : ℝ) : MeasurableSet {y : HInf A | dist x y ≤ r} :=
  measurableSet_le (measurable_const.dist measurable_id) measurable_const

theorem vol_dist_le_pos (x : HInf A) {r : ℝ} (hr : 0 < r) :
    0 < vol A {y : HInf A | dist x y ≤ r} := by
  rw [setOf_dist_le_eq_box x hr.le]; exact vol_box_pos x fun _ => hr

theorem vol_dist_le_ne_top (x : HInf A) (r : ℝ) : vol A {y : HInf A | dist x y ≤ r} ≠ ∞ := by
  refine ne_top_of_le_ne_top (vol_box_ne_top x fun _ => max r 0) (measure_mono fun y hy => ?_)
  rw [← setOf_dist_le_eq_box x (le_max_right r 0)]
  exact le_trans (show dist x y ≤ r from hy) (le_max_left _ _)

/-- Coarse connectedness with steps of any prescribed positive length. -/
theorem exists_chain_of_pos (x y : HInf A) {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (p : ℕ → HInf A), p 0 = x ∧ p n = y ∧ ∀ i < n, dist (p i) (p (i + 1)) ≤ c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x y / c)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg dist_nonneg hc.le) hn
  obtain ⟨p, h0, h1, hp⟩ := exists_chain_hInf x y (n := n) (by exact_mod_cast hn0)
  refine ⟨n, p, h0, h1, fun i hi => (hp i hi).trans ?_⟩
  rw [div_le_iff₀ hn0, mul_comm]; exact ((div_lt_iff₀ hc).1 hn).le

theorem reflTransGen_dist_le (x y : HInf A) {c : ℝ} (hc : 0 < c) :
    Relation.ReflTransGen (fun a b : HInf A => dist a b ≤ c) x y := by
  obtain ⟨n, p, rfl, rfl, hp⟩ := exists_chain_of_pos x y hc
  have : ∀ m ≤ n, Relation.ReflTransGen (fun a b : HInf A => dist a b ≤ c) (p 0) (p m) := by
    intro m
    induction m with
    | zero => exact fun _ => .refl
    | succ m ih => exact fun hm => (ih (Nat.le_of_succ_le hm)).tail (hp m hm)
  exact this n le_rfl

end HInf

/-! ## The action of `G(k)` -/

variable {Q : Alg}

@[simp] theorem smul_o_hArch (g : Q.G) : g • (HInf.o : HArch Q) = HInf.pt (toGArch Q g) :=
  HInf.smul_o _

theorem measurePreserving_smul_hArch (g : Q.G) :
    MeasurePreserving (g • · : HArch Q → HArch Q) (HInf.vol (archB Q)) (HInf.vol (archB Q)) :=
  HInf.measurePreserving_smul' _

instance : MeasurableConstSMul Q.G (HArch Q) := ⟨fun g => (measurePreserving_smul_hArch g).measurable⟩

instance : SMulInvariantMeasure Q.G (HArch Q) (HInf.vol (archB Q)) :=
  ⟨fun g _ hs => (measurePreserving_smul_hArch g).measure_preimage hs.nullMeasurableSet⟩

/-! ## Flats from complex roots -/

/-- A complex root of `Z² - t Z + 1` with `t` real and `‖τ‖ ≠ 1` is real. -/
theorem im_eq_zero_of_root {t : ℝ} {τ : ℂ} (hτ : τ ^ 2 - t * τ + 1 = 0) (h1 : ‖τ‖ ≠ 1) :
    τ.im = 0 := by
  have hre := congrArg Complex.re hτ
  have him := congrArg Complex.im hτ
  simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im] at hre him
  by_contra hne
  have h2 : 2 * τ.re - t = 0 :=
    (mul_eq_zero.1 (show τ.im * (2 * τ.re - t) = 0 by linear_combination him)).resolve_left hne
  have h3 : Complex.normSq τ = 1 := by
    rw [Complex.normSq_apply]; linear_combination -hre + τ.re * h2
  apply h1
  rw [Complex.norm_def, h3, sqrt_one]

theorem ArchF.exists_of_root : ∀ (c : Bool) (t : ArchF c) {τ : ℂ},
    τ ^ 2 - ArchF.toC c t * τ + 1 = 0 → ‖τ‖ ≠ 1 → ∃ u, ArchF.toC c u = τ
  | true, t, _, hτ, h1 => ⟨_, Complex.ext rfl (im_eq_zero_of_root (t := t) hτ h1).symm⟩
  | false, _, τ, _, _ => ⟨τ, rfl⟩

/-- A frame in which `g` has prescribed complex eigenvalues of modulus `≠ 1`. -/
theorem exists_flat_of_root {g : Q.G} (τ : Q.Inf → ℂ)
    (hτ : ∀ w, τ w ^ 2 - w.1.embedding g.tr * τ w + 1 = 0) (h1 : ∀ w, ‖τ w‖ ≠ 1) :
    ∃ h : GArch Q, HInf.InFlatTorus h (toGArch Q g) ∧
      (∀ w, HInf.lg h (toGArch Q g) w = 2 * log ‖τ w‖) ∧
      ∀ m : Q.G, m * g = g * m → HInf.InFlatTorus h (toGArch Q m) := by
  choose u hu using fun w => ArchF.exists_of_root _ (archEmb Q w g.tr)
    (by rw [toC_archEmb]; exact hτ w) (h1 w)
  have key : ∀ w, u w ≠ 0 ∧ u w ^ 2 ≠ 1 ∧ tr2 (toGArch Q g w) = u w + (u w)⁻¹ := fun w => by
    have hτw := hτ w
    have h0 : τ w ≠ 0 := fun e => by simp [e] at hτw
    have hn : ‖u w‖ = ‖τ w‖ := by rw [← ArchF.norm_toC, hu]
    refine ⟨fun e => h0 (by rw [← hu, e, map_zero]), fun e => h1 w ?_, ?_⟩
    · have := congrArg norm e
      rw [norm_pow, norm_one, hn] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    · apply ArchF.toC_injective
      rw [map_add, map_inv₀, hu, tr2_toGArch, toC_archEmb]
      field_simp
      linear_combination -hτw
  obtain ⟨h, H, he, hm⟩ := HInf.exists_flat_of_eig u (fun w => (key w).1) (fun w => (key w).2.1)
    fun w => (key w).2.2
  refine ⟨h, H, fun w => ?_, fun m e => hm _ (by rw [← map_mul, e, map_mul])⟩
  rw [HInf.lg, he, tlen, ← ArchF.norm_toC, hu]

/-- The complex eigenvalue of `g` in the frame `h` is a root of `Z² - tr(g) Z + 1`. -/
theorem root_of_inFlatTorus {h : GArch Q} {g : Q.G} (H : HInf.InFlatTorus h (toGArch Q g))
    (w : Q.Inf) : ∃ τ : ℂ, τ ^ 2 - w.1.embedding g.tr * τ + 1 = 0 ∧
      2 * log ‖τ‖ = HInf.lg h (toGArch Q g) w := by
  refine ⟨ArchF.toC _ (eig (h w) (toGArch Q g w)), ?_, by rw [ArchF.norm_toC]; rfl⟩
  have h0 := (map_ne_zero (ArchF.toC _)).2 (H w).ne_zero
  rw [← toC_archEmb, ← tr2_toGArch, (H w).tr2_eq, map_add, map_inv₀]
  linear_combination -mul_inv_cancel₀ h0

end

end QuaternionKernel.Hyperbolic
