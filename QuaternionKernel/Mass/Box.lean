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

public import Mathlib
public import QuaternionKernel.Mass.Window

/-!
# The box of Proposition 19 in `k ⊗ ℝ`

`cfg w = some R` at a place where `D` splits, with window `[R, R+1]`, and `cfg w = none` at a
real place where `D` ramifies. The box for `(A, c)` has center `σ_w(A/c²) ct_w` and radius
`|σ_w(A/c²)| rd_w`.
-/

@[expose] public section

namespace QuaternionKernel.Mass

set_option linter.unusedSectionVars false

open Real NumberField InfinitePlace Module

/-- Center and radius in the normalized coordinate. -/
noncomputable def ctOf : Option ℝ → ℝ
  | some R => ctr R
  | none => -1 / 2

noncomputable def rdOf : Option ℝ → ℝ
  | some R => rad R
  | none => 1 / 8

/-- The archimedean factor `exp(R/2)` of the scale. -/
noncomputable def scaleOf : Option ℝ → ℝ
  | some R => exp (R / 2)
  | none => 1

theorem rdOf_pos (o : Option ℝ) : 0 < rdOf o := by
  cases o
  · norm_num [rdOf]
  · exact rad_pos _

theorem scaleOf_pos (o : Option ℝ) : 0 < scaleOf o := by
  cases o
  · norm_num [scaleOf]
  · exact exp_pos _

theorem rdOf_bounds (o : Option ℝ) : scaleOf o / 32 ≤ rdOf o ∧ rdOf o ≤ scaleOf o := by
  cases o with
  | none => norm_num [scaleOf, rdOf]
  | some R =>
    obtain ⟨h1, h2⟩ := exp_quarter_bounds
    have h := four_mul_ctr R
    have := exp_pos (R / 2)
    simp only [scaleOf, rdOf, rad]
    constructor <;> nlinarith

/-- Membership at one place. -/
def InAt (o : Option ℝ) (ω : ℂ) : Prop := ‖ω - ctOf o‖ ≤ rdOf o

theorem inAt_some {R : ℝ} {ω : ℂ} : InAt (some R) ω ↔ InSplit R ω := Iff.rfl

theorem inAt_none {ω : ℝ} : InAt none ω ↔ InRam ω := by
  simp only [InAt, InRam, ctOf, rdOf]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  ring_nf

theorem InAt.bounds {o : Option ℝ} {ω : ℂ} (h : InAt o ω)
    (hR : ∀ R, o = some R → 20 ≤ R) (hre : o = none → (ω.re : ℂ) = ω) :
    (3 * rdOf o ≤ ‖ω‖ ∧ ‖ω‖ ≤ 10 * rdOf o) ∧
      (3 * rdOf o ≤ ‖1 + ω‖ ∧ ‖1 + ω‖ ≤ 10 * rdOf o) := by
  cases o with
  | some R =>
    have hr := hundred_le_rad (hR R rfl)
    obtain ⟨a, b⟩ := (inAt_some.1 h).norm_bounds
    obtain ⟨c, d⟩ := (inAt_some.1 h).norm_one_add_bounds (by linarith)
    simp only [rdOf]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, d⟩
  | none =>
    rw [← hre rfl] at h ⊢
    obtain ⟨a, b, c, d⟩ := (inAt_none.1 h).norm_bounds
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [rdOf]
    exact ⟨⟨a, by linarith⟩, c, by linarith⟩

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute norm of an element of `K`. -/
noncomputable def nm (x : K) : ℝ := ∏ w : InfinitePlace K, w x ^ mult w

theorem nm_eq (x : K) : nm x = |((_root_.Algebra.norm ℚ x : ℚ) : ℝ)| := by
  rw [nm, prod_eq_abs_norm, Rat.cast_abs]

theorem nm_mul (x y : K) : nm (x * y) = nm x * nm y := by
  simp only [nm, map_mul, mul_pow, Finset.prod_mul_distrib]

theorem nm_pow (x : K) (n : ℕ) : nm (x ^ n) = nm x ^ n := by
  simp only [nm, map_pow, ← Finset.prod_pow, ← pow_mul, mul_comm]

theorem nm_nonneg (x : K) : 0 ≤ nm x := Finset.prod_nonneg fun _ _ => by positivity

theorem nm_pos {x : K} (hx : x ≠ 0) : 0 < nm x :=
  Finset.prod_pos fun w _ => pow_pos (pos_iff (w := w) |>.2 hx) _

theorem prod_const_mult (a : ℝ) :
    ∏ w : InfinitePlace K, a ^ mult w = a ^ finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]

/-- Two-sided comparison of weighted products. -/
theorem prod_between {f g : InfinitePlace K → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hg : ∀ w, 0 ≤ g w) (h : ∀ w, a * g w ≤ f w ∧ f w ≤ b * g w) :
    a ^ finrank ℚ K * ∏ w, g w ^ mult w ≤ ∏ w, f w ^ mult w ∧
      ∏ w, f w ^ mult w ≤ b ^ finrank ℚ K * ∏ w, g w ^ mult w := by
  rw [← prod_const_mult (K := K), ← prod_const_mult (K := K), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  simp only [← mul_pow]
  have h0 : ∀ w, 0 ≤ a * g w := fun w => mul_nonneg ha (hg w)
  have h1 : ∀ w, 0 ≤ f w := fun w => (h0 w).trans (h w).1
  constructor
  · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h0 w) _)
      fun w _ => pow_le_pow_left₀ (h0 w) (h w).1 _
  · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h1 w) _)
      fun w _ => pow_le_pow_left₀ (h1 w) (h w).2 _

/-- The box attached to `(A, c)` and a configuration of archimedean places. -/
structure Box (K : Type*) [Field K] where
  A : K
  c : K
  cfg : InfinitePlace K → Option ℝ
  A_ne : A ≠ 0
  c_ne : c ≠ 0
  large : ∀ w R, cfg w = some R → 20 ≤ R
  real : ∀ w, cfg w = none → IsReal w

namespace Box

variable (B : Box K)

/-- `γ = A / c²`. -/
noncomputable def ga : K := B.A / B.c ^ 2

/-- Center of the box at `w`. -/
noncomputable def center (w : InfinitePlace K) : ℂ := w.embedding B.ga * ctOf (B.cfg w)

/-- Radius of the box at `w`. -/
noncomputable def radius (w : InfinitePlace K) : ℝ := w B.ga * rdOf (B.cfg w)

/-- `ω = c² z / A`. -/
noncomputable def om (z : K) : K := B.c ^ 2 * z / B.A

/-- `h = A + c² z`. -/
def h (z : K) : K := B.A + B.c ^ 2 * z

/-- `F = z h`. -/
def F (z : K) : K := z * B.h z

/-- The trace of `t`. -/
noncomputable def tr (z : K) : K := 2 + 4 * B.c ^ 2 * z / B.A

/-- Membership in the box. -/
def Mem (z : K) : Prop := ∀ w, ‖w.embedding z - B.center w‖ ≤ B.radius w

/-- The volume proxy `∏ λ_w^{e_w}`. -/
noncomputable def vol : ℝ := ∏ w, B.radius w ^ mult w

/-- `∏_{w ∈ Inf} exp(e_w R_w / 2)`. -/
noncomputable def arch : ℝ := ∏ w, scaleOf (B.cfg w) ^ mult w

/-- The product of the normalized radii. -/
noncomputable def rprod : ℝ := ∏ w, rdOf (B.cfg w) ^ mult w

theorem ga_ne : B.ga ≠ 0 := div_ne_zero B.A_ne (pow_ne_zero _ B.c_ne)

theorem radius_pos (w : InfinitePlace K) : 0 < B.radius w :=
  mul_pos (pos_iff.2 B.ga_ne) (rdOf_pos _)

theorem arch_pos : 0 < B.arch := Finset.prod_pos fun _ _ => pow_pos (scaleOf_pos _) _

theorem rprod_pos : 0 < B.rprod := Finset.prod_pos fun _ _ => pow_pos (rdOf_pos _) _

theorem z_eq (z : K) : B.ga * B.om z = z := by
  have := B.A_ne; have := B.c_ne
  unfold ga om; field_simp

theorem h_eq (z : K) : B.h z = B.A * (1 + B.om z) := by
  have := B.A_ne
  unfold h om; field_simp

theorem tr_eq (z : K) : B.tr z = 2 + 4 * B.om z := by
  unfold tr om; ring

theorem F_eq (z : K) : B.F z = B.ga * B.A * (B.om z * (1 + B.om z)) := by
  rw [F, h_eq]
  linear_combination (-(B.A * (1 + B.om z))) * B.z_eq z

theorem om_injective : Function.Injective B.om := fun x y hxy => by
  rw [← B.z_eq x, hxy, B.z_eq]

theorem tr_injective : Function.Injective B.tr := fun x y hxy => by
  rw [tr_eq, tr_eq] at hxy
  exact B.om_injective (by linear_combination hxy / 4)

variable {B}

theorem Mem.inAt {z : K} (hz : B.Mem z) (w : InfinitePlace K) :
    InAt (B.cfg w) (w.embedding (B.om z)) := by
  have h := hz w
  have hg : 0 < w B.ga := pos_iff.2 B.ga_ne
  rw [← B.z_eq z, map_mul, center, ← mul_sub, norm_mul, norm_embedding_eq, radius] at h
  exact le_of_mul_le_mul_left h hg

theorem mem_of_inAt {z : K} (hz : ∀ w, InAt (B.cfg w) (w.embedding (B.om z))) : B.Mem z := by
  intro w
  have hg : 0 < w B.ga := pos_iff.2 B.ga_ne
  rw [← B.z_eq z, map_mul, center, ← mul_sub, norm_mul, norm_embedding_eq, radius]
  exact mul_le_mul_of_nonneg_left (hz w) hg.le

theorem Mem.bounds {z : K} (hz : B.Mem z) (w : InfinitePlace K) :
    (3 * rdOf (B.cfg w) ≤ w (B.om z) ∧ w (B.om z) ≤ 10 * rdOf (B.cfg w)) ∧
      (3 * rdOf (B.cfg w) ≤ w (1 + B.om z) ∧ w (1 + B.om z) ≤ 10 * rdOf (B.cfg w)) := by
  rw [← norm_embedding_eq, ← norm_embedding_eq, map_add, map_one]
  refine (hz.inAt w).bounds (B.large w) fun hn => ?_
  rw [← embedding_of_isReal_apply (B.real w hn), Complex.ofReal_re]

/-- The window condition at every split place, for either root. -/
theorem Mem.window {z : K} (hz : B.Mem z) {w : InfinitePlace K} {R : ℝ}
    (hw : B.cfg w = some R) {τ : ℂ} (hτ : τ ^ 2 - w.embedding (B.tr z) * τ + 1 = 0) :
    R ≤ |2 * log ‖τ‖| ∧ |2 * log ‖τ‖| ≤ R + 1 := by
  have h := hz.inAt w
  rw [hw] at h
  rw [tr_eq] at hτ
  simp only [map_add, map_mul, map_ofNat] at hτ
  exact InSplit.abs_window (B.large w R hw) h hτ

/-- At a ramified real place `F` is negative. -/
theorem Mem.F_neg {z : K} (hz : B.Mem z) {w : InfinitePlace K} (hw : B.cfg w = none)
    (hr : IsReal w) : embedding_of_isReal hr (B.F z) < 0 := by
  have h := hz.inAt w
  rw [hw, ← embedding_of_isReal_apply hr] at h
  have := (inAt_none.1 h).neg
  have hA : embedding_of_isReal hr B.A ≠ 0 := (map_ne_zero _).2 B.A_ne
  have hc : embedding_of_isReal hr B.c ≠ 0 := (map_ne_zero _).2 B.c_ne
  rw [F_eq, ga]
  simp only [map_mul, map_add, map_one, map_div₀, map_pow]
  exact mul_neg_of_pos_of_neg (by rw [div_mul_eq_mul_div, ← sq]; positivity) this

/-- At a split real place `F` is positive. -/
theorem Mem.F_pos {z : K} (hz : B.Mem z) {w : InfinitePlace K} {R : ℝ}
    (hw : B.cfg w = some R) (hr : IsReal w) : 0 < embedding_of_isReal hr (B.F z) := by
  have h := hz.inAt w
  rw [hw, ← embedding_of_isReal_apply hr] at h
  have := (InSplit.pos h).2
  have hA : embedding_of_isReal hr B.A ≠ 0 := (map_ne_zero _).2 B.A_ne
  have hc : embedding_of_isReal hr B.c ≠ 0 := (map_ne_zero _).2 B.c_ne
  rw [F_eq, ga]
  simp only [map_mul, map_add, map_one, map_div₀, map_pow]
  exact mul_pos (by rw [div_mul_eq_mul_div, ← sq]; positivity) this

variable (B)

theorem nm_ga : nm B.ga * nm B.c ^ 2 = nm B.A := by
  rw [← nm_pow, ← nm_mul, ga, div_mul_cancel₀ _ (pow_ne_zero _ B.c_ne)]

theorem vol_eq : B.vol = nm B.ga * B.rprod := by
  simp only [vol, nm, rprod, radius, mul_pow, Finset.prod_mul_distrib]

theorem vol_pos : 0 < B.vol := by
  rw [vol_eq]; exact mul_pos (nm_pos B.ga_ne) B.rprod_pos

theorem rprod_bounds :
    (1 / 32) ^ finrank ℚ K * B.arch ≤ B.rprod ∧ B.rprod ≤ B.arch := by
  have := prod_between (K := K) (f := fun w => rdOf (B.cfg w)) (g := fun w => scaleOf (B.cfg w))
    (a := 1 / 32) (b := 1) (by norm_num) (fun _ => (scaleOf_pos _).le) fun w => by
      obtain ⟨h1, h2⟩ := rdOf_bounds (B.cfg w)
      constructor <;> linarith
  simpa [rprod, arch] using this

/-- `vol ≍ Nm(A) arch / Nm(c)²`. -/
theorem vol_bounds :
    (1 / 32) ^ finrank ℚ K * (nm B.A * B.arch) ≤ B.vol * nm B.c ^ 2 ∧
      B.vol * nm B.c ^ 2 ≤ nm B.A * B.arch := by
  obtain ⟨h1, h2⟩ := B.rprod_bounds
  have hA := nm_nonneg B.A
  rw [vol_eq, ← B.nm_ga]
  constructor
  · calc _ = nm B.ga * ((1 / 32) ^ finrank ℚ K * B.arch) * nm B.c ^ 2 := by ring
      _ ≤ _ := by have := nm_nonneg B.ga; gcongr
  · calc _ ≤ nm B.ga * B.arch * nm B.c ^ 2 := by have := nm_nonneg B.ga; gcongr
      _ = _ := by ring

variable {B}

theorem Mem.nm_om {z : K} (hz : B.Mem z) :
    3 ^ finrank ℚ K * B.rprod ≤ nm (B.om z) ∧ nm (B.om z) ≤ 10 ^ finrank ℚ K * B.rprod :=
  prod_between (by norm_num) (fun _ => (rdOf_pos _).le) fun w => (hz.bounds w).1

theorem Mem.nm_one_add {z : K} (hz : B.Mem z) :
    3 ^ finrank ℚ K * B.rprod ≤ nm (1 + B.om z) ∧
      nm (1 + B.om z) ≤ 10 ^ finrank ℚ K * B.rprod :=
  prod_between (by norm_num) (fun _ => (rdOf_pos _).le) fun w => (hz.bounds w).2

/-- `Nm(z) ≍ vol`. -/
theorem Mem.nm_z {z : K} (hz : B.Mem z) :
    3 ^ finrank ℚ K * B.vol ≤ nm z ∧ nm z ≤ 10 ^ finrank ℚ K * B.vol := by
  obtain ⟨h1, h2⟩ := hz.nm_om
  have := nm_nonneg B.ga
  rw [vol_eq]
  rw [show nm z = nm B.ga * nm (B.om z) by rw [← nm_mul, B.z_eq]]
  constructor
  · calc _ = nm B.ga * (3 ^ finrank ℚ K * B.rprod) := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ nm B.ga * (10 ^ finrank ℚ K * B.rprod) := by gcongr
      _ = _ := by ring

/-- `Nm(h) ≍ Nm(A) arch`. -/
theorem Mem.nm_h {z : K} (hz : B.Mem z) :
    (1 / 32) ^ finrank ℚ K * (nm B.A * B.arch) ≤ nm (B.h z) ∧
      nm (B.h z) ≤ 10 ^ finrank ℚ K * (nm B.A * B.arch) := by
  obtain ⟨h1, h2⟩ := hz.nm_one_add
  obtain ⟨h3, h4⟩ := B.rprod_bounds
  have := nm_nonneg B.A
  have := B.rprod_pos
  have h5 : B.rprod ≤ nm (1 + B.om z) :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) h1
  rw [h_eq, nm_mul]
  constructor
  · calc _ = nm B.A * ((1 / 32) ^ finrank ℚ K * B.arch) := by ring
      _ ≤ _ := by gcongr; exact h3.trans h5
  · calc _ ≤ nm B.A * (10 ^ finrank ℚ K * B.arch) := by gcongr; exact h2.trans (by gcongr)
      _ = _ := by ring

/-- `Nm(F) ≍ (Nm(A) arch)² / Nm(c)²`. -/
theorem Mem.nm_F {z : K} (hz : B.Mem z) :
    (1 / 32) ^ (2 * finrank ℚ K) * (nm B.A * B.arch) ^ 2 ≤ nm (B.F z) * nm B.c ^ 2 ∧
      nm (B.F z) * nm B.c ^ 2 ≤ 100 ^ finrank ℚ K * (nm B.A * B.arch) ^ 2 := by
  obtain ⟨h1, h2⟩ := hz.nm_z
  obtain ⟨h3, h4⟩ := hz.nm_h
  obtain ⟨h5, h6⟩ := B.vol_bounds
  have := B.vol_pos
  have := nm_nonneg B.A
  have := B.arch_pos
  have := nm_nonneg (B.h z)
  have := nm_nonneg B.c
  have h7 : B.vol ≤ nm z :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) h1
  rw [F, nm_mul]
  constructor
  · calc _ = ((1 / 32) ^ finrank ℚ K * (nm B.A * B.arch)) *
          ((1 / 32) ^ finrank ℚ K * (nm B.A * B.arch)) := by ring
      _ ≤ (B.vol * nm B.c ^ 2) * nm (B.h z) := by gcongr
      _ ≤ (nm z * nm B.c ^ 2) * nm (B.h z) := by gcongr
      _ = _ := by ring
  · have h8 : nm z * nm B.c ^ 2 ≤ 10 ^ finrank ℚ K * (B.vol * nm B.c ^ 2) := by
      rw [← mul_assoc]; gcongr
    calc _ = (nm z * nm B.c ^ 2) * nm (B.h z) := by ring
      _ ≤ (10 ^ finrank ℚ K * (B.vol * nm B.c ^ 2)) *
          (10 ^ finrank ℚ K * (nm B.A * B.arch)) := by gcongr
      _ ≤ (10 ^ finrank ℚ K * (nm B.A * B.arch)) *
          (10 ^ finrank ℚ K * (nm B.A * B.arch)) := by gcongr
      _ = _ := by rw [show (100 : ℝ) = 10 * 10 by norm_num, mul_pow]; ring

/-- Two values of `F` on the box have comparable absolute values at every place. -/
theorem Mem.ratio_le {z z' : K} (hz : B.Mem z) (hz' : B.Mem z') (w : InfinitePlace K) :
    w (B.F z') ≤ 16 * w (B.F z) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz.bounds w
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hz'.bounds w
  have := rdOf_pos (B.cfg w)
  simp only [F_eq, map_mul]
  have h1 : w (B.om z') * w (1 + B.om z') ≤ 16 * (w (B.om z) * w (1 + B.om z)) := by
    calc _ ≤ (10 * rdOf (B.cfg w)) * (10 * rdOf (B.cfg w)) := by gcongr
      _ ≤ 16 * ((3 * rdOf (B.cfg w)) * (3 * rdOf (B.cfg w))) := by nlinarith
      _ ≤ _ := by gcongr
  calc _ ≤ w B.ga * w B.A * (16 * (w (B.om z) * w (1 + B.om z))) := by gcongr
    _ = _ := by ring

theorem Mem.F_ne {z : K} (hz : B.Mem z) : B.F z ≠ 0 := by
  intro h0
  have h1 := hz.nm_F.1
  have h2 : nm (0 : K) = 0 := by rw [nm_eq]; simp
  rw [h0, h2, zero_mul] at h1
  have := nm_pos B.A_ne
  have := B.arch_pos
  have : 0 < (1 / 32 : ℝ) ^ (2 * finrank ℚ K) * (nm B.A * B.arch) ^ 2 := by positivity
  linarith

end Box

end QuaternionKernel.Mass
