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

public import TernaryKernel.Decay.Plane
public import TernaryKernel.Decay.Mautner

/-! # Decay of matrix coefficients of `SL₃` over a `p`-adic field -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Dc

open scoped RealInnerProductSpace
open Finset Filter Topology Loc Avg

noncomputable section

/-! ### Displacements -/

namespace Rep

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Rep G E)

/-- The displacement `‖g x - x‖`. -/
def dn (g : G) (x : E) : ℝ := ‖ρ.act g x - x‖

theorem dn_mul_le (g h : G) (x : E) : ρ.dn (g * h) x ≤ ρ.dn g x + ρ.dn h x := by
  unfold dn
  rw [act_mul, ← ρ.norm_act g (ρ.act h x - x), map_sub, add_comm]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem dn_inv (g : G) (x : E) : ρ.dn g⁻¹ x = ρ.dn g x := by
  unfold dn; rw [← ρ.norm_act g, map_sub, act_act_inv, norm_sub_rev]

theorem dn_le (g : G) (x y : E) : ρ.dn g x ≤ ρ.dn g y + 2 * ‖x - y‖ := by
  unfold dn
  have e : ρ.act g x - x = (ρ.act g y - y) + (ρ.act g (x - y) - (x - y)) := by
    rw [map_sub]; abel
  rw [e]
  have := norm_sub_le (ρ.act g (x - y)) (x - y)
  rw [norm_act] at this
  linarith [norm_add_le (ρ.act g y - y) (ρ.act g (x - y) - (x - y))]

/-- Vectors almost fixed by a finite set are small. -/
def Gap : Prop := ∃ (T : Finset G) (C : ℝ), ∀ (y : E) (ε : ℝ), 0 ≤ ε →
  (∀ g ∈ T, ρ.dn g y ≤ ε) → ‖y‖ ≤ C * ε

end Rep

/-! ### The plane in `SL₃` -/

section col
variable {F : Type*} [Field F]

/-- `[[1, a, 0], [0, 1, 0], [0, b, 1]]`. -/
def col (w : F × F) : SL3 F := ⟨!![1, w.1, 0; 0, 1, 0; 0, w.2, 1], by simp [Matrix.det_fin_three]⟩

@[simp] theorem mat_col (w : F × F) : mat (col w) = !![1, w.1, 0; 0, 1, 0; 0, w.2, 1] := rfl

theorem col_add (v w : F × F) : col (v + w) = col v * col w := by
  apply sl_ext; simp [Matrix.mul_fin_three, add_comm]

theorem col_zero : col (0 : F × F) = 1 := by
  apply sl_ext; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem col_eq_tv (w : F × F) :
    col w = tv (i := 0) (j := 1) (by decide) w.1 * tv (i := 2) (j := 1) (by decide) w.2 := by
  apply sl_ext; ext i j
  rw [mat_mul, tv_mul_apply, tv_apply]
  fin_cases i <;> fin_cases j <;> simp [tv_apply]

theorem col_left (c : F) : col (c, 0) = tv (i := 0) (j := 1) (by decide) c := by
  rw [col_eq_tv]; simp

/-- `col` as a homomorphism. -/
def colHom : Multiplicative (F × F) →* SL3 F where
  toFun w := col w.toAdd
  map_one' := col_zero
  map_mul' := col_add

@[simp] theorem colHom_apply (w : F × F) : colHom (.ofAdd w) = col w := rfl

theorem mat_tv20 (s : F) : mat (tv (i := 2) (j := 0) (by decide) s) = !![1, 0, 0; 0, 1, 0; s, 0, 1] := by
  ext i j; rw [tv_apply]; fin_cases i <;> fin_cases j <;> simp

theorem mat_tv02 (s : F) : mat (tv (i := 0) (j := 2) (by decide) s) = !![1, 0, s; 0, 1, 0; 0, 0, 1] := by
  ext i j; rw [tv_apply]; fin_cases i <;> fin_cases j <;> simp

/-- `diag(p^{-J}, 1, p^J)`. -/
def dil (K : Loc F) (J : ℕ) : SL3 F :=
  dg ![K.pw (-J), 1, K.pw J] (by simp [← pw_add, pw_zero])

theorem mat_dil (K : Loc F) (J : ℕ) :
    mat (dil K J) = !![(K.p : F)⁻¹ ^ J, 0, 0; 0, 1, 0; 0, 0, (K.p : F) ^ J] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dil, pw]

/-- The shear data in `SL₃(F)`. -/
def shears (K : Loc F) : Shears K (SL3 F) where
  v := colHom
  s₀ := tv (i := 2) (j := 0) (by decide)
  s₁ := tv (i := 0) (j := 2) (by decide)
  d := dil K
  h₀ s w := by
    apply sl_ext
    simp only [colHom_apply, mat_mul, mat_tv20, mat_col, sh₀_apply, Matrix.mul_fin_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  h₁ s w := by
    apply sl_ext
    simp only [colHom_apply, mat_mul, mat_tv02, mat_col, sh₁_apply, Matrix.mul_fin_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  hd J w := by
    rw [colHom_apply, colHom_apply, col_eq_tv, col_eq_tv, dil, ← mul_assoc,
      dg_mul_tv _ _ _ (c' := (sc (K.pw (-J)) (K.pw J) w).1) (by simp), mul_assoc,
      dg_mul_tv _ _ _ (c' := (sc (K.pw (-J)) (K.pw J) w).2) (by simp), mul_assoc]

end col

/-! ### No atom at the origin -/

variable {F E : Type*} [Field F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every vector is fixed by all small transvections. -/
def SmoothRep (K : Loc F) (ρ : Rep (SL3 F) E) : Prop :=
  ∀ x, ∃ i : ℤ, ∀ (a b : Fin 3) (h : a ≠ b), ∀ t ∈ K.ball i, ρ.act (tv h t) x = x

variable {K : Loc F} {ρ : Rep (SL3 F) E}

theorem SmoothRep.smooth (hρ : SmoothRep K ρ) : (shears K).Smooth ρ := fun x ↦ by
  obtain ⟨i, hi⟩ := hρ x
  exact ⟨i, fun w hw ↦ by
    change ρ.act (col w) x = x
    rw [col_eq_tv, ρ.act_mul, hi _ _ _ _ hw.2, hi _ _ _ _ hw.1]⟩

variable (hρ : SmoothRep K ρ)

/-- The average of `x` over the box of level `n`. -/
def ea (x : E) (n : ℕ) : E := (Shears.avg hρ.smooth).pr (K.box n n) x

theorem sq_ea_sub (x : E) {m n : ℕ} (h : m ≤ n) :
    ‖ea hρ x m - ea hρ x n‖ ^ 2 = ‖ea hρ x m‖ ^ 2 - ‖ea hρ x n‖ ^ 2 :=
  sq_cmp (Shears.ok_box _ _ _) (Shears.ok_box _ _ _)
    (box_mono (by exact_mod_cast h) (by exact_mod_cast h)) x

theorem ea_cauchy (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∀ n, m ≤ n → ‖ea hρ x n - ea hρ x m‖ ≤ ε := by
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_csInf_lt (Set.range_nonempty fun n ↦ ‖ea hρ x n‖ ^ 2)
    (lt_add_of_pos_right _ (pow_pos hε 2))
  refine ⟨m, fun n hn ↦ ?_⟩
  rw [norm_sub_rev]
  refine (sq_le_sq₀ (norm_nonneg _) hε.le).1 ?_
  rw [sq_ea_sub hρ x hn]
  have : sInf (Set.range fun n ↦ ‖ea hρ x n‖ ^ 2) ≤ ‖ea hρ x n‖ ^ 2 :=
    csInf_le ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ ⟨n, rfl⟩
  linarith

theorem exists_lim (x : E) (g : SL3 F) :
    ∃ a, Tendsto (fun n ↦ ρ.dn g (ea hρ x n)) atTop (𝓝 a) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  obtain ⟨m, hm⟩ := ea_cauchy hρ x (ε := ε / 8) (by positivity)
  refine ⟨m, fun a ha b hb ↦ ?_⟩
  have h1 : ‖ea hρ x a - ea hρ x b‖ ≤ ε / 4 := by
    have := norm_sub_le_norm_sub_add_norm_sub (ea hρ x a) (ea hρ x m) (ea hρ x b)
    rw [norm_sub_rev (ea hρ x m)] at this
    linarith [hm a ha, hm b hb]
  have h2 := ρ.dn_le g (ea hρ x a) (ea hρ x b)
  have h3 := ρ.dn_le g (ea hρ x b) (ea hρ x a)
  rw [norm_sub_rev] at h3
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem tendsto_lim (x : E) (g : SL3 F) :
    Tendsto (fun n ↦ ρ.dn g (ea hρ x n)) atTop (𝓝 (limUnder atTop fun n ↦ ρ.dn g (ea hρ x n))) :=
  tendsto_nhds_limUnder (exists_lim hρ x g)

/-- The limit displacement of the averages of `x`. -/
def limDn (x : E) : GroupSeminorm (SL3 F) where
  toFun g := limUnder atTop fun n ↦ ρ.dn g (ea hρ x n)
  map_one' := tendsto_nhds_unique (tendsto_lim hρ x 1)
    (tendsto_const_nhds.congr fun n ↦ by simp [Rep.dn, ρ.act_one])
  inv' g := by simp only [Rep.dn_inv]
  mul_le' g h := le_of_tendsto_of_tendsto' (tendsto_lim hρ x _)
    ((tendsto_lim hρ x g).add (tendsto_lim hρ x h)) fun n ↦ ρ.dn_mul_le g h _

theorem smallNu_limDn (x : E) : SmallNu K (limDn hρ x) := fun ε hε ↦ by
  obtain ⟨m, hm⟩ := ea_cauchy hρ x (ε := ε / 2) (by positivity)
  obtain ⟨i, hi⟩ := hρ (ea hρ x m)
  refine ⟨i, fun a b h t ht ↦ le_of_tendsto (tendsto_lim hρ x _) ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have := ρ.dn_le (tv h t) (ea hρ x n) (ea hρ x m)
  have e : ρ.dn (tv h t) (ea hρ x m) = 0 := by simp [Rep.dn, hi a b h t ht]
  linarith [hm n hn]

theorem limDn_col (x : E) (t : F) : limDn hρ x (tv (i := 0) (j := 1) zero_ne_one t) = 0 := by
  obtain ⟨k, hk⟩ := exists_ball (K := K) t
  refine tendsto_nhds_unique (tendsto_lim hρ x _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop k] with n hn
  have : ρ.act (col (t, 0)) (ea hρ x n) = ea hρ x n :=
    fix_pr (Shears.ok_box hρ.smooth n n) x (t, 0) ⟨ball_mono (by exact_mod_cast hn) hk, zero_mem _⟩
  rw [col_left] at this
  simp [Rep.dn, this]

/-- **No atom.** In a smooth representation of `SL₃(F)` with a gap, averages over large boxes
of the plane tend to zero. -/
theorem noAtom (hG : ρ.Gap) (x : E) : Shears.NoAtom hρ.smooth x := fun ε hε ↦ by
  obtain ⟨T, C, hC⟩ := hG
  have hr : 0 < ε / (|C| + 1) := by positivity
  have hz : ∀ g ∈ T, ∀ᶠ n in atTop, ρ.dn g (ea hρ x n) ≤ ε / (|C| + 1) := fun g _ ↦ by
    have h0 : limDn hρ x g = 0 := nu_eq_zero (smallNu_limDn hρ x) (limDn_col hρ x) g
    have h1 : Tendsto (fun n ↦ ρ.dn g (ea hρ x n)) atTop (𝓝 (limDn hρ x g)) := tendsto_lim hρ x g
    rw [h0] at h1
    exact h1.eventually (ge_mem_nhds hr)
  obtain ⟨n, hn⟩ := ((eventually_all_finset T).2 hz).exists
  refine ⟨n, (hC _ _ hr.le hn).trans ?_⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

include hρ in
/-- **Decay for `SL₃`.** Let `ρ` be a smooth orthogonal representation of `SL₃(F)` in which
vectors almost fixed by some finite set are small. If `x` and `y` are fixed by the
transvections with entries in `O`, then
`|⟪diag(p^{-J}, 1, p^J) x, y⟫| ≤ (‖x‖² + ‖y‖²) / p^{J/2}`. -/

theorem decay (hG : ρ.Gap) (J : ℕ) (x y : E)
    (hfix : ∀ z ∈ ({x, y} : Set E), ∀ (a b : Fin 3) (h : a ≠ b),
      ∀ t ∈ K.O, ρ.act (tv h t) z = z) :
    |⟪ρ.act (dil K J) x, y⟫| ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / √((K.p : ℝ) ^ J) := by
  have hb : ∀ z ∈ ({x, y} : Set E), (Shears.avg hρ.smooth).Fix (K.box 0 0) z := fun z hz w hw ↦ by
    change ρ.act (col w) z = z
    rw [col_eq_tv, ρ.act_mul, hfix z hz _ _ _ _ (mem_ball_zero.1 hw.2),
      hfix z hz _ _ _ _ (mem_ball_zero.1 hw.1)]
  exact Shears.abs_inner_le hρ.smooth 0 J x y (hb x (by simp)) (hb y (by simp))
    (fun s _ ↦ hfix x (by simp) 0 2 (by decide) _ (natCast_mem _ _))
    (fun s _ ↦ hfix y (by simp) 2 0 (by decide) _ (natCast_mem _ _))
    (noAtom hρ hG y)

end

end ShellLib.Dc
