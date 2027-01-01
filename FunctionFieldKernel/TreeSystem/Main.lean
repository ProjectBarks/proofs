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

public import FunctionFieldKernel.TreeSystem.Sys
public import FunctionFieldKernel.TreeSystem.Axis

/-! # The walk on the trees, given finiteness of stabilizers and orbits -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace TreeSystem

open KernelCore KernelCore.Trees Inputs

noncomputable section

/-! ### Far displacements -/

/-- The data of `WalkData` concerning displacements and the kernel. -/
structure FarData (Z : Setup) where
  j : ℕ → Z.Tv → ℕ
  T₀ : ℕ
  c : ℝ
  a : ℝ
  e : ℕ
  c_pos : 0 < c
  a_pos : 0 < a
  far : ∀ T, T₀ ≤ T → ∀ i, 1 ≤ j T i ∧ j T i ≤ T ∧
    a * (12 / 11 : ℝ) ^ T ≤ (treeQ Z i : ℝ) ^ j T i
  dens_ge : ∀ T, T₀ ≤ T →
    c / ((T : ℝ) + 1) ^ e / treeSz Z (j T) ^ 2 ≤ dens (qs (FZ Z)) T (j T)

theorem treeSz_eq (Z : Setup) (j : Z.Tv → ℕ) : treeSz Z j = size (qs (FZ Z)) j := by
  rw [treeSz, size, qs_eq]; push_cast; rfl

theorem nonempty_farData (Z : Setup) : Nonempty (FarData Z) := by
  classical
  have hq := two_le_qs (FZ Z)
  obtain ⟨c, hc, hfar⟩ := eventually_far hq le_rfl (fun _ => 0)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hfar
  let j : ℕ → Z.Tv → ℕ := fun T => if h : T₀ ≤ T then (hT₀ T h).choose else fun _ => 0
  have hj : ∀ T, T₀ ≤ T → Far (qs (FZ Z)) 1 (fun _ => 0) c T (j T) := fun T h => by
    simp only [j, dif_pos h]; exact (hT₀ T h).choose_spec
  refine ⟨⟨j, max T₀ 1, c / 2 ^ Fintype.card Z.Tv, 11 / 48, Fintype.card Z.Tv,
    by positivity, by norm_num, fun T hT i => ?_, fun T hT => ?_⟩⟩
  · have h := hj T (le_of_max_le_left hT)
    refine ⟨h.pos i, h.le i, ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_max_le_right hT)
    have g := h.growth i
    rw [Nat.add_sub_cancel, congrFun (qs_eq Z) i] at g
    refine le_trans (le_of_eq ?_) g
    rw [pow_succ]; ring
  · have h := hj T (le_of_max_le_left hT)
    refine le_trans ?_ (le_dens hq T (j T))
    rw [treeSz_eq]
    calc c / 2 ^ Fintype.card Z.Tv / ((T : ℝ) + 1) ^ Fintype.card Z.Tv /
          (size (qs (FZ Z)) (j T) : ℝ) ^ 2
        = c / ((T : ℝ) + 1) ^ Fintype.card Z.Tv /
          (2 ^ Fintype.card Z.Tv * (size (qs (FZ Z)) (j T) : ℝ) ^ 2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h.weight_ge (by positivity)

/-! ### The axis at `∞` -/

variable {Z : Setup}

/-- The point of the slice through `o` with component `w` at `∞`. -/
def slice (w : Vert (FZ Z none)) : Tr (FZ Z)
  | none => w
  | some _ => root _

variable [SplitZ Z]

theorem exists_axisAt (i : Z.Tv) (F : Z.k) (r : Z.D) (hF : F ≠ 0)
    (hsq : IsSquare (algebraMap Z.k (FZ Z i) F)) (hr : IsRoot Z.toAlg F r) :
    ∃ w : ℕ → Vert (FZ Z i), (∀ m n, dst (w m) (w n) = 2 * ((m : ℤ) - n).natAbs) ∧
      ∀ (g : Z.Gamma) (a b : Z.k), (g : Z.G).val = qelt Z.toAlg r a b →
        ∀ m, dst (w m) ((sys Z).act (gamU Z g) i • w m) =
          2 * (-treeOrd Z i (g : Z.G).tr).toNat := by
  obtain ⟨z, hz⟩ := hsq
  have hz0 : z ≠ 0 := fun h => alg_ne (F := FZ Z) i hF (by rw [hz, h, mul_zero])
  have h2 : (2 : FZ Z i) ≠ 0 := by
    rw [← map_ofNat (algebraMap Z.k (FZ Z i)) 2]; exact alg_ne i (KernelCore.two_ne_zero' Z.k)
  have hA : (sys Z).ρ i r * (sys Z).ρ i r = (z * z) • (1 : M2 (FZ Z i)) := by
    rw [← map_mul, hr, AlgHom.commutes, _root_.Algebra.algebraMap_eq_smul_one, ← hz,
      algebraMap_smul]
  obtain ⟨w, hw, hmv⟩ := exists_axis h2 hz0 hA
  refine ⟨w, hw, fun g a b hg m => ?_⟩
  have e1 : (mat ((sys Z).act (gamU Z g) i)).det = 1 := by
    rw [Sys.mat_act, Sys.det_ρ, show (sys Z).nrd (gamU Z g) = 1 from (g : Z.G).norm_eq, map_one]
  have e2 : mat ((sys Z).act (gamU Z g) i) = algebraMap Z.k (FZ Z i) a • (1 : M2 _) +
      algebraMap Z.k (FZ Z i) b • (sys Z).ρ i r := by
    rw [Sys.mat_act, coe_gamU, hg, qelt, map_add, AlgHom.commutes,
      _root_.Algebra.algebraMap_eq_smul_one, algebraMap_smul, map_smul, algebraMap_smul]
  have e3 := hmv _ _ _ e1 e2 m
  rw [Sys.mat_act, Sys.tr_ρ, ex_alg, ordF_eq] at e3
  exact e3

theorem exists_axisZ (F : Z.k) (r : Z.D) (hF : F ≠ 0) (hsq : InfSq F) (hr : IsRoot Z.toAlg F r) :
    ∃ x : ℕ → Tr (FZ Z), (∀ m v, dst (o (FZ Z) (some v)) (x m (some v)) = 0) ∧
      (∀ m n, dst (x m none) (x n none) = 2 * ((m : ℤ) - n).natAbs) ∧
      ∀ (g : Z.Gamma) (a b : Z.k), (g : Z.G).val = qelt Z.toAlg r a b →
        ∀ m, dst (x m none) ((sys Z).mv (gamU Z g) (x m) none) =
          2 * (-ordInf (g : Z.G).tr).toNat := by
  obtain ⟨w, hw, hmv⟩ := exists_axisAt none F r hF hsq hr
  exact ⟨fun m => slice (w m), fun m v => dst_self _, hw, hmv⟩

/-! ### The walk -/

/-- The walk on the product of the trees. -/
def walkSys (hC : CobOn Z (sys Z)) (W : FarData Z) : WalkSys Z where
  V := Tr (FZ Z)
  act := (sys Z).mulAction (gamU Z)
  M := modelOf Z (sys Z) (isSys Z) hC
  j := W.j
  dens T := dens (qs (FZ Z)) T (W.j T)
  T₀ := W.T₀
  c := W.c
  a := W.a
  e := W.e
  c_pos := W.c_pos
  a_pos := W.a_pos
  far := W.far
  dens_ge := W.dens_ge
  o := o (FZ Z)
  d i x y := dst (x i) (y i)
  d_smul i g x y := Sys.dst_mv (sys Z) (gamU Z g) x y i
  d_self i x := dst_self (x i)
  d_comm i x y := dst_comm (x i) (y i)
  d_le i x y z := dst_triangle (x i) (y i) (z i)
  fix g x h1 h2 := mem_of_fix g fun v => by
    have e1 := dst_eq_zero.1 (h1 v)
    have e2 : dst _ ((sys Z).mv (gamU Z g) x (some v)) = 0 := h2 v
    rw [Sys.mv_apply, ← e1] at e2
    exact e2
  disp := dst_disp
  kern T _ x y h := (Wt_eq_dens T h).ge
  axis := exists_axisZ

theorem treesOf : Contract.Cob → Contract.Trees := fun hCob Z hZ hA =>
  haveI : SplitZ Z := ⟨hZ.1, hZ.2.2, hA⟩
  ⟨walkSys (hCob Z hZ hA (FZ Z) (sys Z) (isSys Z)) (nonempty_farData Z).some⟩

end

end TreeSystem
