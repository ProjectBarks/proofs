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

public import QuaternionKernel.Kernel.Mix
public import QuaternionKernel.Kernel.Arch
public import QuaternionKernel.Iface.WalkContracts

/-!
# The contract of `kernel`
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic Finset

noncomputable section

variable {Z : Setup} (Tr : TreeSys Z)

/-- The tree walk as a discrete semigroup. -/
def treeDisc : Disc Tr.V where
  W := Tr.W
  nonneg := Tr.W_nonneg
  symm t x y := by simp only [Tr.W_eq, Tr.d_comm _ x y]
  supp := Tr.ball
  supp_spec := Tr.W_supp
  sum := Tr.W_sum
  add := Tr.W_add

variable {Tr}

theorem treeDisc_W_smul (t : ℕ) (g : Z.Gamma) (x y : Tr.V) :
    (treeDisc Tr).W t (g • x) (g • y) = (treeDisc Tr).W t x y := by
  simp only [treeDisc, Tr.W_eq, Tr.d_smul]

theorem le_tot (x y : Tr.V) (i : Z.Tv) : Tr.d i x y ≤ Tr.tot x y :=
  single_le_sum (f := fun i => Tr.d i x y) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem tot_le_of_mem_ball {t : ℕ} {x y : Tr.V} (h : y ∈ Tr.ball t x) :
    Tr.tot x y ≤ Fintype.card Z.Tv * (2 * t) := by
  rw [← smul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun i _ => (Tr.mem_ball t x y).1 h i

variable (Tr)

/-- The product kernel on `X` for any range and window width. -/
theorem kernFor : KernFor Tr := by
  intro L W hW
  obtain ⟨c, hc, hge⟩ := Tr.W_ge
  set r := max (9 + W) L with hr_def
  set t := ⌈L⌉₊ + 1 with ht_def
  have hrW : 9 + W ≤ r := le_max_left _ _
  have hr : 0 < r := by linarith
  obtain ⟨c₂, c₃, C, T₀, h2, h3, hK⟩ := windowBound_inf (archB Z.toAlg) hW hrW
  exact ⟨{
    R := radInf (archB Z.toAlg) r W
    clock := fun T => t * (T + 1 + 1)
    a := 2 * t
    le_clock := fun T => le_trans (by omega) (Nat.le_mul_of_pos_left (T + 1 + 1) (Nat.succ_pos _))
    clock_le := fun T => by rw [mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    c₂ := c₂
    C := C
    T₀ := T₀
    c₂_pos := h2
    R_mem := fun T hT => (hK T hT).1
    P := powMix (archB Z.toAlg) (treeDisc Tr) r t
    meas := measurable_powMix_zero
    nonneg := powMix_nonneg
    symm := powMix_symm
    smul := fun n g x y => powMix_map n (toGArch Z.toAlg g) (e := (g • ·))
      (fun s => treeDisc_W_smul s g) x y
    int := integrable_powMix_zero hr
    sum := integral_powMix_zero hr
    bdd := ⟨_, powMix_zero_le hr⟩
    range := ⟨r + (Fintype.card Z.Tv * (2 * t) : ℕ), fun x y h => by
      rw [powMix_zero] at h
      exact add_le_add (dist_le_of_kInf_ne_zero hr.le (left_ne_zero_of_mul h))
        (Nat.cast_le.2 (tot_le_of_mem_ball (Tr.W_supp _ _ _ (right_ne_zero_of_mul h))))⟩
    succ := powMix_succ hr
    minor := ⟨densInf (archB Z.toAlg) r * c ^ t, mul_pos (densInf_pos hr) (pow_pos hc _),
      fun x y h => by
        have h1 : dist x.1 y.1 ≤ r :=
          ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h).trans (le_max_right _ _)
        have h2 : (Tr.tot x.2 y.2 : ℝ) ≤ L := (le_add_of_nonneg_left dist_nonneg).trans h
        have h3 : Tr.tot x.2 y.2 ≤ ⌈L⌉₊ := Nat.cast_le.1 (h2.trans (Nat.le_ceil L))
        rw [powMix_zero, kInf_of_dist_le h1]
        refine mul_le_mul_of_nonneg_left (hge t _ _ ((Tr.mem_ball t _ _).2 fun i => ?_))
          (densInf_pos hr).le
        have := le_tot x.2 y.2 i
        omega⟩
    c₃ := c₃
    c₃_pos := h3
    lower := fun T hT j x y hj hw => by
      have hW' : Tr.W (t * (T + 1 + 1)) x.2 y.2 = walkDens Z (t * (T + 1 + 1)) j := by
        rw [Tr.W_eq]; congr 1; funext i; rw [hj i]; omega
      have h0 : 0 ≤ walkDens Z (t * (T + 1 + 1)) j := hW' ▸ Tr.W_nonneg _ _ _
      have hK' := (hK T hT).2 x.1 y.1 hw
      rw [omInf_arch] at hK'
      rw [powMix_apply, powInf_succ]
      change c₃ * (walkDens Z (t * (T + 1 + 1)) j * archOm Z.toAlg _ T) ≤
        _ * Tr.W (t * (T + 1 + 1)) x.2 y.2
      rw [hW', mul_left_comm, mul_comm (walkDens _ _ _)]
      exact mul_le_mul_of_nonneg_right hK' h0 }⟩

/-- **Lemma 12** and the product kernel. -/
theorem kernel : QuaternionKernel.Contract.Kernel := fun _ _ Tr => kernFor Tr

end

end QuaternionKernel.Kernel
