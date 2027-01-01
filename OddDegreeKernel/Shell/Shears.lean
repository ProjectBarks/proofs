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

public import OddDegreeKernel.Shell.SL
public import OddDegreeKernel.Shell.Flow
import all OddDegreeKernel.Shell.Flow

/-! # Shear data in `SLₙ(ℝ)` for three distinct indices -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sh

noncomputable section

open Filter Topology Finset

variable {n : ℕ}

/-- Three distinct indices. -/
structure Tri (n : ℕ) where
  i : Fin n
  j : Fin n
  k : Fin n
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k

/-- The indices `0, 1, 2`. -/
def Tri.std (hn : 3 ≤ n) : Tri n :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
    by simp [Fin.ext_iff]⟩

namespace Tri
variable (τ : Tri n)

/-- The element `1 + a E_ij + b E_ik`. -/
def un (a b : ℝ) : SL n := tv τ.hij a * tv τ.hik b

theorem comm (a b : ℝ) : tv τ.hij a * tv τ.hik b = tv τ.hik b * tv τ.hij a :=
  tv_commute _ _ τ.hij.symm τ.hik.symm a b

theorem un_add (a b c d : ℝ) : τ.un (a + c) (b + d) = τ.un a b * τ.un c d := by
  simp only [un, tv_add, mul_assoc]
  rw [← mul_assoc (tv τ.hij c), τ.comm, mul_assoc]

theorem un_zero : τ.un 0 0 = 1 := by simp [un]

/-- The plane as a homomorphism. -/
def vHom : Multiplicative Pl →* SL n where
  toFun w := τ.un (w.toAdd 0) (w.toAdd 1)
  map_one' := τ.un_zero
  map_mul' w w' := τ.un_add _ _ _ _

theorem vHom_pt (a b : ℝ) : τ.vHom (.ofAdd (pt a b)) = τ.un a b := rfl

theorem un_left (a : ℝ) : τ.un a 0 = tv τ.hij a := by simp [un]

theorem shear₀ (s a b : ℝ) : τ.un a b * tv τ.hjk s = tv τ.hjk s * τ.un a (b + s * a) := by
  have c1 := fun b ↦ (tv_commute τ.hik τ.hjk τ.hjk.symm τ.hik.symm b s).eq
  calc τ.un a b * tv τ.hjk s = tv τ.hij a * tv τ.hjk s * tv τ.hik b := by
        rw [un, mul_assoc, c1, mul_assoc]
    _ = tv τ.hik (s * a) * tv τ.hjk s * (tv τ.hij a * tv τ.hik b) := by
        rw [tv_comm τ.hij τ.hjk τ.hik, mul_comm a s]; simp only [mul_assoc]
    _ = tv τ.hjk s * (tv τ.hik (s * a) * tv τ.hij a * tv τ.hik b) := by
        rw [c1]; simp only [mul_assoc]
    _ = _ := by
        rw [← τ.comm, mul_assoc _ _ (tv τ.hik b), ← tv_add, add_comm (s * a), un]

theorem shear₁ (s a b : ℝ) : τ.un a b * tv τ.hjk.symm s = tv τ.hjk.symm s * τ.un (a + s * b) b := by
  rw [un, un, mul_assoc, tv_comm τ.hik τ.hjk.symm τ.hij, mul_comm b s, ← mul_assoc, ← tv_add,
    add_comm a, ← mul_assoc, (tv_commute τ.hij τ.hjk.symm τ.hjk τ.hij.symm _ s).eq, mul_assoc]

/-- The shear data attached to `τ`. -/
def flow : Flow (SL n) where
  v := τ.vHom
  s₀ := tv τ.hjk
  s₁ := tv τ.hjk.symm
  h₀ := τ.shear₀
  h₁ := τ.shear₁
  cont := ((cont_tv τ.hij).comp cont_c0).mul ((cont_tv τ.hik).comp cont_c1)
  mautner ν hc z := nu_eq_zero hc τ.hij fun t ↦ by rw [← τ.un_left]; exact z (.ofAdd (pt t 0))

theorem sz_s₀ (s : ℝ) : sz (τ.flow.s₀ s) = |s| := sz_tv τ.hjk s
theorem sz_s₁_inv (s : ℝ) : sz (τ.flow.s₁ s)⁻¹ = |s| := by
  change sz (tv τ.hjk.symm s)⁻¹ = _; rw [tv_inv, sz_tv, abs_neg]

theorem un_mul {g : SL n} {d : Fin n → ℝ} (hg : IsDg g d) (a b : ℝ) :
    τ.un a b * g = g * τ.un (d τ.j / d τ.i * a) (d τ.k / d τ.i * b) := by
  have hi := hg.ne τ.i
  rw [un, un, mul_assoc, ← hg.mul_tv τ.hik (c := d τ.k / d τ.i * b) (by field_simp), ← mul_assoc,
    ← hg.mul_tv τ.hij (c := d τ.j / d τ.i * a) (by field_simp), mul_assoc]

/-- The shift at scale `m` along a diagonal element whose entries at `j` and `k` are
sufficiently separated. -/
def shift {g : SL n} {d : Fin n → ℝ} (hg : IsDg g d) {m : ℕ} (hm : 0 < m)
    (hsep : (3 * (m : ℝ) ^ 2) ^ 2 * |d τ.k| ≤ |d τ.j|) : Shift τ.flow where
  m := m
  d := g
  α := d τ.j / d τ.i
  β := d τ.k / d τ.i
  pos := hm
  sep := by
    rw [abs_div, abs_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hsep (abs_nonneg _)
  ne := div_ne_zero (hg.ne _) (hg.ne _)
  hd := τ.un_mul hg

end Tri

/-- The scale `⌊√X⌋`. -/
def mX (X : ℝ) : ℕ := ⌊X ^ (1 / 2 : ℝ)⌋₊

theorem mX_spec {X : ℝ} (hX : 16 ≤ X) :
    0 < mX X ∧ X ^ (1 / 2 : ℝ) / 2 ≤ mX X ∧ (3 * (mX X : ℝ) ^ 2) ^ 2 ≤ 9 * X ^ 2 := by
  have hX0 : 0 < X := by linarith
  rw [mX, ← Real.sqrt_eq_rpow]
  have h4 : 4 ≤ √X := Real.le_sqrt_of_sq_le (by linarith)
  have hle : (⌊√X⌋₊ : ℝ) ≤ √X := Nat.floor_le (by linarith)
  have hlt : √X < ⌊√X⌋₊ + 1 := Nat.lt_floor_add_one _
  have hsq : (⌊√X⌋₊ : ℝ) ^ 2 ≤ X := (pow_le_pow_left₀ (by positivity) hle 2).trans
    (Real.sq_sqrt hX0.le).le
  refine ⟨Nat.floor_pos.2 (by linarith), by linarith, ?_⟩
  have : ((⌊√X⌋₊ : ℝ) ^ 2) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
  nlinarith

end

end LayerPart.Sh
