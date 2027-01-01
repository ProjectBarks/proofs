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

public import CubicKernel.Base
public import CubicKernel.Moving.Norm

@[expose] public section

/-! # Local input: commuting elements near a fixed noncentral element -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Mv

noncomputable section

open CubicKernel.Defs WithZero CubicKernel.Arith CubicKernel.Core.AM

variable {Z : Setup} {v : Place}

/-! ### A unipotent line -/

theorem det_one_add_single {K : Type} [Field K] (r : K) :
    ((1 : M3 K) + Matrix.single 0 1 r).det = 1 := by
  simp [Matrix.det_fin_three]

theorem det_one_add_single' {K : Type} [Field K] (r : K) :
    ((1 : M3 K) + Matrix.single 1 0 r).det = 1 := by
  simp [Matrix.det_fin_three]

theorem single_sq {K : Type} [Field K] :
    (Matrix.single 0 1 1 : M3 K) * Matrix.single 0 1 1 = 0 := by simp

theorem single_ne {K : Type} [Field K] {r : K} (hr : r ≠ 0) :
    ((1 : M3 K) + Matrix.single 0 1 r) * (1 + Matrix.single 1 0 1) ≠
      (1 + Matrix.single 1 0 1) * (1 + Matrix.single 0 1 r) := fun h ↦ hr (by
  have := congrFun (congrFun h 0) 0
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using this)

/-- `1 + r N`. -/
def un (N : Z.Dv v) (r : Kv v) : Z.Dv v := 1 + r • N

section
variable {N : Z.Dv v} (hN : N * N = 0)
include hN

theorem un_mul (r s : Kv v) : un N r * un N s = un N (r + s) := by
  simp only [un, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hN,
    smul_zero, add_zero, add_smul]
  abel

theorem un_pow (r : Kv v) (n : ℕ) : un N r ^ n = un N (n * r) := by
  induction n with
  | zero => simp [un]
  | succ n ih => rw [pow_succ, ih, un_mul hN]; congr 1; push_cast; ring

end

theorem exists_nil (hv : ¬ Z.Ram v) : ∃ N F : Z.Dv v, N * N = 0 ∧ Dp v 0 N ∧
    (∀ r : Kv v, nrdB (un N r) = 1) ∧ nrdB (1 + F) = 1 ∧ un N 3 * (1 + F) ≠ (1 + F) * un N 3 := by
  obtain ⟨ψ⟩ := not_isEmpty_iff.1 hv
  obtain ⟨k, hk⟩ := exists_dp (ψ.symm (Matrix.single 0 1 1))
  set c : Kv v := (v.prime : Kv v) ^ k
  have hc : c ≠ 0 := pow_ne_zero _ prime_ne_zero'
  have hs : ∀ r : Kv v, r • (Matrix.single 0 1 1 : M3 (Kv v)) = Matrix.single 0 1 r :=
    fun r ↦ by simp
  refine ⟨ψ.symm (Matrix.single 0 1 c), ψ.symm (Matrix.single 1 0 1), ?_, ?_, fun r ↦ ?_, ?_,
    fun h ↦ single_ne (mul_ne_zero (by norm_num : (3 : Kv v) ≠ 0) hc) ?_⟩
  · rw [← hs, ← map_mul, smul_mul_smul_comm, single_sq, smul_zero, map_zero]
  · rw [← hs, map_smul]; simpa using (dp_pow_smul (m := k)).2 hk
  · rw [← det_algEquiv ψ]; simpa [un] using det_one_add_single (r * c)
  · rw [← det_algEquiv ψ]; simpa using det_one_add_single' (1 : Kv v)
  · simpa [un] using congrArg ψ h

/-! ### Neighbourhoods -/

theorem lval_pow (g : Z.Gv v) (n : ℕ) : Z.lval (g ^ n) = Z.lval g ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, lval_mul, ih]

/-- For `r` near `r₀`, the normalization of `c + r (t - 1)` is defined and near `α`. -/
def Near (α : Z.Gv v) (n : ℕ) (c r₀ : Kv v) (t : Z.Dv v) : Prop :=
  Ev ((depL v).nb r₀) fun r ↦ nrdB (lin c r t) ≠ 0 ∧ Dp v n (nmB (lin c r t) - Z.lval α)

theorem near_of {α : Z.Gv v} {n : ℕ} {c r₀ : Kv v} {t : Z.Dv v} (h0 : nrdB (lin c r₀ t) ≠ 0)
    (h : Dp v n (nmB (lin c r₀ t) - Z.lval α)) : Near α n c r₀ t :=
  (ev_nmB (cn_lin_right c r₀ t) h0 n).mono fun _ hr ↦
    ⟨hr.1, by simpa using hr.2.add h⟩

theorem near_zero {c : Kv v} (hc : c ≠ 0) (n : ℕ) (t : Z.Dv v) : Near 1 n c 0 t :=
  near_of (nrdB_lin_zero_ne hc t) (by rw [nmB_lin_zero hc, lval_one, sub_self]; exact dp_zero _)

/-- The local input at a split place `v`. -/
theorem exists_loc (hv : ¬ Z.Ram v) : ∃ α : Z.Gv v, α ∈ Ksub Z v 0 ∧ (∃ b, α * b ≠ b * α) ∧
    ∃ h ∈ Ksub Z v 0, ∀ m : ℕ, m ≠ 0 → ∀ n : ℕ, ∃ l : ℕ, ∀ t₀ y : Z.Gv v,
      t₀ ∈ Ksub Z v l → h⁻¹ * y ∈ Ksub Z v l → Near α n m 1 (Z.lval (t₀ * y ^ m)) := by
  obtain ⟨N, F, hN, hK, hn, hF, hNF⟩ := exists_nil hv
  have hmem : ∀ r : ℕ, mkGv _ (hn r) ∈ Ksub Z v 0 := fun r ↦
    mem_Ksub0.2 (dp_one.add (Dp.smul0 (vdeep_natCast r) hK))
  refine ⟨mkGv _ (hn (3 : ℕ)), hmem 3, ⟨mkGv _ hF, ?_⟩, mkGv _ (hn (1 : ℕ)),
    hmem 1, fun m hm n ↦ ?_⟩
  · intro e
    have e' : un N (3 : ℕ) * (1 + F) = (1 + F) * un N (3 : ℕ) := congrArg Z.lval e
    rw [Nat.cast_ofNat] at e'; exact hNF e'
  have hm' : (m : Kv v) ≠ 0 := Nat.cast_ne_zero.2 hm
  have e : lin (m : Kv v) 1 ((1 : Z.Dv v) * un N (1 : ℕ) ^ m) = (m : Kv v) • un N 1 := by
    rw [un_pow hN, lin, un, un]; simp only [one_mul, Nat.cast_one, mul_one, one_smul,
      add_sub_cancel_left, smul_add]
  have h0 : nrdB (lin (m : Kv v) 1 ((1 : Z.Dv v) * un N (1 : ℕ) ^ m)) ≠ 0 := by
    rw [e, nrdB_smul, hn, mul_one]; exact pow_ne_zero 3 hm'
  have h1 : nmB (lin (m : Kv v) 1 ((1 : Z.Dv v) * un N (1 : ℕ) ^ m)) =
      un N (3 : ℕ) := by
    rw [e, nmB_smul hm', nmB_of_one (hn 1), un_pow hN, mul_one]
  obtain ⟨l, hl⟩ := ev_nmB (cn_lin_left (m : Kv v) 1 (1 * un N (1 : ℕ) ^ m)) h0 n
  have hc : Cn (depB Z v) (depB Z v) 1 fun b ↦ (un N (1 : ℕ) * b) ^ m :=
    ((Cn.const _).mulB Cn.id').powB m
  obtain ⟨l', hl'⟩ := hc l
  refine ⟨max l l', fun t₀ y ht hy ↦ ?_⟩
  have a1 : Dp v l (Z.lval t₀ - 1) := mem_Ksub.1 (Ksub_anti (le_max_left _ _) ht)
  have a2 : Dp v l ((un N (1 : ℕ) * Z.lval ((mkGv _ (hn (1 : ℕ)))⁻¹ * y)) ^ m -
      (un N (1 : ℕ) * 1) ^ m) := hl' _ (mem_Ksub.1 (Ksub_anti (le_max_right _ _) hy))
  rw [show un N (1 : ℕ) * Z.lval ((mkGv _ (hn (1 : ℕ)))⁻¹ * y) = Z.lval y from
    congrArg Z.lval (mul_inv_cancel_left (mkGv _ (hn (1 : ℕ))) y), mul_one] at a2
  have a3 : Dp v 0 (un N (1 : ℕ) ^ m) := (mem_Ksub0.1 (hmem 1)).pow m
  have a4 := dp_mul_near dp_one (Dp.of_near a3 a2) a1 a2
  obtain ⟨b1, b2⟩ := hl _ a4
  rw [h1] at b2
  rw [lval_mul, lval_pow]
  exact near_of b1 b2

end

end CubicKernel.Core.Mv
