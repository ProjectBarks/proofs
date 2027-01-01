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

public import OddDegreeKernel.Moving.Norm
public import OddDegreeKernel.Local.Result
import all OddDegreeKernel.Moving.Norm
import all OddDegreeKernel.Local.Result

/-! # Local input: commuting elements near a fixed noncentral element -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Mv

noncomputable section

open OddDegreeKernel WithZero Inputs LayerPart.Ord LayerPart.Loc TauCeti

variable {Z : Setup} {v : Place}

/-! ### A unipotent line -/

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

theorem exists_nil (hv : ¬ Anisotropic Z.D v) : ∃ (N : Z.Dv v) (b : Z.Gv v), N * N = 0 ∧
    Dp v 0 N ∧ (∀ r : Kv v, nrdB (un N r) = 1) ∧
    un N Z.n * Z.lval b ≠ Z.lval b * un N Z.n := by
  obtain ⟨r, _, D, _, _, _, _, ⟨e⟩⟩ := exists_wedderburn (Z := Z) v
  have h3 := three_le e hv
  obtain ⟨i, j, hij⟩ := exists_ne_ne h3
  obtain ⟨s, hs⟩ := exists_pw_smul (e.symm (Matrix.single i j (1 : D)))
  obtain ⟨c, hc, hN⟩ : ∃ c : D, c ≠ 0 ∧
      pw v s • e.symm (Matrix.single i j (1 : D)) = e.symm (Matrix.single i j c) :=
    ⟨pw v s • (1 : D), smul_ne_zero (pw_ne s) one_ne_zero, by rw [← map_smul, Matrix.smul_single]⟩
  rw [hN] at hs
  have hun : ∀ t : Kv v, un (e.symm (Matrix.single i j c)) t =
      e.symm (transvectionUnit hij (t • c) : Matrix (Fin r) (Fin r) D) := fun t ↦ by
    rw [un, coe_transvectionUnit_eq_one_add_single, map_add, map_one, ← Matrix.smul_single,
      map_smul e.symm]
  have hlv : ∀ (k l : Fin r) (h : k ≠ l) (d : D),
      Z.lval ((elE e h3).symm ⟨_, tv_mem h d⟩) =
        e.symm (transvectionUnit h d : Matrix (Fin r) (Fin r) D) := fun _ _ _ _ ↦ rfl
  refine ⟨_, (elE e h3).symm ⟨_, tv_mem hij.symm 1⟩, ?_, hs, fun t ↦ ?_, fun h ↦ ?_⟩
  · rw [← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, map_zero]
  · rw [hun, ← hlv i j hij]; exact nrdB_lval _
  · rw [hun, hlv, ← map_mul, ← map_mul] at h
    have h' := e.symm.injective h
    have hne : (Z.n : Kv v) • c ≠ 0 := smul_ne_zero (Nat.cast_ne_zero.2 (n_ne Z)) hc
    have := congrFun (congrFun h' i) i
    rw [coe_transvectionUnit_eq_one_add_single, coe_transvectionUnit_eq_one_add_single] at this
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
      Matrix.add_apply] at this
    simp [hij, hij.symm] at this
    exact absurd this (by simpa using hne)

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

/-- The local input at an isotropic place `v`. -/
theorem exists_loc (hv : ¬ Anisotropic Z.D v) : ∃ α : Z.Gv v, α ∈ Ksub Z v 0 ∧ (∃ b, α * b ≠ b * α) ∧
    ∃ h ∈ Ksub Z v 0, ∀ m : ℕ, m ≠ 0 → ∀ n : ℕ, ∃ l : ℕ, ∀ t₀ y : Z.Gv v,
      t₀ ∈ Ksub Z v l → h⁻¹ * y ∈ Ksub Z v l → Near α n m 1 (Z.lval (t₀ * y ^ m)) := by
  obtain ⟨N, b, hN, hK, hn, hNF⟩ := exists_nil hv
  have hmem : ∀ r : ℕ, mkGv _ (hn r) ∈ Ksub Z v 0 := fun r ↦
    mem_Ksub0.2 (dp_one.add (Dp.smul0 (vdeep_natCast r) hK))
  refine ⟨mkGv _ (hn Z.n), hmem Z.n, ⟨b, fun e ↦ hNF (congrArg (fun g : Z.Gv v ↦ Z.lval g) e)⟩,
    mkGv _ (hn (1 : ℕ)), hmem 1, fun m hm n ↦ ?_⟩
  have hm' : (m : Kv v) ≠ 0 := Nat.cast_ne_zero.2 hm
  have e : lin (m : Kv v) 1 (un N (1 : ℕ) ^ m) = (m : Kv v) • un N 1 := by
    rw [un_pow hN, lin, un, un]; simp only [Nat.cast_one, mul_one, one_smul,
      add_sub_cancel_left, smul_add]
  have h0 : nrdB (lin (m : Kv v) 1 (un N (1 : ℕ) ^ m)) ≠ 0 := by
    rw [e, nrdB_smul, hn, mul_one]; exact pow_ne_zero Z.n hm'
  have h1 : nmB (lin (m : Kv v) 1 (un N (1 : ℕ) ^ m)) =
      un N Z.n := by
    rw [e, nmB_smul hm', nmB_of_one (hn 1), un_pow hN, mul_one]
  have hc : Cn (depB Z v) (depB Z v) 1 fun b ↦ (un N (1 : ℕ) * b) ^ m :=
    ((Cn.const _).mulB Cn.id').powB m
  obtain ⟨l, hl⟩ := ev_nmB (cn_lin_left (m : Kv v) 1 (un N (1 : ℕ) ^ m)) h0 n
  obtain ⟨l', hl'⟩ := hc l
  refine ⟨max l l', fun t₀ y ht hy ↦ ?_⟩
  have a1 : Dp v l (Z.lval t₀ - 1) := mem_Ksub.1 (Ksub_anti (le_max_left _ _) ht)
  have a2 : Dp v l ((un N (1 : ℕ) * Z.lval ((mkGv _ (hn (1 : ℕ)))⁻¹ * y)) ^ m -
      (un N (1 : ℕ) * 1) ^ m) := hl' _ (mem_Ksub.1 (Ksub_anti (le_max_right _ _) hy))
  rw [show un N (1 : ℕ) * Z.lval ((mkGv _ (hn (1 : ℕ)))⁻¹ * y) = Z.lval y from
    congrArg Z.lval (mul_inv_cancel_left (mkGv _ (hn (1 : ℕ))) y), mul_one] at a2
  have a3 : Dp v 0 (Z.lval (y ^ m)) := mem_Ksub0.1 (pow_mem (by
    simpa using mul_mem (hmem 1) (Ksub_anti (Nat.zero_le _) hy)) m)
  rw [lval_pow] at a3
  have a4 : Dp v l (Z.lval t₀ * Z.lval y ^ m - un N (1 : ℕ) ^ m) := by
    have := (a1.mul0' a3).add a2
    rwa [sub_mul, one_mul, sub_add_sub_cancel] at this
  obtain ⟨b1, b2⟩ := hl _ a4
  rw [h1] at b2
  rw [lval_mul, lval_pow]
  exact near_of b1 b2

end

end CountPart.Mv
