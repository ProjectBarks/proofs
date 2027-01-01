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

public import TernaryKernel.Unitary.Tor

/-! # The lifted rank one data -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Un CoreLib.NC CoreLib.NC.Cov

variable {L : Type} [Field L] [QF L] [QV L] {A E : Type} [Group A] [Group E] {n : ℕ}

/-- The unit part. -/
def up (a : Lˣ) : Lˣ := pi ^ (-ord (a : L)) * a

theorem ord_up (a : Lˣ) : ord (up a : L) = 0 := by rw [up, ord_umul, ord_uzpow, ord_pi]; ring

theorem up_mul (a b : Lˣ) : up (a * b) = up a * up b := by
  rw [up, up, up, ord_umul, neg_add, zpow_add, mul_mul_mul_comm]

theorem up_of {a : Lˣ} (h : ord (a : L) = 0) : up a = a := by simp [up, h]

theorem ord_sg (a : Lˣ) : ord (sg a : L) = -ord (a : L) := by simp

theorem sg_pi (k : ℤ) : sg ((pi : Lˣ) ^ k) = pi ^ (-k) := by
  rw [sg_zpow, sg_of_fix cj_pi, inv_zpow']

theorem up_sg (a : Lˣ) : up (sg a) = sg (up a) := by rw [up, up, sg_mul, sg_pi, ord_sg]

variable [CharZero L] [NeZero n]

namespace Ctx

variable (Z : Ctx L A E n)

/-- The lift of `t π`. -/
def P : E := Z.H pi

theorem θ_P (k : ℤ) : Z.C.θ (Z.P ^ k) = Z.j (tG (pi ^ k)) := by
  rw [map_zpow, P, Z.θ_H cj_pi, ← map_zpow, ← rk_t, ← map_zpow]; rfl

theorem P_S0 (k : ℤ) : Z.P ^ k ∈ Z.S0 := zpow_mem (Z.H_S0 _) k

/-- The lift in `σ` of a unit. -/
def sl (a : Lˣ) : E := pk Z.C Z.σ (Z.j (tG a))

theorem sl_spec {a : Lˣ} (h : ord (a : L) = 0) : Z.sl a ∈ Z.σ ∧ Z.C.θ (Z.sl a) = Z.j (tG a) :=
  pk_spec (Z.covK _ (mi_t h))

theorem sl_eq {a : Lˣ} (h : ord (a : L) = 0) {e : E} (he : e ∈ Z.σ)
    (he' : Z.C.θ e = Z.j (tG a)) : Z.sl a = e :=
  Z.hσ.eq (Z.sl_spec h).1 he ((Z.sl_spec h).2.trans he'.symm)

/-- The lifted torus. -/
def T0 (a : Lˣ) : E := Z.P ^ ord (a : L) * Z.sl (up a)

@[simp] theorem θ_T0 (a : Lˣ) : Z.C.θ (Z.T0 a) = Z.j (tG a) := by
  rw [T0, map_mul, θ_P, (Z.sl_spec (ord_up a)).2, ← map_mul, ← rk_t, ← rk_t, ← map_mul, up,
    ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]; rfl

theorem T0_mul (a b : Lˣ) : Z.T0 (a * b) = Z.T0 a * Z.T0 b := by
  have ha := Z.sl_spec (ord_up a)
  have hb := Z.sl_spec (ord_up b)
  have hc := Z.comm_S0 ha.2 (Z.P_S0 (ord (b : L))) (Z.θ_P _)
  rw [T0, T0, T0, ord_umul, zpow_add, up_mul,
    Z.sl_eq (a := up a * up b) (by rw [ord_umul, ord_up, ord_up, add_zero]) (mul_mem ha.1 hb.1) (by
      rw [map_mul, ha.2, hb.2, ← map_mul, ← rk_t, ← rk_t, ← map_mul]; rfl)]
  calc _ = Z.P ^ ord (a : L) * (Z.sl (up a) * Z.P ^ ord (b : L)) * Z.sl (up b) := by
        rw [hc.eq]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- The lifted torus as a homomorphism. -/
def T : Lˣ →* E := MonoidHom.mk' Z.T0 Z.T0_mul

@[simp] theorem θ_T (a : Lˣ) : Z.C.θ (Z.T a) = Z.j (tG a) := Z.θ_T0 a

theorem T_of {a : Lˣ} (h : ord (a : L) = 0) : Z.T a = Z.sl a := by
  change Z.T0 a = _
  rw [T0, h, zpow_zero, one_mul, up_of h]

theorem T_memσ {a : Lˣ} (h : ord (a : L) = 0) : Z.T a ∈ Z.σ := by
  rw [Z.T_of h]; exact (Z.sl_spec h).1

theorem T_S0 {a : Lˣ} (h : cj (a : L) = a) : Z.T a ∈ Z.S0 := by
  have h' : cj (up a : L) = up a := by rw [up, Units.val_mul, map_mul, cj_uzpow cj_pi, h]
  change Z.T0 a ∈ _
  rw [T0, Z.sl_eq (ord_up a) (Z.H_memσ h' (ord_up a)) (Z.θ_H h')]
  exact mul_mem (Z.P_S0 _) (Z.H_S0 _)

theorem θ_conj_w {e : E} {a : Lˣ} (he : Z.C.θ e = Z.j (tG a)) :
    Z.C.θ (Z.w * e * Z.w⁻¹) = Z.j (tG (sg a)) := by
  rw [map_mul, map_mul, map_inv, θ_w, he, ← map_inv, ← map_mul, ← map_mul, ← rk_t, ← rk_w,
    rk.wt, mul_inv_cancel_right]; rfl

theorem wT (a : Lˣ) : Z.w * Z.T a = Z.T (sg a) * Z.w := by
  have ha := Z.sl_spec (ord_up a)
  have h1 : Z.w * Z.P ^ ord (a : L) * Z.w⁻¹ = Z.P ^ (-ord (a : L)) :=
    Z.S0_inj.eq (mul_mem (mul_mem Z.w_S0 (Z.P_S0 _)) (inv_mem Z.w_S0)) (Z.P_S0 _) (by
      rw [Z.θ_conj_w (Z.θ_P _), θ_P, sg_pi])
  have h2 : Z.sl (sg (up a)) = Z.w * Z.sl (up a) * Z.w⁻¹ :=
    Z.sl_eq (by rw [ord_sg, ord_up, neg_zero]) (mul_mem (mul_mem Z.w_memσ ha.1) (inv_mem Z.w_memσ)) (Z.θ_conj_w ha.2)
  refine mul_inv_eq_iff_eq_mul.1 ?_
  change Z.w * Z.T0 a * Z.w⁻¹ = Z.T0 (sg a)
  rw [T0, T0, ord_sg, up_sg, ← h1, h2]; group

theorem ww : Z.w * Z.w = Z.T (-1) := by
  rw [Z.T_of (by simp)]
  refine (Z.sl_eq (by simp) (mul_mem Z.w_memσ Z.w_memσ) ?_).symm
  rw [map_mul, θ_w, ← map_mul, ← rk_w, rk.ww]; rfl

/-- The lifted rank one data. -/
def R : Rk L E where
  t := Z.T
  u := Z.U
  w := Z.w
  tu _ x := Z.tU (Z.θ_T _) x
  wt := Z.wT
  ww := Z.ww

@[simp] theorem θ_big (l : Un L) (a : Lˣ) (r : Un L) :
    Z.C.θ (Z.R.big l a r) = Z.j (rk.big l a r) := by
  simp [Rk.big, R]

@[simp] theorem θ_wuw (x : Un L) :
    Z.C.θ (Z.R.w * Z.R.u x * Z.R.w) = Z.j (rk.w * rk.u x * rk.w) := by
  simp [R]

end Ctx

end

end ShellLib.U3
