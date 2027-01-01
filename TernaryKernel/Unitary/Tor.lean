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

public import TernaryKernel.Unitary.Gen
public import TernaryKernel.Unitary.Can

/-! # Lifting the torus and the Weyl element -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Un CoreLib.NC CoreLib.NC.Cov

variable {A E : Type} [Group A] [Group E] {n : ℕ}

/-- `S` covers `g`. -/
def Cv (C : Cov A E n) (S : Subgroup E) (g : A) : Prop := ∃ e ∈ S, C.θ e = g

open Classical in
/-- A lift in `S`. -/
def pk (C : Cov A E n) (S : Subgroup E) (g : A) : E := if h : Cv C S g then h.choose else 1

theorem pk_spec {C : Cov A E n} {S : Subgroup E} {g : A} (h : Cv C S g) :
    pk C S g ∈ S ∧ C.θ (pk C S g) = g := by
  rw [pk, dite_eq_left h]; exact h.choose_spec

theorem Cv.mul {C : Cov A E n} {S : Subgroup E} {g h : A} (hg : Cv C S g) (hh : Cv C S h) :
    Cv C S (g * h) := by
  obtain ⟨e, he, rfl⟩ := hg; obtain ⟨f, hf, rfl⟩ := hh
  exact ⟨e * f, mul_mem he hf, map_mul _ _ _⟩

theorem Cv.inv {C : Cov A E n} {S : Subgroup E} {g : A} (hg : Cv C S g) : Cv C S g⁻¹ := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e⁻¹, inv_mem he, map_inv _ _⟩

variable (L : Type) [Field L] [QF L] [QV L] (A E : Type) [Group A] [Group E] (n : ℕ)

/-- The data of the local splitting problem. -/
structure Ctx where
  C : Cov A E n
  j : Gm L →* A
  hj : Function.Injective j
  σ : Subgroup E
  τ : Subgroup E
  hσ : C.Inj σ
  hτ : C.Inj τ
  covK : ∀ g : Gm L, MI (mv g) → Cv C σ (j g)
  covX : ∀ f : L, Cv C τ (j (xG f))
  covW : Cv C τ (j wG)
  ordn : ord ((2 * n : ℕ) : L) = 0

variable {L A E n} [CharZero L] [NeZero n]

namespace Ctx

variable (Z : Ctx L A E n)

/-- The unipotent group downstairs. -/
def uA : Un L →* A := Z.j.comp rk.u

/-- The lifted unipotent group. -/
def U : Un L →* E := cuH Z.C Z.uA

@[simp] theorem θ_U (x : Un L) : Z.C.θ (Z.U x) = Z.j (uG x) := θ_cu x

theorem U_mem {x : Un L} (h : Dp 0 x.z) : Z.U x ∈ Z.σ :=
  cu_mem (Z.covK _ (mi_u (dp_rt two_n_ne Z.ordn h)))

theorem tU {e : E} {b : Lˣ} (he : Z.C.θ e = Z.j (tG b)) (x : Un L) :
    e * Z.U x = Z.U (act b x) * e :=
  cu_act b (fun x => by
    rw [he]; change _ * Z.j (uG _) = Z.j (uG _) * _
    rw [← map_mul, ← map_mul]; exact congrArg Z.j (rk.tu b _)) x

/-- The upper central lifts. -/
def X (f : L) : E := Z.U (cen f)

@[simp] theorem θ_X (f : L) : Z.C.θ (Z.X f) = Z.j (xG f) := θ_U _ _

theorem X_mem (f : L) : Z.X f ∈ Z.τ := cu_mem (by rw [rt_cen]; exact Z.covX _)

/-- The lower central lifts. -/
def Y (f : L) : E := Z.C.lf (Z.j wG) * Z.X (-f) * (Z.C.lf (Z.j wG))⁻¹

@[simp] theorem θ_Y (f : L) : Z.C.θ (Z.Y f) = Z.j (yG f) := by
  simp [Y, yG, xG]

theorem Y_eq {e : E} (he : Z.C.θ e = Z.j wG) (f : L) : Z.Y f = e * Z.X (-f) * e⁻¹ := by
  obtain ⟨a, rfl⟩ := Z.C.exists_ι (he.trans (Z.C.θ_lf _).symm)
  rw [Y, mul_inv_rev, ← Z.C.ι_neg, Z.C.cen (-a), mul_assoc (Z.C.ι a), mul_assoc (Z.C.ι a),
    Z.C.mul_ι, Z.C.ι_ι, add_neg_cancel, Z.C.ι_zero, one_mul, mul_assoc]

theorem Y_mem (f : L) : Z.Y f ∈ Z.τ := by
  obtain ⟨e, he, he'⟩ := Z.covW
  rw [Z.Y_eq he']; exact mul_mem (mul_mem he (Z.X_mem _)) (inv_mem he)

theorem Y_memσ {f : L} (h : Dp 0 f) : Z.Y f ∈ Z.σ := by
  obtain ⟨e, he, he'⟩ := Z.covK wG mi_w
  rw [Z.Y_eq he']; exact mul_mem (mul_mem he (Z.U_mem (dp_neg.2 h).re)) (inv_mem he)

/-- The lifted `SL₂`. -/
def S0 : Subgroup E := Subgroup.closure (Set.range Z.X ∪ Set.range Z.Y)

theorem X_S0 (f : L) : Z.X f ∈ Z.S0 := Subgroup.subset_closure (Or.inl ⟨f, rfl⟩)
theorem Y_S0 (f : L) : Z.Y f ∈ Z.S0 := Subgroup.subset_closure (Or.inr ⟨f, rfl⟩)

theorem S0_le {K : Subgroup E} (hX : ∀ f, Z.X f ∈ K) (hY : ∀ f, Z.Y f ∈ K) : Z.S0 ≤ K :=
  (Subgroup.closure_le _).2 (by rintro _ (⟨f, rfl⟩ | ⟨f, rfl⟩); exacts [hX f, hY f])

theorem S0_inj : Z.C.Inj Z.S0 := fun a ha => Z.hτ a (Z.S0_le Z.X_mem Z.Y_mem ha)

/-- Weyl elements. -/
def W (e : L) : E := Z.X e * Z.Y (-e⁻¹) * Z.X e

theorem θ_W (e : L) : Z.C.θ (Z.W e) = Z.j (xG e * yG (-e⁻¹) * xG e) := by simp [W]

theorem W_S0 (e : L) : Z.W e ∈ Z.S0 := mul_mem (mul_mem (Z.X_S0 _) (Z.Y_S0 _)) (Z.X_S0 _)

theorem W_memσ {e : L} (he : cj e = e) (h : ord e = 0) : Z.W e ∈ Z.σ := by
  have h1 : Z.X e ∈ Z.σ := Z.U_mem (dp_of_ord h).re
  exact mul_mem (mul_mem h1 (Z.Y_memσ (dp_of_ord (by simp [h])))) h1

/-- The lifted Weyl element. -/
def w : E := Z.W 1

@[simp] theorem θ_w : Z.C.θ Z.w = Z.j wG := by rw [w, θ_W, inv_one, ← w_eq]
theorem w_S0 : Z.w ∈ Z.S0 := Z.W_S0 _
theorem w_memσ : Z.w ∈ Z.σ := Z.W_memσ (map_one _) ord_one

/-- The lift of a fixed torus element. -/
def H (e : Lˣ) : E := Z.W e * Z.w⁻¹

theorem θ_H {e : Lˣ} (he : cj (e : L) = e) : Z.C.θ (Z.H e) = Z.j (tG e) := by
  rw [H, map_mul, map_inv, θ_W, θ_w, ← map_inv, ← map_mul, t_eq e he, ← w_eq]

theorem H_S0 (e : Lˣ) : Z.H e ∈ Z.S0 := mul_mem (Z.W_S0 _) (inv_mem Z.w_S0)

theorem H_memσ {e : Lˣ} (he : cj (e : L) = e) (h : ord (e : L) = 0) : Z.H e ∈ Z.σ :=
  mul_mem (Z.W_memσ he h) (inv_mem Z.w_memσ)

/-! ### Normalization -/

theorem tY {e : E} {b : Lˣ} (he : Z.C.θ e = Z.j (tG b)) (f : L) :
    e * Z.Y f = Z.Y (nm (sg b : L) * f) * e := by
  have h1 : Z.C.θ (Z.w⁻¹ * e * Z.w) = Z.j (tG (sg b)) := by
    rw [map_mul, map_mul, map_inv, θ_w, he, ← map_inv, ← map_mul, ← map_mul, mul_assoc,
      ← rk_t, ← rk_w, Rk.tw, inv_mul_cancel_left]; rfl
  have h2 := Z.tU h1 (cen (-f))
  rw [act_cen, mul_neg] at h2
  rw [Z.Y_eq Z.θ_w, Z.Y_eq Z.θ_w, X, X]
  calc e * (Z.w * Z.U (cen (-f)) * Z.w⁻¹) = Z.w * (Z.w⁻¹ * e * Z.w * Z.U (cen (-f))) * Z.w⁻¹ := by
        group
    _ = _ := by rw [h2]; group

theorem conj_S0 {e : E} {b : Lˣ} (he : Z.C.θ e = Z.j (tG b)) {s : E} (hs : s ∈ Z.S0) :
    e * s * e⁻¹ ∈ Z.S0 := by
  refine Z.S0_le (K := Z.S0.comap (MulAut.conj e).toMonoidHom) (fun f => ?_) (fun f => ?_) hs
  · change e * Z.U (cen f) * e⁻¹ ∈ Z.S0
    rw [Z.tU he, act_cen, mul_inv_cancel_right]; exact Z.X_S0 _
  · change e * Z.Y f * e⁻¹ ∈ Z.S0
    rw [Z.tY he, mul_inv_cancel_right]; exact Z.Y_S0 _

theorem t_comm (a b : Lˣ) : tG a * tG b = tG b * tG a := by
  rw [← rk_t, ← rk_t, ← map_mul, ← map_mul, mul_comm]

theorem comm_S0 {e s : E} {a b : Lˣ} (he : Z.C.θ e = Z.j (tG b)) (hs : s ∈ Z.S0)
    (hs' : Z.C.θ s = Z.j (tG a)) : Commute e s := by
  have : e * s * e⁻¹ = s := Z.S0_inj.eq (Z.conj_S0 he hs) hs (by
    rw [map_mul, map_mul, map_inv, he, hs', ← map_mul, t_comm, map_mul, mul_inv_cancel_right])
  exact mul_inv_eq_iff_eq_mul.1 this

end Ctx

end

end ShellLib.U3
