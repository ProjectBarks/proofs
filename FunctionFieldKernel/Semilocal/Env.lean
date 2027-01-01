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

public import FunctionFieldKernel.Semilocal.Topo
public import FunctionFieldKernel.Embed.Global

/-!
# The semilocal setting: congruence filtration on `Dˣ`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Semilocal

open KernelCore Filter Topology
open KernelCore.Algebra (Q sc coord ofCoord qinv emb qemb Bd)
open KernelCore.Approx (pure bil sqn cj Ctx nv)
open KernelCore.Approx.Ctx (At)

noncomputable section

/-! ### Algebraic helpers -/

section Alg
variable {F : Type} [Field F] {a b : F}

theorem nrd_eq (x : Q F a b) : nrd x = x.re ^ 2 - bil x x := by simp [nrd, bil]; ring

@[simp] theorem bil_pure_left (x y : Q F a b) : bil (pure x) y = bil x y := rfl
@[simp] theorem bil_pure_right (x y : Q F a b) : bil x (pure y) = bil x y := rfl

/-- `p + q • pure x`. -/
def lin (x : Q F a b) (p q : F) : Q F a b := sc p + q • pure x

@[simp] theorem lin_re (x : Q F a b) (p q : F) : (lin x p q).re = p := by simp [lin]

theorem nrd_lin (x : Q F a b) (p q : F) : nrd (lin x p q) = p ^ 2 - bil x x * q ^ 2 := by
  simp [lin, nrd, bil]; ring

theorem lin_comm (x : Q F a b) (p q : F) : lin x p q * x = x * lin x p q := by
  ext <;> simp [lin] <;> ring

theorem lin_comm_lin (x : Q F a b) (p q p' q' : F) :
    lin x p q * lin x p' q' = lin x p' q' * lin x p q := by
  ext <;> simp [lin] <;> ring

theorem sqn_eq (x : Q F a b) : sqn x = x * qinv (star x) := by
  rw [sqn, qinv, nrd_star, star_star, mul_smul_comm]

theorem nrd_unit (u : (Q F a b)ˣ) : nrd (u : Q F a b) ≠ 0 :=
  KernelCore.Algebra.isUnit_iff_nrd.1 u.isUnit

theorem val_inv (u : (Q F a b)ˣ) : ((u⁻¹ : (Q F a b)ˣ) : Q F a b) = qinv u :=
  Units.inv_eq_of_mul_eq_one_right (KernelCore.Algebra.mul_qinv (nrd_unit u))

open Classical in
/-- Total conversion to units. -/
def toU (x : Q F a b) : (Q F a b)ˣ :=
  if h : nrd x = 0 then 1 else KernelCore.Algebra.mkUnit x h

theorem val_toU {x : Q F a b} (h : nrd x ≠ 0) : (toU x : Q F a b) = x := by
  rw [toU, dite_eq_right h]; rfl

/-- `sqn` as a unit. -/
def sqU (x : Q F a b) : (Q F a b)ˣ := toU (sqn x)

theorem val_sqU {x : Q F a b} (h : nrd x ≠ 0) : (sqU x : Q F a b) = sqn x :=
  val_toU (by rw [KernelCore.Approx.nrd_sqn h]; exact one_ne_zero)

theorem nrd_sqU (x : Q F a b) : nrd (sqU x : Q F a b) = 1 := by
  by_cases h : nrd x = 0
  · rw [sqU, toU, dite_eq_left (by simp [sqn, h])]; simp
  · rw [val_sqU h, KernelCore.Approx.nrd_sqn h]

/-- Commutator of norm-one elements, on raw quaternions. -/
def cm (s t : Q F a b) : Q F a b := s * t * star s * star t

theorem star_eq_inv {u : (Q F a b)ˣ} (h : nrd (u : Q F a b) = 1) :
    ((u⁻¹ : (Q F a b)ˣ) : Q F a b) = star (u : Q F a b) := by
  rw [val_inv, qinv, h, inv_one, one_smul]

open scoped commutatorElement in
theorem val_cm {s t : (Q F a b)ˣ} (hs : nrd (s : Q F a b) = 1) (ht : nrd (t : Q F a b) = 1) :
    ((⁅s, t⁆ : (Q F a b)ˣ) : Q F a b) = cm s t := by
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, star_eq_inv hs,
    star_eq_inv ht, cm]

variable {E : Type} [Field E] (f : F →+* E)

@[simp] theorem map_qinv (x : Q F a b) : qmap f (qinv x) = qinv (qmap f x) := by simp [qinv]
@[simp] theorem map_sqn (x : Q F a b) : qmap f (sqn x) = sqn (qmap f x) := by simp [sqn]
@[simp] theorem map_pure (x : Q F a b) : qmap f (pure x) = pure (qmap f x) := by
  ext <;> simp
@[simp] theorem map_bil (x y : Q F a b) : bil (qmap f x) (qmap f y) = f (bil x y) := by
  simp [bil]
@[simp] theorem map_lin (x : Q F a b) (p q : F) :
    qmap f (lin x p q) = lin (qmap f x) (f p) (f q) := by simp [lin]
@[simp] theorem map_cm (x y : Q F a b) : qmap f (cm x y) = cm (qmap f x) (qmap f y) := by
  simp [cm]

end Alg

/-! ### The setting -/

/-- A quaternion division algebra with a finite set of places containing the ramified ones. -/
structure Env (k : Type) [Field k] [FFld k] [RatF k] where
  X : Ctx k
  V : Finset (Place k)
  split : ∀ v ∉ V, KernelCore.Algebra.Splits (emb v X.a) (emb v X.b)
  inf : KernelCore.Algebra.Splits (toInf k X.a) (toInf k X.b)
  binorm : KernelCore.Embed.Binorm k

namespace Env

variable {k : Type} [Field k] [FFld k] [RatF k] (E : Env k)

abbrev D := E.X.D
abbrev U := E.X.Dˣ

def μ : KernelCore.Approx.Mod E.V := KernelCore.Approx.Mod.mk' E.V

/-- Radius of level `r`; level `0` is already deep. -/
def rad (r : ℕ) (v : Place k) : ℝ := E.μ.t (r + 3) v

variable {E}

theorem rad_pos (r : ℕ) (v : Place k) : 0 < E.rad r v := E.μ.t_pos _ v
theorem rad_anti (v : Place k) {r s : ℕ} (h : r ≤ s) : E.rad s v ≤ E.rad r v :=
  E.μ.t_anti v (by omega)
theorem rad_succ (r : ℕ) (v : Place k) : E.rad (r + 1) v = E.rad r v * ‖emb v E.μ.M‖ := by
  simp only [rad, KernelCore.Approx.Mod.t]; ring
theorem rad_le_one (r : ℕ) (v : Place k) : E.rad r v ≤ 1 := E.μ.t_le_one _ v
theorem rad_lt_one {v : Place k} (hv : v ∈ E.V) (r : ℕ) : E.rad r v < 1 :=
  pow_lt_one₀ (norm_nonneg _) (E.μ.lt v hv) (by omega)
theorem rad_succ_le_two {v : Place k} (hv : v ∈ E.V) (r : ℕ) :
    E.rad (r + 1) v ≤ E.rad r v * ‖(2 : Kv v)‖ := by
  rw [rad_succ]; exact mul_le_mul_of_nonneg_left (E.μ.two v hv) (rad_pos r v).le
theorem rad_lt_four {v : Place k} (hv : v ∈ E.V) (r : ℕ) : E.rad r v < ‖(4 : Kv v)‖ := by
  have h0 := E.μ.npos v
  have h2 := E.μ.two v hv
  refine (rad_anti v (Nat.zero_le r)).trans_lt ?_
  rw [rad, KernelCore.Approx.Mod.t, show (4 : Kv v) = 2 * 2 by norm_num, norm_mul, zero_add, pow_succ, pow_two]
  exact (mul_lt_of_lt_one_right (mul_pos h0 h0) (E.μ.lt v hv)).trans_le
    (mul_le_mul h2 h2 h0.le (norm_nonneg _))

theorem exists_rad_le (f : Place k → ℝ) (hf : ∀ v ∈ E.V, 0 < f v) :
    ∃ r, ∀ v ∈ E.V, E.rad r v ≤ f v :=
  (E.μ.exists_t_le f hf).imp fun r h v hv => (E.μ.t_anti v (Nat.le_add_right r 3)).trans (h v hv)

/-- `x` is small of level `r` on `V`. -/
abbrev Sm (r : ℕ) (x : E.D) : Prop := ∀ v ∈ E.V, At v (E.rad r v) x

theorem Sm.mono {r s : ℕ} {x : E.D} (h : E.Sm s x) (hrs : r ≤ s) : E.Sm r x :=
  fun v hv => (h v hv).mono (rad_anti v hrs)

theorem nrd_sub_one (x : E.D) : nrd x - 1 = 2 * (x - 1).re + nrd (x - 1) := by
  simp [nrd]; ring

theorem nrd_near {v : Place k} {t : ℝ} (ht : t ≤ 1) {x : E.D} (h : At v t (x - 1)) :
    nv v (nrd x - 1) ≤ t := by
  have h0 : 0 ≤ t := (norm_nonneg _).trans h.re
  have h1 := h.re
  have h2 := h.nrd
  rw [nrd_sub_one]
  simp only [nv, map_add, map_mul, map_ofNat] at h1 h2 ⊢
  refine KernelCore.Algebra.nadd_le_of ?_ (h2.trans (mul_le_of_le_one_left h0 ht))
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) KernelCore.Algebra.norm_two_le).trans h1

theorem nrd_norm_one {v : Place k} {t : ℝ} (ht : t < 1) {x : E.D} (h : At v t (x - 1)) :
    nv v (nrd x) = 1 := by
  have := (nrd_near ht.le h).trans_lt ht
  simp only [nv, map_sub, map_one] at this
  simpa using KernelCore.Algebra.norm_eq_of_sub_lt (x := emb v (nrd x)) (y := 1) (by simpa using this)

theorem at_one_of {v : Place k} {t : ℝ} (ht : t ≤ 1) {x : E.D} (h : At v t (x - 1)) :
    At v 1 x := by simpa using (h.mono ht).add (KernelCore.Approx.Ctx.at_one v)

theorem at_mul {v : Place k} {t : ℝ} (ht : t ≤ 1) {x y : E.D} (hx : At v t (x - 1))
    (hy : At v t (y - 1)) : At v t (x * y - 1) := by
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by rw [mul_sub, mul_one]; abel]
  exact (((at_one_of ht hx).mul hy).mono (one_mul t).le).add hx

theorem at_qinv {v : Place k} {t : ℝ} (ht : t < 1) {x : E.D} (hx : At v t (x - 1)) :
    At v t (qinv x - 1) := by
  have hn := nrd_norm_one ht hx
  have h0 : nrd x ≠ 0 := fun h => by simp [h, nv] at hn
  rw [show qinv x - 1 = -(qinv x * (x - 1)) by
    rw [mul_sub, KernelCore.Algebra.qinv_mul h0, mul_one, neg_sub]]
  have : At v 1 (qinv x) := by
    have := (at_one_of ht.le hx).star.smul (nrd x)⁻¹
    rwa [show nv v (nrd x)⁻¹ = 1 by simp only [nv] at hn ⊢; rw [map_inv₀, norm_inv, hn, inv_one],
      one_mul] at this
  exact ((this.mul hx).mono (one_mul t).le).neg

variable (E)

/-- Units congruent to `1` at level `r`. -/
def H (r : ℕ) : Subgroup E.U where
  carrier := {u | E.Sm r ((u : E.D) - 1)}
  one_mem' v _ := by simpa using KernelCore.Approx.Ctx.at_zero (X := E.X) (v := v) (rad_pos r v).le
  mul_mem' ha hb v hv := at_mul (rad_le_one r v) (ha v hv) (hb v hv)
  inv_mem' {u} ha v hv := by rw [val_inv]; exact at_qinv (rad_lt_one hv r) (ha v hv)

/-- Norm-one units. -/
def S : Subgroup E.U where
  carrier := {u | nrd (u : E.D) = 1}
  one_mem' := nrd_one
  mul_mem' {a b} ha hb := by
    change nrd ((a : E.D) * (b : E.D)) = 1; rw [nrd_mul, ha, hb, one_mul]
  inv_mem' {a} ha := by change nrd ((a⁻¹ : E.U) : E.D) = 1; rw [val_inv, KernelCore.Algebra.nrd_qinv, ha, inv_one]

/-- Norm-one units congruent to `1` at level `r`. -/
def F (r : ℕ) : Subgroup E.U := E.H r ⊓ E.S

variable {E}

theorem mem_H {r : ℕ} {u : E.U} : u ∈ E.H r ↔ E.Sm r ((u : E.D) - 1) := Iff.rfl
theorem mem_S {u : E.U} : u ∈ E.S ↔ nrd (u : E.D) = 1 := Iff.rfl
theorem mem_F {r : ℕ} {u : E.U} : u ∈ E.F r ↔ u ∈ E.H r ∧ nrd (u : E.D) = 1 := Iff.rfl
theorem H_anti {r s : ℕ} (h : r ≤ s) : E.H s ≤ E.H r := fun _ hu => Sm.mono hu h
theorem F_anti {r s : ℕ} (h : r ≤ s) : E.F s ≤ E.F r := inf_le_inf_right _ (H_anti h)

theorem nrd_ne {x : E.D} (h : x ≠ 0) : nrd x ≠ 0 := E.X.div x h

/-- Conjugation by any unit preserves `S`. -/
theorem conj_mem_S (c : E.U) {g : E.U} (hg : g ∈ E.S) : c * g * c⁻¹ ∈ E.S := by
  rw [mem_S] at *; simp [val_inv, hg, nrd_unit c]

theorem comm_mem_S (c d : E.U) : c * d * c⁻¹ * d⁻¹ ∈ E.S := by
  rw [mem_S]; simp [val_inv]; field_simp [nrd_unit c, nrd_unit d]

/-- `H 0` normalizes every level. -/
theorem conj_mem_H {r : ℕ} {c u : E.U} (hc : c ∈ E.H 0) (hu : u ∈ E.H r) :
    c * u * c⁻¹ ∈ E.H r := mem_H.2 fun v hv => by
  have h1 : At v 1 (c : E.D) := at_one_of (rad_le_one 0 v) (mem_H.1 hc v hv)
  have h2 : At v 1 ((c⁻¹ : E.U) : E.D) := at_one_of (rad_le_one 0 v) (mem_H.1 (inv_mem hc) v hv)
  have e : ((c * u * c⁻¹ : E.U) : E.D) - 1 = (c : E.D) * ((u : E.D) - 1) * ((c⁻¹ : E.U) : E.D) := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl
  rw [e]; simpa using (h1.mul (mem_H.1 hu v hv)).mul h2

theorem conj_mem_F {r : ℕ} {c u : E.U} (hc : c ∈ E.H 0) (hu : u ∈ E.F r) :
    c * u * c⁻¹ ∈ E.F r := ⟨conj_mem_H hc hu.1, conj_mem_S c hu.2⟩

theorem sqU_eq (u : E.U) : sqU (u : E.D) = u * (toU (star (u : E.D)))⁻¹ := by
  ext1; rw [val_sqU (nrd_unit u), sqn_eq, Units.val_mul, val_inv, val_toU (by simpa using nrd_unit u)]

theorem star_mem_H {r : ℕ} {u : E.U} (hu : u ∈ E.H r) : toU (star (u : E.D)) ∈ E.H r :=
  mem_H.2 fun v hv => by
    rw [val_toU (by simpa using nrd_unit u)]
    simpa using (mem_H.1 hu v hv).star

theorem sqU_mem_F {r : ℕ} {u : E.U} (hu : u ∈ E.H r) : sqU (u : E.D) ∈ E.F r :=
  ⟨by rw [sqU_eq]; exact mul_mem hu (inv_mem (star_mem_H hu) : _ ∈ E.H r), nrd_sqU _⟩

theorem toU_mem_H {r : ℕ} {x : E.D} (hx : nrd x ≠ 0) (h : E.Sm r (x - 1)) : toU x ∈ E.H r := by
  rw [mem_H, val_toU hx]; exact h

end Env

end

end Semilocal
