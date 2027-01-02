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

public import ThinPart.LevelTheory.EC.LieOps

@[expose] public section

set_option linter.all false

/-!
# The group of units of `F 0 / F K`
-/

namespace LevelTheory.EC

namespace Filt

variable {A : Type*} [Ring A] [Algebra ℚ A] (V : Filt A) (K : ℕ)

/-- An element of `F 0` with an inverse modulo `F K`. -/
structure PreUnit where
  val : A
  inv : A
  val_mem : val ∈ V.F 0
  inv_mem : inv ∈ V.F 0
  val_inv : val * inv - 1 ∈ V.F K
  inv_val : inv * val - 1 ∈ V.F K

variable {V K}

namespace PreUnit

def one : PreUnit V K := ⟨1, 1, V.one_mem, V.one_mem, by simp, by simp⟩

theorem mul_inv_aux {a b c d : A} (ha : a ∈ V.F 0) (hd : d ∈ V.F 0) (h1 : b * c - 1 ∈ V.F K)
    (h2 : a * d - 1 ∈ V.F K) : a * b * (c * d) - 1 ∈ V.F K := by
  have : a * b * (c * d) - 1 = a * (b * c - 1) * d + (a * d - 1) := by noncomm_ring
  rw [this]
  exact add_mem (V.mul' (V.mul' ha h1 (k := K) (by omega)) hd (by omega)) h2

def mul (u v : PreUnit V K) : PreUnit V K :=
  ⟨u.val * v.val, v.inv * u.inv, V.mul' u.val_mem v.val_mem le_rfl,
    V.mul' v.inv_mem u.inv_mem le_rfl, mul_inv_aux u.val_mem u.inv_mem v.val_inv u.val_inv,
    mul_inv_aux v.inv_mem v.val_mem u.inv_val v.inv_val⟩

def symm (u : PreUnit V K) : PreUnit V K :=
  ⟨u.inv, u.val, u.inv_mem, u.val_mem, u.inv_val, u.val_inv⟩

theorem inv_congr {u v : PreUnit V K} (h : u.val - v.val ∈ V.F K) : u.inv - v.inv ∈ V.F K := by
  have : u.inv - v.inv = -(u.inv * (u.val - v.val) * v.inv) - u.inv * (v.val * v.inv - 1) +
      (u.inv * u.val - 1) * v.inv := by noncomm_ring
  rw [this]
  exact add_mem (sub_mem (neg_mem (V.mul' (V.mul' u.inv_mem h (k := K) (by omega)) v.inv_mem
    (by omega))) (V.mul' u.inv_mem v.val_inv (by omega))) (V.mul' u.inv_val v.inv_mem (by omega))

end PreUnit

variable (V K) in
def resSetoid : Setoid (PreUnit V K) where
  r u v := u.val - v.val ∈ V.F K
  iseqv := ⟨fun u => by simp, symm_mem, trans_mem⟩

variable (V K) in
/-- The group of units of `F 0` modulo `F K`. -/
def Res : Type _ := Quotient (V.resSetoid K)

namespace Res

def mk (u : PreUnit V K) : V.Res K := Quotient.mk _ u

theorem mk_eq {u v : PreUnit V K} : mk u = mk v ↔ u.val - v.val ∈ V.F K := Quotient.eq (r := V.resSetoid K)

instance : Mul (V.Res K) := ⟨Quotient.map₂ PreUnit.mul fun _ _ h _ v h' =>
  mul_congr (PreUnit.val_mem _) v.val_mem h h'⟩

instance : One (V.Res K) := ⟨mk PreUnit.one⟩

instance : Inv (V.Res K) := ⟨Quotient.map PreUnit.symm fun _ _ h => PreUnit.inv_congr h⟩

theorem ind {P : V.Res K → Prop} (h : ∀ u, P (mk u)) (r : V.Res K) : P r := Quotient.ind h r

theorem mk_mul (u v : PreUnit V K) : mk u * mk v = mk (u.mul v) := rfl
theorem mk_inv (u : PreUnit V K) : (mk u)⁻¹ = mk u.symm := rfl

instance : Group (V.Res K) where
  mul_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact mk_eq.2 (by simp [PreUnit.mul, mul_assoc])
  one_mul a := by
    induction a using ind
    exact mk_eq.2 (by simp [PreUnit.mul, PreUnit.one])
  mul_one a := by
    induction a using ind
    exact mk_eq.2 (by simp [PreUnit.mul, PreUnit.one])
  inv_mul_cancel a := by
    induction a using ind with | h u => exact mk_eq.2 u.inv_val

/-- A representative. -/
noncomputable def val (r : V.Res K) : A := (Quotient.out (s := V.resSetoid K) r).val

theorem val_mem (r : V.Res K) : r.val ∈ V.F 0 := (Quotient.out (s := V.resSetoid K) r).val_mem

theorem val_mk (u : PreUnit V K) : (mk u).val - u.val ∈ V.F K :=
  Quotient.exact (s := V.resSetoid K) (Quotient.out_eq (mk u))

theorem val_one : (1 : V.Res K).val - 1 ∈ V.F K := val_mk _

theorem val_mul (r s : V.Res K) : (r * s).val - r.val * s.val ∈ V.F K := by
  have := val_mk ((Quotient.out (s := V.resSetoid K) r).mul (Quotient.out s))
  rwa [← mk_mul, show mk (Quotient.out (s := V.resSetoid K) r) = r from Quotient.out_eq _,
    show mk (Quotient.out (s := V.resSetoid K) s) = s from Quotient.out_eq _] at this

theorem eq_iff {r s : V.Res K} : r = s ↔ r.val - s.val ∈ V.F K := by
  have := mk_eq (u := Quotient.out (s := V.resSetoid K) r) (v := Quotient.out s)
  rwa [show mk (Quotient.out (s := V.resSetoid K) r) = r from Quotient.out_eq _,
    show mk (Quotient.out (s := V.resSetoid K) s) = s from Quotient.out_eq _] at this

/-- The class of a unit of `A` that lies in `F 0` with its inverse. -/
def ofUnit (u : Aˣ) (h : (u : A) ∈ V.F 0) (h' : ((u⁻¹ : Aˣ) : A) ∈ V.F 0) : V.Res K :=
  mk ⟨u, (u⁻¹ : Aˣ), h, h', by simp, by simp⟩

theorem val_ofUnit (u : Aˣ) (h : (u : A) ∈ V.F 0) (h' : ((u⁻¹ : Aˣ) : A) ∈ V.F 0) :
    (ofUnit (K := K) u h h').val - u ∈ V.F K := val_mk _

/-- Reduction of a group of integral units. -/
def red {H : Type*} [Group H] (ρ : H →* A) (hρ : ∀ h, ρ h ∈ V.F 0) : H →* V.Res K where
  toFun h := mk ⟨ρ h, ρ h⁻¹, hρ h, hρ _, by simp [← map_mul], by simp [← map_mul]⟩
  map_one' := mk_eq.2 (by simp [PreUnit.one])
  map_mul' _ _ := mk_eq.2 (by simp [PreUnit.mul])

theorem val_red {H : Type*} [Group H] (ρ : H →* A) (hρ : ∀ h, ρ h ∈ V.F 0) (h : H) :
    (red (K := K) ρ hρ h).val - ρ h ∈ V.F K := val_mk _

open scoped Classical in
/-- The exponential in `Res K`, set to `1` outside `F 2`. -/
noncomputable def exp (hK : 2 ≤ K) (x : A) : V.Res K :=
  if hx : x ∈ V.F 2 then mk ⟨texp K x, texp K (-x), texp_mem0 hx, texp_mem0 (neg_mem hx),
    texp_mul_neg hK le_rfl hx, by simpa using texp_mul_neg hK le_rfl (neg_mem hx)⟩ else 1

variable (hK : 2 ≤ K) {x y : A}

theorem val_exp (hx : x ∈ V.F 2) : ((exp (V := V) hK) x).val - texp K x ∈ V.F K := by
  rw [exp, dite_eq_left hx]; exact val_mk _

theorem exp_zero : (exp (V := V) hK) 0 = 1 := eq_iff.2 <| by
  have := val_exp hK (zero_mem (V.F 2))
  rw [texp_zero] at this
  exact trans_mem this (symm_mem val_one)

theorem exp_neg (hx : x ∈ V.F 2) : (exp (V := V) hK) (-x) = ((exp (V := V) hK) x)⁻¹ := by
  rw [exp, exp, dite_eq_left hx, dite_eq_left (neg_mem hx), mk_inv]
  exact mk_eq.2 (by simp [PreUnit.symm])

theorem exp_sub_mem_iff {j : ℤ} (hj : j ≤ K) (hx : x ∈ V.F 2) (hy : y ∈ V.F 2) :
    ((exp (V := V) hK) x).val - ((exp (V := V) hK) y).val ∈ V.F j ↔ x - y ∈ V.F j := by
  rw [← texp_sub_mem_iff hK le_rfl hx hy]
  have h1 := V.le (val_exp hK hx) hj
  have h2 := V.le (val_exp hK hy) hj
  exact ⟨fun h => trans_mem (trans_mem (symm_mem h1) h) h2,
    fun h => trans_mem (trans_mem h1 h) (symm_mem h2)⟩

theorem exp_eq_iff (hx : x ∈ V.F 2) (hy : y ∈ V.F 2) : (exp (V := V) hK) x = (exp (V := V) hK) y ↔ x - y ∈ V.F K := by
  rw [eq_iff, exp_sub_mem_iff hK le_rfl hx hy]

theorem exp_lmul (hx : x ∈ V.F 2) (hy : y ∈ V.F 2) :
    (exp (V := V) hK) (lmul K x y) = (exp (V := V) hK) x * (exp (V := V) hK) y := eq_iff.2 <|
  trans_mem (trans_mem (trans_mem (val_exp hK (lmul_mem hK le_rfl hx hy)) (texp_lmul hK hx hy))
    (symm_mem (mul_congr (val_mem _) (texp_mem0 hy) (val_exp hK hx) (val_exp hK hy))))
    (symm_mem (val_mul _ _))

theorem exp_lad (hx : x ∈ V.F 2) (hy : y ∈ V.F 2) :
    (exp (V := V) hK) (lad K x y) = (exp (V := V) hK) x * (exp (V := V) hK) y * ((exp (V := V) hK) x)⁻¹ := by
  rw [← exp_neg hK hx]
  refine eq_iff.2 ?_
  have hn := neg_mem hx
  have h1 := mul_congr (val_mem _) (texp_mem0 hy) (val_exp hK hx) (val_exp hK hy)
  have h2 := mul_congr (val_mem _) (texp_mem0 hn) (trans_mem (val_mul _ _) h1) (val_exp hK hn)
  exact trans_mem (trans_mem (trans_mem (val_exp hK (lad_mem hK le_rfl hx hy))
    (texp_lad hK hx hy)) (symm_mem h2)) (symm_mem (val_mul _ _))

theorem exp_intertwine {r : V.Res K} (hx : x ∈ V.F 2) (hy : y ∈ V.F 2)
    (h : r.val * x - y * r.val ∈ V.F K) : r * (exp (V := V) hK) x * r⁻¹ = (exp (V := V) hK) y := by
  rw [mul_inv_eq_iff_eq_mul]
  refine eq_iff.2 ?_
  have h1 := mul_congr r.val_mem (texp_mem0 hx) (by simp : r.val - r.val ∈ V.F K) (val_exp hK hx)
  have h2 := mul_congr (val_mem _) r.val_mem (val_exp hK hy) (by simp : r.val - r.val ∈ V.F K)
  exact trans_mem (trans_mem (trans_mem (trans_mem (val_mul _ _) h1) (texp_intertwine hx hy h))
    (symm_mem h2)) (symm_mem (val_mul _ _))

end Res

end Filt

end LevelTheory.EC
