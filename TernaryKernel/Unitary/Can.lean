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

public import TernaryKernel.Unitary.Lift

/-! # The canonical lift of the Heisenberg group to a cover -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Un CoreLib.NC CoreLib.NC.Cov

variable {L : Type} [Field L] [QF L] [CharZero L] {A E : Type} [Group A] [Group E] {n : ℕ}
  [NeZero n] (C : Cov A E n) (u : Un L →* A)

/-- The central line. -/
def zc (f : L) : A := u (cen f)

theorem par_zc : Par (zc u) := fun s t => by rw [zc, cen_add, map_mul]; rfl

/-- The canonical lift. -/
def cu (x : Un L) : E := C.lf (u (rt (2 * n) x)) ^ (2 * n)

variable {C u}

theorem two_n_ne : ((2 * n : ℕ) : L) ≠ 0 :=
  Nat.cast_ne_zero.2 (mul_ne_zero two_ne_zero (NeZero.ne n))

theorem pow_eq_pow2 {e f : E} (h : C.θ e = C.θ f) : e ^ (2 * n) = f ^ (2 * n) := by
  rw [mul_comm, pow_mul, pow_mul, pow_eq_pow h]

theorem cu_eq {x : Un L} {e : E} (h : C.θ e = u (rt (2 * n) x)) : cu C u x = e ^ (2 * n) :=
  pow_eq_pow2 ((C.θ_lf _).trans h.symm)

theorem θ_cu (x : Un L) : C.θ (cu C u x) = u x := by
  rw [cu, map_pow, θ_lf, ← map_pow, rt_pow two_n_ne]

theorem cu_mem {S : Subgroup E} {x : Un L} (h : ∃ e ∈ S, C.θ e = u (rt (2 * n) x)) :
    cu C u x ∈ S := by
  obtain ⟨e, he, he'⟩ := h
  rw [cu_eq he']; exact pow_mem he _

theorem cu_act {e : E} (b : Lˣ) (h : ∀ x, C.θ e * u x = u (act b x) * C.θ e) (x : Un L) :
    e * cu C u x = cu C u (act b x) * e := by
  have h1 : C.θ (e * C.lf (u (rt (2 * n) x)) * e⁻¹) = u (rt (2 * n) (act b x)) := by
    rw [map_mul, map_mul, map_inv, θ_lf, h, mul_inv_cancel_right, rt_act]
  rw [cu_eq h1, conj_pow, inv_mul_cancel_right]; rfl

theorem can_comm_u (C : Cov A E n) (u : Un L →* A) (f : L) {e : E} {x : Un L} (he : C.θ e = u x) : Commute (C.can (zc u) f) e :=
  can_comm (par_zc u) f fun s => by rw [he]; exact (comm_of (a := cen s) rfl x).map u

theorem cu_cen (f : L) : cu C u (cen f) = C.can (zc u) f := by
  have hn : ((2 * n : ℕ) : L) ≠ 0 := two_n_ne
  rw [cu_eq (e := C.can (zc u) (((2 * n : ℕ) : L)⁻¹ * f)) (by rw [θ_can (par_zc u), rt_cen]; rfl),
    (par_can (par_zc u)).pow, mul_inv_cancel_left₀ hn]

theorem choose_two (k : ℕ) : ((2 * k).choose 2) = k * (2 * k - 1) := by
  rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ two_pos]

theorem cu_mul (x x' : Un L) : cu C u (x * x') = cu C u x * cu C u x' := by
  set N := 2 * n with hN
  set a := C.lf (u (rt N x))
  set b := C.lf (u (rt N x'))
  have ha : C.θ a = u (rt N x) := θ_lf _ _
  have hb : C.θ b = u (rt N x') := θ_lf _ _
  obtain ⟨d, hd⟩ := exists_cen (a := rt N (x * x')) (b := rt N x * rt N x')
    (by simp only [rt, y_scl, y_mul]; ring)
  obtain ⟨g, hg⟩ : ∃ g, g = bta (rt N x') (rt N x) := ⟨_, rfl⟩
  obtain ⟨c, hc0⟩ : ∃ c, c = C.can (zc u) g := ⟨_, rfl⟩
  obtain ⟨e, he0⟩ : ∃ e, e = C.can (zc u) d := ⟨_, rfl⟩
  have hc : C.θ c = u (cen g) := hc0 ▸ θ_can (par_zc u) g
  have he : C.θ e = u (cen d) := he0 ▸ θ_can (par_zc u) d
  obtain ⟨z, hz⟩ := C.exists_ι (e := b * a) (f := c * (a * b)) (by
    rw [map_mul, map_mul, map_mul, ha, hb, hc, ← map_mul, ← map_mul, ← map_mul, hg, ← swp])
  have hca : Commute (C.ι z * c) a := Commute.mul_left (C.commute_ι z a) (hc0 ▸ can_comm_u C u g ha)
  have hcb : Commute (C.ι z * c) b := Commute.mul_left (C.commute_ι z b) (hc0 ▸ can_comm_u C u g hb)
  have heab : Commute e (a * b) := he0 ▸ (can_comm_u C u d ha).mul_right (can_comm_u C u d hb)
  have hz0 : C.ι z ^ N.choose 2 = 1 := by
    rw [hN, choose_two, pow_mul, C.ι_pow_n, one_pow]
  have h1 : cu C u (x * x') = e ^ N * c ^ N.choose 2 * (cu C u x * cu C u x') := by
    rw [cu_eq (e := e * (a * b)) (by rw [hd, map_mul, map_mul, map_mul, map_mul, ha, hb, he]),
      heab.mul_pow, mul_pow_cen hca hcb (by rw [hz, mul_assoc]), (C.commute_ι z c).mul_pow, hz0,
      one_mul, ← mul_assoc]
    rfl
  have h2 : e ^ N * c ^ N.choose 2 = C.can (zc u) (N * d + (N.choose 2 : ℕ) * g) := by
    rw [hc0, he0, par_can (par_zc u), (par_can (par_zc u)).pow, (par_can (par_zc u)).pow]
  rw [h2] at h1
  have h3 : cen (N * d + (N.choose 2 : ℕ) * g) = 1 := by
    have hN0 : (N : L) ≠ 0 := two_n_ne
    have := congrArg (fun y => y ^ N) hd
    rw [rt_pow hN0, (comm_of (a := cen d) rfl _).mul_pow,
      mul_pow_cen (comm_of (a := cen g) rfl _) (comm_of rfl _) (hg ▸ swp _ _), rt_pow hN0, rt_pow hN0,
      ← mul_assoc, cen_pow, cen_pow, ← cen_add] at this
    exact (right_eq_mul.1 this)
  have h4 : cen ((N * d + (N.choose 2 : ℕ) * g) / n) = 1 := by
    rw [div_eq_inv_mul, ← rt_cen, h3]
    exact eq_one (by simp [rt, z_scl])
  rw [h1, can_eq (e := 1) (by rw [map_one, zc, h4, map_one]), one_pow, one_mul]

variable (C u) in
/-- The canonical lift as a homomorphism. -/
def cuH : Un L →* E := MonoidHom.mk' (cu C u) cu_mul

end

end ShellLib.U3
