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

public import TernaryKernel.Unitary.Tor2

/-! # The Bruhat relations hold upstairs -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open Un CoreLib.NC CoreLib.NC.Cov

variable {L : Type} [Field L] [QF L] [QV L] {A E : Type} [Group A] [Group E] {n : ℕ}
  [CharZero L] [NeZero n]

namespace Ctx

variable (Z : Ctx L A E n)

theorem big_eq {l l' r r' : Un L} {a a' : Lˣ} (h : Z.j (rk.big l a r) = Z.j (rk.big l' a' r')) :
    Z.R.big l a r = Z.R.big l' a' r' := by
  obtain ⟨rfl, rfl, rfl⟩ := big_inj (Z.hj h); rfl

theorem rel_of {x : Un L} (hx : x ≠ 1) (h : Z.R.InBig x) : Z.R.Rel x := by
  obtain ⟨l, a, r, h⟩ := h
  have h' := congrArg Z.C.θ h
  rw [θ_wuw, θ_big, rel_rk hx] at h'
  exact h.trans (Z.big_eq h'.symm)

theorem inBig_of_mem {S : Subgroup E} (hS : Z.C.Inj S) {x : Un L} (hx : x ≠ 1) (hw : Z.w ∈ S)
    (h1 : Z.U x ∈ S) (h2 : Z.U x.lam ∈ S) (h3 : Z.T x.al ∈ S) (h4 : Z.U x.rho ∈ S) :
    Z.R.InBig x :=
  ⟨_, _, _, hS.eq (mul_mem (mul_mem hw h1) hw)
    (mul_mem (mul_mem (mul_mem h2 h3) hw) h4 : Z.R.big x.lam x.al x.rho ∈ S)
    (by rw [θ_wuw, θ_big, rel_rk hx])⟩

theorem inBig_cen {x : Un L} (hx : x ≠ 1) (h : x.y = 0) : Z.R.InBig x := by
  have c : ∀ {y : Un L}, y.y = 0 → Z.U y ∈ Z.S0 := fun hy => by rw [eq_cen hy]; exact Z.X_S0 _
  refine Z.inBig_of_mem Z.S0_inj hx Z.w_S0 (c h) (c (by simp [y_lam hx, h])) (Z.T_S0 ?_)
    (c (by simp [y_rho hx, h]))
  rw [val_al hx, map_neg, map_inv₀, cj_z_of h, cj_z_of h]

theorem inBig_unit {x : Un L} (hx : x ≠ 1) (h : ord x.z = 0) : Z.R.InBig x :=
  Z.inBig_of_mem Z.hσ hx Z.w_memσ (Z.U_mem (dp_of_ord h))
    (Z.U_mem (dp_of_ord (by rw [ord_lam hx, h, neg_zero])))
    (Z.T_memσ (by rw [ord_al hx, h, neg_zero]))
    (Z.U_mem (dp_of_ord (by rw [ord_rho hx, h, neg_zero])))

theorem inBig_even {x : Un L} (hx : x ≠ 1) (h : Even (ord x.z)) : Z.R.InBig x := by
  obtain ⟨k, hk⟩ := h
  refine Rk.InBig.conj' (b := pi ^ (-k)) (Z.inBig_unit (act_ne hx) ?_)
  rw [z_act, ord_mul (nm_ne (Units.ne_zero _)) (z_ne hx), ord_nm, ord_uzpow, ord_pi]; omega

theorem mid_ne {x x' : Un L} (hx : x ≠ 1) (hx' : x' ≠ 1) (h : x * x' ≠ 1) : mid x x' ≠ 1 :=
  ne_one (by
    rw [z_mid hx hx']
    exact div_ne_zero (neg_ne_zero.2 (z_ne h)) (mul_ne_zero (z_ne hx) (z_ne hx')))

theorem inBig_left {x x' : Un L} (hx : x ≠ 1) (hx' : x' ≠ 1) (h : x * x' ≠ 1)
    (h1 : Z.R.InBig x') (h2 : Z.R.InBig (mid x x')) (h3 : Z.R.InBig (x * x')) :
    Z.R.InBig x := by
  have hm := mid_ne hx hx' h
  obtain ⟨d, hd⟩ := Z.C.exists_ι (e := Z.R.w * Z.R.u x * Z.R.w)
    (f := Z.R.big x.lam x.al x.rho) (by rw [θ_wuw, θ_big, rel_rk hx])
  have e1 := Rk.prod_eq (a := 1) hd (Z.rel_of hx' h1) (Z.rel_of hm h2) rfl rfl rfl
  have e2 := Rk.prod_eq (a := 1) (R := rk) (p := 1) ((rel_rk hx).trans (one_mul _).symm) (rel_rk hx')
    (rel_rk hm) rfl rfl rfl
  rw [one_mul, rel_rk h] at e2
  rw [Z.rel_of h h3, ← Z.big_eq (congrArg Z.j e2.symm)] at e1
  have hd0 : Z.C.ι d = 1 := (right_eq_mul.1 e1)
  exact ⟨_, _, _, by rw [hd, hd0, one_mul]⟩

theorem inBig_odd {x : Un L} (hx : x ≠ 1) (hy : x.y ≠ 0) (h : Odd (ord x.z)) : Z.R.InBig x := by
  obtain ⟨hf, hf'⟩ := odd_re hx h
  set x' : Un L := cen (-re x.z)
  have hz' : x'.z = -re x.z := re_of (by rw [map_neg, cj_re])
  have hx' : x' ≠ 1 := ne_one (by rw [hz']; exact neg_ne_zero.2 hf)
  have hz : (x * x').z = -imz x.y := by
    rw [z_mul, hz', y_cen, mul_zero, sub_zero, imz_eq']; ring
  have hxx : x * x' ≠ 1 := ne_one (by rw [hz]; exact neg_ne_zero.2 (imz_ne hy))
  have ho : ord (x * x').z = 2 * ord x.y := by rw [hz, ord_neg, ord_imz hy]
  refine Z.inBig_left hx hx' hxx (Z.inBig_cen hx' rfl) (Z.inBig_even (mid_ne hx hx' hxx) ?_)
    (Z.inBig_even hxx ⟨ord x.y, by rw [ho]; ring⟩)
  rw [z_mid hx hx', ord_div (neg_ne_zero.2 (z_ne hxx)) (mul_ne_zero (z_ne hx) (z_ne hx')),
    ord_neg, ho, ord_mul (z_ne hx) (z_ne hx'), hz', ord_neg, hf']
  exact ⟨ord x.y - ord x.z, by ring⟩

theorem inBig (x : Un L) (hx : x ≠ 1) : Z.R.InBig x := by
  by_cases hy : x.y = 0
  · exact Z.inBig_cen hx hy
  rcases Int.even_or_odd (ord x.z) with h | h
  · exact Z.inBig_even hx h
  · exact Z.inBig_odd hx hy h

/-- The lifted group. -/
def M : Subgroup E := Rk.sec Z.inBig

theorem M_inj : Z.C.Inj Z.M := inj_of fun e he h => by
  rcases he with ⟨a, x, rfl⟩ | ⟨l, a, r, rfl⟩
  · change Z.C.θ (Z.T a * Z.U x) = 1 at h
    rw [map_mul, θ_T, θ_U, ← map_mul, ← map_one Z.j] at h
    obtain ⟨rfl, rfl⟩ := tu_eq_one (Z.hj h)
    simp
  · rw [θ_big, ← map_one Z.j] at h
    exact absurd (Z.hj h) (big_ne_one _ _ _)

theorem M_cov (g : Gm L) : ∃ e ∈ Z.M, Z.C.θ e = Z.j g := by
  rcases exists_cell g with ⟨a, x, rfl⟩ | ⟨l, a, r, rfl⟩
  · exact ⟨Z.T a * Z.U x, Rk.nf_small (R := Z.R) a x, by simp⟩
  · exact ⟨_, Rk.nf_big (R := Z.R) l a r, Z.θ_big _ _ _⟩

/-- The abstract splitting theorem. -/
theorem split : ∃ s : Gm L →* E, (∀ g, Z.C.θ (s g) = Z.j g) ∧ ∀ g, MI (mv g) → s g ∈ Z.σ := by
  obtain ⟨s, hs⟩ := Z.M_inj.exists_section Z.j Z.M_cov
  refine ⟨s, fun g => (hs g).2, fun g hg => ?_⟩
  have key : ∀ {g : Gm L} {e : E}, e ∈ Z.M → Z.C.θ e = Z.j g → e ∈ Z.σ → g ∈ Z.σ.comap s :=
    fun he he' h => by
      rw [Subgroup.mem_comap, Z.M_inj.eq (hs _).1 he ((hs _).2.trans he'.symm)]; exact h
  exact gen_K (S := Z.σ.comap s) (fun x hx => key (Rk.u_sec Z.inBig x) (Z.θ_U x) (Z.U_mem hx))
    (fun a ha => key (Rk.t_sec Z.inBig a) (Z.θ_T a) (Z.T_memσ ha))
    (key (Rk.w_sec Z.inBig) Z.θ_w Z.w_memσ) hg

end Ctx

end

end ShellLib.U3
