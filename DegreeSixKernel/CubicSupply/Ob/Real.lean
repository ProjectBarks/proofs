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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CubicSupply.Ob.Glob
public import DegreeSixKernel.CubicSupply.Ob.Idl
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Realization of a family of local pairs -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {v : Place} {I : Invol Z} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}
  {V : Finset Place} {k : ℕ}

/-- The element of `Γ` with underlying element `x`. -/
def mkΓ {x : Z.D} (h : nrdQ x = 1) (hx : ∀ v, GD v 0 x) : Z.Gamma :=
  ⟨mkG x h, (mem_gamma' _).2 (mem_O_iff_dp.2 hx)⟩

theorem nrd_eq_one {x : Z.D} (h : ∀ v, Uv v x) : nrdQ x = 1 := by
  obtain ⟨a, ha⟩ := exists_int_of_vdeep (q := nrdQ x) fun v => gd_nrd (h v).2.1
  obtain ⟨b, hb⟩ := exists_int_of_vdeep (q := (nrdQ x)⁻¹) fun v => (h v).nrd
  have hp := KernelCore.AM.nrdQ_pos (h (placeOf 2 Nat.prime_two)).1
  have hab : a * b = 1 := by
    have : (a : ℚ) * b = 1 := by rw [ha, hb, mul_inv_cancel₀ hp.ne']
    exact_mod_cast this
  rw [← ha] at hp ⊢
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with rfl | rfl
  · simp
  · norm_num at hp

theorem uv_of_inU {u : Z.D} (h : InU I V k v u) : Uv v u := ⟨h.1.2, h.2.1, h.2.2.1⟩

theorem tOf_conj {ξ η : Z.D} (hξ : UnC I ξ) (hη : UnC I η) {g g' : Z.G}
    (h : val g' = ξ⁻¹ * val g * η) : I.tOf g' = ξ⁻¹ * I.tOf g * ξ := by
  unfold Invol.tOf
  rw [Ord.val_inv, Ord.val_inv, h]
  calc _ = ξ⁻¹ * val g * (η * I.s * η⁻¹) * (val g)⁻¹ * ξ * I.s⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
    _ = ξ⁻¹ * (val g * I.s * (val g)⁻¹ * (ξ * I.s⁻¹)) := by
        rw [hη.1.eq, mul_inv_cancel_right₀ hη.2]; simp only [mul_assoc]
    _ = _ := by rw [hξ.1.inv_right₀.eq]; simp only [mul_assoc]

theorem cjD_s {c : Z.D} (hc : UnC I c) : cjD hc.2 I.s = I.s := by
  rw [cjD_apply, hc.1.eq, mul_inv_cancel_right₀ hc.2]

theorem nrd_cjD {c : Z.D} (hc : c ≠ 0) (z : Z.D) : nrdQ (cjD hc z) = nrdQ z := by
  rw [cjD_apply, map_mul, map_mul, nrdQ_inv, mul_right_comm, mul_inv_cancel₀ (nrd_ne hc),
    one_mul]

theorem hOf_conj {c : Z.D} (hc : c ≠ 0) {g g' : Z.G} (h : I.tOf g' = cjD hc (I.tOf g)) :
    I.hOf g' = cjD hc (I.hOf g) := by
  rw [Invol.hOf, Invol.hOf, h, map_smul, map_add, map_add, map_ofNat, map_inv₀]

/-- The conditions on the fixed places. -/
structure DeepV (Q : QM I w) (V : Finset Place) (k level : ℕ) : Prop where
  ne : level ≠ 0
  le : level ≤ k
  sub : ∀ v : Place, v.prime ∣ level → v ∈ V
  g : ∀ v ∈ V, GD v k (val Q.M.g - 1)
  t : ∀ v ∈ V, GD v k (I.tOf Q.M.g - 1)
  s : ∀ v ∉ V, Uv v I.s

theorem DeepV.inNO {Q : QM I w} {level : ℕ} (D : DeepV Q V k level) {x : Z.D}
    (h0 : ∀ v, GD v 0 x) (h1 : ∀ v ∈ V, GD v k (x - 1)) : Z.InNO level (x - 1) := by
  refine (inNO_iff' D.ne _).2 fun v => ?_
  by_cases hv : v ∈ V
  · have : ordN v level ≤ k := (Nat.factorization_lt _ D.ne).le.trans D.le
    exact (h1 v hv).mono (by exact_mod_cast this)
  · have : ordN v level = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => hv (D.sub v h)
    rw [this]; exact (h0 v).sub gd_one

theorem gd_conj_sub {u t : Z.D} (hu : Uv v u) {n : ℤ} (h : GD v n (t - 1)) :
    GD v n (u * t * u⁻¹ - 1) := by
  have := (hu.2.1.mul h).mul hu.2.2
  rw [zero_add, add_zero] at this
  rwa [mul_sub, sub_mul, mul_one, mul_inv_cancel₀ hu.1] at this

theorem gd_prod_sub {u g u' : Z.D} (hu : Uv v u) (hu' : Uv v u') {n : ℤ}
    (h1 : GD v n (u - 1)) (h2 : GD v n (g - 1)) (h3 : GD v n (u' - 1)) :
    GD v n (u * g * u'⁻¹ - 1) := by
  have := (((gd_congr (hu.2.1.mul h2) (zero_add n)).add h1).sub h3).mul hu'.2.2
  rw [add_zero] at this
  rwa [show (u * (g - 1) + (u - 1) - (u' - 1)) * u'⁻¹ = u * g * u'⁻¹ - u' * u'⁻¹ by
    simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul]; abel,
    mul_inv_cancel₀ hu'.1] at this

/-- `g` lies over `h = 1 + w`, and some right translate of `g` by an element of the
centralizer of `s` commutes with `w`. -/
def OverR (I : Invol Z) (ψ : L →ₐ[ℚ] Z.D) (w : 𝓞 L) (g : Z.Gamma) : Prop :=
  I.hOf g = ψ (1 + (w : L)) ∧ Commute (ψ w) I.s ∧
    ∃ y : Z.G, Commute (val y) I.s ∧ Commute (Z.elt g * val y) (ψ w)

/-- `g` realizes the targets `x` through `ξ`. -/
structure Rz (Q : QM I w) (V : Finset Place) (k : ℕ) (x : Place → Z.D) (ξ : Z.D)
    (g : Z.Gamma) : Prop where
  u : UnC I ξ
  loc : ∀ v, InU I V k v (ξ⁻¹ * x v)
  t : I.tOf g = ξ⁻¹ * I.tOf Q.M.g * ξ

/-- A family of trivial class gives an element of `Γ`. -/
theorem exists_rz (Q : QM I w) (E : Eich I V k) {level : ℕ} (D : DeepV Q V k level)
    (h3 : finrank ℚ L = 3) {x y : Place → Z.D} (B : Fam Q.M V x y) (hx : tot E x = 1)
    (hy : tot E y = 1) {ε : (𝓞 L)ˣ} (hε : NormOne ε) :
    ∃ ξ g, Rz Q V k x ξ g ∧ ∃ (ψ : L →ₐ[ℚ] Z.D) (t e : Z.Gamma), OverR I ψ w g ∧
      I.Deep level g t ∧ Z.elt e = ψ ((ε : 𝓞 L) : L) := by
  obtain ⟨ξ, hξ, lx⟩ := E.lift x B.tx hx
  obtain ⟨η, hη, ly⟩ := E.lift y B.ty hy
  have hξ' := unc_inv hξ
  have eg : ∀ v, ξ⁻¹ * val Q.M.g * η =
      ξ⁻¹ * x v * ((x v)⁻¹ * val Q.M.g * y v) * (η⁻¹ * y v)⁻¹ := fun v => by
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left₀ (B.tx.1 v).2,
      mul_inv_cancel_left₀ (B.ty.1 v).2]
  have ug : ∀ v, Uv v (ξ⁻¹ * val Q.M.g * η) := fun v => by
    rw [eg v]; exact ((uv_of_inU (lx v)).mul (B.pr v).g).mul (uv_of_inU (ly v)).inv
  let g : Z.Gamma := mkΓ (nrd_eq_one ug) fun v => (ug v).2.1
  have ht : I.tOf g = ξ⁻¹ * I.tOf Q.M.g * ξ := tOf_conj hξ hη rfl
  have ht' : I.tOf g = cjD hξ'.2 (I.tOf Q.M.g) := by rw [ht, cjD_apply, inv_inv]
  have ec : ∀ v z, cjD hξ'.2 z = ξ⁻¹ * x v * ((x v)⁻¹ * z * x v) * (ξ⁻¹ * x v)⁻¹ := fun v z => by
    rw [cjD_apply]
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left₀ (B.tx.1 v).2]
  have nt : nrdQ (cjD hξ'.2 (I.tOf Q.M.g)) = 1 := by rw [nrd_cjD, Q.nrd_t]
  have dt : ∀ v ∈ V, GD v k (cjD hξ'.2 (I.tOf Q.M.g) - 1) := fun v hv => by
    have := gd_conj_sub (uv_of_inU (lx v)) (D.t v hv)
    rw [ec v]; simpa only [(B.fix v hv).1, inv_one, one_mul, mul_one] using this
  have ut : ∀ v, GD v 0 (cjD hξ'.2 (I.tOf Q.M.g)) := fun v => by
    by_cases hv : v ∈ V
    · simpa using ((dt v hv).mono (by omega)).add gd_one
    · rw [← ht', Invol.tOf, Ord.val_inv]
      exact gd_mul0 (gd_mul0 (gd_mul0 (ug v).2.1 (D.s v hv).2.1) (ug v).2.2) (D.s v hv).2.2
  have ne : nrdQ (cjD hξ'.2 (Q.M.ψ ((ε : 𝓞 L) : L))) = 1 := by
    rw [nrd_cjD, nrd_emb' h3, hε, one_pow]
  have ue : ∀ v, GD v 0 (cjD hξ'.2 (Q.M.ψ ((ε : 𝓞 L) : L))) := fun v => by
    rw [ec v]
    exact gd_mul0 (gd_mul0 (lx v).2.1 ((B.pr v).o ε)) (lx v).2.2.1
  have ny : nrdQ (η⁻¹ * ξ) = 1 := by
    have := nrd_eq_one ug
    rw [map_mul, map_mul, nrdQ_val, mul_one, nrdQ_inv] at this
    rw [map_mul, nrdQ_inv, ← eq_of_inv_mul_eq_one this, inv_mul_cancel₀ (nrd_ne hξ.2)]
  refine ⟨ξ, g, ⟨hξ, lx, ht⟩, (cjD hξ'.2).comp Q.M.ψ, mkΓ nt ut, mkΓ ne ue,
    ⟨?_, ?_, mkG _ ny, (unc_mul (unc_inv hη) hξ).1, ?_⟩,
    ⟨ht'.symm, D.inNO (fun v => (ug v).2.1) fun v hv => ?_, D.inNO ut dt⟩, rfl⟩
  · rw [hOf_conj hξ'.2 ht', Q.M.h]; rfl
  · have := (Q.M.cs w).map (cjD hξ'.2); rwa [cjD_s hξ'] at this
  · change Commute (ξ⁻¹ * val Q.M.g * η * (η⁻¹ * ξ)) (cjD hξ'.2 (Q.M.ψ w))
    rw [mul_assoc, mul_inv_cancel_left₀ hη.2]
    have := (Q.comm_g w).symm.map (cjD hξ'.2)
    rwa [cjD_apply, inv_inv] at this
  · change GD v k (ξ⁻¹ * val Q.M.g * η - 1)
    have := gd_prod_sub (uv_of_inU (lx v)) (uv_of_inU (ly v)) ((lx v).2.2.2 hv) (D.g v hv)
      ((ly v).2.2.2 hv)
    rw [eg v]; simpa only [(B.fix v hv).1, (B.fix v hv).2, inv_one, one_mul, mul_one] using this

/-! ## Distinctness -/

theorem QM.comm_w (Q : QM I w) {x : Z.D} (h : Commute x (I.tOf Q.M.g)) :
    Commute x (Q.M.ψ w) := by
  have h1 : Commute x (I.hOf Q.M.g) :=
    (((Commute.ofNat_right x 2).add_right h).add_right h.inv_right₀).smul_right _
  rw [Q.M.h, map_add, map_one] at h1
  simpa using h1.sub_right (Commute.one_right x)

theorem Rz.exists_phi {Q : QM I w} {x x' : Place → Z.D} {ξ ξ' : Z.D} {g g' : Z.Gamma}
    (R : Rz Q V k x ξ g) (R' : Rz Q V k x' ξ' g') (h : g' ∈ I.dcoset g) :
    ∃ φ : L, φ ≠ 0 ∧ ∀ v, Uv v ((x' v)⁻¹ * Q.M.ψ φ * x v) := by
  obtain ⟨c, d, hc, hd, rfl⟩ := h
  have uc : UnC I (Z.elt c) := ⟨hc, elt_ne c⟩
  have uφ := unc_mul (unc_mul R'.u uc) (unc_inv R.u)
  have e := R'.t
  rw [tOf_mul hc hd, elt_inv, R.t] at e
  have hcomm : Commute (ξ' * Z.elt c * ξ⁻¹) (I.tOf Q.M.g) := by
    calc ξ' * Z.elt c * ξ⁻¹ * I.tOf Q.M.g
        = ξ' * (Z.elt c * (ξ⁻¹ * I.tOf Q.M.g * ξ) * (Z.elt c)⁻¹) * (Z.elt c * ξ⁻¹) := by
          simp only [mul_assoc, inv_mul_cancel_left₀ uc.2, mul_inv_cancel₀ R.u.2, mul_one]
      _ = _ := by
          rw [e]; simp only [mul_assoc, mul_inv_cancel_left₀ R'.u.2]
  obtain ⟨φ, hφ⟩ := Q.cen_t uφ.1 (Q.comm_w hcomm) hcomm
  refine ⟨φ, fun h0 => uφ.2 (by rw [hφ, h0, map_zero]), fun v => ?_⟩
  have ucv : Uv v (Z.elt c) := ⟨uc.2, gd_of_mem (elt_mem c), by
    rw [← elt_inv]; exact gd_of_mem (elt_mem c⁻¹)⟩
  have := ((uv_of_inU (R'.loc v)).inv.mul ucv).mul (uv_of_inU (R.loc v))
  rw [← hφ]
  convert this using 1
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left₀ R'.u.2]

end

end CubicSupply.Ob
end
