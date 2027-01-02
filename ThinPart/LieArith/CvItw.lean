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

public import ThinPart.LieArith.CvTr

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Intertwiners certifying fixed points of a lifted Galois action -/

open WeightModel.HW (Vld nn bk tm dat bd mem_bd IsM)
open Shared.Tr (Md Top src exists_map xg g0_ind)

/-- The automorphism of the model induced by `σ` through the change of coordinates `C`. -/
def twU {F : Type} [Field F] {D : ℕ} (σ : F →+* F) (C : Mat D F) : Mat D F := C * (C.map σ)⁻¹

theorem twU_eq {F : Type} [Field F] {D : ℕ} (σ : F →+* F) (C : (Mat D F)ˣ) :
    twU σ C = ((C * (mu σ C)⁻¹ : (Mat D F)ˣ) : Mat D F) := by
  rw [twU, ← coe_mu, ← coe_units_inv]; rfl

section Def
variable {S : RSys} {D : ℕ} (h : S.r + S.m = D) {F : Type} [Field F]

/-- `T` intertwines the model with its twist by `U`. -/
def Itw (U : Mat D F) (T : Mat (nn S) F) : Prop :=
  ∀ l, T * tm h F (Pi.single l 1) = tm h F (U *ᵥ Pi.single l 1) * T

/-- `T` does not vanish on the rows of the `i`-th block. -/
def Nz (i : Fin S.r) (T : Mat (nn S) F) : Prop := ∃ p q, bk S p = i ∧ T p q ≠ 0

/-- Intertwiners on every block carry `A'` to `A`. -/
def Cert (U : Mat D F) (A A' : Mat (nn S) F) : Prop :=
  ∀ i, ∃ T, Itw h U T ∧ Nz i T ∧ T * A' = A * T

/-- Matrices not vanishing on the rows of any block detect the kernel. -/
def Det {h : S.r + S.m = D} (hv : Vld h) (F : Type) [Field F] : Prop :=
  ∀ Z : Mat (nn S) F, Rec hv Z 1 → (∀ i, ∃ T, Nz i T ∧ Z * T = T) → Z = 1

variable {h}

theorem Itw.all {U : Mat D F} {T : Mat (nn S) F} (H : Itw h U T) (x : Vec D F) :
    T * tm h F x = tm h F (U *ᵥ x) * T := by
  rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, mul_sum, sum_mul, mul_smul_comm,
    smul_mul_assoc, H _]

theorem itw_of_all {U : Mat D F} {T : Mat (nn S) F}
    (H : ∀ x, T * tm h F x = tm h F (U *ᵥ x) * T) : Itw h U T := fun _ => H _

theorem Itw.map {F' : Type} [Field F'] (f : F →+* F') {U : Mat D F} {T : Mat (nn S) F}
    (H : Itw h U T) : Itw h (U.map f) (T.map f) := fun l => by
  rw [← comp_single f, map_mv, ← tm_map, ← tm_map, ← Matrix.map_mul, ← Matrix.map_mul, H]

theorem Nz.map {F' : Type} [Field F'] (f : F →+* F') {i : Fin S.r} {T : Mat (nn S) F}
    (H : Nz i T) : Nz i (T.map f) :=
  let ⟨p, q, e, h0⟩ := H; ⟨p, q, e, (map_ne_zero f).2 h0⟩

theorem Cert.map {F' : Type} [Field F'] (f : F →+* F') {U : Mat D F} {A A' : Mat (nn S) F}
    (H : Cert h U A A') : Cert h (U.map f) (A.map f) (A'.map f) := fun i =>
  let ⟨_, a, b, c⟩ := H i
  ⟨_, a.map f, b.map f, by rw [← Matrix.map_mul, ← Matrix.map_mul, c]⟩

theorem Nz.smul {i : Fin S.r} {T : Mat (nn S) F} (H : Nz i T) {c : F} (hc : c ≠ 0) :
    Nz i (c • T) := let ⟨p, q, e, h0⟩ := H; ⟨p, q, e, mul_ne_zero hc h0⟩

/-- The rows of the `i`-th block. -/
def rows (i : Fin S.r) (T : Mat (nn S) F) : Mat (nn S) F :=
  diagonal (fun p => if bk S p = i then 1 else 0) * T

theorem rows_apply (i : Fin S.r) (T : Mat (nn S) F) (p q : Fin (nn S)) :
    rows i T p q = if bk S p = i then T p q else 0 := by
  rw [rows, diagonal_mul]; split_ifs <;> simp

theorem rows_mul {i : Fin S.r} {A : Mat (nn S) F} (hA : A ∈ bd S F) (T : Mat (nn S) F) :
    rows i (A * T) = A * rows i T := by
  rw [rows, rows, ← mul_assoc, ← mul_assoc]
  congr 1
  ext p q
  rw [diagonal_mul, mul_diagonal]
  by_cases e : bk S p = bk S q
  · rw [e, mul_comm]
  · rw [hA p q e]; simp

theorem rows_mul' (i : Fin S.r) (T A : Mat (nn S) F) : rows i T * A = rows i (T * A) :=
  mul_assoc _ _ _

theorem Nz.rows {i : Fin S.r} {T : Mat (nn S) F} (H : Nz i T) : Nz i (rows i T) :=
  let ⟨p, q, e, h0⟩ := H; ⟨p, q, e, by rwa [rows_apply, if_pos e]⟩

end Def

/-! ### Descent -/

section Desc
variable {L F : Type} [Field L] [Field F] (f : L →+* F)

/-- A projection onto `L` not killing a given element. -/
theorem exists_proj {a : F} (ha : a ≠ 0) : ∃ ρ : F →+ L, ρ a ≠ 0 ∧ ∀ (c : L) x, ρ (f c * x) = c * ρ x := by
  letI := f.toAlgebra
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap L F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 f.injective)
  have h1 : ρ 1 = 1 := by simpa using LinearMap.congr_fun hρ 1
  refine ⟨(ρ ∘ₗ LinearMap.mulLeft L a⁻¹).toAddMonoidHom, ?_, fun c x => ?_⟩
  · change ρ (a⁻¹ * a) ≠ 0; rw [inv_mul_cancel₀ ha, h1]; exact one_ne_zero
  · change ρ (a⁻¹ * (f c * x)) = c * ρ (a⁻¹ * x)
    rw [mul_left_comm]; exact ρ.map_smul c _

variable {f} {ρ : F →+ L} (hρ : ∀ (c : L) x, ρ (f c * x) = c * ρ x) {n : ℕ}
include hρ

theorem proj_mul_left (A : Mat n L) (T : Mat n F) : ((A.map f) * T).map ρ = A * T.map ρ := by
  ext i j; simp [Matrix.mul_apply, hρ]

theorem proj_mul_right (A : Mat n L) (T : Mat n F) : (T * A.map f).map ρ = T.map ρ * A := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum]
  exact sum_congr rfl fun l _ => by rw [mul_comm, hρ, mul_comm]

end Desc

/-! ### Aligning an automorphism -/

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F}

/-- After right multiplication by an element of `G0`, an element normalizing the Cartan
subalgebra permutes the simple roots. -/
theorem exists_pin (hS : Sgn X.S) {v : Pr X F} (hv : P.NC v) :
    ∃ u ∈ P.G0, ∃ π, Pm P (v * u) π ∧ ∀ j, ∃ l, π (X.S.s j) = X.S.s l := by
  let o : Fin X.S.r → ℤ := fun _ => 1
  obtain ⟨π, ⟨u, hu, h⟩, hmax⟩ := Set.exists_max_image
    {π : Equiv.Perm (Fin X.S.m) | ∃ u ∈ P.G0, Pm P (v * u) π} (fun π => psum X.S (RSys.act π⁻¹ o))
    (Set.toFinite _) ⟨_, 1, one_mem _, by rw [mul_one]; exact hv.pm⟩
  have eo : ∀ {v π}, Pm P v π → ∀ i, X.S.ev (RSys.act π⁻¹ o) i = hgt X.S (π i) :=
    fun {v π} h i => by
    have := h.inv.isAut.ev_act o (π i)
    rwa [show ∀ (π : Equiv.Perm (Fin X.S.m)) i, π⁻¹ (π i) = i from fun π i =>
      π.symm_apply_apply i] at this
  have hw : ∀ j, 0 < RSys.act π⁻¹ o j := fun j => by
    have hne : RSys.act π⁻¹ o j ≠ 0 := by
      rw [← X.S.ev_s (RSys.act π⁻¹ o) j, eo h]; exact hS.ne _
    refine (lt_or_gt_of_ne hne).elim (fun hj => ?_) id
    have h2 := h.mul (pm_W (P := P) (X.S.s j))
    rw [mul_assoc] at h2
    have e : RSys.act (π * P.wπ (X.S.s j))⁻¹ o = rfc X.S (X.S.s j) (RSys.act π⁻¹ o) :=
      X.S.ev_inj (funext fun i => by
        rw [eo h2, ev_rfc, ← isRf (P := P), ← ev_dot, eo h]; rfl)
    have := hmax _ ⟨_, mul_mem hu (W_mem0 _ _), h2⟩
    simp only [e, psum_rfc (P := P) hS] at this
    omega
  refine ⟨u, hu, π, h, simple_of_pos hS h.isAut fun i => ?_⟩
  rw [← ev_pos_iff hS hw i, eo h i]

theorem Pm.hS {v : Pr X F} {π : Equiv.Perm (Fin X.S.m)} (h : Pm P v π) {j l : Fin X.S.r}
    (e : π (X.S.s j) = X.S.s l) : ac v (P.H (Pi.single j 1)) = P.H (Pi.single l 1) := by
  rw [H, H, Shared.Tr.H_s, Shared.Tr.H_s, h.cart, cst_act, ← e]
  refine congrArg _ (congrArg _ (X.S.ev_inj (funext fun i => ?_)))
  obtain ⟨i, rfl⟩ := π.surjective i
  rw [h.isAut.ev_act]; exact (h.pr i _).symm

end Rep

/-! ### Existence of intertwiners -/

section Ex
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D} {F : Type} [Field F] [CharZero F]
  {P : Rep (dat S h) F}

theorem top_tp (hP : IsM P) (hv : Vld h) (i : Fin S.r) :
    Top P (src P) (Pi.single i 1) (Pi.single (hv.tp' i) 1) :=
  ⟨((hP.T hv i).hv).ne, (hP.T hv i).hv.wt, (hP.T hv i).hv.kill⟩

/-- A matrix commuting with the model and fixing a nonzero vector in every block is `1`. -/
theorem eq_one_of_nz (hP : IsM P) (hv : Vld h) {Z : Mat (nn S) F}
    (hZ : ∀ x, Z * P.τ x = P.τ x * Z) (H : ∀ i, ∃ T, Nz i T ∧ Z * T = T) : Z = 1 := by
  rw [hP.commutant hv hZ, ← diagonal_one]
  congr 1; funext a
  obtain ⟨T, ⟨p, q, e, h0⟩, hT⟩ := H (bk S a)
  rw [hP.commutant hv hZ] at hT
  have := congrFun (congrFun hT p) q
  rw [diagonal_mul, e] at this
  exact mul_right_cancel₀ h0 (this.trans (one_mul _).symm)

theorem det_c0 (hv : Vld h) : Det hv F := fun Z r H =>
  eq_one_of_nz (hv.isM F) hv (fun x => by
    have := Itw.all (h := h) (U := 1) (T := Z) r.act x
    rwa [one_mulVec] at this) H

variable [IsAlgClosed F]

/-- **Existence of intertwiners** for every automorphism of the Lie algebra. -/
theorem exists_itw (hP : IsM P) (hv : Vld h) {a : (Mat D F)ˣ} (ha : a ∈ autGroup P.c)
    (i : Fin S.r) : ∃ T, Itw h (a : Mat D F) T ∧ Nz i T := by
  obtain ⟨_, ⟨w, hw, rfl⟩, hn⟩ := Rep.exists_nc (P := P) (inv_mem ha)
  have hn' : P.adj.NC (dd (a * w.2⁻¹)) := by
    have := hn.inv
    rwa [← map_inv, _root_.mul_inv_rev, inv_inv] at this
  obtain ⟨u, hu, π, hπ, hs⟩ := Rep.exists_pin (P := P.adj) hv.hs hn'
  obtain ⟨w', hw', ew⟩ := Rep.mem_A0.1 (Rep.mem_A0_of_adj (P := P) hu)
  obtain ⟨b, rfl⟩ := Rep.G0_le (P := P.adj) (K := (dd (X := dat S h)).range)
    (fun i t => ⟨_, rfl⟩) hu
  change w'.2 = b at ew
  subst ew
  have hW := Rep.G0_le_Nrm (mul_mem (inv_mem hw) hw')
  rw [← map_mul, mul_assoc] at hπ
  change Rep.Pm P.adj (dd (a * (w⁻¹ * w').2)) π at hπ
  generalize w⁻¹ * w' = W at hW hπ
  choose ps hps using hs
  have hinj : Function.Injective ps := fun j l e => S.s_inj (π.injective (by rw [hps, hps, e]))
  obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.1 hinj i
  let V : Vec D F →ₗ[F] Vec D F := toLin' ((a * W.2 : (Mat D F)ˣ) : Mat D F)
  let N : Md P.c (Vec (nn S) F) := Md.ofMat (P.τ ∘ₗ V) fun x y => by
    change P.τ (V (br P.c x y)) = _
    rw [show V (br P.c x y) = br P.c (V x) (V y) from Rep.ac_br hπ.1.1 x y]
    exact P.hom _ _
  have hN : ∀ x v, N.ρ x v = P.τ (ac (X := (dat S h).adj) (dd (a * W.2)) x) *ᵥ v := fun _ _ => rfl
  have t := top_tp hP hv (ps j)
  have t' : Top P N (Pi.single j 1) (Pi.single (hv.tp' (ps j)) 1) := ⟨t.ne, fun l => by
    rw [hN, show ac (X := (dat S h).adj) (dd (a * W.2)) (P.H (Pi.single l 1)) =
      P.H (Pi.single (ps l) 1) from hπ.hS (hps l)]
    refine (t.wt (ps l)).trans ?_
    rw [Pi.single_apply, Pi.single_apply]
    simp only [hinj.eq_iff], fun l => by
    obtain ⟨c, -, e⟩ := hπ.2 (S.s l)
    rw [hN, show ac (X := (dat S h).adj) (dd (a * W.2)) (P.R.e (S.s l)) =
      c • P.R.e (S.s (ps l)) by rw [← hps]; exact e, map_smul, smul_mulVec,
      show P.τ (P.R.e (S.s (ps l))) *ᵥ _ = 0 from t.kill (ps l), smul_zero]⟩
  obtain ⟨f, hf, ef, -⟩ := exists_map (P := P) hv.hs (top_tp hP hv j) t'
  let M : Mat (nn S) F := LinearMap.toMatrix' f
  let T : Mat (nn S) F := M * ((W.1⁻¹ : (Mat (nn S) F)ˣ) : Mat (nn S) F)
  refine ⟨T, itw_of_all fun x => ?_, hv.tp' (ps j), ?_⟩
  · have h1 : M * P.τ (ac W⁻¹ x) = P.τ (V (ac W⁻¹ x)) * M :=
      mat_ext' fun v => by
        rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
          LinearMap.toMatrix'_mulVec]; exact hf _ v
    rw [show V (ac W⁻¹ x) = (a : Mat D F) *ᵥ x from (mv_mul a W.2 _).trans
      (congrArg _ (ac_ac_inv W x)), Rep.τ_ac (inv_mem hW), hP] at h1
    change M * _ * _ = _ * (M * _)
    rw [← mul_assoc _ _ (((W.1⁻¹ : (Mat (nn S) F)ˣ)) : Mat (nn S) F), ← h1, mul_assoc, mul_assoc]
    congr 1
    change _ = (((W.1⁻¹ : (Mat (nn S) F)ˣ)) : Mat (nn S) F) * _ *
      ((W.1⁻¹⁻¹ : (Mat (nn S) F)ˣ) : Mat (nn S) F) * _
    rw [inv_inv, Units.mul_inv_cancel_right]
  · by_contra! H
    have : (T * (W.1 : Mat (nn S) F)) (hv.tp' (ps j)) (hv.tp' j) = 0 := by
      rw [Matrix.mul_apply]; exact sum_eq_zero fun q _ => by rw [H q (hv.bk_tp _), zero_mul]
    rw [Units.inv_mul_cancel_right] at this
    have := congrFun ef (hv.tp' (ps j))
    rw [← LinearMap.toMatrix'_mulVec, mulVec_single_one] at this
    simp_all [M]

end Ex

end

end LieArith.Cv
