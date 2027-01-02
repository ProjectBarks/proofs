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

public import SuperApproximation.Nori.Core

/-!
# An absolutely simple factor and its automorphism group

`Fac 𝔤 K` is a minimal nonzero central idempotent of `𝔤 ⊗ K`. We study groups of
automorphisms supported on it and their Lie algebras.
-/

@[expose] public section

set_option linter.all false

open Matrix Module
open StrongApprox hiding Mat Vec
open Shared (LieModel killing)
open Calculus.Ad (mat_ext)

namespace ProductTheory

noncomputable section

section Gen
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- The map `g ↦ g *ᵥ x`. -/
def appL (x : ι → K) : Mat ι K →ₗ[K] ι → K := LinearMap.applyₗ x ∘ₗ mulVecBilin K K

@[simp] theorem appL_apply (x : ι → K) (g : Mat ι K) : appL x g = g *ᵥ x := rfl

theorem lie_fix {H : Set (Mat ι K)} {y : Mat ι K} (hy : y ∈ lie H) {x : ι → K}
    (h : ∀ g ∈ H, g *ᵥ x = x) : y *ᵥ x = 0 := tan_lin' hy (appL x) x h

theorem lie_comm {H : Set (Mat ι K)} {y : Mat ι K} (hy : y ∈ lie H) {z : Mat ι K}
    (h : ∀ g ∈ H, g * z = z * g) : y * z = z * y :=
  sub_eq_zero.1 (tan_lin' hy (LinearMap.mulRight K z - LinearMap.mulLeft K z) 0 fun g hg => by
    simp [h g hg])

theorem lie_stab {H : Set (Mat ι K)} {y : Mat ι K} (hy : y ∈ lie H) {x : ι → K}
    (W : Submodule K (ι → K)) (h : ∀ g ∈ H, g *ᵥ x ∈ W) : y *ᵥ x ∈ W :=
  (Submodule.Quotient.mk_eq_zero W).1 (tan_lin' hy (W.mkQ ∘ₗ appL x) 0 fun g hg =>
    (Submodule.Quotient.mk_eq_zero W).2 (h g hg))

/-- The product rule for entries of polynomial matrices. -/
theorem mdir_mul {g v : Mat ι K} (A B : Mat ι (MP ι K)) :
    (A * B).map (mdir g v) = A.map (mdir g v) * B.map (ev g) + A.map (ev g) * B.map (mdir g v) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  unfold mdir dir
  rw [dd_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dd_mul]; unfold ev; ring

@[simp] theorem mdir_gen (g v : Mat ι K) : (gen ι K).map (mdir g v) = v := by
  ext i j; exact dd_X _ _ (i, j)

@[simp] theorem mdir_cst (g v a : Mat ι K) : (cst a).map (mdir g v) = 0 := by
  ext i j; exact dd_C _ _ _

theorem lie_eq' {H : Set (Mat ι K)} {y : Mat ι K} (hy : y ∈ lie H) (A B : Mat ι (MP ι K))
    (h : ∀ g ∈ H, A.map (ev g) = B.map (ev g)) : A.map (mdir 1 y) = B.map (mdir 1 y) := by
  ext i j
  have := mem_tan.1 hy (A i j - B i j) fun g hg => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h g hg) i) j
  rwa [mdir_sub, sub_eq_zero] at this

theorem mcl_lin {V : Type} [AddCommGroup V] [Module K V] {S : Set (Mat ι K)}
    (L : Mat ι K →ₗ[K] V) (c : V) (h : ∀ x ∈ S, L x = c) {y : Mat ι K} (hy : y ∈ mcl S) :
    L y = c := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have := hy (linP (φ ∘ₗ L) - MvPolynomial.C (φ c)) fun x hx => by simp [h x hx]
  simpa [sub_eq_zero] using this

theorem mcl_lin2 {V : Type} [AddCommGroup V] [Module K V] {S : Set (Mat ι K)}
    (L L' : Mat ι K →ₗ[K] V) (h : ∀ x ∈ S, L x = L' x) {y : Mat ι K} (hy : y ∈ mcl S) :
    L y = L' y := sub_eq_zero.1 (mcl_lin (L - L') 0 (fun x hx => by simp [h x hx]) hy)

/-- A subgroup cut out of a group by a multiplicative condition. -/
theorem MGrp.sep {H : Set (Mat ι K)} (hH : MGrp H) (P : Mat ι K → Prop) (h1 : P 1)
    (hm : ∀ a ∈ H, ∀ b ∈ H, P a → P b → P (a * b))
    (hi : ∀ a ∈ H, ∀ b ∈ H, a * b = 1 → P a → P b) : MGrp {g ∈ H | P g} where
  one := ⟨hH.one, h1⟩
  mul a ha b hb := ⟨hH.mul a ha.1 b hb.1, hm a ha.1 b hb.1 ha.2 hb.2⟩
  inv a ha := let ⟨b, hb, e⟩ := hH.inv a ha.1; ⟨b, ⟨hb, hi a ha.1 b hb e ha.2⟩, e⟩

theorem MGrp.fixer {H : Set (Mat ι K)} (hH : MGrp H) (x : ι → K) :
    MGrp {g ∈ H | g *ᵥ x = x} :=
  hH.sep (fun g => g *ᵥ x = x) (one_mulVec x) (fun a _ b _ ha hb => by rw [← mulVec_mulVec, hb, ha])
    fun a _ b _ e ha => by
      conv_lhs => rw [← ha]
      rw [mulVec_mulVec, mul_comm_one e, one_mulVec]

theorem MGrp.cent {H : Set (Mat ι K)} (hH : MGrp H) (z : Mat ι K) :
    MGrp {g ∈ H | g * z = z * g} :=
  hH.sep (fun g => g * z = z * g) (by simp) (fun a _ b _ ha hb => by
    rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc])
    fun a _ b _ e ha => by
      have e' := mul_comm_one e
      calc b * z = b * (z * a) * b := by rw [Matrix.mul_assoc, Matrix.mul_assoc, e]; simp
        _ = z * b := by rw [← ha, ← Matrix.mul_assoc, e', Matrix.one_mul]

end Gen

variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K]

/-! ### Inversion -/

/-- The inverse of an automorphism, given linearly. -/
def invL : Mat (Fin 𝔤.D) K →ₗ[K] Mat (Fin 𝔤.D) K :=
  conjL (rm K (killing 𝔤.ad)⁻¹) (rm K (killing 𝔤.ad)) ∘ₗ (transposeLinearEquiv _ _ K K).toLinearMap

theorem kill_form (x y : Fin 𝔤.D → K) :
    x ⬝ᵥ (rm K (killing 𝔤.ad) *ᵥ y) = (ad 𝔤 K x * ad 𝔤 K y).trace := by rw [trace_ad, ktr_ad]

theorem mul_invL {g : Mat (Fin 𝔤.D) K} (hg : IsHom g) : g * invL g = 1 := by
  obtain ⟨u, rfl⟩ := hg.unit
  have h1 : (u : Mat (Fin 𝔤.D) K) * u.inv = 1 := u.val_inv
  set g : Mat (Fin 𝔤.D) K := ↑u
  set g' : Mat (Fin 𝔤.D) K := u.inv
  have h2 : g' * g = 1 := mul_comm_one h1
  have key : gᵀ * rm K (killing 𝔤.ad) = rm K (killing 𝔤.ad) * g' := by
    refine mat_ext fun y => funext fun i => ?_
    have : ∀ x, x ⬝ᵥ ((gᵀ * rm K (killing 𝔤.ad)) *ᵥ y) =
        x ⬝ᵥ ((rm K (killing 𝔤.ad) * g') *ᵥ y) := fun x => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, kill_form,
        kill_form, ← hg.conj h1, ← (hg.inv h1).conj h2]
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simpa using this (Pi.single i 1)
  change g * (rm K (killing 𝔤.ad)⁻¹ * gᵀ * rm K (killing 𝔤.ad)) = 1
  rw [Matrix.mul_assoc _ gᵀ, key, ← Matrix.mul_assoc (rm K _), ← map_mul,
    nonsing_inv_mul _ kill_unit, map_one, Matrix.one_mul, h1]

theorem isMMap_invL : IsMMap (invL (𝔤 := 𝔤) (K := K)) := isMMap_lin _

theorem mgrp_cl {H : Set (Mat (Fin 𝔤.D) K)} (hH : MGrp H) (h : ∀ g ∈ H, IsHom g) :
    MGrp (mcl H) := hH.cl isMMap_invL fun g hg => mul_invL (h g hg)

/-! ### Factors -/

/-- A minimal nonzero central idempotent. -/
structure Fac (𝔤 : LieModel) (K : Type) [Field K] [CharZero K] where
  e : Mat (Fin 𝔤.D) K
  idem : Idem e
  ne : e ≠ 0
  simple : ∀ f, Idem f → e * f = f → f = 0 ∨ f = e

theorem exists_fac {e : Mat (Fin 𝔤.D) K} (he : Idem e) (h0 : e ≠ 0) :
    ∃ F : Fac 𝔤 K, e * F.e = F.e := by
  classical
  let P : ℕ → Prop := fun n => ∃ f, Idem f ∧ f ≠ 0 ∧ e * f = f ∧ finrank K (Idem.sp f) = n
  have hP : ∃ n, P n := ⟨_, e, he, h0, he.idem, rfl⟩
  obtain ⟨f, hf, hf0, hef, hn⟩ := Nat.find_spec hP
  refine ⟨⟨f, hf, hf0, fun f' hf' hff => or_iff_not_imp_left.2 fun h' => ?_⟩, hef⟩
  have hle : Idem.sp f' ≤ Idem.sp f := fun x hx => by
    rw [hf.mem_sp, ← hf'.mem_sp.1 hx, mulVec_mulVec, hff]
  have := Nat.find_min' hP (m := finrank K (Idem.sp f'))
    ⟨f', hf', h', by rw [← hff, ← Matrix.mul_assoc, hef], rfl⟩
  exact hf'.eq_of_sp hf (Submodule.eq_of_le_of_finrank_le hle (hn ▸ this))

namespace Fac
variable (F : Fac 𝔤 K)

/-- The underlying space. -/
def sp : Submodule K (Fin 𝔤.D → K) := Idem.sp F.e

variable {F}

theorem mem_sp {x : Fin 𝔤.D → K} : x ∈ F.sp ↔ F.e *ᵥ x = x := F.idem.mem_sp

theorem sp_mem (x : Fin 𝔤.D → K) : F.e *ᵥ x ∈ F.sp := ⟨x, rfl⟩

theorem e_mul_ad {x : Fin 𝔤.D → K} (hx : x ∈ F.sp) : F.e * ad 𝔤 K x = ad 𝔤 K x := by
  rw [ZK_mul_ad F.idem.mem, mem_sp.1 hx]

theorem ad_mul_e {x : Fin 𝔤.D → K} (hx : x ∈ F.sp) : ad 𝔤 K x * F.e = ad 𝔤 K x := by
  rw [ad_mul_ZK F.idem.mem, mem_sp.1 hx]

theorem br_mem_left {x : Fin 𝔤.D → K} (hx : x ∈ F.sp) (y : Fin 𝔤.D → K) : ad 𝔤 K x *ᵥ y ∈ F.sp := by
  rw [mem_sp, mulVec_mulVec, e_mul_ad hx]

theorem br_mem {y : Fin 𝔤.D → K} (x : Fin 𝔤.D → K) (hy : y ∈ F.sp) : ad 𝔤 K x *ᵥ y ∈ F.sp :=
  F.idem.sp_stable x hy

theorem br_e (x y : Fin 𝔤.D → K) : ad 𝔤 K (F.e *ᵥ x) *ᵥ y = F.e *ᵥ (ad 𝔤 K x *ᵥ y) := by
  rw [mulVec_mulVec, ZK_mul_ad F.idem.mem]

theorem br_e' (x y : Fin 𝔤.D → K) : ad 𝔤 K x *ᵥ (F.e *ᵥ y) = F.e *ᵥ (ad 𝔤 K x *ᵥ y) :=
  (ZK_mulVec_br F.idem.mem x y).symm

theorem br_compl (x y : Fin 𝔤.D → K) (hx : x ∈ F.sp) : ad 𝔤 K x *ᵥ ((1 - F.e) *ᵥ y) = 0 := by
  rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ad_mul_e hx, sub_self, zero_mulVec]

/-- Nonzero ideals of the factor are everything. -/
theorem eq_sp {I : Submodule K (Fin 𝔤.D → K)} (hle : I ≤ F.sp)
    (hI : ∀ x ∈ F.sp, ∀ y ∈ I, ad 𝔤 K x *ᵥ y ∈ I) : I = ⊥ ∨ I = F.sp := by
  obtain ⟨f, hf, h⟩ := exists_idem (I := I) fun x y hy => by
    have := hI _ (sp_mem x) y hy
    rwa [br_e, br_mem x (hle hy) |> mem_sp.1] at this
  have hsp : Idem.sp f = I := Submodule.ext fun x => (hf.mem_sp).trans (h x).symm
  rcases F.simple f hf (hf.le_of_sp F.idem (hsp ▸ hle)) with rfl | rfl
  · left; rw [← hsp]; simp [Idem.sp]
  · exact Or.inr hsp.symm

variable (F)

/-- Automorphisms supported on the factor. -/
def G : Set (Mat (Fin 𝔤.D) K) := {g | Aut g ∧ (g - 1) * (1 - F.e) = 0}

/-- The dimension. -/
def d : ℕ := finrank K F.sp

/-- The adjoint image of the factor. -/
def adsp : Submodule K (Mat (Fin 𝔤.D) K) := F.sp.map (ad 𝔤 K)

/-- The projection of a matrix to the factor. -/
def ell : Mat (Fin 𝔤.D) K →ₗ[K] Fin 𝔤.D → K := F.e.mulVecLin ∘ₗ pr 𝔤 K

variable {F}

theorem ell_apply (g : Mat (Fin 𝔤.D) K) : F.ell g = F.e *ᵥ pr 𝔤 K g := rfl
theorem ell_mem (g : Mat (Fin 𝔤.D) K) : F.ell g ∈ F.sp := sp_mem _
theorem ell_ad {x : Fin 𝔤.D → K} (hx : x ∈ F.sp) : F.ell (ad 𝔤 K x) = x := by
  rw [ell_apply, pr_ad, mem_sp.1 hx]

theorem G_aut {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) : Aut g := hg.1

theorem G_compl {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (y : Fin 𝔤.D → K) :
    g *ᵥ ((1 - F.e) *ᵥ y) = (1 - F.e) *ᵥ y := by
  have := hg.2
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
  rw [mulVec_mulVec, this]

theorem G_mem {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) {x : Fin 𝔤.D → K} (hx : x ∈ F.sp) :
    g *ᵥ x ∈ F.sp := mem_sp.2 (hg.1.fix F.idem (mem_sp.1 hx))

theorem G_grp : MGrp F.G where
  one := ⟨Aut.one, by simp⟩
  mul a ha b hb := ⟨ha.1.mul hb.1, by
    have e1 : a * (1 - F.e) = 1 - F.e := by
      have := ha.2; rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    have e2 : b * (1 - F.e) = 1 - F.e := by
      have := hb.2; rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, e2, e1, sub_self]⟩
  inv a ha := by
    obtain ⟨b, e1, e2, hb⟩ := ha.1.exists_inv
    refine ⟨b, ⟨hb, ?_⟩, e1⟩
    have e3 : a * (1 - F.e) = 1 - F.e := by
      have := ha.2; rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]
    conv_lhs => rw [← e3]
    rw [← Matrix.mul_assoc, e2, Matrix.one_mul]

theorem G_ext {g h : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (hh : h ∈ F.G)
    (H : ∀ x ∈ F.sp, g *ᵥ x = h *ᵥ x) : g = h := mat_ext fun y => by
  rw [show y = F.e *ᵥ y + (1 - F.e) *ᵥ y by rw [sub_mulVec, one_mulVec]; abel, mulVec_add,
    mulVec_add, H _ (sp_mem y), G_compl hg, G_compl hh]

theorem inv_mem {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) : invL g ∈ F.G := by
  obtain ⟨b, hb, e⟩ := G_grp.inv g hg
  rwa [inv_unique (mul_invL hg.1.toIsHom) e]

theorem ell_conj {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (x : Mat (Fin 𝔤.D) K) :
    F.ell (g * x * invL g) = g *ᵥ F.ell x := by
  rw [ell_apply, ell_apply, hg.1.pr_conj (mul_invL hg.1.toIsHom), mulVec_mulVec, mulVec_mulVec,
    hg.1.comm F.idem.mem]

theorem conj_ad {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (x : Fin 𝔤.D → K) :
    g * ad 𝔤 K x * invL g = ad 𝔤 K (g *ᵥ x) := hg.1.conj (mul_invL hg.1.toIsHom) x

theorem G_cl {H : Set (Mat (Fin 𝔤.D) K)} (hH : MGrp H) (h : H ⊆ F.G) : mcl H ⊆ F.G := by
  intro g hg
  have hgr := mgrp_cl hH fun g hg => (h hg).1.toIsHom
  obtain ⟨b, -, e⟩ := hgr.inv g hg
  refine ⟨⟨isHom_of_single ⟨⟨g, b, e, mul_comm_one e⟩, rfl⟩ fun i => ?_, mem_EK.2 fun k => ?_⟩, ?_⟩
  · have := mcl_eq' (S := H) (gen _ K * cst (ad 𝔤 K (Pi.single i 1)))
      (linM (ad 𝔤 K ∘ₗ appL (Pi.single i 1)) * gen _ K) (fun g hg => by
        simpa [Matrix.map_mul] using (h hg).1.hom (Pi.single i 1)) hg
    simpa [Matrix.map_mul] using this
  · exact mcl_lin2 (LinearMap.mulRight K _) (LinearMap.mulLeft K _)
      (fun g hg => mem_EK.1 (h hg).1.mem k) hg
  · have := mcl_lin (LinearMap.mulRight K (1 - F.e)) (1 - F.e) (fun g hg => by
      have := (h hg).2; rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this) hg
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]; exact this

theorem isDer_of_lie {H : Set (Mat (Fin 𝔤.D) K)} (h : H ⊆ F.G) {y : Mat (Fin 𝔤.D) K}
    (hy : y ∈ lie H) : IsDer y := isDer_of_single fun i => by
  have := lie_eq' hy (gen _ K * cst (ad 𝔤 K (Pi.single i 1)))
    (linM (ad 𝔤 K ∘ₗ appL (Pi.single i 1)) * gen _ K) (fun g hg => by
      simpa [Matrix.map_mul] using (h hg).1.hom (Pi.single i 1))
  simp only [mdir_mul, mdir_gen, mdir_cst, mdir_linM, ev_gen, ev_cst, ev_linM, Matrix.mul_zero,
    add_zero, Matrix.mul_one, Matrix.one_mul, LinearMap.comp_apply, appL_apply, one_mulVec] at this
  rw [this, add_sub_cancel_right]

theorem lie_le {H : Set (Mat (Fin 𝔤.D) K)} (h : H ⊆ F.G) : lie H ≤ F.adsp := fun y hy => by
  refine ⟨pr 𝔤 K y, ?_, (isDer_of_lie h hy).eq⟩
  have h1 : y * (1 - F.e) = 0 := tan_lin' hy (LinearMap.mulRight K (1 - F.e)) (1 - F.e)
    fun g hg => by
      have := (h hg).2; rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
  have h2 := pr_mul_ZK F.idem.compl.mem y
  rw [h1, map_zero, sub_mulVec, one_mulVec] at h2
  exact mem_sp.2 (sub_eq_zero.1 h2.symm).symm

theorem ad_mem_lie {H : Set (Mat (Fin 𝔤.D) K)} (h : H ⊆ F.G) {y : Mat (Fin 𝔤.D) K}
    (hy : y ∈ lie H) : ∃ x ∈ F.sp, ad 𝔤 K x = y := lie_le h hy

theorem finrank_map_ad (W : Submodule K (Fin 𝔤.D → K)) :
    finrank K (W.map (ad 𝔤 K)) = finrank K W :=
  (Submodule.equivMapOfInjective _ ad_inj W).finrank_eq.symm

/-- Upper bound on the dimension of a group from its Lie algebra. -/
theorem mdim_of_ad {H : Set (Mat (Fin 𝔤.D) K)} (hH : MGrp H) (h : H ⊆ F.G)
    (W : Submodule K (Fin 𝔤.D → K)) (hW : ∀ x ∈ F.sp, ad 𝔤 K x ∈ lie H → x ∈ W) {n : ℕ}
    (hn : finrank K W ≤ n) : MDim H (n + 1) := mdim_of_lie hH <| by
  refine (Submodule.finrank_mono (t := W.map (ad 𝔤 K)) fun y hy => ?_).trans
    ((finrank_map_ad W).trans_le hn)
  obtain ⟨x, hx, rfl⟩ := ad_mem_lie h hy
  exact ⟨x, hW x hx hy, rfl⟩

theorem not_mdim_of_ad {H : Set (Mat (Fin 𝔤.D) K)} (hH : MGrp H)
    (W : Submodule K (Fin 𝔤.D → K)) (hW : ∀ x ∈ W, ad 𝔤 K x ∈ lie H) {n : ℕ}
    (hn : n ≤ finrank K W) : ¬ MDim H n :=
  not_mdim_of_lie hH (W.map (ad 𝔤 K)) (by rintro _ ⟨x, hx, rfl⟩; exact hW x hx)
    (hn.trans (finrank_map_ad W).ge)

theorem mdim_G : MDim F.G (F.d + 1) := mdim_of_ad G_grp subset_rfl F.sp (fun _ hx _ => hx) le_rfl

end Fac

end

end ProductTheory
