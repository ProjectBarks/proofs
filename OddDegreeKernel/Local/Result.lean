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

public import OddDegreeKernel.Local.Emb
public import OddDegreeKernel.Local.Nrd
public import OddDegreeKernel.Local.Simple
public import OddDegreeKernel.Orders.Level
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import all OddDegreeKernel.Local.Emb
import all OddDegreeKernel.Local.Nrd
import all OddDegreeKernel.Local.Simple
import all OddDegreeKernel.Orders.Level

/-!  # The structure of the local groups -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Loc

open Inputs OddDegreeKernel NumberField TensorProduct Module Ord TauCeti

noncomputable section

/-! ## Transfer along isomorphisms -/

section Transfer

variable {G H : Type} [Group G] [Group H] (φ : G ≃* H)

theorem map_commutator_le {G H : Type} [Group G] [Group H] (f : G →* H) :
    commutator G ≤ (commutator H).comap f := by
  rw [← Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.map_commutator]
  exact Subgroup.commutator_mono le_top le_top

include φ in
theorem commutator_eq_top_of_equiv (h : commutator H = ⊤) : commutator G = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have : φ g ∈ commutator H := h ▸ Subgroup.mem_top _
  simpa using map_commutator_le φ.symm.toMonoidHom this

theorem mem_center_equiv {g : G} : φ g ∈ Subgroup.center H ↔ g ∈ Subgroup.center G := by
  simp only [Subgroup.mem_center_iff]
  exact ⟨fun h x ↦ φ.injective (by simpa using h (φ x)), fun h y ↦ by
    obtain ⟨x, rfl⟩ := φ.surjective y; simpa using congrArg φ (h x)⟩

include φ in
theorem simple_of_equiv
    (h : ∀ N : Subgroup H, N.Normal → N ≤ Subgroup.center H ∨ N = ⊤)
    (N : Subgroup G) (hN : N.Normal) : N ≤ Subgroup.center G ∨ N = ⊤ := by
  rcases h (N.comap φ.symm.toMonoidHom) inferInstance with h | h
  · exact Or.inl fun g hg ↦ (mem_center_equiv φ).1 (h (by simpa using hg))
  · refine Or.inr (eq_top_iff.2 fun g _ ↦ ?_)
    have : φ g ∈ N.comap φ.symm.toMonoidHom := h ▸ Subgroup.mem_top _
    simpa using this

include φ in
theorem eq_top_of_equiv (h : ∀ N : Subgroup H, N.FiniteIndex → N = ⊤) (N : Subgroup G)
    (hN : N.FiniteIndex) : N = ⊤ := by
  have := h (N.comap φ.symm.toMonoidHom) inferInstance
  refine eq_top_iff.2 fun g _ ↦ ?_
  have : φ g ∈ N.comap φ.symm.toMonoidHom := this ▸ Subgroup.mem_top _
  simpa using this

end Transfer

variable {Z : Setup} {v : Place} {D : Type} [DivisionRing D] [Algebra (Kv v) D]
  [Algebra.IsCentral (Kv v) D] [FiniteDimensional (Kv v) D] {r : ℕ}

theorem exists_wedderburn (v : Place) :
    ∃ (r : ℕ) (_ : NeZero r) (D : Type) (_ : DivisionRing D) (_ : Algebra (Kv v) D)
      (_ : Algebra.IsCentral (Kv v) D) (_ : FiniteDimensional (Kv v) D),
      Nonempty (Z.Dv v ≃ₐ[Kv v] Matrix (Fin r) (Fin r) D) :=
  let ⟨r, hr, D, a, b, c, d, _, e⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing (Kv v) (Z.Dv v)
  ⟨r, hr, D, a, b, c, d, e⟩

theorem finite_res (v : Place) : Finite (𝓞 ℚ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

variable (e : Z.Dv v ≃ₐ[Kv v] Matrix (Fin r) (Fin r) D)

/-- The induced isomorphism of unit groups. -/
def glE : (Z.Dv v)ˣ ≃* GL (Fin r) D := Units.mapEquiv e.toMulEquiv

theorem coe_dg (o : Fin r) (a : Dˣ) :
    ((dg o a : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) = dgm o (a : D) := by
  change Matrix.diagonal (fun i ↦ ((Pi.mulSingle o a : Fin r → Dˣ) i : D)) = _
  rw [dgm_apply]; congr 1; ext i; by_cases h : i = o <;> simp [h]

/-- The reduced norm on `GL r D`. -/
def nrdG : GL (Fin r) D →* Kv v :=
  (nrdB.comp (e.symm : _ →* Z.Dv v)).comp (Units.coeHom _)

theorem nrdG_dg (o : Fin r) (a : Dˣ) : nrdG e (dg o a) = nrdD e o a := by
  change nrdB (e.symm _) = _
  rw [nrdD_apply, ← coe_dg]; rfl

theorem nrdG_glE (g : (Z.Dv v)ˣ) : nrdG e (glE e g) = nrdB (g : Z.Dv v) := by
  change nrdB (e.symm (e g)) = _; rw [AlgEquiv.symm_apply_apply]

include e in
theorem three_le [NeZero r] (hv : ¬ Anisotropic Z.D v) : 3 ≤ Fintype.card (Fin r) := by
  rw [Fintype.card_fin]
  by_contra h3
  have hodd : Odd r := Odd.of_dvd_nat Z.odd ⟨_, (mul_deg e).symm⟩
  obtain rfl : r = 1 := by obtain ⟨k, hk⟩ := hodd; omega
  refine hv fun x hx ↦ ?_
  have h0 : e x 0 0 ≠ 0 := fun h ↦ hx (e.injective (by
    rw [map_zero]; ext i j; rwa [Subsingleton.elim i 0, Subsingleton.elim j 0]))
  have : e x = dgm 0 (e x 0 0) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [dgm_apply]
  have hu : IsUnit (e x) := this ▸ (Ne.isUnit h0).map (dgm 0)
  simpa using hu.map e.symm

include e in
theorem el_le_comm [NeZero r] : El (Fin r) D ≤ commutator (GL (Fin r) D) := by
  by_cases h3 : 3 ≤ Fintype.card (Fin r)
  · exact elementarySubgroup_le_commutator h3
  · have hodd : Odd r := Odd.of_dvd_nat Z.odd ⟨_, (mul_deg e).symm⟩
    obtain rfl : r = 1 := by
      rw [Fintype.card_fin] at h3
      obtain ⟨k, hk⟩ := hodd; omega
    exact elementarySubgroup_le_iff.2 fun i j hij ↦ absurd (Subsingleton.elim i j) hij

theorem nrdG_of_mem [NeZero r] {g : GL (Fin r) D} (hg : g ∈ El (Fin r) D) : nrdG e g = 1 :=
  congrArg Units.val (MonoidHom.mem_ker.1
    (Group.Abelianization.commutator_le_ker (nrdG e).toHomUnits (el_le_comm e hg)))

theorem mem_of_nrdG [NeZero r] {S : Subgroup (GL (Fin r) D)} (hS : El (Fin r) D ≤ S)
    (hc : commutator Dˣ ≤ S.comap (dg (0 : Fin r))) {g : GL (Fin r) D} (hg : nrdG e g = 1) :
    g ∈ S := by
  have := finite_res v
  refine mem_of_eq_one 0 (nrdG e) hS (fun x hx ↦ nrdG_of_mem e hx) (fun a ha ↦ ?_) hg
  rw [nrdG_dg] at ha
  exact hc (sk_div (isNrd_nrdD e 0) a ha)

theorem el_eq_ker [NeZero r] (h3 : 3 ≤ Fintype.card (Fin r)) (g : GL (Fin r) D) :
    g ∈ El (Fin r) D ↔ nrdG e g = 1 := by
  refine ⟨nrdG_of_mem e, fun hg ↦ ?_⟩
  have : Nontrivial (Fin r) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨j, hj⟩ := exists_ne (0 : Fin r)
  exact mem_of_nrdG e le_rfl (commutator_le_comap_dg hj.symm) hg

theorem mem_Gv_iff (g : (Z.Dv v)ˣ) : g ∈ ((nrdBase Z.φ (Kv v)).comp (Units.coeHom (Z.Dv v))).ker ↔
    nrdG e (glE e g) = 1 := by
  rw [nrdG_glE]; exact nrdBase_eq_one_iff _

/-- `G_v` is the elementary group. -/
def elE [NeZero r] (h3 : 3 ≤ Fintype.card (Fin r)) : Z.Gv v ≃* El (Fin r) D where
  toFun g := ⟨glE e g, (el_eq_ker e h3 _).2 ((mem_Gv_iff e _).1 g.2)⟩
  invFun g := ⟨(glE e).symm g, (mem_Gv_iff e _).2 (by
    rw [MulEquiv.apply_symm_apply]; exact (el_eq_ker e h3 _).1 g.2)⟩
  left_inv g := Subtype.ext ((glE e).symm_apply_apply _)
  right_inv g := Subtype.ext ((glE e).apply_symm_apply _)
  map_mul' g h := Subtype.ext (map_mul (glE e) _ _)

theorem exists_elE (hv : ¬ Anisotropic Z.D v) :
    ∃ (r : ℕ) (D : Type) (_ : DivisionRing D) (_ : CharZero D),
      3 ≤ Fintype.card (Fin r) ∧ Nonempty (Z.Gv v ≃* El (Fin r) D) := by
  obtain ⟨r, _, D, _, _, _, _, ⟨e⟩⟩ := exists_wedderburn v
  exact ⟨r, D, _, charZero_of_injective_algebraMap (algebraMap (Kv v) D).injective,
    three_le e hv, ⟨elE e (three_le e hv)⟩⟩

theorem mem_commutator_Dv (g : Z.Gv v) : (g : (Z.Dv v)ˣ) ∈ commutator (Z.Dv v)ˣ := by
  obtain ⟨r, _, D, _, _, _, _, ⟨e⟩⟩ := exists_wedderburn v
  have := mem_of_nrdG e (el_le_comm e) (map_commutator_le _) ((mem_Gv_iff e _).1 g.2)
  simpa using map_commutator_le (glE e).symm.toMonoidHom this

end

end LayerPart.Loc

namespace LayerPart

open Loc

/-- Local `SK₁` vanishes: at every place, `G_v` lies in the commutator subgroup of `D_vˣ`. -/
def LocalSK (Z : Inputs.Setup) : Prop := ∀ v, ∀ g : Z.Gv v, (g : (Z.Dv v)ˣ) ∈ commutator (Z.Dv v)ˣ

theorem isotropic : Inputs.Contract.Isotropic := fun _ _ _ hv ↦
  let ⟨_, _, _, _, h3, ⟨φ⟩⟩ := exists_elE hv
  eq_top_of_equiv φ fun N _ ↦ el_eq_top_of_finiteIndex h3 N

theorem localSK (Z : Inputs.Setup) : LocalSK Z := fun _ ↦ mem_commutator_Dv

end LayerPart
