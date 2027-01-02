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

public import ThinPart.Library
import all ThinPart.Library
import all TauCeti.Algebra.Group.Conj
import all TauCeti.Algebra.Homology.HomologySequenceLemmas
import all TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
import all TauCeti.Algebra.Lie.HighestWeight.Basic
import all TauCeti.Algebra.Lie.Prod
import all TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import all TauCeti.CategoryTheory.Exact.Equivalence
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Norm
import all TauCeti.LinearAlgebra.Matrix.Exponential.Truncated
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RepresentationTheory.Induction.Conjugate
import all TauCeti.Topology.Algebra.Group.Profinite.Generation
import all TauCeti.Topology.PathComponent
public import ThinPart.WeightModel.Lat
public import ThinPart.GapTheory.CoreMod

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # Root vectors of controlled size in a Lie lattice -/

open Real NumberField
open GapTheory.Lat (Bd gm cf sum_cf' dgc node spread node_inj T_eq_dgc)

section Proj
variable {S : RSys} {D n e : ℕ} {L : Type} [Field L] [NumberField L] {c : Bracket D L}
  (R : RFr S c) (z : Fin S.r → Lˣ)

/-- The powers of the eigenvalues. -/
def np (l : Fin (S.m + 1)) : Fin (S.m + 1) → L := node z ^ (l : ℕ)

/-- The coordinates. -/
def pj (i : Fin (S.m + 1)) : (Fin (S.m + 1) → L) →ₗ[L] L := LinearMap.proj i

/-- The Vandermonde determinant of the eigenvalues. -/
def vd : L := (gm (np z) pj).det

/-- The coefficients of the projector to the `i`-th root line. -/
def pc (i : Fin S.m) : Fin (S.m + 1) → L := cf (np z) pj (Pi.single i.succ 1)

/-- The projected vector. -/
def pv (i : Fin S.m) (x : Vec D L) : Vec D L := ∑ l, pc z i l • (R.T z : Mat D L) ^ (l : ℕ) *ᵥ x

variable {z}

theorem vd_ne (hz : RFr.SReg (S := S) z) : vd z ≠ 0 :=
  det_vandermonde_ne_zero_iff.2 (node_inj hz)

theorem pv_eq (hz : RFr.SReg (S := S) z) (i : Fin S.m) (x : Vec D L) :
    pv R z i x = (vd z * R.co (.inr i) x) • R.e i := by
  have h1 := sum_cf' (np z) pj (by simp) (vd_ne hz) (Pi.single i.succ 1)
  have h2 : ∑ l, pc z i l • (R.T z : Mat D L) ^ (l : ℕ) = dgc R (vd z • Pi.single i.succ 1) := by
    rw [vd, ← h1, map_sum]
    exact sum_congr rfl fun l _ => by
      rw [map_smul, T_eq_dgc, GapTheory.Lat.dgc_pow]; rfl
  rw [pv]
  simp only [← smul_mulVec, ← sum_mulVec, h2]
  change R.dg _ *ᵥ x = _
  rw [R.dg_mulVec, sum_eq_single (.inr i)]
  · simp [spread]
  · rintro (j | j) _ hj
    · simp [spread]
    · simp [spread, show j ≠ i from fun e => hj (e ▸ rfl)]
  · simp

theorem kil_pv (hc : IsSemisimple c) (hz : RFr.SReg (S := S) z) (i : Fin S.m) (x y : Vec D L) :
    killing c (pv R z i x) (pv R z (S.neg i) y) =
      vd z * ∑ l, pc z i l * killing c ((R.T z : Mat D L) ^ (l : ℕ) *ᵥ x) y := by
  have h1 : killing c (pv R z i x) y = ∑ l, pc z i l * killing c ((R.T z : Mat D L) ^ (l : ℕ) *ᵥ x) y := by
    rw [pv, ← kilL_apply, map_sum, LinearMap.sum_apply]; simp
  have h2 := Shared.Tor.kil_e R hc y (S.neg i)
  rw [S.neg_neg] at h2
  have h3 : killing c (R.e i) y = R.co (.inr (S.neg i)) y * killing c (R.e i) (R.e (S.neg i)) := by
    rw [killing_comm, h2, killing_comm]
  have h4 := kil_smul c (vd z * R.co (.inr i) x) 1 (R.e i) y
  rw [one_smul, h3] at h4
  rw [← h1, pv_eq R hz, pv_eq R hz, kil_smul, h4]; ring

theorem exists_co_ne {ι : Type} {v : ι → Vec D L} (hv : Submodule.span L (Set.range v) = ⊤)
    (a : S.Ix) : ∃ i, R.co a (v i) ≠ 0 := by
  by_contra! h
  have : R.co a = 0 := LinearMap.ext_on_range hv fun i => h i
  simpa using LinearMap.congr_fun this (R.v a)

/-- The exponent of the coefficients of the projectors. -/
def pE (n : ℕ) : ℕ := n * (n + n)

/-- The exponent of the pairings of projected vectors. -/
def kE (n e : ℕ) : ℕ := pE n + (pE n + e + n)

variable {κ : Type} {τ : κ → L →+* ℂ} {u : κ → ℝ}

theorem bd_node (hu : ∀ σ, 1 ≤ u σ) (hl : ∀ i, Bd τ u 1 ((mono z (S.A i) : Lˣ) : L))
    (i : Fin (S.m + 1)) : Bd τ u 1 (node z i) := by
  induction i using Fin.cases
  · exact Bd.one hu
  · exact hl _

theorem bd_np (hu : ∀ σ, 1 ≤ u σ) (hn : S.m + 1 ≤ n)
    (hl : ∀ i, Bd τ u 1 ((mono z (S.A i) : Lˣ) : L)) (i l : Fin (S.m + 1)) :
    Bd τ u n (pj i (np z l)) :=
  ((bd_node hu hl i).pow l).mono hu (by have := l.2; omega)

theorem bd_pc (hu : ∀ σ, 1 ≤ u σ) (hn : S.m + 1 ≤ n)
    (hl : ∀ i, Bd τ u 1 ((mono z (S.A i) : Lˣ) : L)) (i : Fin S.m) (l : Fin (S.m + 1)) :
    Bd τ u (pE n) (pc z i l) := by
  have hc' : Fintype.card (Fin (S.m + 1)) ≤ n := by rwa [Fintype.card_fin]
  have h1 : ∀ j, Bd τ u n (pj j (Pi.single i.succ 1 : Fin (S.m + 1) → L)) := fun j => by
    change Bd τ u n ((Pi.single i.succ 1 : Fin (S.m + 1) → L) j)
    rw [Pi.single_apply]; split_ifs; exacts [Bd.one hu, Bd.zero]
  exact Bd.cf (τ := τ) (u := u) (e := n) (f := n) (v := np z) (φ := pj) hu hc'
    (bd_np hu hn hl) h1 l

theorem bd_vd (hu : ∀ σ, 1 ≤ u σ) (hn : S.m + 1 ≤ n)
    (hl : ∀ i, Bd τ u 1 ((mono z (S.A i) : Lˣ) : L)) : Bd τ u (pE n) (vd z) :=
  Bd.det (f := n) hu (by rwa [Fintype.card_fin]) (bd_np hu hn hl)

theorem kil_pv_ne (hc : IsSemisimple c) (hz : RFr.SReg (S := S) z) {i : Fin S.m}
    {x y : Vec D L} (hx : R.co (.inr i) x ≠ 0) (hy : R.co (.inr (S.neg i)) y ≠ 0) :
    killing c (pv R z i x) (pv R z (S.neg i) y) ≠ 0 := by
  rw [pv_eq R hz, pv_eq R hz, kil_smul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (vd_ne hz) hx)
    (mul_ne_zero (vd_ne hz) hy)) (Shared.Tor.kil_opp_ne_zero R hc _)

/-- Simple root vectors in the lattice with pairings of controlled size. -/
theorem exists_pairs (hc : IsSemisimple c) (hz : RFr.SReg (S := S) z) (hu : ∀ σ, 1 ≤ u σ)
    (hn : S.m + 1 ≤ n) (hl : ∀ i, Bd τ u 1 ((mono z (S.A i) : Lˣ) : L))
    {Λ : Submodule (𝓞 L) (Vec D L)} {ι : Type} {v : ι → Vec D L}
    (hv : Submodule.span L (Set.range v) = ⊤)
    (hst : ∀ a (l : ℕ), (R.T z : Mat D L) ^ l *ᵥ v a ∈ Λ)
    (hk : ∀ a b (l : ℕ), l < n → Bd τ u e (killing c ((R.T z : Mat D L) ^ l *ᵥ v a) (v b))) :
    ∃ E Fv : Fin S.r → Vec D L, (∀ j, E j ∈ Λ) ∧ (∀ j, Fv j ∈ Λ) ∧
      (∀ j, ∃ t : L, E j = t • eS R j) ∧ (∀ j, ∃ t : L, Fv j = t • fS R j) ∧
      (∀ j, killing c (E j) (Fv j) ≠ 0) ∧ ∀ j, Bd τ u (kE n e) (killing c (E j) (Fv j)) := by
  have hc' : Fintype.card (Fin (S.m + 1)) ≤ n := by rwa [Fintype.card_fin]
  have hpc := bd_pc hu hn hl
  have hmem : ∀ i a, pv R z i (v a) ∈ Λ := fun i a =>
    sum_mem fun l _ => ism Λ (hpc i l).1 (hst a l)
  choose a ha using fun i : Fin S.m => exists_co_ne R hv (.inr i)
  refine ⟨fun j => pv R z (S.s j) (v (a (S.s j))),
    fun j => pv R z (S.neg (S.s j)) (v (a (S.neg (S.s j)))),
    fun j => hmem _ _, fun j => hmem _ _, fun j => ⟨_, pv_eq R hz _ _⟩,
    fun j => ⟨_, pv_eq R hz _ _⟩, fun j => ?_, fun j => ?_⟩
  · exact kil_pv_ne R hc hz (ha _) (ha _)
  · rw [kil_pv R hc hz]
    exact (bd_vd hu hn hl).mul (Bd.sum hu hc' fun l => (hpc _ l).mul (hk _ _ _ (l.2.trans_le hn)))

end Proj


/-! ### Extending a lattice to a larger field -/

section Ext
variable {D : ℕ} {k : Type} [Field k] [NumberField k] (L : Type) [Field L] [NumberField L]
  [Algebra k L]

/-- The `𝓞 L`-span of a lattice over `k`. -/
def exL (M : Submodule (𝓞 k) (Vec D k)) : Submodule (𝓞 L) (Vec D L) :=
  Submodule.span (𝓞 L) ((fun x => algebraMap k L ∘ x) '' (M : Set (Vec D k)))

variable {L}

theorem mem_exL {M : Submodule (𝓞 k) (Vec D k)} {x : Vec D k} (hx : x ∈ M) :
    algebraMap k L ∘ x ∈ exL L M := Submodule.subset_span ⟨x, hx, rfl⟩

theorem span_bil {V W : Type} [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
    [IsScalarTower (𝓞 L) L V] [AddCommGroup W] [Module L W]
    (B : V →ₗ[L] V →ₗ[L] W) (T : IL L W) {s : Set V} (h : ∀ x ∈ s, ∀ y ∈ s, B x y ∈ T) :
    ∀ x ∈ Submodule.span (𝓞 L) s, ∀ y ∈ Submodule.span (𝓞 L) s, B x y ∈ T := by
  have key : ∀ (f : V →ₗ[L] W), (∀ x ∈ s, f x ∈ T) → ∀ x ∈ Submodule.span (𝓞 L) s, f x ∈ T := by
    intro f hf x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hf x hx
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul a x _ h => rw [← algebraMap_smul L a x, map_smul]; exact T.stb a.isIntegral_coe h
  exact fun x hx => key (B x) fun y hy => key (B.flip y) (fun x hx => h x hx y hy) x hx

theorem lieL_exL {c : Bracket D k} {M : Submodule (𝓞 k) (Vec D k)}
    (hcl : ∀ x ∈ M, ∀ y ∈ M, br c x y ∈ M) (hk : ∀ x ∈ M, ∀ y ∈ M, IsIntegral ℤ (killing c x y)) :
    LieL (c.map (algebraMap k L)) (exL L M) where
  cl := span_bil (brL _) (il (exL L M)) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change br _ _ _ ∈ exL L M
    rw [br_map]; exact mem_exL (hcl x hx y hy))
  kil := span_bil (kilL _) (ic L) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change IsIntegral ℤ (killing _ _ _)
    rw [kil_map]; exact (hk x hx y hy).algebraMap)

theorem span_up {ι : Type} {v : ι → Vec D k} (hv : Submodule.span k (Set.range v) = ⊤) :
    Submodule.span L (Set.range fun i => algebraMap k L ∘ v i) = ⊤ := by
  have key : ∀ x, algebraMap k L ∘ x ∈
      Submodule.span L (Set.range fun i => algebraMap k L ∘ v i) := fun x => by
    induction (hv ▸ Submodule.mem_top : x ∈ Submodule.span k (Set.range v)) using
      Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [comp_zero']; exact zero_mem _
    | add x y _ _ h h' =>
      rw [show algebraMap k L ∘ (x + y) = algebraMap k L ∘ x + algebraMap k L ∘ y from
        funext fun _ => map_add _ _ _]
      exact add_mem h h'
    | smul a x _ h => rw [comp_smul']; exact Submodule.smul_mem _ _ h
  refine eq_top_iff.2 ((Pi.basisFun L (Fin D)).span_eq.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  simpa [comp_single] using key (Pi.single i 1)

/-! ### Relative norms -/

theorem bd_up {e : ℕ} {u : (k →+* ℂ) → ℝ} {s : k} (h : Bd id u e s) :
    Bd (id : (L →+* ℂ) → _) (fun τ => u (τ.comp (algebraMap k L))) e (algebraMap k L s) :=
  ⟨h.1.algebraMap, fun τ => h.2 _⟩

theorem bd_prod {κ ι K : Type} [Field K] {τ : κ → K →+* ℂ} {u : κ → ℝ} {e : ℕ}
    (hu : ∀ σ, 1 ≤ u σ) (t : Finset ι) {s : ι → K} (h : ∀ i, Bd τ u e (s i)) :
    Bd τ u (t.card * e) (∏ i ∈ t, s i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Bd.one hu
  | insert i t hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i).mul ih

variable (k) in
/-- The relative norm of an algebraic integer. -/
def rnm (s : L) : 𝓞 k :=
  open Classical in if hs : IsIntegral ℤ s then RingOfIntegers.norm k ⟨s, hs⟩ else 0

theorem coe_rnm {s : L} (hs : IsIntegral ℤ s) : (rnm k s : k) = Algebra.norm k s := by
  rw [rnm, dif_pos hs]; rfl

variable [IsGalois k L]

theorem rnm_spec {e : ℕ} {u : (k →+* ℂ) → ℝ} (hu : ∀ σ, 1 ≤ u σ)
    (hτ : ∀ σ : k →+* ℂ, ∃ τ : L →+* ℂ, τ.comp (algebraMap k L) = σ) {s : L} (h0 : s ≠ 0)
    (h : Bd (id : (L →+* ℂ) → _) (fun τ => u (τ.comp (algebraMap k L))) e s) :
    rnm k s ≠ 0 ∧ Dv s (algebraMap k L (rnm k s)) ∧
      Bd id u (finrank k L * e) (rnm k s : k) := by
  have hp := Algebra.norm_eq_prod_automorphisms k s
  have h1 : (rnm k s : k) ≠ 0 := by rw [coe_rnm h.1]; exact Algebra.norm_ne_zero_iff.2 h0
  refine ⟨RingOfIntegers.coe_ne_zero_iff.1 h1, ?_, ?_⟩
  · let a : 𝓞 L := ⟨s, h.1⟩
    obtain ⟨t, ht⟩ := RingOfIntegers.dvd_norm k a
    refine ⟨t, t.isIntegral_coe, ?_⟩
    rw [coe_rnm h.1]
    exact congrArg (fun b : 𝓞 L => (b : L)) ht
  · rw [coe_rnm h.1]
    refine ⟨Algebra.isIntegral_norm k h.1, fun σ => ?_⟩
    obtain ⟨τ, rfl⟩ := hτ σ
    have h1 := bd_prod (τ := fun _ : Unit => τ) (u := fun _ => u (τ.comp (algebraMap k L)))
      (fun _ => hu _) univ (s := fun g : L ≃ₐ[k] L => g s) fun g =>
        ⟨h.1.map g, fun _ => by
          have := h.2 (τ.comp (g : L →+* L))
          have e' : (τ.comp (g : L →+* L)).comp (algebraMap k L) = τ.comp (algebraMap k L) :=
            RingHom.ext fun x => congrArg τ (g.commutes x)
          simp only [e'] at this; exact this⟩
    rw [card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, ← hp] at h1
    exact h1.2 ()

end Ext

end

end WeightModel.HW
