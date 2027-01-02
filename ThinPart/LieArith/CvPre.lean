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

public import ThinPart.LieArith.CvCov
public import ThinPart.LieArith.CvAbs
public import ThinPart.WeightModel.Lat
public import ThinPart.GapTheory.FiltCov

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # The pre-cover attached to a model over an extension -/

open NumberField
open WeightModel.HW (Vld nn tm dat bk Sm exists_boundS)
open Shared (Amb Arith Rat Plc chr SelfDualAt)
open Shared.Tor (Pm Dm Cg upv)
open Shared.Exp (und)
open LevelTheory.Sh (dl Fills)
open GapTheory.Lat (lieLat isLattice_lieLat stab_lieLat br_mem_lieLat)
open GapTheory.Flt (Model Off)

/-! ### Uniform constants -/

/-- The constants attached to the pre-cover. -/
structure Cst0 (D e₀ c₀ e₁ p₀ : ℕ) : Prop where
  e₀_pos : 0 < e₀
  e₁_pos : 0 < e₁
  le : ∀ (S : RSys) (h : S.r + S.m = D), Sm S → expo S ∣ e₀ ∧ zk S ^ S.r ≤ c₀
  abs : ∀ (S : RSys) (h : S.r + S.m = D) (hv : Vld h), Sm S →
    ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p], p₀ < p →
      D ≤ p ∧ ¬ p ∣ den h ∧ ∃ e, e * e ∣ e₁ ∧ Abs hv K e ∧ Ker hv (AlgebraicClosure K) e

theorem exists_cst0 (D : ℕ) : ∃ e₀ c₀ e₁ p₀, Cst0 D e₀ c₀ e₁ p₀ := by
  obtain ⟨N, hN⟩ := exists_boundS D expo
  obtain ⟨c₀, hc⟩ := exists_boundS D fun S => zk S ^ S.r
  obtain ⟨e, p₀, he, hD, H⟩ := exists_absK D
  refine ⟨N.factorial, c₀, e * e, p₀, N.factorial_pos, Nat.mul_pos he he,
    fun S h hs => ⟨Nat.dvd_factorial (expo_pos S) (hN S h.le hs), hc S h.le hs⟩,
    fun S h hv hs K _ _ p _ _ hp => ?_⟩
  obtain ⟨a, b, c⟩ := H S h hv hs K p hp
  exact ⟨hD.trans hp.le, c, e, dvd_rfl, a, b⟩

/-! ### The model -/

variable {A : Amb} {P : Arith A}

/-- A fixed model over `L` compared with the Lie lattice up to the modulus `b`. -/
structure Mdl (r : Rat P) (L : Type) [Field L] [NumberField L] [Algebra P.k L] where
  S : RSys
  h : S.r + S.m = P.D
  hv : Vld h
  sm : Sm S
  /-- From model coordinates to those of `P.ck`. -/
  B : (Mat P.D L)ˣ
  iso : Iso (cf h L) (P.ck.map (algebraMap P.k L)) B
  b : 𝓞 P.k
  b_ne : b ≠ 0
  int : ∀ y ∈ lieLat r, algebraMap P.k L b • τB h B (upv L y) ∈ intMat L (nn S)
  back : ∀ z, τB h B z ∈ intMat L (nn S) →
    algebraMap P.k L b • z ∈ GapTheory.Flt.extL L (lieLat r)
  gen : ∀ p q, bk S p = bk S q → algebraMap P.k L b • Matrix.single p q (1 : L) ∈
    Algebra.adjoin (𝓞 L) (GapTheory.Flt.gens L (lieLat r) (τB h B))

namespace Mdl
variable {r : Rat P} {L : Type} [Field L] [NumberField L] [Algebra P.k L] (W : Mdl r L)

theorem model : Model (lieLat r) (bk W.S) (τB W.h W.B) W.b :=
  Model.of_glob W.b_ne W.int W.back W.gen

/-- The chosen embedding. -/
def emb (_ : Mdl r L) : L →ₐ[P.k] AlgebraicClosure P.k := IsAlgClosed.lift

theorem map_emb {n : ℕ} (a : Mat n P.k) :
    (a.map (algebraMap P.k L)).map W.emb.toRingHom = up a :=
  Matrix.ext fun _ _ => W.emb.commutes _

/-- The change of coordinates over the algebraic closure. -/
def BF : GLF P.k P.D := mu W.emb.toRingHom W.B

/-- The cover over the algebraic closure. -/
abbrev Q : Rep (dat W.S W.h) (AlgebraicClosure P.k) := W.hv.RM _

theorem isoF : Iso W.Q.c (P.ck.map (algebraMap P.k _)) W.BF := by
  have := W.iso.map W.emb.toRingHom
  rwa [cf_map, bracket_map_map, show W.emb.toRingHom.comp (algebraMap P.k L) =
    algebraMap P.k _ from RingHom.ext W.emb.commutes] at this

/-- Rational matrices in model coordinates. -/
def cj : (Mat P.D P.k)ˣ →* GLF P.k P.D := (MulAut.conj W.BF⁻¹).toMonoidHom.comp upU

theorem cju_cj (g : (Mat P.D P.k)ˣ) : cju W.BF (W.cj g) = up (g : Mat P.D P.k) := by
  change cju W.BF ((W.BF⁻¹ * upU g * W.BF⁻¹⁻¹ : GLF P.k P.D) : MF P.k P.D) = _
  rw [inv_inv]; exact cju_cju_inv W.BF

theorem cj_mem {g : (Mat P.D P.k)ˣ} (hg : g ∈ dl r) : W.cj g ∈ autGroup W.Q.c :=
  Iso.conj_mem W.isoF.inv (C := W.BF⁻¹) (a := upU g) (Iso.map (algebraMap P.k _) hg.1.1)

/-- The pre-cover. -/
def Y : Subgroup (W.Q.G0 × dl r) :=
  MonoidHom.eqLocus ((MonoidHom.snd _ _).comp (W.Q.G0.subtype.comp (MonoidHom.fst _ _)))
    (W.cj.comp ((dl r).subtype.comp (MonoidHom.snd _ _)))

def rep : W.Y →* (Mat P.D P.k)ˣ := (dl r).subtype.comp ((MonoidHom.snd _ _).comp W.Y.subtype)

/-- The element of the cover. -/
def g0 : W.Y →* W.Q.G0 := (MonoidHom.fst _ _).comp W.Y.subtype

def u : W.Y →* GLF P.k (nn W.S) :=
  (MonoidHom.fst _ _).comp (W.Q.G0.subtype.comp W.g0)

theorem mem (y : W.Y) : W.rep y ∈ dl r := y.1.2.2

theorem snd_eq (y : W.Y) : (W.g0 y : Pr (dat W.S W.h) _).2 = W.cj (W.rep y) := y.2

theorem mem_range {g : (Mat P.D P.k)ˣ} (hg : g ∈ dl r) : g ∈ W.rep.range ↔ W.cj g ∈ W.Q.A0 :=
  ⟨by rintro ⟨y, rfl⟩; exact ⟨_, (W.g0 y).2, W.snd_eq y⟩,
    fun ⟨a, ha, e⟩ => ⟨⟨(⟨a, ha⟩, ⟨g, hg⟩), e⟩, rfl⟩⟩

theorem pow_mem {g : (Mat P.D P.k)ˣ} (hg : g ∈ dl r) : g ^ expo W.S ∈ W.rep.range := by
  rw [W.mem_range (_root_.pow_mem hg _), map_pow]
  exact Rep.pow_mem_A0 (P := W.Q) (W.cj_mem hg)

theorem idx : W.rep.range.relIndex (dl r) ≠ 0 ∧ W.rep.range.relIndex (dl r) ≤ W.S.m.factorial := by
  obtain ⟨f, hf⟩ := Rep.exists_label (P := W.Q)
  have := index_le_of_lab (W.rep.range.subgroupOf (dl r))
    (fun g => f ⟨W.cj g, W.cj_mem g.2⟩) fun g g' e => by
      rw [Subgroup.mem_subgroupOf, W.mem_range (g⁻¹ * g').2]
      simpa using hf _ _ e
  rwa [Nat.card_perm, Nat.card_fin] at this

theorem bd (y : W.Y) : GapTheory.Lift.BD (bk W.S) (W.u y : MF P.k (nn W.S)) :=
  (W.hv.isM _).mem_bdG (W.g0 y).2 |>.1

theorem det1 (y : W.Y) (i : Fin W.S.r) :
    (GapTheory.Lift.bk (bk W.S) i (W.u y : MF P.k (nn W.S))).det = 1 := by
  rw [GapTheory.Lift.det_bk']
  refine Eq.trans (congrArg det (Matrix.ext fun p q => ?_)) ((W.hv.isM _).det_cmp (W.g0 y).2 i)
  simp only [WeightModel.HW.cmp, of_apply]; rfl

/-- The conjugate of `τ z`. -/
theorem cju_τ (y : W.Y) (z : Vec P.D L) :
    cju (W.u y) ((τB W.h W.B z).map W.emb.toRingHom) =
      (τB W.h W.B ((W.rep y : Mat P.D P.k).map (algebraMap P.k L) *ᵥ z)).map W.emb.toRingHom := by
  rw [τB_apply, τB_apply, tm_map, tm_map]
  refine (Rep.τ_ac (Rep.G0_le_Nrm (W.g0 y).2) _).symm.trans (congrArg (tm W.h _) ?_)
  rw [ac, W.snd_eq, ← map_mv, ← map_mv, ← map_mv, map_emb, ← coe_mu, map_inv, mulVec_mulVec,
    mulVec_mulVec]
  congr 1
  change ((W.BF⁻¹ * upU (W.rep y) * W.BF⁻¹⁻¹ : GLF P.k P.D) : MF P.k P.D) * _ = _
  rw [inv_inv, Units.val_mul]; exact Units.mul_inv_cancel_right _ W.BF

/-! ### The transfer -/

def Φ : W.Q.G0 →* GLF P.k P.m :=
  (exists_trC (P := W.Q) W.hv.hs ((W.hv.isM _).fund W.hv) P.faithful W.isoF).choose

theorem trC : TrC (P := W.Q) P.ρ W.BF W.Φ :=
  (exists_trC (P := W.Q) W.hv.hs ((W.hv.isM _).fund W.hv) P.faithful W.isoF).choose_spec

def φ : W.Y →* GLF P.k P.m := W.Φ.comp W.g0

theorem cov (y : W.Y) : W.φ y ∈ coverGroup P.ρ := W.trC.cov _

theorem acts (y : W.Y) : Acts P.ρ (W.φ y) (up (W.rep y : Mat P.D P.k)) := by
  have := W.trC.acts (W.g0 y)
  rwa [W.snd_eq, W.cju_cj] at this

theorem poly : ∃ q : Matrix (Fin P.m) (Fin P.m)
    (MvPolynomial (Fin (nn W.S) × Fin (nn W.S)) (AlgebraicClosure P.k)),
    ∀ y, (W.φ y : MF P.k P.m) =
      q.map fun q => MvPolynomial.eval (fun p => (W.u y : MF P.k (nn W.S)) p.1 p.2) q :=
  let ⟨q, hq⟩ := W.trC.tr.poly; ⟨q, fun y => hq _⟩

theorem exists_diff : ∃ C : Finset (GLF P.k P.m), C.card ≤ zk W.S ^ W.S.r ∧
    ∀ y σ, galU σ (W.φ y) * (W.φ y)⁻¹ ∈ C := by
  obtain ⟨C, hC, H⟩ := W.trC.exists_diff P.faithful W.isoF P.simple.2.1 ((W.hv.isM _).ok W.hv)
    W.hv.hs
  exact ⟨C, hC, fun y => H _ _ (by rw [W.snd_eq, W.cju_cj])⟩

/-! ### Absorption on a rational subgroup -/

variable {W} {X : Type} [Group X] (j : X →* W.Y) {uL : X →* (Mat (nn W.S) L)ˣ}

theorem rec' (hu : ∀ x, (uL x : Mat (nn W.S) L).map W.emb.toRingHom = (W.u (j x) : MF P.k (nn W.S))) (x : X) :
    Rec W.hv (uL x : Mat (nn W.S) L)
      (cju W.B⁻¹ ((W.rep (j x) : Mat P.D P.k).map (algebraMap P.k L))) := by
  refine Rec.of_map W.emb.toRingHom ?_
  rw [hu, map_cju, map_emb, map_inv]
  have := rec_of_mem (hv := W.hv) (W.hv.isM _) (W.g0 (j x)).2
  rwa [W.snd_eq] at this

theorem act (hu : ∀ x, (uL x : Mat (nn W.S) L).map W.emb.toRingHom = (W.u (j x) : MF P.k (nn W.S))) (x : X)
    (z : Vec P.D L) : (uL x : Mat (nn W.S) L) * τB W.h W.B z =
      τB W.h W.B ((W.rep (j x) : Mat P.D P.k).map (algebraMap P.k L) *ᵥ z) * uL x :=
  Matrix.map_injective W.emb.toRingHom.injective (by
    simp only [Matrix.map_mul, hu]
    exact (cju_eq_iff _).1 (W.cju_τ (j x) z))

/-- **Absorption.** -/
theorem absorb {e₀ c₀ e₁ p₀ : ℕ} (K : Cst0 P.D e₀ c₀ e₁ p₀)
    (hu : ∀ x, (uL x : Mat (nn W.S) L).map W.emb.toRingHom = (W.u (j x) : MF P.k (nn W.S))) {v : Pm P.k}
    (hp : p₀ < chr v) (hb : W.b ∉ v.asIdeal) (hd : SelfDualAt (lieLat r) v P.ck)
    (hdm : ∀ w, und P.k w = v → ∀ x, Dm w 0 (uL x : Mat (nn W.S) L)) {Z N : Subgroup X}
    (hN : ∀ x, (∀ w, und P.k w = v → Cg w 1 (uL x)) → x ∈ N)
    (hZ : Fills (lieLat r) (W.rep.comp j) P.ck v Z) (x : X) : x ^ e₁ ∈ Z ⊔ N := by
  obtain ⟨hD, hden, e, he, hA, hK⟩ := K.abs W.S W.h W.hv W.sm (Rv v) (chr v) hp
  have hoff : ∀ w : Pm L, und P.k w = v → Off W.b w := fun w hw => by rw [Off, hw]; exact hb
  have T : At W.hv (isLattice_lieLat r) P.ck W.B (W.rep.comp j) uL v :=
    ⟨⟨P.simple.2.1, (isLattice_lieLat r).1, (isLattice_lieLat r).2,
      fun _ hy _ hz => br_mem_lieLat hy hz, fun _ => preserves_one, hd⟩, W.iso,
      fun x _ => stab_lieLat (W.mem (j x)).1, rec' j hu, fun w hw => W.model.int w (hoff w hw),
      fun w hw => W.model.back w (hoff w hw), hdm⟩
  exact LevelTheory.Sh.pow_mem_of_dvd he (T.absorb hD hden hA hK hN hZ x)

end Mdl

end

end LieArith.Cv
