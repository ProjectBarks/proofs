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

public import ThinPart.LieArith.CvPre
public import ThinPart.LieArith.CvLoc1
public import ThinPart.WeightModel.Bridge

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # The rational points of the cover -/

open NumberField
open WeightModel.HW (Vld nn tm dat bk Sm Can Fit)
open Shared (Amb Arith Rat chr SelfDualAt)
open Shared.Tor (Pm Dm Cg)
open Shared.Exp (und)
open LevelTheory.Sh (dl Fills)
open GapTheory.Lat (lieLat isLattice_lieLat stab_lieLat br_mem_lieLat)
open GapTheory.Flt (Off)
open GapTheory.Lift (ratG desc up_desc Ctl index_le_of_galois fixSub)
open Shared.Tr (xg g0_ind)

/-! ### Generic helpers -/

section Help
variable {k L F : Type} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F] [Normal k F]
  (f : L →ₐ[k] F)

theorem exists_ext' (τ : L ≃ₐ[k] L) : ∃ σ : F ≃ₐ[k] F, ∀ a, σ (f a) = f (τ a) :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k L F := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  ⟨τ.liftNormal F, τ.liftNormal_commutes F⟩

theorem exists_res' [Normal k L] (σ : F ≃ₐ[k] F) : ∃ τ : L ≃ₐ[k] L,
    ∀ a, σ (f a) = f (τ a) :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k L F := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  ⟨σ.restrictNormal L, fun a => (σ.restrictNormal_commutes L a).symm⟩

end Help

section Help2
variable {E F : Type} [Field E] [NumberField E] [Field F] (f : E →+* F) {n : ℕ} {Y : Type}
  [Group Y]

/-- The elements with entries in `E`. -/
def ratE (ρ : Y →* (Mat n F)ˣ) : Subgroup Y := letI := f.toAlgebra; ratG E ρ

theorem mem_ratE {ρ : Y →* (Mat n F)ˣ} {y : Y} :
    y ∈ ratE f ρ ↔ ∃ a : Mat n E, a.map f = ρ y := Iff.rfl

/-- Descent of a representation. -/
def descE (ρ : Y →* (Mat n F)ˣ) (h : ∀ y, ∃ a : Mat n E, a.map f = ρ y) :
    Y →* (Mat n E)ˣ := letI := f.toAlgebra; desc ρ h

theorem descE_map (ρ : Y →* (Mat n F)ˣ) (h : ∀ y, ∃ a : Mat n E, a.map f = ρ y)
    (y : Y) : (descE f ρ h y : Mat n E).map f = ρ y := letI := f.toAlgebra; up_desc ρ h y

/-- Control of the conjugates of matrix units. -/
def CtlE {β : Type} [DecidableEq β] (blk : Fin n → β) (a : 𝓞 E) (u : (Mat n F)ˣ) : Prop :=
  letI := f.toAlgebra; Ctl blk a u

theorem CtlE.int {f : E →+* F} {β : Type} [DecidableEq β] {blk : Fin n → β} {a : 𝓞 E}
    {u : (Mat n F)ˣ} (h : CtlE f blk a u) {X : Mat n E} (hX : X.map f = u) :
    (a : E) • X ∈ intMat E n := letI := f.toAlgebra; mem_intMat.2 (Ctl.isIntegral' h hX)

end Help2

section Gen
variable {X : Dat} {k : Type} [Field k] [CharZero k] {m : ℕ} {c : Bracket X.D k}
  {ρ : Vec X.D k →ₗ[k] Mat m k} {P : Rep X (AlgebraicClosure k)}
  {B : GLF k X.D} {Φ : P.G0 →* GLF k m}

/-- The Galois group of the algebraic closure. -/
abbrev Gk (k : Type) [Field k] : Type := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k

/-- The semilinear action fixing the rational form. -/
def galK (hc : IsSemisimple c) (hB : Iso P.c (c.map (algebraMap k _)) B) (σ : Gk k) :
    Rep.Gal P.adj :=
  Rep.galOf (P := P) σ.toRingEquiv (algebraMap k _) σ.commutes ⟨c, hc⟩ B⁻¹ hB.inv

variable {hc : IsSemisimple c} {hB : Iso P.c (c.map (algebraMap k _)) B} {σ : Gk k}
  {ψ : P.G0 →* P.G0}

theorem snd_galK (L : Rep.Lft (galK hc hB σ) ψ) {g : P.G0} {a : Mat X.D k}
    (ha : cju B ((g : Pr X (AlgebraicClosure k)).2 : MF k X.D) = up a) :
    (ψ g : Pr X (AlgebraicClosure k)).2 = (g : Pr X (AlgebraicClosure k)).2 := by
  rw [L.snd]
  refine Units.ext (cju_inj B ?_)
  rw [ha]
  change cju B (cju (B⁻¹ * (mu σ.toRingEquiv.toRingHom B⁻¹)⁻¹)
    (((g : Pr X (AlgebraicClosure k)).2 : MF k X.D).map σ.toRingEquiv.toRingHom)) = _
  rw [cju_mul_left, cju_cju_inv, map_inv, inv_inv, ← map_cju, ha]
  exact gal_up σ a

/-- The transfer is equivariant. -/
theorem TrC.equiv (hρ : IsFaithfulRep c ρ) (T : TrC ρ B Φ) (L : Rep.Lft (galK hc hB σ) ψ)
    (g : P.G0) : Φ (ψ g) = galU σ (Φ g) := by
  let Γ := galK hc hB σ
  have hθ : ∀ x, (B : MF k X.D) *ᵥ Γ.θ x = σ ∘ ((B : MF k X.D) *ᵥ x) := fun x => by
    change (B : MF k X.D) *ᵥ (((B⁻¹ * (mu σ.toRingEquiv.toRingHom B⁻¹)⁻¹ : GLF k X.D) :
      MF k X.D) *ᵥ (σ.toRingEquiv.toRingHom ∘ x)) = _
    rw [mv_mul, mv_mv_inv, map_inv, inv_inv, coe_mu, map_mv]; rfl
  refine g0_ind P (p := fun g => Φ (ψ g) = galU σ (Φ g)) (by simp)
    (fun g h a b => by rw [map_mul, map_mul, map_mul, map_mul, a, b]) (fun i t => Units.ext ?_) g
  have hn := (Rep.nil_e (P := P) i).smul t
  have hn' : P.Nil (Γ.θ (t • P.R.e i)) := Rep.nil_of_ad (Γ.nil_θ hn.ad)
  rw [show ψ (xg P i t) = eg hn' from Subtype.ext (L.exp _ hn), T.eg_eq hρ hB hc hn']
  change _ = ((Φ (xg P i t) : MF k m)).map σ.toRingEquiv.toRingHom
  rw [T.tr.xr, ← nilExp_map]
  congr 1
  change extL ρ _ ((B : MF k X.D) *ᵥ _) = (extL ρ _ ((B : MF k X.D) *ᵥ _)).map σ
  rw [hθ, gal_extL]

end Gen

/-! ### The model -/

variable {A : Amb} {P : Arith A} {r : Rat P} {L : Type} [Field L] [NumberField L] [Algebra P.k L]

theorem τB_eq {S : RSys} {c : Bracket P.D L} {R : RFr S c} (X : Can R) :
    τB R.card_eq X.B = X.τ := LinearMap.ext fun y => (X.τ_eq y).symm

/-- The model of a compatible twist. -/
def Mdl.ofFit {S : RSys} {R : RFr S (P.ck.map (algebraMap P.k L))} (X : Can R) (hs : Sm S)
    {b : 𝓞 P.k} (hb : b ≠ 0) (hf : Fit X (lieLat r) b) : Mdl r L where
  S := S
  h := R.card_eq
  hv := X.vld
  sm := hs
  B := X.B
  iso := by
    change Iso ((WeightModel.HW.cq R.card_eq).map (Rat.castHom L)) _ _
    rw [← X.cs_eq]; exact X.B_br
  b := b
  b_ne := hb
  int := by rw [τB_eq]; exact hf.int
  back := by rw [τB_eq]; exact hf.back
  gen := by rw [τB_eq]; exact hf.gen

namespace Mdl
variable (W : Mdl r L)

/-- The chosen embedding. -/
abbrev ι : L →+* AlgebraicClosure P.k := W.emb.toRingHom

/-- The modulus over `L`. -/
abbrev bL : 𝓞 L := algebraMap (𝓞 P.k) (𝓞 L) W.b

/-- The elements defined over `L`. -/
def YL : Subgroup W.Y := ratE W.ι W.u

/-- Control of the conjugates of matrix units. -/
def HasCtl : Prop := ∀ y : W.Y, CtlE W.ι (bk W.S) W.bL (W.u y)

theorem ctlE_of {S : RSys} {R : RFr S (P.ck.map (algebraMap P.k L))} {X : Can R} {b : 𝓞 P.k}
    (hf : Fit X (lieLat r) b) {F : Type} [Field F] [CharZero F] (f : L →+* F)
    {u : Pr (dat S R.card_eq) F} (hu : u ∈ (X.vld.RM F).G0) {g : (Mat P.D P.k)ˣ}
    (hg : g ∈ normK r) (hact : ∀ y, cju u.1 ((X.τ y).map f) =
      (X.τ ((g : Mat P.D P.k).map (algebraMap P.k L) *ᵥ y)).map f) :
    CtlE f (bk S) (algebraMap (𝓞 P.k) (𝓞 L) b) u.1 :=
  letI := f.toAlgebra; hf.ctl_norm (X.vld.isM F) hu hg hact

theorem hasCtl_ofFit {S : RSys} {R : RFr S (P.ck.map (algebraMap P.k L))} (X : Can R)
    (hs : Sm S) {b : 𝓞 P.k} (hb : b ≠ 0) (hf : Fit X (lieLat r) b) : (ofFit X hs hb hf).HasCtl :=
  fun y => ctlE_of hf (ofFit X hs hb hf).ι ((ofFit X hs hb hf).g0 y).2
    ((ofFit X hs hb hf).mem y).1 fun z => by
      rw [← τB_eq]; exact (ofFit X hs hb hf).cju_τ y z

/-! ### The lifted Galois action -/

/-- The semilinear action. -/
def gal (σ : Gk P.k) : Rep.Gal W.Q.adj := galK (P := W.Q) P.simple.2.1 W.isoF σ

/-- Its lift. -/
def lf (σ : Gk P.k) : W.Q.G0 →* W.Q.G0 :=
  (Rep.exists_lft ((W.hv.isM _).ok W.hv) W.hv.hs (W.gal σ)).choose

theorem lft (σ : Gk P.k) : Rep.Lft (W.gal σ) (W.lf σ) :=
  (Rep.exists_lft ((W.hv.isM _).ok W.hv) W.hv.hs (W.gal σ)).choose_spec

theorem lf_snd (σ : Gk P.k) (y : W.Y) :
    (W.lf σ (W.g0 y)).1.2 = (W.g0 y).1.2 :=
  snd_galK (W.lft σ) (a := W.rep y) (by rw [W.snd_eq, W.cju_cj])

/-- **The cover**: the elements defined over `L` and fixed by the lifted Galois action. -/
def XR : Subgroup W.Y := W.YL ⊓ fixSub W.g0 W.lf

/-- The matrices over `L`. -/
def uL : W.XR →* (Mat (nn W.S) L)ˣ :=
  descE W.ι (W.u.comp W.XR.subtype) fun x => x.2.1

theorem uL_map (x : W.XR) : (W.uL x : Mat (nn W.S) L).map W.ι = (W.u x : MF P.k (nn W.S)) :=
  descE_map W.ι (W.u.comp W.XR.subtype) (fun x => x.2.1) x

theorem rat (x : W.XR) : ∃ h : Mat P.m P.k, (W.φ x : MF P.k P.m) = up h :=
  exists_up_of_fixed fun σ => congrArg Units.val
    ((W.trC.equiv P.faithful (W.lft σ) _).symm.trans (congrArg W.Φ (x.2.2 σ)))

variable [IsGalois P.k L]

/-- An extension of an automorphism of `L`. -/
def ext (τ : L ≃ₐ[P.k] L) : Gk P.k :=
  (exists_ext' W.emb τ).choose

theorem ext_spec (τ : L ≃ₐ[P.k] L) (a : L) : W.ext τ (W.ι a) = W.ι (τ a) :=
  (exists_ext' W.emb τ).choose_spec a

variable {W} {σ : Gk P.k} {τ : L ≃ₐ[P.k] L}

/-- Fixed points are characterized by certificates over `L`. -/
theorem fix_iff (hσ : ∀ a, σ (W.ι a) = W.ι (τ a)) {y : W.Y} {a : Mat (nn W.S) L}
    (ha : a.map W.ι = (W.u y : MF P.k (nn W.S))) :
    W.lf σ (W.g0 y) = W.g0 y ↔ Cert W.h (twL τ W.B⁻¹) a (a.map (gh τ)) := by
  have e1 : (twL τ W.B⁻¹).map W.ι = (uOf (W.gal σ) : MF P.k P.D) := by
    rw [twL, twU_map W.ι (σ := gh τ) (τ := σ.toRingEquiv.toRingHom) hσ, ← coe_mu, map_inv, twU_eq]; rfl
  have e2 : (a.map (gh τ)).map W.ι = (mat (W.g0 y)).map σ.toRingEquiv.toRingHom := by
    rw [show mat (W.g0 y) = a.map W.ι from ha.symm]
    exact Matrix.ext fun _ _ => (hσ _).symm
  constructor
  · intro e
    refine Cert.of_map W.ι ?_
    rw [e1, e2, ha]
    intro i
    obtain ⟨T, h1, h2⟩ := exists_itw (W.hv.isM _) W.hv
      (twU_mem (σ := σ.toRingEquiv.toRingHom) σ.commutes (C := W.BF⁻¹) W.isoF.inv) i
    refine ⟨T, h1, h2, ?_⟩
    have := h1.lft (W.hv.isM _) (W.lft σ) (W.g0 y)
    rwa [e] at this
  · intro H
    have := H.map W.ι
    rw [e1, e2, ha] at this
    exact this.fix (W.hv.isM _) W.hv (W.lft σ) (W.lf_snd σ y)

theorem cert (τ : L ≃ₐ[P.k] L) (x : W.XR) :
    Cert W.h (twL τ W.B⁻¹) (W.uL x : Mat (nn W.S) L) ((W.uL x : Mat (nn W.S) L).map (gh τ)) :=
  (fix_iff (W.ext_spec τ) (W.uL_map x)).1 (x.2.2 _)

variable (W)

/-- The index of the cover among the elements defined over `L`. -/
theorem idx_gal {c : ℕ} (hc : zk W.S ^ W.S.r ≤ c) :
    W.XR.relIndex W.YL ≠ 0 ∧ W.XR.relIndex W.YL ≤ c ^ finrank P.k L := by
  obtain ⟨K, hK, hK'⟩ := ((W.hv.isM (AlgebraicClosure P.k)).ok W.hv).exists_ker W.hv.hs
  refine index_le_of_galois (k := P.k) (L := L) (W.g0.comp W.YL.subtype) (fun τ => W.lf (W.ext τ))
    K.finite_toSet (by rw [Set.ncard_coe_finset]; exact hK.trans hc) (fun τ y => hK' _ ?_)
    (W.XR.subgroupOf W.YL) fun y hy => ⟨y.2, fun σ => ?_⟩
  · change ((W.lf (W.ext τ) (W.g0 y)).1 * (W.g0 y).1⁻¹).2 = 1
    rw [Prod.snd_mul, Prod.snd_inv, W.lf_snd, mul_inv_cancel]
  · obtain ⟨a, ha⟩ := (mem_ratE _).1 y.2
    obtain ⟨τ, hτ⟩ := exists_res' W.emb σ
    exact (fix_iff hτ ha).2 ((fix_iff (W.ext_spec τ) ha).1 (hy τ))

omit [IsGalois P.k L] in
theorem pow_mem_XR {y : W.Y} (hy : y ∈ W.YL) : y ^ zk W.S ∈ W.XR :=
  ⟨_root_.pow_mem hy _, fun σ => by
    rw [map_pow, map_pow]
    exact Subtype.ext (((W.hv.isM _).ok W.hv).pow_eq W.hv.hs (W.g0 y).2 (W.lf σ _).2
      (W.lf_snd σ y))⟩

omit [IsGalois P.k L] in
theorem lift_XR {e f : ℕ} (he : expo W.S ∣ e) (hf : ∀ y : W.Y, y ^ f ∈ W.YL)
    (hz : zk W.S ∣ e) {g : (Mat P.D P.k)ˣ} (hg : g ∈ dl r) :
    g ^ (e * f * e) ∈ (W.rep.comp W.XR.subtype).range := by
  obtain ⟨y, hy⟩ := LevelTheory.Sh.pow_mem_of_dvd he (W.pow_mem hg)
  obtain ⟨t, ht⟩ := hz
  refine ⟨⟨(y ^ f) ^ e, ?_⟩, ?_⟩
  · rw [ht, pow_mul]; exact _root_.pow_mem (W.pow_mem_XR (hf y)) t
  · change W.rep ((y ^ f) ^ e) = _
    rw [map_pow, map_pow, hy, ← pow_mul, ← pow_mul, _root_.mul_assoc]

omit [IsGalois P.k L] in
theorem bdL (x : W.XR) : GapTheory.Lift.BD (bk W.S) (W.uL x : Mat (nn W.S) L) := fun p q h =>
  W.ι.injective (by
    rw [map_zero]; exact (congrFun (congrFun (W.uL_map x) p) q).trans (W.bd x p q h))

omit [IsGalois P.k L] in
theorem det1L (x : W.XR) (i : Fin W.S.r) :
    (GapTheory.Lift.bk (bk W.S) i (W.uL x : Mat (nn W.S) L)).det = 1 :=
  W.ι.injective (by
    rw [map_one, RingHom.map_det, ← W.det1 x i, ← W.uL_map]; rfl)

omit [IsGalois P.k L] in
/-- The cover in matrix form. -/
def toCov (hC : W.HasCtl) (e₀ : ℕ) (he : ∀ g ∈ dl r, g ^ e₀ ∈ (W.rep.comp W.XR.subtype).range) :
    GapTheory.Flt.Cov r L (nn W.S) W.S.r where
  X := W.XR
  rep := W.rep.comp W.XR.subtype
  mem x := W.mem x
  u := W.uL
  blk := bk W.S
  bd := W.bdL
  det1 := W.det1L
  τ := τB W.h W.B
  act := act _ W.uL_map
  b := W.b
  b_ne := W.b_ne
  int_u x := (hC x).int (W.uL_map x)
  model := W.model
  φ := W.φ.comp W.XR.subtype
  cov x := W.cov x
  acts x := W.acts x
  rat := W.rat
  emb := W.emb
  poly := let ⟨q, hq⟩ := W.poly; ⟨q, fun x => (hq x).trans (by rw [← W.uL_map]; rfl)⟩
  e0 := e₀
  lift0 := he

/-- **Absorption.** -/
theorem absorb1 {e₀ c₀ e₁ p₀ p₁ : ℕ} (K : Cst0 P.D e₀ c₀ e₁ p₀)
    (K1 : ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p],
      p₁ < p → Abs1 W.hv K ∧ Det W.hv (AlgebraicClosure K)) {v : Pm P.k}
    (hp : p₀ < chr v) (hp1 : p₁ < chr v) (hb : W.b ∉ v.asIdeal) (hd : SelfDualAt (lieLat r) v P.ck)
    (hdm : ∀ w, und P.k w = v → ∀ x, Dm w 0 (W.uL x : Mat (nn W.S) L)) {Z N : Subgroup W.XR}
    (hN : ∀ x, (∀ w, und P.k w = v → Cg w 1 (W.uL x)) → x ∈ N)
    (hZ : Fills (lieLat r) (W.rep.comp W.XR.subtype) P.ck v Z) (x : W.XR) : x ∈ Z ⊔ N := by
  obtain ⟨hD, hden, e, -, -, hK⟩ := K.abs W.S W.h W.hv W.sm (Rv v) (chr v) hp
  obtain ⟨hA, hdet⟩ := K1 (Rv v) (chr v) hp1
  have hoff : ∀ w : Pm L, und P.k w = v → Off W.b w := fun w hw => by rw [Off, hw]; exact hb
  have T : At W.hv (isLattice_lieLat r) P.ck W.B (W.rep.comp W.XR.subtype) W.uL v :=
    ⟨⟨P.simple.2.1, (isLattice_lieLat r).1, (isLattice_lieLat r).2,
      fun _ hy _ hz => br_mem_lieLat hy hz, fun _ => preserves_one, hd⟩, W.iso,
      fun x _ => stab_lieLat (W.mem x).1, rec' _ W.uL_map, fun w hw => W.model.int w (hoff w hw),
      fun w hw => W.model.back w (hoff w hw), hdm⟩
  exact T.absorb1 hD hden hA hdet hK cert hN hZ x

end Mdl

end

end LieArith.Cv
