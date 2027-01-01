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
public import DegreeSixKernel.CountCover.En.Lat
public import DegreeSixKernel.CountCover.En.Crt
public import DegreeSixKernel.CountCover.En.Box
public import DegreeSixKernel.CountCover.En.FU
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Witnesses for undetected cubics

The fundamental unit `ε` of the field cut out by a member `f` gives integral data `D`. If `D.M`
is detecting modulo a test prime `v`, then `v` detects `f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace CountCover.En

open Matrix hiding J
open Polynomial NumberField Module
open KernelCore (Cub IsField idx SelfDual NormOne NonSqAt Detects Generic)
open CountCover.Sg (pb pb_pb pb_apply pb_one J mat SL3 GZ zm)
open CountCover.Cnt (chi V6 sym co Iso Wit)

noncomputable section
/-- The coefficients of `f` as a triple. -/
def tri (f : Cub) : ℤ × ℤ × ℤ := (f.a, f.b, f.c)

theorem tri_inj : Function.Injective tri := fun f g h => by
  simp only [tri, Prod.mk.injEq] at h; exact Cub.ext h.1 h.2.1 h.2.2

theorem cb_eq_cbOf {R : Type} [CommRing R] (f : Cub) :
    (cbZ f).map (zc R) = cbOf ((f.a : R), (f.b : R), (f.c : R)) := by
  simp [cbZ, cbOf, Cb.map]

theorem ev_real (f : Cub) (z : ℝ) : ((cbZ f).map (zc ℝ)).ev z = Box.cub (f.a : ℝ) f.b f.c z := by
  rw [cb_eq_cbOf, cbOf_ev]; rfl

section Roots
variable {f : Cub} {H l a b : ℝ} (hH : 1000 ≤ H) (R : Box.Roots H f.a f.b f.c l a b)
include R

theorem ev_roots (z : ℝ) : ((cbZ f).map (zc ℝ)).ev z = Cnt.cub l a b z := by
  rw [ev_real, Box.cub_eq_factor R.hA R.hB R.hC]; rfl

theorem ev_roots_zero : ((cbZ f).map (zc ℝ)).ev l = 0 := by rw [ev_roots R]; simp [Cnt.cub]

include hH in
theorem der_roots_pos : 0 < ((cbZ f).map (zc ℝ)).der l := by
  have : ((cbZ f).map (zc ℝ)).der l = (l - a) ^ 2 + b ^ 2 := by
    rw [cb_eq_cbOf]; simp only [cbOf, Cb.der]; rw [R.hA, R.hB]; ring
  have hb := R.beta_pos hH
  rw [this]; positivity

include hH in
theorem qf_roots_neg {s : Vec3 ℝ} (hs : 0 < Cb.val l s) :
    qf (((cbZ f).map (zc ℝ)).gram s) (((cbZ f).map (zc ℝ)).cof l) < 0 := by
  rw [Cb.qf_cof (ev_roots_zero R)]
  exact neg_neg_of_pos (mul_pos hs (der_roots_pos hH R))

end Roots

namespace Dat
variable {g : Cb ℤ} (D : Dat g)

theorem prQ : Pr (g.map (zc ℚ)) (D.sK ℚ) (D.yK ℚ) (mmap (zc ℚ) D.M) :=
  D.pr (Nat.cast_ne_zero.2 D.n0)

theorem prR : Pr (g.map (zc ℝ)) (D.sK ℝ) (D.yK ℝ) (mmap (zc ℝ) D.M) :=
  D.pr (Nat.cast_ne_zero.2 D.n0)

theorem sK_qR : D.sK ℝ = vmap (Rat.castHom ℝ) (D.sK ℚ) := by
  rw [sK, sK, vmap_smul]; congr 1 <;> simp [vmap]

theorem symm : D.Mᵀ = D.M := mmapQ_inj (D.prQ.symm)

theorem pull {K : Type} [Field K] (hn : (D.n : K) ≠ 0) {h : GZ} (hh : Iso h) :
    Pr (g.map (zc K)) (D.sK K) (D.yK K * mmap (zc K) (mat h)) (mmap (zc K) (pb (mat h) D.M)) := by
  rw [mmap_pb]
  refine (D.pr hn).pull (by rw [det_mmap, Sg.det_mat, map_one]) ?_
  rw [← mmap_J (zc K), ← mmap_pb, hh]

theorem sq_of_zero (hd : (g.map (zc ℚ)).Dom) {h : GZ} (hh : Iso h)
    (h0 : pb (mat h) D.M 0 0 = 0) : (g.map (zc ℚ)).Sq (D.sK ℚ) := by
  have p := D.pull (K := ℚ) (Nat.cast_ne_zero.2 D.n0) hh
  have e1 : qf J (![1, 0, 0] : Vec3 ℚ) = 0 := by rw [qf_e0]; simp [J]
  have e2 : qf (mmap (zc ℚ) (pb (mat h) D.M)) ![1, 0, 0] = 0 := by rw [qf_e0]; simp [h0]
  rw [p.qf_J] at e1
  rw [← p.op, qf_pb'] at e2
  refine Cb.sq_of_common_zero hd p.nrm ?_ e1 e2
  intro e
  have := congrArg ((D.yK ℚ * mmap (zc ℚ) (mat h)).adjugate *ᵥ ·) e
  simp only [mulVec_mulVec, adj_mul' p.det, one_mulVec, mulVec_zero] at this
  simpa using congrFun this 0

end Dat

/-! ### Detection -/

section Local
variable {v : ℕ} [Fact v.Prime]

theorem hl_eq (l : ZMod v) : KernelCore.hl l = Gen.hl l := (div_eq_mul_inv _ _).symm

theorem generic_of {f : Cub} {l : Vec3 (ZMod v)} (hl : Gen.GenT l)
    (e : Gen.coefL l = ((f.a : ZMod v), (f.b : ZMod v), (f.c : ZMod v))) : Generic v f := by
  obtain ⟨i, hi⟩ := hl.sq
  obtain ⟨j, hj⟩ := hl.nsq
  refine ⟨l, hl.adm, by simpa only [hl_eq] using hl.inj, ?_,
    ⟨i, (quadraticChar_one_iff_isSquare (hl.adm i).1).1 hi⟩,
    ⟨j, quadraticChar_neg_one_iff_not_isSquare.1 hj⟩⟩
  simp only [Gen.coefL, Gen.coef, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  simp only [hl_eq, Cub.poly, Fin.prod_univ_three, ← e1, ← e2, ← e3, map_add, map_mul]
  ring

theorem cast_ne {n : ℕ} (h : ¬ v ∣ n) : (n : ZMod v) ≠ 0 :=
  fun e => h ((ZMod.natCast_eq_zero_iff _ _).1 e)

/-- A detecting residue of `D.M` exhibits a nonsquare. -/
theorem nonsq_of_det (h4 : v % 4 = 1) {f : Cub} (D : Dat (cbZ f)) (hn : ¬ v ∣ D.n)
    {g : GZ} (hg : Iso g) (hd : Det (mmap (zc (ZMod v)) (pb (mat g) D.M))) :
    Generic v f ∧ ∃ r, ((cbZ f).map (zc (ZMod v))).ev r = 0 ∧ ¬ IsSquare (Cb.val r (D.sK (ZMod v))) := by
  have p := D.pull (cast_ne hn) hg
  obtain ⟨l, hl, hc, r, u, hr, hu, hs⟩ := hd
  have e := cb_inj (f' := ((f.a : ZMod v), (f.b : ZMod v), (f.c : ZMod v))) (Gen.two_ne h4)
    fun z => by rw [← hc, p.chi_eq, cb_eq_cbOf]
  rw [e, ← cb_eq_cbOf] at hr hs
  obtain ⟨k, hk⟩ := p.cls hr hu
  rw [hk] at hs
  exact ⟨generic_of hl e, r, hr, fun h => hs (h.mul ⟨k, sq k⟩)⟩

end Local

namespace Fld
variable {f : Cub} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  (F : Fld f L) (G : Fld f L')

/-- The power basis `1, w, w²`. -/
def pbas : PowerBasis ℚ L := ⟨F.x, 3, F.bas, F.bas_apply⟩

theorem hom_aux : aeval G.x (minpoly ℚ F.pbas.gen) = 0 := by
  change aeval G.x (minpoly ℚ F.x) = 0
  rw [F.minpolyQ, aeval_polyQ]; exact G.rootL

/-- The map to another field cut out by `f`. -/
def hom : L →ₐ[ℚ] L' := F.pbas.lift G.x (F.hom_aux G)

theorem hom_evQ (x : Vec3 ℚ) : F.hom G (F.evQ x) = G.evQ x := by
  have : (F.hom G : L →+* L') F.x = G.x := PowerBasis.lift_gen F.pbas G.x (F.hom_aux G)
  exact (F.map_evQ (F.hom G : L →+* L') x).trans (by rw [this]; rfl)

theorem evQ_sK (D : Dat (cbZ f)) :
    (D.n : L') * G.evQ (D.sK ℚ) = ((aeval G.w (pol D.S) : 𝓞 L') : L') := by
  rw [coe_pol, Dat.sK, evQ_smul, ← mul_assoc]
  have : (D.n : L') ≠ 0 := Nat.cast_ne_zero.2 D.n0
  push_cast; rw [mul_inv_cancel₀ this, one_mul]

/-- Transport of a nonsquare unit to any field cut out by `f`. -/
theorem exists_nonsq {v : ℕ} [Fact v.Prime] (D : Dat (cbZ f)) (hn : ¬ v ∣ D.n)
    (hv : ¬ v ∣ idx G.w) (ε : (𝓞 L)ˣ) (hε : F.evQ (D.sK ℚ) = ε) {r : ZMod v}
    (hr : ((cbZ f).map (zc (ZMod v))).ev r = 0) (hs : ¬ IsSquare (Cb.val r (D.sK (ZMod v)))) :
    ∃ ε' : (𝓞 L')ˣ, NormOne ε' ∧ NonSqAt v ε' := by
  let φ := RingOfIntegers.mapRingHom (F.hom G : L →+* L')
  have e : ((Units.map φ.toMonoidHom ε : (𝓞 L')ˣ) : L') = G.evQ (D.sK ℚ) := by
    rw [← F.hom_evQ G, hε]; rfl
  refine ⟨Units.map φ.toMonoidHom ε, ?_, ?_⟩
  · change Algebra.norm ℚ ((Units.map φ.toMonoidHom ε : (𝓞 L')ˣ) : L') = 1
    rw [e, norm_evQ]; exact D.prQ.nrm
  · obtain ⟨ρ, hρ⟩ := G.exists_red hv r hr
    refine ⟨ρ, fun h => hs ?_⟩
    have e2 : aeval G.w (pol D.S) = (D.n : 𝓞 L') * (Units.map φ.toMonoidHom ε : (𝓞 L')ˣ) :=
      RingOfIntegers.ext (by rw [← G.evQ_sK, ← e]; simp)
    have e3 := hρ D.S
    rw [e2, map_mul, map_natCast] at e3
    rw [Dat.val_sK, ← e3, inv_mul_cancel_left₀ (cast_ne hn)]
    exact h

/-- The data attached to the fundamental unit. -/
theorem exists_fund {d : ℕ} (hd0 : d ≠ 0) (hd : SelfDual d F.w) (hcc : FU.IsCC L)
    {H l a b : ℝ} (hH : 1000 ≤ H) (R : Box.Roots H f.a f.b f.c l a b) :
    ∃ (ε : (𝓞 L)ˣ) (D : Dat (cbZ f)), D.n = idx F.w ∧ F.evQ (D.sK ℚ) = ε ∧ ¬ IsSquare (ε : L) ∧
      0 < Cb.val l (D.sK ℝ) := by
  obtain ⟨pl, hpl, ε, h1, -, hN, hsq, -⟩ := hcc.exists_fundUnit
  set σ := InfinitePlace.embedding_of_isReal hpl
  have hl : σ F.x = l := R.eq_of_real hH ((ev_real f _).symm.trans (F.map_root σ))
  have hpos : 0 < Cb.val l (vmap (Rat.castHom ℝ) (F.coQ ε)) := by
    rw [← hl, ← F.map_evQ, evQ_coQ]; exact one_pos.trans h1
  obtain ⟨D, hn, -, hD⟩ := F.exists_dat hd0 hd ε hN ⟨_, qf_roots_neg hH R hpos⟩
  exact ⟨ε, D, hn, by rw [hD, evQ_coQ], hsq, by rwa [D.sK_qR, hD]⟩

end Fld

/-- The witness attached to an undetected cubic. -/
theorem nonempty_wit {f : Cub} {L : Type} [Field L] [NumberField L] (F : Fld f L)
    {d : ℕ} (hd0 : d ≠ 0) (hd : SelfDual d F.w) (hcc : FU.IsCC L)
    {H : ℝ} (hH : 1000 ≤ H) (hbox : Box.InBox H f.a f.b f.c) {Q : Finset ℕ}
    (hQ : ∀ v ∈ Q, v.Prime) [∀ v : Q, NeZero (v : ℕ)] (h4 : ∀ v ∈ Q, v % 4 = 1)
    (hidx : ∀ v ∈ Q, ∀ (L : Type) [Field L] [NumberField L] (w : 𝓞 L), IsField L f w →
      ¬ v ∣ idx w)
    (hdet : ∀ v ∈ Q, ¬ Detects v f) :
    Nonempty (Wit H (badSet Q hQ) (tri f)) := by
  obtain ⟨l, a, b, R⟩ := (hbox.bds hH).exists_roots
  obtain ⟨ε, D, hDn, hε, hsq, hpos⟩ := F.exists_fund hd0 hd hcc hH R
  refine ⟨⟨D.M, l, a, b, D.symm, fun z => (D.prR.chi_eq z).trans (ev_roots R z),
    fun z => (ev_real f z).symm.trans (ev_roots R z), R.w1, R.w2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · linarith [R.a1, R.w2]
  · linarith [R.a2, R.w1]
  · linarith [R.b1]
  · linarith [R.b2]
  · exact ⟨_, D.prR.eig_of_comp (Cb.comp_cof (ev_roots_zero R)),
      (D.prR.qf_adj _).trans_lt (qf_roots_neg hH R hpos)⟩
  · intro g hg h0
    exact hsq (hε ▸ (F.sq_iff _).1 (D.sq_of_zero F.dom hg h0))
  · intro g hg
    refine mem_badSet Q hQ fun ⟨v, hv⟩ => ?_
    have := Fact.mk (hQ v hv)
    refine mem_badAt fun hD => hdet v hv ?_
    change Det (sym (co (mmap (zc (ZMod v)) (pb (mat g) D.M)))) at hD
    rw [Cnt.sym_co (M := mmap (zc (ZMod v)) (pb (mat g) D.M))
      (congrArg (mmap (zc (ZMod v))) (Sg.pb_tr D.symm _))] at hD
    have hn : ¬ v ∣ D.n := hDn ▸ hidx v hv L F.w F.fld
    obtain ⟨hgen, r, hr, hs⟩ := nonsq_of_det (h4 v hv) D hn hg hD
    exact ⟨hgen, fun L' _ _ w' hw' =>
      F.exists_nonsq ⟨w', F.irr, hw'⟩ D hn (hidx v hv L' w' hw') ε hε hr hs⟩

end

end CountCover.En
end
