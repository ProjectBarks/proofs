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
public import DegreeSixKernel.LayerExclusion.L.Der
public import DegreeSixKernel.LayerExclusion.L.Frame
public import DegreeSixKernel.LayerExclusion.L.Max
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Sites at test primes, coordinates and canonical lifts. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

variable {Z : Setup} {v : Place}

/-! ## Local lemmas -/

theorem bb_add (m n : ℕ) : bb v (m + n) = bb v m * bb v n := by
  refine sl_ext ((isDiag_bb _).trans (Eq.trans ?_ (isDiag_mul (isDiag_bb m) (isDiag_bb n)).symm))
  congr 1; funext i
  rcases i with i | i <;> simp only [bbd, ztd, Pi.mul_apply, Sum.elim_inl, Sum.elim_inr, pp_add] <;>
    ring

theorem bb_two_mul (n : ℕ) : bb v (2 * n) = bb v n * bb v n := by rw [two_mul, bb_add]

theorem Dp2.symm {n : ℕ} {x y : Vc v} (h : Dp2 n (x - y)) : Dp2 n (y - x) := fun i => (h i).symm

theorem Dp2.mono {m n : ℕ} {x : Vc v} (h : m ≤ n) (hx : Dp2 n x) : Dp2 m x := fun i => (hx i).mono h

theorem Dp2.half {n : ℕ} (h2 : ¬ v.prime ∣ 2) {x : Vc v} (hx : Dp2 n x) :
    Dp2 n ((1 / 2 : ℚ) • x) := fun i => by
  have := (hx i).mul_left (inv_natCast_mem_Ov h2)
  have e : (1 / 2 : ℚ) • x i = ((2 : ℕ) : Kv v)⁻¹ * x i := by
    have : (1 / 2 : ℚ) • x i + (1 / 2 : ℚ) • x i = x i := by rw [← add_smul]; norm_num
    push_cast
    linear_combination this / 2
  rwa [Pi.smul_apply, e]

theorem Red.dp0 {n : ℕ} {y : Vc v} {x : Xi v n} (h : Red y x) : Dp2 0 y :=
  fun i => Dp.zero_iff.2 (h i).1

theorem liftX_dp {n : ℕ} (x : Xi v n) : Dp2 0 (liftX x) := (red_liftX' x).dp0

theorem Tor.rr_eq_one {n : ℕ} {t : Tor v} (h : Tor.emb v t ∈ Cg v n) : Tor.rr n t = 1 := by
  rw [Tor.rr_apply]; funext a p b
  simp [Tor.rat, (t.emb_mem_iff n).1 h]

theorem Tor.dp_sc {n : ℕ} {t : Tor v} (h : Tor.rr n t = 1) (x : Xi v n) :
    Dp2 n (sc (rt t.ent) (liftX x) - liftX x) := by
  have := (red_liftX' x).tor t
  rw [h, one_mul] at this
  exact this.dp (red_liftX' x)

/-- The unipotent radical as a homomorphism. -/
def unH : Multiplicative (Vc v) →* G6 v :=
  MonoidHom.mk' (fun x => un x.toAdd) fun x y => un_add _ _

/-! ## Coordinates on `G(𝔸_f)` -/

namespace Frame
variable {M : MatModel Z v} (F : Frame M) (W : Ctx Z)

/-- `SL₆(ℚ_v) → G(𝔸_f)`. -/
def inc : G6 v →* W.X.A := (W.X.incl v).comp F.e.symm.toMonoidHom

/-- `G(𝔸_f) → SL₆(ℚ_v)`. -/
def cmp : W.X.A →* G6 v := F.e.toMonoidHom.comp (W.X.comp v)

variable {W}

@[simp] theorem cmp_inc (g : G6 v) : F.cmp W (F.inc W g) = g := by
  change F.e (W.X.comp v (W.X.incl v _)) = g
  rw [W.X.comp_incl]; exact F.e.apply_symm_apply g

@[simp] theorem out_inc (g : G6 v) : W.out v (F.inc W g) = 1 := W.out_incl _ _

@[simp] theorem cmp_out (x : W.X.A) : F.cmp W (W.out v x) = 1 := by
  change F.e (W.X.comp v _) = 1; rw [W.comp_out, map_one]

theorem cmp_of_Uo {m : Lev} {c : W.X.A} (hc : c ∈ W.Uo v m) : F.cmp W c = 1 := by
  change F.e _ = 1; rw [(W.mem_Uo.1 hc).2, map_one]

theorem inc_cmp_mul_out (x : W.X.A) : F.inc W (F.cmp W x) * W.out v x = x := by
  change W.X.incl v (F.e.symm (F.e _)) * _ = x
  rw [MulEquiv.symm_apply_apply]; exact W.incl_mul_out _ _

theorem ext' {x y : W.X.A} (h1 : F.cmp W x = F.cmp W y) (h2 : W.out v x = W.out v y) : x = y := by
  rw [← F.inc_cmp_mul_out x, ← F.inc_cmp_mul_out y, h1, h2]

theorem inc_e (g : Z.Gv v) : F.inc W (F.e g) = W.X.incl v g := by
  change W.X.incl v (F.e.symm (F.e g)) = _; rw [MulEquiv.symm_apply_apply]

theorem inc_mem {g : G6 v} : F.inc W g ∈ W.K1 ↔ g ∈ Cg v 0 := W.incl_mem_K1.trans F.symm_mem

theorem inc_mem_K {n : Lev} (hn : ¬ v.prime ∣ n.1) {g : G6 v} : F.inc W g ∈ W.K n ↔ g ∈ Cg v 0 :=
  W.incl_mem_K.trans ((inKn_of_not_dvd hn).trans F.symm_mem)

theorem cmp_mem {x : W.X.A} (hx : x ∈ W.K1) : F.cmp W x ∈ Cg v 0 := F.mem_Cg.2 (W.mem_K1.1 hx _)

theorem cmp_gam (g : Z.Gamma) : F.cmp W (W.X.θ (W.gam g)) = F.e (Z.toLoc v g) := by
  change F.e _ = _; rw [W.comp_gam]

theorem cmp_cA (x : W.X.A) : F.cmp W (W.cA x) = F.e (Inv.cV W.I v (F.e.symm (F.cmp W x))) := by
  change F.e _ = F.e (Inv.cV W.I v (F.e.symm (F.e _)))
  rw [W.comp_cA, MulEquiv.symm_apply_apply]

theorem cA_inc (g : G6 v) : W.cA (F.inc W g) = F.inc W (F.e (Inv.cV W.I v (F.e.symm g))) := by
  rw [inc_e]; exact W.cA_incl _ _

theorem conj_inc (x : W.X.A) (g : G6 v) :
    x * F.inc W g * x⁻¹ = F.inc W (F.cmp W x * g * (F.cmp W x)⁻¹) :=
  F.ext' (by simp) (by simp)

theorem commute_inc (g : G6 v) (x : W.X.A) : Commute (F.inc W g) (W.out v x) := W.commute_out _ _ _

theorem commute_lift (g : G6 v) {a b : W.Ec} (ha : W.π a = F.inc W g)
    (hb : W.X.comp v (W.π b) = 1) : Commute a b := W.commute_out' (not_an_of_model M) ha hb

/-! ### Canonical lifts -/

variable (W)

/-- The unipotent radical in `G(𝔸_f)`. -/
def unA : Multiplicative (Vc v) →* W.X.A := (F.inc W).comp unH

/-- The canonical lift of `un x`. -/
def uL (x : Vc v) : W.Ec := W.cen2.canL (F.unA W) (.ofAdd x)

/-- The canonical lift of `bb^(2n)`. -/
def bL (n : ℕ) : W.Ec := W.cen2.sqL (F.inc W (bb v n))

/-- The canonical lift of `un x bb^(2n)`. -/
def rL (n : ℕ) (x : Vc v) : W.Ec := F.uL W x * F.bL W n

variable {W}

@[simp] theorem π_uL (x : Vc v) : W.π (F.uL W x) = F.inc W (un x) := W.cen2.π_canL _ x

@[simp] theorem π_bL (n : ℕ) : W.π (F.bL W n) = F.inc W (bb v (2 * n)) := by
  rw [bL, W.cen2.π_sqL, bb_two_mul, map_mul]

@[simp] theorem π_rL (n : ℕ) (x : Vc v) :
    W.π (F.rL W n x) = F.inc W (un x * bb v (2 * n)) := by rw [rL, map_mul, map_mul, π_uL, π_bL]

theorem uL_add (x y : Vc v) : F.uL W (x + y) = F.uL W x * F.uL W y := map_mul _ _ _

theorem uL_zero : F.uL W 0 = 1 := map_one _

theorem uL_neg (x : Vc v) : F.uL W (-x) = (F.uL W x)⁻¹ := map_inv _ _

theorem uL_sub (x y : Vc v) : F.uL W (x - y) = F.uL W x * (F.uL W y)⁻¹ := by
  rw [sub_eq_add_neg, uL_add, uL_neg]

theorem uL_nsmul (k : ℕ) (x : Vc v) : F.uL W (k • x) = F.uL W x ^ k :=
  by
  induction k with
  | zero => rw [zero_smul, pow_zero, uL_zero]
  | succ k ih => rw [succ_nsmul, uL_add, ih, pow_succ]

theorem uL_eq (x : Vc v) : F.uL W x = W.cen2.sqL (F.inc W (un ((1 / 2 : ℚ) • x))) := rfl

theorem uL_eq_sg (h2 : ¬ v.prime ∣ 2) (hn : ¬ v.prime ∣ W.spl.n.1) {x : Vc v} (hx : Dp2 0 x) :
    F.uL W x = W.spl.sg (F.inc W (un x)) :=
  W.spl.canL_eq_sg (F.unA W) ((F.inc_mem_K hn).2 (un_mem_Cg.2 (hx.half h2)))

/-- Conjugation of canonical lifts. -/
theorem conj_uL {b : W.Ec} {x y : Vc v}
    (h : W.π b * F.inc W (un ((1 / 2 : ℚ) • x)) =
      F.inc W (un ((1 / 2 : ℚ) • y)) * W.π b) : b * F.uL W x = F.uL W y * b := by
  rw [← mul_inv_eq_iff_eq_mul, uL_eq, uL_eq, W.cen2.conj_sqL, h, mul_inv_cancel_right]

theorem conj_bL {b : W.Ec} {n : ℕ} (h : Commute (W.π b) (F.inc W (bb v n))) :
    b * F.bL W n = F.bL W n * b := (W.cen2.commute_sqL h.symm).symm.eq

theorem conj_uL_tor {b : W.Ec} {t : Tor v} (hb : F.cmp W (W.π b) = Tor.emb v t) (x : Vc v) :
    b * F.uL W x = F.uL W (sc (rt t.ent) x) * b := by
  refine F.conj_uL (F.ext' ?_ (by simp))
  rw [map_mul, map_mul, hb, cmp_inc, cmp_inc, t.emb_mul_un]
  congr 2; funext i
  simp only [sc, Pi.smul_apply, mul_smul_comm]

theorem conj_rL_tor {b : W.Ec} {t : Tor v} (hb : F.cmp W (W.π b) = Tor.emb v t) (n : ℕ)
    (x : Vc v) : b * F.rL W n x = F.rL W n (sc (rt t.ent) x) * b := by
  rw [rL, rL, ← mul_assoc, F.conj_uL_tor hb, mul_assoc, mul_assoc, F.conj_bL]
  exact F.ext' (by rw [map_mul, map_mul, hb, cmp_inc, (t.commute_bb n).eq]) (by simp)

theorem bL_mul_uL (n : ℕ) (x : Vc v) : F.bL W n * F.uL W x = F.uL W (pp v (3 * (2 * n)) • x) * F.bL W n :=
  F.conj_uL (by rw [π_bL, ← map_mul, ← map_mul, bb_mul_un, smul_comm])

theorem rL_inv_mul (n : ℕ) (x y : Vc v) :
    (F.rL W n x)⁻¹ * F.rL W n y = F.uL W ((pp v (3 * (2 * n)))⁻¹ • (y - x)) := by
  rw [inv_mul_eq_iff_eq_mul, rL, rL, mul_assoc, bL_mul_uL, smul_smul, mul_inv_cancel₀ (pp_ne _),
    one_smul, ← mul_assoc, ← uL_add, add_sub_cancel]

theorem conj_rL_tor' {b : W.Ec} {t : Tor v} (hb : F.cmp W (W.π b) = Tor.emb v t) (n : ℕ)
    (x : Vc v) : (F.rL W n x)⁻¹ * b * F.rL W n x =
      F.uL W ((pp v (3 * (2 * n)))⁻¹ • (sc (rt t.ent) x - x)) * b := by
  rw [mul_assoc, F.conj_rL_tor hb, ← mul_assoc, rL_inv_mul]

end Frame

namespace GPair
variable {W : Ctx Z} {M : MatModel Z v} {t ε : Z.Gamma} (G : GPair (M := M) W.I t ε)

theorem cmp_t : G.F.cmp W (W.X.θ (W.gam t)) = Tor.emb v G.τ := (G.F.cmp_gam t).trans G.ht
theorem cmp_ε : G.F.cmp W (W.X.θ (W.gam ε)) = Tor.emb v G.σ := (G.F.cmp_gam ε).trans G.hε
theorem cmp_cA (x : W.X.A) : G.F.cmp W (W.cA x) = G.c (G.F.cmp W x) := G.F.cmp_cA x
theorem cA_inc (g : G6 v) : W.cA (G.F.inc W g) = G.F.inc W (G.c g) := G.F.cA_inc g

theorem cEc_uL (x : Vc v) : W.cEc (G.F.uL W x) = G.F.uL W (swV G.κ x) := by
  rw [Frame.uL_eq, Frame.uL_eq, W.cen2.map_sqL W.cEc W.cA W.π_cEc, G.cA_inc, G.c_un]
  congr 3; funext i
  simp only [swV, Pi.smul_apply, mul_smul_comm]

theorem cEc_bL (n : ℕ) : W.cEc (G.F.bL W n) = G.F.bL W n := by
  rw [Frame.bL, W.cen2.map_sqL W.cEc W.cA W.π_cEc, G.cA_inc, G.c_bb]

theorem cEc_rL (n : ℕ) (x : Vc v) : W.cEc (G.F.rL W n x) = G.F.rL W n (swV G.κ x) := by
  rw [Frame.rL, map_mul, cEc_uL, cEc_bL]; rfl

end GPair

theorem out_out {W : Ctx Z} (x : W.X.A) : W.out v (W.out v x) = W.out v x := W.out_of_eq_one (W.comp_out _ _)

/-! ## Sites -/

/-- An allowed test prime for the datum with level `W.spl.deep m`. -/
structure Site (W : Ctx Z) (m : Lev) where
  v : Place
  M : MatModel Z v
  tp : TestPrime v.prime
  nd : ¬ v.prime ∣ (W.spl.deep m).1
  hr : ¬ (v.prime : ℤ) ∣ W.I.r
  ram : ¬ Z.Ram v

/-- The datum for a layer. -/
def Ctx.datum (W : Ctx Z) {N : Subgroup W.X.E} (hN : W.X.IsLayer N) (hc : ¬ W.X.Central N)
    (m : Lev) (excl : Finset ℕ) : Datum :=
  ⟨(W.spl.deep m).1, (W.spl.deep m).2, excl, W.X.moving N, W.dens W.X N hN hc⟩

/-- The site at an allowed place. -/
def Ctx.site (W : Ctx Z) {N : Subgroup W.X.E} (hN : W.X.IsLayer N) (hc : ¬ W.X.Central N)
    (m : Lev) (excl : Finset ℕ) (hv : (W.datum hN hc m excl).Allowed W.I v) : Site W m :=
  ⟨v, (W.hO.model v hv.2.2.2.2.2).some, hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩

namespace Ctx
variable (W : Ctx Z)

/-- `Γ → Ec`. -/
def gc : Z.Gamma →* W.Ec := W.qc.comp (W.X.ι.comp (Subgroup.subtype _))

theorem π_gc (g : Z.Gamma) : W.π (W.gc g) = W.X.θ (W.gam g) := rfl

/-- `Γ → Ec ⋊ ⟨c⟩`. -/
def gT : Z.Gamma →* W.TB := Tw.inl.comp W.gc

/-- `Γ → Ghat ⋊ ⟨c⟩`. -/
def gE : Z.Gamma →* W.TE := Tw.inl.comp (W.X.ι.comp (Subgroup.subtype _))

theorem θT_gE (g : Z.Gamma) : W.θT (W.gE g) = W.gT g := rfl

theorem cEc_gc {g : Z.Gamma} (h : Commute (Z.elt g) W.I.s) : W.cEc (W.gc g) = W.gc g := by
  change W.qc (W.cE (W.X.ι g)) = W.qc (W.X.ι g)
  rw [cE_ι, Inv.cG_of_commute W.I h]

theorem commute_gc_cc {g : Z.Gamma} (h : Commute (Z.elt g) W.I.s) : Commute (W.gT g) Tw.cc := by
  change Tw.inl (W.gc g) * Tw.cc = Tw.cc * Tw.inl (W.gc g)
  rw [cc_mul_inl]; exact congrArg (Tw.inl · * _) (W.cEc_gc h).symm

theorem tw_gc {g t : Z.Gamma} (h : Z.elt t = W.I.tOf g) : W.gc g * (W.cEc (W.gc g))⁻¹ = W.gc t := by
  have : (t : Z.G) = g * (Inv.cG W.I g)⁻¹ :=
    Subtype.ext (Units.ext (h.trans (Inv.val_t W.I g).symm))
  change W.qc (W.X.ι g) * (W.qc (W.cE (W.X.ι g)))⁻¹ = W.qc (W.X.ι t)
  rw [this, cE_ι]; simp

/-- **Lemma 3** on a double coset. -/
theorem gc_eq_sg {m : Lev} {g g₀ x y t : Z.Gamma} (hx : Commute (Z.elt x) W.I.s)
    (hy : Commute (Z.elt y) W.I.s) (hg : x * g₀ * y = g)
    (h₀ : Z.InNO (W.spl.deep m).1 (Z.elt g₀ - 1)) (ht : Z.elt t = W.I.tOf g) :
    W.gc t = W.spl.sg (W.X.θ (W.gam t)) := by
  rw [← π_gc, ← W.tw_gc ht, ← hg, map_mul, map_mul]
  obtain ⟨h1, h2⟩ := W.spl.mem_of_deep (x := W.π (W.gc g₀)) (W.gam_mem_K.2 h₀)
  have e : ∀ a b c : W.Ec, W.cEc a = a → W.cEc c = c →
      a * b * c * (W.cEc (a * b * c))⁻¹ = a * (b * (W.cEc b)⁻¹) * a⁻¹ := fun a b c ha hc => by
    rw [map_mul, map_mul, ha, hc]; group
  rw [e _ _ _ (W.cEc_gc hx) (W.cEc_gc hy), W.spl.tw_eq_sg (W.spl.le_n m h1),
    W.spl.conj_sg (b := W.gc x) (W.gam x).2 (W.spl.le_n m h2)]
  simp

end Ctx

/-- An unpacked good element. -/
structure Gd {W : Ctx Z} {m : Lev} (S : Site W m) (g : Z.Gamma) where
  t : Z.Gamma
  ε : Z.Gamma
  G : GPair (M := S.M) W.I t ε
  ht : Z.elt t = W.I.tOf g
  sg : W.gc t = W.spl.sg (W.X.θ (W.gam t))
  mem : W.X.θ (W.gam t) ∈ W.K (W.spl.n.mul m)
  comm : Commute ε t
  fix : Commute (Z.elt ε) W.I.s

namespace Site
variable {W : Ctx Z} {m : Lev} (S : Site W m)

theorem nd' : ¬ S.v.prime ∣ (W.spl.n.mul m).1 := fun h => S.nd (h.mul_left _)
theorem ndn : ¬ S.v.prime ∣ W.spl.n.1 := fun h => S.nd' (h.mul_right _)
theorem ndm : ¬ S.v.prime ∣ m.1 := fun h => S.nd' (h.mul_left _)
theorem big : 30 ≤ S.v.prime := by have := S.tp.2.1; omega
theorem two : ¬ S.v.prime ∣ 2 := fun h => by
  have := S.tp.2.1; have := Nat.le_of_dvd (by norm_num) h; omega
theorem an : ¬ Z.An S.v := not_an_of_model S.M

/-- The base frame. -/
def F : Frame S.M := Frame.base S.M

/-- The good elements. -/
def good : Set Z.Gamma := W.I.Good (W.spl.deep m).1 S.v

/-- Unpacking `Good`; the only place that depends on its definition. -/
theorem exists_gd {g : Z.Gamma} (hg : g ∈ S.good) : Nonempty (Gd S g) := by
  obtain ⟨t, ε, ht, ⟨g₀, ⟨x, y, hx, hy, hxy⟩, hg0⟩, ht0, hc, hf, hM⟩ := hg
  obtain ⟨σ, k, l, e, H⟩ := hM S.M
  obtain ⟨G⟩ := exists_gpair W S.M S.tp.2.2 S.hr H
  exact ⟨⟨t, ε, G, ht,
    W.gc_eq_sg hx hy hxy hg0 ht,
    (W.spl.mem_of_deep (W.gam_mem_K.2 ht0)).1, hc, hf⟩⟩

/-- `K_v(k) · (K(n m) outside v)`. -/
def Vk (k : ℕ) : Subgroup W.X.A := (Cg S.v k).comap (S.F.cmp W) ⊓ (W.K (W.spl.n.mul m)).comap (W.out S.v)

theorem mem_Vk {k : ℕ} {x : W.X.A} :
    x ∈ S.Vk k ↔ S.F.cmp W x ∈ Cg S.v k ∧ W.out S.v x ∈ W.K (W.spl.n.mul m) := Iff.rfl

theorem mem_Vk' (F : Frame S.M) {k : ℕ} {x : W.X.A} :
    x ∈ S.Vk k ↔ F.cmp W x ∈ Cg S.v k ∧ W.out S.v x ∈ W.K (W.spl.n.mul m) :=
  and_congr_left' (S.F.mem_Cg.trans F.mem_Cg.symm)

theorem Vk_le {k : ℕ} : S.Vk k ≤ W.K (W.spl.n.mul m) := fun x hx => by
  rw [← S.F.inc_cmp_mul_out x]
  exact mul_mem ((S.F.inc_mem_K S.nd').2 (Cg_anti (Nat.zero_le _) hx.1)) hx.2

theorem conj_mem_Vk {k : ℕ} {a h : W.X.A} (ha : a ∈ W.K1) (hh : h ∈ S.Vk k) :
    a * h * a⁻¹ ∈ S.Vk k := by
  rw [mem_Vk, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  exact ⟨conj_mem_Cg (S.F.cmp_mem ha) hh.1, W.conj_mem_K (W.out_mem_K ha _) hh.2⟩

theorem conj_mem_Vk' {k : ℕ} {a h : W.X.A} (ha : a ∈ W.K1) (hh : h ∈ S.Vk k) :
    a⁻¹ * h * a ∈ S.Vk k := by simpa using S.conj_mem_Vk (inv_mem ha) hh

end Site

namespace Gd
variable {W : Ctx Z} {m : Lev} {S : Site W m} {g : Z.Gamma} (D : Gd S g)

theorem tw : W.gc g * (W.cEc (W.gc g))⁻¹ = W.gc D.t := W.tw_gc D.ht

theorem cm_eq : cm (W.gT g) Tw.cc = W.gT D.t := by
  change cm (Tw.inl (W.gc g)) Tw.cc = Tw.inl (W.gc D.t)
  rw [Tw.cm_cc]; exact congrArg _ D.tw

theorem cm_eqE : cm (W.gE g) Tw.cc = W.gE D.t := by
  have : (D.t : Z.G) = g * (Inv.cG W.I g)⁻¹ :=
    Subtype.ext (Units.ext (D.ht.trans (Inv.val_t W.I g).symm))
  change cm (Tw.inl (W.X.ι g)) Tw.cc = Tw.inl (W.X.ι D.t)
  have h2 : W.X.ι D.t = W.X.ι g * (W.cE (W.X.ι g))⁻¹ := by
    rw [this, W.cE_ι, map_mul, map_inv]
  rw [Tw.cm_cc, h2]; rfl

theorem commE : Commute (W.gE D.t) (W.gE D.ε) := (D.comm.symm.map W.gE)

theorem commT : Commute (W.gT D.t) (W.gT D.ε) := (D.comm.symm.map W.gT)

theorem out_mem : W.out S.v (W.X.θ (W.gam D.t)) ∈ W.Uo S.v (W.spl.n.mul m) := W.out_mem_Uo D.mem

theorem out_mem' : W.out S.v (W.X.θ (W.gam D.ε)) ∈ W.Uo S.v lev1 := W.out_mem_Uo (W.gam D.ε).2

/-- The family at scale `n`, with exponent `2n`. -/
theorem family {n : ℕ} (hn : 1 ≤ n) (x : Xi S.v (3 * (2 * n))) :
    ∃ (d : Fin 3 → RU S.v (3 * (2 * n))) (T : Finset (Xi S.v (3 * (2 * n)))),
      S.v.prime ^ (3 * n) ≤ 16 * T.card ∧
      IsQuadFamily (Tor.rr _ D.G.τ) (Tor.rr _ D.G.σ) (swp (kapR _ D.G.κ)) T ∧
      (∀ y ∈ T, ∃ z : RU S.v (3 * (2 * n)),
        LayerExclusion.Mod.redv S.v.prime (show 1 ≤ 3 * (2 * n) by omega) (z : ZMod (S.v.prime ^ (3 * (2 * n)))) = 1 ∧
        y = scl (z ^ 3) * (tor d * x)) ∧
      ∀ k : ℕ, Tor.rr (3 * (2 * n)) D.G.τ ^ k = 1 → Tor.emb S.v (D.G.τ ^ k) ∈ Cg S.v (3 * (2 * n)) := by
  obtain ⟨d, T, h1, h⟩ := D.G.family S.big (n := 3 * (2 * n)) (by omega) x
  exact ⟨d, T, (Nat.pow_le_pow_right (prime_prime _).pos (by omega)).trans h1, h⟩

end Gd

end

end LayerExclusion.L
end
