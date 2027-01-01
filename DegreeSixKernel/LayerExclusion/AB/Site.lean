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
public import DegreeSixKernel.LayerExclusion.AB.Adel
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The abelian window at one site. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.AB

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open LayerExclusion.L Module

/-! ## Generic steps -/

section Gen
variable {X : Ext} {l : ℕ} [Fact l.Prime] [TopologicalSpace X.A] {p : ℕ}

theorem orbit_le_extSub {K B : Subgroup X.A} {b : X.A} {y : W X l} (hy : y ∈ extSub l B)
    (hb : ∀ a ∈ B, Commute b a) (hK : ∀ k ∈ K, ∀ a ∈ B, k⁻¹ * a * k ∈ B) :
    orbitSpan (repA X l) K (repA X l b y) ≤ extSub l B :=
  orbitSpan_le fun k hk => repA_mem_extSub (hK k hk) (repA_mem_extSub_of_commute hb hy)

theorem card_le_pow_sq {a d c : ℕ} (h : a ≤ l ^ d) (hd : d ≤ 2 * c) : a ≤ (l ^ 2) ^ c := by
  rw [← pow_mul]; exact h.trans (Nat.pow_le_pow_right (Fact.out : l.Prime).pos hd)

theorem Spl.le_qRank (Sp : Spl X p) {Y : Submodule (ZMod l) (W X l)} {t t' s s' c : X.A} {k : ℕ}
    (ht : t = t') (hs : s = s')
    (h : k ≤ finrank (ZMod l) ((aug (repA X l) Sp.H Y ⊓ fixedBy (repA X l t')).map
      ((repA X l c - 1) * (repA X l s' - 1) : End (ZMod l) (W X l)))) :
    k ≤ Sp.qRank Y t s c := by
  subst ht hs; exact h

/-- The quotient attached to the orbit of a translated character. -/
theorem Spl.orbit_quot (Sp : Spl X p) {Δ : Subgroup X.E} (hΔ : Δ = Sp.D) (hp : p.Prime)
    (hpl : (p : ZMod l) ≠ 0) {y : W X l} {b : X.A} (hy : y ∈ extSub l Sp.Vout)
    (hb : ∀ a ∈ Sp.Vout, Commute b a) (hK : ∀ k ∈ Sp.K, ∀ a ∈ Sp.Vout, k⁻¹ * a * k ∈ Sp.Vout)
    (hV : ∀ a ∈ Sp.V, b⁻¹ * a * b ∈ stab (repA X l) y) {ι : Type*} (T : Finset ι) (r : ι → X.A)
    {c : ℕ} (hT : T.card ≤ 2 * c) (hcov : ∀ k ∈ Sp.K, ∃ t ∈ T, (r t)⁻¹ * k ∈ Sp.V) :
    FiniteDimensional (ZMod l) (orbitSpan (repA X l) Sp.K (repA X l b y)) ∧
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : Δ →* Q) (B : Subgroup Q) (_ : B.Normal)
      (O : Subgroup X.E), IsOpen (O : Set X.E) ∧ (∀ e : Δ, (e : X.E) ∈ O → f e = 1) ∧
      (∀ e : Δ, X.θ e ∈ Sp.V → f e ∈ B) ∧ (∀ q ∈ B, ∃ e : Δ, X.θ e ∈ Sp.V ∧ f e = q) ∧
      Nat.card B ≤ (l ^ 2) ^ c ∧
      ∀ (x y' c : Δ) (t : X.A) (k : ℕ), X.θ (cm x c : Δ) = t → c⁻¹ = c → Commute t (X.θ y') →
        k ≤ Sp.qRank (orbitSpan (repA X l) Sp.K (repA X l b y)) t (X.θ y') (X.θ c) →
        (Nat.card (commSet (QuotientGroup.mk' B) (f c) (QuotientGroup.mk' B (f x))
          (QuotientGroup.mk' B (f y'))) : ℝ) ≤ (1 / l : ℝ) ^ k * Nat.card B := by
  have hfix : ∀ a ∈ Sp.V, repA X l a (repA X l b y) = repA X l b y := fun a ha =>
    rep_swap_fix (by group) (hV a ha)
  obtain ⟨hfin, hcard⟩ := finite_orbit (K := Sp.K) T r hfix hcov
  obtain ⟨Q, i1, i2, f, B, i3, O, h1, h2, h3, h4, h5, h6⟩ := Sp.exists_quot hΔ hp hpl
    (Y := orbitSpan (repA X l) Sp.K (repA X l b y)) (fun _ hk _ hz => orbitSpan_stable hk hz)
    (fun _ hz => orbit_le_extSub hy hb hK hz) fun _ hz a ha =>
      fix_orbit (V' := Sp.V) (fun k hk => Sp.norm_V.inv hk ha) hV hz
  exact ⟨hfin, Q, i1, i2, f, B, i3, O, h1, h2, h3, h4, card_le_pow_sq h5 (hcard.trans hT), h6⟩

end Gen

section Gen2
variable {G : Type} [Group G] [Inv2 G]

theorem inl_conj_mem {S : Subgroup (Tw G)} {a b : G} (h : a⁻¹ * b * a ∈ S.comap Tw.inl) :
    (Tw.inl a)⁻¹ * Tw.inl b * Tw.inl a ∈ S := h

theorem inl_map_mul {a b c : G} (h : a * b = c * a) :
    (Tw.inl a : Tw G) * Tw.inl b = Tw.inl c * Tw.inl a := congrArg Tw.inl h

theorem inl_map_conj {a b c : G} (h : a * b * a⁻¹ = c) :
    (Tw.inl a : Tw G) * Tw.inl b * (Tw.inl a)⁻¹ = Tw.inl c := congrArg Tw.inl h

theorem inl_map_eq {a b c : G} (h : a = b * c) : (Tw.inl a : Tw G) = Tw.inl b * Tw.inl c :=
  congrArg Tw.inl h

theorem inl_mul_cc' {a b : G} (h : Inv2.c a = b) :
    (Tw.inl a : Tw G) * Tw.cc = Tw.cc * Tw.inl b := h ▸ inl_mul_cc a

theorem cc_mem_sub {K : Subgroup G} {hK : ∀ g ∈ K, Inv2.c g ∈ K} :
    (Tw.cc : Tw G) ∈ Tw.sub K hK := one_mem K

theorem inl_mem_sub' {K : Subgroup G} {hK : ∀ g ∈ K, Inv2.c g ∈ K} {g : G} (h : g ∈ K) :
    Tw.inl g ∈ Tw.sub K hK := h

theorem card_cover {ι : Type*} (T : Finset ι) :
    ((Finset.univ : Finset Bool) ×ˢ T).card ≤ 2 * T.card := by simp

end Gen2

variable {v : Place}

/-- An involution preserving the unipotent radical, the cocharacter and `K_v` preserves the
Levi subgroup. -/
theorem map_mem_LeviG (c : G6 v →* G6 v) (hcc : ∀ g, c (c g) = g)
    (hu : ∀ x, ∃ y, c (un x) = un y) (hb : ∀ e, c (bb v e) = bb v e)
    (hK : ∀ g ∈ Cg v 0, c g ∈ Cg v 0) {g : G6 v} (hg : g ∈ LeviG v) : c g ∈ LeviG v := by
  have hn : ∀ g, NormU g → NormU (c g) := fun g h x => by
    obtain ⟨x', hx'⟩ := hu x
    obtain ⟨y, hy⟩ := h x'
    obtain ⟨y', hy'⟩ := hu y
    exact ⟨y', by rw [← hy', ← map_mul, ← hy, map_mul, ← hx', hcc]⟩
  refine ⟨hK g hg.1, fun e => ?_, hn g hg.2.2.1, by rw [← map_inv]; exact hn _ hg.2.2.2⟩
  rw [← hb e]; exact (hg.2.1 e).map c

theorem ceil16 {a b : ℕ} (h : a ≤ 16 * b) : (a + 15) / 16 ≤ b := by omega
theorem le_ceil16 (a : ℕ) : a ≤ 16 * ((a + 15) / 16) := by omega

/-! ## At a site -/

variable {Z : Setup}

/-- The space of characters. -/
abbrev Ch (Cx : Ctx Z) (l : ℕ) : Type := W (extOf Cx) l

/-- The action on characters. -/
abbrev ρA (Cx : Ctx Z) (l : ℕ) [Fact l.Prime] : Representation (ZMod l) Cx.TB (Ch Cx l) :=
  repA (extOf Cx) l

variable {Cx : Ctx Z} {m : Lev} {l : ℕ} [Fact l.Prime]

/-- The stabilizer of a character in `Ec`. -/
abbrev stE (y : Ch Cx l) : Subgroup Cx.Ec := (stab (ρA Cx l) y).comap Tw.inl

/-- The lifts in a frame. -/
def locT (S : Site Cx m) (F : Frame S.M) : LocL S.v Cx.TB where
  u x := Tw.inl (F.uL Cx x)
  u_add x y := congrArg Tw.inl (F.uL_add x y)
  s g := Tw.inl (S.sL F g)
  s_mul _ hg _ hh := congrArg Tw.inl (S.sL_mul F hg hh)
  u_eq _ hx := congrArg Tw.inl (S.uL_eq F hx)

/-- The data of an abelian layer at one site. -/
structure ASite (S : Site Cx m) (l : ℕ) [Fact l.Prime] where
  y : Ch Cx l
  hfix : ∀ x ∈ Cx.K S.lv, Cx.spl.sg x ∈ stE y
  hext : y ∈ extSub (X := extOf Cx) l (inT (vout S))
  hmov : ∃ g, ∀ b ∈ stE y, Cx.π b ≠ Cx.X.incl S.v g
  hp : (S.v.prime : ZMod l) ≠ 0

section
variable {S : Site Cx m} {g : Z.Gamma} (D : Gd S g)

theorem c_c_G (a : G6 S.v) : D.G.c (D.G.c a) = a := by
  obtain ⟨a, rfl⟩ := D.G.F.e.surjective a
  rw [D.G.c_e, D.G.c_e, Inv.cV_cV]

theorem c_mem_LeviG {a : G6 S.v} (ha : a ∈ LeviG S.v) : D.G.c a ∈ LeviG S.v :=
  map_mem_LeviG D.G.c (c_c_G D) (fun x => ⟨_, D.G.c_un x⟩) D.G.c_bb
    (fun _ => D.G.c_mem S.hr) ha

theorem acts_cc (N : ℕ) : (locT S D.G.F).Acts Tw.cc (swH (kapR N D.G.κ)) := fun x hx =>
  ⟨_, dp2_swV _ hx, inl_mul_cc' (D.G.cEc_uL x), redV_swV _ hx⟩

theorem conj_cc_q (N : ℕ) : ∀ q ∈ (locT S D.G.F).qSet N,
    ∃ q' ∈ (locT S D.G.F).qSet N, q * Tw.cc = Tw.cc * q' := by
  rintro _ ⟨a, ⟨ha, haN⟩, rfl⟩
  exact ⟨_, ⟨_, ⟨c_mem_LeviG D ha, D.G.c_mem S.hr haN⟩, rfl⟩,
    inl_mul_cc' (S.cEc_sL D.G.F ha.1)⟩

theorem o_mem_VL (k : ℕ) : D.o ∈ S.VL k :=
  Cx.sg_mem_sgS (S.Vs_le k) (S.mem_Vs_of (by rw [Frame.cmp_out]; exact one_mem _)
    (by rw [out_out]; exact D.out_mem_sym))

end

theorem comm_levi {S : Site Cx m} (F : Frame S.M) (n : ℕ) {g : G6 S.v} (hg : g ∈ LeviG S.v) :
    Commute (S.sL F g) (F.bL Cx n) :=
  F.conj_bL (by rw [Site.sL, Cx.spl.π_sg]; exact (hg.2.1 n).map _)

theorem θT_cAmb : Cx.θT Cx.cAmb = Tw.cc := Tw.map_cc

theorem cAmb_inv : (Cx.cAmb)⁻¹ = Cx.cAmb := Subtype.ext Tw.cc_inv

theorem exists_inlA (e : Cx.Amb) {V : Subgroup Cx.Ec} (h : Cx.θT e ∈ inT V) :
    ∃ e' : Cx.Δc, Cx.inlA e' = e := by
  obtain ⟨_, -, h⟩ := h
  exact ⟨⟨e.1.g, e.2⟩, Subtype.ext (Tw.ext rfl (show false = (Cx.θT e).b from congrArg Tw.b h))⟩

namespace ASite
variable {S : Site Cx m} (A : ASite S l)

theorem fix_sL (F : Frame S.M) {g : G6 S.v} (hg : g ∈ Cg S.v 0) : S.sL F g ∈ stE A.y :=
  A.hfix _ (S.inc_le F hg)

theorem fix_Os {o : Cx.Ec} (ho : o ∈ S.Os) : o ∈ stE A.y := by
  rw [Cx.eq_sg_of_mem ho]; exact A.hfix _ (S.Os_mem_K ho)

theorem move (F : Frame S.M) (x : Vc S.v) (hx : F.uL Cx x ∈ stE A.y) : Dp2 0 x := by
  obtain ⟨g, hg⟩ := A.hmov
  have hK : ∀ g ∈ Cg S.v 0, ∃ b ∈ stE A.y, Cx.π b = F.inc Cx g := fun g hg =>
    ⟨_, A.fix_sL F hg, Cx.spl.π_sg _⟩
  have hne := Frame.proj_ne_top hK ⟨F.e g, fun b hb e => hg b hb (e.trans (F.inc_e g))⟩
  have h1 := Frame.mem_proj (F := F) hx
  rw [Frame.π_uL, Frame.cmp_inc] at h1
  exact (un_mem_iff_of_ne_top (Frame.le_proj hK) hne x).1 h1

/-- The span of the orbit of the translated seed. -/
abbrev Y (n : ℕ) : Submodule (ZMod l) (Ch Cx l) :=
  orbitSpan (ρA Cx l) Cx.AmbB (ρA Cx l (Tw.inl (S.F.bL Cx n)) A.y)

theorem fix_conj (n : ℕ) {b : Cx.Ec} (hb : b ∈ S.VL (1 + 3 * (2 * n))) :
    (S.F.bL Cx n)⁻¹ * b * S.F.bL Cx n ∈ stE A.y := by
  obtain ⟨g, hg, o, ho, e⟩ := S.conj_bL_VL S.F n hb
  rw [e]; exact (stE A.y).mul_mem (A.fix_sL S.F hg) (A.fix_Os ho)

theorem norm_VL (k : ℕ) : ∀ x ∈ Cx.AmbB, ∀ a ∈ inT (S.VL k), x⁻¹ * a * x ∈ inT (S.VL k) :=
  fun _ hx _ ha => tw_norm' (K := Cx.Bc) (hK := fun _ => Cx.cEc_mem_Bc)
    (fun _ => S.cEc_mem_VL) (fun _ ha _ hb => S.conj_mem_VL ha hb) hx ha

theorem fix_Y (n : ℕ) : ∀ a ∈ inT (S.VL (1 + 3 * (2 * n))), ∀ z ∈ A.Y n, ρA Cx l a z = z :=
  fun a ha _ hz => fix_orbit (K := Cx.AmbB) (V' := inT (S.VL (1 + 3 * (2 * n))))
    (b := Tw.inl (S.F.bL Cx n)) (fun k hk => norm_VL _ k hk a ha)
    (by rintro _ ⟨b, hb, rfl⟩; exact inl_conj_mem (A.fix_conj n hb)) hz

theorem mem_Y (F : Frame S.M) (n : ℕ) : ρA Cx l (Tw.inl (F.bL Cx n)) A.y ∈ A.Y n := by
  obtain ⟨w, hw, h⟩ := S.exists_conj_bL S.F F
  rw [← inl_map_conj (h n)]
  exact conj_apply_mem (K := Cx.AmbB) (inl_mem_sub' (S.sL_mem_Bc F hw)) (A.fix_sL F hw)

/-- **Lemma 23** at a site. -/
theorem rank {n : ℕ} (hn : 1 ≤ n) [FiniteDimensional (ZMod l) (A.Y n)] {g : Z.Gamma}
    (D : Gd S g) : (S.v.prime ^ (3 * n) + 15) / 16 ≤
      (splT S (1 + 3 * (2 * n)) (Nat.le_add_right _ _)).qRank (A.Y n)
        (Tw.inl (Cx.gc D.t)) (Tw.inl (Cx.gc D.ε)) Tw.cc := by
  obtain ⟨-, -, -, -, -, hord⟩ := D.family hn 1
  refine Spl.le_qRank _ (inl_map_eq D.gc_t') (inl_map_eq D.gc_ε)
    (LocL.rank_of (Λ := locT S D.G.F) (K := Cx.AmbB) (H := inT (vin S 1)) (Y := A.Y n)
      (N := 3 * (2 * n)) A.hp (le_trans (by norm_num) S.big) (by omega)
      (fun _ hk _ hz => orbitSpan_stable hk hz)
      (fun g hg => inl_mem_sub' (S.sL_mem_Bc _ hg))
      (inT_le_sub ((vin_le_VL 1).trans (S.VL_le 1)))
      (tw_norm (K := Cx.Bc) (fun _ => cEc_vin) fun _ ha _ hb => conj_vin ha hb)
      (fun g hg => mem_inT (sL_mem_vin _ hg))
      (b := Tw.inl (D.G.F.bL Cx n)) (fun x => inl_map_mul (D.G.F.bL_mul_uL n x))
      (fun g hg => (comm_levi _ n hg).map Tw.inl) (fun g hg => A.fix_sL _ hg) (A.move _)
      (A.mem_Y _ n) (kapR_mul_swP D.G)
      (fun g _ => (Site.comm_sL _ (S.out_of_Os D.o_mem) g).map Tw.inl)
      (inl_mem_sub' D.oε_mem.1)
      (fun g _ => (Site.comm_sL _ (Site.out_of_Oc D.oε_mem) g).map Tw.inl)
      (A.fix_Y n _ (mem_inT (o_mem_VL D _))) cc_mem_sub (acts_cc D _) (conj_cc_q D _)
      (hord _ (pow_orderOf_eq_one _)) (D.G.cyc_swp _) fun x => ?_)
  obtain ⟨d, T, h1, h2, h3, -⟩ := D.family hn x
  exact ⟨d, T, ceil16 h1, h2, fun y hy => (h3 y hy).imp fun _ h => h.2⟩

/-- The abelian window of scale `n`. -/
theorem window (A : ASite S l) {c₀ n : ℕ} (hn : 1 ≤ n) {T : Finset Cx.Bc}
    (hT : T.card ≤ c₀ * (S.v.prime ^ (1 + 3 * (2 * n))) ^ 36)
    (hcov : ∀ x : Cx.Bc, ∃ t ∈ T, ((t⁻¹ * x : Cx.Bc) : Cx.Ec) ∈ S.VL (1 + 3 * (2 * n))) :
    RawWin S.v.prime c₀ (l ^ 2) (1 / l) S.good' n := by
  obtain ⟨hfin, Q, _, _, f, B, _, O, hO, hker, hB, hB', hcard, hcat⟩ :=
    (splT S (1 + 3 * (2 * n)) (Nat.le_add_right _ _)).orbit_quot (l := l) (Δ := Cx.Amb) rfl
      (prime_prime S.v) A.hp (b := Tw.inl (S.F.bL Cx n)) A.hext
      (by rintro _ ⟨b, hb, rfl⟩; exact (Site.comm_bL S.F (c := b) hb.2.2 n).map Tw.inl)
      (fun _ hx _ ha => tw_norm' (K := Cx.Bc) (hK := fun _ => Cx.cEc_mem_Bc)
        (fun _ => cEc_vout) (fun _ ha _ hb => conj_vout ha hb) hx ha)
      (by rintro _ ⟨b, hb, rfl⟩; exact inl_conj_mem (A.fix_conj n hb))
      ((Finset.univ : Finset Bool) ×ˢ T) (fun p => (⟨ap p.1 p.2, p.1⟩ : Cx.TB)) (card_cover T)
      fun x hx => tw_cover (K := Cx.Bc) (fun _ => Cx.cEc_mem_Bc) T hcov hx
  refine S.rawWin f (U := O.comap Tw.inl) (hO.preimage Tw.continuous_inl)
    (fun e he => hker _ he) B ?_ (pow_pos (Fact.out : l.Prime).pos 2) (by omega) hT hcov
    (fun e he => hB _ (mem_inT he)) hcard fun g D => ⟨_, le_ceil16 _,
      hcat _ _ _ _ _ ((congrArg (fun e : Cx.Amb => Cx.θT e) D.cm_gA).trans D.θT_t) cAmb_inv
        D.commT ?_⟩
  · intro q hq
    obtain ⟨e, he, rfl⟩ := hB' q hq
    obtain ⟨e', rfl⟩ := exists_inlA e he
    exact ⟨e', rfl⟩
  · have : FiniteDimensional (ZMod l) (A.Y n) := hfin
    have := A.rank hn D
    rwa [← θT_cAmb] at this

end ASite

end

end LayerExclusion.AB
end
