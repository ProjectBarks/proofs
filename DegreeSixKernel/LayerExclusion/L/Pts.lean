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
public import DegreeSixKernel.LayerExclusion.L.Asm
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Representatives of points over the model set -/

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

section
variable {G : Type} [Group G] [Inv2 G]

theorem tw_mk_true (g : G) : (⟨g, true⟩ : Tw G) = Tw.inl g * Tw.cc :=
  Tw.ext (by simp [Tw.mul_g]) rfl

theorem tw_cc_mul_inl (g : G) : (Tw.cc : Tw G) * Tw.inl g = ⟨Inv2.c g, true⟩ :=
  Tw.ext (by simp [Tw.mul_g]) rfl

theorem tw_inv_mul_inl (x : Tw G) (g : G) : x⁻¹ * Tw.inl g * x = Tw.inl (ap x.b (x.g⁻¹ * g * x.g)) := by
  obtain ⟨h, _ | _⟩ := x <;>
    exact Tw.ext (by simp [Tw.mul_g, Tw.mul_b, Tw.inv_g, mul_assoc]) rfl

end

theorem dp_inv_smul {n : ℕ} {x : Vc v} (h : Dp2 (3 * (2 * n)) x) :
    Dp2 0 ((pp v (3 * (2 * n)))⁻¹ • x) := (dp2_inv_smul_iff (n := 0)).2 h

theorem dp_of_inv_smul {n : ℕ} {x : Vc v} (h : Dp2 0 ((pp v (3 * (2 * n)))⁻¹ • x)) :
    Dp2 (3 * (2 * n)) x := (dp2_inv_smul_iff (n := 0)).1 h

namespace Site
variable {W : Ctx Z} {m : Lev} (S : Site W m)

/-- Elements of `Bc` outside `v`. -/
def Oc : Subgroup W.Ec := W.Bc ⊓ (W.X.comp S.v).ker.comap W.π

variable {S}

theorem out_of_Oc {c : W.Ec} (hc : c ∈ S.Oc) : W.X.comp S.v (W.π c) = 1 := hc.2

theorem cEc_mem_Oc {c : W.Ec} (hc : c ∈ S.Oc) : W.cEc c ∈ S.Oc :=
  ⟨W.cEc_mem_Bc hc.1, show W.X.comp S.v (W.π _) = 1 by
    rw [W.π_cEc]; exact S.comp_cA_eq_one (out_of_Oc hc)⟩

theorem comm_sL (F : Frame S.M) {c : W.Ec} (hc : W.X.comp S.v (W.π c) = 1) (g : G6 S.v) :
    Commute (S.sL F g) c := F.commute_lift g (W.spl.π_sg _) hc

theorem comm_rL (F : Frame S.M) {c : W.Ec} (hc : W.X.comp S.v (W.π c) = 1) (n : ℕ)
    (x : Vc S.v) : Commute (F.rL W n x) c := F.commute_lift _ (F.π_rL n x) hc

theorem comm_bL (F : Frame S.M) {c : W.Ec} (hc : W.X.comp S.v (W.π c) = 1) (n : ℕ) :
    Commute (F.bL W n) c := F.commute_lift _ (F.π_bL n) hc

variable (S)

/-- `sg(K(n m) outside v)`. -/
def Os : Subgroup W.Ec := W.sgS (W.Uo S.v S.lv)

theorem Os_le : W.Uo S.v S.lv ≤ W.K W.spl.n := fun _ h => W.spl.le_n m h.1

theorem out_of_Os {o : W.Ec} (ho : o ∈ S.Os) : W.X.comp S.v (W.π o) = 1 := ho.2.2

theorem Os_mem_K {o : W.Ec} (ho : o ∈ S.Os) : W.π o ∈ W.K S.lv := ho.2.1

/-- `c⁻¹ o c`. -/
theorem conj_mem_Os {c o : W.Ec} (hc : c ∈ S.Oc) (ho : o ∈ S.Os) : c⁻¹ * o * c ∈ S.Os := by
  rw [W.eq_sg_of_mem ho]
  have := W.spl.conj_sg (b := c⁻¹) (by rw [map_inv]; exact inv_mem hc.1.1) (S.Os_le ho.2)
  rw [inv_inv, map_inv] at this
  rw [this]
  refine W.sg_mem_sgS S.Os_le ?_
  simpa using W.conj_mem_Uo (inv_mem hc.1.1) ho.2

theorem out_mem_Os {x : W.X.A} (hx : x ∈ W.K S.lv) : W.spl.sg (W.out S.v x) ∈ S.Os :=
  W.sg_mem_sgS S.Os_le (W.out_mem_Uo hx)

/-- The part of `b` outside `v`. -/
def oL (F : Frame S.M) (b : W.Ec) : W.Ec := (S.sL F (F.cmp W (W.π b)))⁻¹ * b

theorem out_oL (F : Frame S.M) (b : W.Ec) : W.X.comp S.v (W.π (S.oL F b)) = 1 := by
  have : F.cmp W (W.π (S.oL F b)) = 1 := by simp [oL]
  exact F.e.injective (this.trans (map_one _).symm)

theorem oL_mem_Oc (F : Frame S.M) {b : W.Ec} (hb : b ∈ W.Bc) : S.oL F b ∈ S.Oc :=
  ⟨W.Bc.mul_mem (W.Bc.inv_mem (S.sL_mem_Bc F (F.cmp_mem hb.1))) hb, S.out_oL F b⟩

theorem oL_mul_sL (F : Frame S.M) (b : W.Ec) : S.oL F b * S.sL F (F.cmp W (W.π b)) = b := by
  rw [← (comm_sL F (S.out_oL F b) _).eq, oL, mul_inv_cancel_left]

/-- The representative `c un(x) bb^(2n)`. -/
def rep (F : Frame S.M) (n : ℕ) (c : W.Ec) (x : Vc S.v) : W.Ec := c * F.rL W n x

theorem rep_inv_mul (F : Frame S.M) (n : ℕ) (c : W.Ec) (x y : Vc S.v) :
    (S.rep F n c x)⁻¹ * S.rep F n c y = F.uL W ((pp S.v (3 * (2 * n)))⁻¹ • (y - x)) := by
  rw [rep, rep, ← Frame.rL_inv_mul]; group

theorem cmp_rep (F : Frame S.M) (n : ℕ) {c : W.Ec} (hc : W.X.comp S.v (W.π c) = 1)
    (x : Vc S.v) : F.cmp W (W.π (S.rep F n c x)) = un x * bb S.v (2 * n) := by
  rw [rep, map_mul, map_mul, Frame.cmp_eq_one hc, one_mul, Frame.π_rL, Frame.cmp_inc]

/-- Action of a torus element on representatives. -/
theorem mul_rep (F : Frame S.M) (n : ℕ) {c o : W.Ec} (hc : W.X.comp S.v (W.π c) = 1)
    (τ : Tor S.v) (x : Vc S.v) :
    o * S.sL F (Tor.emb S.v τ) * S.rep F n c x =
      S.rep F n (o * c) (sc (rt τ.ent) x) * S.sL F (Tor.emb S.v τ) := by
  simp only [rep, mul_assoc]
  rw [← mul_assoc (S.sL F _) c, (comm_sL F hc _).eq, mul_assoc c,
    F.conj_rL_tor (b := S.sL F (Tor.emb S.v τ)) (t := τ) (by simp) n x]

theorem rep_mul_left (F : Frame S.M) (n : ℕ) {o : W.Ec} (c : W.Ec)
    (ho : W.X.comp S.v (W.π (c⁻¹ * o * c)) = 1) (x : Vc S.v) :
    S.rep F n (o * c) x = S.rep F n c x * (c⁻¹ * o * c) := by
  rw [rep, rep, mul_assoc c, (comm_rL F ho n x).eq]; group

theorem conj_rep (F : Frame S.M) (n : ℕ) {c o : W.Ec} (hc : W.X.comp S.v (W.π c) = 1)
    (ho : W.X.comp S.v (W.π (c⁻¹ * o * c)) = 1) (τ : Tor S.v) (x : Vc S.v) :
    (S.rep F n c x)⁻¹ * (o * S.sL F (Tor.emb S.v τ)) * S.rep F n c x =
      c⁻¹ * o * c * (F.uL W ((pp S.v (3 * (2 * n)))⁻¹ • (sc (rt τ.ent) x - x)) *
        S.sL F (Tor.emb S.v τ)) := by
  have hcm : Commute ((F.rL W n x)⁻¹ * F.rL W n (sc (rt τ.ent) x)) (c⁻¹ * o * c) :=
    (comm_rL F ho n x).inv_left.mul_left (comm_rL F ho n _)
  rw [mul_assoc, S.mul_rep F n hc, S.rep_mul_left F n c ho, ← Frame.rL_inv_mul,
    ← mul_assoc (c⁻¹ * o * c), ← hcm.eq]
  simp only [rep]; group

/-- Conjugating `VL (1 + 6n)` by `bL`. -/
theorem conj_bL_VL (F : Frame S.M) (n : ℕ) {b : W.Ec} (hb : b ∈ S.VL (1 + 3 * (2 * n))) :
    ∃ g ∈ Cg S.v 0, ∃ o ∈ S.Os, (F.bL W n)⁻¹ * b * F.bL W n = S.sL F g * o := by
  have hx : W.π b ∈ W.K S.lv := S.Vk_le hb.2.1
  have hg : F.cmp W (W.π b) ∈ Cg S.v (1 + 3 * (2 * n)) := ((S.mem_Vk' F).1 hb.2.1).1
  refine ⟨_, Cg_anti (Nat.zero_le _) (conj_bb_inv_mem_Cg hg), _, S.out_mem_Os hx, ?_⟩
  rw [← S.conj_bL_sL F n hg]
  conv_lhs => rw [W.eq_sg_of_mem hb, S.sg_split F hx]
  simp only [mul_assoc]
  rw [(comm_bL F (S.out_of_Os (S.out_mem_Os hx)) n).eq]

/-- The `v`-component of an element of `Ec ⋊ ⟨c⟩` whose `Ec`-part is `ap s h`. -/
theorem ap_mem_Cg (F : Frame S.M) (s : Bool) {h : W.Ec}
    (hh : F.cmp W (W.π (ap s h)) ∈ Cg S.v 0) : F.cmp W (W.π h) ∈ Cg S.v 0 := by
  cases s
  · exact hh
  · have h1 : F.cmp W (W.cA (W.π h)) ∈ Cg S.v 0 := W.π_cEc h ▸ hh
    have := S.cmp_cA_mem F h1
    rwa [W.cA_cA] at this

/-- If `St` contains `sg(K_v)` and does not map onto `G_v`, the difference of two
representatives with the same image has `v`-component in `K_v`. -/
theorem dp_of_rep (F : Frame S.M) {St : Subgroup W.TB}
    (hK : ∀ g ∈ Cg S.v 0, Tw.inl (S.sL F g) ∈ St)
    (hmov : ∃ g, ∀ b : W.Ec, Tw.inl b ∈ St → W.π b ≠ F.inc W g) {n : ℕ} {c c' : W.Ec}
    (hc : W.X.comp S.v (W.π c) = 1) (hc' : W.X.comp S.v (W.π c') = 1) {s s' : Bool}
    {x y : Vc S.v} (h : (⟨S.rep F n c x, s⟩ : W.TB)⁻¹ * ⟨S.rep F n c' y, s'⟩ ∈ St) :
    Dp2 (3 * (2 * n)) (y - x) := by
  have hK' : ∀ g ∈ Cg S.v 0, ∃ b ∈ St.comap Tw.inl, W.π b = F.inc W g := fun g hg =>
    ⟨_, hK g hg, W.spl.π_sg _⟩
  have hne := Frame.proj_ne_top hK' hmov
  set X : W.TB := ⟨S.rep F n c x, s⟩ with hX
  set Y : W.TB := ⟨S.rep F n c' y, s'⟩ with hY
  have h1 := Frame.cmp_mem_of_conj hK' hne (fun g => S.cA_inc_mem F) (x := X⁻¹ * Y) fun g hg => by
    refine ⟨S.sL F g, W.spl.π_sg _, ?_⟩
    have e3 := mul_mem (mul_mem (inv_mem h) (hK g hg)) h
    rw [tw_inv_mul_inl] at e3 ⊢
    exact Tw.inl_mem_map.2 e3
  have h2 := S.ap_mem_Cg F s (h := (S.rep F n c x)⁻¹ * S.rep F n c' y) (by
    rwa [ap_mul])
  rw [map_mul, map_inv, map_mul, map_inv, S.cmp_rep F n hc, S.cmp_rep F n hc', conj_un_bb,
    un_mem_Cg] at h2
  exact dp_of_inv_smul h2

theorem conj_mem_VL' {k : ℕ} {x : W.TB} (hx : x ∈ W.AmbB) {b : W.Ec} (hb : b ∈ S.VL k) :
    ap x.b (x.g⁻¹ * b * x.g) ∈ S.VL k := by
  have : x.g⁻¹ * b * x.g ∈ S.VL k := by simpa using S.conj_mem_VL (W.Bc.inv_mem hx) hb
  cases x.b
  exacts [this, S.cEc_mem_VL this]

theorem uL_mem_Bc (F : Frame S.M) {x : Vc S.v} (hx : Dp2 0 x) : F.uL W x ∈ W.Bc := by
  rw [S.uL_eq F hx]; exact S.sL_mem_Bc F (un_mem_Cg.2 hx)

theorem rep_eq (F : Frame S.M) (n : ℕ) (c : W.Ec) (x : Vc S.v) :
    S.rep F n c x = c * F.uL W x * F.bL W n := (mul_assoc _ _ _).symm

/-- The twisted representatives differ by `c` of the difference. -/
theorem tw_rep_inv_mul (F : Frame S.M) (n : ℕ) (c : W.Ec) (x y : Vc S.v) :
    (⟨S.rep F n c x, true⟩ : W.TB)⁻¹ * ⟨S.rep F n c y, true⟩ =
      Tw.inl (W.cEc (F.uL W ((pp S.v (3 * (2 * n)))⁻¹ • (y - x)))) := by
  rw [← S.rep_inv_mul F n c]
  exact Tw.ext (by simp [Tw.mul_g, Tw.inv_g]; rfl) rfl

theorem cEc_sL (F : Frame S.M) {g : G6 S.v} (hg : g ∈ Cg S.v 0) :
    W.cEc (S.sL F g) = S.sL F (F.e (Inv.cV W.I S.v (F.e.symm g))) := by
  rw [sL, W.spl.cEc_sg (S.inc_le' F hg), F.cA_inc]

end Site

namespace Gd
variable {W : Ctx Z} {m : Lev} {S : Site W m} {g : Z.Gamma} (D : Gd S g)

theorem o_mem : D.o ∈ S.Os := S.out_mem_Os D.mem

theorem gc_t' : W.gc D.t = D.o * S.sL D.G.F (Tor.emb S.v D.G.τ) := by
  rw [D.gc_t, (Site.comm_sL _ (S.out_of_Os D.o_mem) _).eq]

theorem gc_t_pow' (k : ℕ) :
    W.gc D.t ^ k = D.o ^ k * S.sL D.G.F (Tor.emb S.v (D.G.τ ^ k)) := by
  rw [D.gc_t_pow, (Site.comm_sL _ (S.out_of_Os (pow_mem D.o_mem k)) _).eq]

/-- The part of `ε` outside `v`. -/
abbrev oε : W.Ec := S.oL D.G.F (W.gc D.ε)

theorem oε_mem : D.oε ∈ S.Oc := S.oL_mem_Oc _ D.mem_ε

theorem gc_ε : W.gc D.ε = D.oε * S.sL D.G.F (Tor.emb S.v D.G.σ) := by
  rw [← D.cmp_gc_ε, S.oL_mul_sL]

theorem cc_mul_rep (n : ℕ) (c : W.Ec) (x : Vc S.v) :
    (Tw.cc : W.TB) * Tw.inl (S.rep D.G.F n c x) =
      ⟨S.rep D.G.F n (W.cEc c) (swV D.G.κ x), true⟩ := by
  rw [tw_cc_mul_inl, Site.rep, map_mul (Inv2.c (G := W.Ec)),
    show Inv2.c (D.G.F.rL W n x) = _ from D.G.cEc_rL n x]; rfl

theorem cEc_rep (n : ℕ) (c : W.Ec) (x : Vc S.v) :
    W.cEc (S.rep D.G.F n c x) = S.rep D.G.F n (W.cEc c) (swV D.G.κ x) := by
  rw [Site.rep, map_mul, D.G.cEc_rL]; rfl

end Gd

end

end LayerExclusion.L
end
