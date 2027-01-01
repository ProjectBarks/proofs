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
public import DegreeSixKernel.LayerExclusion.NL.Site
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Windows of a nonabelian layer. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.NL

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open LayerExclusion.L Socle MulAut

variable {Z : Setup} {W : Ctx Z} {m : Lev} {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ]

theorem θT_cAmb_inv : W.θT (W.cAmb⁻¹ : W.Amb) = Tw.cc := by
  rw [Subgroup.coe_inv, W.coe_cAmb, Tw.cc_inv]; exact Tw.map_cc

namespace NSite
variable {S : Site W m} {L : Socle W.θT Φ} (N : NSite S L)
include N

/-- The point over `x` in the window. -/
def emb (F : Frame S.M) (n : ℕ) {c : W.Ec} (hc : c ∈ S.Oc) (x : Xi S.v (3 * (2 * n))) :
    orb S L n := ⟨_, N.pt_mem_orb F n hc x⟩

theorem lab_emb (F : Frame S.M) (n : ℕ) {c : W.Ec} (hc : c ∈ S.Oc) (x : Xi S.v (3 * (2 * n))) :
    lab S L F n (N.emb F n hc x) = x := N.lab_eq F hc (s := false) rfl

theorem lab_cc {g : Z.Gamma} (D : Gd S g) (n : ℕ) {c : W.Ec} (hc : c ∈ S.Oc)
    (x : Xi S.v (3 * (2 * n))) :
    lab S L D.G.F n (W.θT (W.cAmb⁻¹ : W.Amb) • pt S L D.G.F n c (liftX x)) =
      swp (kapR _ D.G.κ) x := by
  refine N.lab_eq D.G.F (Site.cEc_mem_Oc hc) (s := true) ?_
  have h := dp_inv_smul ((red_liftX' _).dp ((red_liftX' x).swp D.G.κ))
  rw [θT_cAmb_inv, pt, ← mul_smul, D.cc_mul_rep, smul_eq_smul, S.tw_rep_inv_mul,
    ← L.smul_i₀_eq_iff, S.uL_eq _ h, S.cEc_sL _ (un_mem_Cg.2 h)]
  exact N.fix (N.inn_sL _ (S.cA_inc_mem _ (un_mem_Cg.2 h)))

section
variable {n : ℕ} [Fintype (orb S L n)] [DecidableEq (orb S L n)]

theorem perm_emb (F : Frame S.M) {c o : W.Ec} (hc : c ∈ S.Oc) (ho : o ∈ S.Os)
    {τ : Tor S.v} {a : W.Amb} (ha : W.θT a = Tw.inl (o * S.sL F (Tor.emb S.v τ)))
    (x : Xi S.v (3 * (2 * n))) :
    (fam S L n).mono.perm ((fam S L n).pr a) (N.emb F n hc x) = N.emb F n hc (Tor.rr _ τ * x) :=
  Subtype.ext (show W.θT a • pt S L F n c (liftX x) = _ by rw [ha]; exact N.smul_pt' F n hc ho τ x)

theorem bound (hn : 1 ≤ n) {g : Z.Gamma} (D : Gd S g) : ∃ j : ℕ, S.v.prime ^ (3 * n) ≤ 16 * j ∧
    (Nat.card (commSet (QuotientGroup.mk' (fam S L n).B) ((fam S L n).pr W.cAmb)
      (QuotientGroup.mk' _ ((fam S L n).pr (W.gA D.g')))
      (QuotientGroup.mk' _ ((fam S L n).pr (W.gA D.ε')))) : ℝ) ≤
      rho Φ ^ j * Nat.card (fam S L n).B := by
  rw [(fam S L n).card_B]
  obtain ⟨-, T, hT, hQ, -, hk⟩ := D.family hn 1
  refine ⟨T.card, hT, ?_⟩
  have h1 : (1 : W.Ec) ∈ S.Oc := one_mem _
  have h2 := D.oε_mem
  set F := fam S L n
  set t := W.gA D.t'
  have ecm : cm (F.pr (W.gA D.g')) (F.pr W.cAmb) = F.pr t := by rw [← map_cm, D.cm_gA]
  have ht : W.θT t = Tw.inl (D.o * S.sL D.G.F (Tor.emb S.v D.G.τ)) := congrArg (Tw.inl (G := W.Ec)) D.gc_t'
  have hy' : ∀ z, F.mono.perm (F.pr (W.gA D.ε')) (N.emb D.G.F n h1 z) =
      N.emb D.G.F n h2 (Tor.rr _ D.G.σ * z) := fun z => Subtype.ext (by
    have := N.smul_pt D.G.F n h1 D.oε D.G.σ z
    rw [mul_one, ← D.gc_ε] at this
    exact this)
  have hlabc : ∀ {c : W.Ec} (hc : c ∈ S.Oc) z,
      lab S L D.G.F n (F.mono.perm (F.pr W.cAmb)⁻¹ (N.emb D.G.F n hc z)) =
        swp (kapR _ D.G.κ) z := fun {c} hc z => by
    rw [← map_inv]; exact N.lab_cc D n hc z
  have hin : ∀ {c : W.Ec} (hc : c ∈ S.Oc) (z : Xi S.v (3 * (2 * n))),
      ∃ b, F.mono.α (F.pr t ^ orderOf (Tor.rr (3 * (2 * n)) D.G.τ)) (N.emb D.G.F n hc z) =
        conj b := fun {c} hc z => by
    rw [← map_pow]
    refine exists_aut_of_innerAt (g := ((t ^ orderOf (Tor.rr (3 * (2 * n)) D.G.τ) : W.Amb) :
      W.TE)) (i := pt S L D.G.F n c (liftX z)) ?_
    rw [Subgroup.coe_pow, map_pow, show W.θT t = Tw.inl (W.gc D.t) from rfl, ← map_pow,
      D.gc_t_pow']
    exact N.inner_pt _ n hc (pow_mem D.o_mem _) (hk _ (pow_orderOf_eq_one _)) z
  set a := Tor.rr (3 * (2 * n)) D.G.τ
  set b := Tor.rr (3 * (2 * n)) D.G.σ
  set x₀ := F.pr (W.gA D.g')
  set y₀ := F.pr (W.gA D.ε')
  have ha : ∀ z, F.mono.perm (cm x₀ (F.pr W.cAmb)) (N.emb D.G.F n h1 z) =
      N.emb D.G.F n h1 (a * z) := fun z => by rw [ecm]; exact N.perm_emb _ h1 D.o_mem ht z
  have ha' : ∀ z, F.mono.perm (cm x₀ (F.pr W.cAmb)) (F.mono.perm y₀ (N.emb D.G.F n h1 z)) =
      F.mono.perm y₀ (N.emb D.G.F n h1 (a * z)) := fun z => by
    rw [ecm, hy', hy']
    exact (N.perm_emb _ h2 D.o_mem ht _).trans (congrArg _ (mul_left_comm a b z))
  have hl1 : ∀ z, lab S L D.G.F n (F.mono.perm y₀ (N.emb D.G.F n h1 z)) = b * z := fun z => by
    rw [hy']; exact N.lab_emb _ n h2 _
  have hc1 : ∀ z, lab S L D.G.F n (F.mono.perm (F.pr W.cAmb)⁻¹
      (F.mono.perm y₀ (N.emb D.G.F n h1 z))) = swp (kapR _ D.G.κ) (b * z) := fun z => by
    rw [hy']; exact hlabc h2 _
  have hinn : ∀ z, (∃ d, F.mono.α (cm x₀ (F.pr W.cAmb) ^ orderOf a) (N.emb D.G.F n h1 z) =
      conj d) ∧ ∃ d, F.mono.α (cm x₀ (F.pr W.cAmb) ^ orderOf a)
        (F.mono.perm y₀ (N.emb D.G.F n h1 z)) = conj d := fun z => by
    rw [ecm, hy']; exact ⟨hin h1 z, hin h2 _⟩
  exact F.mono.card_commSet_le_of_quad F.range_mono (conj_inj L.nonabelian) x₀ _ y₀ hQ
    (D.G.cyc_swp _) (N.emb D.G.F n h1) (fun i => lab S L D.G.F n i) ha ha'
    (N.lab_emb _ n h1) hl1 (hlabc h1) hc1 hinn

end

/-- The nonabelian window of scale `n`. -/
theorem window {c₀ n : ℕ} (hn : 1 ≤ n) {T : Finset W.Bc}
    (hT : T.card ≤ c₀ * (S.v.prime ^ (1 + 3 * (2 * n))) ^ 36)
    (hcov : ∀ x : W.Bc, ∃ t ∈ T, ((t⁻¹ * x : W.Bc) : W.Ec) ∈ S.VL (1 + 3 * (2 * n))) :
    RawWin S.v.prime c₀ (Fintype.card Φ ^ 2) (rho Φ) S.good' n := by
  classical
  obtain ⟨hfin, hcard⟩ := N.finite_orb hcov
  have : Fintype (orb S L n) := Fintype.ofFinite _
  refine S.rawWin (fam S L n).pr
    (U := (⨅ y, trivialSub (L.fac ((fam S L n).pt y)) : Subgroup W.TE).comap Tw.inl)
    ((fam S L n).isOpen_ker N.hL |>.preimage Tw.continuous_inl)
    (fun e he => (fam S L n).pr_eq_one.2 he) (fam S L n).B ?_ (pow_pos Fintype.card_pos 2)
    (by omega) hT hcov (fun e he => (fam S L n).pr_mem_B.2 ((fam S L n).mem_inn.2 fun i =>
      N.inner_orb he i.2)) ?_ fun g D => N.bound hn D
  · rw [← (fam S L n).range_emb]
    rintro _ ⟨β, rfl⟩
    exact ⟨⟨((fam S L n).sec β : W.TE).g, W.ker_le_Amb ((fam S L n).sec β).2⟩,
      congrArg (fam S L n).pr (Subtype.ext (Tw.ext rfl
        (W.mem_ker_θT.1 ((fam S L n).sec β).2).2.symm))⟩
  · rw [(fam S L n).card_B, Nat.card_fun, Nat.card_eq_fintype_card (α := Φ), ← pow_mul]
    exact Nat.pow_le_pow_right Fintype.card_pos hcard

end NSite

end

end LayerExclusion.NL
end
