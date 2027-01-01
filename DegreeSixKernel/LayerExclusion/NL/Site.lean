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
public import DegreeSixKernel.LayerExclusion.NL.Win
public import DegreeSixKernel.LayerExclusion.L.Pts
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Points of a nonabelian layer at a site. -/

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

open LayerExclusion.L Socle

variable {Z : Setup} {W : Ctx Z} {m : Lev} {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ]

/-- The elements of `Ec` acting innerly at the base factor. -/
def inn0 (L : Socle W.θT Φ) : Subgroup W.Ec := (L.innerAt L.i₀).comap Tw.inl

/-- The data of a nonabelian layer at one site. -/
structure NSite (S : Site W m) (L : Socle W.θT Φ) : Prop where
  hL : IsOpen (L.base.ker : Set W.θT.ker)
  hin : ∀ x ∈ W.K S.lv, W.spl.sg x ∈ inn0 L
  hmov : ∃ g, ∀ b : W.Ec, Tw.inl b ∈ L.stab → W.π b ≠ W.X.incl S.v g

/-- A chosen witness. -/
def pick {α : Type} [Inhabited α] (P : α → Prop) : α := Classical.epsilon P

theorem pick_eq {α : Type} [Inhabited α] {P : α → Prop} {z : α} (h : P z)
    (hu : ∀ z', P z' → z' = z) : pick P = z := hu _ (Classical.epsilon_spec ⟨z, h⟩)

/-- Inner action at a translate. -/
theorem inn_conj {L : Socle W.θT Φ} {x y : W.Ec} (h : y⁻¹ * x * y ∈ inn0 L) :
    (Tw.inl y : W.TB)⁻¹ * Tw.inl x * Tw.inl y ∈ L.innerAt L.i₀ := by
  rw [← map_inv, ← map_mul, ← map_mul]; exact h

theorem mem_innerAt_smul {L : Socle W.θT Φ} {x y : W.TB} (h : y⁻¹ * x * y ∈ L.innerAt L.i₀) :
    x ∈ L.innerAt (y • L.i₀) := by
  have := conj_mem_innerAt y h
  rwa [show y * (y⁻¹ * x * y) * y⁻¹ = x by group] at this

theorem mem_innerAt_smul₂ {E G : Type} [Group E] [Group G] [Inv2 G] {θ : E →* Tw G}
    {L : Socle θ Φ} {k : Tw G} {b y : G}
    (h : Tw.inl (y⁻¹ * ap k.b (k.g⁻¹ * b * k.g) * y) ∈ L.innerAt L.i₀) :
    Tw.inl b ∈ L.innerAt (k • Tw.inl y • L.i₀) := by
  have h2 := conj_mem_innerAt (k * Tw.inl y) h
  have e : k * Tw.inl y * Tw.inl (y⁻¹ * ap k.b (k.g⁻¹ * b * k.g) * y) * (k * Tw.inl y)⁻¹ =
      Tw.inl b := by
    rw [show ∀ a c d : Tw G, a * c * d * (a * c)⁻¹ = a * (c * d * c⁻¹) * a⁻¹ from
      fun _ _ _ => by group, ← map_inv (Tw.inl (G := G)), ← map_mul, ← map_mul,
      show ∀ c d : G, c * (c⁻¹ * d * c) * c⁻¹ = d from fun _ _ => by group,
      ← tw_inv_mul_inl]
    group
  rwa [e, mul_smul] at h2

theorem smul_eq_smul {L : Socle W.θT Φ} {x y : W.TB} : x • L.i₀ = y • L.i₀ ↔ x⁻¹ * y ∈ L.stab := by
  rw [← L.smul_i₀_eq_iff, mul_smul, inv_smul_eq_iff, eq_comm]

variable (S : Site W m) (L : Socle W.θT Φ)

/-- The point `c un(x) bb^(2n) i₀`. -/
def pt (F : Frame S.M) (n : ℕ) (c : W.Ec) (x : Vc S.v) : L.Idx := Tw.inl (S.rep F n c x) • L.i₀

/-- The window `(K ∩ c(K)) ⋊ ⟨c⟩ · bb^(2n) i₀`. -/
def orb (n : ℕ) : SubMulAction W.AmbB L.Idx where
  carrier := {i | ∃ k ∈ W.AmbB, k • (Tw.inl (S.F.bL W n) : W.TB) • L.i₀ = i}
  smul_mem' k := by
    rintro _ ⟨k', hk', rfl⟩
    exact ⟨k * k', mul_mem k.2 hk', mul_smul _ _ _⟩

/-- The family of factors. -/
def fam (n : ℕ) : Fam L W.Amb (orb S L n) where
  pt := Function.Embedding.subtype _
  perm := (MulAction.toPermHom W.AmbB (orb S L n)).comp W.amb
  equi _ _ := rfl
  le := W.ker_le_Amb

/-- The label of a point: the point of the model set above which it lies, if any. -/
def lab (F : Frame S.M) (n : ℕ) (i : L.Idx) : Xi S.v (3 * (2 * n)) :=
  pick fun z => ∃ c ∈ S.Oc, ∃ s : Bool, i = (⟨S.rep F n c (liftX z), s⟩ : W.TB) • L.i₀

namespace NSite
variable {S L} (N : NSite S L)
include N

theorem inn_sL (F : Frame S.M) {g : G6 S.v} (hg : g ∈ Cg S.v 0) : S.sL F g ∈ inn0 L :=
  N.hin _ (S.inc_le F hg)

theorem inn_Os {o : W.Ec} (ho : o ∈ S.Os) : o ∈ inn0 L := by
  rw [W.eq_sg_of_mem ho]; exact N.hin _ (S.Os_mem_K ho)

theorem inn_uL (F : Frame S.M) {x : Vc S.v} (hx : Dp2 0 x) : F.uL W x ∈ inn0 L := by
  rw [S.uL_eq F hx]; exact N.inn_sL F (un_mem_Cg.2 hx)

theorem fix {b : W.Ec} (hb : b ∈ inn0 L) : (Tw.inl b : W.TB) • L.i₀ = L.i₀ := fix_of_innerAt hb

theorem lab_eq (F : Frame S.M) {n : ℕ} {c : W.Ec} (hc : c ∈ S.Oc) {s : Bool}
    {z : Xi S.v (3 * (2 * n))} {i : L.Idx} (h : i = (⟨S.rep F n c (liftX z), s⟩ : W.TB) • L.i₀) :
    lab S L F n i = z := by
  refine pick_eq (P := fun z : Xi S.v (3 * (2 * n)) =>
    ∃ c ∈ S.Oc, ∃ s : Bool, i = (⟨S.rep F n c (liftX z), s⟩ : W.TB) • L.i₀) ⟨c, hc, s, h⟩ ?_
  rintro z' ⟨c', hc', s', h'⟩
  obtain ⟨g, hg⟩ := N.hmov
  exact (liftX_eq_iff z' z).1 (S.dp_of_rep F (St := L.stab)
    (fun g hg => (L.smul_i₀_eq_iff _).1 (N.fix (N.inn_sL F hg))) ⟨F.e g, fun b hb e =>
      hg b hb (e.trans (F.inc_e g))⟩ (Site.out_of_Oc hc) (Site.out_of_Oc hc')
    (smul_eq_smul.1 (h.symm.trans h')))

theorem pt_eq (F : Frame S.M) {n : ℕ} (c : W.Ec) {x y : Vc S.v}
    (h : Dp2 (3 * (2 * n)) (y - x)) : pt S L F n c x = pt S L F n c y := by
  rw [pt, pt, smul_eq_smul, ← map_inv, ← map_mul, S.rep_inv_mul, ← L.smul_i₀_eq_iff]
  exact N.fix (N.inn_uL F (dp_inv_smul h))

theorem smul_pt (F : Frame S.M) (n : ℕ) {c : W.Ec} (hc : c ∈ S.Oc) (o : W.Ec) (τ : Tor S.v)
    (x : Xi S.v (3 * (2 * n))) :
    (Tw.inl (o * S.sL F (Tor.emb S.v τ)) : W.TB) • pt S L F n c (liftX x) =
      pt S L F n (o * c) (liftX (Tor.rr _ τ * x)) := by
  rw [← N.pt_eq F (o * c) ((red_liftX' _).dp ((red_liftX' x).tor τ)), pt, pt, ← mul_smul,
    ← map_mul, S.mul_rep F n (Site.out_of_Oc hc), map_mul, mul_smul,
    N.fix (N.inn_sL F τ.emb_mem)]

theorem smul_pt' (F : Frame S.M) (n : ℕ) {c o : W.Ec} (hc : c ∈ S.Oc) (ho : o ∈ S.Os)
    (τ : Tor S.v) (x : Xi S.v (3 * (2 * n))) :
    (Tw.inl (o * S.sL F (Tor.emb S.v τ)) : W.TB) • pt S L F n c (liftX x) =
      pt S L F n c (liftX (Tor.rr _ τ * x)) := by
  have h := S.conj_mem_Os hc ho
  rw [N.smul_pt F n hc, pt, pt, S.rep_mul_left F n c (S.out_of_Os h), map_mul, mul_smul,
    N.fix (N.inn_Os h)]

/-- Inner holonomy. -/
theorem inner_pt (F : Frame S.M) (n : ℕ) {c o : W.Ec} (hc : c ∈ S.Oc) (ho : o ∈ S.Os)
    {τ : Tor S.v} (hτ : Tor.emb S.v τ ∈ Cg S.v (3 * (2 * n))) (x : Xi S.v (3 * (2 * n))) :
    (Tw.inl (o * S.sL F (Tor.emb S.v τ)) : W.TB) ∈ L.innerAt (pt S L F n c (liftX x)) := by
  have h := S.conj_mem_Os hc ho
  refine mem_innerAt_smul (inn_conj ?_)
  rw [S.conj_rep F n (Site.out_of_Oc hc) (S.out_of_Os h)]
  exact (inn0 L).mul_mem (N.inn_Os h) ((inn0 L).mul_mem
    (N.inn_uL F (dp_inv_smul (Tor.dp_sc (Tor.rr_eq_one hτ) x))) (N.inn_sL F τ.emb_mem))

theorem mem_orb (F : Frame S.M) (n : ℕ) {k : W.TB} (hk : k ∈ W.AmbB) :
    k • (Tw.inl (F.bL W n) : W.TB) • L.i₀ ∈ orb S L n := by
  obtain ⟨w, hw, h⟩ := S.exists_conj_bL S.F F
  refine ⟨k * Tw.inl (S.sL F w), mul_mem hk (S.sL_mem_Bc F hw), ?_⟩
  rw [← h, map_mul, map_mul, mul_smul, mul_smul, mul_smul,
    N.fix (inv_mem (N.inn_sL F hw))]

theorem pt_mem_orb (F : Frame S.M) (n : ℕ) {c : W.Ec} (hc : c ∈ S.Oc)
    (x : Xi S.v (3 * (2 * n))) : pt S L F n c (liftX x) ∈ orb S L n := by
  rw [pt, S.rep_eq, map_mul, mul_smul]
  exact N.mem_orb F n (k := Tw.inl _) (W.Bc.mul_mem hc.1 (S.uL_mem_Bc F (liftX_dp x)))

theorem inner_orb {n : ℕ} {b : W.Ec} (hb : b ∈ S.VL (1 + 3 * (2 * n))) {i : L.Idx}
    (hi : i ∈ orb S L n) : (Tw.inl b : W.TB) ∈ L.innerAt i := by
  obtain ⟨k, hk, rfl⟩ := hi
  have h0 := S.conj_mem_VL' (k := 1 + 3 * (2 * n)) hk hb
  obtain ⟨g, hg, o, ho, e⟩ := S.conj_bL_VL S.F n h0
  have h1 : S.sL S.F g * o ∈ inn0 L := (inn0 L).mul_mem (N.inn_sL S.F hg) (N.inn_Os ho)
  exact mem_innerAt_smul₂ (k := k) (b := b) (y := S.F.bL W n) (e.symm ▸ h1)

theorem finite_orb {n : ℕ} {T : Finset W.Bc}
    (hT : ∀ x : W.Bc, ∃ t ∈ T, ((t⁻¹ * x : W.Bc) : W.Ec) ∈ S.VL (1 + 3 * (2 * n))) :
    Finite (orb S L n) ∧ Nat.card (orb S L n) ≤ 2 * T.card := by
  let r : Bool → W.Bc → W.TB := fun s t => ⟨ap s t, s⟩
  have hr : ∀ s t, r s t ∈ W.AmbB := fun s t => by
    cases s
    exacts [t.2, W.cEc_mem_Bc t.2]
  let f : Bool × T → orb S L n := fun p => ⟨_, r p.1 p.2, hr _ _, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, ⟨k, s⟩, hk, rfl⟩
    have hk' : ap s k ∈ W.Bc := by cases s; exacts [hk, W.cEc_mem_Bc hk]
    obtain ⟨t, ht, h⟩ := hT ⟨_, hk'⟩
    refine ⟨(s, ⟨t, ht⟩), Subtype.ext ?_⟩
    have h1 := fix_of_innerAt (N.inner_orb h (i := (Tw.inl (S.F.bL W n) : W.TB) • L.i₀)
      ⟨1, one_mem _, one_smul _ _⟩)
    have e : (⟨k, s⟩ : W.TB) = r s t * Tw.inl ((t⁻¹ * ⟨_, hk'⟩ : W.Bc) : W.Ec) :=
      Tw.ext (show k = ap s (t : W.Ec) * ap s ((t : W.Ec)⁻¹ * ap s k) by
        rw [← ap_mul, mul_inv_cancel_left, ap_ap]) (Bool.xor_false _).symm
    change r s t • _ = (⟨k, s⟩ : W.TB) • _
    rw [e, mul_smul (r s t), h1]
  refine ⟨Finite.of_surjective f hf, (Nat.card_le_card_of_surjective f hf).trans_eq ?_⟩
  rw [Nat.card_prod, Nat.card_eq_finsetCard]; simp

end NSite

end

end LayerExclusion.NL
end
