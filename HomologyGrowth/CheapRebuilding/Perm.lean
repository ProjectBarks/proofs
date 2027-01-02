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

public import HomologyGrowth.CheapRebuilding.Lists

@[expose] public section

/-!
# Restriction and finiteness criteria
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
open Shared

variable {B : Type} {G H : Type} [Group G] [Group H]

/-- Restriction of an action along a homomorphism. -/
def Act.res (A : Act G B) (φ : H →* G) : Act H B :=
  ⟨fun h => A.sm (φ h), fun b => by rw [map_one, A.one], fun g h b => by rw [map_mul, A.mul]⟩

namespace Cx

/-- Restriction of a complex along a homomorphism. -/
abbrev res (X : Cx G) (φ : H →* G) : Cx H := ⟨X.B, X.A.res φ, X.deg, X.d⟩

variable {X : Cx G}

theorem Good.res (hX : X.Good) (φ : H →* G) : (X.res φ).Good :=
  ⟨hX.cx, fun h => hX.inv (φ h), fun h => hX.eqv (φ h)⟩

theorem fin_res (φ : H →* G) (h : X.Fin') {J : Type} [Finite J] (t : J → G)
    (ht : ∀ g, ∃ j h, g = φ h * t j) : (X.res φ).Fin' := by
  have : Finite X.A.Orb := h
  refine Act.finite_orb _ (fun x : X.A.Orb × J => X.A.sm (t x.2) (X.A.out x.1)) fun b => ?_
  obtain ⟨j, h, e⟩ := ht (X.A.tr b)
  refine ⟨(X.A.orb b, j), h, ?_⟩
  change X.A.sm (φ h) (X.A.sm (t j) _) = b
  rw [← X.A.mul, ← e, X.A.sm_tr]

theorem Res.res {n : ℕ} (hX : X.Res n) (φ : H →* G) (hφ : Function.Injective φ)
    (fin : (X.res φ).Fin') : (X.res φ).Res n :=
  ⟨hX.good.res φ, fun b hb h e => hφ ((hX.free b hb _ e).trans (map_one φ).symm), hX.aug, fin,
    hX.top, hX.ex⟩

theorem fin_res_surj (φ : H →* G) (hφ : Function.Surjective φ) (h : X.Fin') :
    (X.res φ).Fin' := fin_res φ h (fun _ : Unit => 1) fun g => by
  obtain ⟨h, rfl⟩ := hφ g; exact ⟨(), h, (mul_one _).symm⟩

theorem fin_res_sub (K : Subgroup G) [K.FiniteIndex] (h : X.Fin') : (X.res K.subtype).Fin' :=
  fin_res K.subtype h (fun q : G ⧸ K => q.out⁻¹) fun g => by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K g⁻¹
    refine ⟨((g⁻¹ : G) : G ⧸ K), k, ?_⟩
    rw [e]; simp

theorem FP.iso (e : G ≃* H) (h : FP G) : FP H := fun n => by
  obtain ⟨X, hX⟩ := h n
  exact ⟨_, hX.res e.symm.toMonoidHom e.symm.injective (fin_res_surj _ e.symm.surjective hX.fin)⟩

theorem FP.sub (K : Subgroup G) [K.FiniteIndex] (h : FP G) : FP K := fun n => by
  obtain ⟨X, hX⟩ := h n
  exact ⟨_, hX.res K.subtype K.subtype_injective (fin_res_sub K hX.fin)⟩

theorem FP.congr {K L : Subgroup G} (e : K = L) (h : FP K) : FP L := e ▸ h

end Cx

open Cx

/-- Finiteness of the truncated bar complex on a finite set. -/
theorem fin_bar {α : Type} [Finite α] (A : Act G α) (n : ℕ) :
    ((lcplx_univ A).subC.and (SubC.top (lcx_good A) n)).cx.Fin' := by
  have : Finite {l : List α // l.length ≤ n} := List.finite_length_le α n
  exact SubC.fin _ (fun l : {l : List α // l.length ≤ n} => l.1) fun l hl =>
    ⟨⟨l, hl.2⟩, 1, (lcx A).A.one l⟩

theorem res_bar {α : Type} [Finite α] (A : Act G α) (a : α) (n : ℕ)
    (hst : ∀ l : List α, l ≠ [] → FP ((lcx A).A.stab l)) : ∃ Y : Cx G, Y.Res n := by
  let hp := (lcplx_univ A).subC.and (SubC.top (lcx_good A) n)
  refine fp_of_cx (hp.good (lcx_good A)) (hp.aug (lcx_aug A)) (fin_bar A n)
    (fun r hr => hp.exAt fun z hz _ hd => ?_) fun b hb _ => ?_
  · obtain ⟨c, hc, e⟩ := acyc_univ a n r hr z (mem_chains.2 (Supp.mono hz fun _ h => ⟨trivial, h⟩)) hd
    have hc' : Hm List.length (r + 1) c := (mem_chains.1 hc).mono fun _ h => h.2
    exact ⟨c, hc', Supp.mono hc' fun _ h => ⟨trivial, by change List.length _ ≤ n; omega⟩, e⟩
  · rw [hp.stab_eq]; exact hst b.1 fun e => hb (by change List.length b.1 = 0; rw [e]; rfl)

theorem fp_finite [Finite G] : FP G := fun n => by
  let hp := (lcplx_univ (Act.of G G)).subC.and (SubC.top (lcx_good _) n)
  refine ⟨hp.cx, hp.good (lcx_good _), fun b hb g e => ?_, hp.aug (lcx_aug _), fin_bar _ n,
    fun b => b.2.2, fun r hr => hp.exAt fun z hz _ hd => ?_⟩
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil b.1 fun e => hb (by change b.1.length = 0; simp [e])
    have := (mem_lcx_stab _ b.1 g).1 ((hp.stab_eq b).le e) a ha
    simpa [Act.of] using this
  · obtain ⟨c, hc, e⟩ := acyc_univ (1 : G) n r hr z
      (mem_chains.2 (Supp.mono hz fun _ h => ⟨trivial, h⟩)) hd
    have hc' : Hm List.length (r + 1) c := (mem_chains.1 hc).mono fun _ h => h.2
    exact ⟨c, hc', Supp.mono hc' fun _ h => ⟨trivial, by change List.length _ ≤ n; omega⟩, e⟩

theorem fp_bot : FP (⊥ : Subgroup G) := fp_finite

/-- Conjugation isomorphism. -/
def conjEquiv (K : Subgroup G) (g : G) : K ≃* K.map (MulAut.conj g).toMonoidHom :=
  K.equivMapOfInjective _ (MulAut.conj g).injective

theorem FP.conj {K : Subgroup G} (h : FP K) (g : G) : FP (K.map (MulAut.conj g).toMonoidHom) :=
  h.iso (conjEquiv K g)

theorem FP.of_le {K L : Subgroup G} (hle : L ≤ K) (hK : FP K) (hfi : L.relIndex K ≠ 0) : FP L := by
  have : (L.subgroupOf K).FiniteIndex := ⟨hfi⟩
  exact (hK.sub (L.subgroupOf K)).iso (Subgroup.subgroupOfEquivOfLe hle)

theorem fp_over (K : Subgroup G) [K.FiniteIndex] (h : FP K) : FP G := fun n => by
  refine res_bar (Act.of G (G ⧸ K)) ((1 : G) : G ⧸ K) n fun l hl => ?_
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil l hl
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hle : (lcx (Act.of G (G ⧸ K))).A.stab l ≤ K.map (MulAut.conj g).toMonoidHom := fun x hx => by
    have := (mem_lcx_stab _ l x).1 hx _ hq
    change ((x * g : G) : G ⧸ K) = g at this
    refine ⟨g⁻¹ * x * g, ?_, by simp [mul_assoc]⟩
    have := K.inv_mem (QuotientGroup.eq.1 this)
    simpa [mul_assoc] using this
  refine FP.of_le hle (FP.conj h g) ?_
  have : ((lcx (Act.of G (G ⧸ K))).A.stab l).FiniteIndex := by
    constructor
    rw [Subgroup.index]
    -- the orbit injects into lists of the same length
    have : Finite {l' : List (G ⧸ K) // l'.length = l.length} := List.finite_length_eq _ _
    let F : G ⧸ (lcx (Act.of G (G ⧸ K))).A.stab l → {l' : List (G ⧸ K) // l'.length = l.length} :=
      Quotient.lift (fun x => ⟨l.map (x • ·), List.length_map _⟩) fun x y hxy => by
        have hxy' := QuotientGroup.leftRel_apply.1 hxy
        apply Subtype.ext
        change l.map (x • ·) = l.map (y • ·)
        refine List.map_congr_left fun a ha => ?_
        have : (x⁻¹ * y) • a = a := (mem_lcx_stab _ l _).1 hxy' a ha
        conv_lhs => rw [← this]
        simp [mul_smul]
    have : Finite (G ⧸ (lcx (Act.of G (G ⧸ K))).A.stab l) := Finite.of_injective F fun u v => by
      induction u using QuotientGroup.induction_on with | H x => ?_
      induction v using QuotientGroup.induction_on with | H y => ?_
      intro e
      have e' : l.map (x • ·) = l.map (y • ·) := congrArg Subtype.val e
      refine QuotientGroup.eq.2 ((mem_lcx_stab _ l _).2 fun a ha => ?_)
      change (x⁻¹ * y) • a = a
      rw [mul_smul, ← List.map_inj_left.1 e' a ha, inv_smul_smul]
    exact Nat.card_pos.ne'
  exact fun e => Subgroup.FiniteIndex.index_ne_zero (H := (lcx (Act.of G (G ⧸ K))).A.stab l) (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.relIndex_dvd_index_of_le hle))

theorem stab_res_mk (N : Subgroup G) [N.Normal] {X : Cx (G ⧸ N)} (hF : X.Free) {b : X.B}
    (hb : X.deg b ≠ 0) : (X.res (QuotientGroup.mk' N)).A.stab b = N := by
  ext g
  change X.A.sm (g : G ⧸ N) b = b ↔ _
  constructor
  · intro e; exact (QuotientGroup.eq_one_iff g).1 (hF b hb _ e)
  · intro hg; rw [(QuotientGroup.eq_one_iff g).2 hg, X.A.one]

theorem fp_ext (N : Subgroup G) [N.Normal] (hN : FP N) (hQ : FP (G ⧸ N)) : FP G := fun n => by
  obtain ⟨X, hX⟩ := hQ n
  exact fp_of_cx (hX.good.res _) hX.aug
    (fin_res_surj (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hX.fin) hX.ex
    fun b hb _ => (stab_res_mk N hX.free hb).symm ▸ hN

/-! ### Brown's criteria for list complexes -/

theorem fp_lfilt {α : Type} (A : Act G α) (C : ℕ → Set (List α)) (mono : Monotone C)
    (hC : ∀ i, LCplx A (C i))
    (fin : ∀ i r, ∃ R : Finset (List α), ∀ l ∈ C i, l.length = r → ∃ g, l.map (A.sm g) ∈ R)
    (hst : ∀ i, ∀ l ∈ C i, l ≠ [] → FP ((lcx A).A.stab l))
    (kill : ∀ i r, ∃ j, ∀ z ∈ chains (C i) r, bd α z = 0 →
      ∃ c ∈ chains (C j) (r + 1), bd α c = z) : FP G := by
  let U : LCplx A (⋃ i, C i) := ⟨Set.mem_iUnion.2 ⟨0, (hC 0).nil⟩, fun l hl k hk => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hl; exact Set.mem_iUnion.2 ⟨i, (hC i).face l hi k hk⟩,
    fun g l hl => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hl; exact Set.mem_iUnion.2 ⟨i, (hC i).inv g l hi⟩⟩
  let hp := U.subC
  have hU := hp.good (lcx_good A)
  have out : ∀ i r (z : Ch hp.cx.B), hp.cx.Hm r z → Supp (fun b => b.1 ∈ C i) z →
      hp.inc z ∈ chains (C i) r := fun i r z hz hs =>
    mem_chains.2 (supp_push _ (Supp.and hs hz) fun _ h => h)
  have inn : ∀ i r (c : Ch (List α)), c ∈ chains (C i) r →
      hp.cx.Hm r (hp.prj c) ∧ Supp (fun b => b.1 ∈ C i) (hp.prj c) ∧ hp.inc (hp.prj c) = c :=
    fun i r c hc => ⟨hp.hm_prj ((mem_chains.1 hc).mono fun _ h => h.2),
      (supp_pull Subtype.val_injective (mem_chains.1 hc)).mono fun _ h => h.1,
      hp.inc_prj ((mem_chains.1 hc).mono fun _ h => Set.mem_iUnion.2 ⟨i, h.1⟩)⟩
  refine fp_of_filt hU (hp.aug (lcx_aug A)) (fun i b => b.1 ∈ C i) (fun i => ⟨
    fun g b hb => (hC i).inv g _ hb,
    fun b hb => supp_pull Subtype.val_injective ((hC i).subC.cl _ hb |> fun h => by
      change Supp (· ∈ C i) (bd α (push Subtype.val (bs b))); rwa [push_single]),
    fun b hb => (hC i).subC.zero _ hb⟩) (fun k l hkl b hb => mono hkl hb)
    (fun b => Set.mem_iUnion.1 b.2) (fun i n => ?_) (fun b hb => ?_) fun i r => ?_
  · choose R hR using fin i
    refine ⟨((Finset.range (n + 1)).biUnion R).subtype _, fun b hb hbn => ?_⟩
    obtain ⟨g, hg⟩ := hR _ b.1 hb rfl
    refine ⟨hp.cx.A.sm g b, Finset.mem_subtype.2 (Finset.mem_biUnion.2
      ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le hbn), hg⟩), g⁻¹, hp.cx.A.sm_inv' g b⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 b.2
    rw [hp.stab_eq]
    exact hst i b.1 hi fun e => hb (by change List.length b.1 = 0; rw [e]; rfl)
  · obtain ⟨j, hj⟩ := kill i r
    refine ⟨j, fun z hz hs hd => ?_⟩
    obtain ⟨c, hc, e⟩ := hj _ (out i r z hz hs) (hp.d_eq_zero hd)
    obtain ⟨a1, a2, a3⟩ := inn j _ c hc
    exact ⟨_, a1, a2, hp.inj (by rw [hp.inc_d, a3]; exact e)⟩

theorem fp_bar (h : BarFilt G) : FP G := by
  obtain ⟨C, mono, nil, face, inv, fin, kill⟩ := h
  refine fp_lfilt (Act.of G G) C mono (fun i => ⟨mono (Nat.zero_le i) nil, face i, inv i⟩) fin
    (fun i l _ hl => ?_) kill
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
  refine FP.congr (K := ⊥) (Eq.symm (eq_bot_iff.2 fun g hg => ?_)) fp_bot
  simpa [Act.of] using (mem_lcx_stab _ l g).1 hg a ha

theorem fp_model (h : FinModel G) : FP G := by
  obtain ⟨α, _, _, P, mono, act, coc, fin, kill⟩ := h
  refine fp_lfilt (Act.of G α) (fun i => ordC (P i))
    (fun i j hij l hl => ⟨hl.1, fun a ha => mono hij (hl.2 a ha)⟩) (fun i => lcplx_ord (act i))
    coc (fun i l hl hne => ?_) fun i r => ?_
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hne
    have := fin i a (hl.2 a ha)
    have : Finite ((lcx (Act.of G α)).A.stab l) :=
      Finite.of_injective (Subgroup.inclusion (K := MulAction.stabilizer G a)
        fun g hg => (mem_lcx_stab (Act.of G α) l g).1 hg a ha) (Subgroup.inclusion_injective _)
    exact fp_finite
  · obtain ⟨j, -, hj⟩ := kill (r + 1) i
    exact ⟨j, hj r (Nat.lt_succ_self r)⟩

theorem fp_act {α : Type} [PartialOrder α] [MulAction G α] (P : Set α) (act : PosetAct G P)
    (coc : Cocompact G P) (hac : ∀ k, Acyc (ordC P) k)
    (hst : ∀ l ∈ ordC P, l ≠ [] → FP (stabL G l)) : FP G :=
  fp_lfilt (Act.of G α) (fun _ => ordC P) monotone_const (fun _ => lcplx_ord act) (fun _ => coc)
    (fun _ l hl hne => FP.congr (lcx_stab_eq l).symm (hst l hl hne))
    fun _ r => ⟨0, hac (r + 1) r (Nat.lt_succ_self r)⟩

end
end CheapRebuilding
