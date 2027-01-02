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

public import SuperApproximation.Cocycles.ModP

/-!
# Cocycles of the Levi reduction modulo large primes are coboundaries

In an ultraproduct of prime fields, the logarithms of the unipotent elements of the graph of
a cocycle span a Lie subalgebra of the semidirect product. By counting it is the graph of a
Lie cocycle, which is a coboundary by Whitehead's lemma.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Coc

open Finset Matrix Filter Module
open SuperApproximation (red)
open Shared (QMat QVec LieModel AffModel)
open Calculus.Ad (vec_eq_sum)
open StrongApprox hiding Mat
open StrongApprox.UP

noncomputable section

variable {W : UP}

/-! ### Transfer -/

section Transfer
variable {D n : ℕ}

theorem m_blk (a : ∀ i, Mx D (W.F i)) (s : ∀ i, Mx n (W.F i)) (c : ∀ i, Vec n (W.F i))
    (r : ∀ i, W.F i) :
    W.m _ (fun i => blk (a i) (s i) (c i) (r i)) = blk (W.m D a) (W.m n s) (W.v c) (W.π r) := by
  ext i j
  obtain ⟨i, rfl⟩ := (bidx D n).surjective i
  obtain ⟨j, rfl⟩ := (bidx D n).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [m_apply, v_apply, blk, of_apply, Equiv.symm_apply_apply, bent] <;>
    exact map_zero W.π

theorem m_blk1 (a : ∀ i, Mx D (W.F i)) (s : ∀ i, Mx n (W.F i)) (c : ∀ i, Vec n (W.F i)) :
    W.m _ (fun i => blk (a i) (s i) (c i) 1) = blk (W.m D a) (W.m n s) (W.v c) 1 := by
  rw [m_blk]; congr 1; exact map_one W.π

/-- The limit of a sequence of subspaces. -/
def limS (N : ∀ i, Submodule (W.F i) (Vec n (W.F i))) : Submodule W.K (Vec n W.K) where
  carrier := W.S fun i => N i
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨fun i => a i + b i, (ha.and hb).mono fun i h => add_mem h.1 h.2, (v_add a b).symm⟩
  zero_mem' := ⟨fun _ => 0, Eventually.of_forall fun i => zero_mem _, v_zero.symm⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := surj c
    exact ⟨fun i => c i • a i, ha.mono fun i h => Submodule.smul_mem _ _ h, (v_smul c a).symm⟩

theorem mem_limS {N : ∀ i, Submodule (W.F i) (Vec n (W.F i))} {a : ∀ i, Vec n (W.F i)} :
    W.v a ∈ limS N ↔ W.Ev fun i => a i ∈ N i := mem_S (W := W) (σ := Fin n) (a := a) (A := fun i => ((N i : Submodule _ _) : Set (Vec n (W.F i))))

theorem exists_lift_lin {σ τ : Type} [Fintype σ] (L : (σ → W.K) →ₗ[W.K] (τ → W.K)) :
    ∃ f, W.Lifts L f :=
  let ⟨φ, h⟩ := IsPoly.lin L; h ▸ exists_lift φ

theorem bd_limS (N : ∀ i, Submodule (W.F i) (Vec n (W.F i))) :
    W.Bnd (fun i => (N i : Set (Vec n (W.F i))).ncard) (finrank W.K (limS N)) := by
  obtain ⟨R, hR⟩ := (limS N).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let b := (Module.finBasis W.K (limS N)).equivFun
  let P := b.toLinearMap ∘ₗ R
  let Q := (limS N).subtype ∘ₗ b.symm.toLinearMap
  obtain ⟨f, hf⟩ := exists_lift_lin P
  obtain ⟨g, hg⟩ := exists_lift_lin Q
  have : W.Ev fun i => ∀ x ∈ (N i : Set _), g i (f i x) = x := ev_all fun x => ev_imp.1 fun hx => by
    rw [← v_eq, ← hg, ← hf]
    have := LinearMap.congr_fun hR ⟨W.v x, mem_limS.2 hx⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    simp [P, Q, this]
  refine (show W.Bnd (fun i => (Set.univ : Set (Fin (finrank W.K (limS N)) → W.F i)).ncard) _ by
    simpa using bd_card (W := W) fun _ => (Set.univ : Set (Fin (finrank W.K (limS N)) → W.F _))).of_le ?_
  exact this.mono fun i h => Set.ncard_le_ncard_of_injOn (f i) (fun _ _ => trivial)
    fun x hx y hy e => by rw [← h x hx, ← h y hy, e]

end Transfer

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω}

theorem m_fG (x : ∀ i, Vec M.𝔤.D (W.F i)) :
    W.m _ (fun i => fG M (x i)) = fk M W.K (W.v x) := by
  rw [← fG_eq]
  simp only [fG_apply, m_sum, m_smul]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  exact Matrix.ext fun a b => π_intCast _

theorem m_pj (a : ∀ i, Mx M.n (W.F i)) :
    W.m _ (fun i => pjG (dual M).a (dual M).b (a i)) = pjG (dual M).a (dual M).b (W.m _ a) := by
  simp only [pjG, m_sum, m_smul, m_trace, m_mul]
  refine sum_congr rfl fun k _ => ?_
  have e : ∀ z : Expansion.ZMat M.n, W.m _ (fun i => (Int.castRingHom (W.F i)).mapMatrix z) =
      (Int.castRingHom W.K).mapMatrix z := fun z => Matrix.ext fun a b => π_intCast _
  rw [e, e]

theorem hq₀ (M : AffModel q₀ d Ω) : q₀ ≠ 0 := Nat.one_le_iff_ne_zero.1 M.valid.1

theorem ev_ok : W.Ev fun i => Ok M (W.p i) := by
  filter_upwards [W.ev_gt q₀, W.ev_gt M.c] with i h1 h2
  exact ⟨(W.prime i).out, Nat.not_dvd_of_pos_of_lt M.valid.1 h1,
    Nat.not_dvd_of_pos_of_lt M.c_mem.1 h2⟩

/-! ### The graph in the limit -/

/-- A sequence of cocycles along an ultraproduct. -/
structure Seq (M : AffModel q₀ d Ω) (W : UP) where
  N : ∀ i, Submodule (W.F i) (Vec M.n (W.F i))
  z : ∀ i, Γ Ω → Vec M.n (W.F i)
  coc : W.Ev fun i => IsCoc M (W.p i) (N i) (z i)

namespace Seq
variable (C : Seq M W)

def G (i : ℕ) : Set (BM M (W.F i)) := Gr M (C.N i) (C.z i)

def NK : Submodule W.K (Vec M.n W.K) := limS C.N

theorem ev_grp : W.Ev fun i => MGrp (C.G i) := (ev_ok.and C.coc).mono fun _ h => h.2.grp h.1

theorem grp : MGrp (W.SM C.G) := mgrp_SM C.ev_grp

theorem rep {X : ∀ i, BM M (W.F i)} (hX : W.Ev fun i => X i ∈ C.G i) :
    ∃ g : ℕ → Γ Ω, W.Ev fun i => X i = blk (rA M _ (g i)) (rS M _ (g i)) (bC (X i)) 1 := by
  obtain ⟨g, hg⟩ := ev_ex (P := fun i g => X i = blk (rA M _ g) (rS M _ g) (bC (X i)) 1)
    (hX.mono fun i h => let ⟨g, e, _⟩ := ex_Gr h; ⟨g, e⟩)
  exact ⟨g, hg⟩

theorem good {X : BM M W.K} (hX : X ∈ W.SM C.G) : Good X := by
  obtain ⟨X, hX, rfl⟩ := hX
  obtain ⟨g, hg⟩ := C.rep hX
  rw [m_eq.2 hg, m_blk1]
  refine good_blk (aut_iff.2 ?_) (mem_envK_of_pj ?_) fun y => ?_
  · exact ev_ok.mono fun i (h : Ok M (W.p i)) => by
      rw [rA_eq h]; exact red_mem_autM h.mod.2 _ (M.int _) (M.aut _)
  · rw [← m_pj, ← map_nsmul]
    exact m_eq.2 (ev_ok.mono fun i h => rS_pj h _)
  · obtain ⟨y, rfl⟩ := v_surj y
    rw [← m_mulVec, ← m_fG, ← m_fG, ← m_mul, ← m_mul]
    exact m_eq.2 (ev_ok.mono fun i h => rS_fG h _ _)

theorem stab : Stab C.NK := stab_of fun g v hv => by
  obtain ⟨v, rfl⟩ := v_surj v
  rw [NK, mem_limS] at hv
  rw [← m_rd (hq₀ M) M.σ_int, ← m_mulVec, NK, mem_limS]
  exact (C.coc.and hv).mono fun i h => h.1.stab g _ h.2

/-! ### Logarithms -/

/-- The logarithms of the unipotent elements of the graph. -/
def lgS : Set (SV M W.K) := (fun X => dec (lg X)) '' W.SM fun i => unipM (C.G i)

def L : Submodule W.K (SV M W.K) := Submodule.span W.K C.lgS

theorem lgS_spec {a : SV M W.K} (ha : a ∈ C.lgS) : Nil a.1 ∧ ex (emb a) ∈ W.SM C.G := by
  obtain ⟨X, hX, rfl⟩ := ha
  obtain ⟨hX, hn⟩ := mem_unip.1 hX
  obtain ⟨h1, h2⟩ := (C.good hX).unip hn
  exact ⟨h1, by rw [h2, ex_lg hn]; exact hX⟩

theorem mem_lgS {a : SV M W.K} (ha : Nil a.1) (h : ex (emb a) ∈ W.SM C.G) : a ∈ C.lgS :=
  ⟨_, mem_unip.2 ⟨h, ex_sub_pow (emb_pow ha)⟩, by simp only [lg_ex (emb_pow ha), dec_emb]⟩

theorem conj_lgS {X X' : BM M W.K} (hX : X ∈ W.SM C.G) (hX' : X' ∈ W.SM C.G) (h : X * X' = 1)
    {a : SV M W.K} (ha : a ∈ C.lgS) : sadj (bA X) (bS X) (bC X) a ∈ C.lgS := by
  obtain ⟨h1, h2⟩ := C.lgS_spec ha
  refine C.mem_lgS (h1.conj (C.good hX).aut.toIsHom ((C.good hX).inv (C.good hX') h).1).1 ?_
  rw [← (C.good hX).conj (C.good hX') h, ex_conj h]
  exact normM_self C.grp _ hX _ h _ h2

/-- The adjoint action as a linear map. -/
def sadjL (X : BM M W.K) : SV M W.K →ₗ[W.K] SV M W.K :=
  dec ∘ₗ LinearMap.mulRight W.K X⁻¹ ∘ₗ LinearMap.mulLeft W.K X ∘ₗ emb

theorem conj_L {X X' : BM M W.K} (hX : X ∈ W.SM C.G) (hX' : X' ∈ W.SM C.G) (h : X * X' = 1) :
    ∀ a ∈ C.L, sadj (bA X) (bS X) (bC X) a ∈ C.L := by
  have e : ∀ a, sadjL X a = sadj (bA X) (bS X) (bC X) a := fun a => by
    change dec (X * emb a * X⁻¹) = _
    rw [inv_eq_right_inv h, (C.good hX).conj (C.good hX') h, dec_emb]
  intro a ha
  rw [← e]
  refine (Submodule.span_le (p := C.L.comap (sadjL X))).2 (fun b hb => ?_) ha
  rw [SetLike.mem_coe, Submodule.mem_comap, e]
  exact Submodule.subset_span (C.conj_lgS hX hX' h hb)

theorem br_lgS {a b : SV M W.K} (ha : a ∈ C.lgS) (hb : b ∈ C.L) : sbr a b ∈ C.L := by
  obtain ⟨h1, h2⟩ := C.lgS_spec ha
  have hx := emb_pow h1
  have h3 : ex (-emb a) ∈ W.SM C.G := by
    obtain ⟨Y, hY, e⟩ := C.grp.inv _ h2
    rwa [inv_unique (ex_mul_neg hx) e]
  have := cm_mem hx (C.L.map emb) (v := emb b) fun t => by
    have e : ex (emb a) ^ t * ex (-emb a) ^ t = 1 := by
      rw [← ex_nsmul hx, ← ex_nsmul (neg_pow_D hx), smul_neg]; exact ex_mul_neg (smul_pow_D hx _)
    have p1 := MGrp_pow C.grp h2 t
    have p2 := MGrp_pow C.grp h3 t
    rw [(C.good p1).conj (C.good p2) e]
    exact ⟨_, C.conj_L p1 p2 e b hb, rfl⟩
  obtain ⟨w, hw, e⟩ := this
  rw [← emb_sbr] at e; rwa [← emb_inj e]

def sbrL : SV M W.K →ₗ[W.K] SV M W.K →ₗ[W.K] SV M W.K :=
  LinearMap.mk₂ W.K sbr (fun _ _ _ => by ext <;> simp [sbr, add_mulVec, mulVec_add] <;> abel)
    (fun _ _ _ => by ext <;> simp [sbr, smul_mulVec, mulVec_smul, mul_sub])
    (fun _ _ _ => by ext <;> simp [sbr, add_mulVec, mulVec_add] <;> abel)
    (fun _ _ _ => by ext <;> simp [sbr, smul_mulVec, mulVec_smul, mul_sub])

theorem br_L : ∀ a ∈ C.L, ∀ b ∈ C.L, sbr a b ∈ C.L := fun a ha b hb =>
  bilin_mem_span sbrL (fun a ha b hb => C.br_lgS ha (Submodule.subset_span hb)) ha hb

/-! ### Surjectivity -/

def H (M : AffModel q₀ d Ω) (W : UP) (i : ℕ) : Set (Mx M.𝔤.D (W.F i)) := Set.range (rA M (W.p i))

theorem ev_pair : W.Ev fun i => PairM M.𝔤 (e := 1) (H M W i) (H M W i) :=
  (W.ev_large ((denseRep_of M.toModel).large (hq₀ M))).mono fun i h =>
    PairM.self (idemM_one _ _) (mgrp_range _) (by rintro _ ⟨g, rfl⟩; exact mem_autEM_one (h.aut g))
      h.spans

theorem lift {x : Vec M.𝔤.D W.K} (hx : x ∈ logs (H M W)) :
    ∃ u, ((M.B.factorial : W.K) • x, u) ∈ C.lgS := by
  obtain ⟨he, -, hG, -⟩ := pair_up (ev_pair (M := M) (W := W))
  obtain ⟨hx, hE, -⟩ := logs_spec he hG hx
  obtain ⟨a, ha, e⟩ := hE
  obtain ⟨g, hg⟩ := ev_ex (P := fun i g => rA M _ g = a i) ha
  have ha' : (W.m _ a - 1) ^ M.𝔤.D = 0 := e ▸ ex_sub_pow hx
  let k := M.B.factorial
  let Y : ∀ i, BM M (W.F i) := fun i => blk (rA M _ (g i ^ k)) (rS M _ (g i ^ k)) (C.z i (g i ^ k)) 1
  have hY : W.m _ Y ∈ W.SM fun i => unipM (C.G i) := ⟨Y, by
    filter_upwards [ev_ok (M := M), W.ev_gt (M.𝔤.D + (M.n + 1)), hg, nil_iff.1 ha'] with i h1 h2 h3 h4
    exact ⟨mem_Gr _, lift_unip h1 h2.le (h3 ▸ h4) _⟩, rfl⟩
  obtain ⟨hY1, hY2⟩ := mem_unip.1 hY
  obtain ⟨-, h3⟩ := (C.good hY1).unip hY2
  refine ⟨(dec (lg (W.m _ Y))).2, _, hY, ?_⟩
  have h4 : bA (W.m _ Y) = E ((k : W.K) • x) := by
    simp only [Y, m_blk1, bA_blk, map_pow, m_pow, hx.nsmul, ← e]
    rw [m_eq.2 hg]
  obtain ⟨c, hc⟩ := ex_emb (a := dec (lg (W.m _ Y))) ((C.good hY1).unip hY2).1
  rw [h3, ex_lg hY2] at hc
  have h5 : (dec (lg (W.m _ Y))).1 = (k : W.K) • x := by
    rw [hc, bA_blk] at h4
    rw [← ((C.good hY1).unip hY2).1.lg, h4, (hx.smul (k : W.K)).lg]
  exact Prod.ext h5 rfl

theorem onto (x : Vec M.𝔤.D W.K) : ∃ u, (x, u) ∈ C.L := by
  obtain ⟨he, -, hG, hH, hn, hsp⟩ := pair_up (ev_pair (M := M) (W := W))
  have hC := crit_iff.2 ((W.ev_large ((denseRep_of M.toModel).large (hq₀ M))).mono fun i h => h.crit)
  have := core_up he (ev_pair.mono fun _ h => h.grpH) hG hH hn hsp hC x
  rw [m_one', one_mulVec] at this
  have hle : Submodule.span W.K (logs (H M W)) ≤ C.L.map (LinearMap.fst W.K _ _) :=
    Submodule.span_le.2 fun x hx => by
      obtain ⟨u, hu⟩ := C.lift hx
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))).1
        ⟨_, Submodule.subset_span hu, rfl⟩
  obtain ⟨⟨x, u⟩, hu, rfl⟩ := hle this
  exact ⟨u, hu⟩

/-! ### The kernel -/

theorem le_L {u : Vec M.n W.K} (hu : u ∈ C.NK) : ((0 : Vec M.𝔤.D W.K), u) ∈ C.L := by
  obtain ⟨u, rfl⟩ := v_surj u
  rw [NK, mem_limS] at hu
  have h0 : Nil (𝔤 := M.𝔤) (0 : Vec M.𝔤.D W.K) := by
    rw [Nil, map_zero]; exact pow_D IsNilpotent.zero
  obtain ⟨c, hc⟩ := ex_emb (a := ((0 : Vec M.𝔤.D W.K), W.v u)) h0
  have hc' : c = W.v u := by
    have hE : 1 < M.𝔤.D + (M.n + 1) := by have := M.n_pos; omega
    have h2 : emb ((0 : Vec M.𝔤.D W.K), W.v u) ^ 2 = 0 := by
      rw [emb_apply]; simp only [map_zero]; exact blk_pow_zero _ 0
    have : ex (emb ((0 : Vec M.𝔤.D W.K), W.v u)) = 1 + emb (0, W.v u) := by
      rw [ex, ← sum_subset (range_subset_range.2 hE) fun i _ hi => by
        rw [pow_eq_zero_of_le (not_lt.1 (mt mem_range.2 hi)) h2, smul_zero]]
      simp [sum_range_succ]
    rw [this, emb_apply, ← blk_one, blk_add] at hc
    simpa using (blk_ext hc).2.2.1.symm
  subst hc'
  refine Submodule.subset_span (C.mem_lgS h0 ?_)
  rw [hc]
  simp only [E_zero, map_zero, ex_zero]
  refine ⟨fun i => blk 1 1 (u i) 1, (C.coc.and hu).mono fun i h => ⟨1, u i, ?_, by simp⟩, ?_⟩
  · exact sub_mem h.2 (h.1.ker 1 (one_mem _))
  · rw [m_blk1, m_one', m_one']

theorem bd_H : W.Bnd (fun i => (H M W i).ncard) M.𝔤.D := by
  obtain ⟨he, hG, hA, -⟩ := pair_up (ev_pair (M := M) (W := W))
  refine (bd_mat (d := finrank W.K (Idem.sp (W.m M.𝔤.D fun _ => 1))) ?_).mono ?_
  · have : fl '' W.SM (H M W) = cs (W.SM (H M W)) :=
      Set.ext fun x => ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun h => ⟨ufl x, h, rfl⟩⟩
    rw [this]; exact mdim_autE he hG hA
  · simpa using Submodule.finrank_le (Idem.sp (W.m M.𝔤.D fun _ => 1))

theorem bd_G : W.Bnd (fun i => (C.G i).ncard) (M.𝔤.D + finrank W.K C.NK) :=
  ((bd_H (M := M)).mul (((Bnd.const (d := 0) M.B).mul (bd_limS C.N)).mono (Nat.zero_add _).le)).of_le
    ((ev_ok.and C.coc).mono fun _ h => h.2.card h.1)

theorem lt_rank {u : Vec M.n W.K} (hu : ((0 : Vec M.𝔤.D W.K), u) ∈ C.L) (hn : u ∉ C.NK) :
    M.𝔤.D + finrank W.K C.NK < finrank W.K C.L := by
  let π : C.L →ₗ[W.K] Vec M.𝔤.D W.K := LinearMap.fst W.K _ _ ∘ₗ C.L.subtype
  have h1 := π.finrank_range_add_finrank_ker
  have h2 : LinearMap.range π = ⊤ := LinearMap.range_eq_top.2 fun x =>
    let ⟨u, hu⟩ := C.onto x; ⟨⟨(x, u), hu⟩, rfl⟩
  rw [h2, finrank_top, finrank_fin_fun] at h1
  let T : Submodule W.K (Vec M.n W.K) := C.L.comap (LinearMap.inr W.K _ _)
  have h3 : C.NK < T := lt_of_le_of_ne (fun v hv => C.le_L hv) fun e => hn (e ▸ hu)
  have h4 := Submodule.finrank_lt_finrank_of_lt h3
  let ι : T →ₗ[W.K] LinearMap.ker π :=
    LinearMap.codRestrict _ ((LinearMap.inr W.K _ _ ∘ₗ T.subtype).codRestrict C.L fun v => v.2)
      fun v => rfl
  have h5 := LinearMap.finrank_le_finrank_of_injective (f := ι) fun v w e =>
    Subtype.ext (congrArg (fun t : LinearMap.ker π => (t : SV M W.K).2) e)
  omega

theorem ker (u : Vec M.n W.K) (hu : ((0 : Vec M.𝔤.D W.K), u) ∈ C.L) : u ∈ C.NK := by
  by_contra hn
  have hlt := C.lt_rank hu hn
  obtain ⟨y, hy, hli⟩ := exists_basis_sub (S := C.lgS) (T := C.L) rfl
  have hnil : ∀ i, (ex (emb (y i)) - 1) ^ (M.𝔤.D + (M.n + 1)) = 0 := fun i =>
    ex_sub_pow (emb_pow (C.lgS_spec (hy i)).1)
  choose a ha e using fun i => (C.lgS_spec (hy i)).2
  have hnil' : ∀ i, (W.m _ (a i) - 1) ^ (M.𝔤.D + (M.n + 1)) = 0 := fun i => e i ▸ hnil i
  have hlg : ∀ i, lg (W.m _ (a i)) = emb (y i) := fun i => by
    rw [e, lg_ex (emb_pow (C.lgS_spec (hy i)).1)]
  obtain ⟨hpoly, hdim⟩ := not_dimLt_exProd (y := fun i => lg (W.m _ (a i)))
    (by simp only [hlg]; exact hli.map' emb (LinearMap.ker_eq_bot.2 emb_inj))
    fun i => lg_pow (hnil' i)
  obtain ⟨c, hc⟩ := ge_of_image (g := fun n t => fl (exProd (fun i => lg (a i n)) t))
    (fun t => by
      change fl _ = fl (W.m _ fun n => exProd (fun i => lg (a i n)) (t n))
      rw [m_exProd fun i n => lg (a i n)]; simp only [m_lg]) hpoly hdim
  have hmem : W.Ev fun n => ∀ i, a i n ∈ C.G n ∧
      ∀ k : ℕ, ex ((k : W.F n) • lg (a i n)) = a i n ^ k :=
    eventually_all.2 fun i => (ha i).and (ev_ex_pow (hnil' i))
  obtain ⟨n, hc, hlt, hmem, hG⟩ := (hc.and (((C.bd_G.mono (Nat.le_sub_one_of_lt hlt)).lt c).and
    (hmem.and C.ev_grp))).exists
  rw [Nat.sub_add_cancel (by omega)] at hlt
  have h2 : (Set.range fun t => fl (exProd (fun i => lg (a i n)) t)).ncard ≤ (C.G n).ncard := by
    rw [show (fun t => fl (exProd (fun i => lg (a i n)) t)) =
      fl ∘ exProd (fun i => lg (a i n)) from rfl, Set.range_comp,
      Set.ncard_image_of_injective _ fl_inj]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨t, rfl⟩
    refine exProd_mem hG fun i => ?_
    rw [← ZMod.natCast_zmod_val (t i), (hmem i).2]
    exact MGrp_pow hG (hmem i).1 _
  exact absurd (hc.trans (Nat.mul_le_mul_left c h2)) (not_le.2 hlt)

theorem main : W.Ev fun i => ∃ w, ∀ g, C.z i g - (rS M _ g - 1) *ᵥ w ∈ C.N i := by
  obtain ⟨w, hw⟩ := whitehead C.stab C.L C.onto C.ker C.br_L
  obtain ⟨w, rfl⟩ := v_surj w
  have : W.Ev fun i => ∀ X ∈ C.G i, bC X - (bS X - 1) *ᵥ w i ∈ C.N i := ev_allM fun X hX => by
    obtain ⟨X', hX', e⟩ := C.grp.inv _ hX
    have := mem_of_sadj C.stab C.onto hw ((C.good hX).inv (C.good hX') e).1 (C.good hX).mem
      (C.good hX).hom (C.conj_L hX hX' e)
    rwa [show bS (W.m _ X) = W.m _ fun i => bS (X i) from rfl,
      show bC (W.m _ X) = W.v fun i => bC (X i) from rfl, ← m_one', ← m_sub, ← m_mulVec, ← v_sub,
      NK, mem_limS] at this
  exact this.mono fun i h => ⟨w i, fun g => by simpa using h _ (mem_Gr g)⟩

end Seq

end

end ProductTheory.Coc

open ProductTheory.Coc StrongApprox StrongApprox.UP in
theorem ProductTheory.cocycle : Shared.CocycleC := fun q₀ d Ω M => by
  obtain ⟨p₀, h⟩ := large_of_up (P := fun p => Ok M p →
    ∀ (N : Submodule (ZMod p) (Vec M.n (ZMod p))) (z : Γ Ω → Vec M.n (ZMod p)), IsCoc M p N z →
      ∃ w, ∀ g, z g - (rS M p g - 1).mulVec w ∈ N) fun W =>
    ev_imp.1 fun _ => ev_all fun N => ev_all fun z => ev_imp.1 fun h => Seq.main ⟨N, z, h⟩
  refine ⟨max p₀ M.c, fun p hp hq hlt N hN z hz hz' => ?_⟩
  have hok : Ok M p := ⟨hp, hq, Nat.not_dvd_of_pos_of_lt M.c_mem.1 (by omega)⟩
  simp only [← rS_eq hok] at hN hz' ⊢
  exact h p hp (by omega) hok N z ⟨hN, hz, hz'⟩
