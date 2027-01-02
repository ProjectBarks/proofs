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

public import ThinPart.Shared.Tr.Mod

@[expose] public section

set_option linter.all false

/-!
# Highest weight vectors and transfer between modules
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tr

open Module Finset Matrix ThinPart LieArith LieArith.Cv
open Shared.Tor (cst ev_cst)
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Combinatorics -/

/-- The simple root `j` in fundamental weight coordinates. -/
def al (S : RSys) (j : Fin S.r) : Fin S.r → ℤ := fw S (S.A (S.s j))

/-- The height of a weight. -/
def ht (S : RSys) (lam : Fin S.r → ℤ) : ℤ := lam ⬝ᵥ μ0 S

theorem ht_add (S : RSys) (a b : Fin S.r → ℤ) : ht S (a + b) = ht S a + ht S b :=
  add_dotProduct _ _ _
theorem ht_sub (S : RSys) (a b : Fin S.r → ℤ) : ht S (a - b) = ht S a - ht S b :=
  sub_dotProduct _ _ _
theorem ht_al_pos (S : RSys) (j : Fin S.r) : 0 < ht S (al S j) := by
  rw [ht, al, fw_dot]; exact dg_μ0_pos.2 (by simp)

theorem H_s (S : RSys) (j : Fin S.r) : S.C *ᵥ Pi.single j 1 = S.cor (S.s j) := by
  rw [RSys.cor, S.co_s]

theorem dg_s (S : RSys) (j : Fin S.r) (i : Fin S.m) : dg S (Pi.single j 1) i = fw S (S.A i) j := by
  have := fw_dot S (S.A i) (Pi.single j 1)
  rw [dotProduct_single, mul_one] at this; exact this.symm

variable {X : Dat} {F : Type} [Field F] [CharZero F] (P : Rep X F)
  {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Simple coroot, raising and lowering vectors. -/
abbrev hS (j : Fin X.S.r) : Vec X.D F := P.H (Pi.single j 1)
abbrev eS (j : Fin X.S.r) : Vec X.D F := P.R.e (X.S.s j)
abbrev fS (j : Fin X.S.r) : Vec X.D F := P.R.e (X.S.neg (X.S.s j))

theorem br_H_e (μ : Fin X.S.r → ℤ) (i : Fin X.S.m) :
    br P.c (P.H μ) (P.R.e i) = (dg X.S μ i : F) • P.R.e i := by
  rw [Rep.H, P.R.br_cart_e, ev_cst]; rfl

theorem br_eS_fS (j : Fin X.S.r) : br P.c (eS P j) (fS P j) = hS P j := by
  rw [eS, fS, P.R.br_opp, hS, Rep.H, H_s]

theorem br_eS_fS_ne (hS' : Sgn X.S) {i j : Fin X.S.r} (h : i ≠ j) :
    br P.c (eS P i) (fS P j) = 0 := by
  refine P.R.br_e_e_eq_zero P.hc (fun e => h (X.S.s_inj ?_)) fun l e => ?_
  · simpa [X.S.neg_neg] using (congrArg X.S.neg e).symm
  · have e1 := congrFun e i
    have e2 := congrFun e j
    simp [X.S.A_neg, X.S.A_s, h, h.symm] at e1 e2
    rcases hS' l with h' | h'
    · have := h' j; omega
    · have := h' i; omega

theorem H_sum {ι : Type} (s : Finset ι) (μ : ι → Fin X.S.r → ℤ) :
    P.H (∑ i ∈ s, μ i) = ∑ i ∈ s, P.H (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := P.H_smul 0 0
    simpa using this
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, P.H_add, ih]

theorem H_eq_sum (μ : Fin X.S.r → ℤ) : P.H μ = ∑ j, (μ j : F) • hS P j := by
  conv_lhs => rw [show μ = ∑ j, μ j • (Pi.single j 1 : Fin X.S.r → ℤ) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  rw [H_sum]
  exact sum_congr rfl fun j _ => P.H_smul _ _

/-- A subspace closed under the bracket and containing the simple root vectors is everything. -/
theorem eq_top_of_simple (L : Submodule F (Vec X.D F))
    (hL : ∀ x ∈ L, ∀ y ∈ L, br P.c x y ∈ L) (he : ∀ j, eS P j ∈ L) (hf : ∀ j, fS P j ∈ L) :
    L = ⊤ := by
  have comb : ∀ i j l, X.S.A l = X.S.A i + X.S.A j → P.R.e i ∈ L → P.R.e j ∈ L →
      P.R.e l ∈ L := fun i j l e hi hj => by
    obtain ⟨u, hu, e'⟩ := P.R.br_e_e P.hc e
    exact (L.smul_mem_iff hu).1 (e' ▸ hL _ hi _ hj)
  have root : ∀ i, P.R.e i ∈ L ∧ P.R.e (X.S.neg i) ∈ L :=
    X.S.ind (fun i => P.R.e i ∈ L ∧ P.R.e (X.S.neg i) ∈ L) (fun j => ⟨he j, hf j⟩)
      (fun i hi => ⟨hi.2, by rw [X.S.neg_neg]; exact hi.1⟩)
      fun i j l e hi => ⟨comb _ _ _ e hi.1 (he j),
        comb _ _ _ (by rw [X.S.A_neg, X.S.A_neg, X.S.A_neg, e, neg_add]) hi.2 (hf j)⟩
  have cor : ∀ μ, P.H μ ∈ L := fun μ => by
    rw [H_eq_sum]
    exact L.sum_mem fun j _ => L.smul_mem _ (br_eS_fS P j ▸ hL _ (he j) _ (hf j))
  have bas : ∀ a, P.R.v a ∈ L := by
    rintro (j | i)
    · have := cor (X.S.C.adjugate *ᵥ Pi.single j 1)
      rw [Rep.H, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Rep.cst_smul,
        P.R.cart_smul, L.smul_mem_iff (Int.cast_ne_zero.2 X.S.det)] at this
      have e : cst F (Pi.single j 1 : Fin X.S.r → ℤ) = Pi.single j 1 := by
        ext l; by_cases h : l = j <;> simp [cst, h]
      rwa [e, P.R.cart_single] at this
    · exact (root i).1
  rw [eq_top_iff]
  intro x _
  rw [← P.sum_coord x]
  exact L.sum_mem fun a _ => L.smul_mem _ (bas a)

/-! ### Weights -/

variable (M : Md P.c V)

/-- `v` has weight `lam`. -/
def Wt (lam : Fin X.S.r → ℤ) (v : V) : Prop := ∀ j, M.ρ (hS P j) v = (lam j : F) • v

/-- A highest weight vector. -/
structure Top (lam : Fin X.S.r → ℤ) (v : V) : Prop where
  ne : v ≠ 0
  wt : Wt P M lam v
  kill : ∀ j, M.ρ (eS P j) v = 0

variable {P M}

theorem shift_apply (μ : Fin X.S.r → ℤ) (i : Fin X.S.m) (v : V) :
    M.ρ (P.H μ) (M.ρ (P.R.e i) v) = M.ρ (P.R.e i) (M.ρ (P.H μ) v) +
      (dg X.S μ i : F) • M.ρ (P.R.e i) v := by
  have := M.hom_apply (P.H μ) (P.R.e i) v
  rw [br_H_e, map_smul, LinearMap.smul_apply] at this
  rw [this]; abel

theorem Wt.e {lam : Fin X.S.r → ℤ} {v : V} (h : Wt P M lam v) (j : Fin X.S.r) :
    Wt P M (lam + al X.S j) (M.ρ (eS P j) v) := fun l => by
  rw [shift_apply, h l, map_smul, dg_s, ← add_smul]; simp [al]

theorem Wt.f {lam : Fin X.S.r → ℤ} {v : V} (h : Wt P M lam v) (j : Fin X.S.r) :
    Wt P M (lam - al X.S j) (M.ρ (fS P j) v) := fun l => by
  rw [shift_apply, h l, map_smul, dg_neg, dg_s, ← add_smul]; simp [al, sub_eq_add_neg]

theorem Wt.H {lam : Fin X.S.r → ℤ} {v : V} (h : Wt P M lam v) (μ : Fin X.S.r → ℤ) :
    M.ρ (P.H μ) v = ((lam ⬝ᵥ μ : ℤ) : F) • v := by
  rw [H_eq_sum, map_sum, LinearMap.sum_apply, dotProduct, Int.cast_sum, sum_smul]
  exact sum_congr rfl fun j _ => by
    rw [map_smul, LinearMap.smul_apply, h j, smul_smul]; push_cast; rw [mul_comm]

theorem Wt.map {N : Md P.c W} {f : V →ₗ[F] W} (hf : Md.Eqv M N f) {lam : Fin X.S.r → ℤ} {v : V}
    (h : Wt P M lam v) : Wt P N lam (f v) := fun j => by rw [← hf, h j, map_smul]

theorem comm_H (μ μ' : Fin X.S.r → ℤ) (v : V) :
    M.ρ (P.H μ) (M.ρ (P.H μ') v) = M.ρ (P.H μ') (M.ρ (P.H μ) v) := by
  have := M.hom_apply (P.H μ) (P.H μ') v
  rw [Rep.H, Rep.H, P.R.br_cart_cart, map_zero, LinearMap.zero_apply] at this
  exact sub_eq_zero.1 this.symm

/-! ### Cyclic modules -/

variable (P M)

/-- Lowering along a word. -/
def low (v : V) : List (Fin X.S.r) → V
  | [] => v
  | j :: w => M.ρ (fS P j) (low v w)

/-- The weight subtracted along a word. -/
def wwt (S : RSys) : List (Fin S.r) → Fin S.r → ℤ
  | [] => 0
  | j :: w => al S j + wwt S w

/-- The span of the lowered vectors. -/
def cyc (v : V) : Submodule F V := Submodule.span F (Set.range (low P M v))

variable {P M}

theorem ht_wwt (S : RSys) (w : List (Fin S.r)) : 0 ≤ ht S (wwt S w) := by
  induction w with
  | nil => simp [wwt, ht]
  | cons j w ih => rw [wwt, ht_add]; have := ht_al_pos S j; omega

theorem low_mem (v : V) (w : List (Fin X.S.r)) : low P M v w ∈ cyc P M v :=
  Submodule.subset_span ⟨w, rfl⟩

theorem self_mem_cyc (v : V) : v ∈ cyc P M v := low_mem v []

theorem Wt.low {lam : Fin X.S.r → ℤ} {v : V} (h : Wt P M lam v) (w : List (Fin X.S.r)) :
    Wt P M (lam - wwt X.S w) (low P M v w) := by
  induction w with
  | nil => simpa [wwt, Tr.low] using h
  | cons j w ih =>
    rw [wwt, add_comm, ← sub_sub]; exact ih.f j

theorem cyc_le {A : Submodule F V} (hA : M.Inv A) {v : V} (hv : v ∈ A) : cyc P M v ≤ A := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil => exact hv
  | cons j w ih => exact hA _ _ ih

theorem low_map {N : Md P.c W} {f : V →ₗ[F] W} (hf : Md.Eqv M N f) (v : V)
    (w : List (Fin X.S.r)) : f (low P M v w) = low P N (f v) w := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [low, low, hf, ih]

theorem cyc_map {N : Md P.c W} {f : V →ₗ[F] W} (hf : Md.Eqv M N f) (v : V) :
    (cyc P M v).map f = cyc P N (f v) := by
  rw [cyc, cyc, Submodule.map_span, ← Set.range_comp]
  congr 2; ext w; exact low_map hf v w

theorem f_mem_cyc {v x : V} (hx : x ∈ cyc P M v) (j : Fin X.S.r) :
    M.ρ (fS P j) x ∈ cyc P M v := by
  have : cyc P M v ≤ (cyc P M v).comap (M.ρ (fS P j)) :=
    Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact low_mem v (j :: w))
  exact this hx

theorem inv_cyc (hS' : Sgn X.S) {lam : Fin X.S.r → ℤ} {v : V} (hv : Top P M lam v) :
    M.Inv (cyc P M v) := by
  have key : ∀ w i, M.ρ (eS P i) (low P M v w) ∈ cyc P M v := fun w i => by
    induction w with
    | nil => rw [low, hv.kill]; exact zero_mem _
    | cons j w ih =>
      have := M.hom_apply (eS P i) (fS P j) (low P M v w)
      rw [low, ← sub_add_cancel (M.ρ (eS P i) (M.ρ (fS P j) _)), ← this]
      refine add_mem ?_ (f_mem_cyc ih j)
      by_cases h : i = j
      · subst h; rw [br_eS_fS, hv.wt.low w i]; exact Submodule.smul_mem _ _ (low_mem v w)
      · rw [br_eS_fS_ne P hS' h, map_zero]; exact zero_mem _
  let L : Submodule F (Vec X.D F) :=
    { carrier := {x | ∀ y ∈ cyc P M v, M.ρ x y ∈ cyc P M v}
      add_mem' := fun hx hy z hz => by rw [map_add]; exact add_mem (hx z hz) (hy z hz)
      zero_mem' := fun z _ => by rw [map_zero]; exact zero_mem _
      smul_mem' := fun r x hx z hz => by rw [map_smul]; exact Submodule.smul_mem _ r (hx z hz) }
  have hL : L = ⊤ := eq_top_of_simple P L
    (fun x hx y hy z hz => by rw [M.hom_apply]; exact sub_mem (hx _ (hy z hz)) (hy _ (hx z hz)))
    (fun i => Submodule.span_le (p := (cyc P M v).comap (M.ρ (eS P i))).2
      (by rintro _ ⟨w, rfl⟩; exact key w i))
    fun j y hy => f_mem_cyc hy j
  intro x
  have : x ∈ L := hL ▸ Submodule.mem_top
  exact this

/-! ### Separation of heights -/

variable (P M) in
/-- The span of vectors whose height satisfies `p`. -/
def hsp (p : ℤ → Prop) : Submodule F V :=
  ⨆ (z : ℤ) (_ : p z), (M.ρ (P.H (μ0 X.S))).eigenspace (z : F)

theorem mem_hsp {p : ℤ → Prop} {z : ℤ} {v : V} (hz : p z)
    (h : M.ρ (P.H (μ0 X.S)) v = (z : F) • v) : v ∈ hsp P M p :=
  Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz (End.mem_eigenspace_iff.2 h))

theorem of_mem_hsp {p : ℤ → Prop} {z : ℤ} {v : V} (h : M.ρ (P.H (μ0 X.S)) v = (z : F) • v)
    (h0 : v ≠ 0) (hv : v ∈ hsp P M p) : p z := by
  by_contra hk
  have ind := (M.ρ (P.H (μ0 X.S))).eigenspaces_iSupIndep (z : F)
  refine h0 (Submodule.disjoint_def.1 ind v (End.mem_eigenspace_iff.2 h) ?_)
  have hle : hsp P M p ≤ ⨆ (μ : F) (_ : μ ≠ (z : F)), (M.ρ (P.H (μ0 X.S))).eigenspace μ :=
    iSup₂_le fun z' hz => le_iSup₂_of_le (z' : F)
      (fun e => hk (Int.cast_injective e ▸ hz)) le_rfl
  exact hle hv

theorem hsp_mono {p q : ℤ → Prop} (h : ∀ z, p z → q z) : hsp P M p ≤ hsp P M q :=
  iSup₂_le fun z hz => le_iSup₂_of_le (f := fun z (_ : q z) =>
    (M.ρ (P.H (μ0 X.S))).eigenspace (z : F)) z (h z hz) le_rfl

theorem Wt.ht {lam : Fin X.S.r → ℤ} {v : V} (h : Wt P M lam v) :
    M.ρ (P.H (μ0 X.S)) v = (ht X.S lam : F) • v := h.H _

theorem mem_of_mem_cyc {lam μ : Fin X.S.r → ℤ} {v y : V} (h : Wt P M lam v)
    (hy : y ∈ cyc P M v) (hw : Wt P M μ y) (h0 : y ≠ 0) :
    ht X.S μ < ht X.S lam ∨ ∃ a : F, a • v = y := by
  have hle : cyc P M v ≤ (F ∙ v) ⊔ hsp P M (fun z => z < ht X.S lam) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_ | ⟨j, w⟩, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
    · have hlt : ht X.S (lam - wwt X.S (j :: w)) < ht X.S lam := by
        rw [ht_sub, wwt, ht_add]; have := ht_al_pos X.S j; have := ht_wwt X.S w; omega
      exact Submodule.mem_sup_right (mem_hsp (p := fun z => z < ht X.S lam) hlt (h.low _).ht)
  obtain ⟨_, hx, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle hy)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have h1 := hw.ht
  have h2 := h.ht
  have hb' : b ∈ hsp P M (fun z => z ≤ ht X.S lam) := hsp_mono (fun z hz => le_of_lt hz) hb
  have hv' : v ∈ hsp P M (fun z => z ≤ ht X.S lam) :=
    mem_hsp (p := fun z => z ≤ ht X.S lam) le_rfl h2
  have h3 : ht X.S μ ≤ ht X.S lam :=
    of_mem_hsp (p := fun z => z ≤ ht X.S lam) h1 h0 (add_mem (Submodule.smul_mem _ a hv') hb')
  rcases h3.lt_or_eq with h4 | h4
  · exact .inl h4
  refine .inr ⟨a, ?_⟩
  rw [map_add, map_smul, h2, h4, smul_add, smul_comm a, add_right_inj] at h1
  by_contra hne
  exact lt_irrefl _ (of_mem_hsp (p := fun z => z < ht X.S lam) h1
    (fun h => hne (by rw [h, add_zero])) hb)

/-! ### Integrality and existence -/

theorem dg_two (S : RSys) (j : Fin S.r) : dg S (Pi.single j 1) (S.s j) = 2 := by
  rw [dg, H_s]; exact S.ev_cor _

theorem sl2 (j : Fin X.S.r) :
    IsSl2Triple (L := LieOf ⟨P.c, P.hc⟩) (hS P j) (eS P j) (fS P j) := by
  have e1 : br P.c (hS P j) (eS P j) = (2 : F) • eS P j := by
    rw [br_H_e, dg_two]; simp
  refine ⟨fun h => ?_, br_eS_fS P j, ?_, ?_⟩
  · have h : hS P j = 0 := h
    rw [h, br_zero_left] at e1
    exact P.R.e_ne_zero _ ((smul_eq_zero.1 e1.symm).resolve_left two_ne_zero)
  · change br P.c (hS P j) (eS P j) = (2 : ℕ) • eS P j
    rw [e1, two_smul, two_smul]
  · change br P.c (hS P j) (fS P j) = -((2 : ℕ) • fS P j)
    rw [br_H_e, dg_neg, dg_two]
    simp [two_smul]

variable [FiniteDimensional F V]

theorem exists_int {j : Fin X.S.r} {v : V} {μ : F} (h : M.ρ (hS P j) v = μ • v) (h0 : v ≠ 0) :
    ∃ z : ℤ, μ = z := by
  letI : LieRingModule (LieOf ⟨P.c, P.hc⟩) V := LieRingModule.compLieHom _ (M.lie P.hc)
  haveI : LieModule F (LieOf ⟨P.c, P.hc⟩) V := LieModule.compLieHom _ (M.lie P.hc)
  exact TauCeti.exists_int_of_lie_h_eq_smul (sl2 (P := P) j) h h0

theorem Top.nonneg {lam : Fin X.S.r → ℤ} {v : V} (h : Top P M lam v) (j : Fin X.S.r) :
    0 ≤ lam j := by
  letI : LieRingModule (LieOf ⟨P.c, P.hc⟩) V := LieRingModule.compLieHom _ (M.lie P.hc)
  haveI : LieModule F (LieOf ⟨P.c, P.hc⟩) V := LieModule.compLieHom _ (M.lie P.hc)
  have Q : (sl2 (P := P) j).HasPrimitiveVectorWith v (lam j : F) := ⟨h.ne, h.wt j, h.kill j⟩
  obtain ⟨n, hn⟩ := Q.exists_nat
  rw [show lam j = n from Int.cast_injective (α := F) (by rw [hn]; simp)]
  exact n.cast_nonneg

variable [IsAlgClosed F]

/-- Every nonzero invariant subspace contains a highest weight vector. -/
theorem exists_top {A : Submodule F V} (hA : M.Inv A) (h0 : A ≠ ⊥) :
    ∃ lam, ∃ v ∈ A, Top P M lam v := by
  let Z : Set ℤ := {z | ∃ lam, ∃ v ∈ A, v ≠ 0 ∧ Wt P M lam v ∧ ht X.S lam = z}
  have fin : Z.Finite := by
    refine ((M.ρ (P.H (μ0 X.S))).finite_hasEigenvalue.preimage
      (Int.cast_injective (α := F)).injOn).subset ?_
    rintro _ ⟨lam, v, -, hv, hw, rfl⟩
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 hw.ht, hv⟩
  have ne : Z.Nonempty := by
    obtain ⟨μ, v, hv, hv0, e⟩ := exists_common_eig (fun j => M.ρ (hS P j))
      (fun i j v => comm_H _ _ v) univ A h0 fun i => hA _
    choose lam hlam using fun j => exists_int (e j (mem_univ j)) hv0
    exact ⟨_, lam, v, hv, hv0, fun j => by rw [e j (mem_univ j), hlam], rfl⟩
  obtain ⟨_, ⟨lam, v, hv, hv0, hw, rfl⟩, hmax⟩ := Set.exists_max_image Z id fin ne
  refine ⟨lam, v, hv, hv0, hw, fun j => ?_⟩
  by_contra hj
  have := hmax _ ⟨_, _, hA _ _ hv, hj, hw.e j, rfl⟩
  simp only [id, ht_add] at this
  have := ht_al_pos X.S j
  omega

/-- A nonzero invariant subspace of a cyclic module contains the generator. -/
theorem mem_of_le_cyc (hS' : Sgn X.S) {lam : Fin X.S.r → ℤ} {v : V} (hv : Top P M lam v)
    {A : Submodule F V} (hA : M.Inv A) (hle : A ≤ cyc P M v) (h0 : A ≠ ⊥) : v ∈ A := by
  obtain ⟨μ, y, hy, ht'⟩ := exists_top hA h0
  rcases mem_of_mem_cyc hv.wt (hle hy) ht'.wt ht'.ne with hlt | ⟨a, rfl⟩
  · exfalso
    obtain ⟨π, hπ, h1, h2⟩ := M.exists_proj P.hc (inv_cyc hS' ht')
    have hπ0 : π v ≠ 0 := fun e => ht'.ne (by
      rw [← h2 y (self_mem_cyc y)]; exact cyc_le hπ.inv_ker e (hle hy))
    rcases mem_of_mem_cyc ht'.wt (h1 v) (hv.wt.map hπ) hπ0 with h | ⟨a, e⟩
    · omega
    · have h3 : M.ρ (P.H (μ0 X.S)) (π v) = (ht X.S μ : F) • π v := by
        rw [← e, map_smul, ht'.wt.H, smul_comm]; rfl
      have := of_mem_hsp (p := fun z => z = ht X.S μ) (hv.wt.map hπ).ht hπ0
        (mem_hsp (p := fun z => z = ht X.S μ) rfl h3)
      exact hlt.ne this.symm
  · exact (A.smul_mem_iff (fun e : a = 0 => ht'.ne (by rw [e, zero_smul]))).1 hy

/-- Transfer of a highest weight vector. -/
theorem exists_map [FiniteDimensional F W] {N : Md P.c W} (hS' : Sgn X.S)
    {lam : Fin X.S.r → ℤ} {v : V} {w : W} (hv : Top P M lam v) (hw : Top P N lam w) :
    ∃ f : V →ₗ[F] W, Md.Eqv M N f ∧ f v = w ∧ ∀ x, f x ∈ cyc P N w := by
  have hd : Top P (M.prod N) lam (v, w) :=
    ⟨fun e => hv.ne (congrArg Prod.fst e), fun j => Prod.ext (hv.wt j) (hw.wt j),
      fun j => Prod.ext (hv.kill j) (hw.kill j)⟩
  have hD := inv_cyc hS' hd
  obtain ⟨g, hg, h1, h2⟩ := Md.exists_sect (M.prod N) M P.hc (M.eqv_fst N) hD fun x hx e => by
    by_contra h0
    exact hv.ne (mem_of_le_cyc hS' hd (hD.inf (M.eqv_fst N).inv_ker) inf_le_left
      ((Submodule.ne_bot_iff _).2 ⟨x, ⟨hx, e⟩, h0⟩)).2
  refine ⟨LinearMap.snd F V W ∘ₗ g, (M.eqv_snd N).comp hg, congrArg Prod.snd (h2 _ (self_mem_cyc _)),
    fun x => ?_⟩
  have := cyc_map (P := P) (M.eqv_snd N) (v, w)
  exact this.le ⟨_, h1 x, rfl⟩

end

end Shared.Tr
