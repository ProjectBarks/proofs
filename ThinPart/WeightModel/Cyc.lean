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

public import ThinPart.WeightModel.Shap

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst)

noncomputable section

/-! # Cyclic highest weight modules in coordinates -/

/-! ### Linear algebra -/

section LA
variable {F V ι κ : Type} [Field F] [AddCommGroup V] [Module F V]

/-- A minor of size equal to the dimension. -/
theorem exists_minor [FiniteDimensional F V] (f : κ → V) (g : ι → V →ₗ[F] F)
    (h : ∀ x ∈ Submodule.span F (Set.range f), (∀ i, g i x = 0) → x = 0) :
    ∃ (u : Fin (finrank F (Submodule.span F (Set.range f))) → ι)
      (w : Fin (finrank F (Submodule.span F (Set.range f))) → κ),
      (Matrix.of fun a b => g (u a) (f (w b))).det ≠ 0 := by
  set N := finrank F (Submodule.span F (Set.range f))
  obtain ⟨y, hy, -, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range f)
  choose w hw using hy
  obtain rfl : f ∘ w = y := funext hw
  let g' : ι → (Fin N → F) →ₗ[F] F := fun i => g i ∘ₗ Fintype.linearCombination F (f ∘ w)
  have hsp : Submodule.span F (Set.range g') = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun t ht => ?_
    by_contra! hc
    refine ht (funext (Fintype.linearIndependent_iff.1 hind t (h _ ?_ fun i => ?_)))
    · exact Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · simpa [g', Fintype.linearCombination_apply] using hc (g' i) ⟨i, rfl⟩
  have hN : finrank F (Submodule.span F (Set.range g')) = N := by rw [hsp]; simp
  have := Submodule.exists_fun_fin_finrank_span_eq F (Set.range g')
  rw [hN] at this
  obtain ⟨z, hz, hzs, -⟩ := this
  choose u hu using hz
  obtain rfl : g' ∘ u = z := funext hu
  refine ⟨u, w, fun h0 => ?_⟩
  obtain ⟨t, ht, hG⟩ := exists_mulVec_eq_zero_iff.2 h0
  have : Submodule.span F (Set.range (g' ∘ u)) ≤ LinearMap.ker (Dual.eval F _ t) :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, rfl⟩
      have := congrFun hG a
      simpa [g', mulVec, dotProduct, mul_comm, Fintype.linearCombination_apply] using this)
  rw [hzs, hsp] at this
  exact ht (funext fun b => this (Submodule.mem_top (x := LinearMap.proj b)))

theorem le_finrank_of_minor [FiniteDimensional F V] {n : ℕ} (f : κ → V) (g : ι → V →ₗ[F] F)
    (u : Fin n → ι) (w : Fin n → κ) (h : (Matrix.of fun a b => g (u a) (f (w b))).det ≠ 0) :
    n ≤ finrank F (Submodule.span F (Set.range f)) := by
  have hind : LinearIndependent F fun b => (⟨f (w b), Submodule.subset_span ⟨_, rfl⟩⟩ :
      Submodule.span F (Set.range f)) := by
    refine LinearIndependent.of_comp (Submodule.subtype _) (Fintype.linearIndependent_iff.2 ?_)
    intro t ht
    refine congrFun (eq_zero_of_mulVec_eq_zero h (v := t) (funext fun a => ?_))
    have := congrArg (g (u a)) ht
    simpa [mulVec, dotProduct, mul_comm] using this
  simpa using hind.fintype_card_le_finrank

end LA

/-! ### The frame -/

section Frame
variable {S : RSys} {D : ℕ} {F : Type} [Field F] {c : Bracket D F} (R : RFr S c)

theorem hS_eq (j : Fin S.r) : hS R j = R.cart (cst F (S.cor (S.s j))) := by
  rw [hS, RSys.cor, S.co_s]

theorem br_eS_fS (j : Fin S.r) : br c (eS R j) (fS R j) = hS R j := by rw [hS_eq, R.br_opp]

theorem ev_single (i j : Fin S.r) : S.ev (S.C *ᵥ Pi.single j 1) (S.s i) = S.C i j := by
  simp

theorem br_hS_eS (j i : Fin S.r) : br c (hS R j) (eS R i) = (S.C i j : F) • eS R i := by
  rw [hS, R.br_cart_e, ev_cst, ev_single]

theorem br_hS_fS (j i : Fin S.r) : br c (hS R j) (fS R i) = (-(S.C i j : F)) • fS R i := by
  rw [hS, R.br_cart_e, ev_cst, S.ev_neg, ev_single, Int.cast_neg]

/-- The Cartan point of `μ` in coroot coordinates. -/
def hμ (μ : Fin S.r → ℤ) : Vec D F := ∑ j, (μ j : F) • hS R j

theorem hμ_eq (μ : Fin S.r → ℤ) : hμ R μ = R.cart (cst F (S.C *ᵥ μ)) := by
  have : cst F (S.C *ᵥ μ) = ∑ j, (μ j : F) • cst F (S.C *ᵥ Pi.single j 1) := by
    ext l; simp [cst, Finset.sum_apply, mulVec, dotProduct, mul_comm]
  rw [this, hμ]
  simp only [hS, ← R.cart_smul]
  simp only [RFr.cart, Finset.sum_apply, sum_smul]
  exact sum_comm

theorem hμ_co (i : Fin S.m) : hμ R (S.co i) = R.cart (cst F (S.cor i)) := hμ_eq R _

theorem hμ_adj (j : Fin S.r) :
    hμ R (S.C.adjugate *ᵥ Pi.single j 1) = (S.C.det : F) • R.h j := by
  rw [hμ_eq, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, ← R.cart_single,
    ← R.cart_smul]
  congr 1; ext l; by_cases h : l = j <;> simp [cst, h]

variable {R} [CharZero F]

theorem br_eS_fS_ne (hc : IsSemisimple c) (hs : Sgn S) {i j : Fin S.r} (h : i ≠ j) :
    br c (eS R i) (fS R j) = 0 := by
  refine R.br_e_e_eq_zero hc (fun e => ?_) fun l e => ?_
  · have := congrFun (congrArg S.A e) i
    rw [S.A_neg, S.A_neg, S.A_s, S.A_s] at this; simp [h] at this
  · rw [S.A_neg, S.A_s, S.A_s] at e
    have h1 := congrFun e i
    have h2 := congrFun e j
    simp [h, h.symm] at h1 h2
    rcases hs l with h3 | h3
    · have := h3 j; omega
    · have := h3 i; omega

/-- A subalgebra containing the simple generators is everything. -/
theorem eq_top_of_gen (hc : IsSemisimple c) {W : Submodule F (Vec D F)}
    (hbr : ∀ x ∈ W, ∀ y ∈ W, br c x y ∈ W) (hh : ∀ j, hS R j ∈ W) (he : ∀ j, eS R j ∈ W)
    (hf : ∀ j, fS R j ∈ W) : W = ⊤ := by
  have hroot : ∀ i, R.e i ∈ W ∧ R.e (S.neg i) ∈ W := S.ind _ (fun j => ⟨he j, hf j⟩)
    (fun i hi => by rw [S.neg_neg]; exact hi.symm) fun i j l e hi => by
      have key : ∀ a b l, S.A l = S.A a + S.A b → R.e a ∈ W → R.e b ∈ W → R.e l ∈ W :=
        fun a b l e ha hb => by
          obtain ⟨u, hu, e'⟩ := R.br_e_e hc e
          have := hbr _ ha _ hb
          rwa [e', Submodule.smul_mem_iff _ hu] at this
      exact ⟨key _ _ _ e hi.1 (he j), key _ _ _ (by rw [S.A_neg, S.A_neg, S.A_neg, e, neg_add])
        hi.2 (hf j)⟩
  refine eq_top_iff.2 fun x _ => ?_
  rw [← R.sum_co x]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  rcases a with j | i
  · have : hμ R (S.C.adjugate *ᵥ Pi.single j 1) ∈ W :=
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hh l)
    rwa [hμ_adj, Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 S.det)] at this
  · exact (hroot i).1

end Frame

/-! ### Representations -/

namespace LRep
variable {D n : ℕ} {F : Type} [Field F] {c : Bracket D F} (M : LRep c n)

/-- The stabilizer of a subspace. -/
def stab (W : Submodule F (Vec n F)) : Submodule F (Vec D F) where
  carrier := {x | ∀ v ∈ W, M.τ x *ᵥ v ∈ W}
  add_mem' hx hy v hv := by rw [map_add, add_mulVec]; exact add_mem (hx v hv) (hy v hv)
  zero_mem' v _ := by rw [map_zero, zero_mulVec]; exact zero_mem _
  smul_mem' t x hx v hv := by rw [map_smul, smul_mulVec]; exact W.smul_mem _ (hx v hv)

theorem exists_proj [CharZero F] (hc : IsSemisimple c) {W : Submodule F (Vec n F)}
    (hW : M.Inv W) : ∃ P : Mat n F, (∀ v, P *ᵥ v ∈ W) ∧ (∀ v ∈ W, P *ᵥ v = v) ∧
      ∀ x v, P *ᵥ (M.τ x *ᵥ v) = M.τ x *ᵥ (P *ᵥ v) := by
  obtain ⟨P, h1, h2, h3⟩ := LieOf.exists_proj (B := ⟨c, hc⟩) M.τ M.hom W hW
  exact ⟨P, h1, h2, fun x v => by rw [mulVec_mulVec, h3, mulVec_mulVec]⟩

theorem comm_of_br {x y : Vec D F} {t : F} (h : br c x y = t • y) (v : Vec n F) :
    M.τ x *ᵥ (M.τ y *ᵥ v) = M.τ y *ᵥ (M.τ x *ᵥ v) + t • (M.τ y *ᵥ v) := by
  rw [← sub_eq_iff_eq_add', ← M.hom_apply, h, map_smul, smul_mulVec]

end LRep

section Rep
variable {S : RSys} {D n : ℕ} {F : Type} [Field F] {c : Bracket D F} {R : RFr S c}
  {M : LRep c n}

theorem low_cons_apply (j : Fin S.r) (w : Wd S.r) (v : Vec n F) :
    low R M (j :: w) *ᵥ v = M.τ (fS R j) *ᵥ (low R M w *ᵥ v) := by rw [low_cons, mulVec_mulVec]

theorem up_cons_apply (i : Fin S.r) (u : Wd S.r) (v : Vec n F) :
    up R M (i :: u) *ᵥ v = up R M u *ᵥ (M.τ (eS R i) *ᵥ v) := by rw [up_cons, mulVec_mulVec]

theorem low_mem (v : Vec n F) (w : Wd S.r) : low R M w *ᵥ v ∈ cyc R M v :=
  Submodule.subset_span ⟨w, rfl⟩

theorem self_mem (v : Vec n F) : v ∈ cyc R M v := by simpa using low_mem (R := R) (M := M) v []

theorem cyc_le {v : Vec n F} {W : Submodule F (Vec n F)} (h : ∀ w, low R M w *ᵥ v ∈ W) :
    cyc R M v ≤ W := Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact h w)

theorem mem_stab {v : Vec n F} {y : Vec D F}
    (h : ∀ w, M.τ y *ᵥ (low R M w *ᵥ v) ∈ cyc R M v) : y ∈ M.stab (cyc R M v) := fun _ hz =>
  cyc_le (W := (cyc R M v).comap (toLin' (M.τ y))) h hz

theorem inv_of_gen [CharZero F] (hc : IsSemisimple c) {W : Submodule F (Vec n F)}
    (hh : ∀ j, hS R j ∈ M.stab W) (he : ∀ j, eS R j ∈ M.stab W) (hf : ∀ j, fS R j ∈ M.stab W) :
    M.Inv W := fun x => by
  have := eq_top_of_gen (R := R) hc (W := M.stab W) (fun x hx y hy v hv => by
    rw [M.hom_apply]; exact sub_mem (hx _ (hy v hv)) (hy _ (hx v hv))) hh he hf
  exact (this ▸ Submodule.mem_top : x ∈ M.stab W)

theorem hμ_apply {μ : Fin S.r → ℤ} {ν : Fin S.r → ℤ} {v : Vec n F}
    (h : ∀ j, M.τ (hS R j) *ᵥ v = (ν j : F) • v) :
    M.τ (hμ R μ) *ᵥ v = ((ν ⬝ᵥ μ : ℤ) : F) • v := by
  simp only [hμ, map_sum, map_smul, sum_mulVec, smul_mulVec, h, smul_smul, ← sum_smul,
    dotProduct, Int.cast_sum, Int.cast_mul, mul_comm]

theorem low_comm {P : Mat n F} (hP : ∀ x v, P *ᵥ (M.τ x *ᵥ v) = M.τ x *ᵥ (P *ᵥ v))
    (w : Wd S.r) (v : Vec n F) : P *ᵥ (low R M w *ᵥ v) = low R M w *ᵥ (P *ᵥ v) := by
  induction w with
  | nil => simp
  | cons j w ih => rw [low_cons_apply, low_cons_apply, hP, ih]

variable {lam : Fin S.r → ℤ} {v : Vec n F}

theorem IsTop.wt_low (hv : IsTop R M lam v) (w : Wd S.r) (j : Fin S.r) :
    M.τ (hS R j) *ᵥ (low R M w *ᵥ v) = (wwt S.C lam w j : F) • (low R M w *ᵥ v) := by
  induction w with
  | nil => simpa [wwt] using hv.wt j
  | cons i w ih =>
    rw [low_cons_apply, M.comm_of_br (br_hS_fS R j i), ih, mulVec_smul, ← add_smul, wwt]
    congr 1; push_cast [Pi.sub_apply]; ring

theorem IsTop.g_low (hv : IsTop R M lam v) (w : Wd S.r) :
    M.τ (hμ R (gμ S.C)) *ᵥ (low R M w *ᵥ v) =
      ((lam ⬝ᵥ gμ S.C - gst S.C * w.length : ℤ) : F) • (low R M w *ᵥ v) := by
  rw [hμ_apply (hv.wt_low w), wwt_gμ]

variable (R M v) in
/-- The value of a combination of words. -/
def evl (L : List (ℤ × Wd S.r)) : Vec n F :=
  (L.map fun p => (p.1 : F) • (low R M p.2 *ᵥ v)).sum

theorem evl_mem (L : List (ℤ × Wd S.r)) : evl R M v L ∈ cyc R M v :=
  list_sum_mem fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact Submodule.smul_mem _ _ (low_mem v _)

theorem evl_append (L L' : List (ℤ × Wd S.r)) : evl R M v (L ++ L') = evl R M v L + evl R M v L' := by
  simp [evl]

theorem evl_cons (j : Fin S.r) (L : List (ℤ × Wd S.r)) :
    evl R M v (L.map fun p => (p.1, j :: p.2)) = M.τ (fS R j) *ᵥ evl R M v L := by
  induction L with
  | nil => simp [evl]
  | cons p L ih =>
    simp only [evl, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mulVec_add, mulVec_smul, low_cons_apply]

theorem gst_pos (S : RSys) : 0 < gst S.C := mul_self_pos.2 S.det

variable (R M lam) in
/-- The sum of the eigenspaces of the grading element off the top degree. -/
def off : Submodule F (Vec n F) :=
  ⨆ t ∈ {t : F | t ≠ ((lam ⬝ᵥ gμ S.C : ℤ) : F)},
    Module.End.eigenspace (toLin' (M.τ (hμ R (gμ S.C)))) t

theorem eq_zero_of_off {x : Vec n F}
    (h : M.τ (hμ R (gμ S.C)) *ᵥ x = ((lam ⬝ᵥ gμ S.C : ℤ) : F) • x) (hx : x ∈ off R M lam) :
    x = 0 :=
  Submodule.disjoint_def.1 ((Module.End.eigenspaces_iSupIndep
    (toLin' (M.τ (hμ R (gμ S.C))))).disjoint_biSup
      (y := {t : F | t ≠ ((lam ⬝ᵥ gμ S.C : ℤ) : F)}) (x := ((lam ⬝ᵥ gμ S.C : ℤ) : F))
      (by simp)) x (Module.End.mem_eigenspace_iff.2 h) hx

variable [CharZero F]

theorem IsTop.mem_off (hv : IsTop R M lam v) (j : Fin S.r) (w : Wd S.r) :
    low R M (j :: w) *ᵥ v ∈ off R M lam := by
  refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ?_
    (Module.End.mem_eigenspace_iff.2 (hv.g_low (j :: w))))
  intro e
  have h1 := Int.cast_injective (α := F) e
  have h2 : 0 < gst S.C * ((j :: w).length : ℤ) := mul_pos (gst_pos S) (by simp)
  linarith

theorem IsTop.e_low (hv : IsTop R M lam v) (hc : IsSemisimple c) (hs : Sgn S) (i : Fin S.r)
    (w : Wd S.r) : M.τ (eS R i) *ᵥ (low R M w *ᵥ v) = evl R M v (raise S.C lam i w) := by
  induction w with
  | nil => simpa [raise, evl] using hv.kill i
  | cons j w ih =>
    have e : M.τ (eS R i) *ᵥ (low R M (j :: w) *ᵥ v) =
        M.τ (br c (eS R i) (fS R j)) *ᵥ (low R M w *ᵥ v) +
          M.τ (fS R j) *ᵥ (M.τ (eS R i) *ᵥ (low R M w *ᵥ v)) := by
      rw [M.hom_apply, low_cons_apply, sub_add_cancel]
    rw [e, ih, raise, evl_append, evl_cons]
    congr 1
    split_ifs with h
    · subst h; rw [br_eS_fS, hv.wt_low]; simp [evl]
    · rw [br_eS_fS_ne hc hs h]; simp [evl]

theorem IsTop.inv (hv : IsTop R M lam v) (hc : IsSemisimple c) (hs : Sgn S) :
    M.Inv (cyc R M v) :=
  inv_of_gen (R := R) hc
    (fun j => mem_stab (fun w => by rw [hv.wt_low]; exact Submodule.smul_mem _ _ (low_mem v w)))
    (fun i => mem_stab (fun w => by rw [hv.e_low hc hs]; exact evl_mem _))
    (fun j => mem_stab (fun w => by rw [← low_cons_apply]; exact low_mem v _))

end Rep

/-! ### The top functional -/

/-- A highest weight vector with its top functional. -/
structure Top {S : RSys} {D n : ℕ} {F : Type} [Field F] {c : Bracket D F} (R : RFr S c)
    (M : LRep c n) (lam : Fin S.r → ℤ) where
  hc : IsSemisimple c
  hs : Sgn S
  v : Vec n F
  hv : IsTop R M lam v
  π : Vec n F →ₗ[F] F
  π_v : π v = 1
  π_low : ∀ j w, π (low R M (j :: w) *ᵥ v) = 0

section Top
variable {S : RSys} {D n : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F} {R : RFr S c}
  {M : LRep c n} {lam : Fin S.r → ℤ} {v : Vec n F}

theorem IsTop.exists_top (hv : IsTop R M lam v) (hc : IsSemisimple c) (hs : Sgn S) :
    ∃ T : Top R M lam, T.v = v := by
  have hnot : v ∉ off R M lam := fun h => hv.ne (eq_zero_of_off (hμ_apply hv.wt) h)
  obtain ⟨φ, hφ, hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  refine ⟨⟨hc, hs, v, hv, (φ v)⁻¹ • φ, by simp [hφ], fun j w => ?_⟩, rfl⟩
  have : φ (low R M (j :: w) *ᵥ v) = 0 := by
    rw [← Submodule.mem_bot F, ← hL]; exact Submodule.mem_map_of_mem (hv.mem_off j w)
  rw [LinearMap.smul_apply, this, smul_zero]

namespace Top
variable (T : Top R M lam)

/-- The vector `f_w v`. -/
abbrev f (w : Wd S.r) : Vec n F := low R M w *ᵥ T.v

/-- The functional `x ↦ π (e_u x)`. -/
def g (u : Wd S.r) : Vec n F →ₗ[F] F := T.π ∘ₗ toLin' (up R M u)

theorem f_nil : T.f [] = T.v := one_mulVec _

theorem g_apply (u : Wd S.r) (x : Vec n F) : T.g u x = T.π (up R M u *ᵥ x) := rfl

theorem g_cons (i : Fin S.r) (u : Wd S.r) (x : Vec n F) :
    T.g (i :: u) x = T.g u (M.τ (eS R i) *ᵥ x) := by rw [g_apply, up_cons_apply]; rfl

theorem g_nil (x : Vec n F) : T.g [] x = T.π x := by simp [g_apply]

theorem π_evl (L : List (ℤ × Wd S.r)) (φ : Vec n F →ₗ[F] F) :
    φ (evl R M T.v L) = (L.map fun p => (p.1 : F) * φ (T.f p.2)).sum := by
  induction L with
  | nil => simp [evl]
  | cons p L ih => simp only [evl, List.map_cons, List.sum_cons] at ih ⊢; simp [ih]

theorem g_f (u w : Wd S.r) : T.g u (T.f w) = shap S.C lam u w := by
  induction u generalizing w with
  | nil =>
    rw [g_nil]
    rcases w with _ | ⟨j, w⟩
    · rw [f_nil, T.π_v]; simp [shap]
    · rw [T.π_low]; simp [shap]
  | cons i u ih =>
    rw [g_cons, T.hv.e_low T.hc T.hs, T.π_evl, shap]
    simp [ih, Function.comp_def]

theorem ind {P : Vec n F → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsm : ∀ (t : F) x, P x → P (t • x)) (hf : ∀ w, P (T.f w)) {x : Vec n F}
    (hx : x ∈ cyc R M T.v) : P x :=
  Submodule.span_induction (p := fun x _ => P x) (by rintro _ ⟨w, rfl⟩; exact hf w) h0
    (fun x y _ _ => hadd x y) (fun t x _ => hsm t x) hx

theorem π_h (j : Fin S.r) {x : Vec n F} (hx : x ∈ cyc R M T.v) :
    T.π (M.τ (hS R j) *ᵥ x) = lam j * T.π x := by
  refine T.ind (P := fun x => T.π (M.τ (hS R j) *ᵥ x) = lam j * T.π x) (by simp)
    (fun x y h1 h2 => by simp [mulVec_add, h1, h2, mul_add])
    (fun t x h => by simp [mulVec_smul, h]; ring) (fun w => ?_) hx
  rw [T.hv.wt_low, map_smul, smul_eq_mul]
  rcases w with _ | ⟨i, w⟩
  · rfl
  · rw [T.π_low]; simp

theorem g_h (j : Fin S.r) (u : Wd S.r) {x : Vec n F} (hx : x ∈ cyc R M T.v) :
    T.g u (M.τ (hS R j) *ᵥ x) = wwt S.C lam u j * T.g u x := by
  induction u generalizing x with
  | nil => rw [g_nil, g_nil, T.π_h j hx]; rfl
  | cons i u ih =>
    have e := eq_sub_of_add_eq (M.comm_of_br (br_hS_eS R j i) x).symm
    rw [g_cons, g_cons, e, map_sub, map_smul, ih (T.hv.inv T.hc T.hs _ _ hx), smul_eq_mul, wwt]
    simp only [Pi.sub_apply, Int.cast_sub]; ring

/-- An eigenvector of the top degree is a multiple of `v`. -/
theorem eq_smul {x : Vec n F} (hx : x ∈ cyc R M T.v)
    (h : M.τ (hμ R (gμ S.C)) *ᵥ x = ((lam ⬝ᵥ gμ S.C : ℤ) : F) • x) : x = T.π x • T.v := by
  have hL : x - T.π x • T.v ∈ off R M lam := by
    refine T.ind (P := fun x => x - T.π x • T.v ∈ off R M lam) (by simp) (fun x y h1 h2 => ?_)
      (fun t x h => ?_) (fun w => ?_) hx
    · rw [map_add, add_smul, add_sub_add_comm]; exact add_mem h1 h2
    · rw [map_smul, smul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h
    rcases w with _ | ⟨i, w⟩
    · rw [f_nil, T.π_v]; simp
    · rw [T.π_low, zero_smul, sub_zero]; exact T.hv.mem_off i w
  refine sub_eq_zero.1 (eq_zero_of_off ?_ hL)
  rw [mulVec_sub, mulVec_smul, h, hμ_apply T.hv.wt, smul_sub, smul_comm]

/-- The radical of the pairing. -/
def rad : Submodule F (Vec n F) where
  carrier := {x | x ∈ cyc R M T.v ∧ ∀ u, T.g u x = 0}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun u => by rw [map_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun u => map_zero _⟩
  smul_mem' t x hx := ⟨Submodule.smul_mem _ _ hx.1, fun u => by rw [map_smul, hx.2, smul_zero]⟩

theorem inv_rad : M.Inv T.rad := by
  have hinv := T.hv.inv T.hc T.hs
  have hh : ∀ j, hS R j ∈ M.stab T.rad := fun j x hx =>
    ⟨hinv _ _ hx.1, fun u => by rw [T.g_h j u hx.1, hx.2, mul_zero]⟩
  have he : ∀ i, eS R i ∈ M.stab T.rad := fun i x hx =>
    ⟨hinv _ _ hx.1, fun u => by rw [← g_cons, hx.2]⟩
  refine inv_of_gen (R := R) T.hc hh he fun j x hx => ⟨hinv _ _ hx.1, fun u => ?_⟩
  induction u generalizing x with
  | nil =>
    rw [g_nil]
    refine T.ind (P := fun x => T.π (M.τ (fS R j) *ᵥ x) = 0) (by simp)
      (fun x y h1 h2 => by simp [mulVec_add, h1, h2]) (fun t x h => by simp [mulVec_smul, h])
      (fun w => ?_) hx.1
    rw [← low_cons_apply, T.π_low]
  | cons i u ih =>
    have e : M.τ (eS R i) *ᵥ (M.τ (fS R j) *ᵥ x) = M.τ (br c (eS R i) (fS R j)) *ᵥ x +
        M.τ (fS R j) *ᵥ (M.τ (eS R i) *ᵥ x) := by rw [M.hom_apply, sub_add_cancel]
    rw [g_cons, e, map_add, ih _ (he i x hx), add_zero]
    by_cases h : i = j
    · subst h; rw [br_eS_fS]; exact (hh i x hx).2 u
    · simp [br_eS_fS_ne T.hc T.hs h]

/-- **Nondegeneracy.** -/
theorem eq_zero {x : Vec n F} (hx : x ∈ cyc R M T.v) (h : ∀ u, T.g u x = 0) : x = 0 := by
  obtain ⟨P, h1, h2, h3⟩ := M.exists_proj T.hc T.inv_rad
  have hv0 : P *ᵥ T.v = 0 := by
    have := T.eq_smul (h1 T.v).1 (by rw [← h3, hμ_apply T.hv.wt, mulVec_smul])
    rwa [← g_nil, (h1 T.v).2, zero_smul] at this
  rw [← h2 x ⟨hx, h⟩]
  exact cyc_le (W := LinearMap.ker (toLin' P)) (fun w => by
    rw [LinearMap.mem_ker, toLin'_apply, low_comm h3, hv0, mulVec_zero]) hx

end Top
end Top

end

end WeightModel.HW
