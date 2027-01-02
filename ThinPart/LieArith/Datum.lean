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

import all TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
import all TauCeti.LinearAlgebra.RootSystem.DynkinType
public import ThinPart.LieArith.GTor
public import ThinPart.LieArith.AuxW
public import ThinPart.Shared.Torus
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
public import TauCeti.LinearAlgebra.Matrix.Cartan.Classical
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! # The torus datum of a strongly regular element -/

/-! ### Simplicity after extension of scalars -/

section Simple
variable {D : ℕ} {k L : Type} [Field k] [Field L] {c : Bracket D k}

theorem isSimple_sbrAt (hc : IsAbsSimple c) (f : k →+* L) :
    LieAlgebra.IsSimple L (LieOf (sbrAt hc.2.1 f)) := by
  let B := sbrAt hc.2.1 f
  refine ⟨fun I => ?_, fun h => ?_⟩
  · rw [or_iff_not_imp_left]
    intro hI
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I.toSubmodule).1 fun h =>
      hI (LieSubmodule.toSubmodule_injective h)
    let W : Submodule L (Vec D L) := I.toSubmodule
    have hw : ∀ a ∈ adWords c, ∀ y ∈ W, a.map f *ᵥ y ∈ W := fun a ha => by
      induction ha using Subsemigroup.closure_induction with
      | mem a ha =>
        obtain ⟨z, rfl⟩ := ha
        intro y hy
        rw [← ad_map, ad_mulVec]
        exact I.lie_mem (x := (LieOf.vec B).symm (f ∘ z)) hy
      | mul a b _ _ ha hb =>
        intro y hy; rw [Matrix.map_mul, ← mulVec_mulVec]; exact ha _ (hb y hy)
    have hall : ∀ a : Mat D k, a.map f *ᵥ LieOf.vec B x ∈ W := fun a => by
      have : a ∈ AddSubgroup.closure (adWords c) := closure_adWords_eq_top hc ▸ trivial
      induction this using AddSubgroup.closure_induction with
      | mem a ha => exact hw a ha _ hx
      | zero => simp
      | add a b _ _ ha hb => rw [Matrix.map_add _ (map_add f), add_mulVec]; exact add_mem ha hb
      | neg a _ ha => rw [Matrix.map_neg _ (map_neg f), neg_mulVec]; exact neg_mem ha
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (show LieOf.vec B x ≠ 0 from hx0)
    refine eq_top_iff.2 fun y _ => (?_ : LieOf.vec B y ∈ W)
    rw [pi_eq_sum_univ' (LieOf.vec B y)]
    refine sum_mem fun i _ => W.smul_mem _ ?_
    have := W.smul_mem (LieOf.vec B x j)⁻¹ (hall (single i j 1))
    have e : (single i j (1 : k)).map f = single i j 1 := by
      ext a b; simp only [map_apply, single_apply]; split_ifs <;> simp
    rw [e, single_mulVec, one_mul] at this
    convert this using 1
    ext a; by_cases ha : a = i <;> simp [ha, inv_mul_cancel₀ hj]
  · obtain ⟨x, y, hxy⟩ := exists_br_ne_zero hc
    refine hxy ((comp_eq_zero f).1 ?_)
    rw [← br_map]
    exact h.trivial ((LieOf.vec B).symm (f ∘ x)) ((LieOf.vec B).symm (f ∘ y))

end Simple

/-! ### The size of the center -/

/-- The determinant of `C` is small enough for an auxiliary lattice of rank below `r`. -/
def SmallC {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ e : ℕ, 0 < e ∧ C.det = e ∧ e ≤ max (r + 1) 4 ∧
    (e ≤ r ∨ (e = r + 1 ∧ ∃ χ : Fin r → ZMod e, IsCh C χ ∧ χ ≠ -χ))

theorem SmallC.submatrix {r n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (h : SmallC C)
    (σ : Fin r ≃ Fin n) : SmallC (C.submatrix σ σ) := by
  obtain ⟨e, h0, he, h4, h⟩ := h
  obtain rfl : r = n := by simpa using Fintype.card_congr σ
  refine ⟨e, h0, by rw [det_submatrix_equiv_self, he], h4, h.imp_right fun ⟨h1, χ, h2, h3⟩ =>
    ⟨h1, χ ∘ σ, ?_, fun h => h3 (σ.surjective.injective_comp_right h)⟩⟩
  change (χ ∘ σ) ᵥ* (redM e C).submatrix σ σ = 0
  rw [submatrix_vecMul_equiv]
  have : (χ ∘ σ) ∘ σ.symm = χ := funext fun i => by simp
  rw [this, h2]; rfl

theorem vecMul_cartanA (n : ℕ) (j : Fin n) :
    ((fun i : Fin n => (i.1 + 1 : ℤ)) ᵥ* CartanMatrix.A n) j =
      if j.1 + 1 = n then (n + 1 : ℤ) else 0 := by
  let F : ℕ → ℤ := fun i => (i + 1) * (if i = j.1 then 2 else if i + 1 = j.1 ∨ j.1 + 1 = i
    then -1 else 0)
  have h1 : ((fun i : Fin n => (i.1 + 1 : ℤ)) ᵥ* CartanMatrix.A n) j = ∑ i ∈ range n, F i := by
    rw [← Fin.sum_univ_eq_sum_range F]
    simp [vecMul, dotProduct, CartanMatrix.A, F, Fin.ext_iff]
  have h2 : ∀ N, j.1 + 1 < N → ∑ i ∈ range N, F i = 0 := fun N hN => by
    induction N, hN using Nat.le_induction with
    | base =>
      rw [sum_range_succ, sum_range_succ]
      have : ∑ i ∈ range j.1, F i = -j.1 := by
        rcases Nat.eq_zero_or_pos j.1 with h | h
        · simp [h]
        · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt h
          rw [hl, zero_add, sum_range_succ, sum_eq_zero fun i hi => by
            rw [mem_range] at hi; simp only [F]; split_ifs <;> omega]
          simp only [F]; split_ifs <;> omega
      rw [this]; simp [F]; ring
    | succ N hN ih => rw [sum_range_succ, ih]; simp only [F]; split_ifs <;> omega
  rw [h1]
  split_ifs with h
  · have : ∑ i ∈ range j.1, F i = -j.1 := by
      rcases Nat.eq_zero_or_pos j.1 with h | h
      · simp [h]
      · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt h
        rw [hl, zero_add, sum_range_succ, sum_eq_zero fun i hi => by
          rw [mem_range] at hi; simp only [F]; split_ifs <;> omega]
        simp only [F]; split_ifs <;> omega
    rw [← h, sum_range_succ, this]; simp [F]; ring
  · exact h2 n (by omega)

theorem smallC_A {n : ℕ} (hn : 2 ≤ n) : SmallC (CartanMatrix.A n) := by
  refine ⟨n + 1, by omega, by rw [CartanMatrix.A_det]; simp, by omega, .inr ⟨rfl,
    red _ fun i => (i.1 + 1 : ℤ), ?_, fun h => ?_⟩⟩
  · rw [IsCh, ← red_vecMul]
    ext j
    simp only [red, vecMul_cartanA, Pi.zero_apply]
    split_ifs
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simp)
    · simp
  · have := congrFun h ⟨0, by omega⟩
    simp only [red, Pi.neg_apply] at this
    have h2 : ((2 : ℤ) : ZMod (n + 1)) = 0 := by push_cast at this ⊢; linear_combination this
    have := Int.le_of_dvd (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2)
    omega

theorem smallC_of_le {r e : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} (h0 : 0 < e) (he : C.det = e)
    (h : e ≤ r) (h4 : e ≤ 4) : SmallC C := ⟨e, h0, he, le_max_of_le_right h4, .inl h⟩

theorem smallC_dynkin (t : TauCeti.DynkinType) (ht : t.Valid) (hr : 2 ≤ t.rank) :
    SmallC t.cartanMatrix := by
  open TauCeti.DynkinType in
  cases t with
  | A n => rw [cartanMatrix_A]; exact smallC_A hr
  | B n => rw [cartanMatrix_B]; exact smallC_of_le two_pos (CartanMatrix.B_det (by simp at ht; omega)) hr (by omega)
  | C n => rw [cartanMatrix_C]; exact smallC_of_le two_pos (CartanMatrix.C_det (by simp at ht; omega)) hr (by omega)
  | D n => rw [cartanMatrix_D]; exact smallC_of_le four_pos (CartanMatrix.D_det (by simp at ht; omega)) ht le_rfl
  | E6 => rw [cartanMatrix_E6]; exact smallC_of_le three_pos CartanMatrix.E₆_det (by simp) (by omega)
  | E7 => rw [cartanMatrix_E7]; exact smallC_of_le two_pos CartanMatrix.E₇_det (by simp) (by omega)
  | E8 => rw [cartanMatrix_E8]; exact smallC_of_le one_pos CartanMatrix.E₈_det (by simp) (by omega)
  | F4 => rw [cartanMatrix_F4]; exact smallC_of_le one_pos CartanMatrix.F₄_det (by simp) (by omega)
  | G2 =>
    rw [cartanMatrix_G2]
    exact smallC_of_le one_pos ((det_transpose _).trans CartanMatrix.G₂_det) (by simp) (by omega)

theorem nonempty_auxW_of_smallC {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} (h : SmallC C)
    {Γ : Type} [Group Γ] (M : Γ →* Matrix (Fin r) (Fin r) ℤ)
    (hM : ∀ g w, ∃ w', C *ᵥ w' = M g *ᵥ (C *ᵥ w)) :
    ∃ e : ℕ, 0 < e ∧ e ≤ max (r + 1) 4 ∧ Nonempty (AuxW C M e) := by
  obtain ⟨e, h0, he, h4, h⟩ := h
  have : NeZero e := ⟨h0.ne'⟩
  exact ⟨e, h0, h4, nonempty_auxW M hM he (card_rep_lt he h)⟩

/-! ### Consequences of the classification -/

section Class
variable {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

theorem two_le_r_rsysOf (h : 3 < (rsysOf b).r + (rsysOf b).m) : 2 ≤ (rsysOf b).r := by
  classical
  by_contra! hr
  change Fintype.card b.support < 2 at hr
  have hsub : Subsingleton b.support := Fintype.card_le_one_iff_subsingleton.1 (by omega)
  change 3 < Fintype.card b.support + Fintype.card ι at h
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨j⟩ : Nonempty b.support := by
    by_contra! hj
    exact P.ne_zero i (by rw [← sum_rco b i]; simp)
  have hdep : ∀ l, ¬ LinearIndependent K ![P.root l, P.root i] := fun l hl => by
    have := Module.Finite.of_basis b.toWeightBasis
    have := hl.fintype_card_le_finrank
    rw [finrank_eq_card_basis b.toWeightBasis] at this
    have := Fintype.card_le_one_iff_subsingleton.2 hsub
    simp at *; omega
  have hm : Fintype.card ι ≤ 2 := by
    refine (Fintype.card_le_of_injective (fun l => decide (l = i)) fun l l' e => ?_).trans (by simp)
    simp only [decide_eq_decide] at e
    by_cases hl : l = i
    · rw [hl, e.1 hl]
    · have hl' : l' ≠ i := mt e.2 hl
      exact P.root.injective (((RootPairing.isReduced_iff' P).1 inferInstance l i hl (hdep l)).trans
        ((RootPairing.isReduced_iff' P).1 inferInstance l' i hl' (hdep l')).symm)
  have := Fintype.card_le_one_iff_subsingleton.2 hsub
  omega

theorem smallC_rsysOf [P.IsIrreducible] (h : 2 ≤ (rsysOf b).r) : SmallC (rsysOf b).C := by
  obtain ⟨t, ⟨ht, hT⟩, -⟩ := TauCeti.existsUnique_dynkinType b
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).1 hT
  have hr : 2 ≤ t.rank := by rw [← hT.card_support, ← Fintype.card_coe]; exact h
  have : (rsysOf b).C = t.cartanMatrix.submatrix ((sIx b).symm.trans e) ((sIx b).symm.trans e) :=
    Matrix.ext fun i j => he _ _
  rw [this]
  exact (smallC_dynkin t ht hr).submatrix _

end Class

/-! ### The datum -/

namespace GTor
open Shared.Torus
variable {D : ℕ} {k L : Type} [Field k] [Field L] [CharZero L] [Algebra k L] {c : Bracket D k}
  {hc : IsSemisimple c} {g : Mat D k} (G : GTor hc L g)

theorem ev_act_eq (σ : L ≃ₐ[k] L) (w : Fin G.S.r → ℤ) :
    G.S.ev (G.S.actM (G.π σ) *ᵥ w) = fun i => G.S.ev w ((G.π σ).symm i) :=
  funext fun i => (G.isAut σ).ev_act' w i

/-- The action of the Galois group on coweights. -/
def actHom : (L ≃ₐ[k] L) →* Matrix (Fin G.S.r) (Fin G.S.r) ℤ where
  toFun σ := G.S.actM (G.π σ)
  map_one' := toLin'.injective (LinearMap.ext fun w => G.S.ev_inj (by
    rw [toLin'_apply, toLin'_apply, ev_act_eq, map_one, one_mulVec]; rfl))
  map_mul' σ τ := toLin'.injective (LinearMap.ext fun w => G.S.ev_inj (by
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ev_act_eq, ev_act_eq, ev_act_eq, map_mul]
    rfl))

theorem actHom_Q (σ : L ≃ₐ[k] L) (w : Fin G.S.r → ℤ) :
    ∃ w', G.S.C *ᵥ w' = G.actHom σ *ᵥ (G.S.C *ᵥ w) :=
  RSys.inQ_act (G.act_cor σ) ⟨w, rfl⟩

variable {e : ℕ} (W : AuxW G.S.C G.actHom e)

/-- The torus datum. -/
def datum : Datum k L := ⟨G.S.m, G.π, G.S.rel, W.q, W.σ, e, W.Φ * G.S.sel⟩

theorem mem_datum (y : Fin G.S.m → ℤ) : (G.datum W).Mem y ↔ ∃ w, y = G.S.ev w :=
  (G.S.rel_eq_zero_iff y).trans ⟨fun h => ⟨_, h⟩, by rintro ⟨w, rfl⟩; rw [G.S.comp_ev]⟩

theorem phi_datum (w : Fin G.S.r → ℤ) : (W.Φ * G.S.sel) *ᵥ G.S.ev w = W.Φ *ᵥ w := by
  rw [← mulVec_mulVec, RSys.sel_mulVec, G.S.comp_ev]

theorem mem₁_datum {y : Fin G.S.m → ℤ} (h : (G.datum W).Mem₁ y) :
    ∃ w, G.S.InQ w ∧ y = G.S.ev w := by
  obtain ⟨w, rfl⟩ := (G.mem_datum W y).1 h.1
  refine ⟨w, W.ker w fun j => ?_, rfl⟩
  rw [← G.phi_datum]; exact h.2 j

theorem rank_datum : (G.datum W).rank = G.S.r := by
  have : LinearMap.ker G.S.rel.mulVecLin = LinearMap.range G.S.A.mulVecLin := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    exact (G.mem_datum W y).trans (exists_congr fun w => eq_comm)
  change finrank ℤ (LinearMap.ker G.S.rel.mulVecLin) = _
  rw [this, LinearMap.finrank_range_of_inj (f := G.S.A.mulVecLin) (G.S.ev_inj (R := ℤ)),
    finrank_fin_fun]

variable [NumberField L]

theorem isPt_datum (x : Fin G.S.m → Lˣ) : (G.datum W).IsPt x ↔
    ∃ w, G.Rat' w ∧ x = monoM G.S.A w := by
  constructor
  · rintro ⟨h1, h2⟩
    have : x = monoM G.S.A (x ∘ G.S.s) := funext fun i => by
      have : (monoM G.S.rel x) i = 1 := h2 i
      rwa [G.S.monoM_rel, Pi.mul_apply, Pi.inv_apply, mul_inv_eq_one] at this
    exact ⟨_, fun σ i => by rw [← this]; exact h1 σ i, this⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨hw, fun i => ?_⟩
    change monoM G.S.rel (monoM G.S.A w) i = 1
    rw [G.S.monoM_rel, G.S.comp_monoM, mul_inv_cancel]; rfl

theorem valid_datum {n : ℕ} (hdeg : finrank k L ≤ n) (hm : G.S.m ≤ n) (he : 0 < e) (hen : e ≤ n)
    (han : ∀ w : Fin G.S.r → ℤ, (∀ σ i, G.S.ev w (G.π σ i) = G.S.ev w i) → w = 0)
    (hfew : ∃ E : Finset (L →+* ℂ), E.card ≤ n ∧
      ∀ w, G.Rat' w → ∀ τ ∉ E, ∀ i, ‖τ (((mono w (G.S.A i) : Lˣ) : L))‖ = 1) :
    (G.datum W).Valid n := by
  have hact : ∀ σ w, (G.datum W).act σ (G.S.ev w) = G.S.ev (G.actHom σ *ᵥ w) := fun σ w =>
    (G.ev_act_eq σ w).symm
  refine ⟨hdeg, hm, ?_, he, hen, fun σ y hy => ?_, fun y hy h => ?_, fun σ y hy j => ?_, ?_⟩
  · have := W.lt
    have := Fintype.card_le_of_injective _ G.S.s_inj
    simp only [Fintype.card_fin] at this
    change W.q ≤ n; omega
  · obtain ⟨w, rfl⟩ := (G.mem_datum W y).1 hy
    exact (G.mem_datum W _).2 ⟨_, hact σ w⟩
  · obtain ⟨w, rfl⟩ := (G.mem_datum W y).1 hy
    rw [han w fun σ i => (congrFun (h σ) (G.π σ i)).symm.trans (by
      change G.S.ev w ((G.π σ).symm (G.π σ i)) = _; rw [Equiv.symm_apply_apply])]
    exact mulVec_zero _
  · obtain ⟨w, rfl⟩ := (G.mem_datum W y).1 hy
    rw [hact]
    change (e : ℤ) ∣ ((W.Φ * G.S.sel) *ᵥ G.S.ev _ - W.σ σ *ᵥ ((W.Φ * G.S.sel) *ᵥ G.S.ev w)) j
    rw [phi_datum, phi_datum]
    exact W.equivar σ w j
  · obtain ⟨E, hE, h⟩ := hfew
    refine ⟨E, hE, fun x hx τ hτ i => ?_⟩
    obtain ⟨w, hw, rfl⟩ := (G.isPt_datum W x).1 hx
    exact h w hw τ hτ i

end GTor

end

end LieArith
