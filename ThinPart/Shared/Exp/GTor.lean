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

public import ThinPart.Shared.Tor.Span

@[expose] public section

set_option linter.all false

/-!
# The torus of a regular element

Let `h ∈ k^D` be regular and let `L` be a Galois extension of `k` containing the eigenvalues
of `ad h`. The centralizer of `h` is a split Cartan subalgebra over `L`, and a norm of a
point `1 + s h` of its torus is a strongly regular point over `k`.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Exp

open Module Finset Matrix ThinPart LieArith LieArith.RFr Shared.Tor Filter

noncomputable section

/-! ### The split Cartan subalgebra -/

section Split
open LieAlgebra LieSubalgebra LieAlgebra.IsKilling LieModule
variable {D : ℕ} {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [IsAlgClosed K]
  {c : Bracket D F} {hc : IsSemisimple c} {f : F →+* K}

/-- Regularity of a Cartan point. -/
abbrev Reg (S : RSys) {F : Type} [CommRing F] (t : Fin S.r → F) : Prop :=
  Function.Injective (S.ev t) ∧ ∀ i, S.ev t i ≠ 0

/-- If the eigenvalues of a regular `ad x` lie in `F`, then the centralizer of `x` is a split
Cartan subalgebra over `F`. -/
theorem exists_splitC_of_hgram (hD : 0 < D) {x : Vec D F}
    (hx : hgram ((sbrAt hc f).nr + 1) (ad c x) ≠ 0)
    (hd : ∀ l : K, ((ad c x).map f).charpoly.IsRoot l → ∃ l' : F, f l' = l) :
    ∃ (C : SplitC ⟨c, hc⟩) (t : Fin C.S.r → F), 0 < C.S.r ∧ Reg C.S t ∧ x = C.R.cart t := by
  let B : SBr D F := ⟨c, hc⟩
  have h1' : hgram ((sbrAt hc f).nr + 1) (ad (c.map f) (f ∘ x)) ≠ 0 := by
    rw [ad_map, ← map_hgram]; exact (map_ne_zero f).2 hx
  obtain ⟨S, R, t, hr, hm, hxt⟩ := exists_rfr_of_hgram (B := sbrAt hc f) h1'
  have hr0 : 0 < S.r := hr ▸ SBr.rk_pos hD
  rw [hxt, ← hm] at h1'
  have hreg := (R.hgram_cart_iff hr0 t).1 h1'
  have hup : ∀ y : LieOf B, y ∈ centL B x → ∃ u, f ∘ LieOf.vec B y = R.cart u := fun y hy =>
    ⟨_, R.eq_cart_of_br hreg.2 (by
      rw [← hxt, br_map, show br c x (LieOf.vec B y) = 0 from hy, comp_zero'])⟩
  have hab : IsLieAbelian (centL B x) := ⟨fun y y' => by
    obtain ⟨u, hu⟩ := hup _ y.2
    obtain ⟨u', hu'⟩ := hup _ y'.2
    refine Subtype.ext ((comp_eq_zero f).1 ?_)
    change f ∘ br c (LieOf.vec B y) (LieOf.vec B y') = 0
    rw [← br_map, hu, hu', RFr.br_cart_cart]⟩
  have hxx : (LieOf.vec B).symm x ∈ centL B x := hc.alt x
  have hC : (centL B x).IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y hy => by
    obtain ⟨u, hu⟩ := hup _ ((mem_normalizer_iff' _ _).1 hy _ hxx)
    refine (comp_eq_zero f).1 ?_
    change f ∘ br c x (LieOf.vec B y) = 0
    change f ∘ br c x (LieOf.vec B y) = _ at hu
    rw [← br_map, hxt] at hu ⊢
    refine R.toDBas.ext fun a => ?_
    rw [R.co_br_cart, map_zero]
    rcases a with j | i
    · exact zero_mul _
    · have := R.co_br_cart t (f ∘ LieOf.vec B y) (.inr i)
      rwa [hu, RFr.co_cart_inr, eq_comm] at this) (le_normalizer _)⟩
  have had : (ad c x).map f = R.dg (S.evI t) := by rw [← ad_map, hxt, R.ad_cart]
  have hd' : ∀ a, ∃ l : F, f l = S.evI t a := fun a => hd _ (by
    rw [had, ← Matrix.charpoly_toLin', ← End.hasEigenvalue_iff_isRoot_charpoly]
    refine End.hasEigenvalue_of_hasEigenvector (x := R.v a) ⟨?_, fun h => ?_⟩
    · rw [End.mem_eigenspace_iff, toLin'_apply, R.dg_v]
    · simpa using congrArg (R.co a) h)
  choose d hd using hd'
  have hM : (ad c x).map f = R.dg (f ∘ d) := by
    rw [had]; congr 1; exact funext fun a => (hd a).symm
  -- eigenvectors of `ad x` are multiples of root vectors
  have heig : ∀ (i : Fin S.m) (v : Vec D K), br (c.map f) (R.cart t) v = S.ev t i • v →
      v = R.co (.inr i) v • R.e i := fun i v hv => R.toDBas.ext fun a => by
    by_cases ha : a = .inr i
    · subst ha; simp
    · have : R.co a v = 0 := by
        by_contra h0
        have := R.co_br_cart t v a
        rw [hv, map_smul, smul_eq_mul] at this
        have := mul_right_cancel₀ h0 this
        rcases a with j | l
        · exact hreg.2 i this
        · exact ha (by rw [hreg.1 this])
      simp [ha, this]
  have hT : IsTriangularizable F (centL B x) (LieOf B) := ⟨fun y => by
    obtain ⟨u, hu⟩ := hup _ y.2
    rw [eq_top_iff]
    refine le_trans (le_of_eq (span_eig f R.toDBas hM).symm) (Submodule.span_le.2 ?_)
    rintro v ⟨a, hv⟩
    by_cases hv0 : v = 0
    · subst hv0; exact zero_mem _
    have hv' : br (c.map f) (R.cart t) (f ∘ v) = S.evI t a • (f ∘ v) := by
      rw [← hxt, br_map, ← ad_mulVec, hv, comp_smul', hd]
    obtain ⟨l, hl⟩ : ∃ l : K, br (c.map f) (R.cart u) (f ∘ v) = l • (f ∘ v) := by
      rcases a with j | i
      · refine ⟨0, ?_⟩
        rw [R.eq_cart_of_br hreg.2 (x := f ∘ v) (by simpa [RSys.evI] using hv'),
          RFr.br_cart_cart, zero_smul]
      · refine ⟨S.ev u i, ?_⟩
        rw [heig i _ hv', br_smul_right, RFr.br_cart_e, smul_comm]
    rw [← hu, br_map] at hl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    set l' := br c (LieOf.vec B y) v i / v i
    have hl' : f l' = l := by
      have := congrFun hl i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [map_div₀, this, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hi)]
    have e' : br c (LieOf.vec B y) v = l' • v := comp_inj f (by dsimp only; rw [hl, comp_smul', hl'])
    have e'' : (LieOf.vec B).symm v ∈ (toEnd F (centL B x) (LieOf B) y).maxGenEigenspace l' :=
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 e')
    exact (le_iSup (fun φ => (toEnd F (centL B x) (LieOf B) y).maxGenEigenspace φ) l') e''⟩
  obtain ⟨b⟩ := (rootSystem (centL B x)).nonempty_base
  obtain ⟨y, hy⟩ := TauCeti.exists_isSl2System F (centL B x)
  let C : SplitC B := ⟨centL B x, b, y, hy⟩
  obtain ⟨t', ht'⟩ := (C.mem_H x).1 hxx
  have hne : ∀ i, C.S.ev t' i ≠ 0 := fun i e => by
    obtain ⟨u, hu⟩ := (C.mem_H (C.R.e i)).1 (show br c x (C.R.e i) = 0 by
      rw [ht', RFr.br_cart_e, e, zero_smul])
    simpa using congrArg (C.R.co (.inr i)) hu
  have hbr : ∀ i, br (c.map f) (R.cart t) (f ∘ C.R.e i) = f (C.S.ev t' i) • (f ∘ C.R.e i) :=
    fun i => by rw [← hxt, br_map, ht', RFr.br_cart_e, comp_smul']
  have hroot : ∀ i, ∃ l, S.ev t l = f (C.S.ev t' i) := fun i => by
    obtain ⟨a, ha⟩ : ∃ a, R.co a (f ∘ C.R.e i) ≠ 0 := by
      by_contra! h0
      exact C.R.e_ne_zero i ((comp_eq_zero f).1 (R.toDBas.ext fun a => by rw [h0, map_zero]))
    have := R.co_br_cart t (f ∘ C.R.e i) a
    rw [hbr, map_smul, smul_eq_mul] at this
    have := mul_right_cancel₀ ha this
    rcases a with j | l
    · exact absurd this ((map_ne_zero f).2 (hne i))
    · exact ⟨l, this.symm⟩
  refine ⟨C, t', C.R.r_pos hD, ⟨fun i j e => ?_, hne⟩, ht'⟩
  by_contra hij
  obtain ⟨l, hl⟩ := hroot i
  have h2 := heig l _ (by rw [hbr, hl])
  have h3 := heig l _ (by rw [hbr, hl, e] : br (c.map f) (R.cart t) (f ∘ C.R.e j) = _)
  have h4 := congrArg ((C.R.map f).co (.inr i)) h2
  have h5 := congrArg ((C.R.map f).co (.inr i)) h3
  have h6 : ∀ j, (C.R.map f).co (.inr i) (f ∘ C.R.e j) = if i = j then 1 else 0 := fun j => by
    change (C.R.map f).co (.inr i) ((C.R.map f).v (.inr j)) = _; simp
  rw [h6, if_pos rfl, map_smul, smul_eq_mul] at h4
  rw [h6, if_neg hij, map_smul, smul_eq_mul] at h5
  have h7 := right_ne_zero_of_mul (h4 ▸ one_ne_zero)
  have h8 := (mul_eq_zero.1 h5.symm).resolve_right h7
  rw [h8, zero_smul, comp_eq_zero] at h3
  exact C.R.e_ne_zero j h3

end Split

/-! ### The Galois action -/

section Gal
variable {S : RSys} {D : ℕ} {k L : Type} [Field k] [Field L] [CharZero L] [Algebra k L]
  {c : Bracket D k} (hc : IsSemisimple c) (R : RFr S (c.map (algebraMap k L)))
  {t : Fin S.r → L} {h : Vec D k}

theorem gal_br (σ : L ≃ₐ[k] L) (x y : Vec D L) :
    σ ∘ br (c.map (algebraMap k L)) x y = br (c.map (algebraMap k L)) (σ ∘ x) (σ ∘ y) := by
  have := br_map (c := c.map (algebraMap k L)) (σ.toRingEquiv : L →+* L) x y
  rw [gal_bracket σ c] at this
  exact this.symm

theorem gal_fix (σ : L ≃ₐ[k] L) (h : Vec D k) : σ ∘ (algebraMap k L ∘ h) = algebraMap k L ∘ h :=
  funext fun _ => σ.commutes _

variable (ht : ∀ i, S.ev t i ≠ 0) (hh : algebraMap k L ∘ h = R.cart t)

include ht hh in
theorem gal_cart (σ : L ≃ₐ[k] L) (j : Fin S.r) : ∃ u, σ ∘ R.h j = R.cart u :=
  ⟨_, R.eq_cart_of_br ht (by
    rw [← hh, ← gal_fix σ h, ← gal_br, hh, ← cart_single, br_cart_cart]
    exact comp_zero' (σ : L →+* L))⟩

/-- The transport given by a Galois automorphism. -/
def gtr (σ : L ≃ₐ[k] L) : Tr R R where
  σ := σ
  f := ⟨⟨fun x => σ ∘ x, funext fun _ => map_zero σ⟩, fun x y => funext fun i => map_add σ _ _⟩
  smul r x := funext fun i => map_mul σ _ _
  br := gal_br σ
  inj x y e := funext fun i => σ.injective (congrFun e i)
  cart := gal_cart R ht hh σ
  cart' j := by
    obtain ⟨u, hu⟩ := gal_cart R ht hh σ.symm j
    exact ⟨u, by change σ ∘ _ = _; rw [← hu]; exact funext fun i => σ.apply_symm_apply _⟩

/-- The action of a Galois automorphism on torus points. -/
def gtw (σ : L ≃ₐ[k] L) (w : Fin S.r → Lˣ) : Fin S.r → Lˣ :=
  fun j => upF (σ : L →+* L) (monoM S.A w ((gtr R ht hh σ).perm.symm (S.s j)))

include hc

theorem mono_gtw (σ : L ≃ₐ[k] L) (w : Fin S.r → Lˣ) (i : Fin S.m) :
    mono (gtw R ht hh σ w) (S.A i) =
      upF (σ : L →+* L) (mono w (S.A ((gtr R ht hh σ).perm.symm i))) := by
  have hss := isSemisimple_map (algebraMap k L) hc
  have := ((gtr R ht hh σ).isAut hss hss).monoM_act w i
  exact (map_mono _ _ _).symm.trans (congrArg _ this)

theorem map_T_gtw (σ : L ≃ₐ[k] L) (w : Fin S.r → Lˣ) :
    (R.T w : Mat D L).map (σ : L →+* L) = R.T (gtw R ht hh σ w) := by
  have hss := isSemisimple_map (algebraMap k L) hc
  refine toLin'.injective (LinearMap.ext fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y : Vec D L, σ ∘ y = x := ⟨σ.symm ∘ x, funext fun i => σ.apply_symm_apply _⟩
  rw [toLin'_apply, toLin'_apply, show (R.T w : Mat D L).map (σ : L →+* L) *ᵥ (σ ∘ y) =
    σ ∘ ((R.T w : Mat D L) *ᵥ y) from map_mulVec' (σ : L →+* L) _ _]
  exact (gtr R ht hh σ).map_T hss hss w y

theorem ev_gtw (σ : L ≃ₐ[k] L) (i : Fin S.m) :
    σ (S.ev t ((gtr R ht hh σ).perm.symm i)) = S.ev t i := by
  have hss := isSemisimple_map (algebraMap k L) hc
  have h1 : R.cart t = R.cart (RSys.act (gtr R ht hh σ).perm fun j => σ (t j)) := by
    refine Eq.trans ?_ ((gtr R ht hh σ).map_cart_eq hss hss t)
    change _ = σ ∘ R.cart t
    rw [← hh, gal_fix]
  rw [congrArg (fun u => S.ev u i) (R.cart_injective h1), ((gtr R ht hh σ).isAut hss hss).ev_act']
  simp [RSys.ev_apply]

end Gal

/-! ### A strongly regular rational point -/

section Pt
variable {L : Type} [Field L] [CharZero L]

theorem jet_ne_one {f : ℚ → L} {d : L} (h : Jet f d) (hd : d ≠ 0) :
    ∀ᶠ s in cofinite, f s ≠ 1 := by
  obtain ⟨P, Q, hP, hQ, rfl, h⟩ := h
  have hne : P - Q ≠ 0 := fun e => hd (by rw [sub_eq_zero.1 e, sub_self])
  have hfin : {s : ℚ | (P - Q).eval (s : L) = 0}.Finite :=
    (Polynomial.finite_setOf_isRoot hne).preimage (_root_.Rat.cast_injective.injOn)
  filter_upwards [h, hfin.compl_mem_cofinite] with s e hs h1
  rw [h1, one_mul] at e
  exact hs (by simp [e])

variable {S : RSys} {D : ℕ} {k : Type} [Field k] [Algebra k L] [FiniteDimensional k L]
  [IsGalois k L] {c : Bracket D k} (hc : IsSemisimple c) (R : RFr S (c.map (algebraMap k L)))
  {t : Fin S.r → L} {h : Vec D k}

include hc in
/-- A strongly regular point over `k` of the torus of a regular element over `k`. -/
theorem exists_sreg (ht : Reg S t) (hh : algebraMap k L ∘ h = R.cart t) :
    ∃ (z : Fin S.r → Lˣ) (g : (Mat D k)ˣ), SReg (S := S) z ∧
      (g : Mat D k).map (algebraMap k L) = R.T z := by
  let w : ℚ → Fin S.r → Lˣ := fun s j => un (1 + s * t j)
  let z : ℚ → Fin S.r → Lˣ := fun s => ∏ σ : L ≃ₐ[k] L, gtw R ht.2 hh σ (w s)
  let n : L := Fintype.card (L ≃ₐ[k] L)
  have hn : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hj : ∀ i, Jet (fun s => ((mono (z s) (S.A i) : Lˣ) : L)) (n * S.ev t i) := fun i => by
    refine (Jet.prod univ fun σ _ => ((jet_mono (z := w) (fun j => jet_lin (t j))
      (S.A ((gtr R ht.2 hh σ).perm.symm i))).map (σ : L →+* L)).congr (.of_forall fun _ => rfl)
      (ev_gtw hc R ht.2 hh σ i)).congr (.of_forall fun s => ?_) (by simp [n])
    simp only [z, mono_prod, mono_gtw hc, Units.coe_prod]; rfl
  have h1 : ∀ᶠ s in cofinite, ∀ i, monoM S.A (z s) i ≠ 1 := eventually_all.2 fun i =>
    (jet_ne_one (hj i) (mul_ne_zero hn (ht.2 i))).mono fun s hs e => hs (by
      change mono (z s) (S.A i) = 1 at e; rw [e, Units.val_one])
  have h2 : ∀ᶠ s in cofinite, ∀ i j, monoM S.A (z s) i = monoM S.A (z s) j → i = j :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact .of_forall fun _ _ => hij
      refine (jet_ne_one ((hj i).mul (hj j).inv) fun e => hij (ht.1
        (mul_left_cancel₀ hn (by linear_combination e)))).mono fun s hs e => absurd ?_ hs
      rw [show mono (z s) (S.A i) = mono (z s) (S.A j) from e]
      exact mul_inv_cancel₀ (Units.ne_zero _)
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  obtain ⟨g, hg⟩ := exists_downU (k := k) (M := R.T (z s)) fun ρ => by
    rw [map_T_gtw hc R ht.2 hh]
    refine congrArg (fun u => (R.T u : Mat D L)) ?_
    have e0 : monoM S.A (gtw R ht.2 hh ρ (z s)) = monoM S.A (z s) := funext fun i => by
     simp only [monoM]
     rw [mono_gtw hc]
     simp only [z, mono_prod, map_prod]
     refine Fintype.prod_equiv (M := Lˣ) (Equiv.mulLeft ρ) _ _ fun σ => ?_
     have e1 : gtw R ht.2 hh ρ (gtw R ht.2 hh σ (w s)) = gtw R ht.2 hh (ρ * σ) (w s) :=
       R.T_injective (Units.ext (by rw [← map_T_gtw hc, ← map_T_gtw hc, ← map_T_gtw hc]; rfl))
     rw [Equiv.coe_mulLeft, ← e1, mono_gtw hc R ht.2 hh ρ]
    rw [← S.comp_monoM (gtw R ht.2 hh ρ (z s)), e0, S.comp_monoM]
  exact ⟨z s, g, ⟨fun i j => hs2 i j, hs1⟩, congrArg Units.val hg⟩

end Pt

/-! ### The torus -/

/-- The torus of a regular element `h` over the splitting field of `ad h`. -/
theorem exists_gtor_of_hgram {D : ℕ} {k : Type} [Field k] [NumberField k] {c : Bracket D k}
    (hc : IsSemisimple c) (hD : 0 < D) {h : Vec D k}
    (hh : hgram ((sbrAt hc (algebraMap k (AlgebraicClosure k))).nr + 1) (ad c h) ≠ 0) :
    ∃ (g : Mat D k) (G : GTor hc (SF (ad c h)) g) (t : Fin G.S.r → SF (ad c h)),
      0 < G.S.r ∧ Reg G.S t ∧ algebraMap k (SF (ad c h)) ∘ h = G.R.cart t := by
  let L := SF (ad c h)
  let f : L →ₐ[k] AlgebraicClosure k := Polynomial.IsSplittingField.lift L (ad c h).charpoly
    (IsAlgClosed.splits _)
  have hf : (f : L →+* AlgebraicClosure k).comp (algebraMap k L) = algebraMap k _ :=
    f.comp_algebraMap
  have hc' := isSemisimple_map (algebraMap k L) hc
  have key : ∀ (f' : k →+* AlgebraicClosure k), (f : L →+* AlgebraicClosure k).comp
      (algebraMap k L) = f' → ∀ hc'' : IsSemisimple (c.map (algebraMap k L)),
        (sbrAt hc'' (f : L →+* AlgebraicClosure k)).nr = (sbrAt hc f').nr := by
    rintro _ rfl _; rfl
  obtain ⟨C, t, hr, ht, e⟩ := exists_splitC_of_hgram (hc := hc')
    (f := (f : L →+* AlgebraicClosure k)) hD (x := algebraMap k L ∘ h)
    (by rw [key _ hf hc', ad_map, ← map_hgram]; exact (map_ne_zero _).2 hh)
    (fun l hl => by
      rw [ad_map, charpoly_map, charpoly_map] at hl
      exact (Polynomial.IsSplittingField.splits L (ad c h).charpoly).mem_range_of_isRoot
        ((ad c h).charpoly_monic.map _).ne_zero hl)
  obtain ⟨z, g, hz, hg⟩ := exists_sreg hc C.R ht e
  exact ⟨g, ⟨C, z, hz, hg⟩, t, hr, ht, e⟩

end

end Shared.Exp
