/-
Copyright 2026 Brandon Barker.
One proof in this file is copied from Mathlib, Mathlib/Algebra/Lie/CartanExists.lean:
Copyright (c) 2024 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
Modifications: the proof is stated for the Lie algebras of this development.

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

public import ThinPart.LieArith.RFrameOf
public import ThinPart.LieArith.Hankel
public import TauCeti.Algebra.Lie.Weights.Rank
public import ThinPart.LevelTheory.Casimir

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! ### Generic coweights -/

namespace RSys

variable (S : RSys)

/-- The class of a basis vector modulo the Cartan subalgebra. -/
def cls : S.Ix → Option (Fin S.m)
  | .inl _ => none
  | .inr i => some i

theorem wt_eq_of_cls {a b : S.Ix} (h : S.cls a = S.cls b) : S.wt a = S.wt b := by
  rcases a with a | a <;> rcases b with b | b <;> simp_all [cls, wt]

theorem cls_eq_of_wt {a b : S.Ix} (h : S.wt a = S.wt b) : S.cls a = S.cls b := by
  rcases a with a | a <;> rcases b with b | b
  · rfl
  · exact absurd h.symm (S.ne b)
  · exact absurd h (S.ne a)
  · rw [S.inj h]

/-- A bound for the coefficients of the roots. -/
def ht0 : ℕ := 2 * univ.sup (fun p : Fin S.m × Fin S.r => (S.A p.1 p.2).natAbs) + 1

/-- A coweight separating all roots and zero. -/
def gen : Fin S.r → ℤ := fun j => (S.ht0 : ℤ) ^ (j : ℕ)

theorem ev_gen_inj {a b : S.Ix} (h : S.wt a ⬝ᵥ S.gen = S.wt b ⬝ᵥ S.gen) :
    S.cls a = S.cls b := by
  refine S.cls_eq_of_wt ?_
  have hb : ∀ (a : S.Ix) j, 2 * |S.wt a j| < S.ht0 := fun a j => by
    have h0 : 0 < S.ht0 := Nat.succ_pos _
    rcases a with a | i
    · simpa [wt] using h0
    · have : (S.A i j).natAbs ≤ univ.sup (fun p : Fin S.m × Fin S.r => (S.A p.1 p.2).natAbs) :=
        le_sup (f := fun p : Fin S.m × Fin S.r => (S.A p.1 p.2).natAbs) (mem_univ (i, j))
      have : 2 * (S.A i j).natAbs < S.ht0 := by unfold ht0; omega
      change 2 * |S.A i j| < _
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
  have key : ∀ (n : ℕ) (B : ℤ) (d : Fin n → ℤ), (∀ j, |d j| < B) →
      ∑ j : Fin n, d j * B ^ (j : ℕ) = 0 → d = 0 := by
    intro n B
    induction n with
    | zero => intro d _ _; exact Subsingleton.elim _ _
    | succ n ih =>
      intro d hd hs
      rw [Fin.sum_univ_succ] at hs
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hs
      have hs' : d 0 + B * ∑ j : Fin n, d j.succ * B ^ (j : ℕ) = 0 := by
        rw [← hs, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
      have hB : 0 < B := (abs_nonneg _).trans_lt (hd 0)
      have h0 : d 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-∑ j : Fin n, d j.succ * B ^ (j : ℕ), by
        linear_combination hs'⟩ (hd 0)
      rw [h0, zero_add] at hs'
      have := ih (fun j => d j.succ) (fun j => hd _) ((mul_eq_zero.1 hs').resolve_left hB.ne')
      ext j
      exact Fin.cases h0 (fun j => congrFun this j) j
  refine sub_eq_zero.1 (key _ S.ht0 _ (fun j => ?_) ?_)
  · have := abs_sub (S.wt a j) (S.wt b j)
    have := hb a j; have := hb b j
    rw [Pi.sub_apply]; linarith
  · rw [← sub_eq_zero, ← sub_dotProduct] at h; exact h

theorem evI_eq (t : Fin S.r → ℤ) (a : S.Ix) : S.evI t a = S.wt a ⬝ᵥ t := by
  rcases a with a | i
  · simp [evI, wt]
  · rfl

theorem evI_cast {F : Type} [CommRing F] (t : Fin S.r → ℤ) (a : S.Ix) :
    S.evI (fun j => (t j : F)) a = ((S.evI t a : ℤ) : F) := by
  rcases a with a | i
  · simp [evI]
  · simp [evI, ev_apply, Int.cast_sum]

theorem cls_surj (hr : 0 < S.r) : Function.Surjective S.cls := fun o => by
  rcases o with _ | i
  · exact ⟨.inl ⟨0, hr⟩, rfl⟩
  · exact ⟨.inr i, rfl⟩

end RSys

/-- The Hankel determinant of a family of eigenvalues constant on the fibres of `cls`. -/
theorem RSys.hank_iff (S : RSys) {F : Type} [Field F] [CharZero F] (hr : 0 < S.r)
    (v : S.Ix → F) (hv : ∀ a b, S.cls a = S.cls b → v a = v b) :
    hank (S.m + 1) (fun k => ∑ a, v a ^ k) ≠ 0 ↔ ∀ a b, v a = v b → S.cls a = S.cls b := by
  classical
  have hc : Fintype.card (Option (Fin S.m)) = S.m + 1 := by simp
  rw [← hc]
  exact ⟨fun h a b => eq_of_hank v S.cls hv h,
    fun h => hank_fam_ne_zero_of v S.cls (S.cls_surj hr) fun a b => ⟨h a b, hv a b⟩⟩

theorem hgram_dg {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {F : Type} [CommRing F]
    (B : DBas ι D F) (m : ℕ) (d : ι → F) : hgram m (B.dg d) = hank m fun k => ∑ a, d a ^ k := by
  simp [hgram, B.dg_pow, B.trace_dg]

namespace RSys
variable (S : RSys)

/-- The torus point `2^gen`. -/
def genT {F : Type} [Field F] [CharZero F] : Fin S.r → Fˣ :=
  fun j => Units.mk0 (2 : F) two_ne_zero ^ S.gen j

theorem mono_genT {F : Type} [Field F] [CharZero F] (a : Fin S.r → ℤ) :
    mono (S.genT (F := F)) a = Units.mk0 (2 : F) two_ne_zero ^ (a ⬝ᵥ S.gen) := by
  have : ∀ s : Finset (Fin S.r), ∏ j ∈ s, S.genT (F := F) j ^ a j =
      Units.mk0 (2 : F) two_ne_zero ^ ∑ j ∈ s, a j * S.gen j := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [prod_insert hj, sum_insert hj, ih, _root_.zpow_add, genT,
        ← _root_.zpow_mul, mul_comm (S.gen j)]
  exact this _

theorem cls_eq_of_genT {F : Type} [Field F] [CharZero F] {a b : S.Ix}
    (h : mono (S.genT (F := F)) (S.wt a) = mono S.genT (S.wt b)) : S.cls a = S.cls b := by
  rw [mono_genT, mono_genT] at h
  refine S.ev_gen_inj ((zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num)) ?_)
  apply (Rat.cast_injective (α := F))
  simpa using congrArg Units.val h

end RSys

namespace RFr
variable {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F} (R : RFr S c)

theorem hgram_cart_iff (hr : 0 < S.r) (t : Fin S.r → F) :
    hgram (S.m + 1) (ad c (R.cart t)) ≠ 0 ↔
      Function.Injective (S.ev t) ∧ ∀ i, S.ev t i ≠ 0 := by
  rw [ad_cart, hgram_dg, S.hank_iff hr _ fun a b h => by
    rcases a with a | a <;> rcases b with b | b <;> simp_all [RSys.cls, RSys.evI]]
  constructor
  · intro h
    exact ⟨fun i j e => by simpa [RSys.cls] using h (.inr i) (.inr j) e,
      fun i e => by simpa [RSys.cls] using h (.inr i) (.inl ⟨0, hr⟩) e⟩
  · rintro ⟨h1, h2⟩ (a | a) (b | b) e
    · rfl
    · exact absurd e.symm (h2 b)
    · exact absurd e (h2 a)
    · rw [h1 e]

theorem hgram_T_iff (hr : 0 < S.r) (z : Fin S.r → Fˣ) :
    hgram (S.m + 1) (R.T z : Mat D F) ≠ 0 ↔ SReg (S := S) z := by
  rw [coe_T, hgram_dg, S.hank_iff hr _ fun a b h => by rw [tor, tor, S.wt_eq_of_cls h]]
  simp only [Units.val_inj]
  constructor
  · intro h
    exact ⟨fun i j e => by simpa [RSys.cls] using h (.inr i) (.inr j) e,
      fun i e => by simpa [RSys.cls] using h (.inr i) (.inl ⟨0, hr⟩) (e.trans (tor_inl z _).symm)⟩
  · rintro ⟨h1, h2⟩ (a | a) (b | b) e
    · rfl
    · exact absurd (e.symm.trans (tor_inl z _)) (h2 b)
    · exact absurd (e.trans (tor_inl z _)) (h2 a)
    · rw [h1 e]

theorem hgram_gen (hr : 0 < S.r) :
    hgram (S.m + 1) (ad c (R.cart fun j => (S.gen j : F))) ≠ 0 ∧
      hgram (S.m + 1) (R.T S.genT : Mat D F) ≠ 0 := by
  have hv : ∀ a b, S.cls a = S.cls b → S.evI (fun j => (S.gen j : F)) a =
      S.evI (fun j => (S.gen j : F)) b := fun a b h => by
    rcases a with a | a <;> rcases b with b | b <;> simp_all [RSys.cls, RSys.evI]
  rw [ad_cart, hgram_dg, coe_T, hgram_dg]
  refine ⟨(S.hank_iff hr _ hv).2 fun a b h => S.ev_gen_inj ?_,
    (S.hank_iff hr _ fun a b h => by rw [tor, tor, S.wt_eq_of_cls h]).2
      fun a b h => S.cls_eq_of_genT (Units.ext h)⟩
  rw [S.evI_cast, S.evI_cast, S.evI_eq, S.evI_eq] at h
  exact_mod_cast h

theorem sreg_genT : SReg (S := S) (S.genT (F := F)) :=
  ⟨fun i j e => by simpa [RSys.cls] using S.cls_eq_of_genT (a := .inr i) (b := .inr j) e,
    fun i e => by
      obtain ⟨j, -⟩ := Function.ne_iff.1 (S.ne i)
      simpa [RSys.cls] using S.cls_eq_of_genT (a := .inr i) (b := .inl j)
        (e.trans (mono_zero _).symm)⟩

theorem eq_cart_of_br {t : Fin S.r → F} (ht : ∀ i, S.ev t i ≠ 0) {x : Vec D F}
    (hx : br c (R.cart t) x = 0) : x = R.cart fun j => R.co (.inl j) x :=
  R.eq_cart fun i => by
    have := R.co_br_cart t x (.inr i)
    rw [hx, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (ht i)

/-- An automorphism fixing a regular Cartan point lies in the torus. -/
theorem mem_range_T_of_fix (hc : IsSemisimple c) {t : Fin S.r → F}
    (ht : Function.Injective (S.ev t) ∧ ∀ i, S.ev t i ≠ 0) {g : (Mat D F)ˣ}
    (hg : g ∈ autGroup c) (hfix : (g : Mat D F) *ᵥ R.cart t = R.cart t) : g ∈ R.T.range := by
  have hg' : PreservesBracket c (g : Mat D F) := hg
  have hfix' : ((g⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ R.cart t = R.cart t := by
    conv_lhs => rw [← hfix]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hcomm : ∀ j, br c (R.cart t) (R.h j) = 0 := fun j => by rw [← cart_single, br_cart_cart]
  let τ : Tr R R :=
    { σ := RingHom.id F
      f := (toLin' (g : Mat D F)).toAddMonoidHom
      smul := fun r x => mulVec_smul (g : Mat D F) r x
      br := hg
      inj := fun x y h => by
        have := congrArg (((g⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ ·) h
        change _ *ᵥ ((g : Mat D F) *ᵥ x) = _ *ᵥ ((g : Mat D F) *ᵥ y) at this
        simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using this
      cart := fun j => ⟨_, R.eq_cart_of_br ht.2 (by
        change br c _ ((g : Mat D F) *ᵥ _) = _
        rw [← hfix, ← hg', hcomm, mulVec_zero])⟩
      cart' := fun j => ⟨_, by
        rw [← R.eq_cart_of_br ht.2 (x := ((g⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ R.h j) (by
          rw [← hfix', ← preserves_inv hg', hcomm, mulVec_zero])]
        change (g : Mat D F) *ᵥ _ = _
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩ }
  have h1 : R.cart t = R.cart (RSys.act τ.perm fun j => τ.σ (t j)) :=
    hfix.symm.trans (τ.map_cart_eq hc hc t)
  have h2 : ∀ i, τ.perm i = i := fun i => ht.1 (by
    have := (τ.isAut hc hc).ev_act t i
    rw [show (fun j => τ.σ (t j)) = t from rfl] at h1
    rwa [← R.cart_injective h1] at this)
  have h3 : τ.perm = 1 := Equiv.ext h2
  refine R.mem_range_T hc sreg_genT hg (Units.ext (R.mat_ext fun a => ?_))
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  have h4 := τ.map_T hc hc S.genT (R.v a)
  rw [h3] at h4
  have h5 : (fun j => Units.map (τ.σ : F →* F) (monoM S.A S.genT
      ((1 : Equiv.Perm (Fin S.m)).symm (S.s j)))) = S.genT :=
    funext fun j => Units.ext (congrArg Units.val (congrFun (S.comp_monoM S.genT) j))
  rwa [h5] at h4

end RFr

/-! ### The projection onto the Lie algebra -/

section Proj
variable {D : ℕ} {F : Type} [Field F] {c : Bracket D F}

/-- The projection of endomorphisms onto the Lie algebra along the Killing form. -/
abbrev lproj (c : Bracket D F) : Mat D F →ₗ[F] Vec D F := LevelTheory.Ad.proj c

theorem lproj_fix (hc : IsSemisimple c) {g : (Mat D F)ˣ} (hg : g ∈ autGroup c) :
    (g : Mat D F) *ᵥ lproj c g = lproj c g := by
  refine LevelTheory.Ad.kil_ext hc fun y => ?_
  obtain ⟨y, rfl⟩ : ∃ y', (g : Mat D F) *ᵥ y' = y :=
    ⟨((g⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ y, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  rw [killing_mulVec hg, LevelTheory.Ad.kil_proj hc, LevelTheory.Ad.kil_proj hc, mul_ad_of_preserves hg,
    trace_mul_comm]

theorem lproj_map {F' : Type} [Field F'] (hc : IsSemisimple c) (f : F →+* F') (M : Mat D F) :
    lproj (c.map f) (M.map f) = f ∘ lproj c M := by
  have hinv : ((killingMat c).map f)⁻¹ = ((killingMat c)⁻¹).map f :=
    inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul _ hc.nondeg]; simp)
  ext i
  simp only [lproj, LevelTheory.Ad.proj_apply, LevelTheory.Ad.dual, Function.comp_apply, killingMat_map,
    hinv, LevelTheory.Ad.bas]
  rw [← comp_single f, show ((killingMat c)⁻¹).map f *ᵥ (f ∘ Pi.single i 1) =
    f ∘ ((killingMat c)⁻¹ *ᵥ Pi.single i 1) from funext fun j => (f.map_mulVec _ _ j).symm,
    ad_map, ← Matrix.map_mul]
  exact (AddMonoidHom.map_trace f _).symm

/-- The regularity test for an automorphism. -/
def regTest (c : Bracket D F) (m : ℕ) (g : Mat D F) : F :=
  hgram (m + 1) (ad c (lproj c g)) * hgram (m + 1) g

theorem regTest_map {F' : Type} [Field F'] (hc : IsSemisimple c) (f : F →+* F') (m : ℕ)
    (g : Mat D F) : regTest (c.map f) m (g.map f) = f (regTest c m g) := by
  rw [regTest, regTest, map_mul, map_hgram, map_hgram, lproj_map hc, ad_map]

end Proj

/-! ### Frames of regular elements -/

section Frame
open LieAlgebra LieSubalgebra LieAlgebra.IsKilling
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

/-- The Engel subalgebra of a regular element is a Cartan subalgebra. The proof is copied from
Mathlib, `Algebra/Lie/CartanExists.lean` (Copyright (c) 2024 Johan Commelin, Apache License 2.0). -/
theorem isCartan_engel {x : L} (hx : IsRegular K x) : IsCartanSubalgebra (engel K x) := by
  refine ⟨?_, normalizer_engel _ _⟩
  apply isNilpotent_of_forall_le_engel
  intro y hy
  set Ex : {engel K z | z ∈ engel K x} := ⟨engel K x, x, self_mem_engel _ _, rfl⟩
  suffices IsBot Ex from @this ⟨engel K y, y, hy, rfl⟩
  apply engel_isBot_of_isMin (Cardinal.natCast_le_aleph0.trans <| Cardinal.infinite_iff.mp
    (inferInstance : Infinite K)) (engel K x) Ex le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices finrank K (engel K x) ≤ finrank K (engel K y) by
    suffices engel K y = engel K x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(isRegular_iff_finrank_engel_eq_rank K x).mp hx]
  apply rank_le_finrank_engel

variable {D : ℕ} (B : SBr D K)

/-- The rank of a bundled bracket. -/
def SBr.rk : ℕ := LieAlgebra.rank K (LieOf B)

/-- The number of roots of a bundled bracket. -/
def SBr.nr : ℕ := D - B.rk

variable {B}

theorem exists_rfr_of_regular {x : LieOf B} (hx : IsRegular K x) :
    ∃ (S : RSys) (R : RFr S B.c) (t : Fin S.r → K), S.r = B.rk ∧ S.m = B.nr ∧
      LieOf.vec B x = R.cart t := by
  have := isCartan_engel hx
  obtain ⟨b⟩ := (rootSystem (engel K x)).nonempty_base
  obtain ⟨y, hy⟩ := TauCeti.exists_isSl2System K (engel K x)
  have hr : (rsysOf b).r = B.rk := by
    rw [SBr.rk, rank_eq_finrank_cartan (engel K x), finrank_eq_card_basis b.toCoweightBasis]; rfl
  have hm : (rsysOf b).m = B.nr := by
    have := (rfrOf b hy).card_eq
    unfold SBr.nr; omega
  refine ⟨_, rfrOf b hy, _, hr, hm, (rfrOf b hy).eq_cart fun i => ?_⟩
  have h1 := congrArg Subtype.val (eq_sum_fcw b ⟨x, self_mem_engel K x⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h1
  change _ = ∑ j, _ at h1
  refine (congrArg (fun w => (rfrOf b hy).co (.inr i) (LieOf.vec B w)) h1).trans ?_
  rw [map_sum, map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [map_smul, map_smul]
  have : LieOf.vec B (fcw b j : LieOf B) = (rfrOf b hy).v (.inl (sIx b j)) := by
    change _ = LieOf.vec B (rfrB b hy _)
    simp [rfrB_apply, rfrV]
  simp [this]

variable (B) in
theorem exists_rfr : ∃ (S : RSys) (_ : RFr S B.c), S.r = B.rk ∧ S.m = B.nr := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular K (LieOf B)
  obtain ⟨S, R, -, h1, h2, -⟩ := exists_rfr_of_regular hx
  exact ⟨S, R, h1, h2⟩

theorem SBr.rk_pos (hD : 0 < D) : 0 < B.rk := by
  obtain ⟨S, R, h1, -⟩ := exists_rfr B
  rw [← h1]
  by_contra h
  have hr : S.r = 0 := by omega
  have := R.card_eq
  obtain ⟨j, -⟩ := Function.ne_iff.1 (S.ne ⟨0, by omega⟩)
  exact absurd j.2 (by omega)

theorem exists_rfr_of_hgram {x : Vec D K} (hx : hgram (B.nr + 1) (ad B.c x) ≠ 0) :
    ∃ (S : RSys) (R : RFr S B.c) (t : Fin S.r → K), S.r = B.rk ∧ S.m = B.nr ∧ x = R.cart t := by
  refine exists_rfr_of_regular (x := (LieOf.vec B).symm x) ?_
  rw [isRegular_iff_finrank_engel_eq_rank]
  refine le_antisymm ?_ (rank_le_finrank_engel K _)
  have h1 := finrank_add_le (LieAlgebra.ad K (LieOf B) ((LieOf.vec B).symm x)) (m := B.nr + 1)
    (by rw [LieOf.ad_eq]; rwa [hgram_eq_egram] at hx)
  have h2 : finrank K (LieOf B) = D := finrank_fin_fun K
  have h3 : LieAlgebra.rank K (LieOf B) ≤ D := (rank_le_finrank K (LieOf B)).trans h2.le
  rw [h2] at h1
  change finrank K (engel K ((LieOf.vec B).symm x)) + _ ≤ _ at h1
  unfold SBr.nr SBr.rk at h1
  omega

/-- An automorphism passing the regularity test is a strongly regular point of the torus of
some root frame. -/
theorem exists_rfr_of_regTest (hD : 0 < D) {g : (Mat D K)ˣ} (hg : g ∈ autGroup B.c)
    (ht : regTest B.c B.nr g ≠ 0) :
    ∃ (S : RSys) (R : RFr S B.c) (z : Fin S.r → Kˣ), S.r = B.rk ∧ S.m = B.nr ∧
      RFr.SReg (S := S) z ∧ R.T z = g := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 ht
  obtain ⟨S, R, t, hr, hm, e⟩ := exists_rfr_of_hgram h1
  have hr0 : 0 < S.r := hr ▸ SBr.rk_pos hD
  rw [e, ← hm] at h1
  obtain ⟨z, rfl⟩ := R.mem_range_T_of_fix B.hc ((R.hgram_cart_iff hr0 t).1 h1) hg
    (e ▸ lproj_fix B.hc hg)
  rw [← hm] at h2
  exact ⟨S, R, z, hr, hm, (R.hgram_T_iff hr0 z).1 h2, rfl⟩

end Frame

end

end LieArith
