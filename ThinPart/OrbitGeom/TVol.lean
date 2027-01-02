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

public import ThinPart.OrbitGeom.TLat
public import ThinPart.OrbitGeom.TIdx

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

section fam
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {V W : Type} [AddCommGroup V]
  [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- `|det|` of the matrix with rows `v`. -/
def adet (v : κ → κ → ℝ) : ℝ := |(Matrix.of v).det|

theorem adet_nonneg (v : κ → κ → ℝ) : 0 ≤ adet v := abs_nonneg _

/-- Linear combination. -/
def cmb (v : ι → V) (c : ι → ℝ) : V := ∑ i, c i • v i

theorem map_cmb (q : V →ₗ[ℝ] W) (v : ι → V) (c : ι → ℝ) : q (cmb v c) = cmb (q ∘ v) c := by
  simp [cmb]

theorem cmb_cmb (v : ι → V) (C : κ → ι → ℝ) (c : κ → ℝ) : cmb (fun i => cmb v (C i)) c = cmb v (cmb C c) := by
  simp only [cmb, Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_smul]
  exact Finset.sum_comm

/-- The standard basis. -/
def std (ι : Type) (i j : ι) : ℝ := if i = j then 1 else 0

theorem cmb_id (c : ι → ℝ) : cmb (std ι) c = c := by
  ext j; simp [cmb, std]

theorem adet_cmb (C v : κ → κ → ℝ) : adet (fun i => cmb v (C i)) = adet C * adet v := by
  rw [adet, adet, adet, ← abs_mul, ← Matrix.det_mul]; congr 2
  ext i j; simp [cmb, Matrix.mul_apply]

theorem adet_one : adet (std κ) = 1 := by
  have : Matrix.of (std κ) = 1 := by
    ext i j; simp [Matrix.one_apply, std]
  rw [adet, this]; simp

theorem adet_equiv (e e' : ν ≃ κ) (v : κ → κ → ℝ) : adet (fun i j => v (e i) (e' j)) = adet v :=
  Matrix.abs_det_submatrix_equiv_equiv e e' (Matrix.of v)

theorem adet_int (C : Matrix κ κ ℤ) : adet (fun i j => (C i j : ℝ)) = |((C.det : ℤ) : ℝ)| := by
  rw [Int.cast_det]; rfl

theorem adet_smul (a : ℝ) (v : κ → κ → ℝ) : adet (fun i => a • v i) = |a| ^ Fintype.card κ * adet v := by
  rw [adet, adet, ← abs_pow, ← abs_mul, ← Matrix.det_smul]; rfl

end fam

section grp
variable {A B : Type} [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A] [AddCommGroup B]
  [Module.Free ℤ B] [Module.Finite ℤ B]
  {ι κ : Type} [Fintype ι] [Fintype κ] {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W]

instance freeSub (S : AddSubgroup A) : Module.Free ℤ S :=
  inferInstanceAs (Module.Free ℤ S.toIntSubmodule)

instance finSub (S : AddSubgroup A) : Module.Finite ℤ S :=
  inferInstanceAs (Module.Finite ℤ S.toIntSubmodule)

/-- The image of a basis. -/
def fam (e : A →+ V) {S : AddSubgroup A} (b : Basis ι ℤ S) : ι → V := fun i => e (b i)

theorem cmb_fam (e : A →+ V) {S : AddSubgroup A} (b : Basis ι ℤ S) (x : S) :
    cmb (fam e b) (fun i => (b.repr x i : ℝ)) = e x := by
  conv_rhs => rw [← b.sum_repr x]
  rw [AddSubgroup.val_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul, AddSubgroupClass.coe_zsmul, map_zsmul]; rfl

/-- The transition matrix between two bases. -/
def tr {S T : AddSubgroup A} (h : T ≤ S) (b : Basis ι ℤ S) (b' : Basis κ ℤ T) : Matrix κ ι ℤ :=
  Matrix.of fun i j => b.repr ⟨b' i, h (b' i).2⟩ j

theorem fam_tr (e : A →+ V) {S T : AddSubgroup A} (h : T ≤ S) (b : Basis ι ℤ S)
    (b' : Basis κ ℤ T) (i : κ) : fam e b' i = cmb (fam e b) fun j => (tr h b b' i j : ℝ) :=
  (cmb_fam e b ⟨b' i, h (b' i).2⟩).symm

theorem idx_tr {S T : AddSubgroup A} (h : T ≤ S) (b : Basis κ ℤ S) (b' : Basis κ ℤ T) :
    (T.relIndex S : ℝ) = adet fun i j => (tr h b b' i j : ℝ) := by
  rw [adet_int, relIndex_eq_natAbs_det T S h b' b, Nat.cast_natAbs, Int.cast_abs,
    ← Matrix.det_transpose (tr h b b')]; rfl

theorem adet_basis {S : AddSubgroup A} (f : A →+ (κ → ℝ)) (b b' : Basis κ ℤ S) :
    adet (fam f b') = adet (fam f b) := by
  rw [show fam f b' = _ from funext (fam_tr f le_rfl b b'), adet_cmb, ← idx_tr, relIndex_self]; simp

/-- The covolume of `f S` in `κ → ℝ`, and `0` when the ranks differ. -/
def vol (f : A →+ (κ → ℝ)) (S : AddSubgroup A) : ℝ :=
  if h : Fintype.card κ = finrank ℤ S then adet (fam f ((bas S).reindex (Fintype.equivFinOfCardEq h).symm))
  else 0

theorem vol_eq (f : A →+ (κ → ℝ)) {S : AddSubgroup A} (b : Basis κ ℤ S) : vol f S = adet (fam f b) := by
  rw [vol, dif_pos (finrank_eq_card_basis b).symm, adet_basis f b]

theorem vol_nonneg (f : A →+ (κ → ℝ)) (S : AddSubgroup A) : 0 ≤ vol f S := by
  unfold vol; split_ifs
  · exact adet_nonneg _
  · exact le_rfl

theorem card_of_vol {f : A →+ (κ → ℝ)} {S : AddSubgroup A} (h : vol f S ≠ 0) :
    Fintype.card κ = finrank ℤ S := by
  by_contra h'; exact h (dif_neg h')

/-- A basis indexed by `κ`. -/
def basK (S : AddSubgroup A) (h : Fintype.card κ = finrank ℤ S) : Basis κ ℤ S :=
  (bas S).reindex (Fintype.equivFinOfCardEq h).symm

theorem vol_idx (f : A →+ (κ → ℝ)) {S T : AddSubgroup A} (h : T ≤ S) (h0 : T.relIndex S ≠ 0) :
    vol f T = T.relIndex S * vol f S := by
  have : T.IsFiniteRelIndex S := ⟨h0⟩
  have : IsTorsionFree ℤ S := inferInstanceAs (IsTorsionFree ℤ S.toIntSubmodule)
  have e := finrank_eq_of_isFiniteRelIndex h
  by_cases hc : Fintype.card κ = finrank ℤ S
  · rw [vol_eq f (basK T (hc.trans e.symm)), vol_eq f (basK S hc), idx_tr h (basK S hc) (basK T (hc.trans e.symm)),
      ← adet_cmb]
    exact congrArg adet (funext (fam_tr f h _ _))
  · rw [vol, vol, dif_neg hc, dif_neg (e ▸ hc), mul_zero]

theorem vol_congr {f g : A →+ (κ → ℝ)} {S : AddSubgroup A} (h : ∀ x ∈ S, f x = g x) :
    vol f S = vol g S := by
  unfold vol; split_ifs
  · exact congrArg adet (funext fun i => h _ (Subtype.prop _))
  · rfl

/-- The isomorphism onto the image. -/
def mapE (φ : A →+ B) (S : AddSubgroup A) (hφ : ∀ x ∈ S, φ x = 0 → x = 0) : S ≃+ S.map φ :=
  AddEquiv.ofBijective (φ.addSubgroupMap S) ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
    Subtype.ext (hφ x x.2 (congrArg Subtype.val hx)), φ.addSubgroupMap_surjective S⟩

theorem vol_map (φ : A →+ B) (f : B →+ (κ → ℝ)) {S : AddSubgroup A}
    (hφ : ∀ x ∈ S, φ x = 0 → x = 0) : vol f (S.map φ) = vol (f.comp φ) S := by
  have e : finrank ℤ (S.map φ) = finrank ℤ S := (mapE φ S hφ).symm.toIntLinearEquiv.finrank_eq
  by_cases hc : Fintype.card κ = finrank ℤ S
  · rw [vol_eq _ (basK S hc), vol_eq f ((basK S hc).map (mapE φ S hφ).toIntLinearEquiv)]; rfl
  · rw [vol, vol, dif_neg hc, dif_neg (e ▸ hc)]

/-- The real span of `e S`. -/
def spn (e : A →+ V) (S : AddSubgroup A) : Submodule ℝ V := Submodule.span ℝ (e '' S)

theorem mem_spn (e : A →+ V) {S : AddSubgroup A} {x : A} (hx : x ∈ S) : e x ∈ spn e S :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem spn_le {e : A →+ V} {S : AddSubgroup A} {U : Submodule ℝ V} (h : ∀ x ∈ S, e x ∈ U) :
    spn e S ≤ U := Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem mem_spn_of_nsmul {U : Submodule ℝ V} {v : V} {n : ℕ} (hn : n ≠ 0) (h : n • v ∈ U) : v ∈ U := by
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  exact (U.smul_mem_iff (Nat.cast_ne_zero.2 hn)).1 h

theorem spn_idx (e : A →+ V) {S T : AddSubgroup A} (h : T ≤ S) (h0 : T.relIndex S ≠ 0) :
    spn e T = spn e S :=
  le_antisymm (spn_le fun x hx => mem_spn e (h hx)) (spn_le fun x hx =>
    mem_spn_of_nsmul h0 (map_nsmul e _ x ▸ mem_spn e (nsmul_mem_of_idx x hx)))

theorem spn_map (φ : A →+ B) (e : B →+ V) (S : AddSubgroup A) : spn e (S.map φ) = spn (e.comp φ) S := by
  rw [spn, spn, coe_map, Set.image_image]; rfl

theorem spn_comp (q : V →ₗ[ℝ] W) (e : A →+ V) (S : AddSubgroup A) :
    spn (q.toAddMonoidHom.comp e) S = (spn e S).map q := by
  rw [spn, spn, Submodule.map_span, Set.image_image]; rfl

theorem spn_congr {e e' : A →+ V} {S : AddSubgroup A} (h : ∀ x ∈ S, e x = e' x) : spn e S = spn e' S := by
  rw [spn, spn, Set.image_congr h]

theorem exists_cmb {e : A →+ V} {S : AddSubgroup A} (b : Basis ι ℤ S) {v : V} (hv : v ∈ spn e S) :
    ∃ c, cmb (fam e b) c = v := by
  have : spn e S ≤ LinearMap.range (Fintype.linearCombination ℝ (fam e b)) :=
    spn_le fun x hx => ⟨_, cmb_fam e b ⟨x, hx⟩⟩
  exact this hv

theorem cmb_mem {U : Submodule ℝ V} {v : ι → V} (hv : ∀ i, v i ∈ U) (c : ι → ℝ) : cmb v c ∈ U :=
  U.sum_mem fun i _ => U.smul_mem _ (hv i)

/-- `e` embeds `S` as a lattice: integral functionals extend to real ones. -/
def Dsc (e : A →+ V) (S : AddSubgroup A) : Prop :=
  ∀ l : S →+ ℤ, ∃ L : V →ₗ[ℝ] ℝ, ∀ x : S, L (e x) = l x

theorem Dsc.chart {e : A →+ V} {S : AddSubgroup A} (h : Dsc e S) (b : Basis ι ℤ S) :
    ∃ p : V →ₗ[ℝ] (ι → ℝ), ∀ x : S, ∀ i, p (e x) i = b.repr x i := by
  choose L hL using fun i => h (co b i)
  exact ⟨LinearMap.pi L, fun x i => hL i x⟩

theorem fam_chart {e : A →+ V} {S : AddSubgroup A} {b : Basis ι ℤ S} {p : V →ₗ[ℝ] (ι → ℝ)}
    (hp : ∀ x : S, ∀ i, p (e x) i = b.repr x i) :
    fam (p.toAddMonoidHom.comp e) b = std _ := by
  ext i j
  change p (e (b i)) j = _
  rw [hp, Basis.repr_self]; simp [Finsupp.single_apply, std]

theorem Dsc.of_chart {e : A →+ V} {S : AddSubgroup A} (b : Basis ι ℤ S) (p : V →ₗ[ℝ] (ι → ℝ))
    (hp : ∀ i, p (e (b i)) = std ι i) : Dsc e S := fun l => by
  refine ⟨Fintype.linearCombination ℝ (fun i => (l (b i) : ℝ)) ∘ₗ p, fun x => ?_⟩
  rw [LinearMap.comp_apply, ← cmb_fam e b x, map_cmb, show p ∘ fam e b = std _ from
    funext hp, cmb_id, Fintype.linearCombination_apply]
  conv_rhs => rw [← b.sum_repr x, map_sum]
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, smul_eq_mul, smul_eq_mul, Int.cast_mul]

/-- A chart normalizing `e S`. -/
def ch (e : A →+ V) (S : AddSubgroup A) : V →ₗ[ℝ] (Fin (finrank ℤ S) → ℝ) :=
  if h : Dsc e S then (h.chart (bas S)).choose else 0

theorem fam_ch {e : A →+ V} {S : AddSubgroup A} (h : Dsc e S) :
    fam ((ch e S).toAddMonoidHom.comp e) (bas S) = std _ := by
  rw [ch, dif_pos h]; exact fam_chart (h.chart (bas S)).choose_spec

theorem vol_ch {e : A →+ V} {S : AddSubgroup A} (h : Dsc e S) :
    vol ((ch e S).toAddMonoidHom.comp e) S = 1 := by
  rw [vol_eq _ (bas S), fam_ch h, adet_one]

theorem cmb_ch {e : A →+ V} {S : AddSubgroup A} (h : Dsc e S) {v : V} (hv : v ∈ spn e S) :
    cmb (fam e (bas S)) (ch e S v) = v := by
  obtain ⟨c, rfl⟩ := exists_cmb (bas S) hv
  rw [map_cmb, show ch e S ∘ fam e (bas S) = _ from fam_ch h, cmb_id]

/-- The covolume of `e' T` relative to `e S`. -/
def rv (e : A →+ V) (S : AddSubgroup A) (e' : B →+ V) (T : AddSubgroup B) : ℝ :=
  vol ((ch e S).toAddMonoidHom.comp e') T

/-- Two lattices spanning the same space. -/
structure Cmp (e : A →+ V) (S : AddSubgroup A) (e' : B →+ V) (T : AddSubgroup B) : Prop where
  d : Dsc e S
  d' : Dsc e' T
  eq : spn e' T = spn e S

theorem finrank_le_of_spn {e : A →+ V} {S : AddSubgroup A} {e' : B →+ V} {T : AddSubgroup B}
    (h : Dsc e' T) (hs : spn e' T ≤ spn e S) : finrank ℤ T ≤ finrank ℤ S := by
  have : spn e S ≤ LinearMap.range (Fintype.linearCombination ℝ (fam e (bas S))) :=
    spn_le fun x hx => ⟨_, cmb_fam e (bas S) ⟨x, hx⟩⟩
  have h1 : LinearMap.range ((ch e' T) ∘ₗ Fintype.linearCombination ℝ (fam e (bas S))) = ⊤ := by
    rw [eq_top_iff]; intro c _
    obtain ⟨d, hd⟩ := this (hs (cmb_mem (v := fam e' (bas T)) (fun i => mem_spn e' (bas T i).2) c))
    refine ⟨d, ?_⟩
    rw [LinearMap.comp_apply, hd, map_cmb, show ch e' T ∘ fam e' (bas T) = _ from fam_ch h, cmb_id]
  have h2 := LinearMap.finrank_range_le ((ch e' T) ∘ₗ Fintype.linearCombination ℝ (fam e (bas S)))
  rwa [h1, finrank_top, finrank_fin_fun, finrank_fin_fun] at h2

namespace Cmp
variable {e : A →+ V} {S : AddSubgroup A} {e' : B →+ V} {T : AddSubgroup B} (H : Cmp e S e' T)
include H

theorem symm : Cmp e' T e S := ⟨H.d', H.d, H.eq.symm⟩

theorem rank : finrank ℤ T = finrank ℤ S :=
  le_antisymm (finrank_le_of_spn H.d' H.eq.le) (finrank_le_of_spn H.d H.eq.ge)

theorem vol_eq_fin (q : V →ₗ[ℝ] (Fin (finrank ℤ S) → ℝ)) :
    vol (q.toAddMonoidHom.comp e') T = rv e S e' T * vol (q.toAddMonoidHom.comp e) S := by
  let b := (bas T).reindex (finCongr H.rank)
  rw [vol_eq _ b, vol_eq _ (bas S), rv, vol_eq _ b, ← adet_cmb]
  refine congrArg adet (funext fun i => ?_)
  change q (e' (b i)) = cmb (q ∘ fam e (bas S)) (ch e S (e' (b i)))
  rw [← map_cmb, cmb_ch H.d (H.eq.le (mem_spn e' (b i).2))]

/-- **Independence of the chart.** -/
theorem vol_eq' (q : V →ₗ[ℝ] (κ → ℝ)) :
    vol (q.toAddMonoidHom.comp e') T = rv e S e' T * vol (q.toAddMonoidHom.comp e) S := by
  by_cases hc : Fintype.card κ = finrank ℤ S
  · let σ := Fintype.equivFinOfCardEq hc
    have k : ∀ {C : Type} [AddCommGroup C] [Module.Free ℤ C] [Module.Finite ℤ C] (f : C →+ V)
        (U : AddSubgroup C), finrank ℤ U = finrank ℤ S →
        vol (((LinearMap.funLeft ℝ ℝ σ.symm) ∘ₗ q).toAddMonoidHom.comp f) U =
          vol (q.toAddMonoidHom.comp f) U := fun f U hU => by
      let b := basK U (hc.trans hU.symm)
      rw [vol_eq _ b, vol_eq _ (b.reindex σ)]
      rw [← adet_equiv σ.symm σ.symm (fam (q.toAddMonoidHom.comp f) b)]
      congr 1; ext i j; simp [fam]
    rw [← k e' T H.rank, ← k e S rfl, H.vol_eq_fin]
  · rw [vol, vol, dif_neg hc, dif_neg (H.rank ▸ hc), mul_zero]

theorem pos : 0 < rv e S e' T := by
  have := H.vol_eq' (ch e' T)
  rw [vol_ch H.d'] at this
  exact lt_of_le_of_ne (vol_nonneg _ _) fun h => by rw [← h, zero_mul] at this; exact one_ne_zero this

theorem inv : rv e' T e S * rv e S e' T = 1 := by
  have := H.symm.vol_eq' (ch e S)
  rw [vol_ch H.d] at this; exact this.symm

theorem trans {C : Type} [AddCommGroup C] [Module.Free ℤ C] [Module.Finite ℤ C] {e'' : C →+ V}
    {U : AddSubgroup C} (H' : Cmp e' T e'' U) : rv e S e'' U = rv e' T e'' U * rv e S e' T :=
  H'.vol_eq' (ch e S)

/-- Invariance under linear maps. -/
theorem map {C D : Type} [AddCommGroup C] [Module.Free ℤ C] [Module.Finite ℤ C] [AddCommGroup D]
    [Module.Free ℤ D] [Module.Finite ℤ D] {f : C →+ W} {S' : AddSubgroup C} {f' : D →+ W}
    {T' : AddSubgroup D} (H' : Cmp f S' f' T') (q : V →ₗ[ℝ] W) (φ : A →+ C) (ψ : B →+ D)
    (hφ : S.map φ = S') (hψ : T.map ψ = T') (iφ : ∀ x ∈ S, φ x = 0 → x = 0)
    (iψ : ∀ x ∈ T, ψ x = 0 → x = 0) (eφ : ∀ x ∈ S, f (φ x) = q (e x))
    (eψ : ∀ x ∈ T, f' (ψ x) = q (e' x)) : rv f S' f' T' = rv e S e' T := by
  have := H.vol_eq' (ch f S' ∘ₗ q)
  rw [← vol_congr (f := ((ch f S').toAddMonoidHom.comp f').comp ψ) (g := (ch f S' ∘ₗ q).toAddMonoidHom.comp e')
      fun x hx => congrArg (ch f S') (eψ x hx),
    ← vol_congr (f := ((ch f S').toAddMonoidHom.comp f).comp φ) (g := (ch f S' ∘ₗ q).toAddMonoidHom.comp e)
      fun x hx => congrArg (ch f S') (eφ x hx),
    ← vol_map φ _ iφ, ← vol_map ψ _ iψ, hφ, hψ, vol_ch H'.d, mul_one] at this
  exact this

end Cmp

theorem rv_idx {e : A →+ V} {S T : AddSubgroup A} (hd : Dsc e S) (h : T ≤ S)
    (h0 : T.relIndex S ≠ 0) : rv e S e T = T.relIndex S := by
  rw [rv, vol_idx _ h h0, vol_ch hd, mul_one]

theorem rv_idx_right {e : A →+ V} {S : AddSubgroup A} {e' : B →+ V} {T T' : AddSubgroup B}
    (h : T' ≤ T) (h0 : T'.relIndex T ≠ 0) : rv e S e' T' = T'.relIndex T * rv e S e' T :=
  vol_idx _ h h0

end grp

end

end OrbitGeom.Tor
