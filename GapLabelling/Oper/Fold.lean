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

public import GapLabelling.Oper.Blocks

@[expose] public section

section
/-!
# Folding matrices over the plane algebra into a single operator, and the main theorem
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory GapLabelling.Shared GapLabelling.Arith Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

theorem hasSum_fintype_prod {κ ι : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι → ℝ}
    {r : κ → ℝ} (h : ∀ i, HasSum (f i) (r i)) :
    HasSum (fun x : κ × ι => f x.1 x.2) (∑ i, r i) := by
  have h1 : ∀ i, HasSum (fun x : κ × ι => if x.1 = i then f i x.2 else 0) (r i) := fun i => by
    have hinj : Function.Injective (Prod.mk (β := ι) i) := fun _ _ e => congrArg Prod.snd e
    refine (hinj.hasSum_iff fun x hx => ite_eq_right fun e => hx ⟨x.2, by rw [← e]⟩).1 ?_
    simpa [Function.comp_def] using h i
  simpa using hasSum_sum (s := Finset.univ) fun i _ => h1 i

variable {o : Off}

/-! ### Moving between orbit components -/

theorem coeFn_cmask (c : Idx) (ξ : PH) :
    (cmask o c ξ : Pl × Lam → ℂ) =ᵐ[planeMeasure] fun q => if orb o q = c then ξ q else 0 := by
  filter_upwards [coeFn_mask (measurableSet_comp o c) ξ] with q h
  unfold cmask; rw [h]
  by_cases hq : orb o q = c <;> simp [Set.indicator, comp, hq]

theorem star_cmask (c : Idx) : star (cmask o c) = cmask o c := star_mask _

theorem cmask_mul_self (c : Idx) : cmask o c * cmask o c = cmask o c := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_cmask c (cmask o c ξ), coeFn_cmask c ξ] with q h1 h2
  rw [mul_ap, h1, h2]; split_ifs <;> rfl

theorem cmask_mul_ne {c c' : Idx} (h : c ≠ c') : cmask o c * cmask o c' = 0 := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_cmask c (cmask o c' ξ), coeFn_cmask c' ξ,
    Lp.coeFn_zero ℂ 2 planeMeasure] with q h1 h2 h3
  change cmask o c (cmask o c' ξ) q = (0 : PH) q
  rw [h1, h2, h3]
  by_cases hq : orb o q = c <;> simp [hq, h]

theorem rtr_mul_cmask (c : Idx) : rtr (lift c) * cmask o 0 = cmask o c * rtr (lift c) := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_rtr (lift c) (cmask o 0 ξ),
    (mp_rtr (lift c)).quasiMeasurePreserving.ae (coeFn_cmask 0 ξ),
    coeFn_cmask c (rtr (lift c) ξ), coeFn_rtr (lift c) ξ] with q h1 h2 h3 h4
  rw [mul_ap, mul_ap, h1, h2, h3, h4, orb_add]
  simp [sub_eq_zero]

theorem rtr_mul_neg (l : Lam) : rtr l * rtr (-l) = 1 := by rw [← rtr_add]; simp [rtr_zero]
theorem rtr_neg_mul (l : Lam) : rtr (-l) * rtr l = 1 := by rw [← rtr_add]; simp [rtr_zero]

variable (o) in
/-- The partial isometry carrying component `0` onto component `c`. -/
def mv (c : Idx) : POp := rtr (lift c) * cmask o 0

theorem star_mv (c : Idx) : star (mv o c) = cmask o 0 * rtr (-lift c) := by
  rw [mv, star_mul, star_cmask, star_rtr]

theorem star_mv_mul_self (c : Idx) : star (mv o c) * mv o c = cmask o 0 := by
  rw [star_mv, mv, mul_assoc, ← mul_assoc (rtr _), rtr_neg_mul, one_mul, cmask_mul_self]

theorem mv_mul_star (c : Idx) : mv o c * star (mv o c) = cmask o c := by
  rw [star_mv, mv, mul_assoc, ← mul_assoc (cmask o 0), cmask_mul_self, ← mul_assoc,
    rtr_mul_cmask, mul_assoc, rtr_mul_neg, mul_one]

theorem star_mv_mul_ne {c c' : Idx} (h : c ≠ c') : star (mv o c) * mv o c' = 0 := by
  have e1 : star (mv o c) = star (mv o c) * cmask o c := by
    rw [← mv_mul_star, ← mul_assoc, star_mv_mul_self, star_mv, ← mul_assoc, cmask_mul_self]
  have e2 : mv o c' = cmask o c' * rtr (lift c') := rtr_mul_cmask c'
  rw [e1, e2, mul_assoc, ← mul_assoc (cmask o c), cmask_mul_ne h]; simp

theorem mv_mul_cmask (c : Idx) : mv o c * cmask o 0 = mv o c := by
  rw [mv, mul_assoc, cmask_mul_self]

theorem cmask_mul_star_mv (c : Idx) : cmask o 0 * star (mv o c) = star (mv o c) := by
  rw [star_mv, ← mul_assoc, cmask_mul_self]

theorem cmask_put (m : Idx) (x : HX o) : cmask o 0 ((piece o m 0).put x) = (piece o m 0).put x := by
  apply Lp.ext
  filter_upwards [coeFn_cmask 0 ((piece o m 0).put x), (piece o m 0).coeFn_put_of_notMem x]
    with q h1 h2
  rw [h1]
  split_ifs with h
  · rfl
  · exact (h2 fun h' => h h'.2).symm

theorem inner_put_left (m : Idx) (y : HX o) (ξ : PH) :
    ⟪(piece o m 0).put y, ξ⟫_ℂ = ⟪y, (piece o m 0).get ξ⟫_ℂ := adjoint_inner_left _ _ _

theorem get_cmask (m : Idx) (ξ : PH) :
    (piece o m 0).get (cmask o 0 ξ) = (piece o m 0).get ξ :=
  ext_inner_left ℂ fun y => by
    rw [← inner_put_left, ← inner_put_left, ← inner_star_left, star_cmask, cmask_put]

theorem hasSum_get (ξ : PH) :
    HasSum (fun m => ‖(piece o m 0).get ξ‖ ^ 2) (‖cmask o 0 ξ‖ ^ 2) := by
  have e : comp o 0 = ⋃ m, bset o m 0 := by ext q; simp [comp, bset]
  simp only [Piece.norm_sq_get]
  rw [cmask, norm_sq_mask, e]
  exact hasSum_integral_iUnion (fun m => measurableSet_bset o m 0)
    (fun m m' h => Set.disjoint_left.2 fun q h1 h2 => h (h1.1.symm.trans h2.1))
    (integrable_norm_sq ξ).integrableOn

/-! ### Folding -/

/-- The component used for the `i`-th coordinate. -/
def cp {k : ℕ} (i : Fin k) : Idx := ((i : ℕ), 0)

theorem cp_injective {k : ℕ} : Function.Injective (cp (k := k)) := fun i j h => by
  simpa [cp, Fin.ext_iff] using h

theorem star_mv_mul_mv {k : ℕ} (i j : Fin k) :
    star (mv o (cp i)) * mv o (cp j) = if i = j then cmask o 0 else 0 := by
  split_ifs with h
  · rw [h, star_mv_mul_self]
  · exact star_mv_mul_ne (cp_injective.ne h)

variable (o) in
/-- The operator on `PH` folding a matrix into distinct orbit components. -/
def fold {k : ℕ} (A : Matrix (Fin k) (Fin k) POp) : POp :=
  ∑ i, ∑ j, mv o (cp i) * A i j * star (mv o (cp j))

theorem inner_mv (c : Idx) (x y : PH) : ⟪mv o c x, y⟫_ℂ = ⟪x, (star (mv o c)) y⟫_ℂ :=
  (inner_star_right _ _ _).symm

theorem star_mv_mv_apply {k : ℕ} (i j : Fin k) (x : PH) :
    (star (mv o (cp i))) (mv o (cp j) x) = if i = j then cmask o 0 x else 0 := by
  rw [← mul_ap, star_mv_mul_mv]; split_ifs <;> rfl

theorem star_sum' {κ : Type*} (s : Finset κ) (f : κ → POp) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  simp only [star_eq_adjoint, map_sum]

theorem star_fold {k : ℕ} (A : Matrix (Fin k) (Fin k) POp) : star (fold o A) = fold o (star A) := by
  unfold fold
  simp only [star_sum', star_mul, star_star, Matrix.star_apply, mul_assoc]
  exact Finset.sum_comm

theorem fold_sub {k : ℕ} (A B : Matrix (Fin k) (Fin k) POp) :
    fold o A - fold o B = fold o (A - B) := by
  simp [fold, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem fold_mul {k : ℕ} (A : Matrix (Fin k) (Fin k) POp) {B : Matrix (Fin k) (Fin k) POp}
    (hB : ∀ i j, B i j ∈ planeAlgebra o) : fold o (A * B) = fold o A * fold o B := by
  have key : ∀ i j j' l, mv o (cp i) * A i j * star (mv o (cp j)) *
      (mv o (cp j') * B j' l * star (mv o (cp l))) =
      if j = j' then mv o (cp i) * (A i j * B j l) * star (mv o (cp l)) else 0 := by
    intro i j j' l
    have : mv o (cp i) * A i j * star (mv o (cp j)) *
        (mv o (cp j') * B j' l * star (mv o (cp l))) =
        mv o (cp i) * A i j * ((star (mv o (cp j)) * mv o (cp j')) * B j' l) *
          star (mv o (cp l)) := by simp only [mul_assoc]
    rw [this, star_mv_mul_mv]
    split_ifs with h
    · subst h
      simp only [mul_assoc]
      rw [← mul_assoc (cmask o 0), cmask_comm o (hB j l), mul_assoc (B j l),
        cmask_mul_star_mv]
    · simp
  have lhs : fold o (A * B) = ∑ i, ∑ j, ∑ l,
      mv o (cp i) * (A i j * B j l) * star (mv o (cp l)) := by
    simp only [fold, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [lhs]
  conv_rhs => rw [fold, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fold, Finset.mul_sum, key]
  simp

theorem star_mv_fold_mv {k : ℕ} (A : Matrix (Fin k) (Fin k) POp) (i j : Fin k) :
    star (mv o (cp i)) * fold o A * mv o (cp j) = cmask o 0 * A i j * cmask o 0 := by
  have key : ∀ i' j', star (mv o (cp i)) * (mv o (cp i') * A i' j' * star (mv o (cp j'))) *
      mv o (cp j) = (star (mv o (cp i)) * mv o (cp i')) * A i' j' *
        (star (mv o (cp j')) * mv o (cp j)) := fun _ _ => by simp only [mul_assoc]
  simp only [fold, Finset.mul_sum, Finset.sum_mul, key, star_mv_mul_mv]
  simp [ite_mul, mul_ite, apply_ite]

variable (o) in
/-- The projection onto the components used for folding. -/
def suppK (k : ℕ) : POp := ∑ i : Fin k, cmask o (cp i)

theorem suppK_eq {k : ℕ} : suppK o k = ∑ i : Fin k, mv o (cp i) * star (mv o (cp i)) := by
  simp [suppK, mv_mul_star]

theorem suppK_mul_mv {k : ℕ} (i : Fin k) : suppK o k * mv o (cp i) = mv o (cp i) := by
  rw [suppK_eq, Finset.sum_mul]
  simp only [mul_assoc, star_mv_mul_mv, mul_ite, mul_zero]
  simp [mv_mul_cmask]

theorem star_suppK (k : ℕ) : star (suppK o k) = suppK o k := by
  rw [suppK, star_sum']; simp only [star_cmask]

theorem suppK_mul_fold {k : ℕ} (A : Matrix (Fin k) (Fin k) POp) :
    suppK o k * fold o A = fold o A := by
  simp only [fold, Finset.mul_sum, ← mul_assoc, suppK_mul_mv]

theorem fold_mul_suppK {k : ℕ} (A : Matrix (Fin k) (Fin k) POp) :
    fold o A * suppK o k = fold o A := by
  have := congrArg star (suppK_mul_fold (o := o) (star A))
  rwa [star_mul, star_fold, star_star, star_suppK] at this

theorem norm_sq_mv (c : Idx) (x : PH) : ‖mv o c x‖ ^ 2 = ‖cmask o 0 x‖ ^ 2 := by
  rw [← re_inner_self, ← re_inner_self, inner_mv, ← mul_ap, star_mv_mul_self,
    ← inner_star_right (cmask o 0), star_cmask, ← mul_ap, cmask_mul_self]

theorem norm_sq_suppK (k : ℕ) (x : PH) :
    ‖suppK o k x‖ ^ 2 = ∑ i : Fin k, ‖cmask o 0 ((star (mv o (cp i))) x)‖ ^ 2 := by
  have hss : suppK o k * suppK o k = suppK o k := by
    conv_lhs => rw [suppK_eq (k := k) |> fun h => congrArg (suppK o k * ·) h]
    simp only [Finset.mul_sum, ← mul_assoc, suppK_mul_mv]; exact suppK_eq.symm
  have : ⟪suppK o k x, suppK o k x⟫_ℂ = ⟪x, suppK o k x⟫_ℂ := by
    rw [← inner_star_right, star_suppK, ← mul_ap, hss]
  rw [← re_inner_self, this, suppK_eq, sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← norm_sq_mv (cp i), ← re_inner_self, mul_ap, inner_mv,
    ← mul_ap (star (mv o (cp i))) (mv o (cp i)), star_mv_mul_self,
    ← mul_ap (cmask o 0), cmask_mul_star_mv, inner_star_left]

variable (o) in
/-- The frame of blocks in the folded picture. -/
def frame (k : ℕ) : Frame 10 (mu o) (Fin k × Idx) PH where
  V a := mv o (cp a.1) ∘L (piece o a.2 0).put
  supp := suppK o k
  inner_same a x y := by
    simp only [comp_apply]
    rw [inner_mv, ← mul_ap, star_mv_mul_self, cmask_put, Piece.inner_put]
  inner_ne a b hab x y := by
    obtain ⟨i, m⟩ := a
    obtain ⟨j, l⟩ := b
    simp only [comp_apply]
    rw [inner_mv, star_mv_mv_apply]
    split_ifs with h
    · subst h
      rw [cmask_put]
      exact Piece.inner_put_of_disjoint _ _ (Set.disjoint_left.2 fun q h1 h2 =>
        hab (by rw [h1.1.symm.trans h2.1])) _ _
    · exact inner_zero_right _
  supp_V a x := by simp only [comp_apply]; rw [← mul_ap, suppK_mul_mv]
  star_supp := star_suppK k
  parseval x := by
    rw [norm_sq_suppK]
    refine hasSum_fintype_prod (f := fun i m => ‖adjoint (mv o (cp i) ∘L (piece o m 0).put) x‖ ^ 2)
      fun i => ?_
    convert hasSum_get ((star (mv o (cp i))) x) using 3 with m
    rw [adjoint_comp, Piece.put, adjoint_adjoint]; rfl

theorem C_frame {k : ℕ} (i : Fin k) (m : Idx) (x : PH) :
    (frame o k).C (i, m) x = (piece o m 0).get ((star (mv o (cp i))) x) := by
  change adjoint (mv o (cp i) ∘L adjoint (piece o m 0).get) x = _
  rw [adjoint_comp, adjoint_adjoint]; rfl

theorem blk_fold {k : ℕ} (A : Matrix (Fin k) (Fin k) POp) (a b : Fin k × Idx) :
    (frame o k).blk a b (fold o A) = blk0 o a.2 b.2 (A a.1 b.1) := by
  obtain ⟨i, m⟩ := a
  obtain ⟨j, l⟩ := b
  ext1 x
  rw [Frame.blk_apply, C_frame]
  change (piece o m 0).get ((star (mv o (cp i)) * fold o A * mv o (cp j))
    ((piece o l 0).put x)) = (piece o m 0).get (A i j ((piece o l 0).put x))
  rw [star_mv_fold_mv, mul_ap, mul_ap, cmask_put, get_cmask]

/-! ### The transfer -/

theorem corner_fold {k : ℕ} {A : Matrix (Fin k) (Fin k) POp}
    (hA : ∀ i j, FinBlk o (A i j)) : ∃ F, (frame o k).Corner F (fold o A) := by
  choose F hF using fun i j => (hA i j).2
  let U : Finset Idx := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => F i j
  have hU : ∀ i j m, m ∉ U → m ∉ F i j := fun i j m hm h =>
    hm (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2
      ⟨j, Finset.mem_univ _, h⟩⟩)
  obtain ⟨h1, h2⟩ := (frame o k).cut_eq_of_blk (F := Finset.univ ×ˢ U)
    (suppK_mul_fold A) (fold_mul_suppK A) fun a b h => by
      rw [blk_fold]
      simp only [Finset.mem_product, Finset.mem_univ, true_and] at h
      exact hF _ _ _ _ (h.imp (hU _ _ _) (hU _ _ _))
  exact ⟨_, h1, h2, fun a b => by rw [blk_fold]; exact (hA _ _).1 _ _⟩

theorem continuous_fold {k : ℕ} :
    Continuous fun A : Fin k → Fin k → POp => fold o (Matrix.of A) := by
  unfold fold
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have : Continuous fun A : Fin k → Fin k → POp => Matrix.of A i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact (continuous_const.mul this).mul continuous_const

theorem fold_loc {k : ℕ} {A : Matrix (Fin k) (Fin k) POp}
    (hA : ∀ i j, A i j ∈ planeAlgebra o) : fold o A ∈ (frame o k).Loc := by
  let S : Set (Fin k → Fin k → POp) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => (Submodule.span ℂ (gens o) : Set POp)
  have hS : (fun i j => A i j) ∈ closure S := by
    simp only [S, closure_pi_set, Set.mem_univ_pi]
    exact hA
  refine map_mem_closure continuous_fold hS fun B hB => corner_fold fun i j => ?_
  exact finBlk_of_mem_span (hB i trivial j trivial)

theorem isStarProjection_fold {k : ℕ} {p : Matrix (Fin k) (Fin k) POp}
    (hp : ∀ i j, p i j ∈ planeAlgebra o) (h : IsStarProjection p) :
    IsStarProjection (fold o p) :=
  ⟨by change fold o p * fold o p = fold o p; rw [← fold_mul p hp, h.isIdempotentElem.eq],
    by change star (fold o p) = fold o p; rw [star_fold, h.isSelfAdjoint.star_eq]⟩

theorem val_diag_nonneg {k : ℕ} {p : Matrix (Fin k) (Fin k) POp} (h : IsStarProjection p)
    (i : Fin k) (S : Set Pl) : 0 ≤ (val (p i i) S 0).re := by
  have e : p i i = ∑ j, star (p j i) * p j i := by
    have : star p * p = p := by rw [h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq]
    conv_lhs => rw [← this]
    rfl
  rw [e, val, sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [inner_star_mul, re_inner_self]
  positivity

theorem norm_sq_ev {k : ℕ} {p : Matrix (Fin k) (Fin k) POp}
    (hp : ∀ i j, p i j ∈ planeAlgebra o) (h : IsStarProjection p) (i : Fin k) (m : Idx) :
    ‖fold o p ((frame o k).ev (i, m))‖ ^ 2 = (val (p i i) (tile o m) (lift m)).re := by
  have hq := isStarProjection_fold hp h
  rw [← re_inner_self, ← inner_star_mul, hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq,
    val, ← put_traceVec]
  change (⟪mv o (cp i) ((piece o m 0).put _),
    fold o p (mv o (cp i) ((piece o m 0).put _))⟫_ℂ).re = _
  rw [inner_mv, ← mul_ap, ← mul_ap, star_mv_fold_mv, mul_ap, mul_ap, cmask_put,
    ← inner_star_left, star_cmask, cmask_put]

theorem mem_traceRange_of_isPProjTrace {r : ℝ} (hr : IsPProjTrace o r) :
    r ∈ traceRange 10 (mu o) := by
  obtain ⟨k, p, t, hp, h, ht, rfl⟩ := hr
  have hs : HasSum (fun b => ‖fold o p ((frame o k).ev b)‖ ^ 2) (∑ i, t i) := by
    convert hasSum_fintype_prod fun i => hasSum_tiles o (hp i i) (val_diag_nonneg h i) (ht i)
      using 2 with b
    exact norm_sq_ev hp h b.1 b.2
  rw [← hs.tsum_eq]
  exact Frame.hs_mem_traceRange (isStarProjection_fold hp h) (fold_loc hp) hs.summable

/-- The Cantor system with its invariant measure and trace. -/
theorem systemExists : SystemExists := fun o =>
  ⟨X o, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, mu o,
    isCantorSet, isFreeAction, isMinimalAction, inferInstance, Invariant.preserving,
    frequencyModule_le_areaGroup, frequencyModule_le_traceRange,
    (AddSubgroup.closure_le _).2 fun _ hr => mem_traceRange_of_isPProjTrace hr⟩

end

end GapLabelling.Oper
end
