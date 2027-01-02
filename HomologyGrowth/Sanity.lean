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

public import HomologyGrowth.Defs
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
public import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal

@[expose] public section

/-!
# Sanity checks

Checks that the definitions of `Challenge.lean` mean what is intended and that the
hypotheses of both theorems can be met. Nothing in the proof depends on this module.
-/

open NumberField IsDedekindDomain Filter Topology HomologyGrowth
open scoped TensorProduct Matrix

namespace HomologyGrowth.Sanity

set_option linter.unusedSectionVars false

noncomputable section

/-! ## Homology growth -/

section Growth
variable {Γ : Type} [Group Γ]

/-- `H_0(Λ; K) = K`, so `b_0 = 1/[Γ:Λ]`. -/
theorem betti_zero (Λ : Subgroup Γ) (K : Type) [Field K] : betti Λ K 0 = 1 / (Λ.index : ℝ) := by
  unfold betti
  rw [(groupHomology.H0IsoOfIsTrivial (Rep.trivial K Λ K)).toLinearEquiv.finrank_eq]
  simp

/-- `H_1(Λ; ℤ)` is the abelianization, as in §1.1 of arXiv:1509.01711v2. -/
def h1 (Λ : Type) [Group Λ] : Hom Λ ℤ 1 ≃+ Additive (Group.Abelianization Λ) :=
  (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ Λ ℤ)).trans
    (TensorProduct.rid ℤ _).toAddEquiv

theorem mem_tors (Λ : Type) [Group Λ] (j : ℕ) (x : Hom Λ ℤ j) :
    x ∈ AddCommGroup.torsion (Hom Λ ℤ j) ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0 :=
  isOfFinAddOrder_iff_nsmul_eq_zero

/-- A left coset `gΛ` is fixed by `γ` iff `γ ∈ gΛg⁻¹` (arXiv:1509.01711v2,
Lemma 12; arXiv:2106.13051v3, §10.1). -/
theorem fixed_iff (Λ : Subgroup Γ) (γ g : Γ) :
    (g : Γ ⧸ Λ) ∈ MulAction.fixedBy (Γ ⧸ Λ) γ ↔ g⁻¹ * γ * g ∈ Λ := by
  change ((γ * g : Γ) : Γ ⧸ Λ) = g ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

/-- A Farber sequence (arXiv:2106.13051v3, Definition 10.1). -/
def Farber (Λ : ℕ → Subgroup Γ) : Prop :=
  (∀ i, (Λ i).FiniteIndex) ∧ ∀ γ : Γ, γ ≠ 1 → Tendsto (fun i ↦ fixRatio (Λ i) γ) atTop (𝓝 0)

theorem Farber.admissible {Λ : ℕ → Subgroup Γ} (h : Farber Λ) : Admissible Λ :=
  ⟨h.1, fun γ hγ ↦ h.2 γ (by rintro rfl; exact hγ IsOfFinOrder.one)⟩

theorem fixRatio_normal (Λ : Subgroup Γ) [Λ.Normal] {γ : Γ} (hγ : γ ∉ Λ) : fixRatio Λ γ = 0 := by
  have : MulAction.fixedBy (Γ ⧸ Λ) γ = ∅ := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      simp only [Set.mem_empty_iff_false, iff_false, fixed_iff]
      intro h
      apply hγ
      have := Subgroup.Normal.conj_mem (H := Λ) _ h g
      simpa [mul_assoc] using this
  simp [fixRatio, this]

/-- Residual chains (nested finite index normal subgroups with trivial intersection) are
admissible. -/
theorem residual_admissible (Λ : ℕ → Subgroup Γ) (hfin : ∀ i, (Λ i).FiniteIndex)
    (hnorm : ∀ i, (Λ i).Normal) (hanti : Antitone Λ) (hres : ⨅ i, Λ i = ⊥) : Admissible Λ := by
  refine Farber.admissible ⟨hfin, fun γ hγ ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, γ ∉ Λ k := by
    by_contra h
    push Not at h
    exact hγ (Subgroup.mem_bot.1 (hres ▸ Subgroup.mem_iInf.2 h))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with i hi
  have := hnorm i
  exact (fixRatio_normal (Λ i) fun h ↦ hk (hanti hi h)).symm

/-- The uniform bound gives the pointwise limit for each field. -/
theorem vanishes_betti {n : ℕ} (h : Vanishes Γ n) {Λ : ℕ → Subgroup Γ} (hΛ : Admissible Λ)
    {j : ℕ} (hj : j ≤ n) (K : Type) [Field K] :
    Tendsto (fun i ↦ betti (Λ i) K j) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h Λ hΛ j hj).2.2 ε hε)
  refine ⟨N, fun i hi ↦ ?_⟩
  have h0 : 0 ≤ betti (Λ i) K j := by unfold betti; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact hN i hi K

/-- In degree 0 the conclusion forces the index to tend to infinity. -/
theorem index_tendsto {n : ℕ} (h : Vanishes Γ n) {Λ : ℕ → Subgroup Γ} (hΛ : Admissible Λ) :
    Tendsto (fun i ↦ ((Λ i).index : ℝ)) atTop atTop := by
  have h0 := vanishes_betti h hΛ (Nat.zero_le n) ℚ
  simp only [betti_zero, one_div] at h0
  have hpos : ∀ i, (0 : ℝ) < (Λ i).index := fun i ↦ by
    have := hΛ.1 i
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have : Tendsto (fun i ↦ ((Λ i).index : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (Eventually.of_forall fun i ↦ inv_pos.2 (hpos i))
  simpa [Pi.inv_def] using this.inv_tendsto_nhdsGT_zero

end Growth

/-! ## Splitting of places -/

theorem zeroDiv_iff {A ι : Type} {B : ι → Type} [Ring A] [∀ i, Field (B i)] [Nonempty ι]
    (e : A ≃+* ∀ i, B i) : (∃ x : A, x ≠ 0 ∧ ¬ IsUnit x) ↔ ∃ i j : ι, i ≠ j := by
  classical
  constructor
  · rintro ⟨x, hx0, hx⟩
    by_contra hc
    push Not at hc
    have : Subsingleton ι := ⟨hc⟩
    have : Unique ι := uniqueOfSubsingleton (Classical.arbitrary ι)
    let e' := e.trans (RingEquiv.piUnique B)
    exact hx (by simpa using (IsUnit.mk0 (e' x) (by simpa using hx0)).map e'.symm)
  · rintro ⟨i, j, hij⟩
    refine ⟨e.symm (Pi.single i 1), fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrFun (congrArg e h) i
      simp at this
    · have := (Pi.isUnit_iff.1 (h.map e)) j
      simp [hij.symm] at this

section Places
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open scoped AdicCompletionExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- `Splits E v` at a finite place: at least two places of `E` lie above `v`. -/
theorem splits_fin_iff (v : FinPlace F)
    [Nonempty {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal}] :
    Splits E (.inr v : Place F) ↔
      ∃ w w' : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver v.asIdeal}, w ≠ w' :=
  zeroDiv_iff (v.adicCompletionSemilocalEquiv F (𝓞 E) E).toRingEquiv

/-- `Splits E v` at an archimedean place: at least two places of `E` lie above `v`. -/
theorem splits_inf_iff (v : InfinitePlace F)
    [Nonempty {w : InfinitePlace E // w.LiesOver v}] :
    Splits E (.inl v : Place F) ↔ ∃ w w' : {w : InfinitePlace E // w.LiesOver v}, w ≠ w' :=
  zeroDiv_iff (TauCeti.GlobalNumberFields.infiniteSemilocalEquiv E v).toRingEquiv

end Places

/-! ## `S`-integers -/

section SInt
variable {F : Type} [Field F] [NumberField F]

/-- The denominators allowed in `InLS` are exactly the elements of `O_F` that are units
outside `S`. -/
theorem suppIn_iff (S : Finset (FinPlace F)) (a : 𝓞 F) :
    SuppIn S a ↔ a ≠ 0 ∧ ∀ v : FinPlace F, v ∉ S → v.valuation F (a : F) = 1 := by
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h v ha ↦ ?_⟩
  · exact (v.valuation_eq_one_iff_notMem (K := F)).2 fun ha ↦ hv (h v ha)
  · by_contra hv
    exact (v.valuation_eq_one_iff_notMem (K := F)).1 (h v hv) ha

/-- With `S = ∅`, `L_S = L`. -/
theorem inLS_empty {D : Type} [DivisionRing D] [Algebra F D] {m : ℕ}
    (L : Submodule (𝓞 F) (Fin m → D)) (x : Fin m → D) : InLS ∅ L x ↔ x ∈ L := by
  constructor
  · rintro ⟨a, ⟨ha0, ha⟩, hx⟩
    have hu : IsUnit a := by
      by_contra hnu
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {a})
        (by rwa [Ne, Ideal.span_singleton_eq_top])
      have hmem : a ∈ M := hle (Ideal.mem_span_singleton_self a)
      have hne : M ≠ ⊥ := by rintro rfl; exact ha0 (by simpa using hmem)
      simpa using ha ⟨M, hM.isPrime, hne⟩ hmem
    obtain ⟨u, rfl⟩ := hu
    rw [show ((u : 𝓞 F) : F) • x = (u : 𝓞 F) • x from algebraMap_smul F _ _] at hx
    simpa using L.smul_mem ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) hx
  · intro hx
    exact ⟨1, ⟨one_ne_zero, fun v hv ↦ absurd ((Ideal.eq_top_iff_one _).2 hv) v.isPrime.ne_top⟩,
      by simpa using hx⟩

/-- Every group `H` has an `S`-arithmetic subgroup: the stabilizer of a lattice. -/
theorem exists_sArith {D : Type} [DivisionRing D] [Algebra F D] {m : ℕ} (H : Subgroup (GL (Fin m) D)) (S : Finset (FinPlace F)) [Module.Finite F D] :
    ∃ Γ : Subgroup H, IsSArith H S Γ := by
  let L : Submodule (𝓞 F) (Fin m → D) :=
    Submodule.span (𝓞 F) (Set.range (Module.finBasis F (Fin m → D)))
  refine ⟨stab H S L, L, Submodule.fg_span (Set.finite_range _), ?_, .refl _⟩
  rw [Submodule.span_span_of_tower, Module.Basis.span_eq]

end SInt

/-! ## Forms and groups -/

def idInv (F : Type) [Field F] : Involution F F :=
  ⟨id, fun _ _ ↦ rfl, fun a b ↦ mul_comm a b, fun _ ↦ rfl, fun _ ↦ rfl⟩

def conjInv {F E : Type} [Field F] [Field E] [Algebra F E] (τ : E ≃ₐ[F] E)
    (hτ : ∀ x, τ (τ x) = x) : Involution F E :=
  ⟨τ, map_add τ, fun a b ↦ by rw [map_mul, mul_comm], hτ, τ.commutes⟩

/-- The diagonal hermitian form `∑ ι(x_k) c_k y_k`. -/
def diagForm {F D : Type} [Field F] [Field D] [Algebra F D] (ι : Involution F D) {m : ℕ}
    (c : Fin m → D) (hc : ∀ k, ι.toFun (c k) = c k) : Form ι 1 m where
  h x y := ∑ k, ι.toFun (x k) * c k * y k
  add_left x x' y := by simp [ι.map_add, add_mul, Finset.sum_add_distrib]
  add_right x y y' := by simp [mul_add, Finset.sum_add_distrib]
  smul_right x y d := by simp [rmul, Finset.sum_mul, mul_assoc]
  symm x y := by
    rw [one_smul, show ι.toFun (∑ k, ι.toFun (x k) * c k * y k) =
      ∑ k, ι.toFun (ι.toFun (x k) * c k * y k) from map_sum (AddMonoidHom.mk' ι.toFun ι.map_add) _ _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ι.map_mul, ι.map_mul, ι.involutive, hc]; ring

/-! ## Weights -/

-- `Sp_10`: quaternionic hermitian form in five variables, degree 2.
example : wUnif 1 5 - 1 = 2 := rfl
-- `SO(p,6)`, `p ≥ 6`: degree 2; `ρ = 5`: degree 1.
example : wSig 6 - 1 = 2 ∧ wSig 5 - 1 = 1 ∧ wSig 0 = 0 ∧ wSig 1 = 1 ∧ wSig 3 = 1 := by decide
-- `SO(n,2)`, as in arXiv:1509.01711v2, Theorem 6: only degree 0.
example : wSig 2 - 1 = 0 := rfl
example : wUnif 2 8 = 3 ∧ wUnif 3 11 = 3 ∧ wUnif 5 17 = 3 ∧ wUnif 5 4 = 0 := by decide

/-! ## An instance of Theorem A: `SU_4` of the standard form over `ℚ(√2)/ℚ` -/

instance : Fact (¬ IsSquare (2 : ℚ)) := ⟨by
  rintro ⟨r, hr⟩
  exact irrational_sqrt_two ⟨r, by
    have : ((r : ℝ)) * r = 2 := by exact_mod_cast hr.symm
    rcases le_or_gt 0 (r : ℝ) with h | h
    · rw [← this, Real.sqrt_mul_self h]
    · exfalso
      have h2 : √2 = -(r : ℝ) := by rw [← this, ← neg_mul_neg, Real.sqrt_mul_self (by linarith)]
      exact irrational_sqrt_two ⟨-r, by simp [h2]⟩⟩⟩

abbrev E2 := QuadraticAlgebra ℚ 2 0

instance : NumberField E2 where

theorem exists_zeroDiv {F L : Type} [Field F] [Field L] [Algebra F L] {c : F} [Fact (¬ IsSquare c)]
    (h : IsSquare (algebraMap F L c)) :
    ∃ x : L ⊗[F] QuadraticAlgebra F c 0, x ≠ 0 ∧ ¬ IsUnit x := by
  obtain ⟨r, hr⟩ := h
  let e := QuadraticAlgebra.baseChangeEquiv (R := F) L c 0
  let x : QuadraticAlgebra L (algebraMap F L c) (algebraMap F L 0) := ⟨r, 1⟩
  refine ⟨e.symm x, fun h0 ↦ ?_, fun hu ↦ ?_⟩
  · have : x = 0 := (e.apply_symm_apply x).symm.trans ((congrArg e h0).trans (map_zero e))
    exact one_ne_zero (congrArg QuadraticAlgebra.im this)
  · have := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp (hu.map e)
    rw [e.apply_symm_apply, QuadraticAlgebra.norm_def] at this
    apply this.ne_zero
    simp only [x, hr, map_zero]; ring

def LocSq {F : Type} [Field F] [NumberField F] (c : F) : Place F → Prop
  | .inl v => IsSquare (algebraMap F v.Completion c)
  | .inr v => IsSquare (algebraMap F (v.adicCompletion F) c)

theorem splits_quad {F : Type} [Field F] [NumberField F] (c : F) [Fact (¬ IsSquare c)]
    {v : Place F} (h : LocSq c v) : Splits (QuadraticAlgebra F c 0) v := by
  rcases v with v | v
  · exact exists_zeroDiv (L := v.Completion) h
  · exact exists_zeroDiv (L := v.adicCompletion F) h

theorem splits_E2 : Splits E2 (.inl Rat.infinitePlace : Place ℚ) := by
  have hv := Rat.isReal_infinitePlace
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  refine splits_quad (2 : ℚ) (v := .inl Rat.infinitePlace) ⟨e.symm √2, e.injective ?_⟩
  rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt (by norm_num), eq_ratCast,
    map_ratCast]
  norm_num

def ι2 : Involution ℚ E2 := conjInv QuadraticAlgebra.starAlgEquiv star_star

theorem ι2_moves : ∃ e : E2, ι2.toFun (algebraMap E2 E2 e) ≠ algebraMap E2 E2 e :=
  ⟨⟨0, 1⟩, fun h ↦ by
    have := congrArg QuadraticAlgebra.im h
    change (star (⟨0, 1⟩ : E2)).im = 1 at this
    norm_num at this⟩

def stdForm (m : ℕ) : Form ι2 1 m := diagForm ι2 (fun _ ↦ 1) fun _ ↦ map_one _

theorem stdForm_nondeg (m : ℕ) : (stdForm m).Nondeg := by
  intro x hx
  funext k
  have := hx (Pi.single k 1)
  simp only [stdForm, diagForm, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  change star (x k) = 0 at this
  simpa using this

/-- The hypotheses of `ThmA` are satisfiable and give vanishing up to degree 2 for `m = 4`. -/
theorem instanceA (hA : ThmA) : ∃ Γ : Subgroup (G E2 1 (stdForm 4)),
    IsSArith (G E2 1 (stdForm 4)) (∅ : Finset (FinPlace ℚ)) Γ ∧ Vanishes Γ 2 := by
  obtain ⟨Γ, hΓ⟩ := exists_sArith (F := ℚ) (G E2 1 (stdForm 4)) (∅ : Finset (FinPlace ℚ))
  exact ⟨Γ, hΓ, (hA ℚ E2 E2 1 4 ι2 (stdForm 4) ∅ (QuadraticAlgebra.finrank_eq_two _ _) le_rfl
    (by simp) ι2_moves (by norm_num) (stdForm_nondeg 4) (Or.inr rfl)
    ⟨.inl _, trivial, splits_E2⟩).2 Γ hΓ⟩

/-! ## An instance of Theorem B: `SO_17` over `ℚ` at the prime 2 -/

def qForm (l : ℕ) : Form (idInv ℚ) 1 l := diagForm (idInv ℚ) (fun _ ↦ 1) fun _ ↦ rfl

theorem qForm_aniso (l : ℕ) : (qForm l).Aniso := by
  intro x hx
  simp only [qForm, diagForm, idInv, id, mul_one] at hx
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (x k)] at hx
  funext k
  simpa using hx k (Finset.mem_univ k)

def v2 : FinPlace ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩

theorem instanceB (hB : ThmB) : ∃ Γ : Subgroup (G ℚ 1 (qForm 17)),
    IsSArith (F := ℚ) _ {v2} Γ ∧ Vanishes Γ 2 := by
  obtain ⟨Γ, hΓ⟩ := exists_sArith (F := ℚ) (G ℚ 1 (qForm 17)) {v2}
  exact ⟨Γ, hΓ, ((hB ℚ 17).1 (idInv ℚ) (qForm 17) (qForm_aniso 17)).2 {v2} (.inr v2)
    (Finset.mem_singleton_self _) (by change 1 ≤ 3; norm_num) Γ hΓ⟩

/-- The positive definite form has `ρ = 0` at the real place. -/
theorem rho_qForm (l : ℕ) : rho (qForm l) Rat.isReal_infinitePlace = 0 := by
  unfold rho
  rw [Nat.min_eq_zero_iff]
  right
  unfold posIndex
  refine Nat.eq_zero_of_le_zero (csSup_le ⟨0, ⊥, by simp, by simp⟩ ?_)
  rintro k ⟨W, rfl, hW⟩
  rw [Nat.le_zero]
  by_contra hk
  have : W ≠ ⊥ := by rintro rfl; simp at hk
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  obtain ⟨a, ha, hpos⟩ := hW x hx hx0
  have hnn : 0 ≤ (qForm l).h x x := by
    simp only [qForm, diagForm, idInv, id, mul_one]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k)
  have ha' : a = (qForm l).h x x := ha
  have : (0 : ℝ) ≤ a := by rw [ha']; exact_mod_cast hnn
  simp at hpos
  linarith


end

end HomologyGrowth.Sanity
