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

public import ThinPart.OrbitGeom.TupleVolC
public import ThinPart.LieArith.Rational
public import ThinPart.GapTheory.ExpGen

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace OrbitGeom

open Matrix Finset ThinPart Module LieArith Shared
open scoped Classical ENNReal

noncomputable section

/-! # Components of the automorphism group met by conjugate families

Let `f` be an automorphism over `k` conjugating a spanning family `a`, which moves `x` by at
most `R`, to a family moving `y` by at most `R`. Then the real matrix `y⁻¹ f x` and its
inverse have entries at most `exp (diamExp n D M d R)`. Such matrices meet at most
`exp (C (r + 1))` cosets of the adjoint group. -/

open Real

variable {k : Type} [Field k] [NumberField k] {D n : ℕ} {ck : Bracket D k}
  {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ}

/-! ### Automorphisms commuting with `k` -/

/-- Automorphisms of `c` commuting with the action of `k`. -/
def kAut (P : Proj ck c φ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g | PreservesBracket c (g : Mat n ℝ) ∧ ∀ r, Commute (g : Mat n ℝ) (P.scal r)}
  one_mem' := ⟨preserves_one, fun r => Commute.one_left _⟩
  mul_mem' ha hb := ⟨preserves_mul ha.1 hb.1, fun r => (ha.2 r).mul_left (hb.2 r)⟩
  inv_mem' ha := ⟨preserves_inv ha.1, fun r => (ha.2 r).units_inv_left⟩

/-- Elements of the adjoint group. -/
def kAut.ofG (P : Proj ck c φ) : AdjointGroup c →* kAut P :=
  Subgroup.inclusion fun g hg => ⟨adjointGroup_le hg, fun r => P.commute_scal hg r⟩

theorem preserves_real (P : Proj ck c φ) {a : Mat D k} (ha : PreservesBracket ck a) :
    PreservesBracket c (P.real a) := fun u v => by
  have : (brL c).compr₂ (mulVecLin (P.real a)) =
      (brL c).compl₁₂ (mulVecLin (P.real a)) (mulVecLin (P.real a)) :=
    LinearMap.ext_on_range P.span fun x => LinearMap.ext_on_range P.span fun y => by
      simp [P.real_mulVec, ← P.br_eq, ha x y]
  simpa using LinearMap.congr_fun₂ this u v

/-- The realization of an automorphism over `k`. -/
def kAut.ofK (P : Proj ck c φ) (f : (Mat D k)ˣ) (hf : PreservesBracket ck (f : Mat D k)) :
    kAut P :=
  ⟨Units.map P.real.toMonoidHom f, preserves_real P hf, fun r => (P.commute_scal_real r _).symm⟩

theorem commute_idem_kAut {P : Proj ck c φ} (g : kAut P) (σ : k →+* ℂ) :
    Commute (cplx n (mat g)) (idem (realC P) σ) :=
  commute_idem_of (realC P) (X := cplx n (mat g)) (fun r => (g.2.2 r).map (cplx n)) σ

/-- The action on a block. -/
def kRep {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) : kAut P →* Mat D ℂ where
  toFun g := (blk h σ).loc (cplx n (mat g))
  map_one' := by change (blk h σ).loc (cplx n 1) = _; rw [map_one, Block.loc_one]
  map_mul' g g' := by
    change (blk h σ).loc (cplx n (mat g * mat g')) = _
    rw [map_mul, Block.loc_mul _ _ (commute_idem_kAut g' σ)]

theorem kRep_ofG {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) (g : AdjointGroup c) :
    kRep h σ (kAut.ofG P g) = locRep h σ g := rfl

theorem kRep_ofK {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) (f : (Mat D k)ˣ)
    (hf : PreservesBracket ck (f : Mat D k)) : kRep h σ (kAut.ofK P f hf) = (f : Mat D k).map σ :=
  (blk h σ).loc_ρ _

theorem blkL_kRep {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) (g : kAut P) (u : Vec D ℂ) :
    blkL h σ (kRep h σ g *ᵥ u) = cplx n (mat g) *ᵥ blkL h σ u := by
  rw [blkL_apply, blkL_apply, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ u) ((blk h σ).emb_loc (commute_idem_kAut g σ))

theorem kRep_pres {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) (g : kAut P) :
    (kRep h σ g)ᵀ * blkForm h σ * kRep h σ g = blkForm h σ := by
  have e : (blk h σ).emb * kRep h σ g = cplx n (mat g) * (blk h σ).emb :=
    (blk h σ).emb_loc (commute_idem_kAut g σ)
  have hg : (cplx n (mat g))ᵀ * cplx n (killingMat c) * cplx n (mat g) =
      cplx n (killingMat c) := by
    rw [← cplx_transpose, ← map_mul, ← map_mul, gram_of_preserves (g := g.1) g.2.1]
  rw [blkForm]
  calc _ = ((blk h σ).emb * kRep h σ g)ᵀ * cplx n (killingMat c) *
        ((blk h σ).emb * kRep h σ g) := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [e, transpose_mul]
        conv_rhs => rw [← hg]
        simp only [Matrix.mul_assoc]

theorem norm_mulVec_le_of_kRep {P : Proj ck c φ} (h : MultFree P) {M : ℝ} (hM : 0 ≤ M)
    (hMe : ∀ e ∈ centIdem c, ∀ z, ‖e *ᵥ z‖ ≤ M * ‖z‖) {g : kAut P} {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ σ u, ‖blkL h σ (kRep h σ g *ᵥ u)‖ ≤ b * ‖blkL h σ u‖) (u : Vec n ℝ) :
    ‖mat g *ᵥ u‖ ≤ n * M * b * ‖u‖ := by
  rw [← norm_cvec, ← cplx_mulVec_cvec, ← norm_cvec u]
  set z := cvec u
  have e : cplx n (mat g) *ᵥ z = ∑ σ : Pl P, cplx n (mat g) *ᵥ (idem (realC P) σ *ᵥ z) := by
    rw [← mulVec_sum, ← sum_mulVec]
    conv_lhs => rw [← one_mulVec z, ← sum_emb_pr h]
    simp only [Block.emb_pr]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ σ : Pl P, ‖cplx n (mat g) *ᵥ (idem (realC P) σ *ᵥ z)‖ ≤ b * (M * ‖z‖) := fun σ => by
    have := hg σ ((blk h σ).pr *ᵥ z)
    rw [blkL_kRep, blkL_apply, mulVec_mulVec _ (blk h σ).emb, (blk h σ).emb_pr] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      (hMe _ ⟨k, _, _, D, ck, φ, P, σ, rfl⟩ z) hb)
  refine (sum_le_sum fun σ _ => this σ).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_subtype]
  have hc : ((plSet P).card : ℝ) ≤ n := by exact_mod_cast card_plSet_le h
  calc _ ≤ (n : ℝ) * (b * (M * ‖z‖)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-! ### The bound for a conjugator -/

/-- Comparison on one block across a conjugator `f`. -/
theorem blkL_le_of_conj (hc : IsSemisimple c) {P : Proj ck c φ} (h : MultFree P) (σ : Pl P)
    {a : Fin D × Fin D → Mat D k} {g g' : Fin D × Fin D → AdjointGroup c}
    (ha : ∀ i, P.real (a i) = mat (g i)) (f : kAut P)
    (hf : ∀ i, f * kAut.ofG P (g i) = kAut.ofG P (g' i) * f) (hd : disc a ≠ 0) {R : ℝ}
    (hR : 0 ≤ R) {x y : AdjointGroup c} (hx : ∀ i, displ (g i) x ≤ R)
    (hy : ∀ i, displ (g' i) y ≤ R) (u : Vec D ℂ) :
    ‖blkL h σ (kRep h σ ((kAut.ofG P y)⁻¹ * f * kAut.ofG P x) *ᵥ u)‖ ≤
      exp (logConst (Fin D) 1 + logSlope (Fin D) * R +
        max (-log ‖(σ : k →+* ℂ) (disc a)‖) 0) * ‖blkL h σ u‖ := by
  let τ := kRep h σ
  let X := kAut.ofG P x
  let Y := kAut.ofG P y
  have hinv : ∀ z, τ z * τ z⁻¹ = 1 := fun z => by rw [← map_mul]; simp
  let L' : Vec D ℂ →ₗ[ℂ] Vec n ℂ := blkL h σ ∘ₗ toLin' (τ X⁻¹)
  have hL' : Function.Injective L' := (blkL_injective h σ).comp fun a b hab => by
    have := congrArg (τ X *ᵥ ·) hab
    simpa [mulVec_mulVec, hinv] using this
  have bdd : ∀ (z g₀ : AdjointGroup c), displ g₀ z ≤ R → ∀ u,
      ‖blkL h σ (τ (kAut.ofG P z)⁻¹ *ᵥ (τ (kAut.ofG P g₀) *ᵥ u))‖ ≤
        exp R * ‖blkL h σ (τ (kAut.ofG P z)⁻¹ *ᵥ u)‖ := fun z g₀ hz u => by
    have := norm_blkL_le h σ (z⁻¹ * (g₀ * z)) (locRep h σ z⁻¹ *ᵥ u)
    rw [mulVec_mulVec, ← map_mul, show z⁻¹ * (g₀ * z) * z⁻¹ = z⁻¹ * g₀ by group, map_mul,
      ← mulVec_mulVec] at this
    exact this.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 hz) (norm_nonneg _))
  have hτ : ∀ i, (a i).map σ = τ (kAut.ofG P (g i)) := fun i => (locRep_eq h σ (ha i)).symm
  have := ind_le_exp (b := fun i => (a i).map σ) (by rw [disc_map]; simpa using hd)
    hR hL' (blkForm_ne hc h σ) (kRep_pres h σ (X * Y⁻¹ * f)) (hinv _)
    (fun i u => by rw [hτ]; exact bdd x _ (hx i) u)
    (fun i u => by
      have := bdd y _ (hy i) (τ f *ᵥ u)
      simp only [mulVec_mulVec, ← map_mul] at this
      rw [← hf] at this
      simp only [L', LinearMap.comp_apply, toLin'_apply, mulVec_mulVec, hτ]
      change ‖blkL h σ ((τ X⁻¹ * (τ (X * Y⁻¹ * f) * τ _)) *ᵥ u)‖ ≤
        exp R * ‖blkL h σ ((τ X⁻¹ * τ (X * Y⁻¹ * f)) *ᵥ u)‖
      rw [← map_mul, ← map_mul, ← map_mul,
        show X⁻¹ * (X * Y⁻¹ * f) = Y⁻¹ * f by group,
        show X⁻¹ * (X * Y⁻¹ * f * kAut.ofG P (g i)) = Y⁻¹ * (f * kAut.ofG P (g i)) by group]
      exact this) (τ X *ᵥ u)
  simp only [L', LinearMap.comp_apply, toLin'_apply, mulVec_mulVec, disc_map] at this
  change ‖blkL h σ ((τ X⁻¹ * (τ (X * Y⁻¹ * f) * τ X)) *ᵥ u)‖ ≤ _ * ‖blkL h σ ((τ X⁻¹ * τ X) *ᵥ u)‖
    at this
  rwa [← map_mul, ← map_mul, ← map_mul, show X⁻¹ * (X * Y⁻¹ * f * X) = Y⁻¹ * f * X by group,
    inv_mul_cancel, map_one, one_mulVec] at this

theorem Compl.entLe_of_conj {P : Proj ck c φ} (Q : Compl P) (hn : 0 < n) (hc : IsSemisimple c)
    {M : ℝ} (hM : 0 ≤ M) (hMe : ∀ e ∈ centIdem c, ∀ z, ‖e *ᵥ z‖ ≤ M * ‖z‖)
    {a : Fin D × Fin D → Mat D k} {g g' : Fin D × Fin D → AdjointGroup c}
    (ha : ∀ i, PreservesBracket ck (a i) ∧ P.real (a i) = mat (g i))
    (hint : ∀ i j, IsIntegral ℤ (a i * a j).trace) (f : kAut P)
    (hf : ∀ i, f * kAut.ofG P (g i) = kAut.ofG P (g' i) * f) (hd : disc a ≠ 0) {R : ℝ}
    (hR : 0 ≤ R) {x y : AdjointGroup c} (hx : ∀ i, displ (g i) x ≤ R)
    (hy : ∀ i, displ (g' i) y ≤ R) :
    EntLe (mat ((kAut.ofG P y)⁻¹ * f * kAut.ofG P x)) (exp (diamExp n D M (finrank ℚ k) R)) := by
  have h0 := logConst_nonneg (n := Fin D) le_rfl
  have h1 := logSlope_nonneg (n := Fin D)
  let t : Pl P → ℝ := fun σ => logConst (Fin D) 1 + logSlope (Fin D) * R +
    max (-log ‖(σ : k →+* ℂ) (disc a)‖) 0
  have ht : ∀ σ, 0 ≤ t σ := fun σ => by simp only [t]; positivity
  have hle : ∀ σ, t σ ≤ ∑ σ, t σ := fun σ => single_le_sum (fun σ _ => ht σ) (mem_univ σ)
  have h2 := (link_of_injective (fun σ : Pl P => (σ : k →+* ℂ)) Subtype.val
    Subtype.val_injective (fun _ _ => rfl) (disc a)).trans
    (Q.sum_negLog_disc_le hn ha hint hd hR hx)
  have h3 : (Fintype.card (Pl P) : ℝ) ≤ n := by
    rw [Fintype.card_subtype]; exact_mod_cast card_plSet_le Q.free
  have h4 := mul_le_mul_of_nonneg_right h3
    (show 0 ≤ logConst (Fin D) 1 + logSlope (Fin D) * R by positivity)
  have h5 : ∑ σ, t σ + n * M ≤ diamExp n D M (finrank ℚ k) R := by
    simp only [t, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, diamExp]
    linarith
  refine (entLe_of_norm (norm_mulVec_le_of_kRep Q.free hM hMe (b := exp (∑ σ, t σ))
    (exp_pos _).le fun σ u => (blkL_le_of_conj hc Q.free σ (fun i => (ha i).2) f hf hd hR hx hy
      u).trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (hle σ)) (norm_nonneg _)))).mono ?_
  refine le_trans ?_ (exp_le_exp.2 h5)
  rw [exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (n * M)]) (by positivity)

/-! ### Counting cosets of the adjoint group -/

/-- The adjoint group is normal in the automorphism group. -/
theorem conj_mem_adjointGroup {f g : GL (Fin n) ℝ} (hf : f ∈ autGroup c)
    (hg : g ∈ AdjointGroup c) : f * g * f⁻¹ ∈ AdjointGroup c := by
  rw [mem_adjointGroup] at hg ⊢
  refine subset_component (s := (fun g => f * g * f⁻¹) '' connectedComponentIn (autSet c) 1)
    (isPreconnected_connectedComponentIn.image _ (by fun_prop)) ⟨1, mem_connectedComponentIn one_mem_autSet, by simp⟩
    ?_ ⟨g, hg, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  exact (autGroup c).mul_mem ((autGroup c).mul_mem hf (connectedComponentIn_subset _ _ hg))
    ((autGroup c).inv_mem hf)

/-- Automorphisms close to `1` lie in the adjoint group. -/
theorem exists_entLe_mem_adjointGroup (hc : IsSemisimple c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ autGroup c, EntLe ((g : Mat n ℝ) - 1) ε → g ∈ AdjointGroup c := by
  let fl : (Fin n → Fin n → ℝ) → Mat n ℝ := fun A => A
  have hcont : Continuous fl := continuous_id
  let o : Fin n → Fin n → ℝ := (1 : Mat n ℝ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.tendsto o).eventually (GapTheory.eventually_exists_mexp hc))
  refine ⟨ε / 2, by positivity, fun g hg hle => ?_⟩
  have hd : dist (α := Fin n → Fin n → ℝ) (g : Mat n ℝ) o < ε :=
    lt_of_le_of_lt ((dist_pi_le_iff (r := ε / 2) (by positivity)).2 fun i =>
      (dist_pi_le_iff (by positivity)).2 fun j => hle i j) (half_lt_self hε)
  obtain ⟨x, hx⟩ := hball hd hg
  have : g = (GapTheory.expG hc x : GL (Fin n) ℝ) := Units.ext hx
  rw [this]; exact (GapTheory.expG hc x).2

/-- Counting by a finite code. -/
theorem card_le_of_grid {α κ : Type*} (S : Finset α) (K : Finset κ) (code : α → κ) {m : ℝ}
    (hm0 : 0 ≤ m) (hK : ∀ a ∈ S, code a ∈ K)
    (hm : ∀ T : Finset α, T ⊆ S → (∀ a ∈ T, ∀ b ∈ T, code a = code b) → (T.card : ℝ) ≤ m) :
    (S.card : ℝ) ≤ m * K.card := by
  calc (S.card : ℝ) = ∑ j ∈ K, ((S.filter fun a => code a = j).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hK]; push_cast; rfl
    _ ≤ ∑ _j ∈ K, m := sum_le_sum fun j _ => hm _ (filter_subset _ _) fun a ha b hb =>
        (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Counting cosets.** If at most `m` objects have matrices `w` in one coset of the adjoint
group, and all `w` and `w⁻¹` have entries at most `exp r`, then there are at most
`m exp (C (r + 1))` objects. -/
theorem exists_card_cosets_le (hc : IsSemisimple c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} (S : Finset α) (w : α → GL (Fin n) ℝ) (r m : ℝ), 0 ≤ r →
      0 ≤ m → (∀ a ∈ S, w a ∈ autGroup c ∧ EntLe (w a : Mat n ℝ) (exp r) ∧
        EntLe (((w a)⁻¹ : GL (Fin n) ℝ) : Mat n ℝ) (exp r)) →
      (∀ T : Finset α, T ⊆ S → (∀ a ∈ T, ∀ b ∈ T, (w a)⁻¹ * w b ∈ AdjointGroup c) →
        (T.card : ℝ) ≤ m) → (S.card : ℝ) ≤ m * exp (C * (r + 1)) := by
  obtain ⟨ε, hε, hmem⟩ := exists_entLe_mem_adjointGroup hc
  set E : ℝ := (n + 1) / ε with hE
  have hE0 : 0 < E := by positivity
  refine ⟨(n * n) * (2 * E + 6), by positivity, fun {α} S w r m hr hm0 hw hm => ?_⟩
  set N : ℕ := ⌈exp (2 * r) * E⌉₊ with hN
  have hN1 : exp (2 * r) * E ≤ N := Nat.le_ceil _
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  have hN2 : (N : ℝ) ≤ exp (2 * r) * E + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  let δ : ℝ := exp r / N
  have hδ : 0 < δ := by positivity
  have hNδ : (N : ℝ) * δ = exp r := by simp only [δ]; field_simp
  let F : Finset (Fin n × Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let code : α → Fin n × Fin n → ℤ := fun a p => ⌊(w a : Mat n ℝ) p.1 p.2 / δ⌋
  refine (card_le_of_grid S F code hm0 (fun a ha => ?_) fun T hT he =>
    hm T hT fun a ha b hb => ?_).trans (mul_le_mul_of_nonneg_left ?_ hm0)
  · refine Fintype.mem_piFinset.2 fun p => ?_
    have h := abs_le.1 ((hw a ha).2.1 p.1 p.2)
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor, le_div_iff₀ hδ]; push_cast; linarith
    · rw [Int.floor_le_iff, div_lt_iff₀ hδ]; push_cast; linarith
  · obtain ⟨ha1, -, ha3⟩ := hw a (hT ha)
    refine hmem _ ((autGroup c).mul_mem ((autGroup c).inv_mem ha1) (hw b (hT hb)).1) ?_
    have hdiff : EntLe ((w b : Mat n ℝ) - (w a : Mat n ℝ)) δ := fun i j => by
      have e : ⌊(w a : Mat n ℝ) i j / δ⌋ = ⌊(w b : Mat n ℝ) i j / δ⌋ := congrFun (he a ha b hb) (i, j)
      have := Int.abs_sub_lt_one_of_floor_eq_floor e.symm
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
      exact this.le
    have hprod := ha3.mul hdiff
    rw [Matrix.mul_sub, Units.inv_mul, ← Units.val_mul] at hprod
    refine hprod.mono ?_
    have : exp r * δ ≤ 1 / E := by
      have e : exp r * δ = exp (2 * r) / N := by
        simp only [δ]; rw [← mul_div_assoc, ← exp_add, ← two_mul]
      rw [e, le_div_iff₀ hE0, div_mul_eq_mul_div, div_le_one hNpos]
      exact hN1
    calc (n : ℝ) * (exp r * δ) ≤ (n + 1) * (1 / E) := by gcongr; linarith
      _ = ε := by rw [hE]; field_simp
  · have hcard : (F.card : ℝ) = (2 * N + 1) ^ (n * n) := by
      simp only [F, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ,
        Fintype.card_prod, Fintype.card_fin]
      rw [show ((N : ℤ) + 1 - -N).toNat = 2 * N + 1 by omega]; push_cast; rfl
    rw [hcard]
    have e1 : 1 ≤ exp (2 * r) := one_le_exp (by positivity)
    have e2 : 2 * (N : ℝ) + 1 ≤ exp (2 * r + (2 * E + 4)) := by
      rw [exp_add]
      have := add_one_le_exp (2 * E + 4)
      nlinarith
    refine (pow_le_pow_left₀ (by positivity) e2 _).trans ?_
    rw [← exp_nat_mul, exp_le_exp]; push_cast
    have := mul_self_nonneg (n : ℝ)
    nlinarith [mul_nonneg (mul_nonneg this hE0.le) hr, mul_nonneg this hr]

end

end OrbitGeom
