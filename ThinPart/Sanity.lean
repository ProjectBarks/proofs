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

public import ThinPart.Definitions
public import ThinPart.OrbitGeom.BallVol

/-!
# Sanity checks

Checks that the definitions of `Challenge.lean` mean what is intended. Nothing in the proof
depends on this module.
-/

@[expose] public section

set_option linter.all false

open MeasureTheory Filter Topology Matrix ThinPart Set
open scoped ENNReal

namespace Sanity
noncomputable section

/-! ## The example `sl₂` and its compact form `so₃` -/

section Cross
variable {R : Type} [CommRing R]

/-- `[e₀,e₁] = 2e₂`, `[e₁,e₂] = 2s e₀`, `[e₂,e₀] = 2e₁`. `s = -1` is `sl₂`, `s = 1` is `so₃`. -/
def cross (s : R) : Bracket 3 R :=
  ![![![0, 0, 0], ![0, 0, 2], ![0, -2, 0]],
    ![![0, 0, -2], ![0, 0, 0], ![2 * s, 0, 0]],
    ![![0, 2, 0], ![-2 * s, 0, 0], ![0, 0, 0]]]

theorem br_cross (s : R) (x y : Vec 3 R) : br (cross s) x y =
    ![2 * s * (x 1 * y 2 - x 2 * y 1), 2 * (x 2 * y 0 - x 0 * y 2), 2 * (x 0 * y 1 - x 1 * y 0)] := by
  ext l; fin_cases l <;> simp [br, cross, Fin.sum_univ_three] <;> ring

theorem killing_cross (s : R) (x y : Vec 3 R) :
    killing (cross s) x y = -8 * (x 0 * y 0 + s * x 1 * y 1 + s * x 2 * y 2) := by
  simp [killing, ad, cross, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem killingMat_cross (s : R) : killingMat (cross s) = diagonal ![-8, -8 * s, -8 * s] := by
  ext i j
  simp only [killingMat, of_apply, killing_cross]
  fin_cases i <;> fin_cases j <;> simp

theorem cross_map {S : Type} [CommRing S] (f : R →+* S) (s : R) :
    (cross s).map f = cross (f s) := by
  funext i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [cross, Bracket.map, map_ofNat]

end Cross

section CrossF
variable {F : Type} [Field F] [CharZero F] {s : F}

theorem cross_ss (hs : s * s = 1) : IsSemisimple (cross s) where
  alt x := by rw [br_cross]; ext l; fin_cases l <;> simp <;> ring_nf <;> simp
  jacobi x y z := by
    simp only [br_cross]; ext l; fin_cases l <;> simp <;> ring
  nondeg := by
    have : s ≠ 0 := by rintro rfl; simp at hs
    rw [killingMat_cross, det_diagonal, Fin.prod_univ_three]
    simp [this]

theorem ext3 {x y : Vec 3 F} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext l; fin_cases l <;> assumption

/-- Every nonzero ideal of `cross s` is everything. -/
theorem cross_simple (hs : s * s = 1) (I : Submodule F (Vec 3 F)) (hI : IsIdeal (cross s) I) :
    I = ⊥ ∨ I = ⊤ := by
  rw [or_iff_not_imp_left]; intro hne
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let e : Fin 3 → Vec 3 F := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  have proj : ∀ (i : Fin 3) (a : F), x + a • br (cross s) (e i) (br (cross s) (e i) x) ∈ I :=
    fun i a => I.add_mem hx (I.smul_mem _ (hI _ _ (hI _ _ hx)))
  have scal : ∀ (i : Fin 3), x i • e i ∈ I → x i ≠ 0 → e i ∈ I := fun i h hi =>
    (I.smul_mem_iff hi).1 h
  have p0 : x 0 • e 0 ∈ I := by
    convert proj 0 (1 / 4) using 1
    simp only [br_cross]; apply ext3 <;> simp [e] <;> ring
  have p1 : x 1 • e 1 ∈ I := by
    convert proj 1 (s / 4) using 1
    simp only [br_cross]; apply ext3 <;> simp [e]
    · linear_combination (x 0) * hs
    · linear_combination (x 2) * hs
  have p2 : x 2 • e 2 ∈ I := by
    convert proj 2 (s / 4) using 1
    simp only [br_cross]; apply ext3 <;> simp [e]
    · linear_combination (x 0) * hs
    · linear_combination (x 1) * hs
  have tr : ∀ (i j l : Fin 3) (a : F), e j ∈ I → a • br (cross s) (e i) (e j) = e l → e l ∈ I :=
    fun i j l a h he => he ▸ I.smul_mem a (hI _ _ h)
  have h0 : e 0 ∈ I := by
    by_cases a0 : x 0 = 0
    · by_cases a1 : x 1 = 0
      · have a2 : x 2 ≠ 0 := fun a2 => hx0 (ext3 a0 a1 a2)
        refine tr 1 2 0 (s / 2) (scal 2 p2 a2) ?_
        rw [br_cross]; apply ext3 <;> simp [e]; linear_combination hs
      · refine tr 2 1 0 (-s / 2) (scal 1 p1 a1) ?_
        rw [br_cross]; apply ext3 <;> simp [e]; linear_combination hs
    · exact scal 0 p0 a0
  have h2 : e 2 ∈ I := tr 1 0 2 (-1 / 2) h0 (by rw [br_cross]; apply ext3 <;> simp [e])
  have h1 : e 1 ∈ I := tr 2 0 1 (1 / 2) h0 (by rw [br_cross]; apply ext3 <;> simp [e])
  refine eq_top_iff.2 fun y _ => ?_
  have : y = y 0 • e 0 + y 1 • e 1 + y 2 • e 2 := by apply ext3 <;> simp [e]
  rw [this]
  exact I.add_mem (I.add_mem (I.smul_mem _ h0) (I.smul_mem _ h1)) (I.smul_mem _ h2)

theorem neg_one_sq : (-1 : F) * -1 = 1 := by norm_num

/-- The standard representation of `sl₂`. -/
def rep : Vec 3 F →ₗ[F] Mat 2 F where
  toFun x := !![x 1, x 2 - x 0; x 2 + x 0, -x 1]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r x := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem rep_apply (x : Vec 3 F) : rep x = !![x 1, x 2 - x 0; x 2 + x 0, -x 1] := rfl

theorem rep_faithful : IsFaithfulRep (cross (-1 : F)) rep := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x y => ?_⟩
  · have a := congrFun (congrFun hx 0) 0
    have b := congrFun (congrFun hx 0) 1
    have c := congrFun (congrFun hx 1) 0
    simp [rep_apply] at a b c
    apply ext3 <;> simp
    · linear_combination (c - b) / 2
    · exact a
    · linear_combination (c + b) / 2
  · rw [br_cross]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rep_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The nilpotent element `t (e₀ + e₂)`. -/
def nil (t : F) : Vec 3 F := ![t, 0, t]

/-- Its exponential in `SL₂`. -/
def uni (t : F) : Mat 2 F := !![1, 0; 2 * t, 1]

/-- The adjoint action of `uni t`. -/
def adjU (t : F) : Mat 3 F := !![1 + 2 * t ^ 2, 2 * t, -2 * t ^ 2; 2 * t, 1, -2 * t; 2 * t ^ 2, 2 * t, 1 - 2 * t ^ 2]

theorem rep_nil (t : F) : rep (nil t) = !![0, 0; 2 * t, 0] := by
  rw [rep_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp [nil]; ring

theorem nilpotent_nil (t : F) : IsNilpotent (rep (nil t)) := ⟨2, by
  rw [rep_nil, pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

theorem nilExp_nil (t : F) : nilExp (rep (nil t)) = uni t := by
  simp only [nilExp, Finset.sum_range_succ, Finset.sum_range_zero, rep_nil, pow_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [uni, Matrix.mul_apply]

theorem adjU_mulVec (t : F) (x : Vec 3 F) : adjU t *ᵥ x =
    ![(1 + 2 * t ^ 2) * x 0 + 2 * t * x 1 - 2 * t ^ 2 * x 2, 2 * t * x 0 + x 1 - 2 * t * x 2,
      2 * t ^ 2 * x 0 + 2 * t * x 1 + (1 - 2 * t ^ 2) * x 2] := by
  apply ext3 <;> simp [adjU, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem adjU_image (t : F) : IsAdjointImage rep (uni t) (adjU t) := fun x => by
  rw [adjU_mulVec]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rep_apply, uni, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem adjU_preserves (t : F) : PreservesBracket (cross (-1 : F)) (adjU t) := fun x y => by
  simp only [adjU_mulVec, br_cross]; apply ext3 <;> simp <;> ring

theorem adjU_add (t u : F) : adjU (t + u) = adjU t * adjU u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjU, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem adjU_zero : adjU (0 : F) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjU]

def adjUU (t : F) : (Mat 3 F)ˣ :=
  ⟨adjU t, adjU (-t), by rw [← adjU_add, add_neg_cancel, adjU_zero],
    by rw [← adjU_add, neg_add_cancel, adjU_zero]⟩

theorem adjU_deriv (t : F) : adjU t * ad (cross (-1 : F)) (nil 1) =
    !![4 * t, 2, -4 * t; 2, 0, -2; 4 * t, 2, -4 * t] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjU, ad, cross, nil, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end CrossF

abbrev sl2 : Bracket 3 ℝ := cross (-1)
abbrev so3 : Bracket 3 ℝ := cross 1

/-- `sl₂(ℝ)` is admissible. -/
theorem sl2_admissible : IsAdmissible sl2 := by
  refine ⟨by norm_num, cross_ss neg_one_sq, fun I hI hne => ?_⟩
  rw [(cross_simple neg_one_sq I hI).resolve_left hne]
  exact ⟨![0, 1, 0], trivial, fun h => by simpa using congrFun h 1, by simp [killing_cross]⟩

theorem so3_compact : IsCompactType so3 := fun x hx => by
  rw [killing_cross]
  by_contra h
  push Not at h
  apply hx
  apply ext3 <;> simp <;> nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

/-- The compact algebra `so₃` is not admissible. -/
theorem so3_not_admissible : ¬ IsAdmissible so3 := fun h => by
  obtain ⟨x, -, hx, hk⟩ := h.2.2 ⊤ (fun _ _ _ => trivial) top_ne_bot
  exact (so3_compact x hx).not_ge hk

/-- The complex isomorphism `so₃ ⊗ ℂ → sl₂ ⊗ ℂ`. -/
def Piso' : Mat 3 ℂ := diagonal ![1, Complex.I, Complex.I]

theorem map_ofReal (s : ℝ) : (cross s).map Complex.ofReal = cross (s : ℂ) :=
  cross_map Complex.ofRealHom s

theorem iso_so3_sl2 : IsComplexIso sl2 so3 Piso' := by
  refine ⟨by simp [Piso', Fin.prod_univ_three], fun x y => ?_⟩
  simp only [sl2, so3, map_ofReal, br_cross]
  apply ext3 <;> simp [Piso', mulVec_diagonal]
  · linear_combination (2 * (x 1 * y 2 - x 2 * y 1)) * Complex.I_sq
  · ring
  · ring

theorem sl2_absSimple : IsAbsSimple (cross (-1 : ℚ)) := by
  refine ⟨by norm_num, cross_ss neg_one_sq, ?_⟩
  rw [cross_map, map_neg, map_one]
  exact cross_simple neg_one_sq

def castV : Vec 3 ℚ →+ Vec 3 ℝ where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem zero_ss : IsSemisimple (fun _ _ _ => 0 : Bracket 0 ℝ) :=
  ⟨fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, by simp⟩

theorem sl2_proj : IsRealProjection (cross (-1 : ℚ)) sl2 castV := by
  refine ⟨0, fun _ _ _ => 0, 0, zero_ss, fun x hx => (hx (Subsingleton.elim _ _)).elim, by simp,
    fun x y => ?_, fun _ _ => Subsingleton.elim _ _, ?_⟩
  · simp only [sl2, br_cross]; apply ext3 <;> simp [castV]
  · refine eq_top_iff.2 fun p _ => ?_
    have : p = ∑ i : Fin 3, p.1 i • (castV (Pi.single i 1), (0 : Vec 3 ℚ →+ Vec 0 ℝ) (Pi.single i 1)) := by
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      ext j; fin_cases j <;> simp [castV, Fin.sum_univ_three]
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem extendRep_rep (x : Vec 3 (AlgebraicClosure ℚ)) : extendRep (rep (F := ℚ)) _ x = rep x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [extendRep, rep_apply, Fin.sum_univ_three, Matrix.sum_apply] <;> ring

def uniU {F : Type} [Field F] (t : F) : (Mat 2 F)ˣ :=
  ⟨uni t, uni (-t), by ext i j; fin_cases i <;> fin_cases j <;> simp [uni, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [uni, Matrix.mul_apply]⟩

/-- The lower triangular unipotent matrix with entry `2N` lies in the principal congruence
subgroup of level `N` of `SL₂(ℤ)`. -/
theorem uni_mem (N : ℕ) : uni (N : ℚ) ∈ congruenceSet (rep (F := ℚ)) N := by
  refine ⟨⟨uniU (N : AlgebraicClosure ℚ), Subgroup.subset_closure ⟨nil N, ?_, ?_⟩, ?_⟩, fun i j => ?_⟩
  · rw [extendRep_rep]; exact nilpotent_nil _
  · rw [extendRep_rep, nilExp_nil]; rfl
  · ext i j; fin_cases i <;> fin_cases j <;> simp [uniU, uni, map_ofNat]
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, (uni (N : ℚ) - 1 : Mat 2 ℚ) i j = N * z :=
      ⟨if i = 1 ∧ j = 0 then 2 else 0, by fin_cases i <;> fin_cases j <;> simp [uni] <;> ring⟩
    exact ⟨z, hz.trans (by simp)⟩

theorem continuous_adjU : Continuous (adjU : ℝ → Mat 3 ℝ) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [adjU] <;> fun_prop

theorem continuous_adjUU : Continuous (adjUU : ℝ → GL (Fin 3) ℝ) :=
  Units.continuous_iff.2 ⟨continuous_adjU, continuous_adjU.comp continuous_neg⟩

theorem adjUU_mem (t : ℝ) : adjUU t ∈ AdjointGroup sl2 :=
  OrbitGeom.mem_adjointGroup.2 <| OrbitGeom.subset_component (isPreconnected_range continuous_adjUU)
    ⟨0, Units.ext adjU_zero⟩ (by rintro _ ⟨u, rfl⟩; exact adjU_preserves u) ⟨t, rfl⟩

def uG (t : ℝ) : AdjointGroup sl2 := ⟨adjUU t, adjUU_mem t⟩

theorem uG_add (t u : ℝ) : uG (t + u) = uG t * uG u := Subtype.ext (Units.ext (adjU_add t u))

theorem uG_zero : uG 0 = 1 := Subtype.ext (Units.ext adjU_zero)

theorem uG_ne {t : ℝ} (ht : t ≠ 0) : uG t ≠ 1 := fun h => by
  have h2 : adjU t 1 0 = (1 : Mat 3 ℝ) 1 0 := congrFun (congrFun (congrArg mat h) 1) 0
  simp [adjU] at h2
  exact ht h2

/-- Any `Γ` containing the congruence subgroup of level `N` contains the translation. -/
theorem uG_mem (N : ℕ) (Γ : Subgroup (AdjointGroup sl2))
    (h : ∀ h ∈ congruenceSet (rep (F := ℚ)) N, ∀ g : Mat 3 ℚ, IsAdjointImage rep h g →
      ∀ γ : AdjointGroup sl2, (∀ x, (mat γ).mulVec (castV x) = castV (g.mulVec x)) → γ ∈ Γ) :
    uG N ∈ Γ := by
  refine h _ (uni_mem N) _ (adjU_image _) _ fun x => ?_
  change adjU _ *ᵥ _ = _
  simp only [adjU_mulVec]; apply ext3 <;> simp [castV]

/-- The data required by `ContainsCongruenceSubgroup` exist for `PSL₂(ℝ)`. -/
theorem sl2_contains : ContainsCongruenceSubgroup sl2 ⊤ :=
  ⟨ℚ, inferInstance, inferInstance, 3, _, castV, 2, rep, 1, sl2_absSimple, sl2_proj,
    rep_faithful, one_pos, fun _ _ _ _ _ _ => trivial⟩


/-! ## Distance and thin part -/

section Geo
variable {n : ℕ} {c : Bracket n ℝ} {K : Subgroup (AdjointGroup c)} {Q Q' : Mat n ℝ}
  {Γ Δ : Subgroup (AdjointGroup c)}

abbrev d (c : Bracket n ℝ) (K : Subgroup (AdjointGroup c)) (Q : Mat n ℝ) := ThinPart.dist c K Q

theorem d_le {g h : AdjointGroup c} {γ : ℝ → Fin n → Fin n → ℝ} {v : ℝ → Vec n ℝ}
    (hp : IsPath c K g h γ v) : d c K Q g h ≤ ENNReal.ofReal (pathLength Q v) :=
  iInf_le_of_le γ (iInf_le_of_le v (iInf_le _ hp))

theorem pathLength_const (x : Vec n ℝ) : pathLength Q (fun _ => x) = √(form Q x x) := by
  simp [pathLength]

/-- Points of one coset `gK` are at distance zero. -/
theorem d_eq_zero {g h : AdjointGroup c} (hk : h⁻¹ * g ∈ K) : d c K Q g h = 0 := by
  have hp : IsPath c K g h (fun _ => mat g) (fun _ => 0) :=
    ⟨rfl, ⟨_, hk, by rw [mul_inv_cancel_left]⟩, fun _ _ => ⟨g, rfl⟩, continuousOn_const, fun t _ => by
      rw [OrbitGeom.ad_zero, Matrix.mul_zero]; exact hasDerivWithinAt_const _ _ _⟩
  have := d_le (Q := Q) hp
  simpa [pathLength_const, OrbitGeom.form_zero_left] using this

/-- Left multiplication as a linear map on curves. -/
def lmul (A : Mat n ℝ) : (Fin n → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun g := A * Matrix.of g
  map_add' g h := Matrix.mul_add A (Matrix.of g) (Matrix.of h)
  map_smul' r g := Matrix.mul_smul A r (Matrix.of g)

theorem isPath_mul (a : AdjointGroup c) {g h : AdjointGroup c} {γ : ℝ → Fin n → Fin n → ℝ}
    {v : ℝ → Vec n ℝ} (hp : IsPath c K g h γ v) : IsPath c K (a * g) (a * h) (fun t => lmul (mat a) (γ t)) v := by
  obtain ⟨h0, ⟨k, hk, h1⟩, hin, hv, hd⟩ := hp
  refine ⟨by change mat a * Matrix.of (γ 0) = _; rw [h0]; rfl,
    ⟨k, hk, by change mat a * Matrix.of (γ 1) = _; rw [h1, mul_assoc]; rfl⟩,
    fun t ht => ?_, hv, fun t ht => ?_⟩
  · obtain ⟨x, hx⟩ := hin t ht
    exact ⟨a * x, by change mat a * Matrix.of (γ t) = _; rw [hx]; rfl⟩
  · have hdA : HasDerivWithinAt γ ((Matrix.of (γ t) * ad c (v t) : Mat n ℝ) : Fin n → Fin n → ℝ) (Icc 0 1) t := hd t ht
    have := (lmul (mat a)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hdA
    refine this.congr_deriv ?_
    exact (Matrix.mul_assoc (mat a) (Matrix.of (γ t)) (ad c (v t))).symm

theorem d_mul_le (a g h : AdjointGroup c) : d c K Q (a * g) (a * h) ≤ d c K Q g h :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun hp => d_le (isPath_mul a hp)

/-- `d` is left `G`-invariant (Section 2.4.2 of arXiv:2602.01784). -/
theorem d_mul (a g h : AdjointGroup c) : d c K Q (a * g) (a * h) = d c K Q g h :=
  le_antisymm (d_mul_le a g h) (by simpa using d_mul_le (K := K) (Q := Q) a⁻¹ (a * g) (a * h))

/-- The ball `B(R) = {g | d_X(K, gK) ≤ R}` of Section 2.4.2 of arXiv:2602.01784. -/
def ball (c : Bracket n ℝ) (K : Subgroup (AdjointGroup c)) (Q : Mat n ℝ) (R : ℝ) :
    Set (AdjointGroup c) := {g | d c K Q 1 g ≤ ENNReal.ofReal R}

/-- `ΓgK` is thin exactly when `g⁻¹ γ g` lies in the ball of radius `2R` for some `γ ≠ 1`. -/
theorem thin_iff_ball (g : AdjointGroup c) (R : ℝ) :
    g ∈ thinPart c K Q Γ R ↔ ∃ δ ∈ Γ, δ ≠ 1 ∧ g⁻¹ * δ * g ∈ ball c K Q (2 * R) := by
  refine exists_congr fun δ => and_congr_right fun _ => and_congr_right fun _ => ?_
  change d c K Q g (δ * g) ≤ _ ↔ d c K Q 1 _ ≤ _
  rw [← d_mul g⁻¹ g, inv_mul_cancel, mul_assoc]

/-- The singular locus of an orbifold lies in every thin part (Section 2.4.2 of arXiv:2602.01784). -/
theorem fixed_mem_thin {g δ : AdjointGroup c} (hδ : δ ∈ Γ) (h1 : δ ≠ 1) (hk : g⁻¹ * δ * g ∈ K)
    (R : ℝ) : g ∈ thinPart c K Q Γ R := by
  refine ⟨δ, hδ, h1, ?_⟩
  have : (δ * g)⁻¹ * g ∈ K := by
    convert K.inv_mem hk using 1; group
  change d c K Q g (δ * g) ≤ _
  rw [d_eq_zero this]; exact zero_le

theorem thin_mono {R S : ℝ} (h : R ≤ S) : thinPart c K Q Γ R ⊆ thinPart c K Q Γ S :=
  fun _ ⟨δ, hδ, h1, hd⟩ => ⟨δ, hδ, h1, hd.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

theorem thin_mono_left (h : Γ ≤ Δ) (R : ℝ) : thinPart c K Q Γ R ⊆ thinPart c K Q Δ R :=
  fun _ ⟨δ, hδ, h1, hd⟩ => ⟨δ, h hδ, h1, hd⟩

/-- The thin part is left `Γ`-invariant, so it descends to `Γ\X`. -/
theorem mul_mem_thin {a g : AdjointGroup c} (ha : a ∈ Γ) {R : ℝ} (hg : g ∈ thinPart c K Q Γ R) :
    a * g ∈ thinPart c K Q Γ R := by
  obtain ⟨δ, hδ, h1, hd⟩ := hg
  refine ⟨a * δ * a⁻¹, Γ.mul_mem (Γ.mul_mem ha hδ) (Γ.inv_mem ha), by simpa using h1, ?_⟩
  rw [show a * δ * a⁻¹ * (a * g) = a * (δ * g) by group, ThinPart.dist.eq_def]
  exact (d_mul a g (δ * g)).le.trans hd
end Geo

/-! ## A concrete path and a concrete thin point in `PSL₂(ℝ)` -/

theorem hasDerivAt_adjU (t : ℝ) :
    HasDerivAt (fun s : ℝ => (adjU s : Fin 3 → Fin 3 → ℝ))
      ((adjU t * ad sl2 (nil 1) : Mat 3 ℝ) : Fin 3 → Fin 3 → ℝ) t := by
  rw [adjU_deriv]
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have h4 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul 2) using 1; push_cast; ring
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j
  · exact h4.const_add 1
  · exact h2
  · exact ((hasDerivAt_pow 2 t).const_mul (-2)).congr_deriv (by simp; ring)
  · exact h2
  · exact hasDerivAt_const t 1
  · exact ((hasDerivAt_id t).const_mul (-2)).congr_deriv (by simp)
  · exact h4
  · exact h2
  · exact (h4.const_sub 1).congr_deriv (by simp)

/-- A horocyclic path in `PSL₂(ℝ)`. -/
theorem isPath_uG (K : Subgroup (AdjointGroup sl2)) :
    IsPath sl2 K 1 (uG 1) (fun s => adjU s) (fun _ => nil 1) :=
  ⟨by change adjU 0 = 1; exact adjU_zero, ⟨1, K.one_mem, by rw [mul_one]; rfl⟩,
    fun t _ => ⟨uG t, rfl⟩, continuousOn_const, fun t _ => (hasDerivAt_adjU t).hasDerivWithinAt⟩

/-- The base point is moved by the translation `uG 1` by at most `‖nil 1‖_Q`, so it lies in
the thin part of every group containing that translation once `R` is large enough. -/
theorem uG_thin (K : Subgroup (AdjointGroup sl2)) (Q : Mat 3 ℝ) (Γ : Subgroup (AdjointGroup sl2))
    (h : uG 1 ∈ Γ) : (1 : AdjointGroup sl2) ∈ thinPart sl2 K Q Γ (√(form Q (nil 1) (nil 1)) / 2) := by
  refine ⟨uG 1, h, uG_ne one_ne_zero, ?_⟩
  have := d_le (Q := Q) (isPath_uG K)
  rw [pathLength_const] at this
  rw [mul_one, mul_div_cancel₀ _ two_ne_zero]; exact this


end
end Sanity
