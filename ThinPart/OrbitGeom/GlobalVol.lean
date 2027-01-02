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

public import ThinPart.OrbitGeom.TupleVol
public import ThinPart.LieArith.FamCount
public import ThinPart.LieArith.Unfold
public import ThinPart.GapTheory.Effective

@[expose] public section

set_option linter.all false

/-!
# The volume of the set of points with full envelope

Let `ρ : Γ →* Matrix n n F` be a representation with integral traces over a number field `F`,
and let `Γ` act isometrically on a space `X`. Suppose that each point of `X` carries a self-dual
gauge at each of finitely many places `e i : F →+* E`, and that the traces of elements moving a
point by `r` are at most `exp (c + w σ r)` at the complex embedding `σ`, with `∑ w σ ≤ s`.

Then the points at which the elements moving them by at most `R` generate the full matrix
algebra meet a fundamental domain in measure at most `m exp (C (R + [F:ℚ]))`, where `m` bounds
the number of `Γ`-orbits of families that are conjugate by an element normalizing the lattice
spanned by `ρ(Γ)`. The constant `C` depends only on `|n|`, `K`, `c`, `s` and the number of
places.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OrbitGeom

open Finset Matrix Module Real MeasureTheory GapTheory
open scoped ENNReal

/-! ### Reduction to points with full envelope -/

section Red

open scoped Pointwise

variable {Γ X Z : Type*} [Group Γ] [PDist X] [MeasurableSpace X] [MulAction Γ X]
  [PartialOrder Z] [OrderTop Z] [MulAction Γ Z] [Countable Γ] [NbhdMeas X]

/-- The variant of `GapTheory.reduction_exp` in which the good part is the set of points with
full envelope. -/
theorem reduction_top (ν : Measure X) (hν : ν Set.univ ≠ ∞) (E : Envelopes Γ Z)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hmeas : ∀ g : Γ, Measurable fun x : X => dst x (g • x))
    (hfin : ∀ (R : ℝ) (x : X), (short Γ R x).Finite)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (K : GapOp Γ ν E.Proper r (ENNReal.ofReal (exp (-δ))))
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L) :
    ν (thinSet Γ R) ≤ ν {x | E.env (short Γ (redConst E.height 1 δ * (R + L)) x) = ⊤} +
      ENNReal.ofReal (redConst E.height 1 δ * exp (-redExp r δ * L)) * ν Set.univ := by
  have hexp := K.familyExpands hiso E.countable_proper hν ENNReal.ofReal_ne_top hr
    (lt_add_one r) hL
  set s : ℕ → ℝ := fun j => R + 4 * j * L with hs
  have hs0 : ∀ j, 0 ≤ s j := fun j => by simp only [hs]; positivity
  have hsmono : Monotone s := fun i j hij => by
    simp only [hs]; gcongr
  set Y : ℕ → Z → Set X := fun j => stableSet E R (s j) (s (j + 1)) with hY
  set A : Set X := {x | E.env (short Γ (s E.height) x) = ⊤} with hA
  have hcover : thinSet Γ R ⊆ A ∪ ⋃ j ∈ range E.height, ⋃ z, Y j z := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · right
      obtain ⟨j, hj, hst⟩ := exists_stable_step E.rank E.rank_lt E.height E.rank_lt_height
        (fun j => E.env (short Γ (s j) x)) (fun i j h => E.mono (short_mono (hsmono h) x)) hxA
      refine Set.mem_iUnion₂.2 ⟨j, mem_range.2 hj, Set.mem_iUnion.2 ⟨_, hx, rfl, hst.symm, ?_⟩⟩
      intro htop
      exact hxA (top_le_iff.1 (htop ▸ E.mono (short_mono (hsmono hj.le) x)))
  have hA' : ν A ≤ ν {x | E.env (short Γ (redConst E.height 1 δ * (R + L)) x) = ⊤} := by
    refine measure_mono fun x hx => top_le_iff.1 ?_
    have : s E.height ≤ redConst E.height 1 δ * (R + L) := by
      simpa [hs] using scale_le_redConst E.height 1 δ hR hL.le
    rw [← (show E.env (short Γ (s E.height) x) = ⊤ from hx)]
    exact E.mono (short_mono this x)
  have hY' : ∀ j, ν (⋃ z, Y j z) ≤ ENNReal.ofReal (exp (-δ)) ^ ⌊L / (r + 1)⌋₊ * ν Set.univ := by
    intro j
    refine hexp (Y j) ?_ ?_ ?_ ?_
    · intro z
      exact (measurableSet_thinSet hmeas R).inter
        ((measurableSet_short_pred hmeas _ (hfin _) fun S => E.env S = z).inter
          ((measurableSet_short_pred hmeas _ (hfin _) fun S => E.env S = z).inter
            (MeasurableSet.const _)))
    · intro γ z x
      have hinj : ∀ w : Z, γ • w = γ • z ↔ w = z := fun w => smul_left_cancel_iff γ
      have htop : γ • z ≠ ⊤ ↔ z ≠ ⊤ := by
        conv_lhs => rw [← E.smul_top γ]
        exact not_congr (smul_left_cancel_iff γ)
      simp only [hY, stableSet, Set.mem_ofPred_eq, smul_mem_thinSet hiso, short_smul hiso,
        E.conj, hinj, htop]
    · rintro z ⟨x, ⟨g, hg, hgx⟩, rfl, _, hz⟩
      have hRa : R ≤ s j := by simp only [hs]; have : 0 ≤ 4 * (j : ℝ) * L := by positivity
                               linarith
      exact ⟨hz, _, hfin _ x, one_mem_short (hs0 j) x,
        fun h hh => show dst x (h⁻¹ • x) ≤ s j by rwa [dst_smul_inv hiso],
        ⟨g, hgx.trans hRa, hg⟩, rfl⟩
    · intro z z' x
      exact stableSet_sep E hiso (by simp only [hs]; push_cast; linarith)
  calc ν (thinSet Γ R) ≤ ν (A ∪ ⋃ j ∈ range E.height, ⋃ z, Y j z) := measure_mono hcover
    _ ≤ ν A + ν (⋃ j ∈ range E.height, ⋃ z, Y j z) := measure_union_le _ _
    _ ≤ _ := add_le_add hA' ?_
  refine ((measure_biUnion_finset_le _ _).trans (sum_le_sum fun j _ => hY' j)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  gcongr
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (factor_le_redConst _ _ hr hδ hL.le)

end Red

/-! ### Families under conjugation -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Families of `|n|²` group elements, on which the group acts by conjugation. -/
def Fam (n Γ : Type*) : Type _ := n × n → Γ

namespace Fam

variable {Γ : Type*} [Group Γ]

instance : MulAction Γ (Fam n Γ) where
  smul γ g := fun i => γ * g i * γ⁻¹
  one_smul g := funext fun i => by change 1 * g i * 1⁻¹ = g i; simp
  mul_smul γ δ g := funext fun i => by
    change γ * δ * g i * (γ * δ)⁻¹ = γ * (δ * g i * δ⁻¹) * γ⁻¹; group

theorem smul_apply (γ : Γ) (g : Fam n Γ) (i : n × n) : (γ • g) i = γ * g i * γ⁻¹ := rfl

end Fam

variable {F : Type*} [Field F] [NumberField F]

/-- The absolute value of `F` induced by a complex embedding. -/
noncomputable def embAbs (σ : F →+* ℂ) : AbsoluteValue F ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by rw [map_add]; exact norm_add_le _ _

@[simp] theorem embAbs_apply (σ : F →+* ℂ) (x : F) : embAbs σ x = ‖σ x‖ := rfl

/-- Upper bound for `log ‖σ (disc b)‖` from bounds on the Gram entries. -/
theorem log_norm_disc_le {b : n × n → Matrix n n F} (hb : disc b ≠ 0) (σ : F →+* ℂ) {f : ℝ}
    (hf : ∀ i j, ‖σ (gram b i j)‖ ≤ exp f) :
    log ‖σ (disc b)‖ ≤ dim2 n * (dim2 n + f) := by
  have hpos : 0 < ‖σ (disc b)‖ := by simpa using hb
  rw [log_le_iff_le_exp hpos, exp_nat_mul, exp_add, mul_pow]
  refine (abs_disc_le (embAbs σ) hf).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h1 : ((dim2 n).factorial : ℝ) ≤ (dim2 n : ℝ) ^ dim2 n := by
    exact_mod_cast Nat.factorial_le_pow _
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [add_one_le_exp (dim2 n : ℝ)]) _)

theorem disc_conj {Γ : Type*} [Group Γ] (ρ : Γ →* Matrix n n F) (γ : Γ) (g : Fam n Γ) :
    disc (fun i => ρ ((γ • g) i)) = disc fun i => ρ (g i) := by
  unfold disc; congr 1; ext i j
  simp only [gram, of_apply, Fam.smul_apply, ← map_mul]
  rw [show γ * g i * γ⁻¹ * (γ * g j * γ⁻¹) = γ * (g i * g j) * γ⁻¹ by group, map_mul, map_mul,
    trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-! ### The global data -/

/-- Points moved by at most `|n|² R` by every member of a family with nonzero discriminant. -/
def famMoved {Γ X : Type*} [Group Γ] [PDist X] [MulAction Γ X] (ρ : Γ →* Matrix n n F)
    (g : Fam n Γ) (R : ℝ) : Set X :=
  {x | disc (fun i => ρ (g i)) ≠ 0 ∧ ∀ i, dst x (g i • x) ≤ dim2 n * R}

/-- The local comparison loss. -/
noncomputable def famLoss {E Γ ι : Type*} [NormedField E] [Group Γ] (ρ : Γ →* Matrix n n F)
    (e : ι → F →+* E) (K c : ℝ) (g : Fam n Γ) (R : ℝ) (i : ι) : ℝ :=
  logConst n K + logSlope n * (c * (dim2 n * R)) + max (-log ‖e i (disc fun j => ρ (g j))‖) 0

/-- A space `X` on which `Γ` acts isometrically. The constant `c` controls the comparison of
distances, traces and volumes; `s` bounds the total weight of the complex embeddings in the
trace bound. Two points moved little by one family are at distance controlled by the local
losses at the places `e i`. -/
structure CoreSpace {E Γ X ι : Type*} [NormedField E] [Group Γ] [PDist X] [MulAction Γ X]
    [Fintype ι] (ρ : Γ →* Matrix n n F) (e : ι → F →+* E) (vol : Set X → ℝ≥0∞) (K c s : ℝ)
    where
  w : (F →+* ℂ) → ℝ
  one_le : 1 ≤ K
  c_nonneg : 0 ≤ c
  w_nonneg : ∀ σ, 0 ≤ w σ
  sum_w_le : ∑ σ, w σ ≤ s
  integral : ∀ g, IsIntegral ℤ (ρ g).trace
  iso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y
  tr_le : ∀ (x : X) (g : Γ) (σ : F →+* ℂ), ‖σ (ρ g).trace‖ ≤ exp (c + w σ * dst x (g • x))
  near : ∀ (g : Fam n Γ) (R : ℝ), 0 ≤ R → ∀ x y : X, x ∈ famMoved ρ g R → y ∈ famMoved ρ g R →
    dst x y ≤ c * (∑ i, famLoss ρ e K c g R i + 1)
  vol_le : ∀ (x : X) (r : ℝ), 0 ≤ r → vol {y | dst x y ≤ r} ≤ ENNReal.ofReal (exp (c * (r + 1)))
  link : ∀ Δ : F, Δ ≠ 0 →
    ∑ i, max (-log ‖e i Δ‖) 0 ≤ ∑ σ : F →+* ℂ, max (-log ‖σ Δ‖) 0

/-- A space `X` on which `Γ` acts isometrically, each point carrying a self-dual gauge at each
place `e i`. The constant `c` controls the comparison of distances, operator norms, traces and
volumes; `s` bounds the total weight of the complex embeddings in the trace bound. -/
structure GlobalSpace {E Γ X ι : Type*} [NormedField E] [Group Γ] [PDist X] [MulAction Γ X]
    [Fintype ι] (ρ : Γ →* Matrix n n F) (e : ι → F →+* E) (vol : Set X → ℝ≥0∞) (K c s : ℝ)
    where
  B : ι → (n → E) →ₗ[E] (n → E) →ₗ[E] E
  N : ι → X → Gauge (NormedField.toAbsoluteValue E) (n → E)
  w : (F →+* ℂ) → ℝ
  one_le : 1 ≤ K
  c_nonneg : 0 ≤ c
  w_nonneg : ∀ σ, 0 ≤ w σ
  sum_w_le : ∑ σ, w σ ≤ s
  integral : ∀ g, IsIntegral ℤ (ρ g).trace
  iso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y
  tr_le : ∀ (x : X) (g : Γ) (σ : F →+* ℂ), ‖σ (ρ g).trace‖ ≤ exp (c + w σ * dst x (g • x))
  selfDual : ∀ i x, SelfDual (B i) (N i x) K
  op_le : ∀ i (x : X) (g : Γ) u,
    N i x ((ρ g).map (e i) *ᵥ u) ≤ exp (c * dst x (g • x)) * N i x u
  dst_le : ∀ (x y : X) (t : ι → ℝ), (∀ i, 0 ≤ t i) → (∀ i u, N i x u ≤ exp (t i) * N i y u) →
    (∀ i u, N i y u ≤ exp (t i) * N i x u) → dst x y ≤ c * (∑ i, t i + 1)
  vol_le : ∀ (x : X) (r : ℝ), 0 ≤ r → vol {y | dst x y ≤ r} ≤ ENNReal.ofReal (exp (c * (r + 1)))
  link : ∀ Δ : F, Δ ≠ 0 →
    ∑ i, max (-log ‖e i Δ‖) 0 ≤ ∑ σ : F →+* ℂ, max (-log ‖σ Δ‖) 0

/-- The hypothesis `link` holds when the places are attached injectively to complex
embeddings. -/
theorem link_of_injective {E ι : Type*} [NormedField E] [Fintype ι] (e : ι → F →+* E)
    (σ : ι → F →+* ℂ) (hσ : Function.Injective σ) (h : ∀ i x, ‖e i x‖ = ‖σ i x‖) (Δ : F) :
    ∑ i, max (-log ‖e i Δ‖) 0 ≤ ∑ τ : F →+* ℂ, max (-log ‖τ Δ‖) 0 := by
  classical
  simp only [h]
  rw [← sum_image (f := fun τ : F →+* ℂ => max (-log ‖τ Δ‖) 0) fun i _ j _ hij => hσ hij]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _

variable (n) in
/-- The total size of the traces of triple products of members of a family. -/
def heightBound (c s d R : ℝ) : ℝ := c * d + s * (3 * (dim2 n * R))

variable (n) in
/-- The exponent in the global bound; `k` is the number of places. -/
noncomputable def globExp (K c s : ℝ) (k d : ℕ) (R : ℝ) : ℝ :=
  let H := heightBound n c s d R
  let T := k * (logConst n K + logSlope n * (c * (dim2 n * R))) + dim2 n * (dim2 n * d + H)
  (dim2 n * dim2 n : ℕ) * (dim2 n * (2 * H + dim2 n * d)) + LieArith.cntExp (LieArith.nInv n) d (2 * H) +
    c * (c * (T + 1) + 1)

variable (n) in
/-- The constant in the global bound. -/
noncomputable def globConst (K c s : ℝ) (k : ℕ) : ℝ :=
  globExp n K c s k 1 0 + globExp n K c s k 0 1

theorem globExp_le {K c s : ℝ} (hK : 1 ≤ K) (hc : 0 ≤ c) (hs : 0 ≤ s) (k : ℕ) {d : ℕ}
    (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) : globExp n K c s k d R ≤ globConst n K c s k * (R + d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 ≤ globExp n K c s k 0 0 := by
    have := logConst_nonneg (n := n) hK
    have := logSlope_nonneg (n := n)
    simp only [globExp, heightBound, LieArith.cntExp]; positivity
  have e1 : globExp n K c s k d R = globExp n K c s k 0 0 +
      d * (globExp n K c s k 1 0 - globExp n K c s k 0 0) +
      R * (globExp n K c s k 0 1 - globExp n K c s k 0 0) := by
    simp only [globExp, heightBound, LieArith.cntExp]; push_cast; ring
  have hA : globExp n K c s k 0 0 ≤ globExp n K c s k 1 0 := by
    have := logSlope_nonneg (n := n)
    simp only [globExp, heightBound, LieArith.cntExp]
    gcongr <;> norm_num
  have hB : globExp n K c s k 0 0 ≤ globExp n K c s k 0 1 := by
    have := logSlope_nonneg (n := n)
    simp only [globExp, heightBound, LieArith.cntExp]
    gcongr <;> norm_num
  rw [e1, globConst]
  nlinarith [mul_nonneg hR (h0.trans hA), mul_nonneg (zero_le_one.trans hd') (h0.trans hB),
    mul_nonneg hR h0, mul_nonneg (sub_nonneg.2 hd') h0]

namespace CoreSpace

variable {E Γ X ι : Type*} [NormedField E] [Group Γ] [PDist X] [MulAction Γ X] [Fintype ι]
  {ρ : Γ →* Matrix n n F} {e : ι → F →+* E} {vol : Set X → ℝ≥0∞} {K c s : ℝ}
  (G : CoreSpace ρ e vol K c s)

variable (ρ) in
/-- Points moved by at most `|n|² R` by every member of a family with nonzero discriminant. -/
abbrev moved (g : Fam n Γ) (R : ℝ) : Set X := famMoved ρ g R

/-- The profile of the traces of triple products. -/
def prof (R : ℝ) (σ : F →+* ℂ) : ℝ := c + G.w σ * (3 * (dim2 n * R))

theorem prof_nonneg {R : ℝ} (hR : 0 ≤ R) (σ : F →+* ℂ) : 0 ≤ G.prof R σ := by
  have := G.c_nonneg; have := G.w_nonneg σ; unfold prof; positivity

theorem sum_prof_le {R : ℝ} (hR : 0 ≤ R) :
    ∑ σ, G.prof R σ ≤ heightBound n c s (finrank ℚ F) R := by
  simp only [prof, heightBound, sum_add_distrib, sum_const, card_univ, NumberField.Embeddings.card,
    nsmul_eq_mul, ← sum_mul]
  have := mul_le_mul_of_nonneg_right G.sum_w_le (show 0 ≤ 3 * ((dim2 n : ℝ) * R) by positivity)
  linarith

theorem tr_le_prof {R : ℝ} {x : X} {g : Γ} (hg : dst x (g • x) ≤ 3 * (dim2 n * R))
    (σ : F →+* ℂ) : ‖σ (ρ g).trace‖ ≤ exp (G.prof R σ) :=
  (G.tr_le x g σ).trans (exp_le_exp.2 (by
    unfold prof; gcongr; exact G.w_nonneg σ))

theorem tr2_le {R : ℝ} (hR : 0 ≤ R) {g : Fam n Γ} {x : X} (hx : x ∈ moved ρ g R) (i j : n × n)
    (σ : F →+* ℂ) : ‖σ (ρ (g i * g j)).trace‖ ≤ exp (G.prof R σ) :=
  G.tr_le_prof (by
    have : (0 : ℝ) ≤ dim2 n * R := by positivity
    linarith [dst_smul_mul_le G.iso (g i) (g j) x, hx.2 i, hx.2 j]) σ

theorem tr3_le {R : ℝ} {g : Fam n Γ} {x : X} (hx : x ∈ moved ρ g R) (i j k : n × n)
    (σ : F →+* ℂ) : ‖σ (ρ (g i * g j * g k)).trace‖ ≤ exp (G.prof R σ) :=
  G.tr_le_prof (by
    linarith [dst_smul_mul_le G.iso (g i) (g j) x, dst_smul_mul_le G.iso (g i * g j) (g k) x,
      hx.2 i, hx.2 j, hx.2 k]) σ

include G in
theorem smul_mem_moved (γ : Γ) (g : Fam n Γ) (R : ℝ) (x : X) :
    γ • x ∈ moved ρ (γ • g) R ↔ x ∈ moved ρ g R := by
  simp only [famMoved, Set.mem_ofPred_eq]
  rw [disc_conj]
  simp only [Fam.smul_apply, mul_smul, inv_smul_smul, G.iso]

/-- The local comparison loss. -/
noncomputable abbrev loss (ρ : Γ →* Matrix n n F) (e : ι → F →+* E) (K c : ℝ) (g : Fam n Γ) (R : ℝ)
    (i : ι) : ℝ := famLoss ρ e K c g R i

include G in
theorem loss_nonneg (g : Fam n Γ) {R : ℝ} (hR : 0 ≤ R) (i : ι) : 0 ≤ loss ρ e K c g R i := by
  have := G.c_nonneg
  have := logConst_nonneg (n := n) G.one_le
  have := logSlope_nonneg (n := n)
  unfold loss famLoss; positivity

include G in
theorem sum_loss_le {R : ℝ} (hR : 0 ≤ R) {g : Fam n Γ} {x : X} (hx : x ∈ moved ρ g R) :
    ∑ i, loss ρ e K c g R i ≤ Fintype.card ι * (logConst n K + logSlope n * (c * (dim2 n * R))) +
      dim2 n * (dim2 n * finrank ℚ F + heightBound n c s (finrank ℚ F) R) := by
  have hint : ∀ i j, IsIntegral ℤ (gram (fun i => ρ (g i)) i j) := fun i j => by
    simpa [gram] using G.integral (g i * g j)
  have h := (sum_negLog_le (isIntegral_disc hint) hx.1 (fun σ => dim2 n * (dim2 n + G.prof R σ))
    (fun σ => by have := G.prof_nonneg hR σ; positivity)
    fun σ => log_norm_disc_le hx.1 σ fun i j => by
      simpa [gram] using G.tr2_le hR hx i j σ).2
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, NumberField.Embeddings.card, nsmul_eq_mul] at h
  have h2 := (G.link _ hx.1).trans h
  have h3 := mul_le_mul_of_nonneg_left (G.sum_prof_le hR) (Nat.cast_nonneg (α := ℝ) (dim2 n))
  simp only [famLoss, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith

include G in
/-- Points moved little by one family are close. -/
theorem dst_le_of_mem {R : ℝ} (hR : 0 ≤ R) {g : Fam n Γ} {x y : X} (hx : x ∈ moved ρ g R)
    (hy : y ∈ moved ρ g R) :
    dst x y ≤ c * (Fintype.card ι * (logConst n K + logSlope n * (c * (dim2 n * R))) +
      dim2 n * (dim2 n * finrank ℚ F + heightBound n c s (finrank ℚ F) R) + 1) :=
  (G.near g R hR x y hx hy).trans
    (mul_le_mul_of_nonneg_left (by linarith [G.sum_loss_le hR hx]) G.c_nonneg)

include G in
/-- Every point with full envelope is moved little by some family. -/
theorem exists_mem_moved {R : ℝ} (hR : 0 ≤ R) {x : X} (hx : env F ρ (short Γ R x) = ⊤) :
    ∃ g : Fam n Γ, x ∈ moved ρ g R := by
  obtain ⟨g, hg, hd⟩ := exists_family ρ (one_mem_short hR x) hx
  exact ⟨g, hd, fun i => dst_smul_pow_le G.iso (fun _ h => h) _ _ (hg i)⟩


/-- **Global volume bound.** The points at which the elements moving them by at most `R`
generate the full matrix algebra meet a fundamental domain `D` in measure at most
`m exp (globConst n K c s |ι| (R + [F:ℚ]))`. Here `m` bounds the number of families in distinct
`Γ`-orbits that are conjugate under an element of `GL n F` normalizing the lattice spanned by
`ρ(Γ)`. -/
theorem measure_top_le [Countable Γ] [MeasurableSpace X] [MeasurableConstSMul Γ X]
    {μ : Measure X} [SMulInvariantMeasure Γ X μ] (G : CoreSpace ρ e μ K c s) {D : Set X}
    (hD : IsFundamentalDomain Γ D μ) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ H : Finset (Fam n Γ), (∀ g ∈ H, disc (fun i => ρ (g i)) ≠ 0) →
      (∀ g ∈ H, ∀ g' ∈ H, ∀ γ : Γ, γ • g = g' → g = g') →
      (∀ g ∈ H, ∀ g' ∈ H, ∃ a : (Matrix n n F)ˣ, (∀ i, LieArith.cj a (ρ (g i)) = ρ (g' i)) ∧
        ∀ M, LieArith.cj a M ∈ LieArith.repLat ρ ↔ M ∈ LieArith.repLat ρ) → (H.card : ℝ) ≤ m)
    {R : ℝ} (hR : 0 ≤ R) :
    μ ({x | env F ρ (short Γ R x) = ⊤} ∩ D) ≤
      ENNReal.ofReal (m * exp (globConst n K c s (Fintype.card ι) * (R + finrank ℚ F))) := by
  have hc := G.c_nonneg
  have hK := G.one_le
  have hs : 0 ≤ s := (sum_nonneg fun σ _ => G.w_nonneg σ).trans G.sum_w_le
  have := logConst_nonneg (n := n) hK
  have := logSlope_nonneg (n := n)
  set d := finrank ℚ F with hd
  set H := heightBound n c s d R with hH
  have hH0 : 0 ≤ H := by rw [hH, heightBound]; positivity
  set T := Fintype.card ι * (logConst n K + logSlope n * (c * (dim2 n * R))) +
    dim2 n * (dim2 n * d + H) with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hsub : {x | env F ρ (short Γ R x) = ⊤} ⊆ ⋃ g : Fam n Γ, moved ρ g R := fun x hx =>
    Set.mem_iUnion.2 (G.exists_mem_moved hR hx)
  refine (measure_mono (Set.inter_subset_inter_left _ hsub)).trans ?_
  refine (LieArith.measure_iUnion_inter_le hD (fun g : Fam n Γ => moved ρ g R)
    (fun γ g x => G.smul_mem_moved γ g R x)
    (N := m * exp ((Fintype.card (n × n) * Fintype.card (n × n) : ℕ) *
      (Fintype.card (n × n) * (2 * H + Fintype.card (n × n) * d))) *
        exp (LieArith.cntExp (LieArith.nInv n) d (2 * H)))
    (B := ENNReal.ofReal (exp (c * (c * (T + 1) + 1)))) (fun g => ?_) fun A hA hsep => ?_).trans ?_
  · rcases (moved (X := X) ρ g R).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, measure_empty]; exact zero_le
    exact (measure_mono fun y hy => G.dst_le_of_mem hR hx hy).trans (G.vol_le x _ (by positivity))
  · refine LieArith.card_orbits_le A (fun g i => ρ (g i)) (fun g hg => ?_) (fun g hg => ?_)
      (LieArith.intLat_repLat ρ G.integral) (fun g _ i => LieArith.mem_repLat ρ _) hm0
      fun A' hA' => hm A' (fun g hg => (hA g (hA' hg)).choose_spec.1)
        fun g hg g' hg' => hsep g (hA' hg) g' (hA' hg')
    · exact LieArith.good_of_rep ρ G.integral (hA g hg).choose_spec.1
    · obtain ⟨x, hx⟩ := hA g hg
      exact (LieArith.small_code ρ G.integral g (G.prof R) (G.prof_nonneg hR) (G.tr2_le hR hx)
        (G.tr3_le hx)).mono (by linarith [G.sum_prof_le hR])
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hm0
    refine le_trans (le_of_eq ?_) (globExp_le (n := n) hK hc hs (Fintype.card ι)
      (finrank_pos (R := ℚ) (M := F)) hR)
    simp only [globExp]; ring

end CoreSpace

namespace GlobalSpace

open CoreSpace

variable {E Γ X ι : Type*} [NormedField E] [Group Γ] [PDist X] [MulAction Γ X] [Fintype ι]
  {ρ : Γ →* Matrix n n F} {e : ι → F →+* E} {vol : Set X → ℝ≥0∞} {K c s : ℝ}
  (G : GlobalSpace ρ e vol K c s)

theorem bdd {R : ℝ} {g : Fam n Γ} {x : X} (hx : x ∈ moved ρ g R) (i : ι) :
    Bdd (fun j => (ρ (g j)).map (e i)) (G.N i x) (exp (c * (dim2 n * R))) := fun j u =>
  (G.op_le i x (g j) u).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.2 (mul_le_mul_of_nonneg_left (hx.2 j) G.c_nonneg)) ((G.N i x).nonneg u))

theorem gauge_le {R : ℝ} (hR : 0 ≤ R) {g : Fam n Γ} {x y : X} (hx : x ∈ moved ρ g R)
    (hy : y ∈ moved ρ g R) (i : ι) (u : n → E) :
    G.N i x u ≤ exp (loss ρ e K c g R i) * G.N i y u := by
  have := G.c_nonneg
  have h := gauge_le_exp (b := fun j => (ρ (g j)).map (e i)) (by rw [disc_map]; simpa using hx.1)
    (by positivity) (G.bdd hx i) (G.bdd hy i) (G.selfDual i x) (G.selfDual i y) u
  rwa [disc_map] at h


/-- The abstract form of `G`. -/
def toCore : CoreSpace ρ e vol K c s where
  w := G.w
  one_le := G.one_le
  c_nonneg := G.c_nonneg
  w_nonneg := G.w_nonneg
  sum_w_le := G.sum_w_le
  integral := G.integral
  iso := G.iso
  tr_le := G.tr_le
  near g R hR x y hx hy := G.dst_le x y _ (fun i => by
    have := G.c_nonneg
    have := logConst_nonneg (n := n) G.one_le
    have := logSlope_nonneg (n := n)
    unfold famLoss; positivity) (G.gauge_le hR hx hy) (G.gauge_le hR hy hx)
  vol_le := G.vol_le
  link := G.link

/-- **Global volume bound**, see `CoreSpace.measure_top_le`. -/
theorem measure_top_le [Countable Γ] [MeasurableSpace X] [MeasurableConstSMul Γ X]
    {μ : Measure X} [SMulInvariantMeasure Γ X μ] (G : GlobalSpace ρ e μ K c s) {D : Set X}
    (hD : IsFundamentalDomain Γ D μ) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ H : Finset (Fam n Γ), (∀ g ∈ H, disc (fun i => ρ (g i)) ≠ 0) →
      (∀ g ∈ H, ∀ g' ∈ H, ∀ γ : Γ, γ • g = g' → g = g') →
      (∀ g ∈ H, ∀ g' ∈ H, ∃ a : (Matrix n n F)ˣ, (∀ i, LieArith.cj a (ρ (g i)) = ρ (g' i)) ∧
        ∀ M, LieArith.cj a M ∈ LieArith.repLat ρ ↔ M ∈ LieArith.repLat ρ) → (H.card : ℝ) ≤ m)
    {R : ℝ} (hR : 0 ≤ R) :
    μ ({x | env F ρ (short Γ R x) = ⊤} ∩ D) ≤
      ENNReal.ofReal (m * exp (globConst n K c s (Fintype.card ι) * (R + finrank ℚ F))) :=
  G.toCore.measure_top_le hD hm0 hm hR

end GlobalSpace

end OrbitGeom
