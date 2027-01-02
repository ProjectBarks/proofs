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

public import ThinPart.OrbitGeom.Gauge

@[expose] public section

set_option linter.all false

/-!
# Families of matrices spanning the full matrix algebra

Let `b` be a family of `|n|²` matrices in `Matrix n n E` and `disc b` the determinant of the
Gram matrix of the trace form. If `disc b ≠ 0`, every matrix `T` satisfies
`disc b • T = ∑ i, coef b T i • b i`, where the coefficients are integral combinations of the
traces `tr (b j * T)`. Applied to rank one matrices this compares any two gauges in which the
members of `b` are bounded.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace OrbitGeom

open Finset Matrix Module

variable {E n : Type*} [Field E] [Fintype n] [DecidableEq n]

/-- The Gram matrix of the trace form on the family `b`. -/
def gram (b : n × n → Matrix n n E) : Matrix (n × n) (n × n) E :=
  Matrix.of fun i j => (b i * b j).trace

/-- The discriminant of the family `b`. -/
def disc (b : n × n → Matrix n n E) : E := (gram b).det

/-- Coefficients of `disc b • T` in the family `b`. -/
def coef (b : n × n → Matrix n n E) (T : Matrix n n E) : n × n → E :=
  (gram b).adjugate *ᵥ fun j => (b j * T).trace

variable {b : n × n → Matrix n n E}

theorem trace_comb (b : n × n → Matrix n n E) (c : n × n → E) :
    (fun k => (b k * ∑ i, c i • b i).trace) = gram b *ᵥ c := by
  ext k
  simp only [mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul, mulVec, dotProduct,
    gram, of_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem comb_surj (hb : disc b ≠ 0) (T : Matrix n n E) : ∃ c : n × n → E, ∑ i, c i • b i = T := by
  let Φ := Fintype.linearCombination E b
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    refine hb (exists_mulVec_eq_zero_iff.1 ⟨c, hne, ?_⟩)
    rw [← trace_comb]
    change ∑ i, c i • b i = 0 at hc
    rw [hc]; ext k; simp
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_matrix])).1 hinj
  exact hsurj T

/-- Expansion of `disc b • T` in the family `b`. -/
theorem disc_smul_eq (hb : disc b ≠ 0) (T : Matrix n n E) :
    disc b • T = ∑ i, coef b T i • b i := by
  obtain ⟨c, rfl⟩ := comb_surj hb T
  rw [coef, trace_comb, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_sum]
  simp [disc, smul_smul]

/-- The vector representing a linear form. -/
def formVec (φ : (n → E) →ₗ[E] E) : n → E := fun k => φ (Pi.single k 1)

theorem formVec_dot (φ : (n → E) →ₗ[E] E) (u : n → E) : formVec φ ⬝ᵥ u = φ u := by
  conv_rhs => rw [pi_eq_sum_univ' u]
  simp [dotProduct, formVec, mul_comm]

/-- The expansion of a rank one operator, applied to a vector. -/
theorem rankOne_eq (hb : disc b ≠ 0) (φ : (n → E) →ₗ[E] E) (u v : n → E) :
    (disc b * φ v) • u =
      ∑ i, (∑ j, (gram b).adjugate i j * φ (b j *ᵥ u)) • (b i *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (disc_smul_eq hb (vecMulVec u (formVec φ)))
  simp only [smul_mulVec, sum_mulVec, vecMulVec_mulVec, formVec_dot] at h
  have hc : ∀ i, coef b (vecMulVec u (formVec φ)) i =
      ∑ j, (gram b).adjugate i j * φ (b j *ᵥ u) := fun i => by
    simp only [coef, mul_vecMulVec, trace_vecMulVec]
    refine sum_congr rfl fun j _ => ?_
    change _ * (_ ⬝ᵥ _) = _
    rw [← formVec_dot, dotProduct_comm (b j *ᵥ u)]
  simp only [hc] at h
  rw [mul_smul, ← h]; congr 1; ext k; exact mul_comm _ _

theorem gram_map {F : Type*} [Field F] (σ : E →+* F) (b : n × n → Matrix n n E) :
    gram (fun i => (b i).map σ) = (gram b).map σ := by
  ext i j
  simp [gram, trace, Matrix.mul_apply]

theorem disc_map {F : Type*} [Field F] (σ : E →+* F) (b : n × n → Matrix n n E) :
    disc (fun i => (b i).map σ) = σ (disc b) := by
  rw [disc, disc, gram_map, RingHom.map_det]; rfl

/-- A spanning set of matrices contains a family with nonzero discriminant. -/
theorem exists_disc_ne_zero {S : Set (Matrix n n E)} (hS : Submodule.span E S = ⊤) :
    ∃ b : n × n → Matrix n n E, (∀ i, b i ∈ S) ∧ disc b ≠ 0 := by
  obtain ⟨t, ht, hsp, hli⟩ := exists_linearIndependent E S
  let B : Basis t E (Matrix n n E) := Basis.mk hli (by rw [Subtype.range_coe, hsp, hS])
  have : Finite t := Module.Finite.finite_basis B
  have := Fintype.ofFinite t
  let e : n × n ≃ t := Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_basis B, finrank_matrix]; simp)
  refine ⟨fun i => B (e i), fun i => by simp only [B, Basis.coe_mk]; exact ht (e i).2, ?_⟩
  intro h0
  obtain ⟨c, hc, hG⟩ := exists_mulVec_eq_zero_iff.2 h0
  rw [← trace_comb] at hG
  set T := ∑ i, c i • B (e i) with hT
  have hall : ∀ X : Matrix n n E, (X * T).trace = 0 := by
    intro X
    have hX : X ∈ Submodule.span E (Set.range B) := B.span_eq ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      simpa using congrFun hG (e.symm k)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, trace_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_mul_assoc, trace_smul, hx, smul_zero]
  have hT0 : T = 0 := by
    ext i j
    simpa [trace_single_mul] using hall (single j i 1)
  exact hc (funext (Fintype.linearIndependent_iff.1 (B.linearIndependent.comp e e.injective) c hT0))

/-! ### Size of the coefficients -/

variable (A : AbsoluteValue E ℝ)

/-- The total size of the adjugate of the Gram matrix, relative to the discriminant. -/
noncomputable def cond (b : n × n → Matrix n n E) : ℝ :=
  (∑ i, ∑ j, A ((gram b).adjugate i j)) / A (disc b)

theorem cond_nonneg (b : n × n → Matrix n n E) : 0 ≤ cond A b :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => A.nonneg _) (A.nonneg _)

/-- Bound for determinants of matrices with entries at most `τ`. -/
def detBound (n : Type*) [Fintype n] (τ : ℝ) : ℝ :=
  (Fintype.card (n × n)).factorial * τ ^ Fintype.card (n × n)

theorem abs_disc_le {τ : ℝ} (hτ : ∀ i j, A (gram b i j) ≤ τ) : A (disc b) ≤ detBound n τ := by
  simpa [disc, detBound] using det_le hτ

theorem cond_le {τ : ℝ} (h1 : 1 ≤ τ) (hτ : ∀ i j, A (gram b i j) ≤ τ) :
    cond A b ≤ (Fintype.card (n × n) : ℝ) ^ 2 * detBound n τ / A (disc b) := by
  refine div_le_div_of_nonneg_right ?_ (A.nonneg _)
  have : ∀ i j, A ((gram b).adjugate i j) ≤ detBound n τ := fun i j => by
    rw [adjugate_apply]
    have := det_le (A := (gram b).updateRow j (Pi.single i 1)) (abv := A) (x := τ) fun k l => by
      rw [updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]; split_ifs <;> simp <;> linarith
      · exact hτ k l
    simpa [detBound] using this
  calc _ ≤ ∑ _i : n × n, ∑ _j : n × n, detBound n τ :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => this i j
    _ = _ := by simp; ring

variable {A}

/-- The basic estimate for rank one operators. -/
theorem rankOne_le (hb : disc b ≠ 0) (N : Gauge A (n → E)) {M : ℝ}
    (hM : ∀ i u, N (b i *ᵥ u) ≤ M * N u) (φ : (n → E) →ₗ[E] E) (u v : n → E) {P : ℝ}
    (hP : ∀ j, A (φ (b j *ᵥ u)) ≤ P) :
    A (φ v) * N u ≤ cond A b * P * (M * N v) := by
  have hd : 0 < A (disc b) := A.pos hb
  have h := congrArg N (rankOne_eq hb φ u v)
  rw [N.smul, map_mul, mul_assoc] at h
  rw [cond, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hd, h]
  refine (N.sum_le _ _).trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [N.smul]
  have h0 : 0 ≤ M * N v := (N.nonneg _).trans (hM i v)
  refine mul_le_mul ?_ (hM i v) (N.nonneg _) ?_
  · refine (A.sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left (hP j) (A.nonneg _)
  · rcases isEmpty_or_nonempty (n × n) with h' | ⟨⟨j⟩⟩
    · exact isEmptyElim i
    · exact mul_nonneg (sum_nonneg fun _ _ => A.nonneg _) ((A.nonneg _).trans (hP j))

/-- Traces of operators bounded in a gauge are bounded, when the characteristic polynomial
splits. -/
theorem abs_trace_le (N : Gauge A (n → E)) {T : Matrix n n E} {M : ℝ}
    (hT : ∀ u, N (T *ᵥ u) ≤ M * N u) (hs : T.charpoly.Splits) :
    A T.trace ≤ Fintype.card n * M := by
  have hroot : ∀ r ∈ T.charpoly.roots, A r ≤ M := by
    intro r hr
    have hr' : (Matrix.scalar n r - T).det = 0 := by
      rw [← eval_charpoly]; exact (Polynomial.mem_roots T.charpoly_monic.ne_zero).1 hr
    obtain ⟨v, hv, hTv⟩ := exists_mulVec_eq_zero_iff.2 hr'
    have : T *ᵥ v = r • v := by
      rw [sub_mulVec, sub_eq_zero] at hTv
      rw [← hTv]; ext k; simp [mulVec_diagonal]
    have := hT v
    rw [‹T *ᵥ v = r • v›, N.smul] at this
    exact le_of_mul_le_mul_right this (N.pos hv)
  rw [trace_eq_sum_roots_charpoly_of_splits hs, ← charpoly_natDegree_eq_dim T,
    hs.natDegree_eq_card_roots]
  generalize T.charpoly.roots = s at hroot
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    have := hroot r (Multiset.mem_cons_self _ _)
    have := ih fun r hr => hroot r (Multiset.mem_cons_of_mem hr)
    linarith [A.add_le r s.sum]

/-! ### Comparison of gauges -/

/-- `N` is self-dual for the bilinear form `B` up to the factor `K`. -/
structure SelfDual (B : (n → E) →ₗ[E] (n → E) →ₗ[E] E) (N : Gauge A (n → E)) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  le : ∀ u v, A (B u v) ≤ K * N u * N v
  dual : ∀ u, u ≠ 0 → ∃ v, 0 < N v ∧ N u * N v ≤ K * A (B u v)

/-- Every member of the family `b` has operator norm at most `M` for `N`. -/
def Bdd (b : n × n → Matrix n n E) (N : Gauge A (n → E)) (M : ℝ) : Prop :=
  ∀ i u, N (b i *ᵥ u) ≤ M * N u

/-- The loss in comparing two gauges. -/
noncomputable def cmpLoss (A : AbsoluteValue E ℝ) (b : n × n → Matrix n n E) (K M : ℝ) : ℝ :=
  max 1 (K ^ 2 * M ^ 2 * cond A b)

theorem one_le_cmpLoss (b : n × n → Matrix n n E) (K M : ℝ) : 1 ≤ cmpLoss A b K M :=
  le_max_left _ _

variable {B : (n → E) →ₗ[E] (n → E) →ₗ[E] E} {N N' N'' : Gauge A (n → E)} {K M : ℝ}

/-- Core estimate: the left side is measured in `N`, the vector `v` is normed in `N''` and the
form is estimated in `N'`. -/
theorem core_le (hb : disc b ≠ 0) (hM : 0 ≤ M) (h : Bdd b N M) (h' : Bdd b N' M)
    (s' : SelfDual B N' K) (s'' : SelfDual B N'' K) (u : n → E) {v : n → E} (hv : v ≠ 0) :
    ∃ w, 0 < N'' w ∧ N u * (N'' v * N'' w) ≤ cmpLoss A b K M * (N' u * N' w * N v) := by
  obtain ⟨w, hw, hdual⟩ := s''.dual v hv
  refine ⟨w, hw, ?_⟩
  have hK : 0 ≤ K := zero_le_one.trans s'.one_le
  have hc := cond_nonneg A b
  have := N.nonneg u; have := N.nonneg v; have := N'.nonneg u; have := N'.nonneg w
  have key := rankOne_le hb N h (B.flip w) u v (P := K * (M * N' u) * N' w) fun j =>
    (s'.le _ _).trans (by gcongr; exact h' j u)
  simp only [LinearMap.flip_apply] at key
  calc N u * (N'' v * N'' w) ≤ N u * (K * A (B v w)) := by gcongr
    _ = K * (A (B v w) * N u) := by ring
    _ ≤ K * (cond A b * (K * (M * N' u) * N' w) * (M * N v)) := by gcongr
    _ = K ^ 2 * M ^ 2 * cond A b * (N' u * N' w * N v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Comparison up to scaling. -/
theorem ratio_le (hb : disc b ≠ 0) (hM : 0 ≤ M) (h : Bdd b N M) (h' : Bdd b N' M)
    (s' : SelfDual B N' K) (u v : n → E) :
    N u * N' v ≤ cmpLoss A b K M * (N' u * N v) := by
  by_cases hv : v = 0
  · subst hv
    have := N'.nonneg u; have := one_le_cmpLoss (A := A) b K M
    simp only [Gauge.zero, mul_zero, le_refl]
  obtain ⟨w, hw, key⟩ := core_le hb hM h h' s' s' u hv
  refine le_of_mul_le_mul_right ?_ hw
  linarith

/-- Two self-dual gauges in which a family with nonzero discriminant is bounded are
comparable. -/
theorem gauge_le_of_bdd (hb : disc b ≠ 0) (hM : 0 ≤ M) (h : Bdd b N M) (h' : Bdd b N' M)
    (s : SelfDual B N K) (s' : SelfDual B N' K) (u : n → E) :
    N u ≤ cmpLoss A b K M * N' u := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨w, hw, key⟩ := core_le hb hM h h' s' s u hu
  have hNu := N.pos hu
  have hN'u := N'.nonneg u
  have hN'w := N'.nonneg w
  set Q := cmpLoss A b K M
  have hQ : 0 ≤ Q := zero_le_one.trans (one_le_cmpLoss b K M)
  have k1 : N u * N w ≤ Q * (N' u * N' w) := by
    refine le_of_mul_le_mul_right ?_ hNu; linarith
  have k2 := ratio_le hb hM h h' s' u w
  have k3 : N u ^ 2 * N w ≤ (Q * N' u) ^ 2 * N w := by
    calc N u ^ 2 * N w = N u * (N u * N w) := by ring
      _ ≤ N u * (Q * (N' u * N' w)) := by gcongr
      _ = Q * N' u * (N u * N' w) := by ring
      _ ≤ Q * N' u * (Q * (N' u * N w)) := by gcongr
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_mul_le_mul_right k3 hw)

/-! ### Traces in a self-dual gauge over any field -/

theorem abs_trace_comp_le (s : SelfDual B N K) {T : (n → E) →ₗ[E] (n → E)} (hM : 0 ≤ M)
    (hT : ∀ u, N (T u) ≤ M * N u) (r : ℕ) :
    ∀ (P : (n → E) →ₗ[E] (n → E)) (L : ℝ), 0 ≤ L → finrank E (LinearMap.range P) ≤ r →
      (∀ u, N (P u) ≤ L * N u) →
      A (LinearMap.trace E _ (P * T)) ≤ (4 * K ^ 2) ^ r * L * M := by
  have hK := s.one_le
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  induction r with
  | zero =>
    intro P L hL hr _
    have : P = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hr))
    simp only [this, zero_mul, map_zero]; positivity
  | succ r ih =>
    intro P L hL hr hP
    by_cases hP0 : P = 0
    · simp only [hP0, zero_mul, map_zero]; positivity
    obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
      by_contra! h; exact hP0 (LinearMap.ext h)
    set u := P x
    obtain ⟨w, hw, hdual⟩ := s.dual u hx
    have hu := N.pos hx
    have hβ : 0 < A (B u w) := by
      by_contra! h
      have : K * A (B u w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
      nlinarith
    have hβ0 : B u w ≠ 0 := fun h => by simp [h] at hβ
    let φ : (n → E) →ₗ[E] E := (B u w)⁻¹ • B.flip w
    have hφu : φ u = 1 := by simp [φ, hβ0]
    have hφ : ∀ y, A (φ y) * N u ≤ K ^ 2 * N y := fun y => by
      have := N.nonneg y
      simp only [φ, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul, map_mul, map_inv₀]
      rw [mul_comm (A (B u w))⁻¹, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hβ]
      refine le_of_mul_le_mul_right ?_ hw
      calc A (B y w) * N u * N w = A (B y w) * (N u * N w) := by ring
        _ ≤ K * N y * N w * (K * A (B u w)) :=
          mul_le_mul (s.le y w) hdual (by positivity) (by positivity)
        _ = _ := by ring
    let R : (n → E) →ₗ[E] (n → E) := φ.smulRight u
    let P' := P - R * P
    have hP'app : ∀ y, P' y = P y - φ (P y) • u := fun y => rfl
    have hP' : ∀ y, N (P' y) ≤ 2 * K ^ 2 * L * N y := fun y => by
      rw [hP'app]
      refine (N.sub_le _ _).trans ?_
      rw [N.smul]
      have h1 := hP y; have h2 := hφ (P y); have := N.nonneg (P y)
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * K ^ 2 by positivity)]
    have hrank : finrank E (LinearMap.range P') ≤ r := by
      have hlt : LinearMap.range P' < LinearMap.range P := by
        refine lt_of_le_of_ne ?_ fun heq => ?_
        · rintro _ ⟨y, rfl⟩
          rw [hP'app]
          exact sub_mem ⟨y, rfl⟩ (Submodule.smul_mem _ _ ⟨x, rfl⟩)
        · have : u ∈ LinearMap.range P' := heq ▸ ⟨x, rfl⟩
          obtain ⟨y, hy⟩ := this
          have := congrArg φ hy
          rw [hP'app, map_sub, map_smul, hφu] at this
          simp at this
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have h1 := ih P' _ (by positivity) hrank hP'
    have htr : LinearMap.trace E _ (P * T) = φ (P (T u)) + LinearMap.trace E _ (P' * T) := by
      have : LinearMap.trace E _ (R * P * T) = φ (P (T u)) := by
        have : R * P * T = ((φ ∘ₗ P) ∘ₗ T).smulRight u := rfl
        rw [this, LinearMap.trace_smulRight]; rfl
      rw [← this, ← map_add, ← add_mul]; simp [P']
    have h2 : A (φ (P (T u))) ≤ K ^ 2 * L * M := by
      refine le_of_mul_le_mul_right ?_ hu
      calc _ ≤ K ^ 2 * N (P (T u)) := hφ _
        _ ≤ K ^ 2 * (L * (M * N u)) := by
          gcongr; exact (hP _).trans (mul_le_mul_of_nonneg_left (hT u) hL)
        _ = _ := by ring
    have h3 : 1 ≤ (4 * K ^ 2) ^ r := one_le_pow₀ (by linarith)
    rw [htr, pow_succ]
    refine (A.add_le _ _).trans ?_
    have h4 : 0 ≤ K ^ 2 * L * M := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h3 h4,
      mul_le_mul_of_nonneg_right hK2 (show 0 ≤ (4 * K ^ 2) ^ r * (K ^ 2 * L * M) by positivity)]

/-- In a self-dual gauge, the trace of an operator of norm at most `M` is at most
`(4 K²)^|n| M`. -/
theorem SelfDual.abs_trace_le (s : SelfDual B N K) {T : Matrix n n E} (hM : 0 ≤ M)
    (hT : ∀ u, N (T *ᵥ u) ≤ M * N u) :
    A T.trace ≤ (4 * K ^ 2) ^ Fintype.card n * M := by
  have := abs_trace_comp_le s (T := toLin' T) hM hT (Fintype.card n) 1 1 zero_le_one
    ((Submodule.finrank_le _).trans (by simp)) (fun u => by simp)
  simpa using this

theorem Bdd.abs_gram_le (s : SelfDual B N K) (hM : 0 ≤ M) (h : Bdd b N M) (i j : n × n) :
    A (gram b i j) ≤ (4 * K ^ 2) ^ Fintype.card n * (M * M) :=
  s.abs_trace_le (mul_nonneg hM hM) fun u => by
    rw [← mulVec_mulVec, mul_assoc]
    exact (h i _).trans (mul_le_mul_of_nonneg_left (h j u) hM)


/-! ### Transport -/

/-- The gauge of a normed space over a normed field. -/
def Gauge.ofNorm (E V : Type*) [NormedField E] [NormedAddCommGroup V] [NormedSpace E V] :
    Gauge (NormedField.toAbsoluteValue E) V where
  toFun := norm
  nonneg := norm_nonneg
  eq_zero _ := norm_eq_zero.1
  smul := norm_smul
  add_le := norm_add_le

/-- The pullback of a gauge under an invertible matrix. -/
def Gauge.pull (N : Gauge A (n → E)) (g : (Matrix n n E)ˣ) : Gauge A (n → E) :=
  N.comap (toLin' (g : Matrix n n E)) fun u v h => by
    have := congrArg ((↑g⁻¹ : Matrix n n E) *ᵥ ·) h
    simpa [mulVec_mulVec] using this

theorem Gauge.pull_apply (N : Gauge A (n → E)) (g : (Matrix n n E)ˣ) (u : n → E) :
    N.pull g u = N ((g : Matrix n n E) *ᵥ u) := rfl

/-- Self-duality is preserved by pullback under an isometry of the form. -/
theorem SelfDual.pull (s : SelfDual B N K) (g : (Matrix n n E)ˣ)
    (hg : ∀ u v, B ((g : Matrix n n E) *ᵥ u) ((g : Matrix n n E) *ᵥ v) = B u v) :
    SelfDual B (N.pull g) K where
  one_le := s.one_le
  le u v := by rw [← hg]; exact s.le _ _
  dual u hu := by
    have hinv : ∀ v, (g : Matrix n n E) *ᵥ ((↑g⁻¹ : Matrix n n E) *ᵥ v) = v := fun v => by
      simp [mulVec_mulVec]
    have hu' : (g : Matrix n n E) *ᵥ u ≠ 0 := fun h => hu (by
      simpa [mulVec_mulVec] using congrArg ((↑g⁻¹ : Matrix n n E) *ᵥ ·) h)
    obtain ⟨v, hv, hd⟩ := s.dual _ hu'
    refine ⟨(↑g⁻¹ : Matrix n n E) *ᵥ v, ?_⟩
    rw [← hg u, Gauge.pull_apply, Gauge.pull_apply, hinv]
    exact ⟨hv, hd⟩

end OrbitGeom
