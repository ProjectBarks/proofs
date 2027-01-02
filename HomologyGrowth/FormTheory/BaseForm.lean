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

public import HomologyGrowth.Shared.IDat

@[expose] public section

/-!
# The canonical positive definite form attached to an algebra `ι → E` of operators
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FormTheory

open Matrix ReductionTheory Module
open scoped ComplexConjugate

noncomputable section

abbrev MC (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def rc : MR n →+* MC n := Complex.ofRealHom.mapMatrix
def mc : MQ n →+* MC n := (Rat.castHom ℂ).mapMatrix
def cj : MC n →+* MC n := (starRingEnd ℂ).mapMatrix
def reM (M : MC n) : MR n := M.map Complex.re

@[simp] theorem rc_apply (M : MR n) (i j : Fin n) : rc M i j = M i j := rfl
@[simp] theorem mc_apply (M : MQ n) (i j : Fin n) : mc M i j = M i j := rfl
@[simp] theorem cj_apply (M : MC n) (i j : Fin n) : cj M i j = conj (M i j) := rfl
@[simp] theorem reM_apply (M : MC n) (i j : Fin n) : reM M i j = (M i j).re := rfl
@[simp] theorem rc_mr (M : MQ n) : rc (mr M) = mc M := by ext; simp
@[simp] theorem cj_rc (M : MR n) : cj (rc M) = rc M := by ext; simp
@[simp] theorem cj_mc (M : MQ n) : cj (mc M) = mc M := by ext; simp
@[simp] theorem rc_t (M : MR n) : rc Mᵀ = (rc M)ᵀ := rfl
@[simp] theorem cj_t (M : MC n) : cj Mᵀ = (cj M)ᵀ := rfl
@[simp] theorem mc_t (M : MQ n) : mc Mᵀ = (mc M)ᵀ := rfl
@[simp] theorem reM_rc (M : MR n) : reM (rc M) = M := rfl

theorem rc_inj : Function.Injective (rc : MR n → MC n) := fun M N h ↦ by
  rw [← reM_rc M, h, reM_rc]

theorem cj_smul (z : ℂ) (M : MC n) : cj (z • M) = conj z • cj M := by ext; simp

theorem mc_smul (q : ℚ) (M : MQ n) : mc (q • M) = (q : ℂ) • mc M := by ext; simp

theorem rc_reM {M : MC n} (h : cj M = M) : rc (reM M) = M := by
  ext i j
  have := congrFun (congrFun h i) j
  exact Complex.conj_eq_iff_re.1 this

/-- A real matrix in the complex span of real matrices lies in their real span. -/
theorem mem_span_of_rc {S : Set (MR n)} {M : MR n}
    (h : rc M ∈ Submodule.span ℂ (rc '' S)) : M ∈ Submodule.span ℝ S := by
  have key : ∀ Z ∈ Submodule.span ℂ (rc '' S), reM Z ∈ Submodule.span ℝ S ∧
      reM (-Complex.I • Z) ∈ Submodule.span ℝ S := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨N, hN, rfl⟩ := hZ
      refine ⟨Submodule.subset_span hN, ?_⟩
      convert zero_mem (Submodule.span ℝ S); ext; simp
    | zero => exact ⟨zero_mem _, by convert zero_mem (Submodule.span ℝ S); ext; simp⟩
    | add Z W _ _ h1 h2 =>
      rw [smul_add]; exact ⟨add_mem h1.1 h2.1, add_mem h1.2 h2.2⟩
    | smul z Z _ h =>
      constructor
      · convert add_mem (Submodule.smul_mem _ z.re h.1) (Submodule.smul_mem _ (-z.im) h.2)
        ext; simp; ring
      · convert add_mem (Submodule.smul_mem _ z.re h.2) (Submodule.smul_mem _ z.im h.1)
        ext; simp
  exact key _ h |>.1

/-! ### Complete families of orthogonal idempotents -/

/-- A complete family of orthogonal idempotent complex matrices permuted by conjugation. -/
structure Idem (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] where
  p : κ → MC n
  mul : ∀ i j, p i * p j = if i = j then p i else 0
  sum : ∑ i, p i = 1
  γ : κ ≃ κ
  γγ : ∀ i, γ (γ i) = i
  conj_p : ∀ i, cj (p i) = p (γ i)

namespace Idem

variable {κ : Type} [Fintype κ] [DecidableEq κ] (P : Idem n κ)

/-- The element of the algebra with eigenvalues `l`. -/
def D (l : κ → ℂ) : MC n := ∑ i, l i • P.p i

theorem D_mul_p (l : κ → ℂ) (j : κ) : P.D l * P.p j = l j • P.p j := by
  simp [D, Finset.sum_mul, P.mul]

theorem p_mul_D (l : κ → ℂ) (j : κ) : P.p j * P.D l = l j • P.p j := by
  simp [D, Finset.mul_sum, P.mul]

/-- The form `∑ pᴴ p`. -/
def G : MC n := ∑ i, (P.p (P.γ i))ᵀ * P.p i

theorem G_mul_p (j : κ) : P.G * P.p j = (P.p (P.γ j))ᵀ * P.p j := by
  simp [G, Finset.sum_mul, mul_assoc, P.mul]

theorem t_mul_G (j : κ) : (P.p (P.γ j))ᵀ * P.G = (P.p (P.γ j))ᵀ * P.p j := by
  simp only [G, Finset.mul_sum, ← mul_assoc, ← transpose_mul, P.mul, EmbeddingLike.apply_eq_iff_eq]
  rw [Finset.sum_eq_single j] <;> simp +contextual

theorem G_D (l : κ → ℂ) : P.G * P.D l = (P.D fun i ↦ l (P.γ.symm i))ᵀ * P.G := by
  rw [D, D, Finset.mul_sum, transpose_sum, Finset.sum_mul,
    ← Equiv.sum_comp P.γ fun i ↦ (l (P.γ.symm i) • P.p i)ᵀ * P.G]
  simp [G_mul_p, t_mul_G]

theorem cj_G : cj P.G = P.G := by
  rw [G, map_sum, ← Equiv.sum_comp P.γ fun i ↦ (P.p (P.γ i))ᵀ * P.p i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, cj_t, P.conj_p, P.conj_p]

theorem herm_G : (cj P.G)ᵀ = P.G := by
  rw [G, map_sum, transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, cj_t, P.conj_p, P.conj_p,
    transpose_mul, transpose_transpose, P.γγ]

theorem G_pos (x : VR n) (hx : x ≠ 0) : 0 < bil (reM P.G) x x := by
  let y : Fin n → ℂ := fun i ↦ x i
  have hy : star y = y := by ext; simp [y]
  have h1 : ((bil (reM P.G) x x : ℝ) : ℂ) = ∑ i, star (P.p i *ᵥ y) ⬝ᵥ (P.p i *ᵥ y) := by
    have : ((bil (reM P.G) x x : ℝ) : ℂ) = y ⬝ᵥ P.G *ᵥ y := by
      conv_rhs => rw [← rc_reM P.cj_G]
      simp [bil, dotProduct, mulVec, y]
    rw [this, G, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, star_mulVec, hy, ← P.conj_p,
      ← mulVec_transpose]
    rfl
  have h2 : ∀ v : Fin n → ℂ, star v ⬝ᵥ v = ((∑ k, Complex.normSq (v k) : ℝ) : ℂ) := fun v ↦ by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  simp only [h2] at h1
  rw [← Complex.ofReal_sum, Complex.ofReal_inj] at h1
  rw [h1]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Complex.normSq_nonneg _) fun h0 ↦ hx ?_
  have h3 : ∀ i, P.p i *ᵥ y = 0 := fun i ↦ funext fun k ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Complex.normSq_nonneg _).1 h0.symm i (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Complex.normSq_nonneg _).1 this k (Finset.mem_univ _))
  have : y = 0 := by rw [← one_mulVec y, ← P.sum, sum_mulVec]; simp [h3]
  ext k; simpa [y] using congrFun this k

theorem D_mem (l : κ → ℂ) : P.D l ∈ Submodule.span ℂ (Set.range P.p) :=
  sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem J_D {J : MC n} (β : κ ≃ κ) (hβ : ∀ i, J * P.p i = (P.p (β i))ᵀ * J) (l : κ → ℂ) :
    J * P.D l = (P.D fun i ↦ l (β.symm i))ᵀ * J := by
  rw [D, D, Finset.mul_sum, transpose_sum, Finset.sum_mul,
    ← Equiv.sum_comp β fun i ↦ (l (β.symm i) • P.p i)ᵀ * J]
  simp [hβ]

/-- The properties of the base form required in `IDat`. -/
theorem exists_base {a : ℕ} (c : Fin a → MQ n) (J : MQ n) (β : κ ≃ κ)
    (hβ : ∀ i, mc J * P.p i = (P.p (β i))ᵀ * mc J) (hββ : ∀ i, β (β i) = i)
    (hβγ : ∀ i, β (P.γ i) = P.γ (β i))
    (hc : ∀ j, ∃ l, mc (c j) = P.D l)
    (hp : ∀ i, P.p i ∈ Submodule.span ℂ (Set.range fun j ↦ mc (c j))) :
    ∃ G0 G0i : MR n, G0 * G0i = 1 ∧ G0ᵀ = G0 ∧ (∀ x, x ≠ 0 → 0 < bil G0 x x) ∧
      (∀ j, G0i * (mr (c j))ᵀ * G0 ∈ Submodule.span ℝ (Set.range fun i ↦ mr (c i))) ∧
      ∀ j, (G0i * mr J * G0i * mr J) * mr (c j) = mr (c j) * (G0i * mr J * G0i * mr J) := by
  let G0 := reM P.G
  have hG : rc G0 = P.G := rc_reM P.cj_G
  have hdet : G0.det ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have := P.G_pos v hv
    change 0 < v ⬝ᵥ G0 *ᵥ v at this
    simp [hv0] at this
  have h1 : G0 * G0⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have h2 : G0⁻¹ * G0 = 1 := mul_eq_one_comm.1 h1
  set Gi := rc G0⁻¹
  have h2' : Gi * P.G = 1 := by rw [← hG, ← map_mul, h2, map_one]
  have hγs : ∀ i, P.γ.symm i = P.γ i := fun i ↦ (Equiv.symm_apply_eq _).2 (P.γγ i).symm
  have hβs : ∀ i, β.symm i = β i := fun i ↦ (Equiv.symm_apply_eq _).2 (hββ i).symm
  have inv : ∀ l, Gi * (P.D l)ᵀ * P.G = P.D fun i ↦ l (P.γ i) := fun l ↦ by
    have := P.G_D fun i ↦ l (P.γ i)
    simp only [hγs, P.γγ] at this
    rw [mul_assoc, ← this, ← mul_assoc, h2', one_mul]
  have step : ∀ l, Gi * mc J * P.D l = (P.D fun i ↦ l (β (P.γ i))) * (Gi * mc J) := fun l ↦ by
    have := P.G_D fun i ↦ l (β (P.γ i))
    simp only [hγs, P.γγ] at this
    have h3 := P.J_D β hβ l
    simp only [hβs] at h3
    have h1' : P.G * Gi = 1 := mul_eq_one_comm.1 h2'
    have h4 : Gi * (P.D fun i ↦ l (β i))ᵀ = (P.D fun i ↦ l (β (P.γ i))) * Gi := by
      rw [← mul_one (Gi * _), ← h1', ← mul_assoc, mul_assoc Gi, ← this, ← mul_assoc, h2',
        one_mul]
    rw [mul_assoc, h3, ← mul_assoc, h4, mul_assoc]
  refine ⟨G0, G0⁻¹, h1, ?_, P.G_pos, fun j ↦ ?_, fun j ↦ ?_⟩
  · apply rc_inj
    rw [rc_t, hG]
    conv_lhs => rw [← P.cj_G]
    exact P.herm_G
  · obtain ⟨l, hl⟩ := hc j
    apply mem_span_of_rc
    rw [map_mul, map_mul, rc_t, rc_mr, hl, hG, inv, ← Set.range_comp]
    simp only [Function.comp_def, rc_mr]
    exact (Submodule.span_le.2 (Set.range_subset_iff.2 hp)) (P.D_mem _)
  · obtain ⟨l, hl⟩ := hc j
    apply rc_inj
    simp only [map_mul, rc_mr, hl]
    rw [mul_assoc (Gi * mc J), mul_assoc _ _ (P.D l), step, ← mul_assoc, step]
    simp only [hβγ, P.γγ, hββ]
    simp only [mul_assoc]; rfl

end Idem

/-! ### Idempotents of `E ⊗ ℂ` -/

section Emb

variable {E : Type} [Field E] [NumberField E]

theorem sum_emb (x : E) : ∑ σ : E →+* ℂ, σ x = (Algebra.trace ℚ E x : ℂ) := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom E ℂ) _ _ fun _ ↦ rfl)

variable (b : Basis (Fin (finrank ℚ E)) ℚ E)

theorem expand_b (x : E) : ∑ k, Algebra.trace ℚ E (x * b.traceDual k) • b k = x := by
  have := b.traceDual.traceDual.sum_repr x
  simp only [Basis.traceDual_repr_apply, Algebra.traceForm_apply] at this
  rwa [Basis.traceDual_traceDual] at this

theorem expand_d (x : E) : ∑ k, Algebra.trace ℚ E (x * b k) • b.traceDual k = x := by
  have := b.traceDual.sum_repr x
  simpa [Basis.traceDual_repr_apply] using this

/-- The Casimir element is balanced. -/
theorem casimir (u : E →ₗ[ℚ] ℂ) (f : E →ₗ[ℚ] MC n) (e : E) :
    ∑ k, u (b.traceDual k) • f (e * b k) = ∑ k, u (e * b.traceDual k) • f (b k) := by
  conv_lhs => enter [2, k]; rw [← expand_b b (e * b k)]
  conv_rhs => enter [2, k]; rw [← expand_d b (e * b.traceDual k)]
  simp only [map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, smul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_right_comm, smul_comm]

/-- The Casimir element is invariant under automorphisms. -/
theorem casimir_aut (u : E →ₗ[ℚ] ℂ) (f : E →ₗ[ℚ] MC n) (τ : E ≃ₐ[ℚ] E) :
    ∑ k, u (τ (b.traceDual k)) • f (τ (b k)) = ∑ k, u (b.traceDual k) • f (b k) := by
  have h1 : ∀ x, ∑ k, Algebra.trace ℚ E (x * τ (b k)) • τ (b.traceDual k) = x := fun x ↦ by
    obtain ⟨x, rfl⟩ : ∃ y, τ y = x := ⟨τ.symm x, τ.apply_symm_apply x⟩
    conv_rhs => rw [← expand_d b x, map_sum]
    simp only [map_rat_smul, ← map_mul, Algebra.trace_eq_of_algEquiv]
  conv_lhs => enter [2, k]; rw [← expand_b b (τ (b k))]
  conv_rhs => enter [2, k]; rw [← h1 (b.traceDual k)]
  simp only [map_sum, map_smul, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm, smul_assoc, smul_comm]

/-- The idempotent attached to `σ`. -/
def idem (f : E →ₗ[ℚ] MC n) (σ : E →+* ℂ) : MC n := ∑ k, σ (b.traceDual k) • f (b k)

variable {f : E →ₗ[ℚ] MC n} (hf : ∀ x y, f (x * y) = f x * f y)
include hf

theorem idem_mul (σ : E →+* ℂ) (e : E) : idem b f σ * f e = σ e • idem b f σ := by
  have := casimir b σ.toRatAlgHom.toLinearMap f e
  simp only [AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply, map_mul] at this
  simp only [idem, Finset.sum_mul, smul_mul_assoc, ← hf, mul_comm (b _), Finset.smul_sum,
    ← mul_smul]
  exact this

theorem mul_idem (σ : E →+* ℂ) (e : E) : f e * idem b f σ = σ e • idem b f σ := by
  rw [← idem_mul b hf]
  simp only [idem, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← hf,
    mul_comm e]

omit hf in
theorem sum_idem : ∑ σ, idem b f σ = f 1 := by
  simp only [idem]
  rw [Finset.sum_comm]
  conv_rhs => rw [← expand_b b 1, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, sum_emb, one_mul, map_smul, ← Rat.cast_smul_eq_qsmul ℂ]

theorem eq_sum_idem (e : E) : f e = ∑ σ, σ e • idem b f σ := by
  conv_lhs => rw [← mul_one e, hf, ← sum_idem b (f := f), Finset.mul_sum]
  simp only [mul_idem b hf]

open Classical in
theorem idem_mul_idem (σ σ' : E →+* ℂ) :
    idem b f σ * idem b f σ' = if σ = σ' then idem b f σ else 0 := by
  have orth : ∀ σ σ', σ ≠ σ' → idem b f σ * idem b f σ' = 0 := fun σ σ' h ↦ by
    obtain ⟨e, he⟩ := DFunLike.ne_iff.1 h
    have := congrArg (· * idem b f σ') (idem_mul b hf σ e)
    simp only [mul_assoc, mul_idem b hf, mul_smul_comm, smul_mul_assoc] at this
    exact (smul_eq_zero.1 (by rw [sub_smul, this, sub_self] :
      (σ' e - σ e) • (idem b f σ * idem b f σ') = 0)).resolve_left (sub_ne_zero.2 he.symm)
  split_ifs with h
  · subst h
    have h1 : f 1 * idem b f σ = idem b f σ := by rw [mul_idem b hf, map_one, one_smul]
    conv_rhs => rw [← h1, ← sum_idem b (f := f), Finset.sum_mul]
    rw [Finset.sum_eq_single σ (fun σ' _ h ↦ orth _ _ h) (by simp)]
  · exact orth _ _ h

variable {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : (ι → E) →ₐ[ℚ] MQ n)

/-- The complexification of `ρ` on the `i`-th factor. -/
def fac (i : ι) : E →ₗ[ℚ] MC n where
  toFun e := mc (ρ (Pi.single i e))
  map_add' x y := by rw [Pi.single_add, map_add, map_add]
  map_smul' q x := by rw [Pi.single_smul, map_smul, mc_smul]; exact Rat.cast_smul_eq_qsmul ℂ q _

omit hf in
theorem fac_apply (i : ι) (e : E) : fac ρ i e = mc (ρ (Pi.single i e)) := rfl

omit hf in
theorem fac_mul (i : ι) (x y : E) : fac ρ i (x * y) = fac ρ i x * fac ρ i y := by
  rw [fac_apply, fac_apply, fac_apply, ← map_mul, ← map_mul, Pi.single_mul]

omit hf in
theorem fac_mul_ne {i j : ι} (h : i ≠ j) (x y : E) : fac ρ i x * fac ρ j y = 0 := by
  rw [fac_apply, fac_apply, ← map_mul, ← map_mul, ← map_zero (mc : MQ n →+* MC n),
    ← map_zero ρ]
  congr 2; ext k
  by_cases hk : k = i
  · subst hk; simp [h]
  · simp [hk]

omit hf in
theorem sum_fac (a : ι → E) : ∑ i, fac ρ i (a i) = mc (ρ a) := by
  simp only [fac_apply, ← map_sum, Finset.univ_sum_single]

omit hf in
/-- The base form for an algebra `ι → E` of operators whose `J`-adjoint is `τ`. -/
theorem exists_base_form {m : ℕ} (c : Fin m → MQ n) (J : MQ n) (τ : E ≃ₐ[ℚ] E)
    (hτ : ∀ e, τ (τ e) = e)
    (hJ : ∀ a, J * ρ a = (ρ fun i ↦ τ (a i))ᵀ * J)
    (hc : ∀ j, ∃ a, c j = ρ a)
    (hspan : ∀ a, ρ a ∈ Submodule.span ℚ (Set.range c)) :
    ∃ G0 G0i : MR n, G0 * G0i = 1 ∧ G0ᵀ = G0 ∧ (∀ x, x ≠ 0 → 0 < bil G0 x x) ∧
      (∀ j, G0i * (mr (c j))ᵀ * G0 ∈ Submodule.span ℝ (Set.range fun i ↦ mr (c i))) ∧
      ∀ j, (G0i * mr J * G0i * mr J) * mr (c j) = mr (c j) * (G0i * mr J * G0i * mr J) := by
  classical
  let b := finBasis ℚ E
  let p : ι × (E →+* ℂ) → MC n := fun k ↦ idem b (fac ρ k.1) k.2
  have hD : ∀ a, mc (ρ a) = ∑ k : ι × (E →+* ℂ), k.2 (a k.1) • p k := fun a ↦ by
    rw [← sum_fac, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ eq_sum_idem b (fac_mul ρ i) _
  let γ : ι × (E →+* ℂ) ≃ ι × (E →+* ℂ) :=
    Equiv.prodCongr (Equiv.refl _) (Function.Involutive.toPerm star
      (NumberField.ComplexEmbedding.involutive_conjugate E))
  let t : (E →+* ℂ) → (E →+* ℂ) := fun σ ↦ σ.comp (τ : E →+* E)
  have ht : Function.Involutive t := fun σ ↦ RingHom.ext fun e ↦ congrArg σ (hτ e)
  let β : ι × (E →+* ℂ) ≃ ι × (E →+* ℂ) := Equiv.prodCongr (Equiv.refl _) (ht.toPerm t)
  let P : Idem n (ι × (E →+* ℂ)) :=
    { p := p
      mul := by
        rintro ⟨i, σ⟩ ⟨j, σ'⟩
        by_cases h : i = j
        · subst h
          simpa [p] using idem_mul_idem b (fac_mul ρ i) σ σ'
        · simp [p, h, idem, Finset.sum_mul, Finset.mul_sum, fac_mul_ne ρ h]
      sum := by
        simp only [p, Fintype.sum_prod_type, sum_idem]
        simpa using sum_fac ρ 1
      γ := γ
      γγ := fun k ↦ Prod.ext rfl (star_star k.2)
      conj_p := fun k ↦ by
        change cj (idem b _ k.2) = idem b (fac ρ k.1) (star k.2)
        simp [idem, cj_smul, fac_apply] }
  have hβ : ∀ k, mc J * P.p k = (P.p (β k))ᵀ * mc J := by
    rintro ⟨i, σ⟩
    change mc J * idem b (fac ρ i) σ = (idem b (fac ρ i) (t σ))ᵀ * mc J
    have := casimir_aut b (t σ).toRatAlgHom.toLinearMap (fac ρ i) τ
    simp only [AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply] at this
    rw [idem, idem, ← this, Finset.mul_sum, transpose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hs : (fun j ↦ τ ((Pi.single i (b k) : ι → E) j)) = Pi.single i (τ (b k)) := by
      ext j; by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [mul_smul_comm, transpose_smul, smul_mul_assoc, fac_apply, fac_apply, ← map_mul, hJ, hs,
      map_mul, mc_t]
    simp [t, hτ]
  refine P.exists_base c J β hβ (fun k ↦ Prod.ext rfl (ht k.2)) (fun _ ↦ rfl)
    (fun j ↦ ?_) fun k ↦ ?_
  · obtain ⟨a, ha⟩ := hc j
    exact ⟨_, ha ▸ hD a⟩
  · have : ∀ M ∈ Submodule.span ℚ (Set.range c),
        mc M ∈ Submodule.span ℂ (Set.range fun j ↦ mc (c j)) := fun M hM ↦ by
      induction hM using Submodule.span_induction with
      | mem M hM => obtain ⟨j, rfl⟩ := hM; exact Submodule.subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add M N _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | smul q M _ h => rw [mc_smul]; exact Submodule.smul_mem _ _ h
    change idem b _ _ ∈ _
    exact sum_mem fun l _ ↦ Submodule.smul_mem _ _ (this _ (hspan _))

end Emb

end

end FormTheory
