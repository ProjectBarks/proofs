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

public import OddDegreeKernel.Zeta.Count

/-! # The Galois closure of a number field with a short basis -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Zeta

open NumberField Module Finset Polynomial

noncomputable section

/-- The image of an integer under an embedding. -/
def im {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] (φ : L →ₐ[ℚ] K) : 𝓞 L →+* 𝓞 K :=
  RingOfIntegers.mapRingHom φ.toRingHom

theorem coe_im {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] (φ : L →ₐ[ℚ] K) (y : 𝓞 L) :
    algebraMap (𝓞 K) K (im φ y) = φ (algebraMap (𝓞 L) L y) := rfl

theorem coe_smul' {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (y : 𝓞 K) :
    algebraMap (𝓞 K) K (σ • y) = σ (algebraMap (𝓞 K) K y) := rfl

/-- Bound for the house of the basis of the closure. -/
def basB (n : ℕ) (D : ℝ) : ℝ := primB n D ^ (n * n)

/-- The Galois closure `K` of `L = ℚ(θ)`. -/
structure Clo (L K : Type) [Field L] [NumberField L] [Field K] [NumberField K] where
  θ : 𝓞 L
  gen : IntermediateField.adjoin ℚ {(θ : L)} = ⊤
  bound : ∀ (φ : L →ₐ[ℚ] K) (w : InfinitePlace K), ab w (im φ θ) ≤ primB (finrank ℚ L) (dsc L)
  card : Fintype.card (L →ₐ[ℚ] K) = finrank ℚ L
  φ₀ : L →ₐ[ℚ] K
  trans : ∀ φ : L →ₐ[ℚ] K, ∃ σ : K ≃ₐ[ℚ] K, σ (φ₀ θ) = φ θ
  faith : ∀ σ : K ≃ₐ[ℚ] K, (∀ φ : L →ₐ[ℚ] K, σ (φ θ) = φ θ) → σ = 1
  deg : finrank ℚ K ≤ finrank ℚ L ^ finrank ℚ L
  b : Fin (finrank ℚ K) → 𝓞 K
  indep : LinearIndependent ℚ fun i => algebraMap (𝓞 K) K (b i)
  bbound : ∀ i (w : InfinitePlace K), ab w (b i) ≤ basB (finrank ℚ L) (dsc L)

section Span

variable {K : Type} [Field K] [NumberField K]

/-- The rational span of a finite set of integers. -/
def spanQ (F : Finset (𝓞 K)) : Submodule ℚ K :=
  Submodule.span ℚ (algebraMap (𝓞 K) K '' (F : Set (𝓞 K)))

theorem mem_spanQ {F : Finset (𝓞 K)} {f : 𝓞 K} (hf : f ∈ F) :
    algebraMap (𝓞 K) K f ∈ spanQ F := Submodule.subset_span ⟨f, hf, rfl⟩

theorem mul_mem_of_span {s : Set K} {V : Submodule ℚ K} {y x : K} (h : ∀ z ∈ s, y * z ∈ V)
    (hx : x ∈ Submodule.span ℚ s) : y * x ∈ V := by
  have : Submodule.span ℚ s ≤ V.comap (LinearMap.mulLeft ℚ y) := Submodule.span_le.2 h
  exact this hx

theorem mul_mem_of_spanQ {F : Finset (𝓞 K)} {V : Submodule ℚ K} {y x : K}
    (h : ∀ f ∈ F, y * algebraMap (𝓞 K) K f ∈ V) (hx : x ∈ spanQ F) : y * x ∈ V :=
  mul_mem_of_span (by rintro _ ⟨f, hf, rfl⟩; exact h f hf) hx

/-- A small set of short integers whose span contains `1` and is stable under the `t i`. -/
theorem exists_span {ι : Type*} (t : ι → 𝓞 K) {n : ℕ} {H : ℝ} (hn : 0 < n) (hH : 1 ≤ H)
    (ht : ∀ i w, ab w (t i) ≤ H)
    (hred : ∀ i k, algebraMap (𝓞 K) K (t i) ^ k ∈
      Submodule.span ℚ (Set.range fun j : Fin n => algebraMap (𝓞 K) K (t i) ^ (j : ℕ)))
    (s : Finset ι) :
    ∃ F : Finset (𝓞 K), F.card ≤ n ^ s.card ∧ (∀ f ∈ F, ∀ w, ab w f ≤ H ^ (n * s.card)) ∧
      (1 : K) ∈ spanQ F ∧ ∀ i ∈ s, ∀ x ∈ spanQ F, algebraMap (𝓞 K) K (t i) * x ∈ spanQ F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{1}, by simp, fun f hf w => ?_, ?_, by simp⟩
    · rw [mem_singleton.1 hf]; simp [ab]
    · simpa using mem_spanQ (mem_singleton_self (1 : 𝓞 K))
  | insert i s hi ih =>
    obtain ⟨F, h1, h2, h3, h4⟩ := ih
    let F' := (F ×ˢ range n).image fun a => a.1 * t i ^ a.2
    have key : ∀ x ∈ spanQ F, ∀ k : ℕ, x * algebraMap (𝓞 K) K (t i) ^ k ∈ spanQ F' := by
      intro x hx k
      rw [mul_comm]
      refine mul_mem_of_spanQ (fun f hf => ?_) hx
      rw [mul_comm]
      refine mul_mem_of_span ?_ (hred i k)
      rintro _ ⟨j, rfl⟩
      have : f * t i ^ (j : ℕ) ∈ F' :=
        mem_image.2 ⟨(f, j), mem_product.2 ⟨hf, mem_range.2 j.2⟩, rfl⟩
      simpa using mem_spanQ this
    have hF' : ∀ f' ∈ F', ∃ f ∈ F, ∃ k < n, f' = f * t i ^ k := fun f' hf' => by
      obtain ⟨⟨f, k⟩, h, rfl⟩ := mem_image.1 hf'
      exact ⟨f, (mem_product.1 h).1, k, mem_range.1 (mem_product.1 h).2, rfl⟩
    rw [card_insert_of_notMem hi]
    refine ⟨F', ?_, fun f' hf' w => ?_, by simpa using key 1 h3 0, fun j hj x hx => ?_⟩
    · refine card_image_le.trans ?_
      rw [card_product, card_range, pow_succ]; exact Nat.mul_le_mul_right _ h1
    · obtain ⟨f, hf, k, hk, rfl⟩ := hF' f' hf'
      rw [ab_mul, ab_pow, Nat.mul_succ, pow_add]
      exact mul_le_mul (h2 f hf w) ((pow_le_pow_left₀ (ab_nonneg _ _) (ht i w) k).trans
        (pow_le_pow_right₀ hH hk.le)) (pow_nonneg (ab_nonneg _ _) _) (by positivity)
    · refine mul_mem_of_spanQ (fun f' hf' => ?_) hx
      obtain ⟨f, hf, k, -, rfl⟩ := hF' f' hf'
      rw [map_mul, map_pow]
      rcases mem_insert.1 hj with rfl | hj
      · have := key _ (mem_spanQ hf) (k + 1)
        convert this using 1; ring
      · rw [← mul_assoc]; exact key _ (h4 j hj _ (mem_spanQ hf)) k

theorem spanQ_eq_top {F : Finset (𝓞 K)} {s : Set K} (hs : Algebra.adjoin ℚ s = ⊤)
    (h1 : (1 : K) ∈ spanQ F) (hst : ∀ y ∈ s, ∀ x ∈ spanQ F, y * x ∈ spanQ F) :
    spanQ F = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have : ∀ x ∈ spanQ F, y * x ∈ spanQ F :=
    Algebra.adjoin_induction (p := fun y _ => ∀ x ∈ spanQ F, y * x ∈ spanQ F) hst
      (fun r x hx => by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hx)
      (fun a b _ _ ha hb x hx => by rw [add_mul]; exact add_mem (ha x hx) (hb x hx))
      (fun a b _ _ ha hb x hx => by rw [mul_assoc]; exact ha _ (hb x hx))
      (show y ∈ Algebra.adjoin ℚ s by rw [hs]; trivial)
  simpa using this 1 h1

theorem exists_basis_of_spanQ {F : Finset (𝓞 K)} (hF : spanQ F = ⊤) :
    finrank ℚ K ≤ F.card ∧ ∃ b : Fin (finrank ℚ K) → 𝓞 K, (∀ i, b i ∈ F) ∧
      LinearIndependent ℚ fun i => algebraMap (𝓞 K) K (b i) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [← finrank_top, ← hF, spanQ, ← coe_image]
    exact (finrank_span_finset_le_card _).trans card_image_le
  obtain ⟨S, hS, hsp, hli⟩ := exists_linearIndependent ℚ
    (algebraMap (𝓞 K) K '' (F : Set (𝓞 K)))
  have hfin : S.Finite := (F.finite_toSet.image _).subset hS
  have := hfin.fintype
  let B := Basis.mk hli (by rw [Subtype.range_coe, hsp]; exact hF.ge)
  let e := (Fintype.equivFinOfCardEq (finrank_eq_card_basis B).symm).symm
  choose b hb hb' using fun i => hS (e i).2
  refine ⟨b, hb, ?_⟩
  have := hli.comp e e.injective
  convert this using 1
  exact funext hb'

end Span

variable {L : Type} [Field L] [NumberField L]

theorem exists_clo_aux {K : Type} [Field K] [NumberField K] (θ : 𝓞 L)
    (hθ : IntermediateField.adjoin ℚ {(θ : L)} = ⊤)
    (hb : ∀ w, ab w θ ≤ primB (finrank ℚ L) (dsc L))
    [(minpoly ℚ (θ : L)).IsSplittingField ℚ K] [IsGalois ℚ K] : Nonempty (Clo L K) := by
  classical
  let pb := PowerBasis.ofAdjoinSimpleEqTop (K := ℚ) (IsIntegral.of_finite ℚ (θ : L)) hθ
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hdim : pb.dim = finrank ℚ L := pb.finrank.symm
  have hsplit := IsSplittingField.splits K (minpoly ℚ (θ : L))
  have hcard : Fintype.card (L →ₐ[ℚ] K) = finrank ℚ L := by
    rw [Fintype.card_eq_nat_card, AlgHom.natCard_of_powerBasis pb
      (Algebra.IsSeparable.isSeparable ℚ _) (by rwa [hgen]), hdim]
  have hroot : ∀ x ∈ (minpoly ℚ (θ : L)).rootSet K, ∃ φ : L →ₐ[ℚ] K, φ θ = x := fun x hx =>
    ⟨pb.lift x (by rw [hgen]; exact (mem_rootSet.1 hx).2),
      (congrArg _ hgen.symm).trans (pb.lift_gen _ _)⟩
  have hbound : ∀ (φ : L →ₐ[ℚ] K) (w : InfinitePlace K), ab w (im φ θ) ≤ primB (finrank ℚ L) (dsc L) :=
    fun φ w => by
    rw [← norm_emb]; exact hb (InfinitePlace.mk (w.embedding.comp φ.toRingHom))
  have hred : ∀ (φ : L →ₐ[ℚ] K) k, algebraMap (𝓞 K) K (im φ θ) ^ k ∈ Submodule.span ℚ
      (Set.range fun j : Fin (finrank ℚ L) => algebraMap (𝓞 K) K (im φ θ) ^ (j : ℕ)) := by
    intro φ k
    have h := IsIntegral.mem_span_pow (R := ℚ) (x := φ θ) (y := φ θ ^ k)
      (IsIntegral.of_finite ℚ _) ⟨X ^ k, by simp⟩
    rwa [minpoly.algHom_eq φ φ.toRingHom.injective, ← hgen, pb.natDegree_minpoly, hdim,
      hgen] at h
  have hH : 1 ≤ primB (finrank ℚ L) (dsc L) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) one_le_dsc
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := exists_span (fun φ : L →ₐ[ℚ] K => im φ θ) finrank_pos hH
    hbound hred univ
  rw [card_univ, hcard] at hF1 hF2
  have hadj := IsSplittingField.adjoin_rootSet K (minpoly ℚ (θ : L))
  obtain ⟨hdeg, b, hbF, hli⟩ := exists_basis_of_spanQ (spanQ_eq_top hadj hF3 fun y hy => by
    obtain ⟨φ, rfl⟩ := hroot y hy; exact hF4 φ (mem_univ _))
  obtain ⟨φ₀⟩ : Nonempty (L →ₐ[ℚ] K) := Fintype.card_pos_iff.1 (hcard ▸ finrank_pos)
  refine ⟨⟨θ, hθ, hbound, hcard, φ₀, fun φ => ?_, fun σ hσ => ?_, hdeg.trans hF1, b, hli,
    fun i w => hF2 _ (hbF i) w⟩⟩
  · exact minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) (by
      rw [minpoly.algHom_eq φ₀ φ₀.toRingHom.injective, aeval_algHom_apply, minpoly.aeval,
        map_zero])
  · have : σ.toAlgHom = AlgHom.id ℚ K := AlgHom.ext_of_adjoin_eq_top hadj fun x hx => by
      obtain ⟨φ, rfl⟩ := hroot x hx; exact hσ φ
    exact AlgEquiv.ext fun x => DFunLike.congr_fun this x

/-- Existence of the closure, in continuation form. -/
theorem with_clo {P : Prop}
    (h : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Clo L K → P) : P := by
  obtain ⟨θ, hθ, hb⟩ := exists_prim (L := L)
  have : NumberField (minpoly ℚ (θ : L)).SplittingField := ⟨⟩
  have : IsGalois ℚ (minpoly ℚ (θ : L)).SplittingField :=
    IsGalois.of_separable_splitting_field (Algebra.IsSeparable.isSeparable ℚ (θ : L))
  obtain ⟨g⟩ := exists_clo_aux (K := (minpoly ℚ (θ : L)).SplittingField) θ hθ hb
  exact h _ g

end

end CountPart.Zeta
