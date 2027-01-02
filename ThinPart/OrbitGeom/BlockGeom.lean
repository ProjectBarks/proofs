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

public import ThinPart.OrbitGeom.RealPlaces
public import ThinPart.OrbitGeom.Pinned
public import ThinPart.Shared.Defs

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

/-! # Geometry of the blocks of a real projection -/

variable {k : Type} [Field k] [NumberField k] {D n n' : ℕ} {ck : Bracket D k}
  {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ}

/-! ### Complex vectors -/

/-- Complexification of real vectors. -/
def cvec (u : Vec n ℝ) : Vec n ℂ := fun i => u i

theorem norm_cvec (u : Vec n ℝ) : ‖cvec u‖ = ‖u‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · simpa [cvec] using norm_le_pi_norm u i
  · simpa [cvec] using norm_le_pi_norm (cvec u) i

theorem cplx_mulVec_cvec (A : Mat n ℝ) (u : Vec n ℝ) : cplx n A *ᵥ cvec u = cvec (A *ᵥ u) := by
  ext i; simp [cvec, mulVec, dotProduct, cplx_apply]

/-- The operator norm of a real matrix for the sup norm is unchanged by complexification. -/
theorem norm_cplx_mulVec_le {A : Mat n ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u, ‖A *ᵥ u‖ ≤ b * ‖u‖) (z : Vec n ℂ) : ‖cplx n A *ᵥ z‖ ≤ b * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  set w := (cplx n A *ᵥ z) i
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  let ζ : ℂ := (starRingEnd ℂ) w / ‖w‖
  have hζ : ‖ζ‖ = 1 := by simp [ζ, hw]
  let u : Vec n ℝ := fun j => (ζ * z j).re
  have hu : ‖u‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hζ, one_mul]; exact norm_le_pi_norm z j)
  have e : (A *ᵥ u) i = ‖w‖ := by
    have : ζ * w = ‖w‖ := by
      simp only [ζ]; rw [div_mul_eq_mul_div, Complex.conj_mul']; field_simp
    have h2 : (A *ᵥ u) i = (ζ * w).re := by
      simp only [w, u, mulVec, dotProduct, mul_sum, Complex.re_sum, cplx_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, Complex.re_ofReal_mul]
    rw [h2, this, Complex.ofReal_re]
  calc ‖w‖ ≤ ‖A *ᵥ u‖ := by
        have := norm_le_pi_norm (A *ᵥ u) i
        rwa [e, Real.norm_of_nonneg (norm_nonneg _)] at this
    _ ≤ _ := (h u).trans (by gcongr)

theorem norm_cplx_mulVec_le_opLen (g : AdjointGroup c) (z : Vec n ℂ) :
    ‖cplx n (mat g) *ᵥ z‖ ≤ Real.exp ((opLen c).len g) * ‖z‖ :=
  norm_cplx_mulVec_le (Real.exp_pos _).le (norm_mulVec_le_opLen g) z

/-- The operator norm of a complex matrix for the sup norm. -/
def copNorm (A : Mat n ℂ) : ℝ := ‖(toLin' A).toContinuousLinearMap‖

theorem norm_mulVec_le_copNorm (A : Mat n ℂ) (z : Vec n ℂ) : ‖A *ᵥ z‖ ≤ copNorm A * ‖z‖ :=
  (toLin' A).toContinuousLinearMap.le_opNorm z

theorem copNorm_nonneg (A : Mat n ℂ) : 0 ≤ copNorm A := norm_nonneg _

/-! ### Commuting idempotents -/

/-- A set of pairwise commuting idempotent matrices is finite. -/
theorem finite_of_commute_idem {E : Set (Mat n ℂ)} (hE : ∀ e ∈ E, e * e = e)
    (hC : ∀ e ∈ E, ∀ f ∈ E, Commute e f) : E.Finite := by
  -- orthogonal decompositions of the identity into nonzero idempotents commuting with `E`
  let Good : Finset (Mat n ℂ) → Prop := fun F =>
    (∀ f ∈ F, f * f = f ∧ f ≠ 0 ∧ ∀ e ∈ E, Commute f e) ∧
      (∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → f * f' = 0) ∧ ∑ f ∈ F, f = 1
  have hcard : ∀ F, Good F → F.card ≤ n := fun F ⟨h1, _, h3⟩ => by
    choose! r hr hr' using fun f (hf : f ∈ F) => exists_trace_eq_nat (h1 f hf).1
    have hpos : ∀ f ∈ F, 1 ≤ r f := fun f hf => Nat.pos_of_ne_zero fun h0 => (h1 f hf).2.1 (by
      have := hr' f hf
      rw [h0, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at this
      exact toLin'.injective (by rw [this, map_zero]))
    have : ((∑ f ∈ F, r f : ℕ) : ℂ) = n := by
      push_cast
      rw [← sum_congr rfl hr, ← trace_sum, h3]; simp
    refine le_trans ?_ (Nat.cast_injective this).le
    simpa using sum_le_sum hpos
  have hex : ∃ m, ∃ F, Good F ∧ F.card = m := by
    by_cases h : (1 : Mat n ℂ) = 0
    · exact ⟨_, ∅, ⟨by simp, by simp, by simp [h]⟩, rfl⟩
    · exact ⟨_, {1}, ⟨by simp [h], by simp, by simp⟩, rfl⟩
  let Q : ℕ → Prop := fun m => ∃ F, Good F ∧ F.card = m
  obtain ⟨m₀, F₀, hF₀, rfl⟩ := hex
  obtain ⟨F, ⟨h1, h2, h3⟩, hF⟩ := Nat.findGreatest_spec (P := Q) (hcard _ hF₀) ⟨F₀, hF₀, rfl⟩
  have key : ∀ e ∈ E, ∀ f ∈ F, f * e = f ∨ f * e = 0 := fun e he f hf => by
    by_contra! hne
    obtain ⟨hff, -, hfc⟩ := h1 f hf
    have hee := hE e he
    have hfe : e * f = f * e := (hfc e he).eq.symm
    have a1 : f * e * (f * e) = f * e := by
      rw [mul_assoc, ← mul_assoc e, hfe, mul_assoc, hee, ← mul_assoc, hff]
    have hne2 : f - f * e ≠ 0 := sub_ne_zero.2 hne.1.symm
    have b1 : (f - f * e) * (f - f * e) = f - f * e := by
      have c1 : f * (f * e) = f * e := by rw [← mul_assoc, hff]
      have c2 : f * e * f = f * e := by rw [mul_assoc, hfe, ← mul_assoc, hff]
      simp only [mul_sub, sub_mul, hff, a1, c1, c2]; abel
    have o1 : f * e * (f - f * e) = 0 := by
      rw [mul_sub, a1, mul_assoc, hfe, ← mul_assoc, hff, sub_self]
    have o2 : (f - f * e) * (f * e) = 0 := by rw [sub_mul, a1, ← mul_assoc, hff, sub_self]
    have l1 : ∀ f' ∈ F, f ≠ f' → f * e * f' = 0 := fun f' hf' h => by
      rw [mul_assoc, ← (h1 f' hf').2.2 e he |>.eq, ← mul_assoc, h2 f hf f' hf' h, zero_mul]
    have r1 : ∀ f' ∈ F, f ≠ f' → f' * (f * e) = 0 := fun f' hf' h => by
      rw [← mul_assoc, h2 f' hf' f hf h.symm, zero_mul]
    have l2 : ∀ f' ∈ F, f ≠ f' → (f - f * e) * f' = 0 := fun f' hf' h => by
      rw [sub_mul, l1 f' hf' h, h2 f hf f' hf' h, sub_self]
    have r2 : ∀ f' ∈ F, f ≠ f' → f' * (f - f * e) = 0 := fun f' hf' h => by
      rw [mul_sub, r1 f' hf' h, h2 f' hf' f hf h.symm, sub_self]
    have n1 : f * e ∉ F.erase f := fun h => hne.2 (by
      have := l1 _ (mem_of_mem_erase h) (ne_of_mem_erase h).symm; rwa [a1] at this)
    have n2 : f - f * e ∉ F.erase f := fun h => hne2 (by
      have := l2 _ (mem_of_mem_erase h) (ne_of_mem_erase h).symm; rwa [b1] at this)
    have n3 : f * e ≠ f - f * e := fun h => hne.2 (by rwa [← h, a1] at o1)
    let F' := insert (f * e) (insert (f - f * e) (F.erase f))
    have hG : Good F' := by
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩
      · simp only [F', mem_insert, mem_erase] at hx
        rcases hx with rfl | rfl | ⟨-, hx⟩
        · exact ⟨a1, hne.2, fun e' he' => (hfc e' he').mul_left (hC e he e' he')⟩
        · exact ⟨b1, hne2, fun e' he' =>
            (hfc e' he').sub_left ((hfc e' he').mul_left (hC e he e' he'))⟩
        · exact h1 x hx
      · simp only [F', mem_insert, mem_erase] at hx hy
        rcases hx with rfl | rfl | ⟨hx0, hx⟩ <;> rcases hy with rfl | rfl | ⟨hy0, hy⟩
        exacts [absurd rfl hxy, o1, l1 _ hy hy0.symm, o2, absurd rfl hxy, l2 _ hy hy0.symm,
          r1 _ hx hx0.symm, r2 _ hx hx0.symm, h2 _ hx _ hy hxy]
      · rw [sum_insert (by simp [n1, n3]), sum_insert n2, ← add_assoc, add_sub_cancel,
          add_sum_erase _ (fun f => f) hf, h3]
    have hc' : F'.card = F.card + 1 := by
      rw [card_insert_of_notMem (by simp [n1, n3]), card_insert_of_notMem n2,
        card_erase_of_mem hf]
      have := card_pos.2 ⟨f, hf⟩; omega
    exact Nat.findGreatest_is_greatest (P := Q)
      (show Nat.findGreatest Q n < F'.card by omega) (hcard _ hG) ⟨F', hG, rfl⟩
  refine ((F.powerset.image fun G => ∑ f ∈ G, f).finite_toSet).subset fun e he => ?_
  refine mem_image.2 ⟨F.filter fun f => f * e = f, mem_powerset.2 (filter_subset _ _), ?_⟩
  rw [sum_filter]
  conv_rhs => rw [← one_mul e, ← h3, sum_mul]
  refine sum_congr rfl fun f hf => ?_
  split_ifs with h
  · exact h.symm
  · exact ((key e he f hf).resolve_left h).symm

variable (c) in
/-- The idempotents attached to embeddings in some real projection onto `c`. -/
def centIdem : Set (Mat n ℂ) :=
  {e | ∃ (k : Type) (_ : Field k) (_ : NumberField k) (D : ℕ) (ck : Bracket D k)
    (φ : Vec D k →+ Vec n ℝ) (P : Proj ck c φ) (σ : k →+* ℂ), e = idem (realC P) σ}

theorem commute_idem_ad (P : Proj ck c φ) (σ : k →+* ℂ) (v : Vec n ℝ) :
    Commute (idem (realC P) σ) (cplx n (ad c v)) :=
  (commute_idem_of (realC P) (X := cplx n (ad c v)) (fun r => (P.commute_scal_ad r v).symm.map (cplx n)) σ).symm

theorem commute_realC_of_ad (P : Proj ck c φ) {X : Mat n ℂ}
    (hX : ∀ v, Commute X (cplx n (ad c v))) (a : Mat D k) : Commute X (realC P a) :=
  P.real_induction (p := fun A => Commute X (cplx n A)) (fun x => hX _)
    (fun A B hA hB => by rw [map_mul]; exact hA.mul_right hB)
    (by rw [map_zero]; exact Commute.zero_right _)
    (fun A B hA hB => by rw [map_add]; exact hA.add_right hB)
    (fun A hA => by rw [map_neg]; exact hA.neg_right) a

theorem finite_centIdem : (centIdem c).Finite := by
  refine finite_of_commute_idem ?_ ?_
  · rintro _ ⟨k, _, _, D, ck, φ, P, σ, rfl⟩; exact idem_mul_self _ _
  · rintro _ ⟨k, _, _, D, ck, φ, P, σ, rfl⟩ _ ⟨k', _, _, D', ck', φ', P', σ', rfl⟩
    exact commute_idem_of _ (fun r => by
      rw [scalC_apply]; exact commute_realC_of_ad P' (commute_idem_ad P σ) _) σ'

variable (c) in
/-- A bound for the norms of all idempotents attached to embeddings. -/
theorem exists_centIdem_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ e ∈ centIdem c, ∀ z, ‖e *ᵥ z‖ ≤ M * ‖z‖ := by
  refine ⟨∑ e ∈ (finite_centIdem (c := c)).toFinset, copNorm e,
    sum_nonneg fun e _ => copNorm_nonneg e, fun e he z => (norm_mulVec_le_copNorm e z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun e _ => copNorm_nonneg e)
    ((Set.Finite.mem_toFinset _).2 he)) (norm_nonneg _)

/-! ### The decomposition attached to a real projection -/

/-- The compact complement of a real projection. -/
structure Compl (P : Proj ck c φ) where
  n' : ℕ
  c' : Bracket n' ℝ
  ψ : Vec D k →+ Vec n' ℝ
  semi : IsSemisimple c'
  cpt : IsCompactType c'
  pr : Proj ck c' ψ
  one : ∀ σ, mult (realC P) (idx0 P) σ + mult (realC pr) (idx0 P) σ = 1

theorem nonempty_compl (hc : IsAbsSimple ck) (h : IsRealProjection ck c φ) :
    Nonempty (Compl (Proj.of_isRealProjection hc h)) := by
  obtain ⟨n', c', ψ, h1, h2, h3, -, h5, h6⟩ := id h
  have pr : Proj ck c' ψ := by
    refine ⟨hc, h5, ?_⟩
    have := congrArg (Submodule.map (LinearMap.snd ℝ (Vec n ℝ) (Vec n' ℝ))) h6
    rwa [Submodule.map_span, Submodule.map_top,
      LinearMap.range_eq_top.2 LinearMap.snd_surjective, ← Set.range_comp] at this
  exact ⟨⟨n', c', ψ, h1, h2, pr, mult_add_mult _ pr h3 h6⟩⟩

namespace Compl

variable {P : Proj ck c φ} (Q : Compl P)
include Q

theorem free : MultFree P := fun σ => by have := Q.one σ; omega

theorem free' : MultFree Q.pr := fun σ => by
  have := Q.one σ; change mult (realC Q.pr) (idx0 P) σ ≤ 1; omega

end Compl

/-- The embeddings occurring in `ℝ^n`, as a finset. -/
def plSet (P : Proj ck c φ) : Finset (k →+* ℂ) :=
  univ.filter fun σ => mult (realC P) (idx0 P) σ ≠ 0

theorem mem_plSet {P : Proj ck c φ} {σ : k →+* ℂ} :
    σ ∈ plSet P ↔ mult (realC P) (idx0 P) σ ≠ 0 := by simp [plSet]

theorem card_mul_eq {P : Proj ck c φ} (h : MultFree P) : D * (plSet P).card = n := by
  have := trace_scalC (realC P) (idx0 P) 1
  have e : ∀ σ, (mult (realC P) (idx0 P) σ : ℂ) =
      if mult (realC P) (idx0 P) σ ≠ 0 then 1 else 0 := fun σ => by
    split_ifs with h0
    · rw [h.eq_one ⟨σ, h0⟩]; simp
    · rw [not_not.1 h0]; simp
  simp only [map_one, mul_one, trace_one, Fintype.card_fin] at this
  rw [sum_congr rfl fun σ _ => e σ, sum_boole] at this
  rw [plSet]
  exact_mod_cast this.symm

theorem card_plSet_le {P : Proj ck c φ} (h : MultFree P) : (plSet P).card ≤ n :=
  (Nat.le_mul_of_pos_left _ P.simple.1).trans (card_mul_eq h).le

theorem dim_le {P : Proj ck c φ} (h : MultFree P) (hn : 0 < n) : D ≤ n := by
  have := card_mul_eq h
  refine (Nat.le_mul_of_pos_right (n := D) (m := (plSet P).card) (Nat.pos_of_ne_zero fun h0 => ?_)).trans
    this.le
  rw [h0, mul_zero] at this; omega

/-! ### Norms on the blocks -/

/-- The embedding of a block. -/
def blkL {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) : Vec D ℂ →ₗ[ℂ] Vec n ℂ :=
  toLin' (blk h σ).emb

theorem blkL_apply {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) (u : Vec D ℂ) :
    blkL h σ u = (blk h σ).emb *ᵥ u := rfl

theorem Block.emb_injective {ρ : Mat D k →+* Mat n ℂ} {e : Mat n ℂ} {σ : k →+* ℂ}
    (b : Block ρ e σ) : Function.Injective b.emb.mulVec := fun u v huv => by
  have := congrArg b.pr.mulVec huv
  rwa [mulVec_mulVec, mulVec_mulVec, b.pr_emb, one_mulVec, one_mulVec] at this

theorem blkL_injective {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) :
    Function.Injective (blkL h σ) := (blk h σ).emb_injective

theorem blkL_locRep {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) (g : AdjointGroup c)
    (u : Vec D ℂ) : blkL h σ (locRep h σ g *ᵥ u) = cplx n (mat g) *ᵥ blkL h σ u := by
  rw [blkL_apply, blkL_apply, mulVec_mulVec, mulVec_mulVec, locRep_apply,
    (blk h σ).emb_loc (commute_idem_mat h g σ)]

theorem norm_blkL_le {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) (g : AdjointGroup c)
    (u : Vec D ℂ) : ‖blkL h σ (locRep h σ g *ᵥ u)‖ ≤ Real.exp ((opLen c).len g) * ‖blkL h σ u‖ := by
  rw [blkL_locRep]; exact norm_cplx_mulVec_le_opLen g _

theorem locRep_eq {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) {a : Mat D k}
    {g : AdjointGroup c} (hg : P.real a = mat g) : locRep h σ g = a.map σ := by
  rw [locRep_apply, ← hg]; exact (blk h σ).loc_ρ a

/-- A bound on all blocks gives a bound on the whole space. -/
theorem norm_mulVec_le_of_blocks {P : Proj ck c φ} (h : MultFree P) {M : ℝ} (hM : 0 ≤ M)
    (hMe : ∀ e ∈ centIdem c, ∀ z, ‖e *ᵥ z‖ ≤ M * ‖z‖) {g : AdjointGroup c} {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ σ u, ‖blkL h σ (locRep h σ g *ᵥ u)‖ ≤ b * ‖blkL h σ u‖) (u : Vec n ℝ) :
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
    rw [blkL_locRep, blkL_apply, mulVec_mulVec _ (blk h σ).emb, (blk h σ).emb_pr] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      (hMe _ ⟨k, _, _, D, ck, φ, P, σ, rfl⟩ z) hb)
  refine (sum_le_sum fun σ _ => this σ).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_subtype]
  have hc : ((plSet P).card : ℝ) ≤ n := by exact_mod_cast card_plSet_le h
  calc _ ≤ (n : ℝ) * (b * (M * ‖z‖)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem opLen_le_of_blocks {P : Proj ck c φ} (h : MultFree P) {M : ℝ} (hM : 0 ≤ M)
    (hMe : ∀ e ∈ centIdem c, ∀ z, ‖e *ᵥ z‖ ≤ M * ‖z‖) {g : AdjointGroup c} {t : ℝ} (ht : 0 ≤ t)
    (h1 : ∀ σ u, ‖blkL h σ (locRep h σ g *ᵥ u)‖ ≤ Real.exp t * ‖blkL h σ u‖)
    (h2 : ∀ σ u, ‖blkL h σ (locRep h σ g⁻¹ *ᵥ u)‖ ≤ Real.exp t * ‖blkL h σ u‖) :
    (opLen c).len g ≤ t + n * M := by
  have : (n : ℝ) * M * Real.exp t ≤ Real.exp (t + n * M) := by
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (n * M)]) (by positivity)
  exact opLen_le (by positivity)
    (fun u => (norm_mulVec_le_of_blocks h hM hMe (by positivity) h1 u).trans (by gcongr))
    fun u => (norm_mulVec_le_of_blocks h hM hMe (by positivity) h2 u).trans (by gcongr)

/-! ### Traces at the places of `ℝ^n` -/

theorem trace_map' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : Mat D R) :
    (a.map f).trace = f a.trace := (AddMonoidHom.map_trace f a).symm

theorem norm_trace_le_of_pl {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) {a : Mat D k}
    {g : AdjointGroup c} (hg : P.real a = mat g) (x : AdjointGroup c) :
    ‖(σ : k →+* ℂ) a.trace‖ ≤ D * Real.exp ((opLen c).len (x⁻¹ * (g * x))) := by
  have e : (locRep h σ (x⁻¹ * (g * x))).trace = (σ : k →+* ℂ) a.trace := by
    rw [map_mul, trace_mul_comm, ← map_mul, mul_inv_cancel_right, locRep_eq h σ hg, trace_map']
  rw [← e]
  simpa using norm_trace_le_of_gauge (indGauge _ (blkL_injective h σ))
    (norm_blkL_le h σ (x⁻¹ * (g * x)))

end

end OrbitGeom
