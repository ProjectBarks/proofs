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

public import SuperApproximation.Definitions

/-!
# Zariski topology on `GL_d(ℚ̄)` and the identity component
-/

@[expose] public section

set_option linter.all false

namespace Shared

open SuperApproximation MvPolynomial

noncomputable section

variable {d : ℕ}

/-- Points of `GL_d(ℚ̄)`. -/
abbrev GB (d : ℕ) := GL (Fin d) Qbar
/-- Polynomials in the matrix entries. -/
abbrev Poly (d : ℕ) := MvPolynomial (Fin d × Fin d) Qbar
/-- Matrices over `ℚ̄`. -/
abbrev MB (d : ℕ) := Matrix (Fin d) (Fin d) Qbar

/-! ### Evaluation -/

/-- Evaluation of a polynomial at a matrix. -/
def evM (A : MB d) : Poly d →+* Qbar := eval fun ij => A ij.1 ij.2

theorem evalAt_eq (g : GB d) (f : Poly d) : evalAt g f = evM (g : MB d) f := rfl

@[simp] theorem evalAt_mul (g : GB d) (f h : Poly d) : evalAt g (f * h) = evalAt g f * evalAt g h :=
  map_mul _ _ _
@[simp] theorem evalAt_add (g : GB d) (f h : Poly d) : evalAt g (f + h) = evalAt g f + evalAt g h :=
  map_add _ _ _
@[simp] theorem evalAt_sub (g : GB d) (f h : Poly d) : evalAt g (f - h) = evalAt g f - evalAt g h :=
  map_sub _ _ _
@[simp] theorem evalAt_C (g : GB d) (a : Qbar) : evalAt g (C a) = a := eval_C _
@[simp] theorem evalAt_X (g : GB d) (ij : Fin d × Fin d) : evalAt g (X ij) = (g : MB d) ij.1 ij.2 :=
  eval_X _
@[simp] theorem evalAt_zero (g : GB d) : evalAt g 0 = 0 := map_zero _
@[simp] theorem evalAt_one (g : GB d) : evalAt g 1 = 1 := map_one _
@[simp] theorem evalAt_pow (g : GB d) (f : Poly d) (n : ℕ) : evalAt g (f ^ n) = evalAt g f ^ n :=
  map_pow _ _ _

/-! ### Closure -/

/-- The ideal of polynomials vanishing on `X`. -/
def ideal (X : Set (GB d)) : Ideal (Poly d) where
  carrier := {f | ∀ x ∈ X, evalAt x f = 0}
  add_mem' hf hh x hx := by rw [evalAt_add, hf x hx, hh x hx, add_zero]
  zero_mem' x _ := evalAt_zero x
  smul_mem' c f hf x hx := by rw [smul_eq_mul, evalAt_mul, hf x hx, mul_zero]

theorem mem_ideal {X : Set (GB d)} {f : Poly d} : f ∈ ideal X ↔ ∀ x ∈ X, evalAt x f = 0 := Iff.rfl

theorem ideal_anti {X Y : Set (GB d)} (h : X ⊆ Y) : ideal Y ≤ ideal X := fun _ hf x hx => hf x (h hx)

theorem subset_zcl (X : Set (GB d)) : X ⊆ zariskiClosure X := fun x hx _ hf => hf x hx

theorem zcl_mono {X Y : Set (GB d)} (h : X ⊆ Y) : zariskiClosure X ⊆ zariskiClosure Y :=
  fun _ hx f hf => hx f fun y hy => hf y (h hy)

theorem ideal_zcl (X : Set (GB d)) : ideal (zariskiClosure X) = ideal X :=
  le_antisymm (ideal_anti (subset_zcl X)) fun _ hf _ hx => hx _ hf

theorem zcl_idem (X : Set (GB d)) : zariskiClosure (zariskiClosure X) = zariskiClosure X :=
  Set.Subset.antisymm (fun _ hx _ hf => hx _ fun _ hy => hy _ hf) (subset_zcl _)

/-- Zariski closed subsets of `GL_d(ℚ̄)`. -/
def ZClosed (X : Set (GB d)) : Prop := zariskiClosure X ⊆ X

theorem zclosed_zcl (X : Set (GB d)) : ZClosed (zariskiClosure X) := (zcl_idem X).le

theorem ZClosed.eq {X : Set (GB d)} (h : ZClosed X) : zariskiClosure X = X :=
  Set.Subset.antisymm h (subset_zcl X)

theorem ZClosed.zcl_subset {X Y : Set (GB d)} (hY : ZClosed Y) (h : X ⊆ Y) : zariskiClosure X ⊆ Y :=
  (zcl_mono h).trans hY

/-- The common zeros of a set of polynomials. -/
def zeros (S : Set (Poly d)) : Set (GB d) := {g | ∀ f ∈ S, evalAt g f = 0}

theorem zclosed_zeros (S : Set (Poly d)) : ZClosed (zeros S) := fun _ hg f hf => hg f fun _ hx => hx f hf

theorem zclosed_zero (f : Poly d) : ZClosed {g : GB d | evalAt g f = 0} :=
  fun _ hg => hg f fun _ hx => hx

theorem zclosed_empty : ZClosed (∅ : Set (GB d)) := fun _ hg => by
  have := hg 1 (by simp); simp at this

theorem zclosed_univ : ZClosed (Set.univ : Set (GB d)) := Set.subset_univ _

theorem ZClosed.inter {X Y : Set (GB d)} (hX : ZClosed X) (hY : ZClosed Y) : ZClosed (X ∩ Y) :=
  fun _ hg => ⟨hX (zcl_mono Set.inter_subset_left hg), hY (zcl_mono Set.inter_subset_right hg)⟩

theorem zclosed_iInter {ι : Sort*} {X : ι → Set (GB d)} (h : ∀ i, ZClosed (X i)) :
    ZClosed (⋂ i, X i) := fun _ hg => Set.mem_iInter.2 fun i => h i (zcl_mono (Set.iInter_subset X i) hg)

theorem zcl_union (X Y : Set (GB d)) :
    zariskiClosure (X ∪ Y) ⊆ zariskiClosure X ∪ zariskiClosure Y := by
  intro g hg
  by_contra hn
  rw [Set.mem_union, not_or] at hn
  have sep : ∀ Z : Set (GB d), g ∉ zariskiClosure Z → ∃ f ∈ ideal Z, evalAt g f ≠ 0 := fun Z hZ => by
    by_contra h; push Not at h; exact hZ h
  obtain ⟨f, hf, hgf⟩ := sep X hn.1
  obtain ⟨h, hh, hgh⟩ := sep Y hn.2
  have := hg (f * h) (by
    rintro x (hx | hx)
    · simp [hf x hx]
    · simp [hh x hx])
  simp [hgf, hgh] at this

theorem ZClosed.union {X Y : Set (GB d)} (hX : ZClosed X) (hY : ZClosed Y) : ZClosed (X ∪ Y) :=
  (zcl_union X Y).trans (Set.union_subset_union hX hY)

theorem zclosed_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {X : ι → Set (GB d)}
    (h : ∀ i ∈ s, ZClosed (X i)) : ZClosed (⋃ i ∈ s, X i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using zclosed_empty
  | insert _ _ ih =>
    rw [Set.biUnion_insert]
    exact (h _ (Set.mem_insert _ _)).union (ih fun i hi => h i (Set.mem_insert_of_mem _ hi))

theorem zclosed_singleton (g : GB d) : ZClosed ({g} : Set (GB d)) := by
  intro x hx
  apply Units.ext; ext i j
  have := hx (X (i, j) - C ((g : MB d) i j)) (by rintro y rfl; simp)
  simpa [sub_eq_zero] using this

theorem zclosed_of_finite {X : Set (GB d)} (h : X.Finite) : ZClosed X := by
  simpa using zclosed_biUnion h fun g _ => zclosed_singleton g

theorem eq_of_ideal_le {X Y : Set (GB d)} (hX : ZClosed X) (h : ideal X ≤ ideal Y) : Y ⊆ X :=
  fun y hy => hX fun _ hf => h hf y hy

/-- A point of `X` outside a closed `Y` is separated by one polynomial. -/
theorem exists_sep {Y : Set (GB d)} (hY : ZClosed Y) {g : GB d} (hg : g ∉ Y) :
    ∃ f ∈ ideal Y, evalAt g f ≠ 0 := by
  by_contra hn
  push Not at hn
  exact hg (hY fun f hf => hn f hf)

/-! ### Polynomial maps -/

/-- The generic matrix. -/
def genM (d : ℕ) : Matrix (Fin d) (Fin d) (Poly d) := Matrix.of fun i j => X (i, j)

/-- A constant matrix of polynomials. -/
def constM (A : MB d) : Matrix (Fin d) (Fin d) (Poly d) := A.map C

/-- Substitute the entries of `M` into `f`. -/
def subst (M : Matrix (Fin d) (Fin d) (Poly d)) : Poly d →+* Poly d :=
  eval₂Hom C fun ij => M ij.1 ij.2

theorem evM_subst (A : MB d) (M : Matrix (Fin d) (Fin d) (Poly d)) (f : Poly d) :
    evM A (subst M f) = evM (M.map (evM A)) f := by
  have : (evM A).comp (subst M) = evM (M.map (evM A)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [subst, evM]
    · intro ij; simp [subst, evM]
  exact congrArg (fun φ : Poly d →+* Qbar => φ f) this

theorem map_genM (A : MB d) : (genM d).map (evM A) = A := by
  ext i j; simp [genM, evM]

theorem map_constM (A B : MB d) : (constM B).map (evM A) = B := by
  ext i j; simp [constM, evM]

theorem map_mulM (A : MB d) (M N : Matrix (Fin d) (Fin d) (Poly d)) :
    (M * N).map (evM A) = M.map (evM A) * N.map (evM A) := Matrix.map_mul

/-- `φ` pulls back zero sets of polynomials to zero sets of polynomials. -/
def ZMap (φ : GB d → GB d) : Prop := ∀ f : Poly d, ∃ f' : Poly d, ∀ x, evalAt x f' = 0 ↔ evalAt (φ x) f = 0

theorem zmap_of_matrix {φ : GB d → GB d} (M : Matrix (Fin d) (Fin d) (Poly d))
    (hM : ∀ x : GB d, M.map (evM (x : MB d)) = (φ x : MB d)) : ZMap φ :=
  fun f => ⟨subst M f, fun x => by rw [evalAt_eq, evM_subst, hM]; rfl⟩

theorem zmap_mul_left (a : GB d) : ZMap (a * ·) :=
  zmap_of_matrix (constM (a : MB d) * genM d) fun x => by rw [map_mulM, map_constM, map_genM]; rfl

theorem zmap_mul_right (a : GB d) : ZMap (· * a) :=
  zmap_of_matrix (genM d * constM (a : MB d)) fun x => by rw [map_mulM, map_constM, map_genM]; rfl

theorem ZMap.comp {φ ψ : GB d → GB d} (hφ : ZMap φ) (hψ : ZMap ψ) : ZMap (φ ∘ ψ) := fun f => by
  obtain ⟨f1, h1⟩ := hφ f
  obtain ⟨f2, h2⟩ := hψ f1
  exact ⟨f2, fun x => (h2 x).trans (h1 _)⟩

theorem zmap_conj (a : GB d) : ZMap fun x => a * x * a⁻¹ :=
  (zmap_mul_right a⁻¹).comp (zmap_mul_left a)

theorem ZMap.preimage {φ : GB d → GB d} (hφ : ZMap φ) {Y : Set (GB d)} (hY : ZClosed Y) :
    ZClosed (φ ⁻¹' Y) := by
  intro x hx
  apply hY
  intro f hf
  obtain ⟨f', h⟩ := hφ f
  exact (h x).1 (hx f' fun y hy => (h y).2 (hf _ hy))

theorem ZMap.image_zcl {φ : GB d → GB d} (hφ : ZMap φ) (X : Set (GB d)) :
    φ '' zariskiClosure X ⊆ zariskiClosure (φ '' X) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (hφ.preimage (zclosed_zcl (φ '' X))).zcl_subset
    (fun y hy => subset_zcl _ ⟨y, hy, rfl⟩) hx

/-! ### Inversion -/

theorem det_ne_zero (g : GB d) : (g : MB d).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem evM_det (A : MB d) : evM A (genM d).det = A.det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_genM]

theorem evM_adj (A : MB d) (i j : Fin d) : evM A ((genM d).adjugate i j) = A.adjugate i j := by
  have := RingHom.map_adjugate (evM A) (genM d)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_genM] at this
  exact congrFun (congrFun this i) j

theorem adj_eq (g : GB d) : (g : MB d).adjugate = (g : MB d).det • ((g⁻¹ : GB d) : MB d) := by
  have h : (g : MB d) * ((g⁻¹ : GB d) : MB d) = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  calc (g : MB d).adjugate = (g : MB d).adjugate * ((g : MB d) * ((g⁻¹ : GB d) : MB d)) := by
        rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]

/-- `det(x)^N f(x⁻¹)` is a polynomial in `x`. -/
theorem exists_inv_pull (f : Poly d) : ∃ (N : ℕ) (f' : Poly d), ∀ x : GB d,
    evalAt x f' = (x : MB d).det ^ N * evalAt x⁻¹ f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, p', hp⟩ := hp
    obtain ⟨M, q', hq⟩ := hq
    refine ⟨N + M, (genM d).det ^ M * p' + (genM d).det ^ N * q', fun x => ?_⟩
    simp only [evalAt_add, evalAt_mul, evalAt_pow, hp, hq]
    rw [evalAt_eq, evM_det]; ring
  | mul_X p ij hp =>
    obtain ⟨N, p', hp⟩ := hp
    refine ⟨N + 1, p' * (genM d).adjugate ij.1 ij.2, fun x => ?_⟩
    simp only [evalAt_mul, evalAt_X, hp]
    rw [evalAt_eq x ((genM d).adjugate _ _), evM_adj, adj_eq]
    simp only [Matrix.smul_apply, smul_eq_mul]; ring

theorem zmap_inv : ZMap (Inv.inv : GB d → GB d) := fun f => by
  obtain ⟨N, f', h⟩ := exists_inv_pull f
  exact ⟨f', fun x => by simp [h, det_ne_zero x]⟩

/-! ### Closure of a subgroup -/

/-- The Zariski closure of a subgroup. -/
def zclG (Γ : Subgroup (GB d)) : Subgroup (GB d) where
  carrier := zariskiClosure (Γ : Set (GB d))
  one_mem' := subset_zcl _ Γ.one_mem
  mul_mem' {x y} hx hy := by
    have h1 : ∀ a ∈ Γ, a * y ∈ zariskiClosure (Γ : Set (GB d)) := fun a ha =>
      zcl_mono (by rintro _ ⟨b, hb, rfl⟩; exact Γ.mul_mem ha hb) ((zmap_mul_left a).image_zcl _ ⟨y, hy, rfl⟩)
    exact ((zmap_mul_right y).preimage (zclosed_zcl _)).zcl_subset (fun a ha => h1 a ha) hx
  inv_mem' {x} hx :=
    zcl_mono (by rintro _ ⟨b, hb, rfl⟩; exact Γ.inv_mem hb) (zmap_inv.image_zcl _ ⟨x, hx, rfl⟩)

theorem coe_zclG (Γ : Subgroup (GB d)) : (zclG Γ : Set (GB d)) = zariskiClosure Γ := rfl
theorem mem_zclG {Γ : Subgroup (GB d)} {x : GB d} : x ∈ zclG Γ ↔ x ∈ zariskiClosure (Γ : Set (GB d)) :=
  Iff.rfl
theorem le_zclG (Γ : Subgroup (GB d)) : Γ ≤ zclG Γ := subset_zcl _
theorem zclosed_zclG (Γ : Subgroup (GB d)) : ZClosed (zclG Γ : Set (GB d)) := zclosed_zcl _

/-! ### Irreducibility -/

theorem zirr_singleton (g : GB d) : ZariskiIrreducible ({g} : Set (GB d)) := by
  refine ⟨⟨g, rfl⟩, fun f h H => ?_⟩
  have := H g rfl
  rw [evalAt_mul, mul_eq_zero] at this
  simpa using this

theorem zirr_zcl_iff {X : Set (GB d)} : ZariskiIrreducible (zariskiClosure X) ↔ ZariskiIrreducible X := by
  have e : ∀ f, (∀ x ∈ zariskiClosure X, evalAt x f = 0) ↔ ∀ x ∈ X, evalAt x f = 0 := fun f => by
    rw [← mem_ideal, ideal_zcl, mem_ideal]
  have n : (zariskiClosure X).Nonempty ↔ X.Nonempty :=
    ⟨fun ⟨x, hx⟩ => by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h; exact zclosed_empty hx,
     fun h => h.mono (subset_zcl X)⟩
  simp only [ZariskiIrreducible, e, n]

theorem ZMap.zirr {φ : GB d → GB d} (hφ : ZMap φ) {X : Set (GB d)} (hX : ZariskiIrreducible X) :
    ZariskiIrreducible (φ '' X) := by
  refine ⟨hX.1.image _, fun f h H => ?_⟩
  obtain ⟨f', hf⟩ := hφ f
  obtain ⟨h', hh⟩ := hφ h
  have := hX.2 f' h' fun x hx => by
    have := H _ ⟨x, hx, rfl⟩
    rw [evalAt_mul, mul_eq_zero] at this ⊢
    rwa [hf, hh]
  simp only [Set.forall_mem_image]
  simpa only [hf, hh] using this

/-- An irreducible set inside a union of two closed sets lies in one of them. -/
theorem zirr_subset_union {X A B : Set (GB d)} (hX : ZariskiIrreducible X) (hA : ZClosed A)
    (hB : ZClosed B) (h : X ⊆ A ∪ B) : X ⊆ A ∨ X ⊆ B := by
  by_contra hn
  rw [not_or, Set.not_subset, Set.not_subset] at hn
  obtain ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩⟩ := hn
  obtain ⟨f, hf, hxf⟩ := exists_sep hA hxA
  obtain ⟨g, hg, hyg⟩ := exists_sep hB hyB
  rcases hX.2 f g (fun z hz => by
    rcases h hz with hz | hz
    · rw [evalAt_mul, hf z hz, zero_mul]
    · rw [evalAt_mul, hg z hz, mul_zero]) with H | H
  · exact hxf (H x hx)
  · exact hyg (H y hy)

theorem zirr_subset_biUnion {ι : Type*} {X : Set (GB d)} (hX : ZariskiIrreducible X) {s : Set ι}
    (hs : s.Finite) {A : ι → Set (GB d)} (hA : ∀ i ∈ s, ZClosed (A i)) (h : X ⊆ ⋃ i ∈ s, A i) :
    ∃ i ∈ s, X ⊆ A i := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hX.1
    simpa using h hx
  | @insert a s _ hs ih =>
    rw [Set.biUnion_insert] at h
    have hA' : ∀ i ∈ s, ZClosed (A i) := fun i hi => hA i (Set.mem_insert_of_mem _ hi)
    rcases zirr_subset_union hX (hA a (Set.mem_insert _ _)) (zclosed_biUnion hs hA') h with H | H
    · exact ⟨a, Set.mem_insert _ _, H⟩
    · obtain ⟨i, hi, H⟩ := ih hA' H
      exact ⟨i, Set.mem_insert_of_mem _ hi, H⟩

theorem ideal_lt {X Y : Set (GB d)} (hX : ZClosed X) (h : X ⊂ Y) : ideal Y < ideal X :=
  lt_of_le_of_ne (ideal_anti h.1) fun e => h.2 (eq_of_ideal_le hX e.ge)

/-- `X` is a finite union of irreducible closed sets. -/
def Decomp (X : Set (GB d)) : Prop :=
  ∃ S : Set (Set (GB d)), S.Finite ∧ (∀ Y ∈ S, ZClosed Y ∧ ZariskiIrreducible Y) ∧ ⋃₀ S = X

theorem decomp_aux (I : Ideal (Poly d)) : ∀ X : Set (GB d), ZClosed X → ideal X = I → Decomp X := by
  induction I using (wellFounded_gt (α := Ideal (Poly d))).induction with
  | _ I ih =>
  intro X hX hI
  subst hI
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Set.finite_empty, by simp, Set.sUnion_empty⟩
  by_cases hirr : ZariskiIrreducible X
  · exact ⟨{X}, Set.finite_singleton _, by simpa using ⟨hX, hirr⟩, Set.sUnion_singleton _⟩
  simp only [ZariskiIrreducible, hne, true_and] at hirr
  push Not at hirr
  obtain ⟨f, g, hfg, hf, hg⟩ := hirr
  have key : ∀ p : Poly d, (∃ x ∈ X, evalAt x p ≠ 0) → ∃ S : Set (Set (GB d)), S.Finite ∧
      (∀ Y ∈ S, ZClosed Y ∧ ZariskiIrreducible Y) ∧ ⋃₀ S = X ∩ {x | evalAt x p = 0} := by
    rintro p ⟨x, hx, hxp⟩
    have hc := hX.inter (zclosed_zero p)
    exact ih _ (ideal_lt hc ⟨Set.inter_subset_left, fun h => hxp (h hx).2⟩) _ hc rfl
  obtain ⟨S, hS, hS1, hS2⟩ := key f hf
  obtain ⟨T, hT, hT1, hT2⟩ := key g hg
  refine ⟨S ∪ T, hS.union hT, fun Y hY => hY.elim (hS1 Y) (hT1 Y), ?_⟩
  rw [Set.sUnion_union, hS2, hT2, ← Set.inter_union_distrib_left, Set.inter_eq_left]
  intro x hx
  have := hfg x hx
  rwa [evalAt_mul, mul_eq_zero] at this

/-- Every closed set is a finite union of irreducible closed sets. -/
theorem exists_decomp {X : Set (GB d)} (hX : ZClosed X) : Decomp X := decomp_aux _ X hX rfl

end

end Shared
