/-
Copyright 2026 Brandon Barker.
This file contains material derived from https://github.com/constantterm/gln,
Functoriality/SmallRank/GroupTheory/LarsenPink/DimensionInequality.lean, licensed under the Apache License, Version 2.0.
Modifications: selected declarations were copied into a new namespace, with
new imports and a module header; declarations not needed here were left out.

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
# Dimension theory for subsets of affine space

Dimension is measured through algebraic independence. Copied and adapted from
constantterm/gln, `Functoriality/SmallRank/GroupTheory/LarsenPink/DimensionInequality.lean` (Apache License 2.0).
-/

@[expose] public section

set_option linter.all false
open MvPolynomial

namespace Shared.Dim
section
variable {σ τ K : Type} [Field K]
def DimLt (S : Set (σ → K)) (d : ℕ) : Prop :=
  ∀ f : Fin d → MvPolynomial σ K, ∃ Q : MvPolynomial (Fin d) K, Q ≠ 0 ∧
    ∀ s ∈ S, eval (fun i => eval s (f i)) Q = 0
def Irr (S : Set (σ → K)) : Prop :=
  S.Nonempty ∧ ∀ P Q : MvPolynomial σ K, (∀ s ∈ S, eval s P * eval s Q = 0) →
    (∀ s ∈ S, eval s P = 0) ∨ ∀ s ∈ S, eval s Q = 0
noncomputable def pmap (φ : τ → MvPolynomial σ K) (s : σ → K) : τ → K := fun j => eval s (φ j)
def productSet (X : Set (σ → K)) (Y : Set (τ → K)) : Set (σ ⊕ τ → K) :=
  {w | w ∘ Sum.inl ∈ X ∧ w ∘ Sum.inr ∈ Y}
def inverseGraph (S : Set (σ → K)) (h : MvPolynomial σ K) : Set (Option σ → K) :=
  {w | w ∘ some ∈ S ∧ w none * eval (w ∘ some) h = 1}
end

structure Geo (K : Type) [Field K] : Prop where
  mono : ∀ {σ : Type} {S T : Set (σ → K)} {d e : ℕ}, S ⊆ T → d ≤ e → DimLt T d → DimLt S e
  union : ∀ {σ : Type} {S T : Set (σ → K)} {d : ℕ}, DimLt S d → DimLt T d → DimLt (S ∪ T) d
  zero : ∀ {σ : Type} {S : Set (σ → K)}, DimLt S 0 ↔ S = ∅
  one : ∀ {σ : Type} [Fintype σ] {S : Set (σ → K)}, DimLt S 1 ↔ S.Finite
  univ : ∀ (σ : Type) [Fintype σ], DimLt (Set.univ : Set (σ → K)) (Fintype.card σ + 1) ∧
    Irr (Set.univ : Set (σ → K))
  opn : ∀ {σ : Type} [Fintype σ] (h : MvPolynomial σ K), h ≠ 0 →
    ¬ DimLt {s : σ → K | eval s h ≠ 0} (Fintype.card σ)
  irrOpen : ∀ {σ : Type} {S : Set (σ → K)} (h : MvPolynomial σ K), Irr S → (∃ s ∈ S, eval s h ≠ 0) →
    Irr {s ∈ S | eval s h ≠ 0}
  image : ∀ {σ τ : Type} {S : Set (σ → K)} (φ : τ → MvPolynomial σ K),
    (∀ d, DimLt S d → DimLt (pmap φ '' S) d) ∧ (Irr S → Irr (pmap φ '' S))
  comp : ∀ {σ : Type} [Fintype σ] (S : Set (σ → K)), ∃ (n : ℕ) (T : Fin n → Finset (MvPolynomial σ K)),
    (∀ s ∈ S, ∃ i, ∀ P ∈ T i, eval s P = 0) ∧ ∀ i, Irr {s ∈ S | ∀ P ∈ T i, eval s P = 0}
  cut : ∀ {σ : Type} [Fintype σ] {S : Set (σ → K)} {d : ℕ} (P : MvPolynomial σ K), Irr S →
    DimLt S (d + 1) → (∃ s ∈ S, eval s P ≠ 0) →
    DimLt {y | (∀ R : MvPolynomial σ K, (∀ s ∈ S, eval s R = 0) → eval y R = 0) ∧ eval y P = 0} d
  fib : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] {W : Set (σ → K)} (φ : τ → MvPolynomial σ K)
    {e b : ℕ}, Irr W → DimLt W (e + b + 1) → ¬ DimLt (pmap φ '' W) b →
    ∃ c : MvPolynomial τ K, (∃ w ∈ W, eval (pmap φ w) c ≠ 0) ∧
      ∀ y, eval y c ≠ 0 → DimLt {w ∈ W | pmap φ w = y} (e + 1)
  prod : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] {X : Set (σ → K)} {Y : Set (τ → K)},
    (∀ a b, DimLt X (a + 1) → DimLt Y (b + 1) → DimLt (productSet X Y) (a + b + 1)) ∧
    (Irr X → Irr Y → Irr (productSet X Y))
  inv : ∀ {σ : Type} [Fintype σ] {S : Set (σ → K)} (h : MvPolynomial σ K),
    (∀ d, DimLt S d → DimLt (inverseGraph S h) d) ∧ (Irr S → (∀ s ∈ S, eval s h ≠ 0) → Irr (inverseGraph S h))

def GeometryOverInfiniteFields : Prop := ∀ (K : Type) [Field K] [Infinite K], Geo K

section

set_option linter.all false
open MvPolynomial

namespace Geo'
variable {σ τ K : Type} [Field K]

theorem ev_aeval (s : σ → K) (f : τ → MvPolynomial σ K) (Q : MvPolynomial τ K) :
    eval s (aeval f Q) = eval (fun i => eval s (f i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem ev_pmap (s : σ → K) (f : τ → MvPolynomial σ K) (Q : MvPolynomial τ K) :
    eval (pmap f s) Q = eval s (aeval f Q) := (ev_aeval s f Q).symm

theorem ex_ne [Infinite K] {Q : MvPolynomial σ K} (h : Q ≠ 0) : ∃ x, eval x Q ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (MvPolynomial.funext fun x => by simpa using hc x)

theorem ne_of_ev {Q : MvPolynomial σ K} {x : σ → K} (h : eval x Q ≠ 0) : Q ≠ 0 := by
  rintro rfl; simp at h

theorem rel_sub {ι κ : Type} (S : Set (σ → K)) (f : κ → MvPolynomial σ K) (e : ι → κ)
    (he : Function.Injective e)
    (h : ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ ∀ s ∈ S, eval (fun i => eval s (f (e i))) Q = 0) :
    ∃ Q : MvPolynomial κ K, Q ≠ 0 ∧ ∀ s ∈ S, eval (fun i => eval s (f i)) Q = 0 := by
  obtain ⟨Q, hQ, h⟩ := h
  refine ⟨rename e Q, fun h0 => hQ (rename_injective e he (by simpa using h0)), fun s hs => ?_⟩
  rw [eval_rename]; exact h s hs

theorem DimLt_card {ι : Type} [Fintype ι] {S : Set (σ → K)} {d : ℕ} (h : DimLt S d)
    (hd : d ≤ Fintype.card ι) (f : ι → MvPolynomial σ K) :
    ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ ∀ s ∈ S, eval (fun i => eval s (f i)) Q = 0 := by
  obtain ⟨e⟩ : Nonempty (Fin d ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hd)
  exact rel_sub S f e e.injective (h _)

theorem mono {S T : Set (σ → K)} {d e : ℕ} (hST : S ⊆ T) (hde : d ≤ e) (h : DimLt T d) :
    DimLt S e := fun f => by
  obtain ⟨Q, hQ, h⟩ := DimLt_card h (ι := Fin e) (by simpa using hde) f
  exact ⟨Q, hQ, fun s hs => h s (hST hs)⟩

theorem union {S T : Set (σ → K)} {d : ℕ} (h1 : DimLt S d) (h2 : DimLt T d) :
    DimLt (S ∪ T) d := fun f => by
  obtain ⟨Q, hQ, h⟩ := h1 f
  obtain ⟨Q', hQ', h'⟩ := h2 f
  refine ⟨Q * Q', mul_ne_zero hQ hQ', ?_⟩
  rintro s (hs | hs)
  · simp [h s hs]
  · simp [h' s hs]

theorem empty (d : ℕ) : DimLt (∅ : Set (σ → K)) d := fun _ => ⟨1, one_ne_zero, by simp⟩

theorem zero {S : Set (σ → K)} : DimLt S 0 ↔ S = ∅ := by
  refine ⟨fun h => ?_, by rintro rfl; exact empty 0⟩
  obtain ⟨Q, hQ, h⟩ := h Fin.elim0
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  have := h s hs
  rw [eq_C_of_isEmpty Q] at this hQ
  simp at this hQ
  exact hQ this

theorem one [Fintype σ] {S : Set (σ → K)} : DimLt S 1 ↔ S.Finite := by
  classical
  constructor
  · intro h
    have : ∀ i : σ, ∃ t : Set K, t.Finite ∧ ∀ s ∈ S, s i ∈ t := by
      intro i
      obtain ⟨Q, hQ, h⟩ := h fun _ => X i
      refine ⟨{a | eval (fun _ => a) Q = 0}, ?_, fun s hs => by simpa using h s hs⟩
      by_contra hinf
      refine hQ (funext_set (fun _ => {a | eval (fun _ => a) Q = 0}) (fun _ => hinf) fun x hx => ?_)
      have h1 := hx 0 trivial
      have : x = fun _ => x 0 := by ext j; rw [Subsingleton.elim j 0]
      rw [this]; simpa using h1
    choose t ht h using this
    exact (Set.Finite.pi' ht).subset fun s hs i => h i s hs
  · intro h f
    refine ⟨∏ s ∈ h.toFinset, (X 0 - C (eval s (f 0))), ?_, fun s hs => ?_⟩
    · refine Finset.prod_ne_zero_iff.2 fun s _ => ?_
      refine ne_of_ev (x := fun _ => eval s (f 0) + 1) (by simp)
    · rw [map_prod]
      exact Finset.prod_eq_zero (i := s) (by simpa using hs) (by simp)

theorem irr_univ [Infinite K] : Irr (Set.univ : Set (σ → K)) := by
  refine ⟨Set.univ_nonempty, fun P Q h => ?_⟩
  have : P * Q = 0 := MvPolynomial.funext fun x => by simpa using h x trivial
  rcases mul_eq_zero.1 this with rfl | rfl <;> simp

theorem dim_univ [Fintype σ] : DimLt (Set.univ : Set (σ → K)) (Fintype.card σ + 1) := fun f => by
  have : ¬ AlgebraicIndependent K f := fun h => by
    have := h.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at this
    simp at this
  rw [algebraicIndependent_iff] at this
  push Not at this
  obtain ⟨Q, h, hQ⟩ := this
  exact ⟨Q, hQ, fun s _ => by rw [← ev_aeval, h, map_zero]⟩

theorem opn [Infinite K] [Fintype σ] (h : MvPolynomial σ K) (h0 : h ≠ 0) :
    ¬ DimLt {s : σ → K | eval s h ≠ 0} (Fintype.card σ) := fun H => by
  obtain ⟨Q, hQ, H⟩ := DimLt_card H le_rfl X
  obtain ⟨x, hx⟩ := ex_ne (mul_ne_zero hQ h0)
  rw [map_mul] at hx
  exact left_ne_zero_of_mul hx (by simpa using H x (right_ne_zero_of_mul hx))

theorem irr_ex {S : Set (σ → K)} (hS : Irr S) {P Q : MvPolynomial σ K}
    (hP : ∃ s ∈ S, eval s P ≠ 0) (hQ : ∃ s ∈ S, eval s Q ≠ 0) :
    ∃ s ∈ S, eval s P ≠ 0 ∧ eval s Q ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨p, hp, hP⟩ := hP
  obtain ⟨q, hq, hQ⟩ := hQ
  rcases hS.2 P Q (fun s hs => by
    by_cases h : eval s P = 0
    · simp [h]
    · simp [hc s hs h]) with h | h
  · exact hP (h p hp)
  · exact hQ (h q hq)

theorem irr_of {S : Set (σ → K)} (h0 : S.Nonempty) (h : ∀ P Q : MvPolynomial σ K,
    (∃ s ∈ S, eval s P ≠ 0) → (∃ s ∈ S, eval s Q ≠ 0) → ∃ s ∈ S, eval s P ≠ 0 ∧ eval s Q ≠ 0) :
    Irr S := by
  refine ⟨h0, fun P Q H => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨s, hs, h1, h2⟩ := h P Q hc.1 hc.2
  exact mul_ne_zero h1 h2 (H s hs)

theorem irrOpen {S : Set (σ → K)} (h : MvPolynomial σ K) (hS : Irr S)
    (h0 : ∃ s ∈ S, eval s h ≠ 0) : Irr {s ∈ S | eval s h ≠ 0} := by
  refine irr_of h0 fun P Q ⟨p, hp, hP⟩ ⟨q, hq, hQ⟩ => ?_
  obtain ⟨s, hs, h1, h2⟩ := irr_ex hS (P := P * h) (Q := Q)
    ⟨p, hp.1, by simpa using ⟨hP, hp.2⟩⟩ ⟨q, hq.1, hQ⟩
  rw [map_mul] at h1
  exact ⟨s, ⟨hs, right_ne_zero_of_mul h1⟩, left_ne_zero_of_mul h1, h2⟩

theorem image_dim {S : Set (σ → K)} (φ : τ → MvPolynomial σ K) {d : ℕ} (h : DimLt S d) :
    DimLt (pmap φ '' S) d := fun f => by
  obtain ⟨Q, hQ, h⟩ := h fun i => aeval φ (f i)
  refine ⟨Q, hQ, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  simpa only [ev_pmap] using h s hs

theorem image_irr {S : Set (σ → K)} (φ : τ → MvPolynomial σ K) (h : Irr S) :
    Irr (pmap φ '' S) := by
  refine ⟨h.1.image _, fun P Q H => ?_⟩
  simp only [Set.forall_mem_image, ev_pmap] at H ⊢
  exact h.2 _ _ H

theorem irr_prod_list {ι : Type} (t : Finset ι) {S : Set (σ → K)} (hS : Irr S)
    (P : ι → MvPolynomial σ K) (h : ∀ i ∈ t, ∃ s ∈ S, eval s (P i) ≠ 0) :
    ∃ s ∈ S, eval s (∏ i ∈ t, P i) ≠ 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => obtain ⟨s, hs⟩ := hS.1; exact ⟨s, hs, by simp⟩
  | insert a t ha ih =>
    obtain ⟨s, hs, h1, h2⟩ := irr_ex hS (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
    exact ⟨s, hs, by rw [Finset.prod_insert ha, map_mul]; exact mul_ne_zero h1 h2⟩

end Geo'
end
section

set_option linter.all false
open MvPolynomial

namespace Geo'
variable {σ τ K : Type} [Field K]

def VanishingIdealOfSet (S : Set (σ → K)) : Ideal (MvPolynomial σ K) where
  carrier := {p | ∀ s ∈ S, eval s p = 0}
  zero_mem' _ _ := map_zero _
  add_mem' ha hb s hs := by rw [map_add, ha s hs, hb s hs, add_zero]
  smul_mem' c x hx s hs := by rw [smul_eq_mul, map_mul, hx s hs, mul_zero]

theorem mem_vanishingIdealOfSet {S : Set (σ → K)} {p : MvPolynomial σ K} : p ∈ VanishingIdealOfSet S ↔ ∀ s ∈ S, eval s p = 0 :=
  Iff.rfl

theorem comp' [Fintype σ] (S : Set (σ → K)) : ∃ 𝒯 : Finset (Finset (MvPolynomial σ K)),
    (∀ s ∈ S, ∃ T ∈ 𝒯, ∀ P ∈ T, eval s P = 0) ∧
      ∀ T ∈ 𝒯, Irr {s ∈ S | ∀ P ∈ T, eval s P = 0} := by
  classical
  induction hI : VanishingIdealOfSet S using WellFoundedGT.induction generalizing S with
  | ind I ih =>
  subst hI
  by_cases hS : Irr S
  · exact ⟨{∅}, by simp, by simpa using hS⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp⟩
  have key : ∀ P : MvPolynomial σ K, (∃ s ∈ S, eval s P ≠ 0) →
      ∃ 𝒯 : Finset (Finset (MvPolynomial σ K)),
      (∀ s ∈ S, eval s P = 0 → ∃ T ∈ 𝒯, ∀ P ∈ T, eval s P = 0) ∧
      ∀ T ∈ 𝒯, Irr {s ∈ S | ∀ P ∈ T, eval s P = 0} := by
    rintro P ⟨p, hp, hP⟩
    obtain ⟨𝒯, h1, h2⟩ := ih (VanishingIdealOfSet {s ∈ S | eval s P = 0}) (by
      refine lt_of_le_of_ne (fun q hq s hs => hq s hs.1) fun h => hP ?_
      have : P ∈ VanishingIdealOfSet {s ∈ S | eval s P = 0} := fun s hs => hs.2
      rw [← h] at this
      exact this p hp) _ rfl
    refine ⟨𝒯.image (insert P), fun s hs h0 => ?_, ?_⟩
    · obtain ⟨T, hT, h⟩ := h1 s ⟨hs, h0⟩
      exact ⟨insert P T, Finset.mem_image_of_mem _ hT, by simpa using ⟨h0, h⟩⟩
    · intro T' hT'
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hT'
      have := h2 T hT
      simpa [and_assoc] using this
  unfold Irr at hS
  push Not at hS
  obtain ⟨P, Q, h, hP, hQ⟩ := hS hne
  obtain ⟨A, a1, a2⟩ := key P hP
  obtain ⟨B, b1, b2⟩ := key Q hQ
  refine ⟨A ∪ B, fun s hs => ?_, fun T hT => ?_⟩
  · rcases mul_eq_zero.1 (h s hs) with h | h
    · obtain ⟨T, hT, h⟩ := a1 s hs h
      exact ⟨T, by simp [hT], h⟩
    · obtain ⟨T, hT, h⟩ := b1 s hs h
      exact ⟨T, by simp [hT], h⟩
  · rcases Finset.mem_union.1 hT with h | h
    exacts [a2 T h, b2 T h]

theorem comp [Fintype σ] (S : Set (σ → K)) : ∃ (n : ℕ) (T : Fin n → Finset (MvPolynomial σ K)),
    (∀ s ∈ S, ∃ i, ∀ P ∈ T i, eval s P = 0) ∧ ∀ i, Irr {s ∈ S | ∀ P ∈ T i, eval s P = 0} := by
  obtain ⟨𝒯, h1, h2⟩ := comp' S
  refine ⟨𝒯.card, fun i => (𝒯.equivFin.symm i).1, fun s hs => ?_, fun i => h2 _ (Subtype.prop _)⟩
  obtain ⟨T, hT, h⟩ := h1 s hs
  exact ⟨𝒯.equivFin ⟨T, hT⟩, by simpa using h⟩

theorem dim_of_irr [Fintype σ] {S : Set (σ → K)} {d : ℕ}
    (h : ∀ T ⊆ S, Irr T → DimLt T d) : DimLt S d := fun f => by
  obtain ⟨n, T, h1, h2⟩ := comp S
  choose Q hQ H using fun i => h _ (Set.sep_subset _ _) (h2 i) f
  refine ⟨∏ i, Q i, Finset.prod_ne_zero_iff.2 fun i _ => hQ i, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := h1 s hs
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (H i s ⟨hs, hi⟩)

theorem cut {S : Set (σ → K)} {d : ℕ} (P : MvPolynomial σ K) (hS : Irr S)
    (hd : DimLt S (d + 1)) (hP : ∃ s ∈ S, eval s P ≠ 0) :
    DimLt {y | (∀ R : MvPolynomial σ K, (∀ s ∈ S, eval s R = 0) → eval y R = 0) ∧ eval y P = 0}
      d := fun f => by
  obtain ⟨Q, hQ, h⟩ := hd (Fin.cons P f)
  have e : ∀ s : σ → K, (fun i => eval s ((Fin.cons P f : Fin (d + 1) → _) i)) =
      Fin.cons (eval s P) fun i => eval s (f i) := fun s => by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hq : finSuccEquiv K d Q ≠ 0 := by simpa using hQ
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hq 0
  generalize Polynomial.rootMultiplicity 0 (finSuccEquiv K d Q) = k at hq
  simp only [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq hnd
  refine ⟨q.coeff 0, hnd, fun y hy => ?_⟩
  set R := aeval (Fin.cons P f : Fin (d + 1) → _) ((finSuccEquiv K d).symm q) with hR
  have eR : ∀ s, eval s R = Polynomial.eval (eval s P)
      (q.map (eval fun i => eval s (f i))) := fun s => by
    rw [hR, ev_aeval, e, eval_eq_eval_mv_eval']; simp
  have h2 : ∀ s ∈ S, eval s R = 0 := by
    rcases hS.2 (P ^ k) R (fun s hs => by
      have := h s hs
      rw [e, eval_eq_eval_mv_eval', hq] at this
      rw [eR]; simpa using this) with h | h
    · obtain ⟨s, hs, h0⟩ := hP
      exact absurd (h s hs) (by simp [h0])
    · exact h
  have := hy.1 R h2
  rw [eR, hy.2, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at this
  exact this

theorem abs_dep {A ι : Type} [CommRing A] [IsDomain A] [Algebra K A] (g : ι → A)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range g)) A) {d : ℕ} (f : Fin d → A)
    (hf : AlgebraicIndependent K f) :
    ∃ e : Fin d → ι, Function.Injective e ∧ AlgebraicIndependent K (g ∘ e) := by
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range g)
  have h := hf.cardinalMk_le_trdeg
  rw [← hb.cardinalMk_eq_trdeg] at h
  obtain ⟨u⟩ := (Cardinal.le_def _ _).1 h
  choose e he using fun i => ht (u i).2
  have e1 : g ∘ e = ((↑) : t → A) ∘ u := funext he
  have hi : AlgebraicIndependent K (g ∘ e) := e1 ▸ hb.1.comp u u.injective
  exact ⟨e, hi.injective.of_comp, hi⟩

theorem isPrime_VI_of_irr {S : Set (σ → K)} (hS : Irr S) : (VanishingIdealOfSet S).IsPrime := by
  refine ⟨fun h => ?_, fun {P Q} h => hS.2 P Q fun s hs => by simpa using h s hs⟩
  obtain ⟨s, hs⟩ := hS.1
  have : (1 : MvPolynomial σ K) ∈ VanishingIdealOfSet S := by simp [h]
  simpa using this s hs

theorem indep_iff {ι : Type} (S : Set (σ → K)) (f : ι → MvPolynomial σ K) :
    (∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ ∀ s ∈ S, eval (fun i => eval s (f i)) Q = 0) ↔
      ¬ AlgebraicIndependent K (fun i => Ideal.Quotient.mkₐ K (VanishingIdealOfSet S) (f i)) := by
  rw [algebraicIndependent_iff]
  push Not
  refine exists_congr fun Q => ?_
  rw [and_comm, ← comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdealOfSet]
  simp only [ev_aeval]

theorem coord' [Fintype σ] {ι : Type} (J : ι → σ) {S : Set (σ → K)} {d : ℕ}
    (hJ : ∀ i, i ∈ Set.range J ∨ ∃ h : MvPolynomial ι K, ∀ s ∈ S, eval (s ∘ J) h * s i = 1)
    (h : ∀ e : Fin d → ι, Function.Injective e → ∃ Q : MvPolynomial (Fin d) K, Q ≠ 0 ∧
      ∀ s ∈ S, eval (fun i => s (J (e i))) Q = 0) : DimLt S d := by
  refine dim_of_irr fun T hT hI f => ?_
  rw [indep_iff]
  intro hf
  have := isPrime_VI_of_irr hI
  set π := Ideal.Quotient.mkₐ K (VanishingIdealOfSet T)
  set g : ι → _ := fun i => π (X (J i))
  set B := Algebra.adjoin K (Set.range g)
  have hB : ∀ x ∈ B, IsAlgebraic B x := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : B)
  have halg : Algebra.IsAlgebraic B (MvPolynomial σ K ⧸ VanishingIdealOfSet T) := ⟨fun a => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (VanishingIdealOfSet T) a
    induction p using MvPolynomial.induction_on with
    | C a => exact hB _ (by rw [← algebraMap_eq, AlgHom.commutes]; exact B.algebraMap_mem a)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases hJ i with ⟨j, rfl⟩ | ⟨h, hh⟩
      · exact hB _ (Algebra.subset_adjoin ⟨j, rfl⟩)
      · have e : π (rename J h) * π (X i) = 1 := by
          rw [← map_mul, ← map_one π, ← sub_eq_zero, ← map_sub, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem]
          intro s hs
          simp [eval_rename, hh s (hT hs)]
        refine IsAlgebraic.of_mul (y := π (rename J h))
          (mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul_eq_one e)) (hB _ ?_) ?_
        · have : π (rename J h) = aeval g h := by
            rw [rename_eq_aeval, comp_aeval_apply]; rfl
          rw [this]
          exact (Algebra.adjoin_range_eq_range_aeval K g).ge ⟨h, rfl⟩
        · rw [e]; exact isAlgebraic_one⟩
  obtain ⟨e, he, hi⟩ := abs_dep g halg _ hf
  refine (indep_iff T fun i => X (J (e i))).1 ?_ hi
  obtain ⟨Q, hQ, H⟩ := h e he
  exact ⟨Q, hQ, fun s hs => by simpa using H s (hT hs)⟩

theorem coord [Fintype σ] {S : Set (σ → K)} {d : ℕ}
    (h : ∀ e : Fin d → σ, Function.Injective e → ∃ Q : MvPolynomial (Fin d) K, Q ≠ 0 ∧
      ∀ s ∈ S, eval (fun i => s (e i)) Q = 0) : DimLt S d :=
  coord' id (fun i => Or.inl ⟨i, rfl⟩) h

end Geo'
end
section

set_option linter.all false
open MvPolynomial

namespace Geo'
variable {σ τ K : Type} [Field K]

theorem prod_dim [Fintype σ] [Fintype τ] {X' : Set (σ → K)} {Y : Set (τ → K)} (a b : ℕ)
    (hX : DimLt X' (a + 1)) (hY : DimLt Y (b + 1)) : DimLt (productSet X' Y) (a + b + 1) := by
  classical
  refine coord fun e _ => ?_
  have hc := Fintype.card_subtype_compl (fun i => (e i).isLeft = true)
  have hc' := Fintype.card_subtype_le (fun i => (e i).isLeft = true)
  simp only [Fintype.card_fin] at hc hc'
  by_cases h : a + 1 ≤ Fintype.card {i // (e i).isLeft = true}
  · obtain ⟨Q, hQ, H⟩ := DimLt_card hX h fun i => X ((e i.1).getLeft i.2)
    have := rel_sub (productSet X' Y) (fun i => X (e i)) (Subtype.val : {i // (e i).isLeft = true} → _)
      Subtype.val_injective ⟨Q, hQ, fun s hs => by simpa using H _ hs.1⟩
    simpa using this
  · have hr : ∀ i : {i // ¬ (e i).isLeft = true}, (e i).isRight = true := fun i => by
      simpa using i.2
    obtain ⟨Q, hQ, H⟩ := DimLt_card (ι := {i // ¬ (e i).isLeft = true}) hY (by omega)
      fun i => X ((e i.1).getRight (hr i))
    have := rel_sub (productSet X' Y) (fun i => X (e i)) (Subtype.val : {i // ¬ (e i).isLeft = true} → _)
      Subtype.val_injective ⟨Q, hQ, fun s hs => by simpa using H _ hs.2⟩
    simpa using this

theorem ev_left (P : MvPolynomial (σ ⊕ τ) K) (x : σ → K) (y : τ → K) :
    eval x (aeval (Sum.elim X fun j => C (y j)) P) = eval (Sum.elim x y) P := by
  rw [ev_aeval]; congr 2; ext (i | i) <;> simp

theorem ev_right (P : MvPolynomial (σ ⊕ τ) K) (x : σ → K) (y : τ → K) :
    eval y (aeval (Sum.elim (fun j => C (x j)) X) P) = eval (Sum.elim x y) P := by
  rw [ev_aeval]; congr 2; ext (i | i) <;> simp

theorem prod_irr {X' : Set (σ → K)} {Y : Set (τ → K)} (hX : Irr X') (hY : Irr Y) :
    Irr (productSet X' Y) := by
  obtain ⟨x, hx⟩ := hX.1
  obtain ⟨y, hy⟩ := hY.1
  refine irr_of ⟨Sum.elim x y, by simpa [productSet] using ⟨hx, hy⟩⟩ ?_
  rintro P Q ⟨p, hp, hP⟩ ⟨q, hq, hQ⟩
  obtain ⟨x, hx, h1, h2⟩ := irr_ex hX
    (P := aeval (Sum.elim X fun j => C ((p ∘ Sum.inr) j)) P)
    (Q := aeval (Sum.elim X fun j => C ((q ∘ Sum.inr) j)) Q)
    ⟨_, hp.1, by rwa [ev_left, Sum.elim_comp_inl_inr]⟩
    ⟨_, hq.1, by rwa [ev_left, Sum.elim_comp_inl_inr]⟩
  rw [ev_left, ← ev_right] at h1 h2
  obtain ⟨y, hy, h1, h2⟩ := irr_ex hY ⟨_, hp.2, h1⟩ ⟨_, hq.2, h2⟩
  rw [ev_right] at h1 h2
  exact ⟨_, by simpa [productSet] using ⟨hx, hy⟩, h1, h2⟩

theorem inv_dim [Fintype σ] {S : Set (σ → K)} (h : MvPolynomial σ K) {d : ℕ} (hS : DimLt S d) :
    DimLt (inverseGraph S h) d := by
  refine coord' some ?_ fun e _ => ?_
  · rintro (_ | i)
    · exact Or.inr ⟨h, fun s hs => by rw [mul_comm]; exact hs.2⟩
    · exact Or.inl ⟨i, rfl⟩
  · obtain ⟨Q, hQ, H⟩ := hS fun i => X (e i)
    exact ⟨Q, hQ, fun s hs => by simpa using H _ hs.1⟩

theorem clear_den (h : MvPolynomial σ K) (P : MvPolynomial (Option σ) K) :
    ∃ (N : ℕ) (P' : MvPolynomial σ K), ∀ w : Option σ → K, w none * eval (w ∘ some) h = 1 →
      eval w P * eval (w ∘ some) h ^ N = eval (w ∘ some) P' := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨N, p', hp⟩ := hp
    obtain ⟨M, q', hq⟩ := hq
    refine ⟨N + M, p' * h ^ M + q' * h ^ N, fun w hw => ?_⟩
    simp only [map_add, map_mul, map_pow, ← hp w hw, ← hq w hw]
    ring
  | mul_X p i hp =>
    obtain ⟨N, p', hp⟩ := hp
    rcases i with _ | i
    · refine ⟨N + 1, p', fun w hw => ?_⟩
      simp only [map_mul, eval_X, ← hp w hw]
      linear_combination (eval w p * eval (w ∘ some) h ^ N) * hw
    · refine ⟨N, p' * X i, fun w hw => ?_⟩
      simp only [map_mul, eval_X, ← hp w hw, Function.comp]
      ring

theorem inv_irr {S : Set (σ → K)} (h : MvPolynomial σ K) (hS : Irr S)
    (h0 : ∀ s ∈ S, eval s h ≠ 0) : Irr (inverseGraph S h) := by
  have lift : ∀ s ∈ S, ∃ w ∈ inverseGraph S h, w ∘ some = s := fun s hs =>
    ⟨fun o => o.elim (eval s h)⁻¹ s, ⟨hs, inv_mul_cancel₀ (h0 s hs)⟩, rfl⟩
  obtain ⟨s, hs⟩ := hS.1
  obtain ⟨w, hw, -⟩ := lift s hs
  refine irr_of ⟨w, hw⟩ ?_
  rintro P Q ⟨p, hp, hP⟩ ⟨q, hq, hQ⟩
  obtain ⟨N, P', eP⟩ := clear_den h P
  obtain ⟨M, Q', eQ⟩ := clear_den h Q
  obtain ⟨s, hs, h1, h2⟩ := irr_ex hS (P := P') (Q := Q')
    ⟨_, hp.1, by rw [← eP p hp.2]; exact mul_ne_zero hP (pow_ne_zero _ (h0 _ hp.1))⟩
    ⟨_, hq.1, by rw [← eQ q hq.2]; exact mul_ne_zero hQ (pow_ne_zero _ (h0 _ hq.1))⟩
  obtain ⟨w, hw, rfl⟩ := lift s hs
  rw [← eP w hw.2] at h1
  rw [← eQ w hw.2] at h2
  exact ⟨w, hw, left_ne_zero_of_mul h1, left_ne_zero_of_mul h2⟩

theorem fib [Infinite K] [Fintype σ] {W : Set (σ → K)} (φ : τ → MvPolynomial σ K)
    {e b : ℕ} (hW : Irr W) (hd : DimLt W (e + b + 1)) (hb : ¬ DimLt (pmap φ '' W) b) :
    ∃ c : MvPolynomial τ K, (∃ w ∈ W, eval (pmap φ w) c ≠ 0) ∧
      ∀ y, eval y c ≠ 0 → DimLt {w ∈ W | pmap φ w = y} (e + 1) := by
  classical
  unfold DimLt at hb
  push Not at hb
  obtain ⟨β, hβ⟩ := hb
  have key : ∀ I : Fin (e + 1) → σ, ∃ c : MvPolynomial τ K, (∃ y ∈ pmap φ '' W, eval y c ≠ 0) ∧
      ∀ y, eval y c ≠ 0 → ∃ Q : MvPolynomial (Fin (e + 1)) K, Q ≠ 0 ∧
        ∀ s ∈ {w ∈ W | pmap φ w = y}, eval (fun i => s (I i)) Q = 0 := fun I => by
    obtain ⟨Q, hQ, H⟩ := DimLt_card (ι := Fin (e + 1) ⊕ Fin b) hd (by simp)
      (Sum.elim (fun i => X (I i)) fun j => aeval φ (β j))
    obtain ⟨x, hx⟩ := ex_ne hQ
    rw [← Sum.elim_comp_inl_inr x, ← ev_right] at hx
    refine ⟨aeval β (aeval (Sum.elim (fun j => C ((x ∘ Sum.inl) j)) X) Q), ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, h⟩ := hβ _ (ne_of_ev hx)
      exact ⟨y, hy, by rwa [ev_aeval]⟩
    · rw [ev_aeval, ev_right, ← ev_left] at hy
      refine ⟨_, ne_of_ev hy, ?_⟩
      rintro s ⟨hs, rfl⟩
      rw [ev_left, ← H s hs]
      congr 2
      ext (i | i) <;> simp [ev_pmap]
  choose c h1 h2 using key
  obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := irr_prod_list Finset.univ (image_irr φ hW) c fun I _ => h1 I
  refine ⟨_, ⟨w, hw, h⟩, fun y hy => coord fun I _ => h2 I y ?_⟩
  rw [map_prod] at hy
  exact Finset.prod_ne_zero_iff.1 hy I (Finset.mem_univ _)

end Geo'

section
open Geo'

theorem geoT : GeometryOverInfiniteFields := fun _ _ _ =>
  { mono := mono
    union := union
    zero := zero
    one := one
    univ := fun _ _ => ⟨dim_univ, irr_univ⟩
    opn := opn
    irrOpen := irrOpen
    image := fun φ => ⟨fun _ => image_dim φ, image_irr φ⟩
    comp := comp
    cut := fun P => cut P
    fib := fun φ => fib φ
    prod := ⟨prod_dim, prod_irr⟩
    inv := fun h => ⟨fun _ => inv_dim h, inv_irr h⟩ }

end
end

section
namespace Geo'
variable {σ τ K : Type} [Field K]
theorem lin_pmap [Fintype σ] (L : (σ → K) →ₗ[K] (τ → K)) :
    ∃ φ : τ → MvPolynomial σ K, pmap φ = L := by
  classical
  refine ⟨fun j => ∑ i, X i * C (L (fun k => if i = k then 1 else 0) j), ?_⟩
  ext s j
  rw [L.pi_apply_eq_sum_univ s]
  simp [pmap]
end Geo'
end

end Shared.Dim
