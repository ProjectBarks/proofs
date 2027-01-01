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

public import OddDegreeKernel.Orbits.Lattice

/-!
# Counting orbits of embeddings through classes of right ideals

Fix finitely many representatives `J` of the classes of right ideals
that agree with `O` up to an admissible scalar, and one admissible scalar `m` lying in all of
them. A family of right ideals stable under left multiplication by a commutative subring, in
distinct classes for that subring, then yields proportionally many orbits of conjugates.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.OR

open Finset

/-- A set of pairwise unrelated elements, large when each element is related to few. -/
theorem exists_separated {X : Type} [Fintype X] (R : X → X → Prop) (hrefl : ∀ x, R x x)
    (hsymm : ∀ x y, R x y → R y x) (M : ℕ)
    (hM : ∀ y (S : Finset X), (∀ x ∈ S, R y x) → S.card ≤ M) :
    ∃ P : Finset X, Fintype.card X ≤ M * P.card ∧ ∀ x ∈ P, ∀ y ∈ P, R x y → x = y := by
  classical
  obtain ⟨P, hP, hmax⟩ := exists_max_image
    ((univ : Finset (Finset X)).filter fun P => ∀ x ∈ P, ∀ y ∈ P, R x y → x = y) card
    ⟨∅, by simp⟩
  have hsep := (mem_filter.1 hP).2
  have hcov : ∀ x, ∃ p ∈ P, R p x := by
    intro x
    by_contra hx
    push Not at hx
    have hxP : x ∉ P := fun h => hx x h (hrefl x)
    have := hmax (insert x P) (mem_filter.2 ⟨mem_univ _, by
      intro a ha b hb hab
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact absurd (hsymm _ _ hab) (hx b hb)
      · exact absurd hab (hx a ha)
      · exact hsep a ha b hb hab⟩)
    rw [card_insert_of_notMem hxP] at this
    omega
  choose f hf hfR using hcov
  refine ⟨P, ?_, hsep⟩
  rw [← card_univ]
  exact card_le_mul_card_image_of_maps_to (f := f) (fun x _ => hf x) M fun p _ =>
    hM p _ fun x hx => (mem_filter.1 hx).2 ▸ hfR x

section Core

variable {D : Type} [Ring D]

/-- `γ` conjugates `g⁻¹ w g` to `h⁻¹ w h`, for a unit `γ` of `O`. -/
def Conj (O : AddSubgroup D) (w : D) (g h : Dˣ) : Prop :=
  ∃ γ : Dˣ, (γ : D) ∈ O ∧ ((γ⁻¹ : Dˣ) : D) ∈ O ∧
    ((h * γ * g⁻¹ : Dˣ) : D) * w = w * ((h * γ * g⁻¹ : Dˣ) : D)

/-- The conjugate `g⁻¹ x g`. -/
def cj (g : Dˣ) (x : D) : D := ((g⁻¹ : Dˣ) : D) * x * g

theorem conj_of_cj {O : AddSubgroup D} {w : D} {g h γ : Dˣ} (h1 : (γ : D) ∈ O)
    (h2 : ((γ⁻¹ : Dˣ) : D) ∈ O) (h3 : (γ : D) * cj g w * ((γ⁻¹ : Dˣ) : D) = cj h w) :
    Conj O w g h := by
  refine ⟨γ, h1, h2, ?_⟩
  have := congrArg (fun z => (h : D) * z * ((γ * g⁻¹ : Dˣ) : D)) h3
  simp only [cj, mul_assoc, Units.mul_inv_cancel_left, Units.val_mul] at this ⊢
  simpa [← mul_assoc] using this

theorem Conj.refl {O : AddSubgroup D} (hO : (1 : D) ∈ O) (w : D) (g : Dˣ) : Conj O w g g :=
  ⟨1, hO, hO, by simp⟩

theorem Conj.symm {O : AddSubgroup D} {w : D} {g h : Dˣ} (H : Conj O w g h) : Conj O w h g := by
  obtain ⟨γ, h1, h2, h3⟩ := H
  refine ⟨γ⁻¹, h2, by simpa using h1, ?_⟩
  have : g * γ⁻¹ * h⁻¹ = (h * γ * g⁻¹)⁻¹ := by simp [mul_assoc]
  rw [this]
  exact (Commute.units_inv_left (u := h * γ * g⁻¹) h3).eq

theorem unit_ne_zero (A : Ord D) (u : Dˣ) : (u : D) ≠ 0 := fun h0 => by
  have h4 : (u : D) * ((u⁻¹ : Dˣ) : D) = 1 := u.mul_inv
  rw [h0, zero_mul] at h4
  have : A.ι (Pi.single ⟨0, A.n_pos⟩ 1) = A.ι 0 := by
    rw [← mul_one (A.ι _), ← h4, mul_zero, map_zero]
  simpa using congrFun (A.ι_injective this) ⟨0, A.n_pos⟩

/-- Fixed representatives of the classes of right ideals containing an admissible scalar `s a`,
and the resulting count of orbits. `E` is the set of elements acting on the left of every `I x`,
and `C` is the centralizer of `w`. -/
theorem exists_repsO {S : Type} [CommMonoid S] (A : Ord D) (s : S → D)
    (hsmul : ∀ a b, s (a * b) = s a * s b) (hsO : ∀ a, s a ∈ A.O)
    (hsc : ∀ a z, s a * z = z * s a)
    (hsfin : ∀ a, (lmul (s a) A.O).relIndex A.O ≠ 0) :
    ∃ (m : S) (M : ℕ), 0 < M ∧ ∀ {X : Type} [Fintype X] (I : X → AddSubgroup D) (w : D)
      (E : Set D) (C : D → Prop),
      (∀ x, RIdeal A.O (I x)) → (∀ x, ∃ a, lmul (s a) A.O ≤ I x) →
      (∀ x, ∀ e ∈ E, lmul e (I x) ≤ I x) → (∀ c, c * w = w * c → C c) →
      (∀ x y c, C c → I x = lmul c (I y) → x = y) →
      ∃ P : Finset Dˣ, Fintype.card X ≤ M * P.card ∧
        (∀ g ∈ P, ∀ e ∈ E, s m * cj g e ∈ A.O) ∧ (∀ g ∈ P, ∀ h ∈ P, Conj A.O w g h → g = h) ∧
        ∀ g ∈ P, ∃ x, ∀ e, cj g e ∈ A.O → lmul (s m * e) (I x) ≤ I x := by
  classical
  obtain ⟨𝒥, h𝒥, hcl⟩ := A.finite_classes
  let Good : AddSubgroup D → Prop := fun I => RIdeal A.O I ∧ ∃ a, lmul (s a) A.O ≤ I
  let rep : AddSubgroup D → AddSubgroup D := fun J =>
    Classical.epsilon fun I => Good I ∧ ∃ g : Dˣ, lmul (g : D) J = I
  have hrep : ∀ J, (∃ I, Good I ∧ ∃ g : Dˣ, lmul (g : D) J = I) →
      Good (rep J) ∧ ∃ g : Dˣ, lmul (g : D) J = rep J := fun J h =>
    Classical.epsilon_spec (p := fun I => Good I ∧ ∃ g : Dˣ, lmul (g : D) J = I) h
  have hshrink : ∀ a b (I : AddSubgroup D), lmul (s a) A.O ≤ I → lmul (s (a * b)) A.O ≤ I :=
    fun a b I h => by
      rw [hsmul, ← lmul_lmul]
      exact (lmul_mono _ (lmul_le.2 fun y hy => A.mul_mem _ (hsO b) y hy)).trans h
  have hcommon : ∀ T : Finset (AddSubgroup D), ∃ m : S, ∀ J ∈ T, Good (rep J) →
      lmul (s m) A.O ≤ rep J := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert J T _ ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases hJ : Good (rep J)
      · obtain ⟨a, ha⟩ := hJ.2
        refine ⟨m * a, fun J' hJ' hg => ?_⟩
        rcases mem_insert.1 hJ' with rfl | hJ'
        · rw [mul_comm]; exact hshrink a m _ ha
        · exact hshrink m a _ (hm J' hJ' hg)
      · refine ⟨m, fun J' hJ' hg => ?_⟩
        rcases mem_insert.1 hJ' with rfl | hJ'
        · exact absurd hg hJ
        · exact hm J' hJ' hg
  obtain ⟨m, hm⟩ := hcommon h𝒥.toFinset
  have hB := finite_between (hsfin m)
  refine ⟨m, hB.toFinset.card + 1, Nat.succ_pos _, ?_⟩
  intro X _ I w E C hI hIa hE hC hdist
  have hpick : ∀ x, ∃ p : AddSubgroup D × Dˣ, lmul (s m) A.O ≤ p.1 ∧ p.1 ≤ A.O ∧
      lmul (p.2 : D) p.1 = I x := by
    intro x
    obtain ⟨J, hJ, g, hg⟩ := hcl (I x) (hI x)
    obtain ⟨hgood, g', hg'⟩ := hrep J ⟨I x, ⟨hI x, hIa x⟩, g, hg⟩
    refine ⟨(rep J, g * g'⁻¹), hm J (h𝒥.mem_toFinset.2 hJ) hgood, hgood.1.le, ?_⟩
    show lmul ((g * g'⁻¹ : Dˣ) : D) (rep J) = I x
    rw [← hg', lmul_lmul, ← Units.val_mul, inv_mul_cancel_right, hg]
  choose p hp1 hp2 hp3 using hpick
  have hM : ∀ y (T : Finset X), (∀ x ∈ T, Conj A.O w (p y).2 (p x).2) →
      T.card ≤ hB.toFinset.card + 1 := by
    intro y T hT
    have hkey : ∀ x ∈ T, ∃ q : AddSubgroup D × Dˣ,
        (lmul (s m) A.O ≤ q.1 ∧ q.1 ≤ A.O) ∧ (q.2 : D) * w = w * q.2 ∧
          I x = lmul (q.2 : D) (lmul ((p y).2 : D) q.1) := by
      intro x hx
      obtain ⟨γ, h1, h2, h3⟩ := hT x hx
      refine ⟨(lmul ((γ⁻¹ : Dˣ) : D) (p x).1, (p x).2 * γ * (p y).2⁻¹), ⟨?_, ?_⟩, h3, ?_⟩
      · intro z hz
        obtain ⟨o, ho, rfl⟩ := mem_lmul.1 hz
        refine mem_lmul.2 ⟨(γ : D) * (s m * o), hp1 x (mem_lmul.2 ⟨_, A.mul_mem _ h1 o ho, ?_⟩),
          Units.inv_mul_cancel_left _ _⟩
        rw [← mul_assoc, hsc, mul_assoc]
      · exact lmul_le.2 fun z hz => A.mul_mem _ h2 z (hp2 x hz)
      · show I x = lmul (((p x).2 * γ * (p y).2⁻¹ : Dˣ) : D)
          (lmul ((p y).2 : D) (lmul ((γ⁻¹ : Dˣ) : D) (p x).1))
        rw [lmul_lmul, lmul_lmul, ← Units.val_mul, ← Units.val_mul, ← hp3 x]
        simp
    choose! q hq1 hq2 hq4 using hkey
    refine (card_le_card_of_injOn (fun x => (q x).1) (fun x hx => ?_) ?_).trans (Nat.le_succ _)
    · exact mem_coe.2 (hB.mem_toFinset.2 (hq1 x hx))
    · intro x hx x' hx' he
      simp only at he
      refine hdist x x' (((q x).2 * (q x').2⁻¹ : Dˣ) : D) (hC _ ?_) ?_
      · exact ((Commute.mul_left (hq2 x hx) (Commute.units_inv_left (hq2 x' hx')))).eq
      · rw [hq4 x hx, hq4 x' hx', he, Units.val_mul, ← lmul_lmul, lmul_inv_lmul]
  obtain ⟨P, hP, hsep⟩ := exists_separated (fun x y => Conj A.O w (p x).2 (p y).2)
    (fun x => Conj.refl A.one_mem w _) (fun x y h => h.symm) _ hM
  refine ⟨P.image fun x => (p x).2, ?_, ?_, ?_, ?_⟩
  · rwa [card_image_of_injOn fun x hx y hy he => hsep x hx y hy (by
      have he : (p x).2 = (p y).2 := he
      show Conj A.O w (p x).2 (p y).2
      rw [he]; exact Conj.refl A.one_mem w _)]
  · intro g hg e he
    obtain ⟨x, -, rfl⟩ := mem_image.1 hg
    have hm1 : s m ∈ (p x).1 := by simpa using hp1 x (mul_mem_lmul (g := s m) A.one_mem)
    have : e * (((p x).2 : D) * s m) ∈ lmul ((p x).2 : D) (p x).1 := by
      rw [hp3 x]; exact hE x e he (mul_mem_lmul (hp3 x ▸ mul_mem_lmul hm1))
    obtain ⟨z, hz, hze⟩ := mem_lmul.1 this
    have : s m * cj (p x).2 e = z := by
      rw [hsc m (cj (p x).2 e), cj, mul_assoc, mul_assoc, ← hze, Units.inv_mul_cancel_left]
    rw [this]; exact hp2 x hz
  · intro g hg h hh hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hg
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hh
    rw [hsep x hx y hy hc]
  · intro g hg
    obtain ⟨x, -, rfl⟩ := mem_image.1 hg
    refine ⟨x, fun e he => ?_⟩
    rw [← hp3 x]
    refine lmul_le.2 fun _ hz0 => ?_
    obtain ⟨z, hz, rfl⟩ := mem_lmul.1 hz0
    refine mem_lmul.2 ⟨s m * (cj (p x).2 e * z),
      hp1 x (mul_mem_lmul (A.mul_mem _ he _ (hp2 x hz))), ?_⟩
    rw [← mul_assoc, ← hsc, mul_assoc, mul_assoc, cj, mul_assoc, mul_assoc,
      Units.mul_inv_cancel_left]

end Core

end CountPart.OR
