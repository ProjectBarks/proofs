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

public import SuperApproximation.Extraction.Abstract

/-!
# Sections of a finite quotient of a subgroup, and the choice of a seed
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Gl

open Finset
open Shared (sdef NearSec defect_dich' ball)
open Expansion (bsum)
open Classical

noncomputable section

/-! ### Counting -/

section Count
variable {Ω : Type} [Fintype Ω]

/-- The number of points satisfying `P`. -/
def cnt (P : Ω → Prop) : ℕ := #(univ.filter P)

theorem cnt_mono {P P' : Ω → Prop} (h : ∀ x, P x → P' x) : cnt P ≤ cnt P' :=
  card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, h x (mem_filter.1 hx).2⟩

theorem cnt_add_not (P : Ω → Prop) : cnt P + cnt (fun x => ¬ P x) = Fintype.card Ω := by
  unfold cnt
  rw [card_filter_add_card_filter_not, card_univ]

theorem cnt_or_le (P P' : Ω → Prop) : cnt (fun x => P x ∨ P' x) ≤ cnt P + cnt P' := by
  unfold cnt
  refine (card_le_card fun x hx => ?_).trans (card_union_le (univ.filter P) (univ.filter P'))
  simpa using hx

theorem cnt_equiv (e : Ω ≃ Ω) (P : Ω → Prop) : cnt (fun x => P (e x)) = cnt P := by
  unfold cnt
  exact card_equiv e fun x => by simp

theorem cnt_mem (S : Finset Ω) : cnt (· ∈ S) = #S := by
  unfold cnt; congr 1; ext; simp

theorem cnt_eq (P : Ω → Prop) [DecidablePred P] : cnt P = #(univ.filter P) := by
  unfold cnt; congr 1; ext; simp

/-- A quarter of the points. -/
def Quarter (P : Ω → Prop) : Prop := Fintype.card Ω ≤ 4 * cnt P

theorem Quarter.mono {P P' : Ω → Prop} (h : Quarter P) (h' : ∀ x, P x → P' x) : Quarter P' :=
  le_trans h (Nat.mul_le_mul_left _ (cnt_mono h'))

theorem quarter_of_bad {P B : Ω → Prop} (hB : 4 * cnt B ≤ 3 * Fintype.card Ω)
    (h : ∀ x, ¬ B x → P x) : Quarter P := by
  have := cnt_add_not B
  have := cnt_mono h
  unfold Quarter; omega

variable [Nonempty Ω] in
/-- Averaging over weights. -/
theorem exists_avg {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (P : Ω → ι → Prop) (hP : ∀ i ∈ I, Quarter fun x => P x i) :
    ∃ x, (∑ i ∈ I, w i) / 4 ≤ ∑ i ∈ I.filter (P x), w i := by
  obtain ⟨x, hx⟩ := Calculus.exists_weight_ge I w (fun i _ => hw i) P (1 / 4) fun i hi => by
    have := (Nat.cast_le (α := ℝ)).2 (hP i hi)
    rw [cnt_eq] at this
    push_cast at this
    linarith
  exact ⟨x, by linarith⟩

end Count

section Four
variable {Q : Type} [Group Q] [Fintype Q]

/-- The points `x` for which `x` and `x⁻¹ y` lie in `S`. -/
def Both (S : Finset Q) (y x : Q) : Prop := x ∈ S ∧ x⁻¹ * y ∈ S

theorem cnt_not_both {S : Finset Q} (hS : 977 * Fintype.card Q < 1000 * #S) (y : Q) :
    20 * cnt (fun x => ¬ Both S y x) ≤ Fintype.card Q := by
  have h1 := cnt_add_not (· ∈ S)
  rw [cnt_mem] at h1
  let e : Q ≃ Q := (Equiv.inv Q).trans (Equiv.mulRight y)
  have h2 : cnt (fun x : Q => ¬ x⁻¹ * y ∈ S) = cnt (fun x => ¬ x ∈ S) :=
    cnt_equiv e fun x => ¬ x ∈ S
  have h3 := cnt_or_le (fun x => ¬ x ∈ S) fun x : Q => ¬ x⁻¹ * y ∈ S
  have h4 : cnt (fun x => ¬ Both S y x) ≤ cnt fun x : Q => ¬ x ∈ S ∨ ¬ x⁻¹ * y ∈ S :=
    cnt_mono fun x hx => not_and_or.1 hx
  omega

theorem quarter_both {S : Finset Q} (hS : 977 * Fintype.card Q < 1000 * #S) (y y' : Q)
    {P : Q → Prop} (h : ∀ x, Both S y x → Both S y' x → P x) : Quarter P := by
  have h1 := cnt_not_both hS y
  have h2 := cnt_not_both hS y'
  have h3 := cnt_or_le (fun x => ¬ Both S y x) fun x => ¬ Both S y' x
  refine quarter_of_bad (B := fun x => ¬ Both S y x ∨ ¬ Both S y' x) (by omega) fun x hx => ?_
  rw [not_or, not_not, not_not] at hx
  exact h x hx.1 hx.2



end Four

/-! ### Sections -/

/-- A section of the quotient of `G` by `K` with values in `Y`. -/
structure Sec {Γ : Type} [Group Γ] (G K : Subgroup Γ) (Y : Set Γ) where
  Q : Type
  [grp : Group Q]
  [fin : Fintype Q]
  φ : G →* Q
  sec : Q → G
  hs : ∀ x, φ (sec x) = x
  ker : ∀ g : G, φ g = 1 ↔ (g : Γ) ∈ K
  mem : ∀ x, (sec x : Γ) ∈ Y

attribute [instance] Sec.grp Sec.fin

theorem nonempty_sec {Γ : Type} [Group Γ] {G K : Subgroup Γ} [K.Normal] [K.FiniteIndex]
    {Y : Set Γ} (h : ∀ g ∈ G, ∃ y ∈ Y, y ∈ G ∧ y⁻¹ * g ∈ K) : Nonempty (Sec G K Y) := by
  let _ : Fintype (G ⧸ K.subgroupOf G) := Fintype.ofFinite _
  have key : ∀ x : G ⧸ K.subgroupOf G, ∃ y : G, QuotientGroup.mk' _ y = x ∧ (y : Γ) ∈ Y := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨y, hy, hyG, hyK⟩ := h g g.2
    exact ⟨⟨y, hyG⟩, QuotientGroup.eq.2 hyK, hy⟩
  choose sec hs hm using key
  exact ⟨⟨_, QuotientGroup.mk' _, sec, hs, fun g => QuotientGroup.eq_one_iff g, hm⟩⟩

namespace Sec
variable {Γ : Type} [Group Γ] {G K : Subgroup Γ} {Y : Set Γ} (σ : Sec G K Y)

/-- The image of an element. -/
def π (g : Γ) : σ.Q := if h : g ∈ G then σ.φ ⟨g, h⟩ else 1

theorem π_coe (g : G) : σ.π g = σ.φ g := dite_eq_left g.2

theorem surj : Function.Surjective σ.φ := fun x => ⟨σ.sec x, σ.hs x⟩

/-- The randomized section. -/
def two (x : σ.Q) (g : Γ) : Γ := (σ.sec x : Γ) * σ.sec (x⁻¹ * σ.π g)

theorem two_mem (x : σ.Q) (g : Γ) : σ.two x g ∈ G := mul_mem (σ.sec _).2 (σ.sec _).2

theorem two_spec (x : σ.Q) {g : Γ} (hg : g ∈ G) : (σ.two x g)⁻¹ * g ∈ K := by
  have : σ.φ ((σ.sec x * σ.sec (x⁻¹ * σ.φ ⟨g, hg⟩))⁻¹ * ⟨g, hg⟩) = 1 := by simp [σ.hs]
  rw [two, σ.π_coe ⟨g, hg⟩]
  exact (σ.ker _).1 this

/-- The defect of the section. -/
def df (z : σ.Q × σ.Q) : Γ := (σ.sec z.1 : Γ) * σ.sec z.2 * (σ.sec (z.1 * z.2) : Γ)⁻¹

theorem df_mem (z : σ.Q × σ.Q) : σ.df z ∈ G := (sdef σ.sec z).2

theorem df_ker (z : σ.Q × σ.Q) : σ.df z ∈ K :=
  (σ.ker (sdef σ.sec z)).1 (Shared.sdef_mem_ker σ.hs z)

/-- A homomorphism `G / K' → G / N` close to the section. -/
structure Near (K' N : Subgroup Γ) (u : Γ → Γ) (S : Finset σ.Q) : Prop where
  card : 977 * Fintype.card σ.Q < 1000 * #S
  mem : ∀ g ∈ G, u g ∈ G
  mul : ∀ g ∈ G, ∀ h ∈ G, (u g * u h)⁻¹ * u (g * h) ∈ N
  ker : ∀ g ∈ G, g ∈ K' → u g ∈ N
  two : ∀ g ∈ G, ∀ x, Both S (σ.π g) x → (σ.two x g)⁻¹ * u g ∈ N

/-- The dichotomy for almost homomorphisms. -/
theorem dich (K' N : Subgroup Γ) [K'.Normal] [N.Normal] (hNK : N ≤ K') (hK : K ≤ K')
    {r s : ℕ} (hrs : r.Coprime s) (hr : ∀ g ∈ G, g ∈ K' → g ^ r ∈ K)
    (hs' : ∀ g ∈ G, g ∈ K' → g ^ s ∈ N) :
    Fintype.card (σ.Q × σ.Q) ≤ 2000 * cnt (fun z => σ.df z ∉ N) ∨
      ∃ u S, σ.Near K' N u S := by
  rcases defect_dich' σ.surj σ.hs (K'.subgroupOf G) (N.subgroupOf G) (fun g hg => hNK hg)
    (fun g hg => hK ((σ.ker g).1 hg)) hrs
    (fun g hg => by rw [← map_pow]; exact (σ.ker _).2 (hr g g.2 hg))
    (fun g hg => hs' g g.2 hg) with h | ⟨v, S, hv⟩
  · left
    rw [Fintype.card_prod, ← sq, cnt_eq]
    exact h.le
  right
  let u : Γ → Γ := fun g => if h : g ∈ G then (v ⟨g, h⟩ : Γ) else g
  have hu : ∀ g : G, u g = v g := fun g => dite_eq_left g.2
  refine ⟨u, S, hv.card, fun g hg => ?_, fun g hg h hh => ?_, fun g hg hk => ?_,
    fun g hg x hx => ?_⟩
  · rw [hu ⟨g, hg⟩]; exact (v _).2
  · rw [hu ⟨g, hg⟩, hu ⟨h, hh⟩, hu ⟨g * h, mul_mem hg hh⟩]
    exact hv.mul ⟨g, hg⟩ ⟨h, hh⟩
  · rw [hu ⟨g, hg⟩]; exact hv.ker ⟨g, hg⟩ hk
  · rw [σ.π_coe ⟨g, hg⟩] at hx
    rw [hu ⟨g, hg⟩, two, σ.π_coe ⟨g, hg⟩]
    exact hv.adef_mem σ.surj hx.1 hx.2

end Sec

/-! ### Choosing among three cases -/

/-- The heaviest of three parts. -/
theorem three_cases {ι : Type} (w : ι → ℝ) (C : Finset ι) (P₁ P₂ : ι → Prop) :
    (∑ i ∈ C, w i) / 3 ≤ ∑ i ∈ C.filter P₁, w i ∨
      (∑ i ∈ C, w i) / 3 ≤ ∑ i ∈ C.filter (fun i => ¬ P₁ i ∧ P₂ i), w i ∨
      (∑ i ∈ C, w i) / 3 ≤ ∑ i ∈ C.filter (fun i => ¬ P₁ i ∧ ¬ P₂ i), w i := by
  have h1 := sum_filter_add_sum_filter_not C P₁ w
  have h2 := sum_filter_add_sum_filter_not (C.filter fun i => ¬ P₁ i) P₂ w
  rw [filter_filter, filter_filter] at h2
  by_contra h
  push Not at h
  linarith [h.1, h.2.1, h.2.2]

/-- Random subsums. -/
theorem quarter_bsum {Ω V : Type} [Fintype Ω] [AddCommGroup V] (f : Ω → V)
    (W : AddSubgroup V) (h : Fintype.card Ω ≤ 2000 * cnt fun x => f x ∉ W) :
    Quarter fun ω : (Fin 2000 → Ω) × (Fin 2000 → Bool) =>
      bsum (fun j => f (ω.1 j)) ω.2 ∉ W := by
  rw [cnt_eq] at h
  have := Expansion.quarter_le_bsum f W (m := 2000) (by omega) h
  unfold Quarter
  rw [cnt_eq]
  refine (Nat.cast_le (α := ℝ)).1 ?_
  push_cast
  linarith

end

end StrongApprox.Gl
