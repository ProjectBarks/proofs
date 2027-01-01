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

public import Mathlib

/-!
# Short coset representatives, Schreier generators and the core estimate of Lemma 13

Everything here is phrased for a function `u : G → E` whose norms and distances are invariant
under left multiplication by `H`. An `H`-equivariant function for an isometric action is the
intended case.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Gap

variable {G : Type*} [Group G]

/-- `g` is a product of at most `k` elements of `S` and their inverses. -/
inductive Word (S : Set G) : ℕ → G → Prop
  | one (k : ℕ) : Word S k 1
  | mul {k : ℕ} {g s : G} : Word S k g → s ∈ S → Word S (k + 1) (g * s)
  | mul_inv {k : ℕ} {g s : G} : Word S k g → s ∈ S → Word S (k + 1) (g * s⁻¹)

theorem Word.succ {S : Set G} {k : ℕ} {g : G} (h : Word S k g) : Word S (k + 1) g := by
  induction h with
  | one k => exact Word.one _
  | mul _ hs ih => exact ih.mul hs
  | mul_inv _ hs ih => exact ih.mul_inv hs

/-- The right coset `H g`, encoded as the left coset `g⁻¹ H`. -/
def rcoset (H : Subgroup G) (g : G) : G ⧸ H := ((g⁻¹ : G) : G ⧸ H)

theorem rcoset_eq {H : Subgroup G} {a b : G} : rcoset H a = rcoset H b ↔ a * b⁻¹ ∈ H := by
  unfold rcoset
  rw [QuotientGroup.eq, inv_inv]

/-- Right cosets met by words of length at most `k`. -/
def ball (H : Subgroup G) (S : Set G) (k : ℕ) : Set (G ⧸ H) :=
  {q | ∃ w, Word S k w ∧ rcoset H w = q}

theorem ball_subset_succ (H : Subgroup G) (S : Set G) (k : ℕ) : ball H S k ⊆ ball H S (k + 1) :=
  fun _ ⟨w, hw, e⟩ => ⟨w, hw.succ, e⟩

/-- A ball that stops growing contains every coset. -/
theorem mem_ball_of_stable {H : Subgroup G} {S : Set G} (hS : Subgroup.closure S = ⊤) {k : ℕ}
    (hst : ball H S (k + 1) ⊆ ball H S k) (g : G) : rcoset H g ∈ ball H S k := by
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨1, Word.one k, rfl⟩
  | mul_right x _ y hy ih =>
    obtain ⟨w, hw, e⟩ := ih
    refine hst ⟨w * y, hw.mul hy, ?_⟩
    rw [rcoset_eq] at e ⊢
    have : w * y * (x * y)⁻¹ = w * x⁻¹ := by group
    rwa [this]
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨w, hw, e⟩ := ih
    refine hst ⟨w * y⁻¹, hw.mul_inv hy, ?_⟩
    rw [rcoset_eq] at e ⊢
    have : w * y⁻¹ * (x * y⁻¹)⁻¹ = w * x⁻¹ := by group
    rwa [this]

theorem ball_growth {H : Subgroup G} [H.FiniteIndex] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (k : ℕ) :
    (∀ g, rcoset H g ∈ ball H S k) ∨ k + 1 ≤ (ball H S k).ncard := by
  induction k with
  | zero =>
    right
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨_, 1, Word.one 0, rfl⟩
  | succ k ih =>
    by_cases hst : ball H S (k + 1) ⊆ ball H S k
    · exact Or.inl fun g => ball_subset_succ H S k (mem_ball_of_stable hS hst g)
    · rcases ih with h | h
      · exact Or.inl fun g => ball_subset_succ H S k (h g)
      · right
        have := Set.ncard_lt_ncard (⟨ball_subset_succ H S k, hst⟩ : ball H S k ⊂ _)
        omega

/-- Every right coset of a subgroup of index `n` contains a word of length at most `n`. -/
theorem exists_short_rep {H : Subgroup G} [H.FiniteIndex] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (g : G) : ∃ w, Word S H.index w ∧ g * w⁻¹ ∈ H := by
  have hmem : rcoset H g ∈ ball H S H.index := by
    rcases ball_growth (H := H) hS H.index with h | h
    · exact h g
    · have := Set.ncard_le_ncard (Set.subset_univ (ball H S H.index))
      rw [Set.ncard_univ, ← Subgroup.index_eq_card] at this
      omega
  obtain ⟨w, hw, e⟩ := hmem
  exact ⟨w, hw, rcoset_eq.1 e.symm⟩

/-- Schreier generators attached to a set `R` meeting every right coset: the elements
`r s r'⁻¹` of `H`, together with the elements of `R` that lie in `H`. -/
def schreierSet (H : Subgroup G) (S R : Set G) : Set H :=
  {h | (h : G) ∈ R ∨ ∃ r ∈ R, ∃ r' ∈ R, ∃ s ∈ S, (h : G) = r * s * r'⁻¹}

/-- **Schreier's lemma** for any set `R` meeting every right coset and containing `1`. -/
theorem schreier {H : Subgroup G} {S R : Set G} (hS : Subgroup.closure S = ⊤)
    (hR1 : (1 : G) ∈ R) (hR : ∀ g, ∃ r ∈ R, g * r⁻¹ ∈ H) :
    Subgroup.closure (schreierSet H S R) = ⊤ := by
  set T := Subgroup.closure (schreierSet H S R)
  have key : ∀ g : G, ∃ r ∈ R, ∃ h : H, h ∈ T ∧ g = h * r := by
    intro g
    have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨1, hR1, 1, T.one_mem, by simp⟩
    | mul_right x _ y hy ih =>
      obtain ⟨r, hr, h, hh, rfl⟩ := ih
      obtain ⟨r', hr', hm⟩ := hR (r * y)
      refine ⟨r', hr', h * ⟨_, hm⟩, T.mul_mem hh (Subgroup.subset_closure ?_), ?_⟩
      · exact Or.inr ⟨r, hr, r', hr', y, hy, rfl⟩
      · simp only [Subgroup.coe_mul]; group
    | mul_inv_cancel x _ y hy ih =>
      obtain ⟨r, hr, h, hh, rfl⟩ := ih
      obtain ⟨r', hr', hm⟩ := hR (r * y⁻¹)
      have hm' : r' * y * r⁻¹ ∈ H := by
        have : r' * y * r⁻¹ = (r * y⁻¹ * r'⁻¹)⁻¹ := by group
        rw [this]; exact H.inv_mem hm
      refine ⟨r', hr', h * (⟨_, hm'⟩ : H)⁻¹,
        T.mul_mem hh (T.inv_mem (Subgroup.subset_closure ?_)), ?_⟩
      · exact Or.inr ⟨r', hr', r, hr, y, hy, rfl⟩
      · simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  rw [eq_top_iff]
  rintro h -
  obtain ⟨r, hr, t, ht, e⟩ := key h
  have : ((t⁻¹ * h : H) : G) = r := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rw [e]; group
  have hr' : t⁻¹ * h ∈ T := Subgroup.subset_closure (Or.inl (this ▸ hr))
  simpa using T.mul_mem ht hr'

section Core

variable {E : Type*} [SeminormedAddCommGroup E]

theorem tri (a b c : E) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa using norm_add_le (a - b) (b - c)

/-- Distances grow at most linearly along words. -/
theorem Word.dist_le {S : Set G} {u : G → E} {δ : ℝ}
    (hδ : ∀ g, ∀ s ∈ S, ‖u (g * s) - u g‖ ≤ δ) {k : ℕ} {w : G} (hw : Word S k w) (hδ0 : 0 ≤ δ)
    (g : G) : ‖u (g * w) - u g‖ ≤ k * δ := by
  induction hw with
  | one k => simp only [mul_one, sub_self, norm_zero]; positivity
  | @mul k w s _ hs ih =>
    have h1 := hδ (g * w) s hs
    have h2 := tri (u (g * w * s)) (u (g * w)) (u g)
    rw [← mul_assoc]; push_cast; linarith
  | @mul_inv k w s _ hs ih =>
    have h1 := hδ (g * w * s⁻¹) s hs
    rw [inv_mul_cancel_right, norm_sub_rev] at h1
    have h2 := tri (u (g * w * s⁻¹)) (u (g * w)) (u g)
    rw [← mul_assoc]; push_cast; linarith

/-- **Core estimate of Lemma 13.** Let `u : G → E` have `H`-invariant norms and distances, move
by at most `δ` along each generator, and suppose that, unless `‖u 1‖ = 0`, every generating set
of `H` contains some `h` with `η ‖u 1‖ ≤ ‖u h - u 1‖`. Then `η ‖u g‖ ≤ 4 [G : H] δ` everywhere. -/
theorem core_bound {H : Subgroup G} [H.FiniteIndex] {S : Set G} (hS : Subgroup.closure S = ⊤)
    {u : G → E} (hnorm : ∀ h ∈ H, ∀ g, ‖u (h * g)‖ = ‖u g‖)
    (hdist : ∀ h ∈ H, ∀ g g', ‖u (h * g) - u (h * g')‖ = ‖u g - u g'‖)
    {δ η : ℝ} (hδ0 : 0 ≤ δ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hδ : ∀ g, ∀ s ∈ S, ‖u (g * s) - u g‖ ≤ δ)
    (hdisp : ∀ T : Set H, Subgroup.closure T = ⊤ → ‖u 1‖ = 0 ∨ ∃ h ∈ T, η * ‖u 1‖ ≤ ‖u h - u 1‖)
    (g : G) : η * ‖u g‖ ≤ 4 * H.index * δ := by
  have hn : (1 : ℝ) ≤ H.index := by exact_mod_cast Subgroup.index_pos (H := H)
  set R : Set G := {w | Word S H.index w} with hRdef
  have hR : ∀ g, ∃ r ∈ R, g * r⁻¹ ∈ H := fun g => by
    obtain ⟨w, hw, e⟩ := exists_short_rep (H := H) hS g
    exact ⟨w, hw, e⟩
  have hd : ∀ w ∈ R, ‖u w - u 1‖ ≤ H.index * δ := fun w hw => by
    simpa using Word.dist_le hδ hw hδ0 1
  have hbound : η * ‖u 1‖ ≤ 3 * H.index * δ := by
    rcases hdisp _ (schreier (H := H) hS (R := R) (Word.one _) hR) with h0 | ⟨h, hh, hle⟩
    · rw [h0, mul_zero]; positivity
    refine hle.trans ?_
    rcases hh with hr | ⟨r, hr, r', hr', s, hs, e⟩
    · have := hd _ hr
      nlinarith
    · have e' : r * s = h * r' := by rw [e]; group
      have h1 : ‖u h - u (r * s)‖ ≤ H.index * δ := by
        have := hdist h h.2 r' 1
        rw [mul_one] at this
        rw [e', norm_sub_rev, this]; exact hd _ hr'
      have h2 := hδ r s hs
      have h3 := hd _ hr
      have t1 := tri (u h) (u (r * s)) (u 1)
      have t2 := tri (u (r * s)) (u r) (u 1)
      nlinarith
  obtain ⟨w, hw, e⟩ := hR g
  have hg : ‖u g‖ ≤ ‖u 1‖ + H.index * δ := by
    have := hnorm _ e w
    rw [inv_mul_cancel_right] at this
    rw [this]
    have := norm_le_norm_add_norm_sub' (u w) (u 1)
    linarith [hd w hw]
  have hA : η * ‖u g‖ ≤ η * (‖u 1‖ + H.index * δ) := mul_le_mul_of_nonneg_left hg hη0
  have hB : η * (H.index * δ) ≤ 1 * (H.index * δ) :=
    mul_le_mul_of_nonneg_right hη1 (by positivity)
  linarith

end Core

end Crit.Gap
