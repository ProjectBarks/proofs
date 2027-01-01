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

public import FunctionFieldKernel.Crit.Words.Tree

/-!
# From word length to displacement

Second half of Lemma 25. The statements are phrased for an arbitrary isometric linear action
`act : G → V → V` on a normed group, so that they apply to every encoding of unitary
representations.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Words

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V]

/-- An action of `G` on `V` by additive isometries. -/
structure IsoAction (act : G → V → V) : Prop where
  mul : ∀ g h v, act (g * h) v = act g (act h v)
  iso : ∀ g v w, ‖act g v - act g w‖ = ‖v - w‖
  add : ∀ g v w, act g (v + w) = act g v + act g w

variable {act : G → V → V}

theorem IsoAction.one (h : IsoAction act) (v : V) : act 1 v = v := by
  have := h.iso 1 (act 1 v) v
  rw [← h.mul, one_mul, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

theorem IsoAction.zero (h : IsoAction act) (g : G) : act g 0 = 0 := by
  have := h.add g 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem IsoAction.sum {ι : Type*} (h : IsoAction act) (g : G) (s : Finset ι) (f : ι → V) :
    act g (∑ i ∈ s, f i) = ∑ i ∈ s, act g (f i) :=
  map_sum (AddMonoidHom.mk' (act g) (h.add g)) f s

/-- If every letter moves `v` by less than `ε > 0`, a nonempty word of length `n` moves it
by less than `n ε`. -/
theorem WordLen.norm_sub_lt (h : IsoAction act) {S : Set G} {v : V} {ε : ℝ}
    (hε : ∀ s ∈ S, ‖act s v - v‖ < ε) {n : ℕ} {g : G} (hg : WordLen S n g) :
    ‖act g v - v‖ ≤ n * ε ∧ (0 < n → ‖act g v - v‖ < n * ε) := by
  induction hg with
  | one => simp [h.one]
  | @step n g s _ hs ih =>
    have hs' : ‖act s v - v‖ < ε := by
      rcases hs with hs | hs
      · exact hε s hs
      · rw [← h.iso s⁻¹, ← h.mul, inv_mul_cancel, h.one, norm_sub_rev]
        exact hε _ hs
    have : ‖act (g * s) v - v‖ < ((n + 1 : ℕ) : ℝ) * ε :=
      calc ‖act (g * s) v - v‖ ≤ ‖act (g * s) v - act g v‖ + ‖act g v - v‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε + n * ε := by rw [h.mul, h.iso]; exact add_lt_add_of_lt_of_le hs' ih.1
        _ = ((n + 1 : ℕ) : ℝ) * ε := by push_cast; ring
    exact ⟨this.le, fun _ => this⟩

/-- If a finite group acts without nonzero invariant vectors, some element moves `v` by at
least `‖v‖`. The hypothesis `hscale` holds in every real or complex normed space. -/
theorem exists_norm_le_sub {B : Type*} [Group B] [Fintype B] (f : B →* G) (h : IsoAction act)
    (hscale : ∀ (n : ℕ) (v : V), ‖n • v‖ = n * ‖v‖)
    (hinv : ∀ w : V, (∀ b, act (f b) w = w) → w = 0) (v : V) :
    ∃ b, ‖v‖ ≤ ‖act (f b) v - v‖ := by
  have hsum : ∑ b, act (f b) v = 0 := by
    refine hinv _ fun c => ?_
    rw [h.sum]
    simp only [← h.mul, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun _ => rfl
  by_contra hcon
  push Not at hcon
  have h1 : ∑ b, (v - act (f b) v) = Fintype.card B • v := by
    rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_univ]
  have h2 : ‖∑ b, (v - act (f b) v)‖ < ∑ _b : B, ‖v‖ :=
    (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun b _ => by rw [norm_sub_rev]; exact hcon b)
  rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hscale] at h2
  exact lt_irrefl _ h2

theorem norm_nsmul_rclike (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 V] (n : ℕ) (v : V) :
    ‖n • v‖ = n * ‖v‖ := by
  rw [← Nat.cast_smul_eq_nsmul 𝕜, norm_smul, RCLike.norm_natCast]

/-- If every element of `f(B)` is a word of length at most `L ≥ 1` in `S` and `B` has no
nonzero invariant vectors, then some letter moves each nonzero vector `v` by at least
`‖v‖/L`. -/
theorem exists_displacement_mul {B : Type*} [Group B] [Finite B] (f : B →* G)
    (h : IsoAction act) (hscale : ∀ (n : ℕ) (v : V), ‖n • v‖ = n * ‖v‖)
    (hinv : ∀ w : V, (∀ b, act (f b) w = w) → w = 0) {S : Set G} {L : ℕ} (hL : 0 < L)
    (hw : ∀ b, Within S L (f b)) {v : V} (hv : v ≠ 0) :
    ∃ s ∈ S, (L : ℝ)⁻¹ * ‖v‖ ≤ ‖act s v - v‖ := by
  have := Fintype.ofFinite B
  obtain ⟨b, hb⟩ := exists_norm_le_sub f h hscale hinv v
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn, hg⟩ := hw b
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨h0, h1⟩ := hg.norm_sub_lt h hcon
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, zero_mul] at h0; linarith
  · have h2 : (n : ℝ) * ((L : ℝ)⁻¹ * ‖v‖) ≤ ‖v‖ := by
      rw [← mul_assoc]
      refine mul_le_of_le_one_left hv'.le ?_
      rw [← div_eq_mul_inv, div_le_one hL']
      exact_mod_cast hn
    linarith [h1 hn0]

/-- The case of a unit vector. -/
theorem exists_displacement {B : Type*} [Group B] [Finite B] (f : B →* G) (h : IsoAction act)
    (hscale : ∀ (n : ℕ) (v : V), ‖n • v‖ = n * ‖v‖)
    (hinv : ∀ w : V, (∀ b, act (f b) w = w) → w = 0) {S : Set G} {L : ℕ} (hL : 0 < L)
    (hw : ∀ b, Within S L (f b)) {v : V} (hv : ‖v‖ = 1) :
    ∃ s ∈ S, (L : ℝ)⁻¹ ≤ ‖act s v - v‖ := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  simpa [hv] using exists_displacement_mul f h hscale hinv hL hw hv0

/-- A representation by linear isometries is an isometric action. -/
theorem isoAction_of_rep {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V] (σ : G →* (V ≃ₗᵢ[𝕜] V)) :
    IsoAction fun g v => σ g v where
  mul g h v := by rw [map_mul]; rfl
  iso g v w := by rw [← map_sub, LinearIsometryEquiv.norm_map]
  add g v w := map_add _ _ _

/-- The embedding of `Φ^J` into a subgroup `H` of `Aut(Φ)^J` containing it. -/
def innerIn {Φ J : Type*} [Group Φ] (H : Subgroup (J → MulAut Φ))
    (hH : ∀ b : J → Φ, inner b ∈ H) : (J → Φ) →* H :=
  inner.codRestrict H hH

/-- Second half of Lemma 25 for an arbitrary isometric action. -/
theorem displacement_subgroup {Φ J : Type*} [Group Φ] [Finite Φ] [IsSimpleGroup Φ]
    [Fintype J] [Nonempty J] (hΦ : ∃ a b : Φ, a * b ≠ b * a)
    (H : Subgroup (J → MulAut Φ)) (hH : ∀ b : J → Φ, inner b ∈ H)
    {act : H → V → V} (h : IsoAction act) (hscale : ∀ (n : ℕ) (v : V), ‖n • v‖ = n * ‖v‖)
    (hinv : ∀ w : V, (∀ b, act (innerIn H hH b) w = w) → w = 0) {S : Set H}
    (hS : Subgroup.closure S = ⊤) {v : V} (hv : ‖v‖ = 1) :
    ∃ s ∈ S, ((2 * Fintype.card J : ℝ) ^ exponent Φ)⁻¹ ≤ ‖act s v - v‖ := by
  have hpos : 0 < (2 * Fintype.card J) ^ exponent Φ :=
    pow_pos (Nat.mul_pos two_pos Fintype.card_pos) _
  obtain ⟨s, hs, hle⟩ := exists_displacement (innerIn H hH) h hscale hinv hpos
    (within_subgroup hΦ H hH hS) hv
  exact ⟨s, hs, by push_cast at hle; exact hle⟩

end Crit.Words
