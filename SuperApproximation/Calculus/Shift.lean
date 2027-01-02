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

public import SuperApproximation.Calculus.Deepen
public import SuperApproximation.Calculus.Summer

/-!
# Shifting windows by conjugation differences
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Shared LieLat

noncomputable section

namespace Sys.Summer
variable {G ι : Type*} [Group G] {S : Sys G ι} {N n : ℕ} (W : S.Summer N)
  {w : Fin n → G} {Y : Set G} {C C₀ : Set ι} {v e ζ E s' E' δ : ι → ℤ}

/-- `𝒯(Y) = {𝔖(w₁∘y₁, …, w_n∘y_n) : y_j ∈ Y}`. -/
def shift (w : Fin n → G) (Y : Set G) : Set G := {z | ∃ y, (∀ j, y j ∈ Y) ∧ z = W.diff w y}

/-- `𝒯^l(Y)`. -/
def shiftIter (w : Fin n → G) (Y : Set G) : ℕ → Set G
  | 0 => Y
  | l + 1 => W.shift w (shiftIter w Y l)

/-- One shift: if `Y` fills `[ζ, E)` and `∑ (Ad w_j - 1) p^ζ L ⊇ p^(ζ+v+e) L`, then `𝒯(Y)`
fills `[s', E')` whenever `ζ + v + e + κ ≤ s' ≤ E'` and `E' ≤ min (E + v) m`. -/
theorem fills_shift (hn : n + n ≤ N) (hw : ∀ j, w j ∈ S.H) (hY : S.Fills Y C ζ E)
    (hv : ∀ i ∈ C, S.a i ≤ v i) (hwv : ∀ i ∈ C, (S.lat i).Fam (v i) fun j => S.lg i (w j))
    (hgen : ∀ i ∈ C, (S.lat i).GenMod (adSum fun j => S.lg i (w j)) (ζ i) (v i + e i) (E' i))
    (hs' : ∀ i ∈ C, ζ i + (v i + e i + W.κ i) ≤ s' i ∧ s' i ≤ E' i)
    (hE' : ∀ i ∈ C, E' i ≤ E i + v i ∧ E' i ≤ S.m i) :
    S.Fills (W.shift w Y) C s' E' := fun t ht => by
  obtain ⟨z, hz⟩ := choose_on (C := C) (n := n)
    (P := fun i z => (S.lat i).Fam (ζ i) z ∧
      t i - W.D • adSum (fun j => S.lg i (w j)) z ∈ (S.lat i).F (E' i))
    fun i hi => (hgen i hi).zsmul (W.dvd i) (t i) (F_le (ht i hi) (hs' i hi).1)
  obtain ⟨y, hy, hyH, hy'⟩ := hY.choose z fun j i hi => (hz i hi).1 j
  refine ⟨_, ⟨y, hy, rfl⟩, W.diff_mem_H hw hyH, fun i hi => ?_⟩
  have hb := base_of_le (hv i hi)
  have h1 := F_le (W.lg_diff hn hw hyH) (hE' i hi).2
  have h2 : W.D • (adSum (fun j => S.lg i (w j)) (fun j => z j i) -
      adSum (fun j => S.lg i (w j)) fun j => S.lg i (y j)) ∈ (S.lat i).F (E' i) := by
    rw [← adSum_sub]
    exact zsmul_mem (F_le (adSum_mem hb (hwv i hi) fun j => (hy' j i hi).2)
      (by have := (hE' i hi).1; omega)) _
  rw [smul_sub] at h2
  have hd := F_trans (F_trans (hz i hi).2 h2) (F_symm h1)
  exact ⟨by simpa using sub_mem (ht i hi) (F_le hd (hs' i hi).2), hd⟩

theorem shift_subset_ball {A : Set G} {B : ℕ} (hw : ∀ j, w j ∈ ball A B) (hY : Y ⊆ ball A B) :
    W.shift w Y ⊆ ball A (W.len * (3 * B)) := by
  rintro _ ⟨y, hy, rfl⟩
  exact W.diff_mem_ball hw fun j => hY (hy j)

theorem shiftIter_subset_ball {A : Set G} {B : ℕ} (hw : ∀ j, w j ∈ ball A B)
    (hY : Y ⊆ ball A B) (l : ℕ) :
    W.shiftIter w Y l ⊆ ball A ((3 * W.len + 1) ^ l * B) := by
  induction l with
  | zero => simpa [shiftIter] using hY
  | succ l ih =>
    have h1 : B ≤ (3 * W.len + 1) ^ l * B :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    refine (W.shift_subset_ball (fun j => ball_le (hw j) h1) ih).trans
      (ball_mono subset_rfl ?_)
    rw [pow_succ]
    nlinarith

/-- Elements of `𝒯^l(Y)` have depth at least `min ((l+1) a) m` on `C₀`. -/
theorem shiftIter_subset_deep (hn : n + n ≤ N) (hw : ∀ j, w j ∈ S.H) (hY : Y ⊆ S.H) (l : ℕ) :
    W.shiftIter w Y l ⊆ S.deep C₀ fun i => min ((l + 1) * S.a i) (S.m i) := by
  induction l with
  | zero =>
    intro g hg
    exact ⟨hY hg, fun i _ => F_le (S.lg_mem i g (hY hg)) (by simp)⟩
  | succ l ih =>
    rintro _ ⟨y, hy, rfl⟩
    have hyH : ∀ j, y j ∈ S.H := fun j => (ih (hy j)).1
    refine ⟨W.diff_mem_H hw hyH, fun i hi => ?_⟩
    have h2 := two_le (S.base i)
    have h3 := adSum_mem (S.base i) (fun j => S.lg_mem i _ (hw j)) fun j => (ih (hy j)).2 i hi
    set b := max (min ((l + 1) * S.a i) (S.m i)) (S.a i)
    have hb : min ((l + 1) * S.a i) (S.m i) ≤ b := le_max_left _ _
    have key : min (((l + 1 : ℕ) + 1) * S.a i) (S.m i) ≤ min (S.a i + b) (S.m i) := by
      push_cast
      refine le_min ?_ (min_le_right _ _)
      rcases min_choice ((l + 1) * S.a i) (S.m i) with h | h <;> rw [h] at hb
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by omega)
    rcases le_total (min (((l + 1 : ℕ) + 1) * S.a i) (S.m i)) (S.a i) with h | h
    · rw [max_eq_right h]; exact S.lg_mem i _ (W.diff_mem_H hw hyH)
    · rw [max_eq_left h]
      exact F_of_sub (F_le (W.lg_diff hn hw hyH) (key.trans (min_le_right _ _)))
        (zsmul_mem (F_le h3 (key.trans (min_le_left _ _))) _)

/-- **Common shift**, the formal part. Let `w_j` have depth at least `v ≥ a` on
`C₀` with `∑ (Ad w_j - 1) p^s L ⊇ p^(s+v+e) L` modulo `p^m L`, and `v + e + κ ≤ δ`. If
`Y ⊆ H` fills `[ζ, m)` on `C ⊆ C₀`, then `𝒯^l(Y)` lies in depth `min ((l+1) a) m` on `C₀` and
fills `[ζ + l δ, m)` on `C`. -/
theorem common_shift (hn : n + n ≤ N) (hC : C ⊆ C₀) (hw : ∀ j, w j ∈ S.H) (hYH : Y ⊆ S.H)
    (hY : S.Fills Y C ζ S.m) (hv : ∀ i ∈ C₀, S.a i ≤ v i)
    (hwv : ∀ i ∈ C₀, (S.lat i).Fam (v i) fun j => S.lg i (w j))
    (hgen : ∀ i ∈ C₀, ∀ s, (S.lat i).GenMod (adSum fun j => S.lg i (w j)) s (v i + e i) (S.m i))
    (hδ : ∀ i ∈ C₀, v i + e i + W.κ i ≤ δ i ∧ 0 ≤ δ i) (l : ℕ)
    (hl : ∀ i ∈ C, ζ i + l * δ i ≤ S.m i) :
    W.shiftIter w Y l ⊆ (S.deep C₀ fun i => min ((l + 1) * S.a i) (S.m i)) ∧
      S.Fills (W.shiftIter w Y l) C (fun i => ζ i + l * δ i) S.m := by
  refine ⟨W.shiftIter_subset_deep hn hw hYH l, ?_⟩
  induction l with
  | zero => simpa [shiftIter] using hY
  | succ l ih =>
    push_cast at hl
    refine W.fills_shift hn hw (ih fun i hi => ?_) (fun i hi => hv i (hC hi))
      (fun i hi => hwv i (hC hi)) (fun i hi => hgen i (hC hi) _) (fun i hi => ?_)
      fun i hi => ⟨?_, le_rfl⟩
    · have := hl i hi; have := hδ i (hC hi); linarith
    · have := hl i hi; have := hδ i (hC hi); push_cast; constructor <;> linarith
    · have := two_le (base_of_le (hv i (hC hi))); omega

end Sys.Summer

/-- The generation hypothesis of `Sys.Summer.common_shift` from brackets. -/
theorem LieLat.Gen.adSum_all {p d : ℕ} [Fact p.Prime] {M : LieLat p d} {J : Type*} [Fintype J]
    {f : J → PMat p d} {v e : ℤ} (hv : 2 * M.ω ≤ v) (hf : M.Fam v f)
    (h : M.Gen (brSum f) 0 (v + e)) (he : e + M.ω + 1 ≤ v) (m : ℤ) :
    ∀ s, M.GenMod (LieLat.adSum f) s (v + e) m := fun s => h.adSum hv hf he s m

end

end Calculus
