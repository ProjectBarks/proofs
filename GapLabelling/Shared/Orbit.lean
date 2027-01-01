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

public import GapLabelling.Shared.Ops

@[expose] public section

section
/-!
# Cycles through two marked points
-/

noncomputable section

namespace GapLabelling.Shared

open Function

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

set_option linter.style.openClassical false

/-- The points of the cycle of `x` under `f`. -/
def orb {α : Type*} [DecidableEq α] (f : α → α) (x : α) : Finset α :=
  (Finset.range (minimalPeriod f x)).image fun i => f^[i] x

section orb
variable {α : Type*} [DecidableEq α] {f : α → α} {x y : α}

lemma card_orb : (orb f x).card = minimalPeriod f x := by
  rw [orb, Finset.card_image_of_injOn]
  · simp
  · simpa using iterate_injOn_Iio_minimalPeriod (f := f) (x := x)

lemma mem_orb (hx : 0 < minimalPeriod f x) : y ∈ orb f x ↔ ∃ i, f^[i] x = y := by
  simp only [orb, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i % _, Nat.mod_lt _ hx, by
    rw [iterate_mod_minimalPeriod_eq, h]⟩⟩

lemma orb_iterate (hx : 0 < minimalPeriod f x) (i : ℕ) : orb f (f^[i] x) = orb f x := by
  have hm : x ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.1 hx
  have hy : 0 < minimalPeriod f (f^[i] x) := by rwa [minimalPeriod_apply_iterate hm]
  ext z
  rw [mem_orb hx, mem_orb hy]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j + i, iterate_add_apply _ _ _ _⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j + (minimalPeriod f x * i - i), ?_⟩
    have hle : i ≤ minimalPeriod f x * i := Nat.le_mul_of_pos_left _ hx
    rw [← iterate_add_apply, add_assoc, Nat.sub_add_cancel hle, iterate_add_apply,
      ((isPeriodicPt_minimalPeriod f x).mul_const i).eq]

lemma orb_eq (hx : 0 < minimalPeriod f x) (h : y ∈ orb f x) : orb f y = orb f x := by
  obtain ⟨i, rfl⟩ := (mem_orb hx).1 h
  exact orb_iterate hx i

lemma self_mem_orb (hx : 0 < minimalPeriod f x) : x ∈ orb f x := (mem_orb hx).2 ⟨0, rfl⟩

lemma minimalPeriod_eq_of {n : ℕ} (hn : 0 < n) (h : f^[n] x = x)
    (h' : ∀ m, 0 < m → m < n → f^[m] x ≠ x) : minimalPeriod f x = n := by
  have hp : IsPeriodicPt f n x := h
  refine le_antisymm (hp.minimalPeriod_le hn) (not_lt.1 fun hlt => ?_)
  exact h' _ (hp.minimalPeriod_pos hn) hlt iterate_minimalPeriod

end orb

/-- A self-map `f` of a set `L` whose points run downhill to marked points `B`, each marked
point leading into the basin of its partner. -/
structure Fans (α : Type*) where
  L : α → Prop
  B : α → Prop
  f : α → α
  rank : α → ℕ
  K : ℕ
  tgt : α → α
  opp : α → α
  f_L : ∀ x, L x → L (f x)
  rank_le : ∀ x, L x → rank x ≤ K
  rank_lt : ∀ x, L x → ¬ B x → rank (f x) < rank x
  tgt_f : ∀ x, L x → ¬ B x → tgt (f x) = tgt x
  tgt_self : ∀ x, L x → B x → tgt x = x
  opp_B : ∀ x, L x → B x → L (opp x) ∧ B (opp x) ∧ opp (opp x) = x ∧ opp x ≠ x
  tgt_opp : ∀ x, L x → B x → tgt (f x) = opp x
  /-- The inverse map. -/
  g : α → α
  g_f : ∀ x, L x → L (g x) ∧ f (g x) = x

namespace Fans
variable {α : Type*} [DecidableEq α] (F : Fans α) [DecidablePred F.B]

lemma iter_L {x : α} (hx : F.L x) (i : ℕ) : F.L (F.f^[i] x) := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [iterate_succ_apply']; exact F.f_L _ ih

/-- Running downhill reaches the target. -/
lemma reach : ∀ (n : ℕ) (x : α), F.rank x = n → F.L x →
    ∃ k ≤ n, F.f^[k] x = F.tgt x ∧ F.B (F.tgt x) ∧ ∀ i < k, ¬ F.B (F.f^[i] x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx
    by_cases hb : F.B x
    · exact ⟨0, Nat.zero_le _, (F.tgt_self x hx hb).symm, by rwa [F.tgt_self x hx hb],
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · have hlt := F.rank_lt x hx hb
      subst hn
      obtain ⟨k, hk, h1, h2, h3⟩ := ih _ hlt _ rfl (F.f_L x hx)
      rw [F.tgt_f x hx hb] at h1 h2
      refine ⟨k + 1, by omega, h1, h2, fun i hi => ?_⟩
      cases i with
      | zero => exact hb
      | succ i => exact h3 i (by omega)

lemma reach' {x : α} (hx : F.L x) :
    ∃ k ≤ F.K, F.f^[k] x = F.tgt x ∧ F.B (F.tgt x) ∧ ∀ i < k, ¬ F.B (F.f^[i] x) := by
  obtain ⟨k, hk, h⟩ := F.reach _ x rfl hx
  exact ⟨k, hk.trans (F.rank_le x hx), h⟩

lemma seg {b : α} (hb : F.L b) (hB : F.B b) :
    ∃ k, 0 < k ∧ k ≤ F.K + 1 ∧ F.f^[k] b = F.opp b ∧ ∀ i, 0 < i → i < k → ¬ F.B (F.f^[i] b) := by
  obtain ⟨k, hk, h1, -, h3⟩ := F.reach' (F.f_L b hb)
  rw [F.tgt_opp b hb hB] at h1
  refine ⟨k + 1, by omega, by omega, h1, fun i hi hik => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact h3 i (by omega)

lemma cycle {b : α} (hb : F.L b) (hB : F.B b) :
    0 < minimalPeriod F.f b ∧ minimalPeriod F.f b ≤ 2 * F.K + 2 ∧
      ∀ y, y ∈ orb F.f b ∧ F.B y ↔ y = b ∨ y = F.opp b := by
  obtain ⟨ho, hoB, hoo, hne⟩ := F.opp_B b hb hB
  obtain ⟨k, hk0, hk, h1, h2⟩ := F.seg hb hB
  obtain ⟨l, hl0, hl, h3, h4⟩ := F.seg ho hoB
  rw [hoo] at h3
  have hper : F.f^[l + k] b = b := by rw [iterate_add_apply, h1, h3]
  have key : ∀ i < l + k, F.B (F.f^[i] b) → i = 0 ∨ i = k := by
    intro i hi hBi
    rcases lt_trichotomy i k with h | h | h
    · left; by_contra h0; exact h2 i (by omega) h hBi
    · exact Or.inr h
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
      rw [iterate_add_apply, h1] at hBi
      exact absurd hBi (h4 j (by omega) (by omega))
  have hmin : minimalPeriod F.f b = l + k := minimalPeriod_eq_of (by omega) hper fun m hm0 hm e => by
    rcases key m hm (by rw [e]; exact hB) with h | rfl
    · omega
    · exact hne (h1.symm.trans e)
  have hpos : 0 < minimalPeriod F.f b := by omega
  refine ⟨hpos, by omega, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨hy, hyB⟩
    simp only [orb, Finset.mem_image, Finset.mem_range, hmin] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    rcases key i hi hyB with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr h1
  · rintro (rfl | rfl)
    · exact ⟨self_mem_orb hpos, hB⟩
    · exact ⟨(mem_orb hpos).2 ⟨k, h1⟩, hoB⟩

lemma back : ∀ (n : ℕ) (x : α), F.K - F.rank x = n → F.L x →
    ∃ b i, F.L b ∧ F.B b ∧ F.f^[i] b = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx
    by_cases hb : F.B x
    · exact ⟨x, 0, hx, hb, rfl⟩
    obtain ⟨h1, h2⟩ := F.g_f x hx
    by_cases hg : F.B (F.g x)
    · exact ⟨_, 1, h1, hg, h2⟩
    have h3 := F.rank_lt _ h1 hg
    rw [h2] at h3
    have h4 := F.rank_le _ h1
    obtain ⟨b, i, h5, h6, h7⟩ := ih _ (by omega) _ rfl h1
    exact ⟨b, i + 1, h5, h6, by rw [iterate_succ_apply', h7, h2]⟩

/-- Every point lies on a cycle of bounded length through exactly two marked points. -/
lemma main {x : α} (hx : F.L x) :
    0 < minimalPeriod F.f x ∧ minimalPeriod F.f x ≤ 2 * F.K + 2 ∧
      ((orb F.f x).filter F.B).card = 2 := by
  obtain ⟨b, i, hb, hB, rfl⟩ := F.back _ x rfl hx
  obtain ⟨h1, h2, h3⟩ := F.cycle hb hB
  rw [minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.1 h1), orb_iterate h1]
  refine ⟨h1, h2, ?_⟩
  have : (orb F.f b).filter F.B = {b, F.opp b} := by
    ext y; rw [Finset.mem_filter, h3]; simp
  rw [this, Finset.card_pair (F.opp_B b hb hB).2.2.2.symm]

end Fans
end GapLabelling.Shared
end
end
