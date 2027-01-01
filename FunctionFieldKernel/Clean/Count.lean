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

public import FunctionFieldKernel.Clean.Arith

/-!
# Explicit count of clean pairs
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CleanPairs

open Finset Real Filter
open scoped Finset
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

/-- A finite family of pairs of ideals of size `X`. -/
structure Family (I α : Type) where
  X : ℝ
  pts : Finset α
  z : α → I
  h : α → I

namespace Family

variable {I α G : Type} [CommMonoid I] [AddCommGroup G] (R : Arith I) (D : Det I G)
  (Φ : Family I α)

/-- The sifted points. -/
def U (w : ℕ) : Finset α := {u ∈ Φ.pts | R.Rough w (Φ.z u) ∧ R.Rough w (Φ.h u)}

/-- Points on the subcoset cut out by `a` and `b`. -/
def sub (w : ℕ) (a b : I) : Finset α := {u ∈ Φ.U R w | a ∣ Φ.z u ∧ b ∣ Φ.h u}

/-- The good points. -/
def good : Finset α := {u ∈ Φ.pts | R.Sqf (Φ.z u * Φ.h u) ∧ IsClean D.cls (Φ.z u) (Φ.h u)}

/-- Rough admissible ideals of norm below `T`. -/
def roughSet (w T : ℕ) : Finset I := {n ∈ R.below T | R.Rough w n ∧ D.ok n}

/-- Rough admissible ideals with norm in `[lo, hi)`. -/
def window (w lo hi : ℕ) : Finset I := {n ∈ roughSet R D w hi | lo ≤ R.N n}

/-- Pairs of elements of `F` with product of norm below `T`. -/
def pairs (F : Finset I) (T : ℕ) : Finset (I × I) :=
  F.biUnion fun a => {b ∈ F | R.N (a * b) < T}.image fun b => (a, b)

/-- Hypotheses on the family. -/
structure Hyp (B : ℕ) : Prop where
  z_le : ∀ u ∈ Φ.pts, R.N (Φ.z u) ≤ B
  h_le : ∀ u ∈ Φ.pts, R.N (Φ.h u) ≤ B
  ok_z : ∀ u ∈ Φ.pts, D.ok (Φ.z u)
  ok_h : ∀ u ∈ Φ.pts, D.ok (Φ.h u)
  cop : ∀ u ∈ Φ.pts, R.Cop (Φ.z u) (Φ.h u)
  cls_z : ∀ u ∈ Φ.pts, D.cls (Φ.z u) = 0
  cls_h : ∀ u ∈ Φ.pts, D.cls (Φ.h u) = 0

/-- Upper bound `M / n + Q` on subcosets of norm `n < T`. -/
def SubBound (w T : ℕ) (M Q : ℝ) : Prop :=
  ∀ a b, R.Rough w a → R.Rough w b → D.ok a → D.ok b → R.N (a * b) < T →
    (#(Φ.sub R w a b) : ℝ) ≤ M * (1 / (R.N (a * b) : ℝ)) + Q

variable {R D Φ}

lemma mem_U {w : ℕ} {u : α} : u ∈ Φ.U R w ↔ u ∈ Φ.pts ∧ R.Rough w (Φ.z u) ∧ R.Rough w (Φ.h u) :=
  mem_filter

lemma mem_sub {w : ℕ} {a b : I} {u : α} :
    u ∈ Φ.sub R w a b ↔ u ∈ Φ.U R w ∧ a ∣ Φ.z u ∧ b ∣ Φ.h u := mem_filter

lemma mem_good {u : α} :
    u ∈ Φ.good R D ↔ u ∈ Φ.pts ∧ R.Sqf (Φ.z u * Φ.h u) ∧ IsClean D.cls (Φ.z u) (Φ.h u) :=
  mem_filter

lemma mem_roughSet {w T : ℕ} {n : I} :
    n ∈ roughSet R D w T ↔ R.N n < T ∧ R.Rough w n ∧ D.ok n := by
  rw [roughSet, mem_filter, R.mem_below]

lemma mem_window {w lo hi : ℕ} {n : I} :
    n ∈ window R D w lo hi ↔ (R.N n < hi ∧ R.Rough w n ∧ D.ok n) ∧ lo ≤ R.N n := by
  rw [window, mem_filter, mem_roughSet]

lemma mem_pairs {F : Finset I} {T : ℕ} {a b : I} :
    (a, b) ∈ pairs R F T ↔ a ∈ F ∧ b ∈ F ∧ R.N (a * b) < T := by
  simp [pairs]

lemma pairs_rsum_le (F : Finset I) (T : ℕ) :
    ∑ q ∈ pairs R F T, 1 / (R.N (q.1 * q.2) : ℝ) ≤ R.rsum F * R.rsum F := by
  rw [Arith.rsum, sum_mul_sum, ← sum_product']
  calc _ = ∑ q ∈ pairs R F T, 1 / (R.N q.1 : ℝ) * (1 / (R.N q.2 : ℝ)) :=
        sum_congr rfl fun q _ => by rw [R.N_mul, Nat.cast_mul, one_div_mul_one_div]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (f := fun q : I × I =>
        1 / (R.N q.1 : ℝ) * (1 / (R.N q.2 : ℝ))) (fun ⟨a, b⟩ hq =>
        mem_product.2 ⟨(mem_pairs.1 hq).1, (mem_pairs.1 hq).2.1⟩) fun _ _ _ => by positivity

lemma pairs_card_le (F : Finset I) (T : ℕ) :
    (#(pairs R F T) : ℝ) ≤ T * (R.rsum F * R.rsum F) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pairs_rsum_le (R := R) F T) (by positivity))
  rw [mul_sum, card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun ⟨a, b⟩ hq => ?_
  rw [mul_one_div, Nat.cast_one, le_div_iff₀ (R.N_real_pos _), one_mul]
  exact_mod_cast (mem_pairs.1 hq).2.2.le

/-- Union bound over a set of pairs. -/
lemma union_le {w T : ℕ} {M Q : ℝ} (hS : Φ.SubBound R D w T M Q) (S : Finset (I × I))
    (hok : ∀ q ∈ S, R.Rough w q.1 ∧ R.Rough w q.2 ∧ D.ok q.1 ∧ D.ok q.2 ∧ R.N (q.1 * q.2) < T)
    (E : Finset α) (hE : ∀ u ∈ E, u ∈ Φ.U R w ∧ ∃ q ∈ S, q.1 ∣ Φ.z u ∧ q.2 ∣ Φ.h u) :
    (#E : ℝ) ≤ M * ∑ q ∈ S, 1 / (R.N (q.1 * q.2) : ℝ) + #S * Q := by
  have hsub : E ⊆ S.biUnion fun q => Φ.sub R w q.1 q.2 := fun u hu => by
    obtain ⟨h1, q, hq, h2⟩ := hE u hu
    exact mem_biUnion.2 ⟨q, hq, mem_sub.2 ⟨h1, h2⟩⟩
  refine (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (g := fun q : I × I => M * (1 / (R.N (q.1 * q.2) : ℝ)) + Q)
    fun q hq => ?_).trans (le_of_eq ?_)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hok q hq
    exact hS _ _ h1 h2 h3 h4 h5
  · rw [sum_add_distrib, ← mul_sum]; simp

/-- The same for one divisor of `z`. -/
lemma union_left_le {w T : ℕ} {M Q : ℝ} (hS : Φ.SubBound R D w T M Q) (h1 : D.ok 1)
    (F : Finset I) (hF : F ⊆ roughSet R D w T) (E : Finset α)
    (hE : ∀ u ∈ E, u ∈ Φ.U R w ∧ ∃ a ∈ F, a ∣ Φ.z u) :
    (#E : ℝ) ≤ M * R.rsum F + #F * Q := by
  have hinj : Function.Injective fun a : I => (a, (1 : I)) := fun a b h => (Prod.mk.inj h).1
  have := union_le hS (F.image fun a => (a, 1)) (fun q hq => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
      obtain ⟨h2, h3, h4⟩ := mem_roughSet.1 (hF ha)
      exact ⟨h3, Arith.rough_one w, h4, h1, by simpa using h2⟩) E fun u hu => by
    obtain ⟨h2, a, ha, h3⟩ := hE u hu
    exact ⟨h2, (a, 1), mem_image_of_mem _ ha, h3, one_dvd _⟩
  rw [sum_image hinj.injOn, card_image_of_injective _ hinj] at this
  simpa [Arith.rsum] using this

/-- Bound for points divisible by a square of an element of `F`. -/
lemma squares_le {w : ℕ} {M Q : ℝ} (F : Finset I)
    (hS : ∀ q ∈ F, (#(Φ.sub R w (q * q) 1) : ℝ) + #(Φ.sub R w 1 (q * q)) ≤
      M * (1 / (R.N q : ℝ)) + Q)
    (E : Finset α) (hE : ∀ u ∈ E, u ∈ Φ.U R w ∧ ∃ q ∈ F, q * q ∣ Φ.z u ∨ q * q ∣ Φ.h u) :
    (#E : ℝ) ≤ M * R.rsum F + #F * Q := by
  have hsub : E ⊆ F.biUnion fun q => Φ.sub R w (q * q) 1 ∪ Φ.sub R w 1 (q * q) := fun u hu => by
    obtain ⟨h1, q, hq, h2 | h2⟩ := hE u hu
    · exact mem_biUnion.2 ⟨q, hq, mem_union_left _ (mem_sub.2 ⟨h1, h2, one_dvd _⟩)⟩
    · exact mem_biUnion.2 ⟨q, hq, mem_union_right _ (mem_sub.2 ⟨h1, one_dvd _, h2⟩)⟩
  refine (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, Arith.rsum]
  refine (sum_le_sum fun q hq => le_trans ?_ (hS q hq)).trans (le_of_eq ?_)
  · exact_mod_cast card_union_le _ _
  · rw [sum_add_distrib, ← mul_sum]; simp

lemma lo_le_of {a b B T lo : ℕ} (hb : b * b ≤ B) (hT : T ≤ a * b) (hlo : lo * lo * B ≤ T * T)
    (hB : 0 < B) : lo ≤ a := by
  by_contra hc
  have h1 : a * a < lo * lo := Nat.mul_self_lt_mul_self (not_le.1 hc)
  have h2 : T * T ≤ a * a * (b * b) := by
    calc T * T ≤ a * b * (a * b) := Nat.mul_le_mul hT hT
      _ = _ := by ring
  have h3 := Nat.mul_le_mul_left (a * a) hb
  have h4 := Nat.mul_lt_mul_of_pos_right h1 hB
  omega

/-- **Explicit count.** Each exceptional set is bounded through subcoset bounds
`M / n + Q`. -/
lemma Hyp.count {B w T lo hi : ℕ} {L M₀ Q₀ M₁ Q₁ M₂ Q₂ A₀ A C : ℝ} (H : Φ.Hyp R D B)
    (hL : L ≤ #(Φ.U R w)) (hlo : lo * lo * B ≤ T * T) (hhi : B < hi * hi) (hB : 0 < B)
    (h1 : D.ok 1) (hM₀ : 0 ≤ M₀) (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁)
    (hM₂ : 0 ≤ M₂) (hQ₂ : 0 ≤ Q₂) (hC : 0 ≤ C)
    (hS₀ : ∀ q ∈ window R D w w hi, (#(Φ.sub R w (q * q) 1) : ℝ) + #(Φ.sub R w 1 (q * q)) ≤
      M₀ * (1 / (R.N q : ℝ)) + Q₀)
    (hS₁ : Φ.SubBound R D w hi M₁ Q₁) (hS₂ : Φ.SubBound R D w T M₂ Q₂)
    (hA₀ : R.rsum (window R D w w hi) ≤ A₀) (hA : R.rsum (roughSet R D w T) ≤ A)
    (hcls : ∀ x : G, R.rsum {n ∈ roughSet R D w T | n ≠ 1 ∧ D.cls n = x} ≤ C) :
    L - (M₀ + hi * Q₀) * A₀ - (M₁ + hi * Q₁) * R.rsum (window R D w lo hi)
      - M₂ * (C * (A + 1)) - T * Q₂ * (A * A) ≤ #(Φ.good R D) := by
  let F₀ := window R D w w hi
  let F₁ := window R D w lo hi
  let F := roughSet R D w T
  let S := {q ∈ pairs R F T | q.1 * q.2 ≠ 1 ∧ D.cls (q.1 * q.2) = 0}
  let E₀ := {u ∈ Φ.U R w | ∃ q ∈ F₀, q * q ∣ Φ.z u ∨ q * q ∣ Φ.h u}
  let E₁ := {u ∈ Φ.U R w | ∃ a ∈ F₁, a ∣ Φ.z u}
  let E₂ := {u ∈ Φ.U R w | ∃ q ∈ S, q.1 ∣ Φ.z u ∧ q.2 ∣ Φ.h u}
  have hF : ∀ n ∈ F, R.N n < T ∧ R.Rough w n ∧ D.ok n := fun n hn => mem_roughSet.1 hn
  have hS : ∀ q ∈ S, q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 * q.2 ≠ 1 ∧ D.cls (q.1 * q.2) = 0 := by
    rintro ⟨a, b⟩ hq
    obtain ⟨h2, h3⟩ := mem_filter.1 hq
    exact ⟨(mem_pairs.1 h2).1, (mem_pairs.1 h2).2.1, h3⟩
  have hwin : ∀ {a : I} {lo}, a ∈ window R D w lo hi → (R.N a : ℝ) ≤ hi := fun ha => by
    exact_mod_cast (mem_window.1 ha).1.1.le
  have hlt : ∀ {a : ℕ}, a * a ≤ B → a < hi := fun {a} ha => by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.1 hc) (not_lt.1 hc); omega
  -- bounds
  have b0 : (#E₀ : ℝ) ≤ (M₀ + hi * Q₀) * A₀ := by
    have e1 := squares_le F₀ hS₀ E₀ fun u hu => mem_filter.1 hu
    have e2 := R.card_le_rsum (F := F₀) fun n hn => hwin hn
    calc _ ≤ M₀ * R.rsum F₀ + #F₀ * Q₀ := e1
      _ ≤ M₀ * R.rsum F₀ + hi * R.rsum F₀ * Q₀ := by gcongr
      _ = (M₀ + hi * Q₀) * R.rsum F₀ := by ring
      _ ≤ _ := by gcongr
  have b1 : (#E₁ : ℝ) ≤ (M₁ + hi * Q₁) * R.rsum F₁ := by
    have e1 := union_left_le hS₁ h1 F₁ (filter_subset _ _) E₁ fun u hu => mem_filter.1 hu
    have e2 := R.card_le_rsum (F := F₁) fun n hn => hwin hn
    calc _ ≤ M₁ * R.rsum F₁ + #F₁ * Q₁ := e1
      _ ≤ M₁ * R.rsum F₁ + hi * R.rsum F₁ * Q₁ := by gcongr
      _ = _ := by ring
  have b2 : (#E₂ : ℝ) ≤ M₂ * (C * (A + 1)) + T * Q₂ * (A * A) := by
    have e1 := union_le hS₂ S (fun ⟨a, b⟩ hq => by
      obtain ⟨h2, h3, h4⟩ := mem_pairs.1 (mem_filter.1 hq).1
      exact ⟨(hF a h2).2.1, (hF b h3).2.1, (hF a h2).2.2, (hF b h3).2.2, h4⟩) E₂
      fun u hu => mem_filter.1 hu
    have e2 := D.sigma_le R hC F (fun n hn => (hF n hn).2.2) hA hcls S hS
    have e3 : (#S : ℝ) ≤ T * (A * A) := by
      refine ((Nat.cast_le.2 (card_filter_le _ _)).trans (pairs_card_le F T)).trans ?_
      have := R.rsum_nonneg F
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA hA this (this.trans hA)) (by positivity)
    calc _ ≤ _ := e1
      _ ≤ M₂ * (C * (A + 1)) + T * (A * A) * Q₂ := by gcongr
      _ = _ := by ring
  -- covering
  have hsq : ∀ {n : I}, R.N n ≤ B → R.Rough w n → D.ok n → ¬ R.Sqf n →
      ∃ q ∈ F₀, q * q ∣ n := fun {n} hn hr ho hs => by
    unfold Arith.Sqf at hs; push Not at hs
    obtain ⟨q, hq, hd⟩ := hs
    have hd1 : q ∣ n := (dvd_mul_right q q).trans hd
    have := (R.N_le hd).trans hn
    rw [R.N_mul] at this
    exact ⟨q, mem_window.2 ⟨⟨hlt this, hr.of_dvd hd1, D.ok_dvd _ _ ho hd1⟩, hr q hq hd1⟩, hd⟩
  have hcover : Φ.U R w ⊆ Φ.good R D ∪ E₀ ∪ E₁ ∪ E₂ := by
    intro u hu
    simp only [mem_union]
    obtain ⟨hu', rz, rh⟩ := mem_U.1 hu
    have oz := H.ok_z u hu'
    have oh := H.ok_h u hu'
    by_cases s1 : R.Sqf (Φ.z u)
    swap
    · obtain ⟨q, hq, hd⟩ := hsq (H.z_le u hu') rz oz s1
      exact Or.inl (Or.inl (Or.inr (mem_filter.2 ⟨hu, q, hq, Or.inl hd⟩)))
    by_cases s2 : R.Sqf (Φ.h u)
    swap
    · obtain ⟨q, hq, hd⟩ := hsq (H.h_le u hu') rh oh s2
      exact Or.inl (Or.inl (Or.inr (mem_filter.2 ⟨hu, q, hq, Or.inr hd⟩)))
    by_cases hc : IsClean D.cls (Φ.z u) (Φ.h u)
    · exact Or.inl (Or.inl (Or.inl (mem_good.2 ⟨hu', Arith.sqf_mul (H.cop u hu') s1 s2, hc⟩)))
    obtain ⟨a, b, ha, hb, sa, sb, hab, h0⟩ := D.reduce R oz oh (H.cls_z u hu') (H.cls_h u hu') hc
    have ra := rz.of_dvd ha
    have rb := rh.of_dvd hb
    have oa := D.ok_dvd _ _ oz ha
    have ob := D.ok_dvd _ _ oh hb
    by_cases hT : R.N (a * b) < T
    · exact Or.inr (mem_filter.2 ⟨hu, (a, b), mem_filter.2 ⟨mem_pairs.2
        ⟨mem_roughSet.2 ⟨(R.N_le (dvd_mul_right a b)).trans_lt hT, ra, oa⟩,
         mem_roughSet.2 ⟨(R.N_le (dvd_mul_left b a)).trans_lt hT, rb, ob⟩, hT⟩, hab, h0⟩,
        ha, hb⟩)
    · rw [R.N_mul] at hT
      exact Or.inl (Or.inr (mem_filter.2 ⟨hu, a, mem_window.2
        ⟨⟨hlt (sa.trans (H.z_le u hu')), ra, oa⟩,
          lo_le_of (sb.trans (H.h_le u hu')) (not_lt.1 hT) hlo hB⟩, ha⟩))
  have htot : #(Φ.U R w) ≤ #(Φ.good R D) + #E₀ + #E₁ + #E₂ :=
    (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have htot' : (#(Φ.U R w) : ℝ) ≤ #(Φ.good R D) + #E₀ + #E₁ + #E₂ := by exact_mod_cast htot
  change _ - _ * R.rsum F₁ - _ - _ ≤ _
  linarith

end Family

end

end CleanPairs
