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

public import Fried.Surface.Tiling

/-! Laying out intervals end to end inside the fibers of a labeling. -/

@[expose] public section

namespace Fried.Thurston

open Finset Fried.Surface

noncomputable section

variable {Q A : Type} [Fintype Q] [DecidableEq A] (lab : Q → A) (key : Q → ℕ) (L : Q → ℝ)

/-- Offset of `q` in its fiber. -/
def offs (q : Q) : ℝ := ∑ r ∈ univ.filter (fun r => lab r = lab q ∧ key r < key q), L r

/-- Total length of the fiber of `q`. -/
def total (q : Q) : ℝ := ∑ r ∈ univ.filter (fun r => lab r = lab q), L r

variable {lab key L}
variable (hinj : ∀ q r, lab q = lab r → key q = key r → q = r) (hL : ∀ q, 0 < L q)

theorem total_eq {q r : Q} (h : lab q = lab r) : total lab L q = total lab L r := by
  simp [total, h]

theorem notMem_before (q : Q) : q ∉ univ.filter (fun r => lab r = lab q ∧ key r < key q) := by
  simp

theorem offs_min {q : Q} (h : ∀ r, lab r = lab q → key q ≤ key r) : offs lab key L q = 0 :=
  sum_eq_zero fun r hr => by
    simp only [mem_filter, mem_univ, true_and] at hr
    exact absurd (h r hr.1) (not_le.2 hr.2)

include hL in
theorem offs_nonneg (q : Q) : 0 ≤ offs lab key L q := sum_nonneg fun r _ => (hL r).le

include hL in
theorem offs_le [DecidableEq Q] (q : Q) : offs lab key L q + L q ≤ total lab L q := by
  rw [offs, add_comm, ← sum_insert (notMem_before q)]
  refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => (hL r).le
  simp only [mem_insert, mem_filter, mem_univ, true_and] at hr ⊢
  rcases hr with rfl | h
  exacts [rfl, h.1]

include hL in
theorem offs_add_le [DecidableEq Q] {q r : Q} (h : lab q = lab r) (hk : key q < key r) :
    offs lab key L q + L q ≤ offs lab key L r := by
  rw [offs, add_comm, ← sum_insert (notMem_before q)]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun r _ _ => (hL r).le
  simp only [mem_insert, mem_filter, mem_univ, true_and] at hs ⊢
  rcases hs with rfl | hs
  exacts [⟨h, hk⟩, ⟨hs.1.trans h, hs.2.trans hk⟩]

include hinj

theorem total_max [DecidableEq Q] {q : Q} (h : ∀ r, lab r = lab q → key r ≤ key q) :
    total lab L q = offs lab key L q + L q := by
  have : univ.filter (fun r => lab r = lab q) =
      insert q (univ.filter (fun r => lab r = lab q ∧ key r < key q)) := by
    ext r
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · intro hr
      rcases (h r hr).eq_or_lt with e | e
      exacts [Or.inl (hinj r q hr e), Or.inr ⟨hr, e⟩]
    · rintro (rfl | ⟨hr, -⟩) <;> simp [*]
  rw [total, this, sum_insert (notMem_before q), add_comm]; rfl

theorem offs_next [DecidableEq Q] {q : Q} (h : key q < key (succIn lab key q)) :
    offs lab key L (succIn lab key q) = offs lab key L q + L q := by
  obtain ⟨hl, ⟨-, hmin⟩ | ⟨hmax, -⟩⟩ := succIn_spec (lab := lab) (key := key) q
  · have : univ.filter (fun r => lab r = lab (succIn lab key q) ∧ key r < key (succIn lab key q)) =
        insert q (univ.filter (fun r => lab r = lab q ∧ key r < key q)) := by
      ext r
      simp only [mem_insert, mem_filter, mem_univ, true_and, hl]
      constructor
      · rintro ⟨hr, hk⟩
        rcases lt_trichotomy (key r) (key q) with e | e | e
        · exact Or.inr ⟨hr, e⟩
        · exact Or.inl (hinj r q hr e)
        · exact absurd (hmin r hr e) (not_le.2 hk)
      · rintro (rfl | ⟨hr, hk⟩)
        exacts [⟨rfl, h⟩, ⟨hr, hk.trans h⟩]
    rw [offs, this, sum_insert (notMem_before q), add_comm]; rfl
  · exact absurd (hmax _ hl) (not_le.2 h)

/-- The successor starts where `q` ends, modulo the total length. -/
theorem offs_succ [DecidableEq Q] (q : Q) :
    ∃ n : ℤ, offs lab key L q + L q = offs lab key L (succIn lab key q) + n * total lab L q := by
  obtain ⟨hl, ⟨h, -⟩ | ⟨hmax, hmin⟩⟩ := succIn_spec (lab := lab) (key := key) q
  · exact ⟨0, by rw [offs_next hinj h]; simp⟩
  · exact ⟨1, by rw [offs_min (fun r hr => hmin r (hr.trans hl)), total_max hinj hmax]; simp⟩

include hL

omit hL in
theorem offs_cover [DecidableEq Q] (q : Q) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ total lab L q) :
    ∃ r, lab r = lab q ∧ offs lab key L r ≤ t ∧ t ≤ offs lab key L r + L r := by
  obtain ⟨s, hs, hmin⟩ := exists_min_image (univ.filter fun r => lab r = lab q) key
    ⟨q, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hs hmin
  have hs0 : offs lab key L s = 0 := offs_min fun r hr => hmin r (hr.trans hs)
  obtain ⟨r, hr, hmax⟩ := exists_max_image
    (univ.filter fun r => lab r = lab q ∧ offs lab key L r ≤ t) key
    ⟨s, by simp [hs, hs0, h0]⟩
  simp only [mem_filter, mem_univ, true_and] at hr hmax
  refine ⟨r, hr.1, hr.2, ?_⟩
  by_contra hc
  rw [not_le] at hc
  obtain ⟨hl, ⟨h, -⟩ | ⟨hm, -⟩⟩ := succIn_spec (lab := lab) (key := key) r
  · have := hmax (succIn lab key r) ⟨hl.trans hr.1, by rw [offs_next hinj h]; exact hc.le⟩
    omega
  · rw [← total_eq hr.1, total_max hinj hm] at h1
    linarith

/-- A family of maps compatible with the successor gluing is well defined on the circle. -/
theorem offs_agree [DecidableEq Q] {X : Type} (f : Q → ℝ → X) (q : Q)
    (hf : ∀ r, lab r = lab q → f r (L r) = f (succIn lab key r) 0) {p : Q}
    (hl : lab q = lab p) {s t : ℝ} (hs : s ∈ Set.Icc 0 (L q)) (ht : t ∈ Set.Icc 0 (L p))
    (he : offs lab key L q + s = offs lab key L p + t ∨
      offs lab key L q + s = offs lab key L p + t + total lab L q) : f q s = f p t := by
  -- consecutive case
  have adj : ∀ a b, lab a = lab q → lab b = lab a → key a < key b → ∀ s t,
      s ∈ Set.Icc 0 (L a) → t ∈ Set.Icc 0 (L b) → offs lab key L a + s = offs lab key L b + t →
      f a s = f b t := by
    intro a b ha hb hk s t hs ht he
    have h1 := offs_add_le hL hb.symm hk
    obtain ⟨hl', ⟨h2, hmin⟩ | ⟨hm, -⟩⟩ := succIn_spec (lab := lab) (key := key) a
    · have h3 : succIn lab key a = b := by
        rcases (hmin b hb hk).eq_or_lt with e | e
        · exact hinj _ _ (hl'.trans hb.symm) e
        · have := offs_add_le hL (hl'.trans hb.symm) e
          rw [offs_next hinj h2] at this
          linarith [hL (succIn lab key a), hs.2, ht.1]
      obtain rfl : s = L a := by linarith [hs.2, ht.1]
      obtain rfl : t = 0 := by linarith [hs.2, ht.1]
      rw [hf a ha, h3]
    · exact absurd (hm b hb) (not_le.2 hk)
  rcases he with he | he
  · rcases lt_trichotomy (key q) (key p) with hk | hk | hk
    · exact adj q p rfl hl.symm hk s t hs ht he
    · obtain rfl := hinj q p hl hk
      rw [add_left_cancel he]
    · exact (adj p q hl.symm hl hk t s ht hs he.symm).symm
  · have a1 := offs_le (lab := lab) (key := key) hL q
    have a2 := offs_nonneg (lab := lab) (key := key) hL p
    obtain rfl : s = L q := by linarith [hs.2, ht.1]
    obtain rfl : t = 0 := by linarith [hs.2, ht.1]
    have e : succIn lab key q = p := by
      refine succIn_eq hinj hl.symm (Or.inr ⟨fun r hr => ?_, fun r hr => ?_⟩)
      · by_contra hk
        have := offs_add_le hL hr.symm (not_le.1 hk)
        have := offs_le (lab := lab) (key := key) hL r
        rw [total_eq hr] at this
        linarith [hL r]
      · by_contra hk
        have := offs_add_le hL (hr.trans hl) (not_le.1 hk)
        linarith [hL r, offs_nonneg (lab := lab) (key := key) hL r]
    rw [hf q rfl, e]

end
end Fried.Thurston
