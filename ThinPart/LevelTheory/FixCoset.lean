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

@[expose] public section

set_option linter.all false

/-!
# Counting fixed cosets

`cnt X E` is the largest number of elements of `X` that are pairwise incongruent modulo the
set `E` (`x` and `y` are congruent when `x⁻¹ * y ∈ E`).

`fixSet W H S` is the set of `x ∈ W` such that `x⁻¹ * s * x * s⁻¹ ∈ H` for all `s ∈ S`. When
`S ⊆ H` these represent the cosets `xH` fixed by `S`, and `nfix W H S` counts them.

`cntLe_fixSet_mul` decomposes the count along a subgroup `N` normalized by `W`: the count for
`(W, H)` is at most the count for `(W, N H)` times a bound for the counts for
`(N, x H x⁻¹)`.
-/

set_option autoImplicit false

namespace LevelTheory

open Finset
open scoped Pointwise

noncomputable section

variable {G : Type*} [Group G]

/-! ### Separated sets -/

/-- The elements of `A` lie in `X` and are pairwise incongruent modulo `E`. -/
def Sep (X E : Set G) (A : Finset G) : Prop :=
  (∀ x ∈ A, x ∈ X) ∧ ∀ x ∈ A, ∀ y ∈ A, x⁻¹ * y ∈ E → x = y

/-- The number of classes modulo `E` meeting `X`. -/
def cnt (X E : Set G) : ℕ := sSup {n | ∃ A : Finset G, Sep X E A ∧ A.card = n}

/-- Every separated subset of `X` has at most `n` elements. -/
def CntLe (X E : Set G) (n : ℕ) : Prop := ∀ A : Finset G, Sep X E A → A.card ≤ n

variable {X Y E E' : Set G} {n m : ℕ}

theorem CntLe.cnt_le (h : CntLe X E n) : cnt X E ≤ n := by
  rcases Set.eq_empty_or_nonempty {n | ∃ A : Finset G, Sep X E A ∧ A.card = n} with h0 | h0
  · rw [cnt, h0]; simp
  · exact csSup_le h0 fun _ ⟨A, hA, e⟩ => e ▸ h A hA

theorem cntLe_cnt (h : CntLe X E n) : CntLe X E (cnt X E) := fun A hA =>
  le_csSup ⟨n, fun _ ⟨B, hB, e⟩ => e ▸ h B hB⟩ ⟨A, hA, rfl⟩

theorem CntLe.mono (h : CntLe X E n) (hnm : n ≤ m) : CntLe X E m := fun A hA => (h A hA).trans hnm

theorem CntLe.of_subset (h : CntLe Y E' n) (hX : X ⊆ Y) (hE : E' ⊆ E) : CntLe X E n :=
  fun A hA => h A ⟨fun x hx => hX (hA.1 x hx), fun x hx y hy hxy => hA.2 x hx y hy (hE hxy)⟩

theorem cntLe_one (h : ∀ x ∈ X, ∀ y ∈ X, x⁻¹ * y ∈ E) : CntLe X E 1 := fun _ hA =>
  card_le_one.2 fun x hx y hy => hA.2 x hx y hy (h x (hA.1 x hx) y (hA.1 y hy))

/-- Transfer along a map that reflects congruence. -/
theorem CntLe.comap (h : CntLe Y E' n) (h1 : (1 : G) ∈ E') (f : G → G) (hf : ∀ x ∈ X, f x ∈ Y)
    (hr : ∀ x ∈ X, ∀ y ∈ X, (f x)⁻¹ * f y ∈ E' → x⁻¹ * y ∈ E) : CntLe X E n := by
  classical
  intro A hA
  have hinj : Set.InjOn f A := fun x hx y hy e => hA.2 x hx y hy
    (hr x (hA.1 x hx) y (hA.1 y hy) (by rwa [e, inv_mul_cancel]))
  rw [← card_image_of_injOn hinj]
  refine h _ ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx; exact hf a (hA.1 a ha)
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    rw [hA.2 a ha b hb (hr a (hA.1 a ha) b (hA.1 b hb) hxy)]

/-- Counting by labels. -/
theorem cntLe_of_label {κ : Type*} [Finite κ] (f : G → κ)
    (hf : ∀ x ∈ X, ∀ y ∈ X, f x = f y → x⁻¹ * y ∈ E) : CntLe X E (Nat.card κ) := by
  intro A hA
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective (fun a : A => f a) fun a b e => Subtype.ext
    (hA.2 a a.2 b b.2 (hf a (hA.1 a a.2) b (hA.1 b b.2) e))

theorem finite_quotient_of_relIndex {H W : Subgroup G} (h : H.relIndex W ≠ 0) :
    Finite (W ⧸ H.subgroupOf W) := Nat.finite_of_card_ne_zero h

open scoped Classical in
/-- The class of `x` in `W ⧸ H`. -/
def cls (W H : Subgroup G) (x : G) : W ⧸ H.subgroupOf W :=
  if hx : x ∈ W then ((⟨x, hx⟩ : W) : W ⧸ H.subgroupOf W) else ((1 : W) : W ⧸ H.subgroupOf W)

theorem cls_eq_iff {W H : Subgroup G} {x y : G} (hx : x ∈ W) (hy : y ∈ W) :
    cls W H x = cls W H y ↔ x⁻¹ * y ∈ H := by
  rw [cls, cls, dite_eq_left hx, dite_eq_left hy, QuotientGroup.eq]; rfl

theorem cntLe_relIndex {W H : Subgroup G} (hX : X ⊆ W) (h : H.relIndex W ≠ 0) :
    CntLe X H (H.relIndex W) := by
  have := finite_quotient_of_relIndex h
  exact cntLe_of_label (cls W H) fun x hx y hy e => (cls_eq_iff (hX hx) (hX hy)).1 e

/-- A maximal separated subset of `A` modulo a subgroup `K`. -/
theorem exists_transversal (K : Subgroup G) (A : Finset G) :
    ∃ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, x⁻¹ * y ∈ K → x = y) ∧ ∀ y ∈ A, ∃ x ∈ B, x⁻¹ * y ∈ K := by
  classical
  let f : G → G ⧸ K := fun x => (x : G ⧸ K)
  refine ⟨(A.image f).image fun q => if h : ∃ x ∈ A, f x = q then h.choose else 1, ?_⟩
  have key : ∀ q ∈ A.image f, (if h : ∃ x ∈ A, f x = q then h.choose else 1) ∈ A ∧
      f (if h : ∃ x ∈ A, f x = q then h.choose else 1) = q := fun q hq => by
    have h : ∃ x ∈ A, f x = q := mem_image.1 hq
    rw [dite_eq_left h]; exact h.choose_spec
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hx; exact (key q hq).1
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
    obtain ⟨q', hq', rfl⟩ := mem_image.1 hy
    have : q = q' := by rw [← (key q hq).2, ← (key q' hq').2]; exact QuotientGroup.eq.2 hxy
    rw [this]
  · have hq : f y ∈ A.image f := mem_image_of_mem f hy
    exact ⟨_, mem_image_of_mem _ hq, QuotientGroup.eq.1 (key _ hq).2⟩

/-- Two-step counting: at most `n` cosets of `K` meet `X` and each contains at most `m`
classes modulo `E`. -/
theorem cntLe_mul {K : Subgroup G} (h : CntLe X K n)
    (hm : ∀ x ∈ X, CntLe {y ∈ X | x⁻¹ * y ∈ K} E m) : CntLe X E (n * m) := by
  classical
  intro A hA
  obtain ⟨B, hBA, hB, hcov⟩ := exists_transversal K A
  have hBn : B.card ≤ n := h B ⟨fun x hx => hA.1 x (hBA hx), hB⟩
  refine (card_le_mul_card_image_of_maps_to (f := fun x : G => (x : G ⧸ K))
    (t := B.image fun x : G => (x : G ⧸ K)) (fun y hy => ?_) m fun q hq => ?_).trans ?_
  · obtain ⟨x, hx, hxy⟩ := hcov y hy
    exact mem_image.2 ⟨x, hx, QuotientGroup.eq.2 hxy⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
    exact hm x (hA.1 x (hBA hx)) _ ⟨fun y hy => ⟨hA.1 y (mem_filter.1 hy).1,
      QuotientGroup.eq.1 (mem_filter.1 hy).2.symm⟩,
      fun y hy z hz => hA.2 y (mem_filter.1 hy).1 z (mem_filter.1 hz).1⟩
  · rw [mul_comm]; exact Nat.mul_le_mul_right _ (card_image_le.trans hBn)

/-- The same with a bound `m` on the number of cosets of `K`, given by labels. -/
theorem cntLe_mul_label {κ : Type*} [Finite κ] (f : G → κ)
    (hm : ∀ x ∈ X, CntLe {y ∈ X | f x = f y} E m) : CntLe X E (Nat.card κ * m) := by
  classical
  intro A hA
  have := Fintype.ofFinite κ
  rw [Nat.card_eq_fintype_card, mul_comm]
  exact card_le_mul_card_image_of_maps_to (f := f) (t := univ) (fun _ _ => mem_univ _) m
    fun q _ => by
      rcases (A.filter fun y => f y = q).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
      · rw [h0]; simp
      · rw [mem_filter] at hx
        exact hm x (hA.1 x hx.1) _ ⟨fun y hy => ⟨hA.1 y (mem_filter.1 hy).1,
          hx.2.trans (mem_filter.1 hy).2.symm⟩,
          fun y hy z hz => hA.2 y (mem_filter.1 hy).1 z (mem_filter.1 hz).1⟩

/-- Counting through a map into cosets of `K'` in `K`, after enlarging by the cosets of
`K₂` in `K₁`. -/
theorem cntLe_of_prod {K₁ K₂ K K' : Subgroup G} (hK : K'.relIndex K ≠ 0)
    (hK₂ : K₂.relIndex K₁ ≠ 0) (f : G → G → G) (hf : ∀ x ∈ X, ∀ h ∈ K₁, f x h ∈ K)
    (hr : ∀ x ∈ X, ∀ y ∈ X, ∀ h ∈ K₁, ∀ h' ∈ K₁, (f x h)⁻¹ * f y h' ∈ K' →
      x⁻¹ * y ∈ E ∧ (x = y → h⁻¹ * h' ∈ K₂)) :
    CntLe X E (K'.relIndex K / K₂.relIndex K₁) := by
  have := finite_quotient_of_relIndex hK
  intro A hA
  refine (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hK₂)).2 ?_
  rw [← Nat.card_eq_finsetCard]
  change Nat.card A * Nat.card (K₁ ⧸ K₂.subgroupOf K₁) ≤ Nat.card (K ⧸ K'.subgroupOf K)
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun p => cls K K' (f p.1 p.2.out)) ?_
  rintro ⟨a, q⟩ ⟨b, q'⟩ e
  have := hr a (hA.1 a a.2) b (hA.1 b b.2) _ q.out.2 _ q'.out.2
    ((cls_eq_iff (hf a (hA.1 a a.2) _ q.out.2) (hf b (hA.1 b b.2) _ q'.out.2)).1 e)
  obtain rfl : a = b := Subtype.ext (hA.2 a a.2 b b.2 this.1)
  rw [← q.out_eq, ← q'.out_eq]
  exact congrArg _ (QuotientGroup.eq.2 (this.2 rfl))

/-! ### Fixed cosets -/

/-- The commutator `x⁻¹ s x s⁻¹`. -/
def dsp (x s : G) : G := x⁻¹ * s * x * s⁻¹

/-- Elements `x ∈ W` such that `x⁻¹ s x s⁻¹ ∈ H` for all `s ∈ S`. -/
def fixSet (W H S : Subgroup G) : Set G := {x | x ∈ W ∧ ∀ s ∈ S, dsp x s ∈ H}

/-- The number of cosets `xH` with `x ∈ fixSet W H S`. -/
def nfix (W H S : Subgroup G) : ℕ := cnt (fixSet W H S) H

/-- The conjugate `x H x⁻¹`. -/
def conjS (x : G) (H : Subgroup G) : Subgroup G := H.comap (MulAut.conj x⁻¹).toMonoidHom

@[simp] theorem mem_conjS {x y : G} {H : Subgroup G} : y ∈ conjS x H ↔ x⁻¹ * y * x ∈ H := by
  simp [conjS]

theorem dsp_mul (z x s : G) : dsp (z * x) s = x⁻¹ * dsp z s * x * dsp x s := by
  simp only [dsp]; group

variable {W H S N : Subgroup G} {x y z s : G}

theorem mul_mem_fixSet (hx : x ∈ fixSet W H S) (hz : z ∈ W) :
    z * x ∈ fixSet W H S ↔ ∀ s ∈ S, dsp z s ∈ conjS x H := by
  simp only [fixSet, Set.mem_ofPred_eq, mem_conjS, dsp_mul]
  exact ⟨fun h s hs => (mul_mem_cancel_right (hx.2 s hs)).1 (h.2 s hs),
    fun h => ⟨mul_mem hz hx.1, fun s hs => mul_mem (h s hs) (hx.2 s hs)⟩⟩

/-- `S` normalizes `H`. -/
def Stable (S H : Subgroup G) : Prop := ∀ s ∈ S, ∀ h ∈ H, s * h * s⁻¹ ∈ H

theorem stable_of_le (h : S ≤ H) : Stable S H := fun _ hs _ hh =>
  mul_mem (mul_mem (h hs) hh) (inv_mem (h hs))

theorem stable_conjS (hS : Stable S H) (hx : x ∈ fixSet W H S) : Stable S (conjS x H) := by
  intro s hs h hh
  rw [mem_conjS] at hh ⊢
  have e : x⁻¹ * (s * h * s⁻¹) * x = dsp x s * (s * (x⁻¹ * h * x) * s⁻¹) * (dsp x s)⁻¹ := by
    simp only [dsp]; group
  rw [e]; exact mul_mem (mul_mem (hx.2 s hs) (hS s hs _ hh)) (inv_mem (hx.2 s hs))

theorem conjS_conjS (z x : G) (H : Subgroup G) : conjS z (conjS x H) = conjS (z * x) H := by
  ext y; simp [mul_assoc]

@[simp] theorem conjS_one (H : Subgroup G) : conjS 1 H = H := by ext y; simp

theorem one_mem_fixSet : (1 : G) ∈ fixSet W H S := ⟨one_mem _, fun s _ => by simp [dsp]⟩

theorem fixSet_mono {W' H' S' : Subgroup G} (hW : W ≤ W') (hH : H ≤ H') (hS : S' ≤ S) :
    fixSet W H S ⊆ fixSet W' H' S' := fun _ hx => ⟨hW hx.1, fun s hs => hH (hx.2 s (hS hs))⟩

/-- When `S ≤ H`, `fixSet` consists of the representatives of the cosets fixed by `S`. -/
theorem mem_fixSet_iff (h : S ≤ H) : x ∈ fixSet W H S ↔ x ∈ W ∧ ∀ s ∈ S, x⁻¹ * s * x ∈ H := by
  simp only [fixSet, Set.mem_ofPred_eq, dsp]
  exact and_congr_right fun _ => forall₂_congr fun s hs => mul_mem_cancel_right (inv_mem (h hs))

theorem cntLe_fixSet (h : H.relIndex W ≠ 0) : CntLe (fixSet W H S) H (H.relIndex W) :=
  cntLe_relIndex (fun _ hx => hx.1) h

theorem dsp_mem (hS : Stable S H) (hx : x ∈ H) (hs : s ∈ S) : dsp x s ∈ H := by
  simpa [dsp, mul_assoc] using mul_mem (inv_mem hx) (hS s hs x hx)

/-- The fixed cosets inside `N x H`. -/
theorem cntLe_fiber (hS : Stable S H) (hN : N ≤ W) (hx : x ∈ fixSet W H S)
    (h : CntLe (fixSet N (conjS x H) S) (conjS x H) n) :
    CntLe {y ∈ fixSet W H S | ∃ z ∈ N, ∃ k ∈ H, y = z * x * k} H n := by
  classical
  let f : G → G := fun y => if hy : ∃ z ∈ N, ∃ k ∈ H, y = z * x * k then hy.choose else 1
  have hf : ∀ y ∈ {y ∈ fixSet W H S | ∃ z ∈ N, ∃ k ∈ H, y = z * x * k},
      f y ∈ N ∧ ∃ k ∈ H, y = f y * x * k := fun y hy => by
    have hy' := hy.2
    simp only [f, dite_eq_left hy']; exact hy'.choose_spec
  refine h.comap (one_mem (conjS x H)) f (fun y hy => ?_) fun y hy y' hy' e => ?_
  · obtain ⟨hz, k, hk, e⟩ := hf y hy
    refine ⟨hz, (mul_mem_fixSet hx (hN hz)).1 ⟨mul_mem (hN hz) hx.1, fun s hs => ?_⟩⟩
    have h1 := hy.1.2 s hs
    rw [e, dsp_mul, mul_mem_cancel_right (dsp_mem hS hk hs), mul_mem_cancel_right hk,
      mul_mem_cancel_left (inv_mem hk)] at h1
    exact h1
  · obtain ⟨-, k, hk, e1⟩ := hf y hy
    obtain ⟨-, k', hk', e2⟩ := hf y' hy'
    rw [SetLike.mem_coe, mem_conjS] at e
    rw [e1, e2]
    have : (f y * x * k)⁻¹ * (f y' * x * k') = k⁻¹ * (x⁻¹ * ((f y)⁻¹ * f y') * x) * k' := by group
    rw [this]; exact mul_mem (mul_mem (inv_mem hk) e) hk'

/-- `N` is normalized by `W`. -/
theorem mem_sup_of_stable {K : Subgroup G} (hK : Stable K N) {g : G} (hg : g ∈ N ⊔ K) :
    ∃ z ∈ N, ∃ k ∈ K, g = z * k := by
  let T : Subgroup G :=
    { carrier := {g | ∃ z ∈ N, ∃ k ∈ K, g = z * k}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨z, hz, k, hk, rfl⟩ ⟨z', hz', k', hk', rfl⟩
        exact ⟨z * (k * z' * k⁻¹), mul_mem hz (hK k hk z' hz'), k * k', mul_mem hk hk', by group⟩
      inv_mem' := by
        rintro _ ⟨z, hz, k, hk, rfl⟩
        exact ⟨k⁻¹ * z⁻¹ * k⁻¹⁻¹, hK _ (inv_mem hk) _ (inv_mem hz), k⁻¹, inv_mem hk, by group⟩ }
  exact (sup_le (fun z hz => ⟨z, hz, 1, one_mem _, by simp⟩)
    (fun k hk => ⟨1, one_mem _, k, hk, by simp⟩) : N ⊔ K ≤ T) hg

/-- **Decomposition along a normal subgroup.** If `N ≤ W` is normalized by `W` and `H ≤ W`,
the number of fixed cosets for `(W, H)` is at most that for `(W, N H)` times a bound for
`(N, x H x⁻¹)`, `x` running over fixed representatives. -/
theorem cntLe_fixSet_mul (hS : Stable S H) (hN : N ≤ W) (hW : Stable W N) (hH : H ≤ W)
    (h1 : CntLe (fixSet W (N ⊔ H) S) (N ⊔ H : Subgroup G) n)
    (h2 : ∀ x ∈ fixSet W H S, CntLe (fixSet N (conjS x H) S) (conjS x H) m) :
    CntLe (fixSet W H S) H (n * m) := by
  refine cntLe_mul (h1.of_subset (fixSet_mono le_rfl le_sup_right le_rfl) le_rfl) fun x hx => ?_
  refine (cntLe_fiber hS hN hx (h2 x hx)).of_subset (fun y hy => ⟨hy.1, ?_⟩) le_rfl
  obtain ⟨z, hz, k, hk, e⟩ := mem_sup_of_stable (fun s hs => hW s (hH hs)) hy.2
  refine ⟨x * z * x⁻¹, hW x hx.1 z hz, k, hk, ?_⟩
  rw [← mul_inv_cancel_left x y, e]; group

end

end LevelTheory
