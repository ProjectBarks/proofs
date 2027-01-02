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

public import SuperApproximation.Expansion.Reduction

/-!
# Regular subsets of a product

`pre k x` keeps the coordinates of `x` below `k`. `kids A i x` is the set of values of the
`i`-th coordinate on the elements of `A` that agree with `x` below `i`. `regularize` finds a
large subset of `S` in which `#(kids A i x)` depends only on `i`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- A subset of `s` with `d` elements. -/
def trim {α : Type*} (s : Finset α) (d : ℕ) : Finset α :=
  if h : d ≤ #s then (exists_subset_card_eq h).choose else s

theorem trim_subset {α : Type*} (s : Finset α) (d : ℕ) : trim s d ⊆ s := by
  unfold trim; split_ifs with h
  exacts [(exists_subset_card_eq h).choose_spec.1, subset_rfl]

theorem card_trim {α : Type*} {s : Finset α} {d : ℕ} (h : d ≤ #s) : #(trim s d) = d := by
  rw [trim, dite_eq_left h]; exact (exists_subset_card_eq h).choose_spec.2

/-- Some fiber of a map into `range r` carries at least a `1/r` share. -/
theorem exists_heavy_class {α : Type*} (s : Finset α) (c : α → ℕ) {r : ℕ} (hr : 0 < r)
    (hc : ∀ a ∈ s, c a < r) : ∃ j < r, #s ≤ r * #{a ∈ s | c a = j} := by
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range r) (fun j => #{a ∈ s | c a = j})
    ⟨0, mem_range.2 hr⟩
  refine ⟨j, mem_range.1 hj, ?_⟩
  rw [card_eq_sum_card_fiberwise (f := c) (t := range r) fun a ha => mem_range.2 (hc a ha)]
  simpa using sum_le_card_nsmul (range r) _ _ hmax

variable {n : ℕ} {G : Fin n → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]

/-- Keep the coordinates below `k`. -/
def pre (k : ℕ) (x : ∀ i, G i) : ∀ i, G i := fun i => if (i : ℕ) < k then x i else 1

theorem pre_mul (k : ℕ) (x y : ∀ i, G i) : pre k (x * y) = pre k x * pre k y := by
  funext i; by_cases h : (i : ℕ) < k <;> simp [pre, h]

theorem pre_inv (k : ℕ) (x : ∀ i, G i) : pre k x⁻¹ = (pre k x)⁻¹ := by
  funext i; by_cases h : (i : ℕ) < k <;> simp [pre, h]

theorem pre_zero (x : ∀ i, G i) : pre 0 x = 1 := by funext i; simp [pre]

theorem pre_of_le {k : ℕ} (hk : n ≤ k) (x : ∀ i, G i) : pre k x = x := by
  funext i; exact ite_eq_left (lt_of_lt_of_le i.2 hk)

theorem pre_pre {j k : ℕ} (h : j ≤ k) (x : ∀ i, G i) : pre j (pre k x) = pre j x := by
  funext i; unfold pre
  by_cases h1 : (i : ℕ) < j
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (lt_of_lt_of_le h1 h)]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem pre_apply_self (i : Fin n) (x : ∀ i, G i) : pre (i + 1) x i = x i :=
  ite_eq_left (Nat.lt_succ_self _)

theorem pre_succ_eq_iff (i : Fin n) (x y : ∀ i, G i) :
    pre (i + 1) x = pre (i + 1) y ↔ pre i x = pre i y ∧ x i = y i := by
  constructor
  · intro h
    refine ⟨by rw [← pre_pre (Nat.le_succ _) x, h, pre_pre (Nat.le_succ _)], ?_⟩
    rw [← pre_apply_self i x, h, pre_apply_self]
  · rintro ⟨h1, h2⟩
    funext j
    rcases lt_trichotomy (j : ℕ) i with h | h | h
    · have := congrFun h1 j
      simp only [pre, ite_eq_left h] at this
      simp only [pre, ite_eq_left (Nat.lt_succ_of_lt h), this]
    · obtain rfl := Fin.ext h
      rw [pre_apply_self, pre_apply_self, h2]
    · have : ¬ (j : ℕ) < i + 1 := by omega
      simp only [pre, ite_eq_right this]

/-- The elements of `A` that agree with `x` below `k`. -/
def fib (A : Finset (∀ i, G i)) (k : ℕ) (x : ∀ i, G i) : Finset (∀ i, G i) :=
  {y ∈ A | pre k y = pre k x}

theorem mem_fib {A : Finset (∀ i, G i)} {k : ℕ} {x y : ∀ i, G i} :
    y ∈ fib A k x ↔ y ∈ A ∧ pre k y = pre k x := mem_filter

/-- The values of the `i`-th coordinate below the prefix of `x`. -/
def kids (A : Finset (∀ i, G i)) (i : Fin n) (x : ∀ i, G i) : Finset (G i) :=
  (fib A i x).image fun y => y i

theorem mem_kids {A : Finset (∀ i, G i)} {i : Fin n} {x : ∀ i, G i} {c : G i} :
    c ∈ kids A i x ↔ ∃ y ∈ A, pre i y = pre i x ∧ y i = c := by
  simp [kids, mem_fib, and_assoc]

theorem kids_congr {A : Finset (∀ i, G i)} {i : Fin n} {x y : ∀ i, G i}
    (h : pre i x = pre i y) : kids A i x = kids A i y := by
  simp only [kids, fib, h]

theorem self_mem_kids {A : Finset (∀ i, G i)} (i : Fin n) {x : ∀ i, G i} (hx : x ∈ A) :
    x i ∈ kids A i x := mem_kids.2 ⟨x, hx, rfl, rfl⟩

/-- Every node of level `i` has `D i` children. -/
def Regular (A : Finset (∀ i, G i)) (D : Fin n → ℕ) : Prop :=
  ∀ i, ∀ x ∈ A, #(kids A i x) = D i

/-- Counting a union of fibers of equal size. -/
theorem card_eq_mul_of_fib {A : Finset (∀ i, G i)} {k N : ℕ}
    (h : ∀ x ∈ A, #(fib A k x) = N) : #A = #(A.image (pre k)) * N := by
  rw [card_eq_sum_card_image (pre k) A, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
  exact h x hx

theorem card_image_fib (A : Finset (∀ i, G i)) (i : Fin n) (x : ∀ i, G i) :
    #((fib A i x).image (pre (i + 1))) = #(kids A i x) := by
  have : kids A i x = ((fib A i x).image (pre (i + 1))).image fun y => y i := by
    rw [kids, image_image]
    exact image_congr fun y _ => (pre_apply_self i y).symm
  rw [this]
  refine (card_image_of_injOn ?_).symm
  intro a ha b hb hab
  obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
  obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
  simp only [pre_apply_self] at hab
  exact (pre_succ_eq_iff i a b).2 ⟨(mem_fib.1 ha').2.trans (mem_fib.1 hb').2.symm, hab⟩

theorem fib_fib {A : Finset (∀ i, G i)} {j k : ℕ} (h : j ≤ k) {x y : ∀ i, G i}
    (hy : pre j y = pre j x) : fib (fib A j x) k y = fib A k y := by
  ext z
  simp only [mem_fib]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h' => ⟨⟨h'.1, ?_⟩, h'.2⟩⟩
  rw [← pre_pre h z, h'.2, pre_pre h, hy]

theorem card_fib_eq {A : Finset (∀ i, G i)} (i : Fin n) {N : ℕ}
    (h : ∀ x ∈ A, #(fib A (i + 1) x) = N) (x : ∀ i, G i) :
    #(fib A i x) = #(kids A i x) * N := by
  rw [← card_image_fib]
  refine card_eq_mul_of_fib fun y hy => ?_
  rw [fib_fib (Nat.le_succ _) (mem_fib.1 hy).2]
  exact h y (mem_fib.1 hy).1

/-- Split off the factor `k` in a product over the indices from `k` on. -/
theorem prod_from_succ {M : Type*} [CommMonoid M] (f : Fin n → M) {k : ℕ} (hk : k < n) :
    (∏ i : Fin n, if k ≤ (i : ℕ) then f i else 1) =
      f ⟨k, hk⟩ * ∏ i : Fin n, if k + 1 ≤ (i : ℕ) then f i else 1 := by
  rw [← mul_prod_erase univ _ (mem_univ (⟨k, hk⟩ : Fin n)),
    ← mul_prod_erase univ (fun i : Fin n => if k + 1 ≤ (i : ℕ) then f i else 1)
      (mem_univ (⟨k, hk⟩ : Fin n))]
  simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, one_mul]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have : (i : ℕ) ≠ k := fun h => (ne_of_mem_erase hi) (Fin.ext h)
  have : k ≤ (i : ℕ) ↔ k + 1 ≤ (i : ℕ) := by omega
  simp only [this]

theorem Regular.card_eq {A : Finset (∀ i, G i)} {D : Fin n → ℕ} (hR : Regular A D)
    (hA : A.Nonempty) : #A = ∏ i, D i := by
  have key : ∀ k ≤ n, ∀ x ∈ A, #(fib A k x) = ∏ i : Fin n, if k ≤ (i : ℕ) then D i else 1 := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      intro x hx
      rw [prod_eq_one fun i _ => ite_eq_right (not_le.2 i.2)]
      rw [card_eq_one]
      exact ⟨x, by ext y; simp only [mem_fib, pre_of_le le_rfl, mem_singleton]
                   exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩⟩
    | of_succ k hk ih =>
      intro x hx
      rw [card_fib_eq ⟨k, hk⟩ ih, hR ⟨k, hk⟩ x hx, prod_from_succ D hk]
  obtain ⟨x, hx⟩ := hA
  have := key 0 (Nat.zero_le _) x hx
  have e : fib A 0 x = A := filter_true_of_mem fun y _ => by rw [pre_zero, pre_zero]
  rw [e] at this
  simpa using this

/-- The number of dyadic size classes of nonempty subsets of `G i`. -/
def ncls (G : Fin n → Type) [∀ i, Fintype (G i)] (i : Fin n) : ℕ :=
  Nat.log 2 (Fintype.card (G i)) + 1

/-- One level of regularization. -/
theorem regularize_step (i : Fin n) {B : Finset (∀ i, G i)} (hB : B.Nonempty) {N : ℕ}
    (hN : ∀ x ∈ B, #(fib B (i + 1) x) = N) {t : ℝ} (ht : 1 ≤ t) :
    ∃ A ⊆ B, A.Nonempty ∧ ∃ d : ℕ, (d = 1 ∨ t ≤ d) ∧ (∀ x ∈ A, #(kids A i x) = d) ∧
      (∀ x ∈ A, fib A (i + 1) x = fib B (i + 1) x) ∧ (#B : ℝ) ≤ 2 * ncls G i * t * #A := by
  set P := B.image (pre (i + 1)) with hP
  set ch : (∀ i, G i) → Finset (∀ i, G i) := fun q => {p ∈ P | pre i p = pre i q} with hch
  have hchB : ∀ x, ch x = (fib B i x).image (pre (i + 1)) := fun x => by
    ext p
    simp only [hch, hP, mem_filter, mem_image, mem_fib]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      rw [pre_pre (Nat.le_succ _)] at h
      exact ⟨y, ⟨hy, h⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by rw [pre_pre (Nat.le_succ _), h]⟩
  have hcard : ∀ x, #(ch x) = #(kids B i x) := fun x => by rw [hchB, card_image_fib]
  have hpos : ∀ p ∈ P, 0 < #(ch p) := fun p hp =>
    card_pos.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩
  have hcls : ∀ p ∈ P, Nat.log 2 #(ch p) < ncls G i := fun p _ => by
    rw [hcard]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (card_le_univ _))
  obtain ⟨j, -, hj⟩ := exists_heavy_class P (fun p => Nat.log 2 #(ch p)) (Nat.succ_pos _) hcls
  set Q := {p ∈ P | Nat.log 2 #(ch p) = j} with hQ
  have hPne : P.Nonempty := hB.image _
  have hQne : Q.Nonempty := by
    rw [← card_pos]
    by_contra h
    rw [Nat.not_lt, Nat.le_zero] at h
    rw [h, mul_zero] at hj
    exact absurd hPne.card_pos (by omega)
  have hlo : ∀ p ∈ Q, 2 ^ j ≤ #(ch p) := fun p hp => by
    rw [← (mem_filter.1 hp).2]; exact Nat.pow_log_le_self 2 (hpos p (mem_filter.1 hp).1).ne'
  have hhi : ∀ p ∈ Q, #(ch p) ≤ 2 * 2 ^ j := fun p hp => by
    rw [← (mem_filter.1 hp).2, ← pow_succ']
    exact (Nat.lt_pow_succ_log_self one_lt_two _).le
  obtain ⟨d, hd1, hdj, hd, hdloss⟩ : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 ^ j ∧ (d = 1 ∨ t ≤ d) ∧
      ((2 ^ j : ℕ) : ℝ) ≤ t * d := by
    by_cases h : t ≤ ((2 ^ j : ℕ) : ℝ)
    · exact ⟨2 ^ j, Nat.one_le_two_pow, le_rfl, Or.inr h,
        le_mul_of_one_le_left (Nat.cast_nonneg _) ht⟩
    · exact ⟨1, le_rfl, Nat.one_le_two_pow, Or.inl rfl, by simpa using (not_le.1 h).le⟩
  set R := Q.biUnion fun q => trim (ch q) d with hR
  have hchq : ∀ p q, pre i p = pre i q → ch p = ch q := fun p q h => by simp only [hch, h]
  have hRQ : R ⊆ Q := by
    intro p hp
    obtain ⟨q, hq, hp⟩ := mem_biUnion.1 hp
    obtain ⟨hpP, hpq⟩ := mem_filter.1 (trim_subset _ _ hp)
    exact mem_filter.2 ⟨hpP, by rw [hchq p q hpq]; exact (mem_filter.1 hq).2⟩
  have hRch : ∀ q ∈ Q, {p ∈ R | pre i p = pre i q} = trim (ch q) d := fun q hq => by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp, hpq⟩
      obtain ⟨q', -, hp⟩ := mem_biUnion.1 hp
      have := (mem_filter.1 (trim_subset _ _ hp)).2
      rwa [hchq q' q (this.symm.trans hpq)] at hp
    · intro hp
      exact ⟨mem_biUnion.2 ⟨q, hq, hp⟩, (mem_filter.1 (trim_subset _ _ hp)).2⟩
  have hRd : ∀ q ∈ Q, #(trim (ch q) d) = d := fun q hq => card_trim (hdj.trans (hlo q hq))
  set A := {x ∈ B | pre (i + 1) x ∈ R} with hA
  have hAB : A ⊆ B := filter_subset _ _
  have himg : A.image (pre (i + 1)) = R := by
    ext p
    constructor
    · intro hp; obtain ⟨x, hx, rfl⟩ := mem_image.1 hp; exact (mem_filter.1 hx).2
    · intro hp
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_filter.1 (hRQ hp)).1
      exact mem_image.2 ⟨x, mem_filter.2 ⟨hx, hp⟩, rfl⟩
  have hfib : ∀ x ∈ A, fib A (i + 1) x = fib B (i + 1) x := fun x hx => by
    ext y
    simp only [mem_fib, hA, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ (mem_filter.1 hx).2⟩, h.2⟩⟩
  have hAne : A.Nonempty := by
    obtain ⟨q, hq⟩ := hQne
    have : (trim (ch q) d).Nonempty := card_pos.1 (by rw [hRd q hq]; exact hd1)
    obtain ⟨p, hp⟩ := this
    have : (A.image (pre (i + 1))).Nonempty := ⟨p, himg ▸ mem_biUnion.2 ⟨q, hq, hp⟩⟩
    exact image_nonempty.1 this
  refine ⟨A, hAB, hAne, d, hd, fun x hx => ?_, hfib, ?_⟩
  · have hxQ := hRQ (mem_filter.1 hx).2
    rw [← card_image_fib, ← hRd _ hxQ, ← hRch _ hxQ, ← himg, pre_pre (Nat.le_succ _)]
    congr 1
    ext p
    simp only [mem_image, mem_filter, mem_fib]
    constructor
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by rw [pre_pre (Nat.le_succ _), h]⟩
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      rw [pre_pre (Nat.le_succ _)] at h
      exact ⟨y, ⟨hy, h⟩, rfl⟩
  · -- compare `#Q` and `#R`
    have hQR : #Q * d ≤ 2 * 2 ^ j * #R := by
      have e1 : #Q * d = ∑ q ∈ Q, #({p ∈ R | pre i p = pre i q}) := by
        rw [sum_congr rfl fun q hq => by rw [hRch q hq, hRd q hq], sum_const, smul_eq_mul]
      have e2 : ∑ q ∈ Q, #({p ∈ R | pre i p = pre i q}) =
          ∑ p ∈ R, #({q ∈ Q | pre i p = pre i q}) := by
        simp only [card_filter]; exact sum_comm
      rw [e1, e2, mul_comm, ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => le_trans (card_le_card fun q hq => ?_)
        (hhi p (hRQ hp))
      obtain ⟨hq, h⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨(mem_filter.1 hq).1, h.symm⟩
    have hQR' : (#Q : ℝ) ≤ 2 * t * #R := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
      have h1 : (#Q : ℝ) * d ≤ 2 * ((2 ^ j : ℕ) : ℝ) * #R := by exact_mod_cast hQR
      refine le_of_mul_le_mul_right ?_ hd0
      calc (#Q : ℝ) * d ≤ _ := h1
        _ ≤ 2 * (t * d) * #R := by gcongr
        _ = _ := by ring
    rw [card_eq_mul_of_fib hN, card_eq_mul_of_fib (A := A) (k := i + 1) (N := N)
      fun x hx => by rw [hfib x hx]; exact hN x (hAB hx), himg, ← hP]
    have hj' : (#P : ℝ) ≤ ncls G i * #Q := by exact_mod_cast hj
    push_cast
    calc (#P : ℝ) * N ≤ ncls G i * (2 * t * #R) * N := by
          gcongr; exact hj'.trans (by gcongr)
      _ = _ := by ring

/-- **Regularization.** Every nonempty `S` has a nonempty regular subset `A` whose degrees are
`1` or at least `t i`, losing at each level a factor `2 * ncls G i * t i`. -/
theorem regularize {S : Finset (∀ i, G i)} (hS : S.Nonempty) (t : Fin n → ℝ)
    (ht : ∀ i, 1 ≤ t i) :
    ∃ A ⊆ S, A.Nonempty ∧ ∃ D : Fin n → ℕ, Regular A D ∧ (∀ i, D i = 1 ∨ t i ≤ D i) ∧
      (#S : ℝ) ≤ (∏ i, 2 * ncls G i * t i) * #A := by
  suffices key : ∀ k ≤ n, ∃ A ⊆ S, A.Nonempty ∧ ∃ (D : Fin n → ℕ) (N : ℕ),
      (∀ x ∈ A, #(fib A k x) = N) ∧ (∀ i : Fin n, k ≤ i → ∀ x ∈ A, #(kids A i x) = D i) ∧
      (∀ i : Fin n, k ≤ i → D i = 1 ∨ t i ≤ D i) ∧
      (#S : ℝ) ≤ (∏ i : Fin n, if k ≤ (i : ℕ) then 2 * ncls G i * t i else 1) * #A by
    obtain ⟨A, hAS, hA, D, N, -, h1, h2, h3⟩ := key 0 (Nat.zero_le _)
    exact ⟨A, hAS, hA, D, fun i => h1 i (Nat.zero_le _), fun i => h2 i (Nat.zero_le _),
      by simpa using h3⟩
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self =>
    refine ⟨S, subset_rfl, hS, fun _ => 1, 1, fun x hx => ?_,
      fun i hi => absurd hi (not_le.2 i.2), fun i hi => absurd hi (not_le.2 i.2), ?_⟩
    · rw [card_eq_one]
      exact ⟨x, by ext y; simp only [mem_fib, pre_of_le le_rfl, mem_singleton]
                   exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩⟩
    · rw [prod_eq_one fun i _ => ite_eq_right (not_le.2 i.2), one_mul]
  | of_succ k hk ih =>
    obtain ⟨B, hBS, hB, D, N, hN, h1, h2, h3⟩ := ih
    set i : Fin n := ⟨k, hk⟩ with hi
    obtain ⟨A, hAB, hA, d, hd, hdk, hfib, hloss⟩ := regularize_step i hB hN (ht i)
    have hfib' : ∀ j, k + 1 ≤ j → ∀ x ∈ A, fib A j x = fib B j x := fun j hj x hx => by
      rw [← fib_fib hj (rfl : pre (k + 1) x = pre (k + 1) x),
        ← fib_fib (A := B) hj (rfl : pre (k + 1) x = pre (k + 1) x)]
      exact congrArg (fun C => fib C j x) (hfib x hx)
    refine ⟨A, hAB.trans hBS, hA, Function.update D i d, d * N, fun x hx => ?_,
      fun l hl x hx => ?_, fun l hl => ?_, ?_⟩
    · rw [card_fib_eq i (N := N) (fun y hy => by rw [hfib y hy]; exact hN y (hAB hy)), hdk x hx]
    · by_cases hli : l = i
      · subst hli; rw [Function.update_self]; exact hdk x hx
      · have hl' : k + 1 ≤ l := by
          have : (l : ℕ) ≠ k := fun h => hli (Fin.ext h)
          omega
        rw [Function.update_of_ne hli, kids, hfib' l hl' x hx]
        exact h1 l hl' x (hAB hx)
    · by_cases hli : l = i
      · subst hli; rwa [Function.update_self]
      · have hl' : k + 1 ≤ l := by
          have : (l : ℕ) ≠ k := fun h => hli (Fin.ext h)
          omega
        rw [Function.update_of_ne hli]; exact h2 l hl'
    · rw [prod_from_succ (fun i => 2 * ncls G i * t i) hk, mul_comm (2 * (ncls G i : ℝ) * t i),
        mul_assoc]
      refine h3.trans (mul_le_mul_of_nonneg_left hloss (prod_nonneg fun l _ => ?_))
      have := ht l
      split_ifs <;> positivity

end

end Expansion
