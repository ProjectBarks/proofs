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

public import SuperApproximation.Shared.Definitions

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-! # Sums of differences of products of fixed degree -/

variable {R : Type*} [CommRing R]

/-- A product of `n` elements of `A`. -/
def Mono (A : Set R) (n : ℕ) (x : R) : Prop :=
  ∃ a : Fin n → R, (∀ j, a j ∈ A) ∧ x = ∏ j, a j

/-- A sum of at most `m` differences of products of `n` elements of `A`. -/
def Ex (A : Set R) (n m : ℕ) (x : R) : Prop :=
  ∃ L : List (R × R), L.length ≤ m ∧ (∀ t ∈ L, Mono A n t.1 ∧ Mono A n t.2) ∧
    x = (L.map fun t => t.1 - t.2).sum

variable {A : Set R} {n n' m m' : ℕ} {x y : R}

namespace Mono

theorem of_mem (h : x ∈ A) : Mono A 1 x := ⟨fun _ => x, fun _ => h, by simp⟩
theorem mul (h : Mono A n x) (h' : Mono A n' y) : Mono A (n + n') (x * y) := by
  obtain ⟨a, ha, rfl⟩ := h; obtain ⟨b, hb, rfl⟩ := h'
  exact ⟨Fin.append a b, fun j => Fin.addCases (fun j => by simpa using ha j)
    (fun j => by simpa using hb j) j, by simp [Fin.prod_univ_add]⟩

end Mono

namespace Ex

theorem zero : Ex A n m 0 := ⟨[], by simp, by simp, by simp⟩
theorem diff (h : Mono A n x) (h' : Mono A n y) : Ex A n 1 (x - y) := ⟨[(x, y)], by simp, by simp [h, h'], by simp⟩
theorem of_mem (h : x ∈ A) (h' : y ∈ A) : Ex A 1 1 (x - y) := diff (Mono.of_mem h) (Mono.of_mem h')
theorem le (h : Ex A n m x) (hm : m ≤ m') : Ex A n m' x :=
  let ⟨L, h1, h2⟩ := h; ⟨L, h1.trans hm, h2⟩
theorem cast (h : Ex A n m x) (hn : n = n') (hm : m ≤ m') : Ex A n' m' x := hn ▸ h.le hm
theorem congr (h : Ex A n m x) (e : x = y) : Ex A n m y := e ▸ h
theorem add (h : Ex A n m x) (h' : Ex A n m' y) : Ex A n (m + m') (x + y) := by
  obtain ⟨L, h1, h2, rfl⟩ := h; obtain ⟨L', h1', h2', rfl⟩ := h'
  exact ⟨L ++ L', by simp; omega, fun t ht => (List.mem_append.1 ht).elim (h2 t) (h2' t), by simp⟩
theorem neg (h : Ex A n m x) : Ex A n m (-x) := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  refine ⟨L.map Prod.swap, by simpa using h1, fun t ht => ?_, ?_⟩
  · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht; exact (h2 t ht').symm
  · clear h1 h2
    induction L with
    | nil => simp
    | cons t L ih => simp only [List.map_cons, List.sum_cons, Prod.swap, ← ih]; ring
theorem sub (h : Ex A n m x) (h' : Ex A n m' y) : Ex A n (m + m') (x - y) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : Mono A n x) (h' : Ex A n' m y) : Ex A (n + n') m (x * y) := by
  obtain ⟨L, h1, h2, rfl⟩ := h'
  refine ⟨L.map fun t => (x * t.1, x * t.2), by simpa using h1, fun t ht => ?_, ?_⟩
  · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht; exact ⟨h.mul (h2 t ht').1, h.mul (h2 t ht').2⟩
  · rw [← List.sum_map_mul_left, List.map_map]
    congr 2; funext t; simp [mul_sub]
theorem mul (h : Ex A n m x) (h' : Ex A n' m' y) : Ex A (n + n') (2 * m * m') (x * y) := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  have : Ex A (n + n') (2 * L.length * m') ((L.map fun t => t.1 - t.2).sum * y) := by
    clear h1
    induction L with
    | nil => simpa using zero
    | cons t L ih =>
      have ht := h2 t (by simp)
      have := ((smul ht.1 h').sub (smul ht.2 h')).add (ih fun t ht => h2 t (by simp [ht]))
      refine (this.congr ?_).le (le_of_eq (by simp; ring))
      simp; ring
  exact this.le (by gcongr)
theorem ite (P : Prop) [Decidable P] (h : Ex A n m x) : Ex A n m (if P then x else 0) := by
  split_ifs
  · exact h
  · exact zero
theorem sum {ι : Type*} (t : Finset ι) (f : ι → R) (h : ∀ i ∈ t, Ex A n m (f i)) :
    Ex A n (#t * m) (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm (#t * m)]
    exact (h i (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
theorem fsum {ι : Type*} [Fintype ι] (f : ι → R) (h : ∀ i, Ex A n m (f i)) :
    Ex A n (Fintype.card ι * m) (∑ i, f i) := sum univ f fun i _ => h i

/-- A nonempty product. -/
theorem prod {k : ℕ} (f : Fin (k + 1) → R) (d w : Fin (k + 1) → ℕ)
    (h : ∀ j, Ex A (d j) (w j) (f j)) : Ex A (∑ j, d j) (2 ^ k * ∏ j, w j) (∏ j, f j) := by
  induction k with
  | zero => simpa using h 0
  | succ k ih =>
    rw [Fin.prod_univ_succ f, Fin.prod_univ_succ w, Fin.sum_univ_succ d]
    rw [show 2 ^ (k + 1) * (w 0 * ∏ j : Fin (k+1), w j.succ) =
      2 * w 0 * (2 ^ k * ∏ j : Fin (k+1), w j.succ) by ring]
    exact (h 0).mul (ih _ _ _ fun j => h j.succ)

/-- The complexity of a determinant. -/
def detW {k : ℕ} (w : Fin (k + 1) → ℕ) : ℕ := (k + 1).factorial * (2 ^ k * ∏ j, w j)

/-- Determinants. -/
theorem det {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (d w : Fin (k + 1) → ℕ)
    (h : ∀ i j, Ex A (d j) (w j) (M i j)) : Ex A (∑ j, d j) (detW w) M.det := by
  have := fsum (fun σ : Equiv.Perm (Fin (k + 1)) => Equiv.Perm.sign σ • ∏ j, M (σ j) j) fun σ => by
    have := prod _ d w fun j => h (σ j) j
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · simpa using this
    · simpa using this.neg
  rw [Matrix.det_apply]
  simpa [Fintype.card_perm, detW] using this

theorem map {S : Type*} [CommRing S] (f : R →+* S) (h : Ex A n m x) : Ex (f '' A) n m (f x) := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  have hm : ∀ x, Mono A n x → Mono (f '' A) n (f x) := by
    rintro x ⟨a, ha, rfl⟩; exact ⟨fun j => f (a j), fun j => ⟨_, ha j, rfl⟩, by simp⟩
  refine ⟨L.map fun t => (f t.1, f t.2), by simpa using h1, fun t ht => ?_, ?_⟩
  · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht; exact ⟨hm _ (h2 t ht').1, hm _ (h2 t ht').2⟩
  · rw [map_list_sum, List.map_map, List.map_map]; congr 2; funext t; simp

theorem pad {u : List R} (hu : u.length ≤ m) (h : ∀ a ∈ u, Mono A n a) {a₀ : R} (h₀ : Mono A n a₀) :
    u.sum + (m - u.length) • a₀ ∈ Shared.sumProd A n m := by
  let w := u ++ List.replicate (m - u.length) a₀
  have hw : w.length = m := by simp [w]; omega
  have hw' : ∀ a ∈ w, Mono A n a := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact h a ha
    · rwa [List.eq_of_mem_replicate ha]
  choose a ha e using fun i : Fin m => hw' (w.get (i.cast hw.symm)) (List.get_mem _ _)
  refine ⟨a, ha, ?_⟩
  simp only [← e]
  have : ∑ i : Fin m, w.get (i.cast hw.symm) = w.sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp [hw]) (by simp)
  rw [this]; simp [w]

/-- A difference of two elements of `sumProd`. -/
theorem toSumProd (h : Ex A n m x) (hA : A.Nonempty) :
    ∃ a ∈ Shared.sumProd A n m, ∃ a' ∈ Shared.sumProd A n m, x = a - a' := by
  obtain ⟨a₀, ha₀⟩ := hA
  have h₀ : Mono A n (∏ _j : Fin n, a₀) := ⟨_, fun _ => ha₀, rfl⟩
  obtain ⟨L, h1, h2, rfl⟩ := h
  refine ⟨_, pad (u := L.map Prod.fst) (by simpa using h1)
      (fun a ha => by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha; exact (h2 t ht).1) h₀,
    _, pad (u := L.map Prod.snd) (by simpa using h1)
      (fun a ha => by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha; exact (h2 t ht).2) h₀, ?_⟩
  simp only [List.length_map, add_sub_add_right_eq_sub]
  clear h1 h2
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

end Ex

end

end SumProduct
