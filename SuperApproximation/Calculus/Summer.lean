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

public import SuperApproximation.Calculus.Fill
public import SuperApproximation.Calculus.Linearize

/-!
# Exact sums in a system of components and common shifts

A `Sys.Summer S N` is the exact-sum operation `𝔖`: its value at `y₁, …, y_N` has logarithm
`D ∑ log y_j` modulo `p^m L` at every component. `W.diff c y` is `𝔖(c₁∘y₁, …)`, whose
logarithm is `D ∑ (Ad c_j - 1) log y_j`.
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Shared LieLat

noncomputable section

section Scale
variable {p d : ℕ} [hp : Fact p.Prime]

/-- `D` divides `p^κ` in `ℤ_p`. -/
def DvdPow (p : ℕ) [Fact p.Prime] (D : ℤ) (κ : ℕ) : Prop :=
  ∃ r : ℤ_[p], (D : ℤ_[p]) * r = (p : ℤ_[p]) ^ κ

theorem exists_dvdPow {D : ℕ} (hD : 0 < D) : ∃ κ : ℕ, DvdPow p D κ := by
  obtain ⟨κ, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD.ne' p hp.out.ne_one
  have hc : IsUnit (u : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _)
      (not_lt.1 fun h => hu (PadicInt.norm_natCast_lt_one_iff.1 h))
  obtain ⟨w, hw⟩ := hc.exists_right_inv
  refine ⟨κ, w, ?_⟩
  push_cast
  rw [mul_assoc, hw, mul_one]

theorem DvdPow.pow {D : ℤ} {κ : ℕ} (h : DvdPow p D κ) (n : ℕ) : DvdPow p (D ^ n) (κ * n) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r ^ n, by rw [Int.cast_pow, ← mul_pow, hr, pow_mul]⟩

theorem DvdPow.mul {D D' : ℤ} {κ κ' : ℕ} (h : DvdPow p D κ) (h' : DvdPow p D' κ') :
    DvdPow p (D * D') (κ + κ') := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  exact ⟨r * r', by rw [Int.cast_mul, mul_mul_mul_comm, hr, hr', pow_add]⟩

/-- Divide by `D` at the cost of `κ`. -/
theorem DvdPow.div {D : ℤ} {κ : ℕ} (h : DvdPow p D κ) {M : LieLat p d} {i : ℤ} {t : PMat p d}
    (ht : t ∈ M.F (i + κ)) : ∃ t' ∈ M.F i, D • t' = t := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r • sc (-κ) t, F_psmul (sc_mem' ht (by omega)) r, ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℤ_[p], smul_smul, hr, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    ← sc_nat, sc_sc_neg]

namespace LieLat
variable {M : LieLat p d} {J : Type*} [Fintype J] {Φ : (J → PMat p d) → PMat p d}
  {s χ e : ℤ} {D : ℤ} {κ : ℕ}

omit [Fintype J] in
theorem GenMod.zsmul (h : M.GenMod Φ s χ e) (hD : DvdPow p D κ) :
    M.GenMod (fun z => D • Φ z) s (χ + κ) e := fun t ht => by
  obtain ⟨t', ht', rfl⟩ := hD.div (i := s + χ) (by rwa [add_assoc])
  obtain ⟨z, hz, hd⟩ := h t' ht'
  exact ⟨z, hz, by rw [← smul_sub]; exact zsmul_mem hd D⟩

omit [Fintype J] in
theorem Gen.zsmul (h : M.Gen Φ s χ) (hD : DvdPow p D κ) :
    M.Gen (fun z => D • Φ z) s (χ + κ) := fun t ht => by
  obtain ⟨t', ht', rfl⟩ := hD.div (i := s + χ) (by rwa [add_assoc])
  obtain ⟨z, hz, rfl⟩ := h t' ht'
  exact ⟨z, hz, rfl⟩

theorem brSum_zsmul_left (f z : J → PMat p d) (D : ℤ) :
    brSum (fun j => D • f j) z = D • brSum f z := by
  simp only [brSum, br_zsmul_left, smul_sum]

theorem Gen.brSum_zsmul {f : J → PMat p d} (h : M.Gen (brSum f) s χ) (hD : DvdPow p D κ) :
    M.Gen (brSum fun j => D • f j) s (χ + κ) := by
  rw [show (brSum fun j => D • f j) = fun z => D • brSum f z from
    funext fun z => brSum_zsmul_left f z D]
  exact h.zsmul hD

end LieLat
end Scale

/-! ### The word -/

/-- An exact-sum word in `N` letters, accurate up to depth `k a`. -/
structure SumWord (N k : ℕ) where
  W : List (Fin N × Bool)
  D : ℕ
  a₀ : ℕ
  D_pos : 0 < D
  spec : ∀ (p d a : ℕ) [Fact p.Prime] (x : Fin N → PMat p d), a₀ ≤ a → (∀ i, Deep a (x i)) →
    Deep a (evalWord W x - 1) ∧
      Deep (k * a) (plog (evalWord W x) - (D : ℚ_[p]) • ∑ i, x i)

theorem nonempty_sumWord (N k : ℕ) : Nonempty (SumWord N k) := by
  obtain ⟨W, D, a₀, hD, h⟩ := exactSum N k
  exact ⟨⟨W, D, a₀, hD, h⟩⟩

/-- The value of a word in a group. -/
def wordVal {G : Type*} [Group G] {N : ℕ} (W : List (Fin N × Bool)) (y : Fin N → G) : G :=
  (W.map fun t => if t.2 then y t.1 else (y t.1)⁻¹).prod

theorem wordVal_mem {G : Type*} [Group G] {N : ℕ} (W : List (Fin N × Bool)) {H : Subgroup G}
    {y : Fin N → G} (hy : ∀ j, y j ∈ H) : wordVal W y ∈ H :=
  H.list_prod_mem fun g hg => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hg
    split_ifs
    exacts [hy _, inv_mem (hy _)]

theorem wordVal_mem_ball {G : Type*} [Group G] {N C : ℕ} (W : List (Fin N × Bool))
    {A : Set G} {y : Fin N → G} (hy : ∀ j, y j ∈ ball A C) :
    wordVal W y ∈ ball A (W.length * C) := by
  have := list_prod_mem_wordBall (W.map fun t => if t.2 then y t.1 else (y t.1)⁻¹) (A := A)
    (C := C) fun g hg => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hg
      split_ifs
      exacts [hy _, ball_inv (hy _)]
  rwa [List.length_map] at this

namespace Sys
variable {G ι : Type*} [Group G] {S : Sys G ι}

variable (S) in
/-- The exact-sum operation `𝔖` with `N` arguments. -/
structure Summer (N : ℕ) where
  sum : (Fin N → G) → G
  /-- The factor. -/
  D : ℤ
  /-- `D` divides `p^(κ i)`. -/
  κ : ι → ℕ
  dvd : ∀ i, DvdPow (S.p i) D (κ i)
  /-- The length of the word. -/
  len : ℕ
  mem : ∀ H : Subgroup G, ∀ y, (∀ j, y j ∈ H) → sum y ∈ H
  mem_ball : ∀ (A : Set G) (C : ℕ) y, (∀ j, y j ∈ ball A C) → sum y ∈ ball A (len * C)
  lg_sum : ∀ i y, (∀ j, y j ∈ S.H) →
    S.lg i (sum y) - D • ∑ j, S.lg i (y j) ∈ (S.lat i).F (S.m i)

theorem pexp_wordVal {N : ℕ} (W : List (Fin N × Bool)) {i : ι} {y : Fin N → G}
    (hy : ∀ j, y j ∈ S.H) :
    pexp (S.lg i (wordVal W y)) = evalWord W fun j => S.lg i (y j) := by
  induction W with
  | nil => simp [wordVal, evalWord, lg_one, pexp_zero]
  | cons t W ih =>
    have hW := wordVal_mem W hy
    have hg : (if t.2 then y t.1 else (y t.1)⁻¹) ∈ S.H := by
      split_ifs
      exacts [hy _, inv_mem (hy _)]
    rw [show wordVal (t :: W) y = (if t.2 then y t.1 else (y t.1)⁻¹) * wordVal W y from rfl,
      S.lg_mul i _ hg _ hW, pexp_lmul (dp_lg hg) (dp_lg hW), ih]
    simp only [evalWord, List.map_cons, List.prod_cons]
    split_ifs
    · rfl
    · rw [lg_inv (hy _)]

/-- The exact-sum operation of a system, from an exact-sum word. -/
def _root_.Calculus.SumWord.summer {N k : ℕ} (w : SumWord N k) (S : Sys G ι)
    (ha : ∀ i, (w.a₀ : ℤ) ≤ S.a i) (hm : ∀ i, S.m i + (S.lat i).c ≤ k * S.a i) :
    S.Summer N where
  sum := wordVal w.W
  D := w.D
  κ i := (exists_dvdPow (p := S.p i) w.D_pos).choose
  dvd i := (exists_dvdPow (p := S.p i) w.D_pos).choose_spec
  len := w.W.length
  mem _ _ := wordVal_mem w.W
  mem_ball _ _ _ := wordVal_mem_ball w.W
  lg_sum i y hy := by
    obtain ⟨a, ha'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ S.a i by
      have := two_le (S.base i); omega)
    have := ha i
    have hx : ∀ j, Deep a (S.lg i (y j)) := fun j =>
      deep_iff.2 (ha' ▸ F_dp (S.lg_mem i _ (hy j)))
    have h := deep_iff.1 (w.spec (S.p i) S.d a _ (by omega) hx).2
    rw [← pexp_wordVal w.W hy, plog_pexp (dp_lg (wordVal_mem _ hy)), Nat.cast_smul_eq_nsmul,
      ← natCast_zsmul] at h
    refine mem_F_of_dp' (sub_mem (F_V (S.lg_mem i _ (wordVal_mem _ hy)))
      (zsmul_mem (sum_mem fun j _ => F_V (S.lg_mem i _ (hy j))) _)) h ?_
    have := hm i
    rw [ha'] at this
    exact_mod_cast this

namespace Summer
variable {N n : ℕ} (W : S.Summer N) {i : ι}

/-- The exact sum of `n ≤ N` arguments, the others being `1`. -/
def sum' (y : Fin n → G) : G := W.sum fun j => if h : j.1 < n then y ⟨j.1, h⟩ else 1

theorem pad_mem {P : G → Prop} (h1 : P 1) {y : Fin n → G} (hy : ∀ j, P (y j)) (j : Fin N) :
    P (if h : j.1 < n then y ⟨j.1, h⟩ else 1) := by
  split_ifs
  exacts [hy _, h1]

theorem sum'_mem {H : Subgroup G} {y : Fin n → G} (hy : ∀ j, y j ∈ H) : W.sum' y ∈ H :=
  W.mem H _ (pad_mem H.one_mem hy)

theorem sum'_mem_ball {A : Set G} {C : ℕ} {y : Fin n → G} (hy : ∀ j, y j ∈ ball A C) :
    W.sum' y ∈ ball A (W.len * C) := W.mem_ball A C _ (pad_mem ball_one hy)

theorem lg_sum' (hn : n ≤ N) {y : Fin n → G} (hy : ∀ j, y j ∈ S.H) :
    S.lg i (W.sum' y) - W.D • ∑ j, S.lg i (y j) ∈ (S.lat i).F (S.m i) := by
  have := W.lg_sum i _ (pad_mem S.H.one_mem hy)
  have e : ∑ j : Fin N, S.lg i (if h : j.1 < n then y ⟨j.1, h⟩ else 1) =
      ∑ j, S.lg i (y j) := by
    rw [← sum_subset (subset_univ (univ.map (Fin.castLEEmb hn)))]
    · rw [sum_map]
      exact sum_congr rfl fun j _ => by simp
    · intro j _ hj
      rw [dite_eq_right fun h => hj (mem_map.2 ⟨⟨j.1, h⟩, mem_univ _, rfl⟩), lg_one]
  rwa [e] at this

/-- The arguments `c_j y_j c_j⁻¹, y_j⁻¹`. -/
def pairs (c y : Fin n → G) : Fin (n + n) → G :=
  Fin.append (fun j => c j * y j * (c j)⁻¹) fun j => (y j)⁻¹

/-- `𝔖(c₁∘y₁, …, c_n∘y_n)`. -/
def diff (c y : Fin n → G) : G := W.sum' (pairs c y)

variable {c y : Fin n → G}

theorem conj_mem {H : Subgroup G} {g h : G} (hg : g ∈ H) (hh : h ∈ H) : g * h * g⁻¹ ∈ H :=
  mul_mem (mul_mem hg hh) (inv_mem hg)

theorem pairs_forall {P : G → Prop} (h1 : ∀ j, P (c j * y j * (c j)⁻¹))
    (h2 : ∀ j, P (y j)⁻¹) (j : Fin (n + n)) : P (pairs c y j) :=
  Fin.addCases (motive := fun j => P (pairs c y j)) (fun j => by simpa [pairs] using h1 j)
    (fun j => by rw [pairs, Fin.append_right]; exact h2 j) j

theorem diff_mem {H : Subgroup G} (h1 : ∀ j, c j * y j * (c j)⁻¹ ∈ H) (h2 : ∀ j, y j ∈ H) :
    W.diff c y ∈ H := W.sum'_mem (pairs_forall h1 fun j => inv_mem (h2 j))

theorem diff_mem_H (hc : ∀ j, c j ∈ S.H) (hy : ∀ j, y j ∈ S.H) : W.diff c y ∈ S.H :=
  W.diff_mem (fun j => conj_mem (hc j) (hy j)) hy

theorem diff_mem_ball {A : Set G} {C : ℕ} (hc : ∀ j, c j ∈ ball A C)
    (hy : ∀ j, y j ∈ ball A C) : W.diff c y ∈ ball A (W.len * (3 * C)) :=
  W.sum'_mem_ball (pairs_forall (fun j => ball_le (ball_conj (hc j) (hy j)) (by omega))
    fun j => ball_le (ball_inv (hy j)) (by omega))

theorem lg_diff (hn : n + n ≤ N) (hc : ∀ j, c j ∈ S.H) (hy : ∀ j, y j ∈ S.H) :
    S.lg i (W.diff c y) - W.D • adSum (fun j => S.lg i (c j)) (fun j => S.lg i (y j)) ∈
      (S.lat i).F (S.m i) := by
  have := W.lg_sum' (i := i) hn (y := pairs c y)
    (pairs_forall (fun j => conj_mem (hc j) (hy j)) fun j => inv_mem (hy j))
  simp only [pairs, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    lg_conj (hc _) (hy _), lg_inv (hy _)] at this
  rwa [adSum, sum_sub_distrib, sub_eq_add_neg _ (∑ j, _), ← sum_neg_distrib]

/-- Conjugation differences stay in a deep subgroup. -/
theorem diff_mem_deep {C : Set ι} {s s' : ι → ℤ} {b : ι → ℤ} (hn : n + n ≤ N)
    (hc : ∀ j, c j ∈ S.H) (hy : ∀ j, y j ∈ S.H) (hb : ∀ i ∈ C, S.a i ≤ b i)
    (hs' : ∀ i ∈ C, S.a i ≤ s' i ∧ s' i ≤ b i + s i ∧ s' i ≤ S.m i)
    (hc' : ∀ i ∈ C, ∀ j, S.lg i (c j) ∈ (S.lat i).F (b i))
    (hy' : ∀ i ∈ C, ∀ j, S.lg i (y j) ∈ (S.lat i).F (s i)) : W.diff c y ∈ S.deep C s' :=
  (mem_deep fun i hi => (hs' i hi).1).2 ⟨W.diff_mem_H hc hy, fun i hi =>
    F_of_sub (F_le (W.lg_diff hn hc hy) (hs' i hi).2.2) (zsmul_mem (F_le
      (adSum_mem (base_of_le (hb i hi)) (hc' i hi) (hy' i hi)) (hs' i hi).2.1) _)⟩

end Summer
end Sys

end

end Calculus
