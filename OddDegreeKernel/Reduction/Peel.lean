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

public import OddDegreeKernel.Reduction.Mink
import all OddDegreeKernel.Reduction.Mink

/-! Splitting off hyperbolic planes from a family of short lattice vectors. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- Absolute value of an integer, in `ℝ`. -/
def ia (k : ℤ) : ℝ := |(k : ℝ)|

/-- A length on `ℤⁿ` dominating the form `A`. -/
structure Maj (A : Mat n ℤ) (c : ℝ) (ℓ : (Fin n → ℤ) → ℝ) : Prop where
  symm : Aᵀ = A
  one_le : 1 ≤ c
  nonneg : ∀ x, 0 ≤ ℓ x
  sub : ∀ x y, ℓ (x - y) ≤ ℓ x + ℓ y
  smul : ∀ (k : ℤ) x, ℓ (k • x) = ia k * ℓ x
  dom : ∀ x y, ia (bf A x y) ≤ c * ℓ x * ℓ y

/-- The Gram matrix of a family. -/
def gram {R : Type} [CommRing R] (A : Mat n R) (y : Fin n → Fin n → R) : Mat n R :=
  Matrix.of fun i j => bf A (y i) (y j)

/-- The matrix with columns `y`. -/
def cols {R : Type} (y : Fin n → Fin n → R) : Mat n R := Matrix.of fun i j => y j i

lemma gram_eq {R : Type} [CommRing R] (A : Mat n R) (y : Fin n → Fin n → R) :
    gram A y = pb (cols y) A := by
  ext i j; rw [pb_apply]; rfl

/-- Index `i` belongs to one of the first `s` pairs. -/
def Outer (s : ℕ) (i : Fin n) : Prop := i.1 < s ∨ n ≤ i.1 + s

instance (s : ℕ) (i : Fin n) : Decidable (Outer s i) := by unfold Outer; infer_instance

lemma outer_rev {s : ℕ} {i : Fin n} : Outer s i.rev ↔ Outer s i := by
  unfold Outer; rw [Fin.val_rev]; have := i.2; omega

/-- The first `s` pairs are orthogonal hyperbolic planes. -/
def Split {R : Type} [CommRing R] (A : Mat n R) (s : ℕ) (y : Fin n → Fin n → R) : Prop :=
  ∀ i j, Outer s i → j ≠ i.rev → bf A (y i) (y j) = 0

lemma ia_nonneg (k : ℤ) : 0 ≤ ia k := abs_nonneg _

lemma ia_mul (k l : ℤ) : ia (k * l) = ia k * ia l := by simp [ia]

lemma one_le_abs_int {k : ℤ} (h : k ≠ 0) : (1 : ℝ) ≤ ia k := by
  unfold ia
  exact_mod_cast Int.one_le_abs h

variable {A : Mat n ℤ} {c : ℝ} {ℓ : (Fin n → ℤ) → ℝ}

lemma Maj.dom' (h : Maj A c ℓ) {x y : Fin n → ℤ} {u v : ℝ} (hx : ℓ x ≤ u) (hy : ℓ y ≤ v) :
    ia (bf A x y) ≤ c * (u * v) := by
  have hc : 0 ≤ c := by linarith [h.one_le]
  have := h.nonneg x; have := h.nonneg y; have := this.trans hy; have := (h.nonneg x).trans hx
  rw [← mul_assoc]
  refine (h.dom x y).trans ?_
  gcongr

lemma Maj.comb (h : Maj A c ℓ) (k l : ℤ) {x y : Fin n → ℤ} {u v K L : ℝ} (hx : ℓ x ≤ u)
    (hy : ℓ y ≤ v) (hk : ia k ≤ K) (hl : ia l ≤ L) : ℓ (k • x - l • y) ≤ K * u + L * v := by
  have := h.nonneg x; have := h.nonneg y
  have : 0 ≤ K := (ia_nonneg _).trans hk
  have : 0 ≤ L := (ia_nonneg _).trans hl
  refine (h.sub _ _).trans ?_
  rw [h.smul, h.smul]
  gcongr

/-- Every member of the family has a partner of reciprocal size. -/
lemma Maj.partner (h : Maj A c ℓ) {y : Fin n → Fin n → ℤ} {μ : Fin n → ℝ} {C : ℝ}
    (hG : (gram A y).det ≠ 0) (hμ : ∀ i, ℓ (y i) ≤ μ i) (hC : ∏ i, μ i ≤ C) (a : Fin n) :
    ∃ b, bf A (y a) (y b) ≠ 0 ∧ c * (μ a * μ b) ≤ c ^ n * C ^ 2 := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_det_ne_zero hG
  have h1 : ∀ i, 1 ≤ c * (μ (σ i) * μ i) := fun i =>
    (one_le_abs_int (hσ i)).trans (h.dom' (hμ _) (hμ _))
  refine ⟨σ a, by rw [bf_comm h.symm]; exact hσ a, ?_⟩
  have hp : ∏ i, c * (μ (σ i) * μ i) ≤ c ^ n * C ^ 2 := by
    rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp σ μ, prod_const, card_univ,
      Fintype.card_fin, ← sq]
    have h0 : 0 ≤ ∏ i, μ i := prod_nonneg fun i _ => (h.nonneg _).trans (hμ i)
    have hc : 0 ≤ c := by linarith [h.one_le]
    gcongr
  rw [mul_comm (μ a)]
  refine le_trans ?_ hp
  rw [← mul_prod_erase _ _ (mem_univ a)]
  exact le_mul_of_one_le_right (by linarith [h1 a])     (prod_induction _ (fun t => 1 ≤ t) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun i _ => h1 i)

lemma bf_comb_left (A : Mat n ℤ) (k l : ℤ) (x y z : Fin n → ℤ) :
    bf A (k • x - l • y) z = k * bf A x z - l * bf A y z := by
  rw [bf_sub_left, bf_smul_left, bf_smul_left]

lemma bf_comb_right (A : Mat n ℤ) (k l : ℤ) (x y z : Fin n → ℤ) :
    bf A z (k • x - l • y) = k * bf A z x - l * bf A z y := by
  rw [bf_sub_right, bf_smul_right, bf_smul_right]

/-- If multiples of the old vectors are combinations of the new ones, nonsingularity persists. -/
lemma gram_det_of_comb {y y' : Fin n → Fin n → ℤ} (hG : (gram A y).det ≠ 0) {d : ℤ} (hd : d ≠ 0)
    (U : Mat n ℤ) (hU : ∀ i, d • y i = ∑ j, U j i • y' j) : (gram A y').det ≠ 0 := by
  have : d • cols y = cols y' * U := by
    ext k i
    have := congrFun (hU i) k
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at this
    simp only [Matrix.smul_apply, cols, of_apply, Matrix.mul_apply, smul_eq_mul, this, mul_comm]
  intro h0
  have h2 : (gram A y).det * (d ^ n) ^ 2 = 0 := by
    have : (pb (d • cols y) A).det = (gram A y).det * (d ^ n) ^ 2 := by
      rw [gram_eq, det_pb, det_pb, det_smul, Fintype.card_fin]; ring
    rw [← this, ‹d • cols y = _›, ← pb_pb, ← gram_eq, det_pb, h0, mul_zero]
  exact mul_ne_zero hG (pow_ne_zero _ (pow_ne_zero _ hd)) h2

lemma gram_det_perm {y : Fin n → Fin n → ℤ} (hG : (gram A y).det ≠ 0) (e : Equiv.Perm (Fin n)) :
    (gram A (y ∘ e)).det ≠ 0 := by
  have : gram A (y ∘ e) = (gram A y).submatrix e e := rfl
  rwa [this, det_submatrix_equiv_self]

/-- The outcome of peeling. -/
structure Peeled (A : Mat n ℤ) (ℓ : (Fin n → ℤ) → ℝ) (C : ℝ) (s : ℕ) (y : Fin n → Fin n → ℤ)
    (μ : Fin n → ℝ) : Prop where
  le : 2 * s ≤ n
  split : Split A s y
  det : (gram A y).det ≠ 0
  len : ∀ i, ℓ (y i) ≤ μ i
  pair : ∀ i : Fin n, i.1 < s → 0 < μ i ∧ μ i ≤ 1 ∧ μ i * μ i.rev ≤ C
  mono : ∀ i j : Fin n, i ≤ j → j.1 < s → μ i ≤ μ j
  mid : ∀ i, ¬ Outer s i → μ i ≤ C
  gram_le : ∀ i j, ia (bf A (y i) (y j)) ≤ C

lemma Peeled.weaken {C D : ℝ} {s : ℕ} {y : Fin n → Fin n → ℤ} {μ : Fin n → ℝ}
    (p : Peeled A ℓ C s y μ) (hCD : C ≤ D) : Peeled A ℓ D s y μ :=
  { p with
    pair := fun i hi => ⟨(p.pair i hi).1, (p.pair i hi).2.1, (p.pair i hi).2.2.trans hCD⟩
    mid := fun i hi => (p.mid i hi).trans hCD
    gram_le := fun i j => (p.gram_le i j).trans hCD }

/-- The isotropic partner built from `v` and `w`. -/
def mate (A : Mat n ℤ) (v w : Fin n → ℤ) : Fin n → ℤ := (2 * bf A v w) • w - bf A w w • v

/-- Projection of `x` off the plane of `v` and `w`. -/
def proj (A : Mat n ℤ) (v w x : Fin n → ℤ) : Fin n → ℤ :=
  bf A v w • x - bf A x w • v - bf A x v • w

lemma mate_spec (hA : Aᵀ = A) {v w : Fin n → ℤ} (hv : bf A v v = 0) :
    bf A v (mate A v w) = 2 * bf A v w ^ 2 ∧ bf A (mate A v w) (mate A v w) = 0 := by
  have hwv : bf A w v = bf A v w := bf_comm hA _ _
  constructor <;> simp only [mate, bf_comb_left, bf_comb_right, hv, hwv] <;> ring

lemma proj_spec (hA : Aᵀ = A) {v w : Fin n → ℤ} (hv : bf A v v = 0) (hw : bf A w w = 0)
    (x : Fin n → ℤ) : bf A (proj A v w x) v = 0 ∧ bf A (proj A v w x) w = 0 := by
  have hwv : bf A w v = bf A v w := bf_comm hA _ _
  constructor <;> simp only [proj, bf_sub_left, bf_smul_left, hv, hw, hwv] <;> ring

lemma bf_of_orth {v w x : Fin n → ℤ} (h1 : bf A x v = 0) (h2 : bf A x w = 0) (z : Fin n → ℤ) :
    bf A x (mate A v w) = 0 ∧ bf A x (proj A v w z) = bf A v w * bf A x z := by
  simp only [mate, proj, bf_sub_right, bf_smul_right, h1, h2, mul_zero, sub_zero, and_self]

/-- One step of peeling, in place. -/
def stepY (A : Mat n ℤ) (s : ℕ) (lo : Fin n) (y : Fin n → Fin n → ℤ) (i : Fin n) : Fin n → ℤ :=
  if Outer s i ∨ i = lo then y i
  else if i = lo.rev then mate A (y lo) (y lo.rev)
  else proj A (y lo) (mate A (y lo) (y lo.rev)) (y i)

lemma outer_succ {s : ℕ} {lo : Fin n} (hlo : lo.1 = s) (i : Fin n) :
    Outer (s + 1) i ↔ Outer s i ∨ i = lo ∨ i = lo.rev := by
  unfold Outer; simp only [Fin.ext_iff, Fin.val_rev]; have := i.2; have := lo.2; omega

lemma stepY_spec (hA : Aᵀ = A) {s : ℕ} {lo : Fin n} (hlo : lo.1 = s) (hs : 2 * s + 1 < n)
    {y : Fin n → Fin n → ℤ} (hsp : Split A s y) (hG : (gram A y).det ≠ 0)
    (hv : bf A (y lo) (y lo) = 0) (hm : bf A (y lo) (y lo.rev) ≠ 0) :
    Split A (s + 1) (stepY A s lo y) ∧ (gram A (stepY A s lo y)).det ≠ 0 := by
  have hne : lo.rev ≠ lo := by
    intro h; rw [Fin.ext_iff, Fin.val_rev] at h; omega
  have nlo : ¬ Outer s lo := by unfold Outer; omega
  have nhi : ¬ Outer s lo.rev := by rwa [outer_rev]
  set v := y lo with hvdef
  set w := y lo.rev with hwdef
  set w' := mate A v w with hw'
  set m := bf A v w with hmdef
  obtain ⟨hM, hw'w'⟩ : bf A v w' = 2 * m ^ 2 ∧ bf A w' w' = 0 := mate_spec hA hv
  set y' := stepY A s lo y with hy'
  have e_out : ∀ i, Outer s i → y' i = y i := fun i hi => by simp [hy', stepY, hi]
  have e_lo : y' lo = v := by simp [hy', stepY, hvdef]
  have e_hi : y' lo.rev = w' := by simp [hy', stepY, nhi, hne, hw', hvdef, hwdef]
  have e_mid : ∀ i, ¬ Outer (s + 1) i → y' i = proj A v w' (y i) := fun i hi => by
    rw [outer_succ hlo] at hi; push Not at hi
    simp [hy', stepY, hi.1, hi.2.1, hi.2.2, hw', hvdef, hwdef]
  have orth : ∀ i j, Outer s i → ¬ Outer s j → bf A (y i) (y j) = 0 := fun i j hi hj =>
    hsp i j hi fun h => hj (h ▸ outer_rev.2 hi)
  constructor
  · -- reduce to the three kinds of outer index
    have key : ∀ i, ¬ Outer (s + 1) i → bf A (y' i) v = 0 ∧ bf A (y' i) w' = 0 := fun i hi => by
      rw [e_mid i hi]; exact proj_spec hA hv hw'w' _
    have out : ∀ i j, Outer s i → j ≠ i.rev → bf A (y i) (y' j) = 0 := fun i j hi hj => by
      by_cases h1 : Outer s j
      · rw [e_out j h1]; exact hsp i j hi hj
      have o1 := orth i lo hi nlo
      have o2 := (bf_of_orth o1 (orth i lo.rev hi nhi) v).1
      by_cases h2 : j = lo
      · rw [h2, e_lo]; exact o1
      by_cases h3 : j = lo.rev
      · rw [h3, e_hi]; exact o2
      rw [e_mid j (by rw [outer_succ hlo]; tauto), (bf_of_orth o1 o2 _).2, orth i j hi h1,
        mul_zero]
    have cases : ∀ j, j = lo ∨ j = lo.rev ∨ Outer s j ∨ ¬ Outer (s + 1) j := fun j => by
      rw [outer_succ hlo]; tauto
    intro i j hi hj
    rcases (outer_succ hlo i).1 hi with h | h | h
    · rw [e_out i h]; exact out i j h hj
    · subst h; rw [e_lo]
      rcases cases j with h | h | h | h
      · rw [h, e_lo]; exact hv
      · exact absurd h hj
      · rw [e_out j h, bf_comm hA]; exact orth j i h nlo
      · rw [bf_comm hA]; exact (key j h).1
    · subst h; rw [e_hi]
      rw [Fin.rev_rev] at hj
      rcases cases j with h | h | h | h
      · exact absurd h hj
      · rw [h, e_hi]; exact hw'w'
      · rw [e_out j h, bf_comm hA, ← e_hi]
        exact out j lo.rev h (fun e => hj (by rw [← Fin.rev_rev j, ← e, Fin.rev_rev]))
      · rw [bf_comm hA]; exact (key j h).2
  · set M := bf A v w' with hMdef
    set q := bf A w w
    have hM0 : M ≠ 0 := by rw [hM]; positivity
    let U : Mat n ℤ := Matrix.of fun j i =>
      if Outer s i ∨ i = lo then (if j = i then 2 * m * M else 0)
      else if i = lo.rev then (if j = lo then M * q else 0) + (if j = i then M else 0)
      else (if j = lo then 2 * m * bf A (y i) w' else 0) +
        (if j = lo.rev then 2 * m * bf A (y i) v else 0) + (if j = i then 2 * m else 0)
    refine gram_det_of_comb hG (d := 2 * m * M) (by positivity) U fun i => ?_
    have s1 : ∀ (k : Fin n) (t : ℤ), ∑ j, (if j = k then t else 0) • y' j = t • y' k := by simp
    simp only [U, of_apply]
    by_cases h1 : Outer s i ∨ i = lo
    · simp only [ite_eq_left h1, s1]
      rw [show y' i = y i by simp [hy', stepY, h1]]
    simp only [ite_eq_right h1]
    push Not at h1
    by_cases h2 : i = lo.rev
    · subst h2
      simp only [ite_true, add_smul, sum_add_distrib, s1, e_lo, e_hi, hw', mate, ← hmdef]
      ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · have hmid : ¬ Outer (s + 1) i := by rw [outer_succ hlo]; tauto
      simp only [ite_eq_right h2, add_smul, sum_add_distrib, s1, e_lo, e_hi, e_mid i hmid]
      simp only [proj, ← hMdef]
      ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

end
end Inputs.BB
