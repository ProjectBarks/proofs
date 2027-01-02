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

public import ThinPart.LieArith.PolyCount

@[expose] public section

set_option linter.all false

/-!
# Counting families and matrices of algebraic integers of bounded archimedean size

A *profile* is a function `r : InfinitePlace K → ℝ` with values `≥ 0`; its total is
`tot r = ∑ w, mult w * r w`. An algebraic integer `x` is bounded by `r` if
`|x|_w ≤ exp (r w)` at every place.

* `card_profile_le`: families `ι → 𝓞 K` bounded by some profile of total `≤ H` number at most
  `exp ((2 #ι + 1) H + (6 #ι + 1) [K:ℚ])`.
* `card_of_code_le`: the same for objects coded by such families, with bounded fibres.
* Arithmetic of bounds under sums, products, traces and determinants.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField NumberField.InfinitePlace Module Finset Real

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-! ### Profiles -/

/-- The total of a profile. -/
def tot (r : InfinitePlace K → ℝ) : ℝ := ∑ w : InfinitePlace K, mult w * r w

theorem tot_nonneg {r : InfinitePlace K → ℝ} (hr : ∀ w, 0 ≤ r w) : 0 ≤ tot r :=
  sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hr w)

theorem tot_add (r s : InfinitePlace K → ℝ) : tot (fun w => r w + s w) = tot r + tot s := by
  simp only [tot, mul_add, sum_add_distrib]

theorem tot_mul (c : ℝ) (r : InfinitePlace K → ℝ) : tot (fun w => c * r w) = c * tot r := by
  simp only [tot, mul_sum, mul_left_comm]

theorem tot_const (c : ℝ) : tot (fun _ : InfinitePlace K => c) = finrank ℚ K * c :=
  sum_const_mult c

theorem tot_mono {r s : InfinitePlace K → ℝ} (h : ∀ w, r w ≤ s w) : tot r ≤ tot s :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (Nat.cast_nonneg _)

theorem tot_sum {ι : Type*} (s : Finset ι) (r : ι → InfinitePlace K → ℝ) :
    tot (fun w => ∑ i ∈ s, r i w) = ∑ i ∈ s, tot (r i) := by
  simp only [tot, mul_sum]
  exact sum_comm

/-- `x` is bounded by the profile `r`. -/
def Bdd (r : InfinitePlace K → ℝ) (x : 𝓞 K) : Prop := ∀ w, ab w x ≤ exp (r w)

/-- The profile of a family. -/
def prof {ι : Type*} [Fintype ι] (x : ι → 𝓞 K) (w : InfinitePlace K) : ℝ :=
  (univ.fold max 0 fun i => log (ab w (x i)) : ℝ)

theorem prof_nonneg {ι : Type*} [Fintype ι] (x : ι → 𝓞 K) (w : InfinitePlace K) :
    0 ≤ prof x w := (le_fold_max _).2 (Or.inl le_rfl)

theorem bdd_prof {ι : Type*} [Fintype ι] (x : ι → 𝓞 K) (i : ι) : Bdd (prof x) (x i) :=
  fun w => by
    rcases (ab_nonneg w (x i)).eq_or_lt with h | h
    · rw [← h]; exact (exp_pos _).le
    · exact (log_le_iff_le_exp h).1 ((le_fold_max _).2 (Or.inr ⟨i, mem_univ _, le_rfl⟩))

theorem log_ab_le {w : InfinitePlace K} {x : 𝓞 K} {b : ℝ} (hb : 0 ≤ b) (h : ab w x ≤ exp b) :
    log (ab w x) ≤ b := by
  rcases (ab_nonneg w x).eq_or_lt with h0 | h0
  · rw [← h0, log_zero]; exact hb
  · exact (log_le_iff_le_exp h0).2 h

theorem prof_le {ι : Type*} [Fintype ι] {x : ι → 𝓞 K} {r : InfinitePlace K → ℝ}
    (hr : ∀ w, 0 ≤ r w) (h : ∀ i, Bdd r (x i)) (w : InfinitePlace K) : prof x w ≤ r w :=
  (fold_max_le _).2 ⟨hr w, fun i _ => log_ab_le (hr w) (h i w)⟩

/-- The family `x` has size at most `H`. -/
def Small {ι : Type*} (H : ℝ) (x : ι → 𝓞 K) : Prop :=
  ∃ r : InfinitePlace K → ℝ, (∀ w, 0 ≤ r w) ∧ tot r ≤ H ∧ ∀ i, Bdd r (x i)

theorem small_iff {ι : Type*} [Fintype ι] {H : ℝ} {x : ι → 𝓞 K} :
    Small H x ↔ tot (prof x) ≤ H :=
  ⟨fun ⟨_, hr, hH, h⟩ => (tot_mono (prof_le hr h)).trans hH,
    fun h => ⟨_, prof_nonneg x, h, bdd_prof x⟩⟩

theorem Small.mono {ι : Type*} {H H' : ℝ} {x : ι → 𝓞 K} (h : Small H x) (hH : H ≤ H') :
    Small H' x :=
  let ⟨r, hr, h1, h2⟩ := h; ⟨r, hr, h1.trans hH, h2⟩

theorem Small.comp {ι κ : Type*} {H : ℝ} {x : ι → 𝓞 K} (h : Small H x) (f : κ → ι) :
    Small H (fun k => x (f k)) :=
  let ⟨r, hr, h1, h2⟩ := h; ⟨r, hr, h1, fun k => h2 (f k)⟩

/-! ### Counting -/

/-- The exponent in the counting bound. -/
def cntExp (N d : ℕ) (H : ℝ) : ℝ := (2 * N + 1) * H + (6 * N + 1) * d

/-- **Counting families of bounded size.** -/
theorem card_small_le {ι : Type*} [Fintype ι] (F : Finset (ι → 𝓞 K)) {H : ℝ}
    (hF : ∀ x ∈ F, Small H x) :
    (F.card : ℝ) ≤ exp (cntExp (Fintype.card ι) (finrank ℚ K) H) := by
  classical
  let e := Fintype.equivFin ι
  let f : (ι → 𝓞 K) → Fin (Fintype.card ι) → 𝓞 K := fun x j => x (e.symm j)
  have hf : Function.Injective f := fun x y h => funext fun i => by
    simpa [f] using congrFun h (e i)
  rw [← card_image_of_injective F hf]
  refine card_ht_le _ fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  obtain ⟨r, hr, hH, h⟩ := hF x hx
  exact (tot_mono fun w => htAt_le (hr w) fun j => log_ab_le (hr w) (h _ w)).trans hH

/-- The set of families of bounded size is finite. -/
theorem finite_small (ι : Type*) [Finite ι] (H : ℝ) : {x : ι → 𝓞 K | Small H x}.Finite := by
  refine (Set.Finite.pi (t := fun _ : ι => {y : 𝓞 K | ∀ w, ab w y ≤ exp H})
    fun _ => finite_polydisk _).subset ?_
  rintro x ⟨r, hr, hH, h⟩ i _
  intro w
  refine (h i w).trans (exp_le_exp.2 (le_trans ?_ hH))
  refine le_trans (le_mul_of_one_le_left (hr w) (Nat.one_le_cast.2 (mult_pos (w := w)))) ?_
  exact single_le_sum (f := fun w => (mult w : ℝ) * r w)
    (fun w _ => mul_nonneg (Nat.cast_nonneg _) (hr w)) (mem_univ w)

/-- Counting objects through a code with fibres of size at most `m`. -/
theorem card_of_code_le {α ι : Type*} [Fintype ι] (F : Finset α) (c : α → ι → 𝓞 K)
    {H m : ℝ} (hc : ∀ a ∈ F, Small H (c a))
    (hm : ∀ G : Finset α, G ⊆ F → (∀ a ∈ G, ∀ b ∈ G, c a = c b) → (G.card : ℝ) ≤ m) :
    (F.card : ℝ) ≤ m * exp (cntExp (Fintype.card ι) (finrank ℚ K) H) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have : (0 : ℝ) ≤ m := by simpa using hm ∅ (empty_subset _) (by simp)
    rw [card_empty, Nat.cast_zero]; positivity
  have hm0 : 0 ≤ m := le_trans (Nat.cast_nonneg _) (hm ∅ (empty_subset _) (by simp))
  calc (F.card : ℝ) = ∑ y ∈ F.image c, ((F.filter fun x => c x = y).card : ℝ) := by
        rw [card_eq_sum_card_image c F]; push_cast; rfl
    _ ≤ ∑ _y ∈ F.image c, m := sum_le_sum fun y _ =>
        hm _ (filter_subset _ _) fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
    _ = m * (F.image c).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (card_small_le _ fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact hc x hx) hm0

/-- Counting matrices of bounded size. -/
theorem card_mat_small_le {m n : Type*} [Fintype m] [Fintype n] (F : Finset (Matrix m n (𝓞 K)))
    {H : ℝ} (hF : ∀ A ∈ F, Small H fun p : m × n => A p.1 p.2) :
    (F.card : ℝ) ≤ exp (cntExp (Fintype.card m * Fintype.card n) (finrank ℚ K) H) := by
  classical
  have := card_of_code_le F (fun A (p : m × n) => A p.1 p.2) (m := 1) hF fun G _ hG => by
    rw [Nat.cast_le_one, card_le_one]
    intro A hA B hB
    ext i j
    exact congrArg _ (congrFun (hG A hA B hB) (i, j))
  simpa using this

/-- Counting families whose entries are bounded by `exp c` at every place. -/
theorem card_house_le {ι : Type*} [Fintype ι] (F : Finset (ι → 𝓞 K)) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ x ∈ F, ∀ i w, ab w (x i) ≤ exp c) :
    (F.card : ℝ) ≤ exp (cntExp (Fintype.card ι) (finrank ℚ K) (finrank ℚ K * c)) :=
  card_small_le F fun x hx => ⟨fun _ => c, fun _ => hc, (tot_const c).le, hF x hx⟩

/-! ### Arithmetic of bounds -/

theorem ab_zero (w : InfinitePlace K) : ab w (0 : 𝓞 K) = 0 := by simp [ab]

theorem ab_sum_le {ι : Type*} (w : InfinitePlace K) (s : Finset ι) (f : ι → 𝓞 K) :
    ab w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ab w (f i) := by
  unfold ab; rw [map_sum]; exact w.1.sum_le _ _

theorem ab_natCast (w : InfinitePlace K) (n : ℕ) : ab w (n : 𝓞 K) = n := by
  rw [← norm_emb, map_natCast, Complex.norm_natCast]

theorem natCast_le_exp (n : ℕ) : (n : ℝ) ≤ exp n := by linarith [add_one_le_exp (n : ℝ)]

namespace Bdd

variable {r s : InfinitePlace K → ℝ} {x y : 𝓞 K}

theorem mono (h : Bdd r x) (hrs : ∀ w, r w ≤ s w) : Bdd s x :=
  fun w => (h w).trans (exp_le_exp.2 (hrs w))

theorem zero (r : InfinitePlace K → ℝ) : Bdd r 0 := fun w => by
  rw [ab_zero]; exact (exp_pos _).le

theorem one (hr : ∀ w, 0 ≤ r w) : Bdd r 1 := fun w => by
  rw [ab_one]; exact one_le_exp (hr w)

theorem neg (h : Bdd r x) : Bdd r (-x) := fun w => by rw [ab_neg]; exact h w

theorem mul (hx : Bdd r x) (hy : Bdd s y) : Bdd (fun w => r w + s w) (x * y) := fun w => by
  rw [ab_mul, exp_add]; exact mul_le_mul (hx w) (hy w) (ab_nonneg _ _) (exp_pos _).le

theorem add (hx : Bdd r x) (hy : Bdd r y) : Bdd (fun w => r w + 1) (x + y) := fun w => by
  rw [exp_add]
  have := add_one_le_exp (1 : ℝ)
  nlinarith [ab_add_le w x y, hx w, hy w, exp_pos (r w)]

theorem sub (hx : Bdd r x) (hy : Bdd r y) : Bdd (fun w => r w + 1) (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem pow (hx : Bdd r x) (n : ℕ) : Bdd (fun w => n * r w) (x ^ n) := fun w => by
  rw [ab_pow, exp_nat_mul]; exact pow_le_pow_left₀ (ab_nonneg _ _) (hx w) n

theorem sum {ι : Type*} (t : Finset ι) {f : ι → 𝓞 K} (h : ∀ i ∈ t, Bdd r (f i)) :
    Bdd (fun w => r w + t.card) (∑ i ∈ t, f i) := fun w => by
  rw [exp_add, mul_comm]
  calc ab w (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ab w (f i) := ab_sum_le w t f
    _ ≤ ∑ _i ∈ t, exp (r w) := sum_le_sum fun i hi => h i hi w
    _ = t.card * exp (r w) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (natCast_le_exp _) (exp_pos _).le

theorem prod {ι : Type*} (t : Finset ι) {f : ι → 𝓞 K} {q : ι → InfinitePlace K → ℝ}
    (h : ∀ i ∈ t, Bdd (q i) (f i)) :
    Bdd (fun w => ∑ i ∈ t, q i w) (∏ i ∈ t, f i) := fun w => by
  rw [ab_prod, exp_sum]
  exact prod_le_prod₀ (fun _ _ => ab_nonneg _ _) fun i hi => h i hi w

theorem nm_le (h : Bdd r x) : nm x ≤ exp (tot r) := by
  rw [nm_eq_prod, tot, exp_sum]
  refine prod_le_prod₀ (fun _ _ => pow_nonneg (ab_nonneg _ _) _) fun w _ => ?_
  rw [exp_nat_mul]; exact pow_le_pow_left₀ (ab_nonneg _ _) (h w) _

theorem log_nm_le (h : Bdd r x) (hx : x ≠ 0) : log (nm x) ≤ tot r :=
  (log_le_iff_le_exp (nm_pos hx)).2 h.nm_le

end Bdd

/-! ### Matrices -/

/-- Every entry of the matrix is bounded by the profile `r`. -/
def MBdd {m n : Type*} (r : InfinitePlace K → ℝ) (A : Matrix m n (𝓞 K)) : Prop :=
  ∀ i j, Bdd r (A i j)

namespace MBdd

variable {l m n : Type*} {r s : InfinitePlace K → ℝ}

theorem mono {A : Matrix m n (𝓞 K)} (h : MBdd r A) (hrs : ∀ w, r w ≤ s w) : MBdd s A :=
  fun i j => (h i j).mono hrs

theorem one [DecidableEq n] (hr : ∀ w, 0 ≤ r w) : MBdd r (1 : Matrix n n (𝓞 K)) :=
  fun i j => by
    rw [Matrix.one_apply]; split_ifs
    · exact Bdd.one hr
    · exact Bdd.zero r

theorem mul [Fintype m] {A : Matrix l m (𝓞 K)} {B : Matrix m n (𝓞 K)} (hA : MBdd r A)
    (hB : MBdd s B) : MBdd (fun w => r w + s w + Fintype.card m) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact Bdd.sum univ fun k _ => (hA i k).mul (hB k j)

theorem trace [Fintype n] {A : Matrix n n (𝓞 K)} (hA : MBdd r A) :
    Bdd (fun w => r w + Fintype.card n) A.trace :=
  Bdd.sum univ fun i _ => hA i i

theorem transpose {A : Matrix m n (𝓞 K)} (hA : MBdd r A) : MBdd r A.transpose :=
  fun i j => hA j i

theorem list_prod [Fintype n] [DecidableEq n] (hr : ∀ w, 0 ≤ r w) (L : List (Matrix n n (𝓞 K)))
    (hL : ∀ A ∈ L, MBdd r A) :
    MBdd (fun w => L.length * (r w + Fintype.card n)) L.prod := by
  induction L with
  | nil => simpa using one (n := n) (r := fun _ => 0) fun _ => le_rfl
  | cons A L ih =>
    rw [List.prod_cons, List.length_cons]
    exact ((hL A (by simp)).mul (ih fun B hB => hL B (by simp [hB]))).mono fun w => by
      push_cast; linarith

theorem det [Fintype n] [DecidableEq n] {A : Matrix n n (𝓞 K)} (hA : MBdd r A) :
    Bdd (fun w => Fintype.card n * (r w + Fintype.card n)) A.det := fun w => by
  have h := Matrix.det_le (A := A.map (algebraMap (𝓞 K) K)) (abv := w.1) (x := exp (r w))
    fun i j => hA i j w
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, nsmul_eq_mul] at h
  refine h.trans ?_
  rw [exp_nat_mul, exp_add, mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← exp_nat_mul]
  calc ((Fintype.card n).factorial : ℝ) ≤ ((Fintype.card n ^ Fintype.card n : ℕ) : ℝ) :=
        Nat.cast_le.2 (Nat.factorial_le_pow _)
    _ = (Fintype.card n : ℝ) ^ Fintype.card n := by push_cast; rfl
    _ ≤ exp (Fintype.card n) ^ Fintype.card n :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (natCast_le_exp _) _
    _ = _ := by rw [← exp_nat_mul]

end MBdd

/-! ### Complex matrices: bounds on traces -/

/-- Every entry of a complex matrix has modulus at most `B`. -/
def CBdd {m n : Type*} (B : ℝ) (A : Matrix m n ℂ) : Prop := ∀ i j, ‖A i j‖ ≤ B

namespace CBdd

variable {l m n : Type*} {B C : ℝ}

theorem mono {A : Matrix m n ℂ} (h : CBdd B A) (hBC : B ≤ C) : CBdd C A :=
  fun i j => (h i j).trans hBC

theorem one [DecidableEq n] : CBdd 1 (1 : Matrix n n ℂ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem mul [Fintype m] {A : Matrix l m ℂ} {D : Matrix m n ℂ} (hB : 0 ≤ B) (hA : CBdd B A)
    (hD : CBdd C D) : CBdd (Fintype.card m * (B * C)) (A * D) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖A i k * D k j‖ ≤ ∑ _k : m, B * C := sum_le_sum fun k _ => by
        rw [norm_mul]; exact mul_le_mul (hA i k) (hD k j) (norm_nonneg _) hB
    _ = _ := by simp

theorem trace [Fintype n] {A : Matrix n n ℂ} (hA : CBdd B A) :
    ‖A.trace‖ ≤ Fintype.card n * B :=
  (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hA i i).trans (by simp))

theorem list_prod [Fintype n] [DecidableEq n] (hB : 0 ≤ B) (L : List (Matrix n n ℂ))
    (hL : ∀ A ∈ L, CBdd B A) : CBdd ((Fintype.card n * B) ^ L.length) L.prod := by
  induction L with
  | nil => simpa using one
  | cons A L ih =>
    rw [List.prod_cons, List.length_cons]
    refine ((hL A (by simp)).mul hB (ih fun D hD => hL D (by simp [hD]))).mono (le_of_eq ?_)
    ring

/-- Conjugating all factors does not change the trace of a product. -/
theorem trace_list_prod_conj [Fintype n] [DecidableEq n] (g : (Matrix n n ℂ)ˣ)
    (L : List (Matrix n n ℂ)) :
    (L.map fun A => (g : Matrix n n ℂ) * A * (g⁻¹ : (Matrix n n ℂ)ˣ)).prod.trace =
      L.prod.trace := by
  have : (L.map fun A => (g : Matrix n n ℂ) * A * (g⁻¹ : (Matrix n n ℂ)ˣ)).prod =
      (g : Matrix n n ℂ) * L.prod * (g⁻¹ : (Matrix n n ℂ)ˣ) := by
    induction L with
    | nil => simp
    | cons A L ih =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [this, Matrix.trace_units_conj]

end CBdd

end

end LieArith
