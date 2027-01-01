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

public import FunctionFieldKernel.Crit.Walk.Product

/-!
# The walk on a product of any finite number of trees, and Lemma 11

Wrappers around `Crit.Walk` for an arbitrary finite index type `ι`. For empty `ι`
the product is a point and every quantity below is `1`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Trees

open Finset Crit Filter

noncomputable section

variable {ι : Type} [Fintype ι] {q : ι → ℕ}

/-! ### Sizes and weights -/

/-- `Nm(a_j) = ∏ q_i ^ j_i`. -/
def size (q j : ι → ℕ) : ℕ := ∏ i, q i ^ j i

/-- `n(j)`, the number of points at distances `2 j_i`. -/
def sphere (q j : ι → ℕ) : ℕ := ∏ i, sphereSize (q i) (j i)

/-- `w_T(j) / n(j)`: the value of the `T`-step kernel at distances `2 j_i`. -/
def dens (q : ι → ℕ) (T : ℕ) (j : ι → ℕ) : ℝ := prodLaw q T j / sphere q j

theorem sphere_eq_prodSize (q j : ι → ℕ) : sphere q j = Walk.prodSize q j :=
  prod_congr rfl fun _ _ => Walk.shellSize_eq _ _

theorem size_pos (hq : ∀ i, 2 ≤ q i) (j : ι → ℕ) : 0 < size q j :=
  prod_pos fun i _ => pow_pos (by have := hq i; omega) _

theorem sphere_pos (hq : ∀ i, 2 ≤ q i) (j : ι → ℕ) : 0 < sphere q j := by
  rw [sphere_eq_prodSize]
  exact prod_pos fun i _ => Walk.shellSize_pos (by have := hq i; omega) _

/-- `n(j) ≤ 2^{n_f} Nm(a_j)²`. -/
theorem sphere_le (hq : ∀ i, 2 ≤ q i) (j : ι → ℕ) :
    sphere q j ≤ 2 ^ Fintype.card ι * size q j ^ 2 := by
  rw [sphere_eq_prodSize]
  exact Walk.prodSize_le q (fun i => by have := hq i; omega) j

theorem prodLaw_nonneg (hq : ∀ i, 2 ≤ q i) (T : ℕ) (j : ι → ℕ) : 0 ≤ prodLaw q T j := by
  rw [Walk.prodLaw_eq]
  exact prod_nonneg fun i _ => Walk.law_nonneg (hq i) _ _

theorem prodLaw_eq_zero {T : ℕ} {j : ι → ℕ} {i : ι} (h : T < j i) : prodLaw q T j = 0 := by
  rw [Walk.prodLaw_eq]
  exact prod_eq_zero (mem_univ i) (Walk.law_eq_zero h)

theorem dens_nonneg (hq : ∀ i, 2 ≤ q i) (T : ℕ) (j : ι → ℕ) : 0 ≤ dens q T j :=
  div_nonneg (prodLaw_nonneg hq T j) (Nat.cast_nonneg _)

theorem le_dens (hq : ∀ i, 2 ≤ q i) (T : ℕ) (j : ι → ℕ) :
    prodLaw q T j / (2 ^ Fintype.card ι * (size q j : ℝ) ^ 2) ≤ dens q T j :=
  div_le_div_of_nonneg_left (prodLaw_nonneg hq T j) (by exact_mod_cast sphere_pos hq j)
    (by exact_mod_cast sphere_le hq j)

section Empty
variable [IsEmpty ι]

theorem prodLaw_of_isEmpty (q : ι → ℕ) (T : ℕ) (j : ι → ℕ) : prodLaw q T j = 1 := by
  simp [prodLaw]

theorem dens_of_isEmpty (q : ι → ℕ) (T : ℕ) (j : ι → ℕ) : dens q T j = 1 := by
  simp [dens, prodLaw, sphere]

end Empty

/-! ### The kernel -/

/-- `W_T`, the `T`-step kernel on the product of trees. -/
def W {V : ι → Type} (G : ∀ i, SimpleGraph (V i)) (q : ι → ℕ) (T : ℕ) (x y : ∀ i, V i) : ℝ := kpow (prodStep G q) T x y

section Kernel
variable {V : ι → Type} {G : ∀ i, SimpleGraph (V i)}

theorem W_of_isEmpty [IsEmpty ι] (T : ℕ) (x y : ∀ i, V i) : W G q T x y = 1 := by
  induction T generalizing x with
  | zero => exact Walk.ind_pos' (Subsingleton.elim _ _) _
  | succ T ih =>
    have := ih default
    rw [W] at this
    change ∑ᶠ z, prodStep G q x z * kpow (prodStep G q) T z y = 1
    rw [finsum_unique, this, prodStep]; simp

variable (hG : ∀ i, IsRegularTree (G i) (q i))
include hG

/-- `W_T = ∑_j w_T(j) R_j`. -/
theorem W_eq_sum (T : ℕ) (x y : ∀ i, V i) :
    W G q T x y = ∑ᶠ j : ι → ℕ, prodLaw q T j * prodAvg G q j x y :=
  Walk.kpow_prodStep_eq_finsum hG T x y

/-- At distances `2 j_i` the kernel equals `w_T(j)/n(j)`. -/
theorem W_eq_dens (T : ℕ) {j : ι → ℕ} {x y : ∀ i, V i}
    (h : ∀ i, (G i).dist (x i) (y i) = 2 * j i) : W G q T x y = dens q T j := by
  rw [W, Walk.kpow_prodStep hG, dens, Walk.prodLaw_eq, Walk.weight, sphere_eq_prodSize,
    Walk.prodSize, Nat.cast_prod, ← prod_div_distrib]
  exact prod_congr rfl fun i _ => (Walk.treeOf (hG i)).ker_even (h i) T

theorem W_eq_zero (T : ℕ) {x y : ∀ i, V i} {i : ι} (h : Odd ((G i).dist (x i) (y i))) :
    W G q T x y = 0 := by
  rw [W, Walk.kpow_prodStep hG]
  exact prod_eq_zero (mem_univ i) ((Walk.treeOf (hG i)).ker_odd (Nat.odd_iff.1 h) T)

theorem W_nonneg (T : ℕ) (x y : ∀ i, V i) : 0 ≤ W G q T x y := by
  rw [W, Walk.kpow_prodStep hG]; exact Walk.prodKer_nonneg hG T x y

theorem W_comm (T : ℕ) (x y : ∀ i, V i) : W G q T x y = W G q T y x := by
  rw [W, W, Walk.kpow_prodStep hG, Walk.kpow_prodStep hG]
  exact prod_congr rfl fun i _ => (Walk.treeOf (hG i)).ker_comm _ _ _

/-- The kernel depends only on the distances. -/
theorem W_congr (T : ℕ) {x y x' y' : ∀ i, V i}
    (h : ∀ i, (G i).dist (x i) (y i) = (G i).dist (x' i) (y' i)) :
    W G q T x y = W G q T x' y' := by
  rw [W, W, Walk.kpow_prodStep hG, Walk.kpow_prodStep hG]
  refine prod_congr rfl fun i _ => ?_
  change Walk.RegTree.kerAt (q i) T ((G i).dist _ _) = Walk.RegTree.kerAt (q i) T ((G i).dist _ _)
  rw [h]

theorem W_map (T : ℕ) (f : ∀ i, V i → V i)
    (hf : ∀ i a b, (G i).dist (f i a) (f i b) = (G i).dist a b) (x y : ∀ i, V i) :
    W G q T (fun i => f i (x i)) (fun i => f i (y i)) = W G q T x y :=
  W_congr hG T fun i => hf i _ _

/-- The support of `W_T(x, ·)`. -/
def supp (T : ℕ) (x : ∀ i, V i) : Finset (∀ i, V i) := Walk.prodSupp hG T x

theorem mem_supp {T : ℕ} {x y : ∀ i, V i} :
    y ∈ supp hG T x ↔ ∀ i, ∃ l ≤ T, (G i).dist (x i) (y i) = 2 * l :=
  (Walk.mem_prodSupp hG).trans (forall_congr' fun i => (Walk.treeOf (hG i)).mem_supp)

theorem W_eq_zero_of_notMem {T : ℕ} {x y : ∀ i, V i} (h : y ∉ supp hG T x) :
    W G q T x y = 0 := by
  rw [W, Walk.kpow_prodStep hG]
  by_contra hne
  exact h (Walk.mem_prodSupp_of_ne hG hne)

theorem sum_W (T : ℕ) (x : ∀ i, V i) : ∑ y ∈ supp hG T x, W G q T x y = 1 := by
  classical
  simp only [W, Walk.kpow_prodStep hG, supp, Walk.prodSupp, Walk.prodKer]
  rw [← prod_univ_sum (fun i => (Walk.treeOf (hG i)).supp T (x i))
    fun i y => (Walk.treeOf (hG i)).ker T (x i) y]
  exact prod_eq_one fun i _ => (Walk.treeOf (hG i)).sum_ker T (x i)

/-- `W_{s+t} = W_s W_t`. -/
theorem W_add (s t : ℕ) (x y : ∀ i, V i) :
    W G q (s + t) x y = ∑ z ∈ supp hG s x, W G q s x z * W G q t z y := by
  classical
  simp only [W, Walk.kpow_prodStep hG, supp, Walk.prodSupp, Walk.prodKer, ← prod_mul_distrib]
  rw [← prod_univ_sum (fun i => (Walk.treeOf (hG i)).supp s (x i))
    fun i z => (Walk.treeOf (hG i)).ker s (x i) z * (Walk.treeOf (hG i)).ker t z (y i)]
  exact prod_congr rfl fun i _ => (Walk.treeOf (hG i)).ker_add s t _ _

/-- Lower bound for the kernel at bounded even distances. -/
theorem le_W {T : ℕ} {x y : ∀ i, V i}
    (h : ∀ i, Even ((G i).dist (x i) (y i)) ∧ (G i).dist (x i) (y i) ≤ 2 * T) :
    ∏ i, (1 / (2 * (q i * (q i + 1))) : ℝ) ^ T ≤ W G q T x y := by
  rw [W, Walk.kpow_prodStep hG]; exact Walk.prodKer_ge hG h

theorem exists_le_W (R : ℕ) : ∃ (t₀ : ℕ) (c₀ : ℝ), 1 ≤ t₀ ∧ 0 < c₀ ∧ ∀ x y : ∀ i, V i,
    (∀ i, Even ((G i).dist (x i) (y i)) ∧ (G i).dist (x i) (y i) ≤ 2 * R) →
      c₀ ≤ W G q t₀ x y :=
  Walk.exists_prod_lower_bound hG R

theorem W_pos {T : ℕ} {x y : ∀ i, V i} (h : y ∈ supp hG T x) : 0 < W G q T x y := by
  refine (Walk.prodBound_pos hG T).trans_le (le_W hG fun i => ?_)
  obtain ⟨l, hl, e⟩ := (mem_supp hG).1 h i
  rw [e]; exact ⟨even_two_mul l, by omega⟩

end Kernel

/-! ### Lemma 11 -/

/-- The conclusions of Lemma 11 for the multi-index `j`, with `h` the class number,
`e i = ord_{p_i}(2)` and `c` the constant in the lower bound. -/
structure Far (q : ι → ℕ) (h : ℕ) (e : ι → ℕ) (c : ℝ) (T : ℕ) (j : ι → ℕ) : Prop where
  weight_ge : c / ((T : ℝ) + 1) ^ Fintype.card ι ≤ prodLaw q T j
  pos : ∀ i, 1 ≤ j i
  le : ∀ i, j i ≤ T
  growth : ∀ i, (12 / 11 : ℝ) ^ (T - h) / 4 ≤ (q i : ℝ) ^ j i
  dvd : ∀ i, h ∣ j i + 2 * e i

theorem Far.size_le {h : ℕ} {e : ι → ℕ} {c : ℝ} {T : ℕ} {j : ι → ℕ} (hq : ∀ i, 2 ≤ q i)
    (hf : Far q h e c T j) : size q j ≤ (∏ i, q i) ^ T := by
  rw [← prod_pow]
  exact prod_le_prod fun i _ => Nat.pow_le_pow_right (by have := hq i; omega) (hf.le i)

theorem Far.le_size {h : ℕ} {e : ι → ℕ} {c : ℝ} {T : ℕ} {j : ι → ℕ}
    (hf : Far q h e c T j) :
    ((12 / 11 : ℝ) ^ (T - h) / 4) ^ Fintype.card ι ≤ size q j := by
  rw [size, Nat.cast_prod, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by exact_mod_cast hf.growth i

/-- **Lemma 11**, with an explicit constant. -/
theorem exists_far (hq : ∀ i, 2 ≤ q i) {h : ℕ} (hh : 1 ≤ h) (e : ι → ℕ) {T : ℕ}
    (hT : h ≤ T) (hT' : 4 < (12 / 11 : ℝ) ^ (T - h)) :
    ∃ j, Far q h e ((1 / (2 * 3 ^ h)) ^ Fintype.card ι) T j := by
  obtain ⟨j, hj, hji⟩ := Walk.lemma11 q hq hh e hT
  refine ⟨j, by rwa [Walk.prodLaw_eq], fun i => ?_, fun i => (hji i).1,
    fun i => (hji i).2.1, fun i => (hji i).2.2⟩
  have := (hji i).2.1
  rcases Nat.eq_zero_or_pos (j i) with h0 | h0
  · rw [h0, pow_zero] at this; linarith
  · exact h0

/-- **Lemma 11.** For large `T` some `j` with `h ∣ j_i + 2 e_i` and `1 ≤ j_i ≤ T`,
exponentially far out in every factor, has weight `w_T(j) ≥ c/(T+1)^{n_f}`. -/
theorem eventually_far (hq : ∀ i, 2 ≤ q i) {h : ℕ} (hh : 1 ≤ h) (e : ι → ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ∃ j, Far q h e c T j := by
  refine ⟨(1 / (2 * 3 ^ h)) ^ Fintype.card ι, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 : ℝ) (by norm_num : (1 : ℝ) < 12 / 11)
  filter_upwards [eventually_ge_atTop (h + N)] with T hT
  exact exists_far hq hh e (by omega)
    (hN.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))

/-- Lemma 11 for at most two trees: `w_T(j) ≥ c/(T+1)²` when there are at most two trees. -/
theorem Far.weight_ge_sq {h : ℕ} {e : ι → ℕ} {c : ℝ} {T : ℕ} {j : ι → ℕ}
    (hf : Far q h e c T j) (hc : 0 ≤ c) (hn : Fintype.card ι ≤ 2) :
    c / ((T : ℝ) + 1) ^ 2 ≤ prodLaw q T j :=
  (div_le_div_of_nonneg_left hc (by positivity)
    (pow_le_pow_right₀ (by simp) hn)).trans hf.weight_ge

end

end KernelCore.Trees
