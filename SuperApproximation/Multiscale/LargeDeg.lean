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

public import SuperApproximation.Bilinear.AlmostHom
public import SuperApproximation.Multiscale.SmallDeg

/-!
# Growth from the coordinates of large degree

Let `I` be a set of coordinates in which a regular `A ⊆ X` has large degree. Then the ball of
radius `3` projects onto the product over `I`. Choosing lifts gives an approximate homomorphism
`ψ` to the product over the complement, which is close to a homomorphism `φ`. Non-concentration
on the graph of `φ` produces an element `g` of the ball, trivial on `I`, of large weight `T`,
and the conjugates of `g` under `X` give growth.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Averaging an approximate homomorphism -/

section Avg
variable {P : Type} [Group P] [Fintype P]

theorem mean_univ_mul_left (x : P) (f : P → ℝ) :
    mean univ (fun y => f (x * y)) = mean univ f := by rw [mean, mean, sum_mul_left']

end Avg

variable {n : ℕ} {G : Fin n → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]

/-! ### The weighted Hamming distance -/

/-- The total weight of the coordinates in which `x` and `y` differ. -/
def ham (x y : ∀ i, G i) : ℝ := ∑ i, lg G i * bit (x i ≠ y i)

theorem ham_nonneg (x y : ∀ i, G i) : 0 ≤ ham x y :=
  sum_nonneg fun i _ => mul_nonneg (lg_nonneg G i) (bit_nonneg _)

theorem ham_comm (x y : ∀ i, G i) : ham x y = ham y x :=
  sum_congr rfl fun i _ => by rw [bit_congr (ne_comm)]

theorem ham_self (x : ∀ i, G i) : ham x x = 0 := by simp [ham, bit]

theorem ham_triangle (x y z : ∀ i, G i) : ham x z ≤ ham x y + ham y z := by
  rw [ham, ham, ham, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (lg_nonneg G i)
  have := bit_nonneg (x i ≠ y i); have := bit_nonneg (y i ≠ z i)
  by_cases h : x i = y i
  · rw [h] at *; linarith [bit_nonneg (y i ≠ y i)]
  · rw [bit_pos h]; linarith [bit_le_one (x i ≠ z i)]

theorem ham_mul_right (x y z : ∀ i, G i) : ham (x * z) (y * z) = ham x y := by simp [ham]

theorem ham_mul_left (x y z : ∀ i, G i) : ham (z * x) (z * y) = ham x y := by simp [ham]

theorem ham_eq_mul_inv (x y : ∀ i, G i) : ham x y = ham (x * y⁻¹) 1 := by
  rw [← ham_mul_right x y y⁻¹, mul_inv_cancel]

theorem ham_one_eq_wt (x : ∀ i, G i) : ham x 1 = wt G {i | x i ≠ 1} := by
  rw [ham, wt, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x i = 1 <;> simp [h, bit]

/-! ### Correcting an approximate homomorphism -/

/-- One coordinate. -/
theorem exists_hom_coord {P Q : Type} [Group P] [Fintype P] [Group Q] [DecidableEq Q]
    (ψ : P → Q) : ∃ f : P →* Q, mean univ (fun x => bit (ψ x ≠ f x)) ≤
      12 * mean univ fun x => mean univ fun y => bit (ψ (x * y) ≠ ψ x * ψ y) := by
  set N : ℝ := (Fintype.card P : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hdef : (mean univ fun x => mean univ fun y => bit (ψ (x * y) ≠ ψ x * ψ y)) =
      Calculus.homDefect ψ / (N * N) := by
    simp only [mean, ← sum_div, card_univ, div_div]
    rw [Calculus.homDefect_eq_sum]
    push_cast
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : ψ (x * y) = ψ x * ψ y <;> simp [h, bit]
  rw [hdef]
  by_cases h : 12 * Calculus.homDefect ψ ≤ Fintype.card P * Fintype.card P
  · obtain ⟨f, hf⟩ := Calculus.exists_monoidHom_of_homDefect ψ h
    refine ⟨f, ?_⟩
    have e : (mean univ fun x => bit (ψ x ≠ f x)) = #{x | f x ≠ ψ x} / N := by
      rw [mean, card_univ, card_filter, Nat.cast_sum]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      by_cases h : f x = ψ x
      · simp [h, bit]
      · simp [h, Ne.symm h, bit]
    rw [e, div_le_iff₀ hN0]
    have hf' : N * #{x | f x ≠ ψ x} ≤ 2 * Calculus.homDefect ψ := by
      rw [hN]; exact_mod_cast hf
    have : 12 * ((Calculus.homDefect ψ : ℝ) / (N * N)) * N = 12 * Calculus.homDefect ψ / N := by
      field_simp
    rw [this, le_div_iff₀ hN0]
    linarith [(Nat.cast_nonneg (Calculus.homDefect ψ) : (0 : ℝ) ≤ _)]
  · refine ⟨1, (mean_le_const univ_nonempty fun x _ => bit_le_one _).trans ?_⟩
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul, hN]
    exact_mod_cast (not_le.1 h).le

/-- An approximate homomorphism into a product is uniformly close to a homomorphism. -/
theorem exists_hom_near (ψ : (∀ i, G i) → ∀ i, G i) {T : ℝ}
    (hT : ∀ x y, ham (ψ (x * y)) (ψ x * ψ y) ≤ T) :
    ∃ φ : (∀ i, G i) →* (∀ i, G i), (∀ i, (∀ x, ψ x i = 1) → ∀ x, φ x i = 1) ∧
      ∀ x, ham (ψ x) (φ x) ≤ 25 * T := by
  have key : ∀ i, ∃ f : (∀ i, G i) →* G i, ((∀ x, ψ x i = 1) → ∀ x, f x = 1) ∧
      mean univ (fun x => bit (ψ x i ≠ f x)) ≤
        12 * mean univ fun x => mean univ fun y => bit (ψ (x * y) i ≠ ψ x i * ψ y i) := by
    intro i
    by_cases h : ∀ x, ψ x i = 1
    · exact ⟨1, fun _ _ => rfl, by simp [h, bit, mean]⟩
    · obtain ⟨f, hf⟩ := exists_hom_coord fun x => ψ x i
      exact ⟨f, fun h' => absurd h' h, hf⟩
  choose f hf1 hf2 using key
  let φ : (∀ i, G i) →* (∀ i, G i) := MonoidHom.pi f
  have havg : mean univ (fun x => ham (ψ x) (φ x)) ≤ 12 * T := by
    calc _ = ∑ i, lg G i * mean univ fun x => bit (ψ x i ≠ f i x) := by
          simp only [ham, mean_sum, mean_mul_left]; rfl
      _ ≤ ∑ i, lg G i * (12 * mean univ fun x => mean univ fun y =>
            bit (ψ (x * y) i ≠ ψ x i * ψ y i)) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf2 i) (lg_nonneg G i)
      _ = 12 * mean univ fun x => mean univ fun y => ham (ψ (x * y)) (ψ x * ψ y) := by
          simp only [ham, mean_sum, mean_mul_left, mul_sum, Pi.mul_apply, mul_left_comm]
      _ ≤ 12 * T := by
          gcongr
          exact mean_le_const univ_nonempty fun x _ =>
            mean_le_const univ_nonempty fun y _ => hT x y
  refine ⟨φ, fun i h x => hf1 i h x, fun x => ?_⟩
  have hpt : ∀ y ∈ (univ : Finset (∀ i, G i)), ham (ψ x) (φ x) ≤
      T + ham (ψ (x * y)) (φ (x * y)) + ham (ψ y) (φ y) := fun y _ => by
    have h2 := ham_triangle (ψ (x * y)) (φ (x * y)) (φ x * ψ y)
    have h3 := ham_triangle (ψ x * ψ y) (ψ (x * y)) (φ x * ψ y)
    rw [ham_mul_right] at h3
    rw [ham_comm (ψ x * ψ y)] at h3
    rw [map_mul] at h2 ⊢
    rw [ham_comm (φ x * φ y), ham_mul_left] at h2
    linarith [hT x y]
  have := le_mean_const univ_nonempty hpt
  rw [mean_add, mean_add, mean_const univ_nonempty,
    mean_univ_mul_left x fun y => ham (ψ y) (φ y)] at this
  linarith

/-! ### Lifts -/

/-- The ball of radius `3` projects onto the product over the coordinates of large degree. -/
theorem exists_triple_lift {L m : ℕ} {δ₀ : ℝ} (hG : ∀ i, Shared.VarjuHyp (G i) L m δ₀)
    {A : Finset (∀ i, G i)} (hA : A.Nonempty) {D : Fin n → ℕ} (hR : Regular A D)
    {I : Finset (Fin n)}
    (hI : ∀ i ∈ I, (Fintype.card (G i) : ℝ) ^ (3 - 1 / (L : ℝ)) ≤ (D i : ℝ) * D i * D i)
    (x : ∀ i, G i) : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, mask I (a * b * c) = mask I x := by
  have key : ∀ k ≤ n, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∀ i ∈ I, (i : ℕ) < k →
      a i * b i * c i = x i := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨a, ha⟩ := hA
      exact ⟨a, ha, a, ha, a, ha, fun i _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha, b, hb, c, hc, h⟩ := ih (Nat.le_of_succ_le hk)
      by_cases hi : (⟨k, hk⟩ : Fin n) ∈ I
      swap
      · refine ⟨a, ha, b, hb, c, hc, fun i hi' hik => h i hi' ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h' | h'
        · exact h'
        · exact absurd (show i = ⟨k, hk⟩ from Fin.ext h') (fun e => hi (e ▸ hi'))
      set i : Fin n := ⟨k, hk⟩
      have hcard : ∀ y ∈ A, (kids A i y : Set (G i)).ncard = D i := fun y hy => by
        rw [Set.ncard_coe_finset, hR i y hy]
      obtain ⟨a', ha', b', hb', c', hc', he⟩ := (hG i).mix (kids A i a) (kids A i b) (kids A i c)
        (by rw [hcard a ha, hcard b hb, hcard c hc]; exact hI i hi) (x i)
      obtain ⟨a₂, ha₂, pa, rfl⟩ := mem_kids.1 ha'
      obtain ⟨b₂, hb₂, pb, rfl⟩ := mem_kids.1 hb'
      obtain ⟨c₂, hc₂, pc, rfl⟩ := mem_kids.1 hc'
      refine ⟨a₂, ha₂, b₂, hb₂, c₂, hc₂, fun l hl hlk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlk with h' | h'
      · have e : ∀ {u v : ∀ i, G i}, pre k u = pre k v → u l = v l := fun {u v} huv => by
          simpa [pre, h'] using congrFun huv l
        rw [e pa, e pb, e pc]; exact h l hl h'
      · obtain rfl : l = i := Fin.ext h'
        exact he
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := key n le_rfl
  refine ⟨a, ha, b, hb, c, hc, funext fun i => ?_⟩
  by_cases hi : i ∈ I
  · rw [mask_of_mem _ hi, mask_of_mem _ hi]; exact h i hi i.2
  · rw [mask_of_notMem _ hi, mask_of_notMem _ hi]

/-! ### Sparse elements -/

/-- There are few elements of small weight. -/
theorem card_sparse_le (U : Finset (∀ i, G i)) {R : ℝ} (hU : ∀ u ∈ U, ham u 1 ≤ R) :
    (#U : ℝ) ≤ exp (n + R) := by
  have htot : ∑ u : ∀ i, G i, exp (-ham u 1) ≤ exp n := by
    have e : ∀ u : ∀ i, G i, exp (-ham u 1) =
        ∏ i, if u i = 1 then (1 : ℝ) else exp (-lg G i) := fun u => by
      rw [ham, ← sum_neg_distrib, Real.exp_sum]
      exact prod_congr rfl fun i _ => by by_cases h : u i = 1 <;> simp [h, bit]
    rw [sum_congr rfl fun u _ => e u,
      ← Fintype.prod_sum fun i (c : G i) => if c = 1 then (1 : ℝ) else exp (-lg G i)]
    calc _ ≤ ∏ _i : Fin n, exp 1 := by
          refine prod_le_prod₀ (fun i _ => sum_nonneg fun c _ => by split_ifs <;> positivity)
            fun i _ => ?_
          calc _ ≤ ∑ c : G i, ((if c = 1 then (1 : ℝ) else 0) + exp (-lg G i)) :=
                sum_le_sum fun c _ => by split_ifs <;> simp [(Real.exp_pos _).le]
            _ = 2 := by
                rw [sum_add_distrib, sum_ite_eq', sum_const, card_univ, nsmul_eq_mul, lg,
                  Real.exp_neg, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos),
                  mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
                norm_num
            _ ≤ _ := by linarith [Real.add_one_le_exp 1]
      _ = _ := by simp
  have h1 : (#U : ℝ) * exp (-R) ≤ ∑ u ∈ U, exp (-ham u 1) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun u hu => Real.exp_le_exp.2 (neg_le_neg (hU u hu))
  have h2 := h1.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ U)
    fun _ _ _ => (Real.exp_pos _).le).trans htot)
  have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos R).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at this

/-- The graph of a homomorphism from the coordinates in `I` to the others. -/
def graphSub (I : Finset (Fin n)) (φ : (∀ i, G i) →* (∀ i, G i)) : Subgroup (∀ i, G i) :=
  (mask Iᶜ).eqLocus (φ.comp (mask I))

theorem mask_mask (I : Finset (Fin n)) (x : ∀ i, G i) : mask I (mask I x) = mask I x :=
  mask_of_mem_supp (mask_mem_supp I x)

theorem mask_compl_eq {I : Finset (Fin n)} {x y : ∀ i, G i} (h : mask I x = mask I y) :
    mask Iᶜ x * (mask Iᶜ y)⁻¹ = x * y⁻¹ := by
  funext i
  simp only [Pi.mul_apply, Pi.inv_apply]
  by_cases hi : i ∈ I
  · have := congrFun h i
    rw [mask_of_mem _ hi, mask_of_mem _ hi] at this
    rw [mask_of_notMem _ (notMem_compl.2 hi), mask_of_notMem _ (notMem_compl.2 hi), this]
    simp
  · rw [mask_of_mem _ (mem_compl.2 hi), mask_of_mem _ (mem_compl.2 hi)]

theorem mask_compl_of_eq_one {I : Finset (Fin n)} {x : ∀ i, G i} (h : mask I x = 1) :
    mask Iᶜ x = x :=
  mask_of_mem_supp (mem_supp.2 fun i hi => by
    rw [← mask_of_mem x (notMem_compl.1 hi), h]; rfl)

theorem eq_of_mask_eq {I : Finset (Fin n)} {x y : ∀ i, G i} (h1 : mask I x = mask I y)
    (h2 : mask Iᶜ x = mask Iᶜ y) : x = y := by
  have := mask_compl_eq h1
  rw [h2, mul_inv_cancel] at this
  exact mul_inv_eq_one.1 this.symm

/-! ### Conjugates -/

theorem centralizer_ne_top {Q : Type} [Group Q] [IsSimpleGroup Q]
    (hna : ∃ g h : Q, g * h ≠ h * g) {c : Q} (hc : c ≠ 1) :
    Subgroup.centralizer ({c} : Set Q) ≠ ⊤ := fun h => by
  have hcen : c ∈ Subgroup.center Q := Subgroup.mem_center_iff.2 fun g =>
    Subgroup.mem_centralizer_singleton_iff.1 (h ▸ Subgroup.mem_top g)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h' | h'
  · rw [h'] at hcen; exact hc hcen
  · obtain ⟨g, g', hne⟩ := hna
    exact hne (Subgroup.mem_center_iff.1 (h' ▸ Subgroup.mem_top g' : g' ∈ Subgroup.center Q) g)

/-- A lower bound for the number of values of `f` on `X` from an upper bound on fibers. -/
theorem le_card_image_of_fibers {P Q : Type} [DecidableEq Q] {X : Finset P} (hX : X.Nonempty)
    (f : P → Q) {t : ℝ} (ht : 0 < t)
    (h : ∀ x ∈ X, (#{y ∈ X | f y = f x} : ℝ) / #X ≤ t) : 1 / t ≤ #(X.image f) := by
  have hX0 : (0 : ℝ) < #X := Nat.cast_pos.2 hX.card_pos
  have hc : (#X : ℝ) = ∑ b ∈ X.image f, (#{y ∈ X | f y = b} : ℝ) := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_image]
  have : (#X : ℝ) ≤ ∑ _b ∈ X.image f, t * #X := by
    nth_rw 1 [hc]
    refine sum_le_sum fun b hb => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    exact (div_le_iff₀ hX0).1 (h x hx)
  rw [sum_const, nsmul_eq_mul, ← mul_assoc] at this
  rw [div_le_iff₀ ht]
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hX0

/-! ### The bound -/

/-- **Growth from large degrees.** -/
theorem largeDeg {L m : ℕ} {δ₀ ε δ : ℝ} (hL : 0 < L) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hG : ∀ i, Shared.VarjuHyp (G i) L m δ₀)
    (hidx : ∀ i (H : Subgroup (G i)), H ≠ ⊤ → exp (lg G i / L) ≤ H.index)
    {X A : Finset (∀ i, G i)} (hAX : A ⊆ X) (hA : A.Nonempty) (hnc : NoConc X ε δ)
    {D : Fin n → ℕ} (hR : Regular A D) {I : Finset (Fin n)}
    (hI : ∀ i ∈ I, (Fintype.card (G i) : ℝ) ^ (3 - 1 / (L : ℝ)) ≤ (D i : ℝ) * D i * D i) :
    wt G I + ε / L * ((ε * wt G Iᶜ - δ * wt G univ - n) / 26) - δ * wt G univ ≤
      log #(bfin X 14) := by
  have hX : X.Nonempty := hA.mono hAX
  have hX0 : (0 : ℝ) < #X := Nat.cast_pos.2 hX.card_pos
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  -- lifts
  have hlift : ∀ x : ∀ i, G i, ∃ a ∈ bfin X 3, mask I a = mask I x := fun x => by
    obtain ⟨a, ha, b, hb, c, hc, h⟩ := exists_triple_lift hG hA hR hI x
    exact ⟨_, mul_mem_bfin (mul_mem_bfin (mem_bfin_of_mem (hAX ha) le_rfl)
      (mem_bfin_of_mem (hAX hb) le_rfl)) (mem_bfin_of_mem (hAX hc) le_rfl), h⟩
  choose lf hlf hlfm using hlift
  let ψ : (∀ i, G i) → ∀ i, G i := fun x => mask Iᶜ (lf (mask I x))
  have hψm : ∀ x, ψ (mask I x) = ψ x := fun x => by simp only [ψ, mask_mask]
  -- the heaviest element trivial on `I`
  set Z := {g ∈ bfin X 9 | mask I g = 1} with hZ
  obtain ⟨g, hgZ, hgmax⟩ := exists_max_image Z (fun g => ham g 1)
    ⟨1, mem_filter.2 ⟨one_mem_bfin, map_one _⟩⟩
  obtain ⟨hg9, hgI⟩ := mem_filter.1 hgZ
  set T := ham g 1 with hTdef
  have hT0 : 0 ≤ T := ham_nonneg _ _
  have hdiff : ∀ {C C' : ℕ} {a b : ∀ i, G i}, a ∈ bfin X C → b ∈ bfin X C' → C + C' ≤ 9 →
      mask I a = mask I b → ham (mask Iᶜ a) (mask Iᶜ b) ≤ T := fun ha hb hC he => by
    rw [ham_eq_mul_inv, mask_compl_eq he]
    exact hgmax _ (mem_filter.2 ⟨bfin_mono hC (mul_mem_bfin ha (inv_mem_bfin hb)), by
      rw [map_mul, map_inv, he, mul_inv_cancel]⟩)
  obtain ⟨φ, hφ1, hφ2⟩ := exists_hom_near ψ (T := T) fun x y => by
    simp only [ψ]
    rw [← map_mul]
    refine hdiff (hlf _) (mul_mem_bfin (hlf _) (hlf _)) le_rfl ?_
    rw [map_mul (mask I) (lf _), hlfm, hlfm, hlfm, mask_mask, mask_mask, mask_mask, map_mul]
  -- lower bound for `T`
  have hTlow : ε * wt G Iᶜ - δ * wt G univ - n ≤ 26 * T := by
    let u : (∀ i, G i) → ∀ i, G i := fun s => mask Iᶜ s * (φ (mask I s))⁻¹
    have hu : ∀ s ∈ X, ham (u s) 1 ≤ 26 * T := fun s hs => by
      rw [← ham_eq_mul_inv]
      have h1 : ham (mask Iᶜ s) (ψ s) ≤ T :=
        hdiff (mem_bfin_of_mem hs le_rfl) (hlf _) (by norm_num) (by rw [hlfm, mask_mask])
      have h2 := hφ2 (mask I s)
      rw [hψm] at h2
      linarith [ham_triangle (mask Iᶜ s) (ψ s) (φ (mask I s))]
    have hcard := card_sparse_le (X.image u) (R := 26 * T) fun v hv => by
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hv; exact hu s hs
    have hidxH := card_mul_exp_wt_le (I := Iᶜ) (H := graphSub I φ) fun x hx h1 => by
      have hm : mask I x = 1 := by
        rw [← map_one (mask (G := G) I)]
        funext i
        by_cases hi : i ∈ I
        · rw [mask_of_mem _ hi, mask_of_mem _ hi]; exact h1 i (notMem_compl.2 hi)
        · rw [mask_of_notMem _ hi, mask_of_notMem _ hi]
      have hx' : mask Iᶜ x = φ (mask I x) := hx
      rw [hm, map_one] at hx'
      exact eq_of_mask_eq (I := I) (by rw [hm, map_one]) (by rw [hx', map_one])
    have hlow := le_card_image_of_fibers hX u (Real.exp_pos _) fun s hs =>
      (card_div_le_cm (filter_subset _ _) (H := graphSub I φ) (g := u s) fun y hy => by
        change mask Iᶜ ((u s)⁻¹ * y) = φ (mask I ((u s)⁻¹ * y))
        have hum : ∀ t, mask I (u t) = 1 := fun t => by
          funext i
          by_cases hi : i ∈ I
          · rw [mask_of_mem _ hi]
            simp only [u, Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
            rw [mask_of_notMem _ (notMem_compl.2 hi), hφ1 i (fun x =>
              mask_of_notMem _ (notMem_compl.2 hi))]
            simp
          · rw [mask_of_notMem _ hi]; rfl
        have huc : mask Iᶜ (u s) = u s := mask_compl_of_eq_one (hum s)
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, huc, hum, map_one, inv_one, one_mul,
          ← (mem_filter.1 hy).2]
        simp only [u]; group).trans (hnc.le hε.le hδ (wt_nonneg G Iᶜ) hidxH (u s))
    rw [log_card_pi, one_div, ← Real.exp_neg] at hlow
    have := Real.exp_le_exp.1 (hlow.trans hcard)
    linarith
  -- conjugates of `g`
  set J := ({i | g i ≠ 1} : Finset (Fin n)) with hJ
  have hidxC := card_boxSub_le (L := L) J (fun i => Subgroup.centralizer {g i}) fun i hi => by
    have := (hG i).simple
    exact hidx i _ (centralizer_ne_top (hG i).nonabelian (mem_filter.1 hi).2)
  have hconj := le_card_image_of_fibers hX (fun s => s * g * s⁻¹) (Real.exp_pos _) fun s hs =>
    (card_div_le_cm (filter_subset _ _) (H := boxSub J fun i => Subgroup.centralizer {g i})
      (g := s) fun y hy i _ => by
        have h := congrFun (mem_filter.1 hy).2 i
        simp only [Pi.mul_apply, Pi.inv_apply] at h ⊢
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc (s i)⁻¹ * y i * g i = (s i)⁻¹ * (y i * g i * (y i)⁻¹) * y i := by group
          _ = (s i)⁻¹ * (s i * g i * (s i)⁻¹) * y i := by rw [h]
          _ = _ := by group).trans (hnc.le hε.le hδ (div_nonneg (wt_nonneg G J) hL0.le) hidxC s)
  rw [log_card_pi, one_div, ← Real.exp_neg, ← ham_one_eq_wt, ← hTdef] at hconj
  set Cn := X.image fun s => s * g * s⁻¹ with hCn
  have hCmem : ∀ c ∈ Cn, c ∈ bfin X 11 ∧ mask I c = 1 := fun c hc => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hc
    have h1 : s ∈ bfin X 1 := mem_bfin_of_mem hs le_rfl
    exact ⟨mul_mem_bfin (mul_mem_bfin h1 hg9) (inv_mem_bfin h1), by simp [hgI]⟩
  have hcount : #(Cn ×ˢ supp (G := G) I) ≤ #(bfin X 14) := by
    refine card_le_card_of_injOn (fun p => p.1 * lf p.2) ?_ ?_
    · rintro ⟨c, x⟩ hp
      obtain ⟨hc, -⟩ := mem_product.1 hp
      exact mul_mem_bfin (hCmem c hc).1 (hlf x)
    · rintro ⟨c, x⟩ hp ⟨c', x'⟩ hp' he
      obtain ⟨hc, hx⟩ := mem_product.1 hp
      obtain ⟨hc', hx'⟩ := mem_product.1 hp'
      simp only at he
      have := congrArg (mask I) he
      rw [map_mul, map_mul, (hCmem c hc).2, (hCmem c' hc').2, one_mul, one_mul, hlfm, hlfm,
        mask_of_mem_supp hx, mask_of_mem_supp hx'] at this
      subst this
      rw [mul_right_cancel he]
  rw [card_product] at hcount
  have hfin : exp (-(-ε * (T / L) + δ * wt G univ) + wt G I) ≤ #(bfin X 14) := by
    rw [Real.exp_add, ← card_supp (G := G) I]
    refine (mul_le_mul_of_nonneg_right hconj (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast hcount
  have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hfin)).2 hfin
  have h26 : (ε * wt G Iᶜ - δ * wt G univ - n) / 26 ≤ T := by linarith
  have := mul_le_mul_of_nonneg_left h26 (div_nonneg hε.le hL0.le)
  have e : -ε * (T / L) = -(ε / L * T) := by ring
  rw [e] at hlog
  linarith

end

end Expansion
