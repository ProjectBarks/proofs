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

public import SuperApproximation.Affine.Board
public import SuperApproximation.Multiscale.Word

/-!
# Escape from a hierarchy of subgroups in one finite simple group

`tree y s k o` is the product of `2 ^ k` letters interleaved with the constants `y j`.
`Hier` is a hierarchy of classes of subgroups. `Hier.fail_le`: with high probability over the
constants, the law of `tree y s k o` gives little mass to every coset of every member of the
`k`-th level of the hierarchy.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open Shared (ConjInv AlmostLe)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- The balanced product of the `2 ^ k` letters `s + o, …` interleaved with constants. -/
def tree {G : Type} (y : ℕ → G) (s : ℕ) : ℕ → ℕ → Wd G
  | 0, o => .var (s + o)
  | k + 1, o => .mul (tree y s k o) (.mul (.cst (y (o + 2 ^ k))) (tree y s k (o + 2 ^ k)))

theorem vars_tree {G : Type} (y : ℕ → G) (s k o : ℕ) :
    (tree y s k o).vars = List.range' (s + o) (2 ^ k) := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    simp only [tree, Wd.vars, ih, List.nil_append]
    rw [← add_assoc, List.range'_append_1, pow_succ, mul_two]

theorem len_tree {G : Type} (y : ℕ → G) (s k o : ℕ) : (tree y s k o).len + 1 = 2 * 2 ^ k := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    simp only [tree, Wd.len, pow_succ]
    have := ih o; have := ih (o + 2 ^ k); omega

theorem map_tree {G H : Type} (φ : G → H) (y : ℕ → G) (s k o : ℕ) :
    (tree y s k o).map φ = tree (fun j => φ (y j)) s k o := by
  induction k generalizing o <;> simp [tree, Wd.map, *]

theorem allC_tree {G : Type} {P : G → Prop} {y : ℕ → G} (s k o : ℕ)
    (h : ∀ j, o < j → j < o + 2 ^ k → P (y j)) : (tree y s k o).AllC P := by
  induction k generalizing o with
  | zero => trivial
  | succ k ih =>
    have hp : 0 < 2 ^ k := by positivity
    rw [pow_succ] at h
    exact ⟨ih o fun j h1 h2 => h j h1 (by omega), h _ (by omega) (by omega),
      ih _ fun j h1 h2 => h j (by omega) (by omega)⟩

theorem tree_congr {G : Type} {y y' : ℕ → G} (s k o : ℕ)
    (h : ∀ j, o < j → j < o + 2 ^ k → y j = y' j) : tree y s k o = tree y' s k o := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    have hp : 0 < 2 ^ k := by positivity
    rw [pow_succ] at h
    simp only [tree]
    rw [ih o fun j h1 h2 => h j h1 (by omega), h _ (by omega) (by omega),
      ih (o + 2 ^ k) fun j h1 h2 => h j (by omega) (by omega)]

/-- A hierarchy of classes of subgroups with `K` steps. -/
structure Hier (G : Type) [Group G] (L K : ℕ) (C : ℝ) where
  lev : ℕ → Set (Subgroup G)
  new : ℕ → Finset (Set (Subgroup G))
  lev_zero : lev 0 = {⊥}
  inv : ∀ k, ConjInv (lev k)
  lev_succ : ∀ k < K, ∀ H ∈ lev (k + 1), H ∈ lev k ∨ ∃ 𝒞 ∈ new k, H ∈ 𝒞
  card_new : ∀ k < K, (#(new k) : ℝ) ≤ C
  new_inv : ∀ k < K, ∀ 𝒞 ∈ new k, ConjInv 𝒞
  new_proper : ∀ k < K, ∀ 𝒞 ∈ new k, ∀ H ∈ 𝒞, H ≠ ⊤ ∧ H ≠ ⊥
  new_inter : ∀ k < K, ∀ 𝒞 ∈ new k, ∀ H₁ ∈ 𝒞, ∀ H₂ ∈ 𝒞, H₁ ≠ H₂ →
    ∃ H ∈ lev k, AlmostLe L (H₁ ⊓ H₂) H
  cover : ∀ H : Subgroup G, H ≠ ⊤ → ∃ H' ∈ lev K, AlmostLe L H H'

variable {G : Type} [Fintype G] [Group G] [DecidableEq G]

theorem exists_hier {L m : ℕ} {δ₀ : ℝ} (hG : Shared.VarjuHyp G L m δ₀) :
    Nonempty (Hier G L (m + 1) (1 + Real.log (Fintype.card G))) := by
  classical
  obtain ⟨cls, t, top, h0, ht, hcls, htop, hcov, hint, htint⟩ := hG.hier
  let lev : ℕ → Set (Subgroup G) := fun k =>
    {H | (∃ j ≤ k, j ≤ m ∧ H ∈ cls j) ∨ (m < k ∧ ∃ i, H ∈ top i)}
  let new : ℕ → Finset (Set (Subgroup G)) := fun k =>
    if k < m then {cls (k + 1)} else univ.image top
  have hlog : 0 ≤ Real.log (Fintype.card G) := (Nat.cast_nonneg t).trans ht
  refine ⟨⟨lev, new, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext H
    simp only [lev, Set.mem_ofPred_eq, Nat.le_zero, Nat.not_lt_zero, false_and, or_false]
    constructor
    · rintro ⟨j, rfl, -, h⟩; rwa [h0] at h
    · intro h; exact ⟨0, rfl, Nat.zero_le _, h0 ▸ h⟩
  · rintro k H (⟨j, hj, hjm, hH⟩ | ⟨hk, i, hH⟩) g
    · exact Or.inl ⟨j, hj, hjm, (hcls j hjm).1 H hH g⟩
    · exact Or.inr ⟨hk, i, (htop i).1 H hH g⟩
  · rintro k hk H (⟨j, hj, hjm, hH⟩ | ⟨hk', i, hH⟩)
    · rcases Nat.lt_or_ge k j with h | h
      · obtain rfl : j = k + 1 := by omega
        exact Or.inr ⟨cls (k + 1), by simp [new, show k < m by omega], hH⟩
      · exact Or.inl (Or.inl ⟨j, h, hjm, hH⟩)
    · exact Or.inr ⟨top i, by simp [new, show ¬ k < m by omega], hH⟩
  · intro k _
    simp only [new]
    split_ifs
    · simp; linarith
    · have : (#(univ.image top) : ℝ) ≤ t := by
        exact_mod_cast card_image_le.trans (by simp : #(univ : Finset (Fin t)) ≤ t)
      linarith
  · intro k _ 𝒞 hC
    simp only [new] at hC
    split_ifs at hC with hk
    · rw [mem_singleton.1 hC]; exact (hcls _ hk).1
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hC; exact (htop i).1
  · intro k _ 𝒞 hC H hH
    simp only [new] at hC
    split_ifs at hC with hk
    · rw [mem_singleton.1 hC] at hH
      exact ⟨((hcls _ hk).2 H hH).1, ((hcls _ hk).2 H hH).2 (Nat.succ_pos _)⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hC; exact (htop i).2 H hH
  · intro k hk 𝒞 hC H₁ h₁ H₂ h₂ hne
    simp only [new] at hC
    split_ifs at hC with hk'
    · rw [mem_singleton.1 hC] at h₁ h₂
      obtain ⟨j, hj, H, hH, hL⟩ := hint _ hk' H₁ h₁ H₂ h₂ hne
      exact ⟨H, Or.inl ⟨j, by omega, by omega, hH⟩, hL⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hC
      obtain ⟨j, hj, H, hH, hL⟩ := htint i H₁ h₁ H₂ h₂ hne
      exact ⟨H, Or.inl ⟨j, by omega, hj, hH⟩, hL⟩
  · intro H hH
    obtain ⟨H', ⟨j, hj, h⟩ | ⟨i, h⟩, hL⟩ := hcov H hH
    · exact ⟨H', Or.inl ⟨j, by omega, hj, h⟩, hL⟩
    · exact ⟨H', Or.inr ⟨Nat.lt_succ_self _, i, h⟩, hL⟩

/-- The members of `𝒞` of mass larger than `τ`. -/
def heavy (μ : G → ℝ) (𝒞 : Set (Subgroup G)) (τ : ℝ) : Finset (Subgroup G) :=
  @filter _ (fun H : Subgroup G => H ∈ 𝒞 ∧ τ < mass μ (· ∈ H))
    (fun _ => Classical.propDecidable _) (@univ _ (Fintype.ofFinite _))

theorem mem_heavy {μ : G → ℝ} {𝒞 : Set (Subgroup G)} {τ : ℝ} {H : Subgroup G} :
    H ∈ heavy μ 𝒞 τ ↔ H ∈ 𝒞 ∧ τ < mass μ (· ∈ H) := by
  unfold heavy; simp only [mem_filter, mem_univ, true_and]

theorem card_heavy_le {L : ℕ} {μ : G → ℝ} (hμ : IsProb μ) {𝒞 𝒟 : Set (Subgroup G)} {s τ : ℝ}
    (hD : Spread μ 𝒟 s) (hτ : 0 < τ) (hc : 2 * (L * s) ≤ τ ^ 2)
    (hint : ∀ H₁ ∈ 𝒞, ∀ H₂ ∈ 𝒞, H₁ ≠ H₂ → ∃ H ∈ 𝒟, AlmostLe L (H₁ ⊓ H₂) H) :
    #(heavy μ 𝒞 τ) * τ ≤ 2 := by
  refine card_mul_le_two hμ _ (fun H x => x ∈ H) hτ hc (fun H hH => (mem_heavy.1 hH).2.le)
    fun H₁ h₁ H₂ h₂ hne => ?_
  obtain ⟨H, hH, hL⟩ := hint H₁ (mem_heavy.1 h₁).1 H₂ (mem_heavy.1 h₂).1 hne
  have := cm_le_of_almostLe hμ.nonneg hL (hD H hH) 1
  rwa [cm_one] at this

/-- The constants `y` with `y⁻¹ H₁ y = H₂` lie in one coset of the normalizer. -/
theorem mass_cj_le {ω : G → ℝ} (hω : ∀ x, 0 ≤ ω x) {β : ℝ} (hβ : 0 ≤ β)
    (hsp : Spread ω {H | H ≠ ⊤} β) {H₁ H₂ : Subgroup G}
    (hN : Subgroup.normalizer (H₂ : Set G) ≠ ⊤) :
    mass ω (fun y => cj y⁻¹ H₁ = H₂) ≤ β := by
  by_cases hex : ∃ y₀, cj y₀⁻¹ H₁ = H₂
  · obtain ⟨y₀, h₀⟩ := hex
    refine (mass_mono hω fun y hy => ?_).trans (hsp _ hN y₀)
    rw [← cj_eq_self_iff]
    calc cj (y₀⁻¹ * y) H₂ = cj (y₀⁻¹ * y) (cj y⁻¹ H₁) := by rw [hy]
      _ = H₂ := by rw [cj_cj, mul_inv_cancel_right, h₀]
  · rw [mass_eq_zero _ fun y hy => hex ⟨y, hy⟩]; exact hβ

namespace Hier

variable {L K : ℕ} {C : ℝ} (T : Hier G L K C)

/-- One step up the hierarchy. -/
theorem step_le [IsSimpleGroup G] {k : ℕ} (hk : k < K) {u v ω : G → ℝ} (hu : IsProb u)
    (hv : IsProb v) (hω : ∀ x, 0 ≤ ω x) {s t β : ℝ} (ht : 0 < t) (hst : s ≤ 2 * t)
    (hc : 2 * (L * s) ≤ (t ^ 2) ^ 2) (hβ : 0 ≤ β) (hsp : Spread ω {H | H ≠ ⊤} β)
    (h1 : Spread u (T.lev k) s) (h2 : Spread v (T.lev k) s) :
    mass ω (fun y => ¬ Spread (avg u (avg (pt y) v)) (T.lev (k + 1)) (2 * t)) ≤
      C * ((2 / t ^ 2) ^ 2 * β) := by
  classical
  set μ₁ := avg (flp u) u
  set μ₂ := avg v (flp v)
  have hμ₁ : IsProb μ₁ := (isProb_flp hu).mul hu
  have hμ₂ : IsProb μ₂ := hv.mul (isProb_flp hv)
  have hτ : 0 < t ^ 2 := by positivity
  have c1 : ∀ 𝒞 ∈ T.new k, (#(heavy μ₁ 𝒞 (t ^ 2)) : ℝ) ≤ 2 / t ^ 2 := fun 𝒞 hC =>
    (le_div_iff₀ hτ).2 (card_heavy_le hμ₁ (h1.left (isProb_flp hu)) hτ hc (T.new_inter k hk 𝒞 hC))
  have c2 : ∀ 𝒞 ∈ T.new k, (#(heavy μ₂ 𝒞 (t ^ 2)) : ℝ) ≤ 2 / t ^ 2 := fun 𝒞 hC =>
    (le_div_iff₀ hτ).2 (card_heavy_le hμ₂ (h2.right (T.inv k) (isProb_flp hv)) hτ hc
      (T.new_inter k hk 𝒞 hC))
  set bad : G → Prop := fun y => ∃ 𝒞 ∈ T.new k, ∃ H₁ ∈ heavy μ₁ 𝒞 (t ^ 2),
    ∃ H₂ ∈ heavy μ₂ 𝒞 (t ^ 2), cj y⁻¹ H₁ = H₂
  have hsub : ∀ y, ¬ Spread (avg u (avg (pt y) v)) (T.lev (k + 1)) (2 * t) → bad y := by
    intro y hy
    unfold Spread at hy
    push Not at hy
    obtain ⟨H, hH, g, hg⟩ := hy
    rcases T.lev_succ k hk H hH with hH | ⟨𝒞, hC, hH⟩
    · exact absurd hg (not_lt.2 ((h2.left (isProb_pt y)).left hu H hH g |>.trans hst))
    obtain ⟨c, hc1, hc2⟩ := exists_heavy_pair hu hv ht.le hg
    have hinv := T.new_inv k hk 𝒞 hC
    exact ⟨𝒞, hC, cj c H, mem_heavy.2 ⟨hinv H hH c, hc1⟩, _,
      mem_heavy.2 ⟨hinv _ (hinv H hH c) y⁻¹, hc2⟩, rfl⟩
  refine (mass_mono hω hsub).trans ((mass_exists_le hω _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (T.card_new k hk) (by positivity))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun 𝒞 hC => (mass_exists_le hω _ _).trans ?_
  calc _ ≤ ∑ _H₁ ∈ heavy μ₁ 𝒞 (t ^ 2), 2 / t ^ 2 * β := by
        refine sum_le_sum fun H₁ _ => (mass_exists_le hω _ _).trans ?_
        refine (sum_le_card_nsmul _ _ β fun H₂ hH₂ => ?_).trans ?_
        · obtain ⟨a, b⟩ := T.new_proper k hk 𝒞 hC H₂ (mem_heavy.1 hH₂).1
          exact mass_cj_le hω hβ hsp (normalizer_ne_top b a)
        · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (c2 𝒞 hC) hβ
    _ ≤ (2 / t ^ 2) * (2 / t ^ 2 * β) := by
        rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (c1 𝒞 hC) (by positivity)
    _ = _ := by ring

/-- The probability that the tree of depth `k` fails to be spread at level `k`. -/
theorem fail_le [IsSimpleGroup G] {α : Type} [One α] {B : Finset α} (hB : B.Nonempty)
    (φ : α → G) {N : ℕ} {S : ℕ → Finset G} (hS : ∀ j, (S j).Nonempty) (th : ℕ → ℝ) {β η : ℝ}
    (h0 : ∀ j, Spread (unif (S j)) {⊥} (th 0)) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hsp : Spread (push B φ) {H | H ≠ ⊤} β)
    (hth : ∀ k < K, 0 < th (k + 1) / 2 ∧ th k ≤ 2 * (th (k + 1) / 2) ∧
      2 * (L * th k) ≤ ((th (k + 1) / 2) ^ 2) ^ 2 ∧ C * ((2 / (th (k + 1) / 2) ^ 2) ^ 2 * β) ≤ η)
    (s : ℕ) : ∀ k ≤ K, ∀ o, o + 2 ^ k ≤ N →
    mean (box (fun _ => B) N) (fun y =>
      bit (¬ Spread ((tree (fun j => φ (rd y j)) s k o).law S) (T.lev k) (th k))) ≤
      3 ^ k * η := by
  set Ω := box (fun _ => B) N with hΩ
  have hne : Ω.Nonempty := box_nonempty fun _ _ => hB
  intro k
  induction k with
  | zero =>
    intro _ o _
    rw [mean_congr (g := fun _ => 0) fun y _ => bit_neg (not_not.2 (by
      rw [T.lev_zero]; exact h0 _))]
    rw [mean_const hne]; positivity
  | succ k ih =>
    intro hk o ho
    have hk' : k < K := hk
    rw [pow_succ] at ho
    have hp : 0 < 2 ^ k := by positivity
    obtain ⟨ht, hst, hc, hCη⟩ := hth k hk'
    set mid := o + 2 ^ k with hmid
    let l₁ : (ℕ → α) → G → ℝ := fun y => (tree (fun j => φ (y j)) s k o).law S
    let l₂ : (ℕ → α) → G → ℝ := fun y => (tree (fun j => φ (y j)) s k mid).law S
    let f₁ : (G → ℝ) → ℝ := fun u => bit (¬ Spread u (T.lev k) (th k))
    let f₃ : (G → ℝ) → (G → ℝ) → G → ℝ := fun u v c =>
      bit (Spread u (T.lev k) (th k) ∧ Spread v (T.lev k) (th k) ∧
        ¬ Spread (avg u (avg (pt c) v)) (T.lev (k + 1)) (th (k + 1)))
    have d₁ : DepOn (fun j => j < mid) l₁ := fun y y' h => by
      exact congrArg (Wd.law S) (tree_congr s k o fun j _ h2 => congrArg φ (h j h2))
    have d₂ : DepOn (fun j => mid < j) l₂ := fun y y' h => by
      exact congrArg (Wd.law S) (tree_congr s k mid fun j h1 _ => congrArg φ (h j h1))
    have i1 : mean Ω (fun y => f₁ (l₁ (rd y))) ≤ 3 ^ k * η := ih hk'.le o (by omega)
    have i2 : mean Ω (fun y => f₁ (l₂ (rd y))) ≤ 3 ^ k * η := ih hk'.le mid (by omega)
    have hbound : ∀ u v, IsProb u → IsProb v → mean B (fun b => f₃ u v (φ b)) ≤ η := by
      intro u v hu hv
      by_cases h : Spread u (T.lev k) (th k) ∧ Spread v (T.lev k) (th k)
      · have := T.step_le hk' hu hv (isProb_push hB φ).nonneg ht hst hc hβ hsp h.1 h.2
        rw [show 2 * (th (k + 1) / 2) = th (k + 1) by ring, mass_push] at this
        refine le_trans (le_of_eq (mean_congr fun b _ => bit_congr ?_)) (this.trans hCη)
        exact ⟨fun h' => h'.2.2, fun h' => ⟨h.1, h.2, h'⟩⟩
      · simp only [f₃]
        rw [mean_congr (g := fun _ => 0) fun b _ => bit_neg fun h' => h ⟨h'.1, h'.2.1⟩,
          mean_const hB]
        exact hη
    have i3 : mean Ω (fun y => f₃ (l₁ (rd y)) (l₂ (rd y)) (φ (rd y mid))) ≤ η := by
      rw [hΩ, mean_box_indep (I := fun j => ¬ j = mid) (f := fun y => (l₁ y, l₂ y))
        (g := fun y => φ (y mid))
        (fun y y' h => Prod.ext (d₁ y y' fun j hj => h j (by omega))
          (d₂ y y' fun j hj => h j (by omega)))
        (fun y y' h => congrArg φ (h mid (not_not.2 rfl))) fun p c => f₃ p.1 p.2 c]
      refine mean_le_const hne fun y _ => ?_
      rw [mean_box_coord (S := fun _ => B) (fun _ _ => hB) (by omega : mid < N)
        fun b => f₃ (l₁ (rd y)) (l₂ (rd y)) (φ b)]
      exact hbound _ _ (Wd.isProb_law _ fun j _ => hS j) (Wd.isProb_law _ fun j _ => hS j)
    calc _ ≤ mean Ω (fun y => f₁ (l₁ (rd y)) + f₁ (l₂ (rd y)) +
          f₃ (l₁ (rd y)) (l₂ (rd y)) (φ (rd y mid))) := by
          refine mean_mono fun y _ => ?_
          have n1 : 0 ≤ f₁ (l₁ (rd y)) := bit_nonneg _
          have n2 : 0 ≤ f₁ (l₂ (rd y)) := bit_nonneg _
          have n3 : 0 ≤ f₃ (l₁ (rd y)) (l₂ (rd y)) (φ (rd y mid)) := bit_nonneg _
          by_cases a : Spread (l₁ (rd y)) (T.lev k) (th k)
          · by_cases b : Spread (l₂ (rd y)) (T.lev k) (th k)
            · have : bit (¬ Spread ((tree (fun j => φ (rd y j)) s (k + 1) o).law S)
                  (T.lev (k + 1)) (th (k + 1))) ≤ f₃ (l₁ (rd y)) (l₂ (rd y)) (φ (rd y mid)) :=
                bit_mono fun h => ⟨a, b, h⟩
              linarith
            · have e : f₁ (l₂ (rd y)) = 1 := bit_pos b
              exact (bit_le_one _).trans (by linarith)
          · have e : f₁ (l₁ (rd y)) = 1 := bit_pos a
            exact (bit_le_one _).trans (by linarith)
      _ ≤ _ := by
          rw [mean_add, mean_add, pow_succ]
          have : 0 ≤ (3 : ℝ) ^ k * η := by positivity
          have : η ≤ 3 ^ k * η := le_mul_of_one_le_left hη (one_le_pow₀ (by norm_num))
          linarith

/-- Spread on the last level gives spread on all proper subgroups. -/
theorem spread_all {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) {t : ℝ} (h : Spread μ (T.lev K) t) :
    Spread μ {H | H ≠ ⊤} (L * t) := fun H hH g => by
  obtain ⟨H', hH', hL⟩ := T.cover H hH
  exact cm_le_of_almostLe hμ hL (h H' hH') g

end Hier

end

end Expansion
