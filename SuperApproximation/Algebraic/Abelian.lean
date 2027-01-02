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

public import SuperApproximation.Multiscale.Regular
public import SuperApproximation.Multiscale.Word

/-!
# Expanders have bounded abelian quotients
-/

@[expose] public section

set_option linter.all false

namespace ModelSetup

open Finset Expansion

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

noncomputable section

open Classical

variable {G A : Type} [Group G] [Fintype G] [CommGroup A] (π : G →* A) {k : ℕ} (s : Fin k → G)

/-- Products `∏ π(s i) ^ e i` with all exponents below `n`. -/
def box (n : ℕ) : Finset A :=
  (univ : Finset (Fin k → Fin n)).image fun e => ∏ i, π (s i) ^ (e i : ℕ)

theorem card_box_le (n : ℕ) : #(box π s n) ≤ n ^ k :=
  card_image_le.trans (by simp)

theorem box_mono (n : ℕ) : box π s n ⊆ box π s (n + 1) := by
  intro a ha
  obtain ⟨e, -, rfl⟩ := mem_image.1 ha
  exact mem_image.2 ⟨fun i => (e i).castSucc, mem_univ _, rfl⟩

theorem mul_mem_box {n : ℕ} (j : Fin k) {a : A} (ha : a ∈ box π s n) :
    π (s j) * a ∈ box π s (n + 1) := by
  obtain ⟨e, -, rfl⟩ := mem_image.1 ha
  refine mem_image.2 ⟨Function.update (fun i => (e i).castSucc) j (e j).succ, mem_univ _, ?_⟩
  have : ∀ i, π (s i) ^ ((Function.update (fun i => (e i).castSucc) j (e j).succ i : Fin (n + 1)) : ℕ)
      = (if i = j then π (s j) else 1) * π (s i) ^ (e i : ℕ) := fun i => by
    by_cases h : i = j
    · subst h; simp [pow_succ']
    · simp [h]
  simp only [this, prod_mul_distrib]
  simp

/-- The preimage of a finite set. -/
def pre (B : Finset A) : Finset G := univ.filter fun x => π x ∈ B

theorem mem_pre {B : Finset A} {x : G} : x ∈ pre π B ↔ π x ∈ B := by simp [pre]

/-- The kernel as a finite set. -/
def kerF : Finset G := pre π {1}

theorem card_pre_le (B : Finset A) : #(pre π B) ≤ #B * #(kerF π) := by
  have hsub : pre π B ⊆ B.biUnion fun b => (kerF π).image (Function.invFun π b * ·) := by
    intro x hx
    refine mem_biUnion.2 ⟨π x, (mem_pre π).1 hx, mem_image.2 ⟨(Function.invFun π (π x))⁻¹ * x,
      (mem_pre π).2 ?_, by simp⟩⟩
    rw [mem_singleton, map_mul, map_inv, Function.invFun_eq (f := π) ⟨x, rfl⟩, inv_mul_cancel]
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    ((sum_le_sum fun b _ => card_image_le).trans (by simp)))

theorem mul_card_le {M : ℕ} (r : Fin M → G) (hr : Function.Injective fun i => π (r i)) :
    M * #(kerF π) ≤ Fintype.card G := by
  have : #((univ : Finset (Fin M)) ×ˢ kerF π) ≤ #(univ : Finset G) := by
    refine card_le_card_of_injOn (fun p => r p.1 * p.2) (fun _ _ => mem_univ _) ?_
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy e
    have hx' : π x = 1 := mem_singleton.1 ((mem_pre π).1 (mem_product.1 hx).2)
    have hy' : π y = 1 := mem_singleton.1 ((mem_pre π).1 (mem_product.1 hy).2)
    have hij : i = j := hr (by simpa [hx', hy'] using congrArg π e)
    subst hij
    simpa using e
  simpa using this

theorem card_kerF_pos : 0 < #(kerF π) := card_pos.2 ⟨1, (mem_pre π).2 (by simp)⟩

theorem boundary_box_le (n : ℕ) :
    boundary (univ.image s) (pre π (box π s n)) ≤
      k * (#(pre π (box π s (n + 1))) - #(pre π (box π s n))) := by
  have hsub : pre π (box π s n) ⊆ pre π (box π s (n + 1)) := fun x hx =>
    (mem_pre π).2 (box_mono π s n ((mem_pre π).1 hx))
  unfold boundary
  refine (sum_le_card_nsmul _ _ (#(pre π (box π s (n + 1))) - #(pre π (box π s n)))
    fun t ht => ?_).trans ?_
  · obtain ⟨j, -, rfl⟩ := mem_image.1 ht
    rw [← card_sdiff_of_subset hsub]
    refine card_le_card_of_injOn (s j * ·) (fun x hx => ?_) (mul_right_injective _).injOn
    obtain ⟨hx, hn⟩ := mem_filter.1 (mem_coe.1 hx)
    refine mem_coe.2 (mem_sdiff.2 ⟨(mem_pre π).2 ?_, hn⟩)
    rw [map_mul]; exact mul_mem_box π s j ((mem_pre π).1 hx)
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_image_le.trans (by simp))

/-- A finite group whose Cayley graph on `k` generators has Cheeger constant `c` has no
abelian quotient with `M` elements. -/
theorem exists_abelian_bound (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℕ, ∀ (G A : Type) [Group G] [Fintype G] [DecidableEq G] [CommGroup A]
      (π : G →* A) (s : Fin k → G), CayleyExpands (univ.image s) c →
        ∀ r : Fin M → G, ¬ Function.Injective fun i => π (r i) := by
  set ρ : ℝ := 1 + c / (k + 1) with hρ
  have hρ1 : 1 < ρ := by rw [hρ]; have : 0 < c / (k + 1) := by positivity
                         linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨n, hn, hn0⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt k hρ1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / ρ by positivity))).and
    (Filter.eventually_gt_atTop 0)).exists
  rw [div_lt_div_iff₀ (by positivity) hρ0, one_mul] at hn
  refine ⟨2 * n ^ k, fun G A _ _ inst _ π s hE r hr => ?_⟩
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hG := mul_card_le π r hr
  have hK : (0 : ℝ) < #(kerF π) := by exact_mod_cast card_kerF_pos π
  set W : ℕ → ℝ := fun m => #(pre π (box π s m)) with hW
  have hWle : ∀ m, m ≤ n → 2 * #(pre π (box π s m)) ≤ Fintype.card G := fun m hm => by
    have h1 := (card_pre_le π (box π s m)).trans (Nat.mul_le_mul_right _
      ((card_box_le π s m).trans (Nat.pow_le_pow_left hm k)))
    calc 2 * _ ≤ 2 * (n ^ k * #(kerF π)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
      _ ≤ _ := hG
  have grow : ∀ m, m + 1 ≤ n → ρ ^ m * #(kerF π) ≤ W (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : kerF π ⊆ pre π (box π s 1) := fun x hx => by
        rw [kerF, mem_pre, mem_singleton] at hx
        rw [mem_pre, hx]
        exact mem_image.2 ⟨fun _ => 0, mem_univ _, by simp⟩
      simp only [pow_zero, one_mul, hW]
      exact_mod_cast card_le_card this
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hE _ (hWle (m + 1) (by omega))
      have h3 := boundary_box_le π s (m + 1)
      have hsub : #(pre π (box π s (m + 1))) ≤ #(pre π (box π s (m + 1 + 1))) :=
        card_le_card fun x hx => (mem_pre π).2 (box_mono π s _ ((mem_pre π).1 hx))
      have h3' : (boundary (univ.image s) (pre π (box π s (m + 1))) : ℝ) ≤
          k * (W (m + 1 + 1) - W (m + 1)) := by
        have := (Nat.cast_le (α := ℝ)).2 h3
        rwa [Nat.cast_mul, Nat.cast_sub hsub] at this
      have hdiff : 0 ≤ W (m + 1 + 1) - W (m + 1) := sub_nonneg.2 (Nat.cast_le.2 hsub)
      have h4 : ρ * W (m + 1) ≤ W (m + 1 + 1) := by
        have : c * W (m + 1) / (k + 1) ≤ W (m + 1 + 1) - W (m + 1) := by
          rw [div_le_iff₀ (by positivity)]
          change c * W (m + 1) ≤ _ at h2
          linarith
        rw [hρ]
        have e : (1 + c / (k + 1)) * W (m + 1) = W (m + 1) + c * W (m + 1) / (k + 1) := by ring
        linarith
      calc ρ ^ (m + 1) * #(kerF π) = ρ * (ρ ^ m * #(kerF π)) := by ring
        _ ≤ ρ * W (m + 1) := mul_le_mul_of_nonneg_left h1 hρ0.le
        _ ≤ _ := h4
  rcases n with _ | m
  · exact absurd hn0 (lt_irrefl 0)
  · have h1 := grow m le_rfl
    have h2 : W (m + 1) ≤ ((m + 1 : ℕ) : ℝ) ^ k * #(kerF π) := by
      simp only [hW]
      exact_mod_cast (card_pre_le π _).trans (Nat.mul_le_mul_right _ (card_box_le π s (m + 1)))
    rw [pow_succ, mul_lt_mul_iff_left₀ hρ0] at hn
    have := mul_lt_mul_of_pos_right hn hK
    linarith

end

end ModelSetup
