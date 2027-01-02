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

public import SuperApproximation.Expansion.Compare
public import SuperApproximation.Multiscale.Gowers

/-!
# From small sets to all sets

The argument of Abért and Elek (arXiv 1005.3188): in a Cayley graph, expansion of
sets of size at most `|G| / (2k)` implies expansion of all sets of size at most `|G| / 2`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

/-- The indicator function of a finite set. -/
def ind (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0

theorem ind_of_mem {A : Finset G} {x : G} (h : x ∈ A) : ind A x = 1 := ite_eq_left h
theorem ind_of_notMem {A : Finset G} {x : G} (h : x ∉ A) : ind A x = 0 := ite_eq_right h

theorem ind_cases (A : Finset G) (x : G) : ind A x = 0 ∨ ind A x = 1 := by
  unfold ind; split_ifs <;> simp

theorem ind_nonneg (A : Finset G) (x : G) : 0 ≤ ind A x := by
  unfold ind; split_ifs <;> norm_num

theorem sum_ind (A : Finset G) : ∑ x, ind A x = #A := by simp [ind]

theorem sum_ind_right (A : Finset G) (g : G) : ∑ x, ind A (x * g) = #A :=
  (sum_mul_right' g (ind A)).trans (sum_ind A)

theorem sum_ind_left (A : Finset G) (g : G) : ∑ x, ind A (g * x) = #A :=
  (sum_mul_left' g (ind A)).trans (sum_ind A)

/-- The number of edges leaving `A` under `s`. -/
def out (s : G) (A : Finset G) : ℝ := ∑ x, if x ∈ A ∧ s * x ∉ A then 1 else 0

theorem out_nonneg (s : G) (A : Finset G) : 0 ≤ out s A :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem sh_ind (s : G) (A : Finset G) : sh s (ind A) = 2 * out s A := by
  have e1 : sh s (ind A) = out s A + ∑ x, if x ∉ A ∧ s * x ∈ A then (1 : ℝ) else 0 := by
    rw [sh, out, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h1 : x ∈ A <;> by_cases h2 : s * x ∈ A <;> simp [ind, h1, h2]
  have e2 : ∑ x, (if x ∉ A ∧ s * x ∈ A then (1 : ℝ) else 0) = out s A := by
    have e3 : ∑ x, (ind A (s * x) - ind A x) = 0 := by
      rw [sum_sub_distrib, sum_ind_left, sum_ind, sub_self]
    rw [← sub_eq_zero, out, ← sum_sub_distrib]
    refine Eq.trans ?_ e3
    refine sum_congr rfl fun x _ => ?_
    by_cases h1 : x ∈ A <;> by_cases h2 : s * x ∈ A <;> simp [ind, h1, h2]
  rw [e1, e2]; ring

theorem cut_push {α : Type*} (Ω : Finset α) (φ : α → G) (A : Finset G) :
    2 * #Ω * cut (push Ω φ) A = en Ω φ (ind A) := by
  change 2 * #Ω * ∑ s, push Ω φ s * out s A = _
  rw [sum_push_mul, en]
  simp only [sh_ind, ← mul_sum]
  rcases Ω.eq_empty_or_nonempty with rfl | h
  · simp
  have : (0 : ℝ) < #Ω := Nat.cast_pos.2 h.card_pos
  field_simp

theorem en_ind_of_gap {Γ : Type*} [Group Γ] {Ω : Finset Γ} (hΩ : Ω.Nonempty) {φ : Γ →* G}
    {c : ℝ} (hc : 0 ≤ c) (H : Gap (push Ω φ) c) {A : Finset G}
    (hA : 2 * #A ≤ Fintype.card G) : c * #Ω * #A ≤ en Ω φ (ind A) := by
  rw [← cut_push]
  have := mul_le_mul_of_nonneg_left (H.expands hc A hA) (show (0 : ℝ) ≤ 2 * #Ω by positivity)
  linarith

theorem gap_of_en_ind {Γ : Type*} [Group Γ] {Ω : Finset Γ} (hΩ : Ω.Nonempty) {φ : Γ →* G}
    {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ A : Finset G, 2 * #A ≤ Fintype.card G → c * #A ≤ en Ω φ (ind A)) :
    Gap (push Ω φ) ((c / (2 * #Ω)) ^ 2 / 8) := by
  have h0 : (0 : ℝ) < #Ω := Nat.cast_pos.2 hΩ.card_pos
  have E : Expands (push Ω φ) (c / (2 * #Ω)) := fun A hA => by
    rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
    rw [cut_push]; exact H A hA
  have := E.gap (isProb_push hΩ φ).nonneg (by positivity)
    (by rw [(isProb_push hΩ φ).sum_eq]; norm_num)
  rwa [(isProb_push hΩ φ).sum_eq, mul_one] at this

/-! ### Overlaps with right translates -/

/-- `B ∩ B g⁻¹`. -/
def meet (B : Finset G) (g : G) : Finset G := {x ∈ B | x * g ∈ B}

theorem ind_meet (B : Finset G) (g x : G) : ind (meet B g) x = ind B x * ind B (x * g) := by
  by_cases h1 : x ∈ B <;> by_cases h2 : x * g ∈ B <;> simp [ind, meet, h1, h2]

theorem card_meet (B : Finset G) (g : G) : (#(meet B g) : ℝ) = ∑ x, ind B x * ind B (x * g) := by
  simp only [← ind_meet, sum_ind]

theorem meet_one (B : Finset G) : meet B 1 = B := by ext; simp [meet]

theorem card_meet_inv (B : Finset G) (g : G) : (#(meet B g⁻¹) : ℝ) = #(meet B g) := by
  rw [card_meet, card_meet, ← sum_mul_right' g]
  exact sum_congr rfl fun x _ => by rw [mul_inv_cancel_right, mul_comm]

theorem card_meet_mul (B : Finset G) (g h : G) :
    (#(meet B g) : ℝ) + #(meet B h) ≤ #B + #(meet B (g * h)) := by
  rw [card_meet, card_meet, card_meet, ← sum_ind_right B g,
    ← sum_mul_right' g fun x => ind B x * ind B (x * h), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  rcases ind_cases B x with h1 | h1 <;> rcases ind_cases B (x * g) with h2 | h2 <;>
    rcases ind_cases B (x * g * h) with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num

theorem sum_card_meet (B : Finset G) : ∑ g, (#(meet B g) : ℝ) = #B * #B := by
  simp only [card_meet]
  rw [sum_comm]
  simp only [← mul_sum, sum_ind_left, ← sum_mul, sum_ind]

theorem sh_meet_le (s : G) (B : Finset G) (g : G) :
    sh s (ind (meet B g)) ≤ 2 * sh s (ind B) := by
  rw [two_mul]
  nth_rewrite 2 [sh]
  rw [← sum_mul_right' g, sh, sh, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [ind_meet, mul_assoc]
  rcases ind_cases B x with h1 | h1 <;> rcases ind_cases B (x * g) with h2 | h2 <;>
    rcases ind_cases B (s * x) with h3 | h3 <;>
    rcases ind_cases B (s * (x * g)) with h4 | h4 <;> rw [h1, h2, h3, h4] <;> norm_num

/-! ### Functions with few values -/

/-- In a connected Cayley graph every proper nonempty set has an edge entering it. -/
theorem exists_enter {α : Type*} {S : Finset α} {ψ : α → G}
    (hS : Subgroup.closure (ψ '' S) = ⊤) (P : G → Prop) {x y : G} (hx : ¬ P x) (hy : P y) :
    ∃ s ∈ S, ∃ z, ¬ P z ∧ P (ψ s * z) ∨ P z ∧ ¬ P (ψ s * z) := by
  by_contra hcon
  push Not at hcon
  have hcl : ∀ s ∈ S, ∀ z, P (ψ s * z) ↔ P z := fun s hs z => by
    have := hcon s hs z
    tauto
  have hall : ∀ g : G, ∀ z, P (g * z) ↔ P z := fun g => by
    have hg : g ∈ Subgroup.closure (ψ '' S) := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem _ h => obtain ⟨s, hs, rfl⟩ := h; exact hcl s hs
    | one => simp
    | mul a b _ _ ha hb => exact fun z => by rw [mul_assoc, ha, hb]
    | inv a _ ha => exact fun z => by rw [← ha, mul_inv_cancel_left]
  exact hx (by simpa using (hall (y * x⁻¹) x).1 (by simpa using hy))

/-- A function taking few values and changing by at most `E` along edges changes little. -/
theorem spread_le {α : Type*} {S : Finset α} {ψ : α → G}
    (hS : Subgroup.closure (ψ '' S) = ⊤) (f : G → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hf : ∀ s ∈ S, ∀ z, |f z - f (ψ s * z)| ≤ E) (n : ℕ) :
    ∀ x y, #{v ∈ univ.image f | f x < v} ≤ n → f y ≤ f x + n * E := by
  induction n with
  | zero =>
    intro x y hn
    by_contra h
    push Not at h
    have : 0 < #{v ∈ univ.image f | f x < v} := card_pos.2 ⟨f y, by simpa using h⟩
    omega
  | succ n ih =>
    intro x y hn
    push_cast
    by_cases hxy : f y ≤ f x
    · have : 0 ≤ ((n : ℝ) + 1) * E := by positivity
      linarith
    obtain ⟨s, hs, z, hz⟩ := exists_enter hS (fun z => f x < f z) (lt_irrefl (f x))
      (not_le.1 hxy)
    obtain ⟨w, hw, hw'⟩ : ∃ w, f x < f w ∧ f w ≤ f x + E := by
      have := abs_le.1 (hf s hs z)
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, h2, by linarith [not_lt.1 h1]⟩
      · exact ⟨_, h1, by linarith [not_lt.1 h2]⟩
    have hlt : #{v ∈ univ.image f | f w < v} < #{v ∈ univ.image f | f x < v} := by
      refine card_lt_card ⟨fun v hv => ?_, fun h => ?_⟩
      · simp only [mem_filter] at hv ⊢; exact ⟨hv.1, hw.trans hv.2⟩
      · have := h (show f w ∈ ({v ∈ univ.image f | f x < v} : Finset ℝ) by simp [hw])
        simp at this
    have := ih w y (by omega)
    linarith

/-! ### The terminal case -/

/-- A set whose overlaps with its right translates are either tiny or nearly full has a
large boundary. -/
theorem terminal {α : Type*} {S : Finset α} {ψ : α → G}
    (hS : Subgroup.closure (ψ '' S) = ⊤) {k : ℝ} (hk : 1 ≤ k) (B : Finset G)
    (hB : 2 * #B ≤ Fintype.card G) (hbig : (Fintype.card G : ℝ) < 2 * k * #B)
    (hdich : ∀ g, 4 * k * #(meet B g) < #B ∨ 3 * (#B : ℝ) < 4 * #(meet B g)) :
    (#B : ℝ) ≤ 32 * k ^ 2 * en S ψ (ind B) := by
  classical
  set N : ℝ := (Fintype.card G : ℝ) with hN
  set n : ℝ := (#B : ℝ) with hn
  set E := en S ψ (ind B) with hEdef
  have hE : 0 ≤ E := en_nonneg _ _ _
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hB' : 2 * n ≤ N := by rw [hn, hN]; exact_mod_cast hB
  have hn0 : 0 < n := by
    by_contra h
    have : n = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this] at hbig; linarith
  let K : Subgroup G :=
    { carrier := {g | 3 * n < 4 * #(meet B g)}
      one_mem' := by
        change 3 * n < 4 * #(meet B 1); rw [meet_one]; linarith
      inv_mem' := fun {g} hg => by
        change 3 * n < 4 * #(meet B g⁻¹); rwa [card_meet_inv]
      mul_mem' := fun {g h} hg hh => by
        change 3 * n < 4 * #(meet B g) at hg
        change 3 * n < 4 * #(meet B h) at hh
        have h1 := card_meet_mul B g h
        rcases hdich (g * h) with h2 | h2
        · have : (0 : ℝ) ≤ #(meet B (g * h)) := Nat.cast_nonneg _
          nlinarith
        · exact h2 }
  let Kf : Finset G := {g | 3 * n < 4 * #(meet B g)}
  have hK : ∀ g, g ∈ Kf ↔ g ∈ K := fun g => by
    change _ ↔ 3 * n < 4 * #(meet B g); simp [Kf]
  have hK' : ∀ g ∈ Kf, 3 * n < 4 * #(meet B g) := fun g hg => (hK g).1 hg
  set m : ℝ := (#Kf : ℝ) with hm
  have hKne : Kf.Nonempty := ⟨1, (hK 1).2 K.one_mem⟩
  have hm0 : 0 < m := Nat.cast_pos.2 hKne.card_pos
  -- `K` is large
  have hKbig : N ≤ 4 * k * m := by
    have h1 : ∀ g, 4 * k * #(meet B g) ≤ (if g ∈ Kf then 4 * k * n else 0) + n := fun g => by
      split_ifs with hg
      · have : (#(meet B g) : ℝ) ≤ n := Nat.cast_le.2 (card_filter_le _ _)
        nlinarith
      · rw [zero_add]
        exact ((hdich g).resolve_right fun h => hg ((hK g).2 h)).le
    have h2 := sum_le_sum fun g (_ : g ∈ univ) => h1 g
    rw [← mul_sum, sum_card_meet, sum_add_distrib, sum_ite_mem, univ_inter, sum_const,
      sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at h2
    change 4 * k * (n * n) ≤ m * (4 * k * n) + N * n at h2
    have h3 : 4 * k * n ≤ 4 * k * m + N := le_of_mul_le_mul_right (by linarith) hn0
    linarith
  -- densities on the cosets of `K`
  let cnt : G → ℝ := fun x => ∑ g ∈ Kf, ind B (x * g)
  have hinv : ∀ x, ∀ h ∈ Kf, cnt (x * h) = cnt x := fun x h hh => by
    refine sum_nbij' (h * ·) (h⁻¹ * ·) (fun g hg => ?_) (fun g hg => ?_) (by simp) (by simp)
      (fun g _ => by simp [mul_assoc])
    · exact (hK _).2 (K.mul_mem ((hK h).1 hh) ((hK g).1 hg))
    · exact (hK _).2 (K.mul_mem (K.inv_mem ((hK h).1 hh)) ((hK g).1 hg))
  obtain ⟨x₁, hx₁⟩ : ∃ x, 3 * m < 4 * cnt x := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ g ∈ Kf, n * 3 < ∑ g ∈ Kf, 4 * (#(meet B g) : ℝ) :=
      sum_lt_sum_of_nonempty hKne fun g hg => by linarith [hK' g hg]
    have h2 : ∑ g ∈ Kf, (#(meet B g) : ℝ) = ∑ x, ind B x * cnt x := by
      simp only [card_meet, cnt, mul_sum]; exact sum_comm
    have h3 : ∑ x, ind B x * (4 * cnt x) ≤ ∑ x, ind B x * (3 * m) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcon x) (ind_nonneg B x)
    rw [← sum_mul, sum_ind] at h3
    have h4 : ∑ x, ind B x * (4 * cnt x) = 4 * ∑ x, ind B x * cnt x := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [← mul_sum (f := fun g => (#(meet B g) : ℝ)), h2, sum_const, nsmul_eq_mul] at h1
    change m * (n * 3) < _ at h1
    change _ ≤ n * (3 * m) at h3
    linarith
  obtain ⟨x₀, hx₀⟩ : ∃ x, 2 * cnt x ≤ m := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ _x : G, m < ∑ x, 2 * cnt x := sum_lt_sum_of_nonempty univ_nonempty fun x _ => hcon x
    have h2 : ∑ x, cnt x = m * n := by
      simp only [cnt]; rw [sum_comm]; simp [sum_ind_right, hm, hn]
    rw [← mul_sum, h2, sum_const, card_univ, nsmul_eq_mul] at h1
    change N * m < _ at h1
    nlinarith
  have hstep : ∀ s x, |cnt x - cnt (s * x)| ≤ sh s (ind B) := fun s x => by
    have h1 : ∑ g, (ind B (x * g) - ind B (s * (x * g))) ^ 2 = sh s (ind B) :=
      sum_mul_left' x fun y => (ind B y - ind B (s * y)) ^ 2
    rw [h1.symm, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun g _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ Kf) fun _ _ _ => sq_nonneg _))
    rcases ind_cases B (x * g) with h | h <;> rcases ind_cases B (s * (x * g)) with h' | h' <;>
      simp [mul_assoc, h, h']
  have hvals : (#(univ.image cnt) : ℝ) ≤ 4 * k := by
    have h1 : ∀ v ∈ univ.image cnt, #Kf ≤ #{x | cnt x = v} := fun v hv => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hv
      exact card_le_card_of_injOn (x * ·) (fun g hg => by simpa using hinv x g hg)
        (mul_right_injective x).injOn
    have h2 := mul_card_image_le_card_of_maps_to (fun x (_ : x ∈ univ) => mem_image_of_mem cnt
      (mem_univ x)) _ h1
    rw [mul_comm, card_univ] at h2
    have h3 : (#(univ.image cnt) : ℝ) * m ≤ N := by rw [hm, hN]; exact_mod_cast h2
    exact le_of_mul_le_mul_right (h3.trans hKbig) hm0
  have hsp := spread_le hS cnt hE (fun s hs z => (hstep _ z).trans (sh_le_en ψ hs _)) _
    x₀ x₁ le_rfl
  have hle : (#{v ∈ univ.image cnt | cnt x₀ < v} : ℝ) ≤ 4 * k :=
    (Nat.cast_le.2 (card_filter_le _ _)).trans hvals
  have h5 : (#{v ∈ univ.image cnt | cnt x₀ < v} : ℝ) * E ≤ 4 * k * E :=
    mul_le_mul_of_nonneg_right hle hE
  have h6 : m ≤ 16 * k * E := by linarith
  have h7 : 4 * k * m ≤ 4 * k * (16 * k * E) := mul_le_mul_of_nonneg_left h6 (by positivity)
  linarith

/-- Expansion of small sets gives expansion of all sets up to half the group. -/
theorem expand_all {k : ℝ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {G α : Type} [Fintype G] [Group G] [DecidableEq G]
      {S : Finset α} {ψ : α → G}, Subgroup.closure (ψ '' S) = ⊤ →
      (∀ A : Finset G, 2 * k * #A ≤ Fintype.card G → c * #A ≤ en S ψ (ind A)) →
      ∀ A : Finset G, 2 * #A ≤ Fintype.card G → c' * #A ≤ en S ψ (ind A) := by
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt k (show (1 : ℝ) < 4 / 3 by norm_num)
  have hk0 : 0 < k := by linarith
  set c₀ := min (c / (8 * k ^ 2)) (1 / (64 * k ^ 3)) with hc₀
  have hc₀pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc1 : c₀ * (8 * k ^ 2) ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hc2 : c₀ * (64 * k ^ 3) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨c₀ / 2 ^ T, by positivity, ?_⟩
  intro G α _ _ _ S ψ hS hsmall
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  -- an absolute lower bound for the boundary of sets of size at least `N / (8 k²)`
  have key : ∀ t : ℕ, ∀ B : Finset G, 2 * #B ≤ Fintype.card G → N ≤ 8 * k ^ 2 * #B →
      2 * k * #B ≤ (4 / 3) ^ t * N → c₀ * N ≤ 2 ^ t * en S ψ (ind B) := by
    have hsm' : ∀ B : Finset G, N ≤ 8 * k ^ 2 * #B → 2 * k * #B ≤ N →
        c₀ * N ≤ en S ψ (ind B) := fun B h1 h2 => by
      have h3 := mul_le_mul_of_nonneg_left h1 hc₀pos.le
      have h4 := mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg (α := ℝ) #B)
      linarith [hsmall B h2]
    intro t
    induction t with
    | zero =>
      intro B _ h1 hB
      rw [pow_zero, one_mul] at hB ⊢
      exact hsm' B h1 hB
    | succ t ih =>
      intro B hB h1 hBt
      have hE := en_nonneg S ψ (ind B)
      have h2t : (1 : ℝ) ≤ 2 ^ (t + 1) := one_le_pow₀ (by norm_num)
      have hfin : c₀ * N ≤ en S ψ (ind B) → c₀ * N ≤ 2 ^ (t + 1) * en S ψ (ind B) :=
        fun h => h.trans (le_mul_of_one_le_left hE h2t)
      by_cases hsm : 2 * k * #B ≤ N
      · exact hfin (hsm' B h1 hsm)
      have hbig := not_le.1 hsm
      by_cases hd : ∀ g, 4 * k * #(meet B g) < #B ∨ 3 * (#B : ℝ) < 4 * #(meet B g)
      · refine hfin ?_
        have h3 := terminal hS hk B hB hbig hd
        have h4 : N ≤ 64 * k ^ 3 * en S ψ (ind B) := by
          have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * k by positivity)
          linarith
        have h5 := mul_le_mul_of_nonneg_left h4 hc₀pos.le
        have h6 := mul_le_mul_of_nonneg_right hc2 hE
        linarith
      push Not at hd
      obtain ⟨g, hg1, hg2⟩ := hd
      have hle : #(meet B g) ≤ #B := card_filter_le _ _
      have h3 := ih (meet B g) (by omega) (by
        have := mul_le_mul_of_nonneg_left hg1 (show 0 ≤ 2 * k by positivity)
        linarith) (by
        rw [pow_succ] at hBt
        have : k * (4 * #(meet B g)) ≤ k * (3 * #B) :=
          mul_le_mul_of_nonneg_left hg2 (by positivity)
        linarith)
      have h4 : en S ψ (ind (meet B g)) ≤ 2 * en S ψ (ind B) := by
        rw [en, en, mul_sum]; exact sum_le_sum fun s _ => sh_meet_le _ _ _
      have h5 : (2 : ℝ) ^ t * en S ψ (ind (meet B g)) ≤ 2 ^ t * (2 * en S ψ (ind B)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      rw [pow_succ]
      linarith
  intro A hA
  have hA' : 2 * (#A : ℝ) ≤ N := by rw [hN]; exact_mod_cast hA
  have hT1 : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  by_cases hsm : 2 * k * #A ≤ N
  · have h1 : c₀ ≤ c := by
      have : 1 ≤ 8 * k ^ 2 := by nlinarith
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hA0
    have h3 := le_mul_of_one_le_right (en_nonneg S ψ (ind A)) hT1
    linarith [hsmall A hsm]
  · have hbig := not_le.1 hsm
    have h1 := key T A hA (by
      have : 2 * k ≤ 8 * k ^ 2 := by nlinarith
      nlinarith) (by
      have := mul_le_mul_of_nonneg_left hA' hk0.le
      have := mul_le_mul_of_nonneg_right hT.le hN0.le
      linarith)
    have h2 : c₀ * #A ≤ c₀ * N := mul_le_mul_of_nonneg_left (by linarith) hc₀pos.le
    linarith

end

end Expansion
