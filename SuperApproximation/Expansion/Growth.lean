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

public import SuperApproximation.Expansion.Walk

/-!
# From large multiplicative energy to a set with controlled growth

* `bsg`: the noncommutative Balog–Szemerédi–Gowers theorem. A symmetric set `A` of energy at
  least `|A|³ / L` has a subset `B` of size at least `|A| / (8 L)` with
  `|B⁻¹ B| ≤ 2 ^ 24 * L ^ 10 * |B|`.
* `approx_of_doubling`: a set `B` with `|B⁻¹ B| ≤ K |B|` yields a symmetric set `S ∋ 1` of
  popular quotients `x y⁻¹`, `x, y ∈ B`, with `|S ^ k| ≤ (2 K ^ 3) ^ k K |B|`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

/-- The indicator function of a finite set. -/
def chi (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0

theorem chi_nonneg (A : Finset G) (x : G) : 0 ≤ chi A x := by unfold chi; split_ifs <;> norm_num
theorem chi_le_one (A : Finset G) (x : G) : chi A x ≤ 1 := by unfold chi; split_ifs <;> norm_num
theorem chi_of_mem {A : Finset G} {x : G} (h : x ∈ A) : chi A x = 1 := ite_eq_left h
theorem chi_of_notMem {A : Finset G} {x : G} (h : x ∉ A) : chi A x = 0 := ite_eq_right h
theorem mem_of_chi_ne {A : Finset G} {x : G} (h : chi A x ≠ 0) : x ∈ A := by
  by_contra h'; exact h (chi_of_notMem h')

theorem sum_chi_mul (A : Finset G) (f : G → ℝ) : ∑ x, chi A x * f x = ∑ x ∈ A, f x := by
  simp [chi]

theorem sum_mul_chi (A : Finset G) (f : G → ℝ) : ∑ x, f x * chi A x = ∑ x ∈ A, f x := by
  simp [chi]

theorem sum_chi (A : Finset G) : ∑ x, chi A x = #A := by simp [chi]

theorem nsq_chi (A : Finset G) : nsq (chi A) = #A := by simp [nsq, chi]

theorem chi_sq (A : Finset G) (x : G) : chi A x * chi A x = chi A x := by
  unfold chi; split_ifs <;> norm_num

/-- Reflection `f̌ x = f x⁻¹`. -/
def flp (f : G → ℝ) (x : G) : ℝ := f x⁻¹

theorem flp_avg (u v : G → ℝ) : flp (avg u v) = avg (flp v) (flp u) := funext (avg_inv u v)

theorem flp_flp (f : G → ℝ) : flp (flp f) = f := funext fun x => by simp [flp]

theorem sum_flp (f : G → ℝ) : ∑ x, flp f x = ∑ x, f x := sum_inv' f

theorem flp_chi_of_symm {A : Finset G} (hA : ∀ x ∈ A, x⁻¹ ∈ A) : flp (chi A) = chi A := by
  funext x
  have : x⁻¹ ∈ A ↔ x ∈ A := ⟨fun h => by simpa using hA _ h, hA x⟩
  simp [flp, chi, this]

/-- Convolution at `x⁻¹ y` as a sum over the midpoint. -/
theorem avg_mid (u v : G → ℝ) (x y : G) :
    avg u v (x⁻¹ * y) = ∑ z, u (x⁻¹ * z) * v (z⁻¹ * y) := by
  unfold avg
  rw [← sum_mul_left' x⁻¹]
  simp [mul_assoc]

/-- `avg (flp f) g h = ∑ x, f x * g (x h)`. -/
theorem avg_flp_left (f g : G → ℝ) (h : G) : avg (flp f) g h = ∑ x, f x * g (x * h) := by
  unfold avg flp
  rw [← sum_inv']
  simp

/-- `avg f (flp g) h = ∑ x, f x * g (h⁻¹ x)`. -/
theorem avg_flp_right (f g : G → ℝ) (h : G) : avg f (flp g) h = ∑ x, f x * g (h⁻¹ * x) := by
  simp [avg, flp]

theorem sum_pairs (f g h : G → ℝ) :
    ∑ x, ∑ y, f x * g y * h (x⁻¹ * y) = ∑ s, avg (flp f) g s * h s := by
  simp only [avg_flp_left, sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun s x => f x * g (x * s) * h s)]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul_left' x]
  simp

theorem avg_flp_self_one (f : G → ℝ) : avg (flp f) f 1 = nsq f := by
  simp [avg_flp_left, nsq, sq]

theorem avg_one_comm (u v : G → ℝ) : avg u v 1 = avg v u 1 := by
  unfold avg
  rw [← sum_inv']
  simp [mul_comm]

/-- The two autocorrelations have the same energy. -/
theorem nsq_corr_comm (f : G → ℝ) : nsq (avg f (flp f)) = nsq (avg (flp f) f) := by
  rw [← avg_flp_self_one, ← avg_flp_self_one, flp_avg, flp_avg, flp_flp, avg_assoc, avg_assoc,
    ← avg_assoc (flp f), avg_one_comm, avg_assoc, avg_assoc, ← avg_assoc f]

theorem le_avg {u v : G → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (s t : G) :
    u s * v t ≤ avg u v (s * t) := by
  have := single_le_sum (f := fun s' => u s' * v (s'⁻¹ * (s * t)))
    (fun s' _ => mul_nonneg (hu _) (hv _)) (mem_univ s)
  simpa [avg] using this

theorem avg_le_of_le {u v : G → ℝ} {M : ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, v x ≤ M) (x : G) :
    avg u v x ≤ (∑ s, u s) * M := by
  rw [← avg_const]; exact avg_mono hu hv x

theorem mul_card_le_sum {D : Finset G} {F : G → ℝ} (hF : ∀ x, 0 ≤ F x) {c : ℝ}
    (h : ∀ x ∈ D, c ≤ F x) : c * #D ≤ ∑ x, F x := by
  calc c * #D = ∑ _x ∈ D, c := by simp [mul_comm]
    _ ≤ ∑ x ∈ D, F x := sum_le_sum h
    _ ≤ ∑ x, F x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hF x

/-- Elements where `r` is at least `τ`. -/
def pop (r : G → ℝ) (τ : ℝ) : Finset G := univ.filter fun g => τ ≤ r g

theorem mem_pop {r : G → ℝ} {τ : ℝ} {g : G} : g ∈ pop r τ ↔ τ ≤ r g := by simp [pop]

/-- Popular values carry much of the mass when the energy is large. -/
theorem sum_pop_ge {r : G → ℝ} {M K : ℝ} (hM : 0 < M) (hK : 0 < K) (hr : ∀ g, 0 ≤ r g)
    (hrM : ∀ g, r g ≤ M) (hsum : ∑ g, r g = M ^ 2) (hen : M ^ 3 ≤ K * nsq r) :
    M ^ 2 ≤ 2 * K * ∑ g ∈ pop r (M / (2 * K)), r g := by
  set τ := M / (2 * K) with hτ
  have hτK : 2 * K * τ = M := by rw [hτ]; field_simp
  have h1 : nsq r ≤ M * ∑ g ∈ pop r τ, r g + τ * ∑ g, r g := by
    rw [← sum_chi_mul, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    have hτ0 : 0 ≤ τ := by positivity
    by_cases hg : τ ≤ r g
    · rw [chi_of_mem (mem_pop.2 hg)]
      nlinarith [hr g, hrM g]
    · rw [chi_of_notMem (fun h => hg (mem_pop.1 h))]
      nlinarith [hr g]
  rw [hsum] at h1
  have h2 : M * M ^ 2 ≤ M * (2 * K * ∑ g ∈ pop r τ, r g) := by
    have := mul_le_mul_of_nonneg_left h1 hK.le
    have e : K * (τ * M ^ 2) = M * M ^ 2 / 2 := by rw [← mul_assoc, show K * τ = M / 2 by linarith]; ring
    nlinarith
  exact le_of_mul_le_mul_left h2 hM

/-! ### Dependent random choice -/

/-- The graph-theoretic core of the Balog–Szemerédi–Gowers theorem. -/
theorem dep_random_choice (A : Finset G) (hA : A.Nonempty) (e : G → G → ℝ)
    (he : ∀ x y, e x y = 0 ∨ e x y = 1) (hsymm : ∀ x y, e x y = e y x)
    (hsupp : ∀ x y, e x y ≠ 0 → x ∈ A ∧ y ∈ A) {L : ℝ} (hL : 1 ≤ L)
    (hW : (#A : ℝ) ^ 2 ≤ 2 * L * ∑ z, ∑ x, e z x) :
    ∃ B' ⊆ A, (#A : ℝ) ≤ 8 * L * #B' ∧ ∀ x ∈ B', ∀ y ∈ B',
      (#A : ℝ) ^ 3 ≤ 2 ^ 17 * L ^ 5 *
        ∑ w, (∑ z, e x z * e z w) * ∑ z, e w z * e z y := by
  set N : ℝ := (#A : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 hA.card_pos
  have hL0 : 0 < L := by linarith
  have he0 : ∀ x y, 0 ≤ e x y := fun x y => by rcases he x y with h | h <;> simp [h]
  have he1 : ∀ x y, e x y ≤ 1 := fun x y => by rcases he x y with h | h <;> simp [h]
  have heA : ∀ x y, chi A x * e x y = e x y := fun x y => by
    by_cases hx : x ∈ A
    · rw [chi_of_mem hx, one_mul]
    · rw [chi_of_notMem hx, zero_mul]; exact (by_contra fun h => hx (hsupp x y (Ne.symm h)).1)
  set P : G → G → ℝ := fun x y => ∑ z, e x z * e z y with hP
  have hP0 : ∀ x y, 0 ≤ P x y := fun x y => sum_nonneg fun z _ => mul_nonneg (he0 _ _) (he0 _ _)
  have hPs : ∀ x y, P x y = P y x := fun x y => sum_congr rfl fun z _ => by
    rw [hsymm x z, hsymm z y, mul_comm]
  set θ := N / (128 * L ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  set bad : G → G → ℝ := fun x y => if θ ≤ P x y then 0 else 1 with hbad
  have hbad0 : ∀ x y, 0 ≤ bad x y := fun x y => by simp only [hbad]; split_ifs <;> norm_num
  have hbads : ∀ x y, bad x y = bad y x := fun x y => by simp only [hbad]; rw [hPs x y]
  set deg : G → ℝ := fun z => ∑ x, e z x with hdeg
  set bc : G → ℝ := fun z => ∑ x, ∑ y, e z x * e z y * bad x y with hbc
  have hbc0 : ∀ z, 0 ≤ bc z := fun z => sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (he0 _ _) (he0 _ _)) (hbad0 _ _)
  have hdegA : ∑ z ∈ A, deg z = ∑ z, deg z := by
    rw [← sum_chi_mul]
    refine sum_congr rfl fun z _ => ?_
    simp only [hdeg, mul_sum]
    exact sum_congr rfl fun x _ => heA z x
  have h1 : N ^ 3 ≤ 4 * L ^ 2 * ∑ z ∈ A, deg z ^ 2 := by
    have hcs : (∑ z ∈ A, deg z) ^ 2 ≤ N * ∑ z ∈ A, deg z ^ 2 := sq_sum_le_card_mul_sum_sq
    rw [hdegA] at hcs
    have h2 : (N ^ 2) ^ 2 ≤ (2 * L * ∑ z, deg z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hW 2
    refine le_of_mul_le_mul_left ?_ hN0
    have := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 4 * L ^ 2 by positivity)
    nlinarith
  have h3 : ∑ z ∈ A, bc z ≤ θ * N ^ 2 := by
    have : ∑ z, bc z ≤ ∑ x, ∑ y, chi A x * chi A y * θ := by
      have e1 : ∑ z, bc z = ∑ x, ∑ y, P x y * bad x y := by
        simp only [hbc, hP, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [hsymm z x]
      rw [e1]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      have hPA : ∀ x y, x ∉ A → P x y = 0 := fun x y hx => sum_eq_zero fun z _ => by
        rw [← heA x z, chi_of_notMem hx]; ring
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ A
        · rw [chi_of_mem hx, chi_of_mem hy]
          simp only [hbad]
          split_ifs with h
          · simpa using hθ0.le
          · simpa using (not_le.1 h).le
        · rw [hPs, hPA y x hy]; simp [chi_of_notMem hy]
      · rw [hPA x y hx]; simp [chi_of_notMem hx]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hbc0 z).trans
      (this.trans_eq ?_)
    simp only [mul_assoc, ← mul_sum, ← sum_mul, sum_chi]
    rw [hN]; ring
  have h4 : ∑ _z ∈ A, N ^ 2 / (8 * L ^ 2) ≤ ∑ z ∈ A, (deg z ^ 2 - 16 * bc z) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hN]
    have e1 : N * (N ^ 2 / (8 * L ^ 2)) = N ^ 3 / (4 * L ^ 2) / 2 := by field_simp; ring
    have e2 : 16 * (θ * N ^ 2) = N ^ 3 / (4 * L ^ 2) / 2 := by rw [hθ]; field_simp; ring
    have : N ^ 3 / (4 * L ^ 2) ≤ ∑ z ∈ A, deg z ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨z, -, hz⟩ := exists_le_of_sum_le hA h4
  set M := deg z with hM
  have hM0 : 0 ≤ M := sum_nonneg fun x _ => he0 _ _
  have hM2 : N ^ 2 / (8 * L ^ 2) ≤ M ^ 2 := by linarith [hbc0 z]
  have hbcM : 16 * bc z ≤ M ^ 2 := by
    have : 0 ≤ N ^ 2 / (8 * L ^ 2) := by positivity
    linarith
  have hNM : N ≤ 4 * L * M := by
    rw [div_le_iff₀ (by positivity)] at hM2
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (L * M)]
  have hMpos : 0 < M := by
    by_contra h
    have : M = 0 := le_antisymm (not_lt.1 h) hM0
    rw [this] at hNM; linarith
  -- `B` is the neighbourhood of `z`
  set nb : G → ℝ := fun x => ∑ y, e z y * bad x y with hnb
  have hnb0 : ∀ x, 0 ≤ nb x := fun x => sum_nonneg fun y _ => mul_nonneg (he0 _ _) (hbad0 _ _)
  have hbceq : bc z = ∑ x, e z x * nb x := by simp only [hbc, hnb, mul_sum, mul_assoc]
  set B' : Finset G := univ.filter fun x => e z x = 1 ∧ nb x ≤ M / 4 with hB'
  have hB'mem : ∀ x, x ∈ B' ↔ e z x = 1 ∧ nb x ≤ M / 4 := fun x => by simp [hB']
  refine ⟨B', fun x hx => (hsupp z x (by rw [((hB'mem x).1 hx).1]; norm_num)).2, ?_, ?_⟩
  · have : M / 4 * (M - #B') ≤ bc z := by
      rw [hbceq, hM, hdeg, ← sum_chi, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rcases he z x with h | h
      · rw [h, chi_of_notMem (fun hx => by rw [((hB'mem x).1 hx).1] at h; norm_num at h)]
        simp
      · rw [h]
        by_cases hx : nb x ≤ M / 4
        · rw [chi_of_mem ((hB'mem x).2 ⟨h, hx⟩)]; simpa using hnb0 x
        · rw [chi_of_notMem (fun h' => hx ((hB'mem x).1 h').2)]; linarith
    have : M ≤ 2 * #B' := by
      refine le_of_mul_le_mul_left ?_ hMpos
      nlinarith
    nlinarith
  · intro x hx y hy
    have hx' := ((hB'mem x).1 hx).2
    have hy' := ((hB'mem y).1 hy).2
    have h5 : θ ^ 2 * (M - nb x - nb y) ≤ ∑ w, P x w * P w y := by
      have : M - nb x - nb y = ∑ w, e z w * (1 - bad x w - bad y w) := by
        simp only [hM, hdeg, hnb, ← sum_sub_distrib]
        exact sum_congr rfl fun w _ => by ring
      rw [this, mul_sum]
      refine sum_le_sum fun w _ => ?_
      have hPP := mul_nonneg (hP0 x w) (hP0 w y)
      have hθ2 : 0 ≤ θ ^ 2 := by positivity
      rcases he z w with h | h
      · simpa [h] using hPP
      rw [h, hbads y w]
      by_cases h1 : θ ≤ P x w <;> by_cases h2 : θ ≤ P w y <;> simp only [hbad, h1, h2, ite_true, ite_false]
      · nlinarith [mul_le_mul h1 h2 hθ0.le (hP0 x w)]
      · simpa using hPP
      · simpa using hPP
      · nlinarith
    have h6 : θ ^ 2 * (M / 2) ≤ ∑ w, P x w * P w y :=
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans h5
    have h7 : N ^ 3 = 2 ^ 17 * L ^ 5 * θ ^ 2 * (N / (8 * L)) := by rw [hθ]; field_simp; ring
    have h8 : N / (8 * L) ≤ M / 2 := by
      rw [div_le_iff₀ (mul_pos (by norm_num) hL0)]; linarith
    have hc : (0 : ℝ) ≤ 2 ^ 17 * L ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hL0.le _)
    calc N ^ 3 = 2 ^ 17 * L ^ 5 * θ ^ 2 * (N / (8 * L)) := h7
      _ ≤ 2 ^ 17 * L ^ 5 * θ ^ 2 * (M / 2) :=
        mul_le_mul_of_nonneg_left h8 (mul_nonneg hc (sq_nonneg _))
      _ = 2 ^ 17 * L ^ 5 * (θ ^ 2 * (M / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 hc

theorem isSymm_corr (f : G → ℝ) : IsSymm (avg (flp f) f) := fun x => by
  change flp (avg (flp f) f) x = _
  rw [flp_avg, flp_flp]

theorem isSymm_corr' (f : G → ℝ) : IsSymm (avg f (flp f)) := fun x => by
  change flp (avg f (flp f)) x = _
  rw [flp_avg, flp_flp]

theorem corr_nonneg (A : Finset G) (g : G) : 0 ≤ avg (flp (chi A)) (chi A) g :=
  avg_nonneg (fun _ => chi_nonneg A _) (chi_nonneg A) g

theorem corr_le (A : Finset G) (g : G) : avg (flp (chi A)) (chi A) g ≤ #A := by
  have := avg_le_of_le (u := flp (chi A)) (fun _ => chi_nonneg A _) (chi_le_one A) g
  rwa [sum_flp, sum_chi, mul_one] at this

theorem sum_corr (A : Finset G) : ∑ g, avg (flp (chi A)) (chi A) g = (#A : ℝ) ^ 2 := by
  rw [sum_avg, sum_flp, sum_chi, sq]

theorem inv_mem_pop {r : G → ℝ} (hr : IsSymm r) {τ : ℝ} : ∀ g ∈ pop r τ, g⁻¹ ∈ pop r τ :=
  fun g hg => by rw [mem_pop] at *; rwa [hr]

/-- The noncommutative Balog–Szemerédi–Gowers theorem. -/
theorem bsg (A : Finset G) (hA : A.Nonempty) {L : ℝ} (hL : 1 ≤ L)
    (hen : (#A : ℝ) ^ 3 ≤ L * nsq (avg (flp (chi A)) (chi A))) :
    ∃ B ⊆ A, (#A : ℝ) ≤ 8 * L * #B ∧ (#(B⁻¹ * B) : ℝ) ≤ 2 ^ 24 * L ^ 10 * #B := by
  have hN0 : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hL0 : 0 < L := by linarith
  set N : ℝ := (#A : ℝ) with hN
  set r := avg (flp (chi A)) (chi A) with hr
  have hr0 : ∀ g, 0 ≤ r g := corr_nonneg A
  set τ := N / (2 * L) with hτ
  have hτ0 : 0 < τ := by positivity
  set S := pop r τ with hS
  have hW := sum_pop_ge hN0 hL0 hr0 (corr_le A) (sum_corr A) hen
  set e : G → G → ℝ := fun x y => chi A x * chi A y * chi S (x⁻¹ * y) with he
  have hchi : ∀ (B : Finset G) x, chi B x = 0 ∨ chi B x = 1 := fun B x => by
    unfold chi; split_ifs <;> simp
  have hSinv : ∀ g, chi S g⁻¹ = chi S g := congrFun (flp_chi_of_symm (inv_mem_pop (isSymm_corr _)))
  have he' : ∀ x y, τ * e x y ≤ r (x⁻¹ * y) := fun x y => by
    by_cases h : x⁻¹ * y ∈ S
    · have h1 : chi A x * chi A y ≤ 1 :=
        (mul_le_of_le_one_left (chi_nonneg _ _) (chi_le_one _ _)).trans (chi_le_one _ _)
      simp only [he, chi_of_mem h, mul_one]
      exact (mul_le_of_le_one_right hτ0.le h1).trans (mem_pop.1 h)
    · simp only [he, chi_of_notMem h, mul_zero]; exact hr0 _
  have he0 : ∀ x y, 0 ≤ e x y := fun x y =>
    mul_nonneg (mul_nonneg (chi_nonneg _ _) (chi_nonneg _ _)) (chi_nonneg _ _)
  obtain ⟨B, hBA, hB, hpath⟩ := dep_random_choice A hA e
    (fun x y => by
      simp only [he]
      rcases hchi A x with h | h <;> rcases hchi A y with h' | h' <;> simp [h, h', hchi])
    (fun x y => by
      simp only [he]
      rw [← hSinv (y⁻¹ * x), mul_comm (chi A x)]; simp)
    (fun x y h => ⟨mem_of_chi_ne fun h' => h (by simp [he, h']),
      mem_of_chi_ne fun h' => h (by simp [he, h'])⟩) hL
    (by simp only [he]; rw [sum_pairs, sum_mul_chi]; exact hW)
  refine ⟨B, hBA, hB, ?_⟩
  set r2 := avg r r with hr2
  have hr20 : ∀ g, 0 ≤ r2 g := avg_nonneg hr0 hr0
  have hP : ∀ x y, τ ^ 2 * ∑ z, e x z * e z y ≤ r2 (x⁻¹ * y) := fun x y => by
    rw [hr2, avg_mid, mul_sum]
    refine sum_le_sum fun z _ => ?_
    calc _ = (τ * e x z) * (τ * e z y) := by ring
      _ ≤ _ := mul_le_mul (he' _ _) (he' _ _) (mul_nonneg hτ0.le (he0 _ _)) (hr0 _)
  have hP0 : ∀ x y, 0 ≤ ∑ z, e x z * e z y := fun x y =>
    sum_nonneg fun z _ => mul_nonneg (he0 _ _) (he0 _ _)
  have hD : N ^ 7 * #(B⁻¹ * B) ≤ 2 ^ 21 * L ^ 9 * N ^ 8 := by
    have hsum : ∑ g, avg r2 r2 g = N ^ 8 := by
      rw [hr2, sum_avg, sum_avg, hr, sum_corr, ← hN]; ring
    have key : N ^ 7 = 2 ^ 21 * L ^ 9 * τ ^ 4 * (N ^ 3 / (2 ^ 17 * L ^ 5)) := by
      rw [hτ]; field_simp
    have hc : (0 : ℝ) ≤ 2 ^ 21 * L ^ 9 := mul_nonneg (by norm_num) (pow_nonneg hL0.le _)
    rw [← hsum, mul_sum]
    refine mul_card_le_sum (fun g => mul_nonneg hc (avg_nonneg hr20 hr20 g)) fun g hg => ?_
    obtain ⟨_, hx0, y, hy, rfl⟩ := mem_mul.1 hg
    obtain ⟨x, hx, rfl⟩ := mem_inv.1 hx0
    have h1 : τ ^ 4 * ∑ w, (∑ z, e x z * e z w) * ∑ z, e w z * e z y ≤ avg r2 r2 (x⁻¹ * y) := by
      rw [avg_mid, mul_sum]
      refine sum_le_sum fun w _ => ?_
      calc _ = (τ ^ 2 * ∑ z, e x z * e z w) * (τ ^ 2 * ∑ z, e w z * e z y) := by ring
        _ ≤ _ := mul_le_mul (hP _ _) (hP _ _) (mul_nonneg (sq_nonneg _) (hP0 _ _)) (hr20 _)
    have h2 := (div_le_iff₀' (mul_pos (by norm_num) (pow_pos hL0 5))).2 (hpath x hx y hy)
    calc N ^ 7 = 2 ^ 21 * L ^ 9 * τ ^ 4 * (N ^ 3 / (2 ^ 17 * L ^ 5)) := key
      _ ≤ 2 ^ 21 * L ^ 9 * τ ^ 4 * ∑ w, (∑ z, e x z * e z w) * ∑ z, e w z * e z y :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hc (pow_nonneg hτ0.le _))
      _ = 2 ^ 21 * L ^ 9 * (τ ^ 4 * ∑ w, (∑ z, e x z * e z w) * ∑ z, e w z * e z y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hc
  have h3 : (#(B⁻¹ * B) : ℝ) ≤ 2 ^ 21 * L ^ 9 * N := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hN0 7)
    calc _ ≤ _ := hD
      _ = _ := by ring
  calc _ ≤ _ := h3
    _ ≤ 2 ^ 21 * L ^ 9 * (8 * L * #B) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg (by norm_num) (pow_nonneg hL0.le _))
    _ = _ := by ring

/-! ### From small doubling to controlled growth -/

theorem sq_sum_le_card_mul_nsq {f : G → ℝ} {D : Finset G} (hf : ∀ g, g ∉ D → f g = 0) :
    (∑ g, f g) ^ 2 ≤ #D * nsq f := by
  have h1 : ∑ g ∈ D, f g = ∑ g, f g := sum_subset (subset_univ _) fun g _ h => hf g h
  have h2 : ∑ g ∈ D, f g ^ 2 = nsq f :=
    sum_subset (subset_univ _) fun g _ h => by simp [hf g h]
  rw [← h1, ← h2]
  exact sq_sum_le_card_mul_sum_sq

theorem corr_eq_zero {B : Finset G} {g : G} (hg : g ∉ B⁻¹ * B) :
    avg (flp (chi B)) (chi B) g = 0 := by
  rw [avg_flp_left, sum_chi_mul]
  refine sum_eq_zero fun x hx => chi_of_notMem fun h => hg ?_
  exact mem_mul.2 ⟨x⁻¹, inv_mem_inv hx, x * g, h, by simp⟩

/-- Ruzsa's triangle inequality in real form. -/
theorem ruzsa_real (A B C : Finset G) :
    (#B : ℝ) * #(A⁻¹ * C) ≤ #(B⁻¹ * A) * #(B⁻¹ * C) := by
  exact_mod_cast ruzsa_triangle_inequality_invMul_invMul_invMul A B C

/-- A set with small doubling yields a symmetric set of popular quotients all of whose powers
are controlled. -/
theorem approx_of_doubling (B : Finset G) (hB : B.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hD : (#(B⁻¹ * B) : ℝ) ≤ K * #B) :
    ∃ S : Finset G, (1 : G) ∈ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧
      (#B : ℝ) ^ 2 ≤ 2 * K * ∑ g ∈ S, avg (chi B) (flp (chi B)) g ∧
      ∀ k : ℕ, (#(S ^ k) : ℝ) ≤ (2 * K ^ 3) ^ k * K * #B := by
  have hM0 : (0 : ℝ) < #B := Nat.cast_pos.2 hB.card_pos
  have hK0 : 0 < K := by linarith
  set M : ℝ := (#B : ℝ) with hM
  set q := avg (chi B) (flp (chi B)) with hq
  have hq0 : ∀ g, 0 ≤ q g := avg_nonneg (chi_nonneg B) fun _ => chi_nonneg B _
  have hqM : ∀ g, q g ≤ M := fun g => by
    have := avg_le_of_le (v := flp (chi B)) (chi_nonneg B) (fun _ => chi_le_one B _) g
    rwa [sum_chi, mul_one] at this
  have hqsum : ∑ g, q g = M ^ 2 := by rw [hq, sum_avg, sum_flp, sum_chi, sq]
  have hen : M ^ 3 ≤ K * nsq q := by
    rw [hq, nsq_corr_comm]
    have h1 := sq_sum_le_card_mul_nsq (D := B⁻¹ * B) fun g hg => corr_eq_zero hg
    rw [sum_corr, ← hM] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hD (nsq_nonneg _))
    refine le_of_mul_le_mul_left ?_ hM0
    calc M * M ^ 3 = (M ^ 2) ^ 2 := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  set τ := M / (2 * K) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτM : τ ≤ M := div_le_self hM0.le (by linarith)
  set S := pop q τ with hS
  have hS1 : (1 : G) ∈ S := by
    rw [hS, mem_pop, hq, avg_one_comm, avg_flp_self_one, nsq_chi]; exact hτM
  have hSinv : ∀ g ∈ S, g⁻¹ ∈ S := inv_mem_pop (isSymm_corr' _)
  refine ⟨S, hS1, hSinv, sum_pop_ge hM0 hK0 hq0 hqM hqsum hen, ?_⟩
  set D := B⁻¹ * B with hDdef
  have hmemD : ∀ x ∈ B, ∀ y ∈ B, x⁻¹ * y ∈ D := fun x hx y hy =>
    mul_mem_mul (inv_mem_inv hx) hy
  have hstep : (#(B⁻¹ * S * B) : ℝ) ≤ 2 * K ^ 3 * M := by
    have h1 : τ * #(B⁻¹ * S * B) ≤ ∑ g, avg (chi D) (chi D) g := by
      refine mul_card_le_sum (avg_nonneg (chi_nonneg D) (chi_nonneg D)) fun g hg => ?_
      obtain ⟨_, hus, v, hv, rfl⟩ := mem_mul.1 hg
      obtain ⟨_, hu0, s, hs, rfl⟩ := mem_mul.1 hus
      obtain ⟨u, hu, rfl⟩ := mem_inv.1 hu0
      refine (mem_pop.1 hs).trans ?_
      change avg (chi B) (flp (chi B)) s ≤ _
      rw [avg_flp_right, mul_assoc, avg_mid _ _ u]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ B
      · by_cases hx' : s⁻¹ * x ∈ B
        · rw [chi_of_mem hx, chi_of_mem hx', chi_of_mem (hmemD u hu x hx),
            show x⁻¹ * (s * v) = (s⁻¹ * x)⁻¹ * v by simp [mul_assoc],
            chi_of_mem (hmemD _ hx' v hv)]
        · rw [chi_of_notMem hx', mul_zero]
          exact mul_nonneg (chi_nonneg _ _) (chi_nonneg _ _)
      · rw [chi_of_notMem hx, zero_mul]
        exact mul_nonneg (chi_nonneg _ _) (chi_nonneg _ _)
    rw [sum_avg, sum_chi] at h1
    have h2 : (#D : ℝ) * #D ≤ (K * M) * (K * M) := mul_le_mul hD hD (by positivity) (by positivity)
    have h3 : (#(B⁻¹ * S * B) : ℝ) = 2 * K / M * (τ * #(B⁻¹ * S * B)) := by
      rw [hτ]; field_simp
    calc _ = _ := h3
      _ ≤ 2 * K / M * ((K * M) * (K * M)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = _ := by field_simp
  have hSinv' : S⁻¹ = S := by
    ext g; rw [mem_inv']; exact ⟨fun h => by simpa using hSinv _ h, hSinv g⟩
  have hiter : ∀ k : ℕ, (#(B⁻¹ * (S ^ k * B)) : ℝ) ≤ (2 * K ^ 3) ^ k * K * M := fun k => by
    induction k with
    | zero => simpa using hD
    | succ k ih =>
      have h1 := ruzsa_real (S * B) B (S ^ k * B)
      rw [mul_inv_rev, hSinv', ← mul_assoc B⁻¹ S B, mul_assoc B⁻¹ S (S ^ k * B)] at h1
      rw [pow_succ', mul_assoc S]
      refine le_of_mul_le_mul_left ?_ hM0
      calc _ ≤ _ := h1
        _ ≤ (2 * K ^ 3 * M) * ((2 * K ^ 3) ^ k * K * M) :=
          mul_le_mul hstep ih (by positivity) (by positivity)
        _ = _ := by ring
  intro k
  obtain ⟨b, hb⟩ := hB
  refine le_trans ?_ (hiter k)
  exact_mod_cast card_le_card_of_injOn (fun s => b⁻¹ * (s * b))
    (fun s hs => mul_mem_mul (inv_mem_inv hb) (mul_mem_mul hs hb))
    (fun s _ t _ h => by simpa using h)

end

end Expansion
