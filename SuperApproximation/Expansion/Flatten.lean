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

public import SuperApproximation.Expansion.Growth
public import SuperApproximation.Tools.Combinatorics

/-!
# The Bourgain–Gamburd flattening lemma

`flattening`: let `μ` be a symmetric probability measure on a finite group. If
`‖μ^{*4}‖₂² ≥ ‖μ‖₂² / K` with `K ≥ 2`, there is a symmetric set `S ∋ 1` with
`μ^{*4}(S) ≥ K ^ (-R)` and `|S^{≤C}| ≤ K ^ R / ‖μ‖₂²`, where `R` depends only on `C`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open scoped Pointwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- Constants are absorbed into a power of `K ≥ 2`. -/
theorem exists_absorb (c : ℝ) (a : ℕ) : ∃ b : ℕ, ∀ K : ℝ, 2 ≤ K → c * K ^ a ≤ K ^ b := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (one_lt_two (α := ℝ))
  refine ⟨n + a, fun K hK => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hK n))
    (pow_nonneg (by linarith) _)

section

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

theorem nsq_add_le (f g : G → ℝ) : nsq (fun x => f x + g x) ≤ 2 * nsq f + 2 * nsq g := by
  simp only [nsq, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x - g x)]

theorem nsq_mono {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : nsq f ≤ nsq g :=
  sum_le_sum fun x _ => pow_le_pow_left₀ (hf x) (h x) 2

/-- Young's inequality. -/
theorem nsq_avg_le {w : G → ℝ} (hw : ∀ s, 0 ≤ w s) (f : G → ℝ) :
    nsq (avg w f) ≤ (∑ s, w s) ^ 2 * nsq f := by
  have h : ∀ x, avg w f x ^ 2 ≤ (∑ s, w s) * avg w (fun y => f y ^ 2) x := fun x =>
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun s _ => hw s)
      (fun s _ => mul_nonneg (hw s) (sq_nonneg _)) fun s _ => le_of_eq (by ring)
  calc nsq (avg w f) ≤ ∑ x, (∑ s, w s) * avg w (fun y => f y ^ 2) x := sum_le_sum fun x _ => h x
    _ = _ := by rw [← mul_sum, sum_avg]; unfold nsq; ring

theorem nsq_flp (f : G → ℝ) : nsq (flp f) = nsq f := sum_inv' fun s => f s ^ 2

theorem nsq_avg_le_right (f : G → ℝ) {w : G → ℝ} (hw : ∀ s, 0 ≤ w s) :
    nsq (avg f w) ≤ (∑ s, w s) ^ 2 * nsq f := by
  have := nsq_avg_le (w := flp w) (fun s => hw _) (flp f)
  rwa [← flp_avg, nsq_flp, nsq_flp, sum_flp] at this

theorem nsq_le_of_le {f : G → ℝ} {t : ℝ} (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ t) :
    nsq f ≤ t * ∑ x, f x := by
  rw [mul_sum]
  exact sum_le_sum fun x _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (h x) (hf x)

theorem avg_le_nsq {μ : G → ℝ} (hs : IsSymm μ) (x : G) : avg μ μ x ≤ nsq μ := by
  have h1 := ip_sq_le μ fun s => μ (s⁻¹ * x)
  have h2 : nsq (fun s => μ (s⁻¹ * x)) = nsq μ :=
    Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ fun _ => rfl
  rw [h2, ← sq] at h1
  exact (abs_le_of_sq_le_sq' h1 (nsq_nonneg _)).2

/-- Extraction of a level set of large energy. -/
theorem exists_level {ν : G → ℝ} (hν : IsProb ν) (hs : IsSymm ν) {E K : ℝ} (hE : 0 < E) (hK : 1 ≤ K)
    (hle : ∀ x, ν x ≤ E) (hflat : E ≤ K * nsq (avg ν ν)) :
    ∃ A : Finset G, (∀ x ∈ A, E ≤ 16 * K * ν x) ∧ E * #A ≤ 256 * K ^ 2 ∧
      1 ≤ 4 * K * (E * #A) ∧
      (#A : ℝ) ^ 3 ≤ 2 ^ 26 * K ^ 7 * nsq (avg (flp (chi A)) (chi A)) := by
  have hK0 : 0 < K := by linarith
  set t := E / (16 * K) with ht
  have ht0 : 0 < t := by positivity
  have htK : 16 * K * t = E := by rw [ht]; field_simp
  set A := pop ν t with hA
  refine ⟨A, fun x hx => ?_, ?_⟩
  · rw [← htK]; exact mul_le_mul_of_nonneg_left (mem_pop.1 hx) (by positivity)
  set u : G → ℝ := fun x => chi A x * ν x with hu
  set v : G → ℝ := fun x => ν x - u x with hv
  have hu0 : ∀ x, 0 ≤ u x := fun x => mul_nonneg (chi_nonneg _ _) (hν.nonneg x)
  have hule : ∀ x, u x ≤ ν x := fun x => mul_le_of_le_one_left (hν.nonneg x) (chi_le_one _ _)
  have hv0 : ∀ x, 0 ≤ v x := fun x => sub_nonneg.2 (hule x)
  have hvt : ∀ x, v x ≤ t := fun x => by
    by_cases hx : x ∈ A
    · simp only [hv, hu, chi_of_mem hx, one_mul, sub_self]; exact ht0.le
    · simp only [hv, hu, chi_of_notMem hx, zero_mul, sub_zero]
      exact (not_le.1 fun h => hx (mem_pop.2 h)).le
  have hsu : ∑ x, u x ≤ 1 := hν.sum_eq ▸ sum_le_sum fun x _ => hule x
  have hsv : ∑ x, v x ≤ 1 := hν.sum_eq ▸ sum_le_sum fun x _ => sub_le_self _ (hu0 x)
  have hsu0 : 0 ≤ ∑ x, u x := sum_nonneg fun x _ => hu0 x
  have hnv : nsq v ≤ t := (nsq_le_of_le hv0 hvt).trans (mul_le_of_le_one_right ht0.le hsv)
  have hnu : nsq u ≤ E := (nsq_le_of_le hu0 fun x => (hule x).trans (hle x)).trans
    (mul_le_of_le_one_right hE.le hsu)
  have hsu2 : (∑ x, u x) ^ 2 ≤ 1 := pow_le_one₀ hsu0 hsu
  have hmain : E ≤ 4 * K * nsq (avg u u) := by
    have e1 : avg ν ν = fun x => avg u u x + (avg v ν x + avg u v x) := by
      have : ν = fun x => u x + v x := by funext x; simp [hv]
      have e2 : avg ν ν = fun x => avg u ν x + avg v ν x := by rw [← avg_add_left, ← this]
      have e3 : avg u ν = fun x => avg u u x + avg u v x := by rw [← avg_add, ← this]
      rw [e2, e3]
      funext x; ring
    have h1 : nsq (avg v ν) ≤ t := (hν.nsq_avg_le_left v).trans hnv
    have h2 : nsq (avg u v) ≤ t := ((nsq_avg_le hu0 v).trans
      (mul_le_of_le_one_left (nsq_nonneg _) hsu2)).trans hnv
    have h3 := nsq_add_le (avg v ν) (avg u v)
    have h4 := nsq_add_le (avg u u) fun x => avg v ν x + avg u v x
    rw [← e1] at h4
    have h5 : nsq (avg ν ν) ≤ 2 * nsq (avg u u) + 8 * t := by linarith
    have := mul_le_mul_of_nonneg_left h5 hK0.le
    linarith
  have hup : (#A : ℝ) * t ^ 2 ≤ E := by
    rw [mul_comm, ← nsq_chi, ← nsq_smul]
    refine (nsq_mono (fun x => mul_nonneg ht0.le (chi_nonneg _ _)) fun x => ?_).trans hnu
    by_cases hx : x ∈ A
    · simp only [hu, chi_of_mem hx, one_mul, mul_one]; exact mem_pop.1 hx
    · simp [hu, chi_of_notMem hx]
  have hup' : E * #A ≤ 256 * K ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hE
    calc E * (E * #A) = 256 * K ^ 2 * (#A * t ^ 2) := by rw [← htK]; ring
      _ ≤ _ := by rw [mul_comm E]; exact mul_le_mul_of_nonneg_left hup (by positivity)
  refine ⟨hup', ?_, ?_⟩
  · have h1 : nsq (avg u u) ≤ (∑ x, u x) * E := (nsq_avg_le hu0 u).trans
      (mul_le_mul (by nlinarith) hnu (nsq_nonneg _) hsu0)
    have h2 : ∑ x, u x ≤ E * #A := by
      rw [hu, sum_chi_mul, mul_comm, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun x _ => hle x
    refine le_of_mul_le_mul_left ?_ hE
    calc E * 1 = E := mul_one _
      _ ≤ _ := hmain
      _ ≤ 4 * K * ((E * #A) * E) := mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_right h2 hE.le)) (by positivity)
      _ = _ := by ring
  · have hAs : ∀ x ∈ A, x⁻¹ ∈ A := inv_mem_pop hs
    rw [flp_chi_of_symm hAs]
    have huc : ∀ x, u x ≤ E * chi A x := fun x => by
      rw [mul_comm E]; exact mul_le_mul_of_nonneg_left (hle x) (chi_nonneg _ _)
    have h1 : nsq (avg u u) ≤ E ^ 4 * nsq (avg (chi A) (chi A)) := by
      have : nsq (avg (fun x => E * chi A x) fun x => E * chi A x) =
          E ^ 4 * nsq (avg (chi A) (chi A)) := by
        rw [avg_smul_left, avg_smul, nsq_smul, nsq_smul]; ring
      rw [← this]
      exact nsq_mono (avg_nonneg hu0 hu0) fun x => (avg_mono hu0 huc x).trans
        (avg_mono_left (fun y => mul_nonneg hE.le (chi_nonneg _ _)) huc x)
    have h2 : 1 ≤ 4 * K * E ^ 3 * nsq (avg (chi A) (chi A)) := by
      refine le_of_mul_le_mul_left ?_ hE
      calc E * 1 = E := mul_one _
        _ ≤ _ := hmain
        _ ≤ 4 * K * (E ^ 4 * nsq (avg (chi A) (chi A))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have h3 : (E * #A) ^ 3 ≤ (256 * K ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hup' 3
    refine le_of_mul_le_mul_left ?_ (pow_pos hE 3)
    calc E ^ 3 * (#A : ℝ) ^ 3 = (E * #A) ^ 3 * 1 := by ring
      _ ≤ (256 * K ^ 2) ^ 3 * (4 * K * E ^ 3 * nsq (avg (chi A) (chi A))) :=
        mul_le_mul h3 h2 zero_le_one (by positivity)
      _ = _ := by ring

/-- Products of at most `C` elements of a symmetric set containing `1`. -/
theorem wordBall_subset_pow {S : Finset G} (h1 : (1 : G) ∈ S) (hs : ∀ g ∈ S, g⁻¹ ∈ S) (C : ℕ) :
    Calculus.wordBall (S : Set G) C ⊆ ((S ^ C : Finset G) : Set G) := by
  rintro _ ⟨l, hl, hmem, rfl⟩
  have hmono : ∀ m n, m ≤ n → S ^ m ⊆ S ^ n := fun m n h => by
    induction h with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans (by rw [pow_succ]; exact subset_mul_left _ h1)
  refine hmono _ _ hl ?_
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    refine mul_mem_mul ?_ (ih (by simp at hl; omega) fun b hb => hmem b (by simp [hb]))
    exact (hmem a (by simp)).elim id fun h => by simpa using hs _ h

end

/-- The Bourgain–Gamburd flattening lemma. -/
theorem flattening (C : ℕ) : ∃ R : ℕ, ∀ (G : Type*) [Fintype G] [Group G] [DecidableEq G]
    (μ : G → ℝ), IsProb μ → IsSymm μ → ∀ K : ℝ, 2 ≤ K →
    nsq μ ≤ K * nsq (cpow μ 4) →
    ∃ S : Finset G, (1 : G) ∈ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ 1 ≤ K ^ R * ∑ g ∈ S, cpow μ 4 g ∧
      nsq μ * (Calculus.wordBall (S : Set G) C).ncard ≤ K ^ R := by
  obtain ⟨a, ha⟩ := exists_absorb (2 ^ 26) 7
  obtain ⟨b, hb⟩ := exists_absorb (2 ^ 24) (10 * a)
  obtain ⟨c, hc⟩ := exists_absorb (2 ^ (C + 8)) ((3 * C + 1) * b + 2)
  obtain ⟨d, hd⟩ := exists_absorb (2 ^ 19) (2 * a + b + 4)
  refine ⟨max c d, fun G _ _ _ μ hμ hs K hK hflat => ?_⟩
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hE : 0 < nsq μ := by
    have := sq_sum_le_card_mul_nsq (f := μ) (D := univ) (by simp)
    rw [hμ.sum_eq] at this
    by_contra h
    have h0 : nsq μ = 0 := le_antisymm (not_lt.1 h) (nsq_nonneg _)
    rw [h0] at this; norm_num at this
  set E := nsq μ with hEdef
  set ν := avg μ μ with hν
  have h4 : cpow μ 4 = avg ν ν := by
    rw [show 4 = 2 + 2 from rfl, cpow_add, show cpow μ 2 = ν by rw [cpow_succ, cpow_one]]
  rw [h4] at hflat ⊢
  obtain ⟨A, hAt, hAup, hAlow, hAen⟩ := exists_level (hμ.mul hμ) hs.sq hE hK1 (avg_le_nsq hs) hflat
  have hA : A.Nonempty := by
    rw [← card_pos]; by_contra h; rw [Nat.pos_iff_ne_zero, not_not] at h; simp [h] at hAlow
    linarith
  have hL1 : 1 ≤ K ^ a := one_le_pow₀ hK1
  have hL2 : 1 ≤ K ^ b := one_le_pow₀ hK1
  obtain ⟨B, hBA, hB, hBD⟩ := bsg A hA hL1 (hAen.trans
    (mul_le_mul_of_nonneg_right (ha K hK) (nsq_nonneg _)))
  have hA0 : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hB0 : (0 : ℝ) < #B := by
    by_contra h
    have : (#B : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hB; linarith
  have hBD' : (#(B⁻¹ * B) : ℝ) ≤ K ^ b * #B := by
    refine hBD.trans (mul_le_mul_of_nonneg_right ?_ hB0.le)
    have := hb K hK
    rwa [mul_comm 10, pow_mul] at this
  obtain ⟨S, hS1, hSs, hSmass, hSpow⟩ := approx_of_doubling B
    (card_pos.1 (Nat.cast_pos.1 hB0)) hL2 hBD'
  have hmono : ∀ m, m ≤ max c d → K ^ m ≤ K ^ max c d := fun m h => pow_le_pow_right₀ hK1 h
  refine ⟨S, hS1, hSs, ?_, ?_⟩
  · -- mass
    set t := E / (16 * K) with ht
    have ht0 : 0 < t := by positivity
    have htK : 16 * K * t = E := by rw [ht]; field_simp
    have hBt : ∀ x, t * chi B x ≤ ν x := fun x => by
      by_cases hx : x ∈ B
      · rw [chi_of_mem hx, mul_one, ht, div_le_iff₀' (by positivity)]; exact hAt x (hBA hx)
      · rw [chi_of_notMem hx, mul_zero]; exact (hμ.mul hμ).nonneg x
    have hBt' : ∀ x, t * flp (chi B) x ≤ ν x := fun x => by
      have hνs : IsSymm ν := hs.sq
      rw [← hνs x]; exact hBt x⁻¹
    have hm : t ^ 2 * ∑ g ∈ S, avg (chi B) (flp (chi B)) g ≤ ∑ g ∈ S, avg ν ν g := by
      rw [mul_sum]
      refine sum_le_sum fun g _ => ?_
      have : t ^ 2 * avg (chi B) (flp (chi B)) g =
          avg (fun x => t * chi B x) (fun x => t * flp (chi B) x) g := by
        rw [avg_smul_left, avg_smul]; ring
      rw [this]
      exact (avg_mono_left (fun y => mul_nonneg ht0.le (chi_nonneg _ _)) hBt g).trans
        (avg_mono (hμ.mul hμ).nonneg hBt' g)
    have hm0 : 0 ≤ ∑ g ∈ S, avg ν ν g :=
      sum_nonneg fun g _ => avg_nonneg (hμ.mul hμ).nonneg (hμ.mul hμ).nonneg g
    have hlow : 1 ≤ 32 * K ^ (a + 1) * (E * #B) := by
      calc (1 : ℝ) ≤ 4 * K * (E * #A) := hAlow
        _ ≤ 4 * K * (E * (8 * K ^ a * #B)) := by gcongr
        _ = _ := by ring
    have hlow2 : 1 ≤ (32 * K ^ (a + 1) * (E * #B)) ^ 2 := one_le_pow₀ hlow
    have hfin : 1 ≤ 2 ^ 19 * K ^ (2 * a + b + 4) * ∑ g ∈ S, avg ν ν g := by
      calc (1 : ℝ) ≤ _ := hlow2
        _ = 2 ^ 18 * K ^ (2 * a + 4) * (t ^ 2 * (#B : ℝ) ^ 2) := by rw [← htK]; ring
        _ ≤ 2 ^ 18 * K ^ (2 * a + 4) * (t ^ 2 * (2 * K ^ b * ∑ g ∈ S, avg (chi B) (flp (chi B)) g)) := by
          gcongr
        _ = 2 ^ 19 * K ^ (2 * a + b + 4) * (t ^ 2 * ∑ g ∈ S, avg (chi B) (flp (chi B)) g) := by ring
        _ ≤ _ := by gcongr
    exact hfin.trans (mul_le_mul_of_nonneg_right ((hd K hK).trans (hmono d (le_max_right _ _))) hm0)
  · have hcard : ((Calculus.wordBall (S : Set G) C).ncard : ℝ) ≤ #(S ^ C) := by
      rw [← Set.ncard_coe_finset]
      exact_mod_cast Set.ncard_le_ncard (wordBall_subset_pow hS1 hSs C) (S ^ C).finite_toSet
    have hBA' : (#B : ℝ) ≤ #A := Nat.cast_le.2 (card_le_card hBA)
    calc E * (Calculus.wordBall (S : Set G) C).ncard
        ≤ E * ((2 * (K ^ b) ^ 3) ^ C * K ^ b * #A) :=
          mul_le_mul_of_nonneg_left (hcard.trans ((hSpow C).trans
            (mul_le_mul_of_nonneg_left hBA' (by positivity)))) hE.le
      _ = (2 * (K ^ b) ^ 3) ^ C * K ^ b * (E * #A) := by ring
      _ ≤ (2 * (K ^ b) ^ 3) ^ C * K ^ b * (256 * K ^ 2) :=
          mul_le_mul_of_nonneg_left hAup (by positivity)
      _ = 2 ^ (C + 8) * K ^ ((3 * C + 1) * b + 2) := by ring
      _ ≤ _ := (hc K hK).trans (hmono c (le_max_left _ _))

end

end Expansion
