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

public import SuperApproximation.Expansion.Levels

/-!
# Comparison of Dirichlet energies

`sh s f = ∑ x, (f x - f (s * x))²` and `en Ω φ f = ∑ s ∈ Ω, sh (φ s) f`. `gap_iff_en`
restates the gap in these terms, and `exists_sh_le` bounds the energy of any fixed element of
`⟨Ω⟩` by a multiple of `en Ω`, uniformly over all finite quotients.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section
variable {G : Type*} [Fintype G] [Group G]

/-- The energy of one translation. -/
def sh (s : G) (f : G → ℝ) : ℝ := ∑ x, (f x - f (s * x)) ^ 2

/-- The total energy of the translations by the images of `Ω`. -/
def en {α : Type*} (Ω : Finset α) (φ : α → G) (f : G → ℝ) : ℝ := ∑ s ∈ Ω, sh (φ s) f

theorem sh_nonneg (s : G) (f : G → ℝ) : 0 ≤ sh s f := sum_nonneg fun _ _ => sq_nonneg _

theorem en_nonneg {α : Type*} (Ω : Finset α) (φ : α → G) (f : G → ℝ) : 0 ≤ en Ω φ f :=
  sum_nonneg fun _ _ => sh_nonneg _ _

theorem sh_le_en {α : Type*} {Ω : Finset α} (φ : α → G) {s : α} (hs : s ∈ Ω) (f : G → ℝ) :
    sh (φ s) f ≤ en Ω φ f := single_le_sum (f := fun s => sh (φ s) f) (fun _ _ => sh_nonneg _ _) hs

theorem sh_one (f : G → ℝ) : sh 1 f = 0 := by simp [sh]

theorem sh_inv (s : G) (f : G → ℝ) : sh s⁻¹ f = sh s f := by
  unfold sh
  rw [← sum_mul_left' s]
  exact sum_congr rfl fun x _ => by rw [inv_mul_cancel_left]; ring

theorem sh_mul_le (s t : G) (f : G → ℝ) : sh (s * t) f ≤ 2 * sh s f + 2 * sh t f := by
  unfold sh
  rw [← sum_mul_left' t fun x => (f x - f (s * x)) ^ 2, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc]
  nlinarith [sq_nonneg (f x - 2 * f (t * x) + f (s * (t * x)))]

theorem sh_sub_const (s : G) (f : G → ℝ) (c : ℝ) : sh s (fun x => f x - c) = sh s f := by
  simp [sh]

theorem energy_push [DecidableEq G] {α : Type*} (Ω : Finset α) (φ : α → G) (f : G → ℝ) :
    energy (push Ω φ) f = en Ω (fun s => (φ s)⁻¹) f / #Ω := sum_push_mul Ω φ _

theorem en_inv {Γ : Type*} [Group Γ] (Ω : Finset Γ) (φ : Γ →* G) (f : G → ℝ) :
    en Ω (fun s => (φ s)⁻¹) f = en Ω φ f := sum_congr rfl fun s _ => sh_inv _ _

/-- The gap in terms of the unnormalized energy. -/
theorem gap_iff_en [DecidableEq G] {Γ : Type*} [Group Γ] {Ω : Finset Γ} (hΩ : Ω.Nonempty)
    (φ : Γ →* G) (c : ℝ) :
    Gap (push Ω φ) c ↔ ∀ f : G → ℝ, ∑ x, f x = 0 → 2 * c * #Ω * nsq f ≤ en Ω φ f := by
  have h : (0 : ℝ) < #Ω := Nat.cast_pos.2 hΩ.card_pos
  rw [gap_iff]
  refine forall₂_congr fun f _ => ?_
  rw [energy_push, en_inv, le_div_iff₀ h]
  ring_nf

/-- Variance as a sum over pairs. -/
theorem sum_sq_sub_eq {f : G → ℝ} (hf : ∑ x, f x = 0) :
    ∑ x, ∑ y, (f x - f y) ^ 2 = 2 * Fintype.card G * nsq f := by
  have : ∀ x, ∑ y, (f x - f y) ^ 2 = Fintype.card G * f x ^ 2 + nsq f := fun x => by
    have e : ∀ y, (f x - f y) ^ 2 = f x ^ 2 - 2 * f x * f y + f y ^ 2 := fun y => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, sum_const, card_univ,
      nsmul_eq_mul, mul_zero, sub_zero, nsq]
  simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  unfold nsq; ring

end

/-- The energy of a fixed element of `⟨Ω⟩` is controlled by the energy of `Ω`, uniformly in
the finite quotient. -/
theorem exists_sh_le {Γ : Type} [Group Γ] (Ω : Finset Γ) {g : Γ}
    (hg : g ∈ Subgroup.closure (Ω : Set Γ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (G : Type) [Fintype G] [Group G] (φ : Γ →* G) (f : G → ℝ),
      sh (φ g) f ≤ K * en Ω φ f := by
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact ⟨1, zero_le_one, fun G _ _ φ f => by rw [one_mul]; exact sh_le_en _ hs f⟩
  | one => exact ⟨0, le_rfl, fun G _ _ φ f => by simp [sh_one]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨K, hK, ha⟩ := ha
    obtain ⟨L, hL, hb⟩ := hb
    refine ⟨2 * K + 2 * L, by positivity, fun G _ _ φ f => ?_⟩
    rw [map_mul]
    linarith [sh_mul_le (φ a) (φ b) f, ha G φ f, hb G φ f]
  | inv a _ ha =>
    obtain ⟨K, hK, ha⟩ := ha
    exact ⟨K, hK, fun G _ _ φ f => by rw [map_inv, sh_inv]; exact ha G φ f⟩

theorem exists_en_le {Γ : Type} [Group Γ] (Ω : Finset Γ) {α : Type*} (S : Finset α) (ι : α → Γ)
    (hS : ∀ g ∈ S, ι g ∈ Subgroup.closure (Ω : Set Γ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (G : Type) [Fintype G] [Group G] (φ : Γ →* G) (f : G → ℝ),
      en S (fun s => φ (ι s)) f ≤ K * en Ω φ f := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun G _ _ φ f => by simp [en]⟩
  | insert a S ha ih =>
    obtain ⟨K, hK, h1⟩ := ih fun g hg => hS g (mem_insert_of_mem hg)
    obtain ⟨L, hL, h2⟩ := exists_sh_le Ω (hS a (mem_insert_self _ _))
    refine ⟨L + K, by positivity, fun G _ _ φ f => ?_⟩
    have h3 := h1 G φ f
    have h4 := h2 G φ f
    change ∑ s ∈ insert a S, sh (φ (ι s)) f ≤ _
    rw [sum_insert ha]
    change ∑ s ∈ S, sh (φ (ι s)) f ≤ _ at h3
    linarith

/-! ### Passing up from a subgroup -/

section Up
variable {G : Type} [Fintype G] [Group G] [DecidableEq G]

/-- Summing a function over all cosets `H x`, each counted `|H|` times. -/
theorem sum_cosets (H : Subgroup G) [Fintype H] (F : G → ℝ) :
    ∑ x, ∑ h : H, F (h * x) = Fintype.card H * ∑ x, F x := by
  rw [sum_comm]
  simp [sum_mul_left']

theorem elts_eq_map (H : Subgroup G) [Fintype H] :
    elts H = (univ : Finset H).map (Function.Embedding.subtype _) := by
  ext x; simp [mem_elts]

theorem avg_haar_eq (H : Subgroup G) [Fintype H] (f : G → ℝ) (x : G) :
    ∑ h : H, f (h * x) = Fintype.card H * avg (haar H) f x := by
  rw [avg_haar, elts_eq_map, sum_map, card_map, card_univ,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rfl

/-- Orthogonality of the coset average and the remainder. -/
theorem nsq_eq_haar (H : Subgroup G) (f : G → ℝ) :
    nsq f = nsq (avg (haar H) f) + nsq fun x => f x - avg (haar H) f x := by
  have hid : avg (haar H) (avg (haar H) f) = avg (haar H) f :=
    avg_haar_of_inv fun _ hs x => avg_haar_mul H f hs x
  have : ip (avg (haar H) f) f = nsq (avg (haar H) f) := by
    have := ip_avg_symm (isSymm_haar H) (avg (haar H) f) f
    rw [hid] at this
    rw [this, ip_self]
  rw [nsq_sub, ip_comm]; linarith

/-- A gap on `H` controls the deviation from the coset averages. -/
theorem within_cosets {α : Type*} (S : Finset α) (H : Subgroup G) [Fintype H] (ψ : α → H)
    {a : ℝ} (hH : ∀ f : H → ℝ, ∑ x, f x = 0 → a * nsq f ≤ en S ψ f) (f : G → ℝ) :
    a * nsq (fun x => f x - avg (haar H) f x) ≤ en S (fun s => (ψ s : G)) f := by
  have hN : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have key : ∀ x, a * ∑ h : H, (f (h * x) - avg (haar H) f (h * x)) ^ 2 ≤
      ∑ s ∈ S, ∑ h : H, (f (h * x) - f (ψ s * (h * x))) ^ 2 := fun x => by
    have := hH (fun h => f (h * x) - avg (haar H) f x) (by
      rw [sum_sub_distrib, avg_haar_eq]; simp)
    simpa [nsq, en, sh, avg_haar_mul H f (Subtype.prop _), mul_assoc] using this
  have := sum_le_sum fun x (_ : x ∈ univ) => key x
  rw [← mul_sum, sum_cosets H fun x => (f x - avg (haar H) f x) ^ 2, sum_comm] at this
  simp only [fun s : α => sum_cosets H fun x => (f x - f (ψ s * x)) ^ 2, ← mul_sum] at this
  rw [mul_left_comm] at this
  exact le_of_mul_le_mul_left this hN

theorem sq_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- If the sets `H r`, `r ∈ R`, cover `G`, the energy of `R` controls the coset averages. -/
theorem across_cosets (H : Subgroup G) (R : Finset G) (hR : ∀ g, ∃ r ∈ R, g * r⁻¹ ∈ H)
    {f : G → ℝ} (hf : ∑ x, f x = 0) :
    2 * nsq (avg (haar H) f) ≤
      6 * #R * nsq (fun x => f x - avg (haar H) f x) + 3 * en R id f := by
  set g := avg (haar H) f with hg
  set e : G → ℝ := fun x => f x - g x with he
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hg0 : ∑ x, g x = 0 := by rw [hg, sum_avg, hf, mul_zero]
  have h1 : ∀ x, ∑ y, (g x - g y) ^ 2 ≤ Fintype.card G * ∑ r ∈ R, (g x - g (r * x)) ^ 2 :=
    fun x => by
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      refine sum_le_sum fun y _ => ?_
      obtain ⟨r, hr, h⟩ := hR (y * x⁻¹)
      have : g y = g (r * x) := by
        rw [hg, ← avg_haar_mul H f h (r * x)]; congr 1; group
      rw [this]
      exact single_le_sum (f := fun r => (g x - g (r * x)) ^ 2) (fun _ _ => sq_nonneg _) hr
  have h2 : 2 * nsq g ≤ ∑ r ∈ R, sh r g := by
    have := sum_le_sum fun x (_ : x ∈ univ) => h1 x
    rw [sum_sq_sub_eq hg0, ← mul_sum, sum_comm] at this
    refine le_of_mul_le_mul_left ?_ hN
    unfold sh; linarith
  have h3 : ∀ r, sh r g ≤ 6 * nsq e + 3 * sh r f := fun r => by
    have e1 : nsq e = ∑ x, e (r * x) ^ 2 := (sum_mul_left' r fun x => e x ^ 2).symm
    calc sh r g ≤ ∑ x, (3 * e x ^ 2 + 3 * e (r * x) ^ 2 + 3 * (f x - f (r * x)) ^ 2) :=
          sum_le_sum fun x _ => by
            have := sq_three (g x - f x) (f (r * x) - g (r * x)) (f x - f (r * x))
            simp only [he]
            linarith
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← e1]
          unfold nsq sh; ring
  have h4 := sum_le_sum fun r (_ : r ∈ R) => h3 r
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h4
  unfold en; simp only [id]; linarith

end Up

/-- A gap passes up from a finite index subgroup, uniformly over finite quotients. Here
`ι : Δ →* Γ` has image of finite index. -/
theorem gap_up {Γ Δ : Type} [Group Γ] [Group Δ] {Ω : Finset Γ} {S : Finset Δ}
    (hΩ : Ω.Nonempty) (hS : S.Nonempty) (hgen : Subgroup.closure (Ω : Set Γ) = ⊤)
    (ι : Δ →* Γ) [ι.range.FiniteIndex] {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (G H : Type) [Fintype G] [Group G] [DecidableEq G]
      [Fintype H] [Group H] [DecidableEq H] (φ : Γ →* G) (ψ : Δ →* H) (j : H →* G),
      Function.Surjective φ → Function.Surjective ψ → Function.Injective j →
      j.comp ψ = φ.comp ι → Gap (push S ψ) c → Gap (push Ω φ) c' := by
  classical
  have : Fintype (Γ ⧸ ι.range.normalCore) := Fintype.ofFinite _
  set R : Finset Γ := univ.image fun x : Γ ⧸ ι.range.normalCore => x.out with hRdef
  have hR : ∀ g : Γ, ∃ r ∈ R, g * r⁻¹ ∈ ι.range := fun g => by
    refine ⟨(g : Γ ⧸ ι.range.normalCore).out, mem_image_of_mem _ (mem_univ _), ?_⟩
    have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : Γ ⧸ ι.range.normalCore))
    have := ι.range.normalCore_normal.conj_mem _ h (g : Γ ⧸ ι.range.normalCore).out
    refine ι.range.normalCore_le ?_
    convert this using 1; group
  obtain ⟨K, hK, hKS⟩ := exists_en_le Ω S ι fun g _ => hgen ▸ Subgroup.mem_top g
  obtain ⟨L, hL, hLR⟩ := exists_en_le Ω R id fun g _ => hgen ▸ Subgroup.mem_top g
  have hΩ0 : (0 : ℝ) < #Ω := Nat.cast_pos.2 hΩ.card_pos
  have hS0 : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  set a := 2 * c * #S with ha
  have ha0 : 0 < a := by positivity
  set B := (1 + 3 * #R) * (K / a) + 2 * L + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨1 / (2 * #Ω * B), by positivity, ?_⟩
  intro G H _ _ _ _ _ _ φ ψ j hφ hψ hj hcomp hgap
  rw [gap_iff_en hΩ, show 2 * (1 / (2 * (#Ω : ℝ) * B)) * #Ω = 1 / B by field_simp]
  intro f hf
  rw [one_div_mul_eq_div, div_le_iff₀ hB0]
  set E := en Ω φ f
  have hE : 0 ≤ E := en_nonneg _ _ _
  let e : H ≃* j.range := MonoidHom.ofInjective hj
  have : Fintype j.range := Fintype.ofFinite _
  have hjψ : ∀ s, j (ψ s) = φ (ι s) := fun s => DFunLike.congr_fun hcomp s
  have hin := within_cosets S j.range (fun s => e (ψ s)) (a := a) (fun u hu => by
    have := (gap_iff_en hS ψ c).1 hgap (fun x => u (e x)) ((e.toEquiv.sum_comp u).trans hu)
    have e1 : nsq (fun x => u (e x)) = nsq u := e.toEquiv.sum_comp fun x => u x ^ 2
    have e2 : en S ψ (fun x => u (e x)) = en S (fun s => e (ψ s)) u :=
      sum_congr rfl fun s _ => by
        simp only [sh, map_mul]; exact e.toEquiv.sum_comp fun x => (u x - u (e (ψ s) * x)) ^ 2
    rwa [e1, e2] at this) f
  have hin' : en S (fun s => ((e (ψ s) : j.range) : G)) f ≤ K * E :=
    le_trans (le_of_eq (sum_congr rfl fun s _ => congrArg (sh · f) (hjψ s))) (hKS G φ f)
  have hac := across_cosets j.range (R.image φ) (fun g => by
    obtain ⟨g, rfl⟩ := hφ g
    obtain ⟨r, hr, d, hd⟩ := hR g
    refine ⟨φ r, mem_image_of_mem _ hr, ψ d, ?_⟩
    rw [hjψ, hd, map_mul, map_inv]) hf
  have hcard : (#(R.image φ) : ℝ) ≤ #R := Nat.cast_le.2 card_image_le
  have hac' : en (R.image φ) id f ≤ L * E :=
    (sum_image_le_of_nonneg (f := fun r => sh r f) fun _ _ => sh_nonneg _ _).trans (hLR G φ f)
  rw [nsq_eq_haar j.range f]
  set X := nsq (avg (haar j.range) f)
  set Y := nsq fun x => f x - avg (haar j.range) f x
  have hY0 : 0 ≤ Y := nsq_nonneg _
  have hX0 : 0 ≤ X := nsq_nonneg _
  have hY : Y ≤ K / a * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha0]; linarith
  have h5 : (#(R.image φ) : ℝ) * Y ≤ #R * Y := mul_le_mul_of_nonneg_right hcard hY0
  have h6 : (1 + 3 * #R) * Y ≤ (1 + 3 * #R) * (K / a * E) :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have hLE : 0 ≤ L * E := by positivity
  rw [hB]; linarith

end

end Expansion
