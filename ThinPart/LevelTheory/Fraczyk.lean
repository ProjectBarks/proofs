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

public import ThinPart.LevelTheory.Clifford

@[expose] public section

set_option linter.all false

/-!
# The abstract form of Fraczyk's character bound

Fraczyk, arXiv:1612.05354, Section 5.3, stated for a finite commutative group `T`.
-/

namespace LevelTheory

open Finset Polynomial TauCeti

noncomputable section

/-- For `n`-th roots of unity `z i ≠ 1` there is `k` coprime to `n` with
`1 ≤ ‖∏ i, (1 - z i ^ k)‖`. -/
theorem exists_pow_one_le_norm {ι : Type*} (s : Finset ι) {n : ℕ} (hn : n ≠ 0) (z : ι → ℂ)
    (hz : ∀ i ∈ s, z i ^ n = 1) (hz1 : ∀ i ∈ s, z i ≠ 1) :
    ∃ k : ℕ, k.Coprime n ∧ 1 ≤ ‖∏ i ∈ s, (1 - z i ^ k)‖ := by
  have : NeZero n := ⟨hn⟩
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n) with hζdef
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have hex : ∀ i ∈ s, ∃ a : ℕ, ζ ^ a = z i := fun i hi => by
    obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (hz i hi); exact ⟨a, ha⟩
  choose! a ha using hex
  let P : ℤ[X] := ∏ i ∈ s, (1 - X ^ a i)
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hP : ∀ μ : ℂ, Pc.eval μ = ∏ i ∈ s, (1 - μ ^ a i) := fun μ => by
    simp [Pc, P, Polynomial.map_prod, eval_prod]
  have hpow : ∀ μ ∈ primitiveRoots n ℂ, ∃ k : ℕ, k.Coprime n ∧ ζ ^ k = μ := fun μ hμ => by
    rw [mem_primitiveRoots hn.bot_lt] at hμ
    obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
    exact ⟨k, (hζ.pow_iff_coprime hn.bot_lt k).1 hμ, rfl⟩
  have hval : ∀ k : ℕ, Pc.eval (ζ ^ k) = ∏ i ∈ s, (1 - z i ^ k) := fun k => by
    rw [hP]
    exact prod_congr rfl fun i hi => by rw [← ha i hi, ← pow_mul, ← pow_mul, mul_comm]
  let r : ℤ := resultant (cyclotomic n ℤ) P (cyclotomic n ℂ).natDegree Pc.natDegree
  have hr : (r : ℂ) = ∏ μ ∈ primitiveRoots n ℂ, Pc.eval μ := by
    have := resultant_map_map (f := cyclotomic n ℤ) (g := P) (m := (cyclotomic n ℂ).natDegree)
      (n := Pc.natDegree) (Int.castRingHom ℂ)
    rw [map_cyclotomic,
      resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _), (cyclotomic.monic n ℂ).leadingCoeff,
      one_pow, one_mul, cyclotomic.roots_eq_primitiveRoots_val] at this
    exact this.symm
  have hne : ∀ μ ∈ primitiveRoots n ℂ, Pc.eval μ ≠ 0 := fun μ hμ => by
    obtain ⟨k, hk, rfl⟩ := hpow μ hμ
    rw [hval, prod_ne_zero_iff]
    intro i hi h
    have h1 : z i ^ k = 1 := (sub_eq_zero.1 h).symm
    exact hz1 i hi (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hk
      (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one (hz i hi))))
  have hr0 : r ≠ 0 := fun h => prod_ne_zero_iff.2 hne (by rw [← hr, h]; simp)
  have hr1 : 1 ≤ ‖(r : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hr0
  by_contra hcon
  push Not at hcon
  have hlt : ∀ μ ∈ primitiveRoots n ℂ, ‖Pc.eval μ‖ < 1 := fun μ hμ => by
    obtain ⟨k, hk, rfl⟩ := hpow μ hμ
    rw [hval]; exact hcon k hk
  rw [hr, norm_prod] at hr1
  have hmem : ζ ∈ primitiveRoots n ℂ := (mem_primitiveRoots hn.bot_lt).2 hζ
  have : ∏ μ ∈ primitiveRoots n ℂ, ‖Pc.eval μ‖ < ∏ _μ ∈ primitiveRoots n ℂ, (1 : ℝ) :=
    prod_lt_prod_of_nonempty₀ (fun μ hμ => norm_pos_iff.2 (hne μ hμ)) hlt ⟨ζ, hmem⟩
  simp at this
  linarith

variable {T : Type*} [CommGroup T] [Fintype T]

theorem hom_mem_virtual (θ : T →* ℂ) : (θ : T → ℂ) ∈ virtualCharacters ℂ T := by
  have hip : ip θ θ = 1 := by
    have hA : (Nat.card T : ℂ) ≠ 0 := card_ne_zero'
    simp only [ip, ← map_mul, mul_inv_cancel, map_one, sum_const, card_univ, nsmul_eq_mul,
      mul_one, ← Nat.card_eq_fintype_card]
    field_simp
  obtain ⟨i, hi⟩ : ∃ i : Irr T, ip (chi i) θ ≠ 0 := by
    by_contra h
    push Not at h
    have : (θ : T → ℂ) = 0 := funext fun t => by
      rw [expand (f := θ) (fun g h => by simp) t]; simp [h]
    rw [this] at hip; simp [ip] at hip
  have : chi i = θ := funext fun u => by
    have h2 : ip (chi i) θ * θ u = ip (chi i) θ * chi i u := by
      unfold ip
      rw [mul_assoc, mul_assoc, sum_mul, sum_mul]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight u⁻¹) _ _ fun t => ?_
      simp only [Equiv.coe_mulRight, mul_inv_rev, inv_inv, map_mul, chi_mul_of_comm]
      have : chi i u⁻¹ * chi i u = 1 := by rw [← chi_mul_of_comm, inv_mul_cancel, chi_one_of_comm]
      linear_combination (-(chi i t * θ t⁻¹ * θ u)) * this
    exact (mul_left_cancel₀ hi h2).symm
  rw [← this]; exact chi_mem_virtual i

/-- A character of `T` trivial on `K` and nontrivial at `γ ∉ K`. -/
theorem exists_char_sep (K : Subgroup T) {γ : T} (hγ : γ ∉ K) :
    ∃ θ : T →* ℂ, θ γ ≠ 1 ∧ ∀ t ∈ K, θ t = 1 := by
  have := Fintype.ofFinite (T ⧸ K)
  obtain ⟨j, hj⟩ := exists_chi_ne_one (a := (γ : T ⧸ K)) (by rwa [Ne, QuotientGroup.eq_one_iff])
  exact ⟨(linChar j).comp (QuotientGroup.mk' K), hj,
    fun t ht => by
      change chi j (t : T ⧸ K) = 1
      rw [(QuotientGroup.eq_one_iff t).2 ht, chi_one_of_comm]⟩

theorem norm_hom_eq_one (θ : T →* ℂ) (t : T) : ‖θ t‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card T)
    (by rw [← map_pow, pow_card_eq_one, map_one]) Fintype.card_ne_zero

/-- Fraczyk's bound. Let `f` be a virtual character of `T` whose `L²` norm weighted by `D` is at
most `W`. If `D γ ≤ D t` whenever `t` avoids each of the subgroups `K i`, then
`‖f γ‖ ≤ 4 ^ #s * W / D γ`. -/
theorem fraczyk_bound {ι : Type*} (s : Finset ι) (K : ι → Subgroup T) {γ : T}
    (hγ : ∀ i ∈ s, γ ∉ K i) {f : T → ℂ} (hf : f ∈ virtualCharacters ℂ T) (D : T → ℝ)
    (hD0 : ∀ t, 0 ≤ D t) (hDγ : 0 < D γ) (hD : ∀ t, (∀ i ∈ s, t ∉ K i) → D γ ≤ D t) {W : ℝ}
    (hW : (Nat.card T : ℝ)⁻¹ * ∑ t, D t * ‖f t‖ ^ 2 ≤ W) :
    ‖f γ‖ ≤ 4 ^ s.card * W / D γ := by
  choose! θ hθ hθK using fun i hi => exists_char_sep (K i) (hγ i hi)
  set n := Fintype.card T
  have hpow : ∀ i t, θ i t ^ n = 1 := fun i t => by rw [← map_pow, pow_card_eq_one, map_one]
  obtain ⟨k, -, hk⟩ := exists_pow_one_le_norm s Fintype.card_ne_zero (fun i => θ i γ)
    (fun i _ => hpow i γ) hθ
  let Θ : T → ℂ := ∏ i ∈ s, (1 - ((θ i ^ k : T →* ℂ) : T → ℂ))
  have hΘ : ∀ t, Θ t = ∏ i ∈ s, (1 - θ i t ^ k) := fun t => by simp [Θ]
  have hΘv : Θ ∈ virtualCharacters ℂ T := prod_mem_virtual _ _ fun i _ =>
    sub_mem one_mem_virtualCharacters
      (hom_mem_virtual (θ i ^ k))
  have hΘ2 : ∀ t, ‖Θ t‖ ^ 2 ≤ 4 ^ s.card := fun t => by
    rw [hΘ, norm_prod, ← prod_pow, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    have : ‖1 - θ i t ^ k‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_hom_eq_one]; norm_num
    calc ‖1 - θ i t ^ k‖ ^ 2 ≤ 2 ^ 2 := by gcongr
      _ = 4 := by norm_num
  have hpt : ∀ t, D γ * ‖(Θ * f) t‖ ^ 2 ≤ 4 ^ s.card * (D t * ‖f t‖ ^ 2) := fun t => by
    rw [Pi.mul_apply, norm_mul, mul_pow]
    by_cases ht : ∀ i ∈ s, t ∉ K i
    · rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_comm]
      exact mul_le_mul (hΘ2 t) (hD t ht) hDγ.le (by positivity)
    · push Not at ht
      obtain ⟨i, hi, hti⟩ := ht
      have : Θ t = 0 := by rw [hΘ]; exact prod_eq_zero hi (by simp [hθK i hi t hti])
      have := hD0 t
      rw [‹Θ t = 0›]; simp; positivity
  have h1 := norm_le_of_virtual (mul_mem_virtualCharacters hΘv hf) γ
  have h2 : ‖f γ‖ ≤ ‖(Θ * f) γ‖ := by
    rw [Pi.mul_apply, norm_mul, hΘ]
    exact le_mul_of_one_le_left (norm_nonneg _) hk
  rw [le_div_iff₀ hDγ, mul_comm]
  calc D γ * ‖f γ‖ ≤ D γ * ((Nat.card T : ℝ)⁻¹ * ∑ t, ‖(Θ * f) t‖ ^ 2) := by
        gcongr; exact h2.trans h1
    _ = (Nat.card T : ℝ)⁻¹ * ∑ t, D γ * ‖(Θ * f) t‖ ^ 2 := by rw [← mul_sum]; ring
    _ ≤ (Nat.card T : ℝ)⁻¹ * ∑ t, 4 ^ s.card * (D t * ‖f t‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hpt t) (by positivity)
    _ = 4 ^ s.card * ((Nat.card T : ℝ)⁻¹ * ∑ t, D t * ‖f t‖ ^ 2) := by rw [← mul_sum]; ring
    _ ≤ _ := by gcongr

end

end LevelTheory
