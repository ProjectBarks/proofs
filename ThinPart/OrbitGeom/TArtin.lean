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

public import ThinPart.OrbitGeom.TGalC

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup Subgroup

variable {G X : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X]

/-- A function constant on generators of each cyclic group and summing to zero on each cyclic
group vanishes. -/
theorem eq_zero_of_sums (ψ : G → ℚ) (h1 : ∀ g x, zpowers x = zpowers g → ψ x = ψ g)
    (h2 : ∀ g, ∑ x : zpowers g, ψ x.1 = 0) (g : G) : ψ g = 0 := by
  induction hN : orderOf g using Nat.strong_induction_on generalizing g with
  | _ N ih =>
  have hs := h2 g
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ zpowers g)) (by simp) ψ] at hs
  have : ∀ x ∈ Finset.univ.filter (· ∈ zpowers g),
      ψ x = if zpowers x = zpowers g then ψ g else 0 := fun x hx => by
    split_ifs with h
    · exact h1 g x h
    · have hx := (Finset.mem_filter.1 hx).2
      refine ih _ ?_ x rfl
      rw [← hN, ← Nat.card_zpowers, ← Nat.card_zpowers]
      exact lt_of_le_of_ne (card_le_of_le (zpowers_le.2 hx)) fun e =>
        h (eq_of_le_of_card_ge (zpowers_le.2 hx) e.ge)
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hs
  refine (mul_eq_zero.1 hs).resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨g, ?_⟩))
  simp

/-- Clearing denominators in a rational linear combination. -/
theorem exists_int_comb {κ ι : Type} [Fintype κ] [Fintype ι] (v : ι → κ → ℤ) (w : κ → ℤ)
    (h : ∀ a : κ → ℚ, (∀ i, ∑ j, a j * v i j = 0) → ∑ j, a j * w j = 0) :
    ∃ (k : ℕ) (c : ι → ℤ), k ≠ 0 ∧ ∀ j, k * w j = ∑ i, c i * v i j := by
  let v' : ι → κ → ℚ := fun i j => v i j
  have hw : (fun j => (w j : ℚ)) ∈ Submodule.span ℚ (Set.range v') := by
    by_contra hw
    obtain ⟨f, hf, hle⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
    have hf' : ∀ u : κ → ℤ, f (fun j => u j) = ∑ j, f (Pi.single j 1) * u j := fun u => by
      conv_lhs => rw [pi_eq_sum_univ' (fun j => (u j : ℚ)), map_sum]
      simp [mul_comm]
    refine hf ((hf' w).trans (h _ fun i => ?_))
    rw [← hf']
    have : f (v' i) ∈ (Submodule.span ℚ (Set.range v')).map f :=
      ⟨_, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    rwa [hle] at this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hw
  obtain ⟨⟨k, hk⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  choose d hd using hint
  have hk0 : k ≠ 0 := nonZeroDivisors.ne_zero hk
  refine ⟨k.natAbs, fun i => k.sign * d i, Int.natAbs_ne_zero.2 hk0, fun j => ?_⟩
  have : (k : ℚ) * w j = ∑ i, (d i : ℚ) * v i j := by
    rw [← congrFun hc j, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (d i : ℚ) = k * c i by simpa using hd i]; simp [v', mul_assoc]
  have : k * w j = ∑ i, d i * v i j := by exact_mod_cast this
  rw [← Int.sign_mul_self, mul_assoc, this, Finset.mul_sum]
  simp [mul_assoc]

namespace Models
variable (D : Models G)

/-- **Artin induction** for one model. -/
theorem artin_model (j : D.κ) : ∃ (k : ℕ) (c : Subgroup G → ℤ), k ≠ 0 ∧ ∀ i,
    (k : ℤ) * nu (D.e i) (D.M j) = ∑ H, c H * nu (D.e i) (perm H) := by
  refine exists_int_comb (fun H i => nu (D.e i) (perm H)) (fun i => nu (D.e i) (D.M j))
    fun a ha => ?_
  let ψ : G → ℚ := fun g => ∑ i, a i / D.n i * chi (D.e i) g
  have hn : ∀ i, (D.n i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (D.qi i).1
  have hψ : ∀ g, ψ g = 0 := eq_zero_of_sums ψ
    (fun g x h => Finset.sum_congr rfl fun i _ => by rw [(D.qi i).chi_eq h]) fun g => by
      simp only [ψ]; rw [Finset.sum_comm]
      have : ∀ i, ∑ x : zpowers g, a i / D.n i * chi (D.e i) x =
          Nat.card (zpowers g) * (a i * nu (D.e i) (perm (zpowers g))) := fun i => by
        rw [← Finset.mul_sum, ← Int.cast_sum, ← (D.qi i).nu_perm]
        have := hn i; push_cast; field_simp
      simp only [this, ← Finset.mul_sum]
      rw [show ∑ i, a i * _ = 0 from by exact_mod_cast ha _, mul_zero]
  have h0 : ∑ g, ψ g * chi (D.e j) g⁻¹ = 0 := by simp [hψ]
  simp only [ψ, Finset.sum_mul] at h0
  rw [Finset.sum_comm] at h0
  have : ∀ i, ∑ g, a i / D.n i * chi (D.e i) g * chi (D.e j) g⁻¹ =
      Fintype.card G * D.n j * (a i * nu (D.e i) (D.M j)) := fun i => by
    simp only [mul_assoc, ← Finset.mul_sum]
    have h3 := congrArg (Int.cast : ℤ → ℚ) ((D.qi i).nu_idl (D.qi j))
    push_cast at h3
    rw [← h3]
    have := hn i; field_simp
  simp only [this, ← Finset.mul_sum] at h0
  exact_mod_cast (mul_eq_zero.1 h0).resolve_left (mul_ne_zero (by simp) (hn j))

theorem ext_artin {k : ℕ} {c : Subgroup G → ℤ} {Z : AddSubgroup (X → ℤ)}
    (h : ∀ i, (k : ℤ) * nu (D.e i) Z = ∑ H, c H * nu (D.e i) (perm H)) (v : D.κ → ℝ) :
    k * (D.ext v).μ Z = ∑ H, c H * (D.ext v).μ (perm H) := by
  simp only [ext_app, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (k : ℝ) * nu (D.e i) Z = ∑ H, (c H : ℝ) * nu (D.e i) (perm H) := by exact_mod_cast h i
  rw [mul_left_comm, this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => by ring

/-- **Artin induction** for one lattice. -/
theorem artin {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z) : ∃ (k : ℕ) (c : Subgroup G → ℤ), k ≠ 0 ∧
    ∀ i, (k : ℤ) * nu (D.e i) Z = ∑ H, c H * nu (D.e i) (perm H) := by
  choose k c hk hc using D.artin_model
  -- scale everything by a common denominator
  let d : D.κ → ℕ := fun j => k j * nu (D.e j) (D.M j)
  have hd : ∀ j, d j ≠ 0 := fun j => mul_ne_zero (hk j) (nu_self_pos (D.qi j) (D.simp j)).ne'
  refine ⟨∏ j, d j, fun H => ∑ j, ((∏ l ∈ Finset.univ.erase j, d l) * nu (D.e j) Z : ℕ) * c j H,
    Finset.prod_ne_zero_iff.2 fun j _ => hd j, fun i => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ j, ∑ H, (((∏ l ∈ Finset.univ.erase j, d l) * nu (D.e j) Z : ℕ) : ℤ) * c j H *
      nu (D.e i) (perm H) = if j = i then ((∏ j, d j : ℕ) : ℤ) * nu (D.e i) Z else 0 := fun j => by
    simp only [mul_assoc, ← Finset.mul_sum, ← hc j i]
    split_ifs with h
    · subst h; rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]; simp only [d]; push_cast; ring
    · simp [D.nu_ne (Ne.symm h)]
  rw [Finset.sum_congr rfl fun j _ => this j]; simp

end Models

end

end OrbitGeom.Tor
