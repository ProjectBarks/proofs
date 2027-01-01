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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Finite sets of ideals and sums over them
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Zeta

open NumberField Ideal Finset Filter Topology Real
open scoped nonZeroDivisors

variable (L : Type*) [Field L] [NumberField L]

open Classical in
/-- Nonzero ideals of norm at most `x`. -/
noncomputable def ideals (x : ℝ) : Finset (Ideal (𝓞 L)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 L) ⌊x⌋₊).toFinset).filter
    fun I => I ≠ ⊥ ∧ (absNorm I : ℝ) ≤ x

variable {L}

theorem mem_ideals {x : ℝ} {I : Ideal (𝓞 L)} : I ∈ ideals L x ↔ I ≠ ⊥ ∧ (absNorm I : ℝ) ≤ x := by
  classical
  unfold ideals
  rw [mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨Nat.le_floor h.2, h⟩⟩

theorem ideals_mono {x y : ℝ} (h : x ≤ y) : ideals L x ⊆ ideals L y := fun _ hI =>
  mem_ideals.2 ⟨(mem_ideals.1 hI).1, (mem_ideals.1 hI).2.trans h⟩

/-- The norm of an ideal as a real number. -/
noncomputable def N (I : Ideal (𝓞 L)) : ℝ := absNorm I

theorem one_le_N {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) : 1 ≤ N I := by
  unfold N; exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt absNorm_eq_zero_iff.1 hI)

theorem N_pos {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) : 0 < N I := one_pos.trans_le (one_le_N hI)

theorem N_mul (I J : Ideal (𝓞 L)) : N (I * J) = N I * N J := by simp [N]

theorem N_pow (I : Ideal (𝓞 L)) (k : ℕ) : N (I ^ k) = N I ^ k := by simp [N]

theorem N_nonneg (I : Ideal (𝓞 L)) : 0 ≤ N I := Nat.cast_nonneg _

theorem log_N_nonneg (I : Ideal (𝓞 L)) : 0 ≤ log (N I) := log_natCast_nonneg _

theorem two_le_N {q : Ideal (𝓞 L)} (hq : Prime q) : 2 ≤ N q := by
  have h0 : absNorm q ≠ 0 := fun h => hq.ne_zero (absNorm_eq_zero_iff.1 h)
  have h1 : absNorm q ≠ 1 := fun h => hq.not_isUnit (isUnit_iff.2 (absNorm_eq_one_iff.1 h))
  unfold N; exact_mod_cast (by omega : 2 ≤ absNorm q)

theorem N_le_of_dvd {a b : Ideal (𝓞 L)} (hb : b ≠ ⊥) (h : a ∣ b) : N a ≤ N b := by
  have : absNorm b ≠ 0 := fun h => hb (absNorm_eq_zero_iff.1 h)
  unfold N; exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero this) (map_dvd absNorm h)

variable (L)

open Classical in
/-- Prime ideals of norm at most `x`. -/
noncomputable def primes (x : ℝ) : Finset (Ideal (𝓞 L)) := (ideals L x).filter Prime

variable {L}

theorem mem_primes {x : ℝ} {q : Ideal (𝓞 L)} : q ∈ primes L x ↔ Prime q ∧ N q ≤ x := by
  classical
  rw [primes, mem_filter, mem_ideals]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.ne_zero, h.2⟩, h.1⟩⟩

theorem card_ideals (x : ℝ) :
    (ideals L x).card = Nat.card {I : (Ideal (𝓞 L))⁰ // (absNorm (I : Ideal (𝓞 L)) : ℝ) ≤ x} := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero (mem_ideals.1 I.2).1⟩,
        (mem_ideals.1 I.2).2⟩
      invFun := fun I => ⟨I.1.1, mem_ideals.2 ⟨nonZeroDivisors.coe_ne_zero I.1, I.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem tendsto_card_ideals :
    Tendsto (fun x : ℝ => ((ideals L x).card : ℝ) / x) atTop (𝓝 (dedekindZeta_residue L)) := by
  simp only [card_ideals]; exact NumberField.Ideal.tendsto_norm_le_div_atTop₀ L

variable (L)

/-- `∑_{N I ≤ x} 1 / N I`. -/
noncomputable def A (x : ℝ) : ℝ := ∑ I ∈ ideals L x, 1 / N I

/-- `∑_{N I ≤ x} log N I / N I`. -/
noncomputable def Bsum (x : ℝ) : ℝ := ∑ I ∈ ideals L x, log (N I) / N I

/-- `∑_{N q ≤ x} log N q / N q` over primes. -/
noncomputable def mass (P : Finset (Ideal (𝓞 L))) : ℝ := ∑ q ∈ P, log (N q) / N q

variable {L}

theorem mass_nonneg (P : Finset (Ideal (𝓞 L))) :
    0 ≤ mass L P := sum_nonneg fun q _ => div_nonneg (log_N_nonneg q) (N_nonneg q)

theorem mass_mono {P Q : Finset (Ideal (𝓞 L))} (h : P ⊆ Q) : mass L P ≤ mass L Q :=
  sum_le_sum_of_subset_of_nonneg h fun q _ _ => div_nonneg (log_N_nonneg q) (N_nonneg q)

theorem one_le_A {x : ℝ} (hx : 1 ≤ x) : 1 ≤ A L x := by
  have h : (⊤ : Ideal (𝓞 L)) ∈ ideals L x := mem_ideals.2 ⟨top_ne_bot, by simpa using hx⟩
  have := single_le_sum (f := fun I : Ideal (𝓞 L) => 1 / N I)
    (fun I _ => div_nonneg zero_le_one (N_nonneg I)) h
  simpa [A, N] using this

open Classical in
/-- Multiples of `d` among ideals of norm at most `x`. -/
theorem sum_multiples {d : Ideal (𝓞 L)} (hd : d ≠ ⊥) (x : ℝ) (g : Ideal (𝓞 L) → ℝ) :
    ∑ I ∈ (ideals L x).filter (fun I => d ∣ I), g I = ∑ I ∈ ideals L (x / N d), g (d * I) := by
  classical
  have e : (ideals L x).filter (fun I => d ∣ I) = (ideals L (x / N d)).image (d * ·) := by
    ext I
    simp only [mem_filter, mem_image, mem_ideals]
    constructor
    · rintro ⟨⟨h0, hx⟩, J, rfl⟩
      refine ⟨J, ⟨right_ne_zero_of_mul h0, ?_⟩, rfl⟩
      rw [le_div_iff₀' (N_pos hd)]; simpa [N] using hx
    · rintro ⟨J, ⟨h0, hx⟩, rfl⟩
      rw [le_div_iff₀' (N_pos hd)] at hx
      exact ⟨⟨mul_ne_zero hd h0, by simpa [N] using hx⟩, dvd_mul_right _ _⟩
  rw [e, sum_image fun _ _ _ _ h => mul_left_cancel₀ hd h]

/-- The prime factors of `I` with multiplicity. -/
noncomputable def fac (I : Ideal (𝓞 L)) : Multiset (Ideal (𝓞 L)) :=
  UniqueFactorizationMonoid.normalizedFactors I

theorem mem_fac {q I : Ideal (𝓞 L)} : q ∈ fac I ↔ Prime q ∧ q ∣ I ∧ I ≠ ⊥ := by
  rw [fac]
  by_cases hn : I = 0
  · subst hn; simp [show UniqueFactorizationMonoid.normalizedFactors (⊥ : Ideal (𝓞 L)) = 0 from UniqueFactorizationMonoid.normalizedFactors_zero]
  · rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff hn]
    exact ⟨fun h => ⟨h.1, h.2, hn⟩, fun h => ⟨h.1, h.2.1⟩⟩

theorem log_N_eq_sum {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    log (N I) = ((fac I).map fun q => log (N q)).sum := by
  conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI]
  rw [← fac]
  have : ∀ q ∈ fac I, N q ≠ 0 := fun q hq => (N_pos (mem_fac.1 hq).1.ne_zero).ne'
  generalize fac I = s at this
  induction s using Multiset.induction_on with
  | empty => simp [N]
  | cons a s ih =>
    rw [Multiset.prod_cons, N_mul, log_mul (this a (by simp))
      (by rw [N]; exact_mod_cast mt absNorm_eq_zero_iff.1 (Multiset.prod_ne_zero fun h =>
        this 0 (Multiset.mem_cons_of_mem h) (by simp [N]))),
      ih fun q hq => this q (Multiset.mem_cons_of_mem hq)]
    simp

end CubicSupply.Zeta
end
