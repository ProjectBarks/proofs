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

public import HomologyGrowth.Shared.LAct
public import HomologyGrowth.ReductionTheory.NormOne

@[expose] public section

/-!
# An element supported exactly on `S`, and the trace dual
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open NumberField IsDedekindDomain HomologyGrowth
open ReductionTheory (IsI)

namespace Shared

noncomputable section

section Shift

variable {F : Type} [Field F] [NumberField F]

theorem exists_dvd_pow {a π : 𝓞 F} (ha : a ≠ 0)
    (h : ∀ v : FinPlace F, a ∈ v.asIdeal → π ∈ v.asIdeal) : ∃ k : ℕ, a ∣ π ^ k := by
  obtain ⟨k, hk⟩ : π ∈ (Ideal.span {a}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP, hpr⟩
    have hP' := (Ideal.span_singleton_le_iff_mem _).1 hP
    exact h ⟨P, hpr, fun e => ha (by simpa [e] using hP')⟩ hP'
  exact ⟨k, Ideal.mem_span_singleton.1 hk⟩

/-- An element of `O_F` whose prime divisors are exactly the places in `S`. -/
theorem exists_shift (S : Finset (FinPlace F)) :
    ∃ π : 𝓞 F, SuppIn S π ∧ ∀ a, SuppIn S a → ∃ k : ℕ, a ∣ π ^ k := by
  classical
  choose a ha0 ha using fun v : FinPlace F => ReductionTheory.exists_mem_unique_prime v
  have hmem : ∀ w : FinPlace F, ∏ v ∈ S, a v ∈ w.asIdeal ↔ w ∈ S := fun w => by
    have := w.isPrime
    rw [Ideal.IsPrime.prod_mem_iff]
    exact ⟨fun ⟨v, hv, h⟩ => (ha v w).1 h ▸ hv, fun h => ⟨w, h, (ha w w).2 rfl⟩⟩
  exact ⟨∏ v ∈ S, a v, ⟨Finset.prod_ne_zero_iff.2 fun v _ => ha0 v, fun w => (hmem w).1⟩,
    fun c hc => exists_dvd_pow hc.1 fun w hw => (hmem w).2 (hc.2 w hw)⟩

variable {D : Type} [DivisionRing D] [Algebra F D] {m : ℕ} {S : Finset (FinPlace F)}
  {L : Submodule (𝓞 F) (Fin m → D)} {π : 𝓞 F}

theorem inLS_iff (hπ : SuppIn S π) (hπ' : ∀ a, SuppIn S a → ∃ k : ℕ, a ∣ π ^ k)
    {x : Fin m → D} : InLS S L x ↔ ∃ k : ℕ, (oi π ^ k) • x ∈ L := by
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨k, c, hc⟩ := hπ' a ha
    refine ⟨k, ?_⟩
    have := smul_int_mem L c hx
    rwa [smul_smul, ← map_mul, mul_comm, ← hc, map_pow] at this
  · rintro ⟨k, hk⟩
    exact ⟨π ^ k, SuppIn.pow' hπ k, by simpa using hk⟩

theorem exists_pow_map_mem (hπ : SuppIn S π) (hπ' : ∀ a, SuppIn S a → ∃ k : ℕ, a ∣ π ^ k)
    {M : Submodule (𝓞 F) (Fin m → D)} (hM : M.FG) (f : (Fin m → D) →ₗ[F] (Fin m → D))
    (h : ∀ x ∈ M, InLS S L (f x)) : ∃ k : ℕ, ∀ x ∈ M, (oi π ^ k) • f x ∈ L := by
  have up : ∀ {k l : ℕ} {x : Fin m → D}, k ≤ l → (oi π ^ k) • x ∈ L → (oi π ^ l) • x ∈ L := by
    intro k l x hkl hx
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hkl
    have := smul_int_mem L (π ^ e) hx
    rwa [smul_smul, oi, map_pow, ← pow_add] at this
  obtain ⟨t, rfl⟩ := hM
  suffices ∃ k : ℕ, ∀ x ∈ Submodule.span (𝓞 F) (t : Set (Fin m → D)), (oi π ^ k) • f x ∈ L from this
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun x hx => by simp at hx; simp [hx]⟩
  | insert a t _ ih =>
    obtain ⟨k, hk⟩ := ih fun x hx => h x (Submodule.span_mono (by simp) hx)
    obtain ⟨l, hl⟩ := (inLS_iff hπ hπ').1 (h a (Submodule.subset_span (by simp)))
    refine ⟨k + l, fun x hx => ?_⟩
    rw [Finset.coe_insert, Submodule.mem_span_insert] at hx
    obtain ⟨c, y, hy, rfl⟩ := hx
    rw [map_add, smul_add, ← algebraMap_smul F c a, map_smul, smul_comm]
    exact L.add_mem (smul_int_mem L c (up (Nat.le_add_left _ _) hl))
      (up (Nat.le_add_right _ _) (hk y hy))

end Shift

section Trace

variable {E : Type} [Field E] [NumberField E]

theorem isI_trace {z : E} (h : IsIntegral ℤ z) : IsI (Algebra.trace ℚ E z) :=
  IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace h)

/-- The trace dual of `O_E` has bounded denominator. -/
theorem exists_traceDual_bound : ∃ δ : ℕ, δ ≠ 0 ∧ ∀ z : E,
    (∀ w : 𝓞 E, IsI (Algebra.trace ℚ E (z * oi w))) → IsIntegral ℤ ((δ : E) * z) := by
  classical
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral ℤ ℚ E
  obtain ⟨δ, hδ⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.discr_isIntegral (R := ℤ) ℚ hb)
  refine ⟨δ.natAbs, Int.natAbs_ne_zero.2 ?_, fun z hz => ?_⟩
  · rintro rfl; exact Algebra.discr_not_zero_of_basis ℚ b (by simpa using hδ.symm)
  have hz' : z ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 E) E) := by
    refine Submodule.mem_traceDual.2 fun a ha => ?_
    obtain ⟨w, rfl⟩ := Submodule.mem_one.1 ha
    exact hz w
  have := isIntegral_discr_mul_of_mem_traceDual (A := ℤ) (K := ℚ) (1 : Submodule (𝓞 E) E) hb
    (Submodule.one_le.1 le_rfl) hz'
  rw [← hδ, algebraMap_smul, zsmul_eq_mul, mul_one] at this
  rcases Int.natAbs_eq δ with e | e
  · rw [e] at this; simpa using this
  · rw [e] at this; simpa using this.neg

end Trace

end

end Shared
