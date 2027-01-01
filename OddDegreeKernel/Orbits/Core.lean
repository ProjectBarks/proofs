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

public import OddDegreeKernel.Orbits.Ideals

/-!
# Many orbits of embeddings of `𝓞 L` into `O`, up to a fixed scalar
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.OR

open NumberField
open scoped nonZeroDivisors

variable {D : Type} [Ring D] [Algebra ℚ D]

/-- Positive integers prime to `b`. -/
def admN (b : ℕ) : Submonoid ℕ where
  carrier := {r | r ≠ 0 ∧ Nat.Coprime r b}
  one_mem' := ⟨one_ne_zero, Nat.coprime_one_left b⟩
  mul_mem' h h' := ⟨mul_ne_zero h.1 h'.1, Nat.Coprime.mul_left h.2 h'.2⟩

/-- Every ideal class of `L` contains an integral ideal meeting `admN b`. -/
theorem exists_ideal_adm {L : Type} [Field L] [NumberField L] {b : ℕ}
    (hb : b ≠ 0) (C : ClassGroup (𝓞 L)) :
    ∃ a : (Ideal (𝓞 L))⁰, ClassGroup.mk0 a = C ∧
      ∃ r ∈ admN b, (r : 𝓞 L) ∈ (a : Ideal (𝓞 L)) := by
  have hb' : (b : 𝓞 L) ≠ 0 := by exact_mod_cast hb
  obtain ⟨a, ha, hcop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime C
    (J := Ideal.span {(b : 𝓞 L)}) (by simpa using hb')
  refine ⟨a, ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq] at hcop
  let J : Ideal ℤ := (a : Ideal (𝓞 L)).under ℤ
  have htop : J ⊔ Ideal.span {(b : ℤ)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have := hP.isPrime
    obtain ⟨Q, hQ, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P _ (le_sup_left.trans hle)
    have hbQ : (b : 𝓞 L) ∈ Q := by
      have : (b : ℤ) ∈ Q.under ℤ := hQu ▸ hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      simpa using this
    exact hQp.ne_top (top_le_iff.1 (hcop ▸ sup_le hQ ((Ideal.span_singleton_le_iff_mem _).2 hbQ)))
  obtain ⟨r, hr, t, ht, hrt⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 ht
  have hcr : IsCoprime r (b : ℤ) := ⟨1, t, by rw [one_mul, mul_comm, hrt]⟩
  have hmem : ∀ z ∈ J, (z.natAbs : 𝓞 L) ∈ (a : Ideal (𝓞 L)) := fun z hz ↦ by
    have hz' : (z : 𝓞 L) ∈ (a : Ideal (𝓞 L)) := hz
    rw [← Int.cast_natCast]
    rcases Int.natAbs_eq z with h | h
    · rwa [← h]
    · rw [h, Int.cast_neg, neg_mem_iff] at hz'; exact hz'
  by_cases hr0 : r = 0
  · subst hr0
    have hu : IsUnit (b : ℤ) := isCoprime_zero_left.1 hcr
    have hb1 : b = 1 := by simpa using Int.isUnit_iff_natAbs_eq.1 hu
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.IsIntegral.under_ne_bot ℤ (I := (a : Ideal (𝓞 L))) (nonZeroDivisors.coe_ne_zero a))
    exact ⟨z.natAbs, ⟨by simpa using hz0, by simp [hb1]⟩, hmem z hz⟩
  · exact ⟨r.natAbs, ⟨by simpa using hr0, by simpa using Int.isCoprime_iff_nat_coprime.1 hcr⟩,
      hmem r hr⟩

/-- **Many orbits of embeddings.** For a fixed order `O` and a fixed `b ≠ 0` there are `m` prime to `b`
and `M > 0` with the following property. Let `ψ : L → D` carry `r 𝓞 L` into `O` for some `r`
prime to `b`, and let the centralizer of `ψ ω` be `ψ(L)`. Then there are at least
`classNumber L / M` conjugates `g⁻¹ ψ g`, pairwise not conjugate under units of `O`, each
carrying `m 𝓞 L` into `O`. -/
theorem exists_many (A : Ord D) {b : ℕ} (hb : b ≠ 0) :
    ∃ m ∈ admN b, ∃ M : ℕ, 0 < M ∧
      ∀ {L : Type} [Field L] [NumberField L] (ψ : L →+* D) (ω : L),
        (∃ r ∈ admN b, ∀ y : 𝓞 L, (r : D) * ψ (y : L) ∈ A.O) →
        (∀ c : D, c * ψ ω = ψ ω * c → ∃ l, ψ l = c) →
        ∃ P : Finset Dˣ, classNumber L ≤ M * P.card ∧
          (∀ g ∈ P, ∀ y : 𝓞 L, (m : D) * cj g (ψ (y : L)) ∈ A.O) ∧
          ∀ g ∈ P, ∀ h ∈ P, Conj A.O (ψ ω) g h → g = h := by
  have hnO : ∀ r : ℕ, (r : D) ∈ A.O := fun r ↦ by simpa using A.O.nsmul_mem A.one_mem r
  obtain ⟨m, M, hM, H⟩ := exists_repsO A (fun r : admN b => ((r : ℕ) : D))
    (fun r t => by simp) (fun r => hnO _) (fun r z => (Nat.cast_commute _ z).eq)
    (fun r => A.fin_nsmul r.2.1)
  refine ⟨m, m.2, M, hM, ?_⟩
  intro L _ _ φ ω ⟨r, hr, hrO⟩ hcen
  have hrc : ∀ z : D, (r : D) * z = z * r := fun z ↦ (Nat.cast_commute r z).eq

  have h1 : extI φ A.O (r : D) ⊤ ≤ A.O := extI_le fun x _ o ho => by
    rw [← mul_assoc]; exact A.mul_mem _ (hrO x) o ho
  have hz : ((r : ℕ) : L) ≠ 0 := by exact_mod_cast hr.1
  have hzr : φ ((r : ℕ) : L) = r := map_natCast φ r
  choose a ha t ht hta using exists_ideal_adm (L := L) hb
  have hlow : ∀ C, lmul ((r * t C : ℕ) : D) A.O ≤ extI φ A.O (r : D) (a C) := fun C =>
    lmul_le.2 fun o ho => by
      have := mem_extI (ψ := φ) (r := (r : D)) (hta C) ho
      rwa [show φ ((t C : 𝓞 L) : L) = (t C : D) by simp, ← mul_assoc, ← Nat.cast_mul] at this
  obtain ⟨P, hP, hin, hsep, -⟩ := H (fun C => extI φ A.O (r : D) (a C)) (φ ω)
    (Set.range fun y : 𝓞 L => φ (y : L)) (fun c => ∃ l, φ l = c)
    (fun C => ⟨(extI_mono le_top).trans h1, fun x hx y hy => extI_right A hx hy, fun h0 =>
      A.fin_nsmul (mul_ne_zero hr.1 (ht C).1) (AddSubgroup.relIndex_eq_zero_of_le_left (hlow C) h0)⟩)
    (fun C => ⟨⟨r * t C, (admN b).mul_mem hr (ht C)⟩, hlow C⟩)
    (by rintro C _ ⟨y, rfl⟩; exact extI_left y hrc) hcen
    (by
      rintro C C' _ ⟨l, rfl⟩ h
      rw [← ha C, ← ha C']
      exact mk0_eq_of_extI A h1 hrc hz hzr h)
  exact ⟨P, hP, fun g hg y => hin g hg _ ⟨y, rfl⟩, hsep⟩

end CountPart.OR
