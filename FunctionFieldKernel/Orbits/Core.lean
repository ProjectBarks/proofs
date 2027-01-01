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

public import FunctionFieldKernel.Orbits.Ideals
public import FunctionFieldKernel.Defs.Two

/-!
# Many orbits of embeddings of `OInt L` into `O`, up to a fixed scalar
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OrbitCount

open KernelCore

noncomputable section

open scoped nonZeroDivisors

variable {K D : Type} [Field K] [FFld K] [Ring D] [_root_.Algebra K D] [RatF K] [Fintype (Fq K)] [DecidableEq (Fq K)]

/-- Every ideal class of `L` contains an integral ideal meeting `adm b`. -/
theorem exists_ideal_adm {L : Type} [Field L] [FFld L] [_root_.Algebra K L] [Ext K L] {b : OInt K}
    (hb : b ≠ 0) (C : ClassGroup (OInt L)) :
    ∃ a : (Ideal (OInt L))⁰, ClassGroup.mk0 a = C ∧
      ∃ r ∈ adm b, algebraMap (OInt K) (OInt L) r ∈ (a : Ideal (OInt L)) := by
  have hb' : algebraMap (OInt K) (OInt L) b ≠ 0 := up_ne_zero hb
  obtain ⟨a, ha, hcop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime C
    (J := Ideal.span {algebraMap (OInt K) (OInt L) b}) (by rwa [Ne, Ideal.span_singleton_eq_bot])
  refine ⟨a, ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq] at hcop
  have htop : (a : Ideal (OInt L)).under (OInt K) ⊔ Ideal.span {b} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have := hP.isPrime
    obtain ⟨Q, hQ, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P _ (le_sup_left.trans hle)
    have hbQ : algebraMap (OInt K) (OInt L) b ∈ Q := by
      have : b ∈ Q.under (OInt K) := hQu ▸ hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
      exact this
    exact hQp.ne_top (top_le_iff.1 (hcop ▸ sup_le hQ ((Ideal.span_singleton_le_iff_mem _).2 hbQ)))
  obtain ⟨r, hr, t, ht, hrt⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : OInt K) ∈ _)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 ht
  have hcr : IsCoprime r b := ⟨1, t, by rw [one_mul, mul_comm, hrt]⟩
  by_cases hr0 : r = 0
  · -- `b` is a unit
    subst hr0
    have hu : IsUnit b := isCoprime_zero_left.1 hcr
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.IsIntegral.under_ne_bot (OInt K) (I := (a : Ideal (OInt L))) (nonZeroDivisors.coe_ne_zero a))
    exact ⟨r, ⟨hr0, 0, ↑hu.unit⁻¹, by simp⟩, hr⟩
  · exact ⟨r, ⟨hr0, hcr⟩, hr⟩

theorem map_sc {L : Type} [Field L] [FFld L] [_root_.Algebra K L] [Ext K L] (ψ : L →ₐ[K] D) (r : OInt K) :
    ψ ((algebraMap (OInt K) (OInt L) r : OInt L) : L) = sc D r :=
  by rw [algebraMap_up, coe_up]; exact ψ.commutes (r : K)

/-- **Core of Lemma 15.** For a fixed order `O` and a fixed `b ≠ 0` there are `m` prime to `b`
and `M > 0` with the following property. Let `ψ : L → D` carry `r OInt L` into `O` for some `r`
prime to `b`, and let the centralizer of `ψ ω` be `ψ(L)`. Then there are at least
`classNumber L / M` conjugates `g⁻¹ ψ g`, pairwise not conjugate under units of `O`, each
carrying `m OInt L` into `O`. -/
theorem exists_many (A : Ord (Fq K) D) (hA : Scal K A) (hO : ∀ r : OInt K, sc D r ∈ A.O) {b : OInt K} (hb : b ≠ 0) :
    ∃ m ∈ adm b, ∃ M : ℕ, 0 < M ∧
      ∀ {L : Type} [Field L] [FFld L] [_root_.Algebra K L] [Ext K L] (ψ : L →ₐ[K] D) (ω : L),
        (∃ r ∈ adm b, ∀ y : OInt L, sc D r * ψ (y : L) ∈ A.O) →
        (∀ c : D, c * ψ ω = ψ ω * c → ∃ l, ψ l = c) →
        ∃ P : Finset Dˣ, classNumber L ≤ M * P.card ∧
          (∀ g ∈ P, ∀ y : OInt L, sc D m * cj g (ψ (y : L)) ∈ A.O) ∧
          ∀ g ∈ P, ∀ h ∈ P, Conj A.O (ψ ω) g h → g = h := by
  obtain ⟨m, M, hM, H⟩ := exists_reps A (fun r : adm b => sc D (r : OInt K))
    (fun r t => sc_mul _ _) (fun r => hO _) (fun r => sc_comm _) (fun r => A.fin_sc hO r.2.1)
  refine ⟨m, m.2, M, hM, ?_⟩
  intro L _ _ _ _ ψ ω ⟨r, hr, hrO⟩ hcen
  let φ : L →+* D := ψ
  have hrc := sc_comm (D := D) r
  have h1 : extI φ A.O (sc D r) ⊤ ≤ A.O := extI_le fun x _ o ho => by
    rw [← mul_assoc]; exact A.mul_mem _ (hrO x) o ho
  have hz : ((algebraMap (OInt K) (OInt L) r : OInt L) : L) ≠ 0 := by
    exact OInt.coe_ne_zero_iff.2 (up_ne_zero hr.1)
  have hzr : φ ((algebraMap (OInt K) (OInt L) r : OInt L) : L) = sc D r := map_sc ψ r
  choose a ha t ht hta using exists_ideal_adm (L := L) hb
  have hlow : ∀ C, lmul (sc D (r * t C)) A.O ≤ extI φ A.O (sc D r) (a C) := fun C =>
    lmul_le.2 fun o ho => by
      have := mem_extI (ψ := φ) (r := sc D r) (hta C) ho
      rwa [show φ _ = sc D (t C) from map_sc ψ _, ← mul_assoc, ← sc_mul] at this
  obtain ⟨P, hP, hin, hsep⟩ := H (fun C => extI φ A.O (sc D r) (a C)) (ψ ω)
    (Set.range fun y : OInt L => ψ (y : L)) (fun c => ∃ l, ψ l = c)
    (fun C => ⟨(extI_mono le_top).trans h1, fun x hx y hy => extI_right A hx hy, fun h0 =>
      A.fin_sc hO (mul_ne_zero hr.1 (ht C).1) (AddSubgroup.relIndex_eq_zero_of_le_left (hlow C) h0)⟩)
    (fun C => ⟨⟨r * t C, (adm b).mul_mem hr (ht C)⟩, hlow C⟩)
    (by rintro C _ ⟨y, rfl⟩; exact extI_left y hrc) hcen
    (by
      rintro C C' _ ⟨l, rfl⟩ h
      rw [← ha C, ← ha C']
      exact mk0_eq_of_extI A hA ψ.commutes h1 hrc hz hzr h)
  rw [classNumber, Nat.card_eq_fintype_card]
  exact ⟨P, hP, fun g hg y => hin g hg _ ⟨y, rfl⟩, hsep⟩

end

end OrbitCount
