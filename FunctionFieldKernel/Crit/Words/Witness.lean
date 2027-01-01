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

public import FunctionFieldKernel.Crit.Words.Regular

/-!
# Lemma 25 and a witness for its hypotheses

The witness is `Aut(A₅)²`, acting by right translation on the functions with zero sum on
every coset of `A₅²`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Words

open Finset

/-- **Lemma 25**, with the explicit exponent `5 |Φ| |Aut Φ|² + 3`. -/
theorem wordStatement : WordStatement := by
  intro Φ _ _ _ hΦ
  refine ⟨exponent Φ, fun J _ _ K hK => ⟨?_, ?_⟩⟩
  · rintro S hS ⟨_, _⟩ ⟨b, rfl⟩
    exact within_iff_list.1 (within_subgroup hΦ K (inner_mem hK) hS b)
  · intro E _ _ _ σ hinv S hS v hv
    rw [one_div]
    refine displacement_subgroup hΦ K (inner_mem hK) (isoAction_of_rep σ)
      (norm_nsmul_rclike ℂ) (fun w hw => hinv w ?_) hS hv
    rintro ⟨_, _⟩ ⟨b, rfl⟩
    exact hw b

theorem finite_mulAut (Φ : Type) [Group Φ] [Finite Φ] : Finite (MulAut Φ) :=
  MulEquiv.finite_left

/-- The space of functions with zero coset sums is nonzero when `Φ` is nontrivial. -/
theorem zeroSpace_nontrivial {Φ J : Type} [Group Φ] [Fintype Φ] [Fintype J] [DecidableEq J]
    [Nontrivial (J → Φ)] (K : Subgroup (J → MulAut Φ)) [Fintype K]
    (hK : ∀ b : J → Φ, inner b ∈ K) (hinj : Function.Injective (innerIn K hK)) :
    Nontrivial (ZeroSpace K hK) := by
  classical
  set θ : ℝ := 1 / Fintype.card (J → Φ)
  have hc : (1 : ℝ) < Fintype.card (J → Φ) := by exact_mod_cast Fintype.one_lt_card
  have hz : CosetZero (innerIn K hK) (testFn (innerIn K hK) (· = 1) θ) := by
    refine cosetZero_testFn hinj ?_
    rw [div_mul_cancel₀ _ (by linarith)]
    simp
  refine ⟨⟨⟨WithLp.toLp 2 fun x => (testFn (innerIn K hK) (· = 1) θ x : ℂ), hz.ofReal⟩, 0, ?_⟩⟩
  intro h
  have h1 : (testFn (innerIn K hK) (· = 1) θ (innerIn K hK 1) : ℂ) = 0 :=
    congrArg (fun w : ZeroSpace K hK => w.1 (innerIn K hK 1)) h
  rw [testFn, extend_apply hinj] at h1
  have h2 : (1 : ℝ) - θ = 0 := by exact_mod_cast (by simpa using h1 : (1 : ℂ) - θ = 0)
  have h3 : θ < 1 := by rw [div_lt_one (by linarith)]; exact hc
  linarith

/-- The hypotheses of Lemma 25 hold jointly for `Aut(A₅)²`. -/
theorem wordWitness : WordWitness := by
  classical
  have h5 : Nat.card (Fin 5) = 5 := by simp
  have hs : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup h5.ge
  have hΦ : ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by
    by_contra h
    push Not at h
    have : IsMulCommutative (alternatingGroup (Fin 5)) := ⟨⟨h⟩⟩
    rw [alternatingGroup.isMulCommutative_iff_card_le_three, h5] at this
    omega
  have := finite_mulAut (alternatingGroup (Fin 5))
  let K : Subgroup (Fin 2 → MulAut (alternatingGroup (Fin 5))) := ⊤
  have : Fintype K := Fintype.ofFinite K
  have hK : ∀ b : Fin 2 → alternatingGroup (Fin 5), inner b ∈ K := fun _ => trivial
  refine ⟨alternatingGroup (Fin 5), inferInstance, inferInstance, hs, hΦ, Fin 2, inferInstance,
    K, ZeroSpace K hK, inferInstance, inferInstance, zeroRep K hK, by simp, le_top,
    inferInstance, zeroSpace_nontrivial K hK (innerIn_injective K hK hΦ), ?_⟩
  exact fun v hv => zeroRep_inv K hK v fun b => hv _ ⟨b, rfl⟩

end Crit.Words
