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

public import CubicKernel.Base
public import CubicKernel.Moving.Adelic

@[expose] public section

/-! # Congruence neighbourhoods in the completion -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Mv

noncomputable section

open CubicKernel.Defs Filter Topology CubicKernel.Arith

variable {Z : Setup} (X : Completion Z)

/-- The preimage of `K(n)`. -/
def Khat (n : ℕ) : Subgroup X.E :=
  (⨅ v : Place, (Ksub Z v (n.factorization v.prime)).comap (X.comp v)).comap X.θ

variable {X}

theorem mem_Khat {n : ℕ} {e : X.E} :
    e ∈ Khat X n ↔ ∀ v, X.comp v (X.θ e) ∈ Ksub Z v (n.factorization v.prime) := by
  simp [Khat, Subgroup.mem_iInf]

theorem mem_Khat' {n : ℕ} {e : X.E} : e ∈ Khat X n ↔ X.θ e ∈ X.Kn n := by
  simp only [mem_Khat, Completion.Kn, Set.mem_ofPred_eq, Setup.InKn, inK_iff, mem_Ksub]

theorem isOpen_Khat {n : ℕ} (hn : n ≠ 0) : IsOpen (Khat X n : Set X.E) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hB : X.Kn n ∈ 𝓝 (X.θ 1) := by rw [map_one]; exact (X.basisA _).2 ⟨n, hn, subset_rfl⟩
  exact mem_of_superset (X.continuous_θ.continuousAt.preimage_mem_nhds hB) fun _ h ↦ mem_Khat'.2 h

theorem C_le_Khat (n : ℕ) : X.C ≤ Khat X n := fun c hc ↦ mem_Khat.2 fun v ↦ by
  rw [MonoidHom.mem_ker.1 hc, map_one]; exact one_mem _

theorem fact_pow (v : Place) (n : ℕ) : (v.prime ^ n).factorization v.prime = n := by
  simp [Nat.Prime.factorization_pow (prime_prime v)]

theorem mem_C_of_forall (x : X.E)
    (h : ∀ U : Subgroup X.E, IsOpen (U : Set X.E) → x ∈ X.C ⊔ U) : x ∈ X.C := by
  refine MonoidHom.mem_ker.2 (X.ext _ _ fun w ↦ ?_)
  rw [map_one]
  refine lval_inj (sub_eq_zero.1 ((co w).map_eq_zero_iff.1 (funext fun i ↦
    eq_zero_of_forall_vdeep fun n ↦ ?_)))
  have := mem_Khat.1 (sup_le (C_le_Khat _) le_rfl
    (h _ (isOpen_Khat (pow_ne_zero n (prime_prime w).ne_zero)))) w
  rw [fact_pow] at this
  exact this i

theorem exists_gamma_near (hX : X.Api) {c : X.E} (hc : c ∈ X.C) {R : Subgroup X.E}
    (hR : IsOpen (R : Set X.E)) : ∃ t : Z.Gamma, c⁻¹ * X.ι t ∈ R := by
  have hcK : c ∈ X.preK := mem_Khat'.1 (C_le_Khat 1 hc)
  have ho : IsOpen {x : X.E | c⁻¹ * x ∈ R} := hR.preimage (continuous_const.mul continuous_id)
  obtain ⟨_, h1, t, rfl⟩ := mem_closure_iff.1 (hX.dense hcK) _ ho (by simp)
  exact ⟨t, h1⟩

theorem exists_exponent (hX : X.Api) {R : Subgroup X.E} (hR : IsOpen (R : Set X.E)) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ y : Z.Gamma, X.ι ((y : Z.G) ^ m) ∈ R := by
  obtain ⟨T, hT⟩ := exists_finite_cover X.compact hR
  let f : Z.Gamma →* X.E := X.ι.comp (Subgroup.subtype _)
  have := finiteIndex_of_cover f R T fun g ↦ hT _ fun v ↦ by
    change Z.InK v 0 (X.comp v (X.θ (X.ι g)))
    rw [X.θ_ι]; exact inK_iff.2 (toLoc_mem_Ksub0 g)
  let H := (R.comap f).normalCore
  refine ⟨H.index, Subgroup.FiniteIndex.index_ne_zero, fun y ↦ ?_⟩
  have h : X.ι ((y ^ H.index : Z.Gamma) : Z.G) ∈ R :=
    (R.comap f).normalCore_le (H.pow_index_mem y)
  rwa [Subgroup.coe_pow] at h

end

end CubicKernel.Core.Mv
