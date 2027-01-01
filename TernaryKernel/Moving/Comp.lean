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

public import TernaryKernel.Moving.Adelic

/-! # Congruence neighbourhoods in the completion -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Mv

noncomputable section

open TernaryKernel Filter Topology CoreLib OrbitLib
open Classical

variable {Z : Setup} (X : Completion Z)

/-- The preimage of `K(n)`. -/
def Khat (n : ℕ) : Subgroup X.E :=
  (⨅ v : Place, (Ksub v Z (n.factorization v.prime)).comap (X.comp v)).comap X.θ

variable {X}

theorem mem_Khat {n : ℕ} {e : X.E} :
    e ∈ Khat X n ↔ ∀ v, X.comp v (X.θ e) ∈ Ksub v Z (n.factorization v.prime) := by
  simp [Khat, Subgroup.mem_iInf]

theorem mem_Khat' {n : ℕ} {e : X.E} : e ∈ Khat X n ↔ X.θ e ∈ X.Kn n := mem_Khat

theorem isOpen_Khat {n : ℕ} (hn : n ≠ 0) : IsOpen (Khat X n : Set X.E) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hB : X.Kn n ∈ 𝓝 (X.θ 1) := by rw [map_one]; exact (X.basisA _).2 ⟨n, hn, subset_rfl⟩
  exact mem_of_superset (X.continuous_θ.continuousAt.preimage_mem_nhds hB) fun _ h ↦ mem_Khat'.2 h

theorem C_le_Khat (n : ℕ) : X.C ≤ Khat X n := fun c hc ↦ mem_Khat.2 fun v ↦ by
  rw [MonoidHom.mem_ker.1 hc, map_one]; exact one_mem _

theorem fact_pow (v : Place) (n : ℕ) : (v.prime ^ n).factorization v.prime = n := by
  simp [Nat.Prime.factorization_pow (prime_prime v)]

/-- A level of depth at least `n` on `T`. -/
theorem exists_level (T : Finset Place) (n : ℕ) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ v ∈ T, n ≤ m.factorization v.prime := by
  refine ⟨∏ v ∈ T, v.prime ^ n, Finset.prod_ne_zero_iff.2 fun v _ ↦
    pow_ne_zero _ (prime_prime v).ne_zero, fun v hv ↦ ?_⟩
  exact ((prime_prime v).pow_dvd_iff_le_factorization (Finset.prod_ne_zero_iff.2 fun v _ ↦
    pow_ne_zero _ (prime_prime v).ne_zero)).1
    (Finset.dvd_prod_of_mem (fun v : Place ↦ v.prime ^ n) hv)

theorem mem_C_of_forall (x : X.E)
    (h : ∀ U : Subgroup X.E, IsOpen (U : Set X.E) → x ∈ X.C ⊔ U) : x ∈ X.C := by
  refine MonoidHom.mem_ker.2 (X.ext _ _ fun w ↦ ?_)
  rw [map_one]
  have hd : ∀ n : ℕ, LDp n (mat (X.comp w (X.θ x)) - 1) := fun n ↦ by
    have := mem_Khat.1 (sup_le (C_le_Khat _) le_rfl
      (h _ (isOpen_Khat (pow_ne_zero n (prime_prime w).ne_zero)))) w
    rwa [fact_pow] at this
  refine mat_inj (sub_eq_zero.1 (Matrix.ext fun i j ↦ QuadraticAlgebra.ext ?_ ?_))
  · exact eq_zero_of_forall_vdeep fun n ↦ (hd n i j).1
  · exact eq_zero_of_forall_vdeep fun n ↦ (hd n i j).2

/-- Near `c` in `Γ`, with prescribed deep local components. -/
theorem exists_gamma_approx (hX : X.Api) {c : X.E} (hc : c ∈ X.C) {R : Subgroup X.E}
    (hR : IsOpen (R : Set X.E)) : ∃ m₀ : ℕ, m₀ ≠ 0 ∧ ∀ (T : Finset Place) (g : ∀ v, Z.Gv v),
      (∀ v ∈ T, g v ∈ Ksub v Z (m₀.factorization v.prime)) → ∀ n : ℕ, ∃ t : Z.Gamma,
        c⁻¹ * X.ofG t ∈ R ∧ ∀ v ∈ T, (g v)⁻¹ * Z.toLoc v t ∈ Ksub v Z n := by
  obtain ⟨m₀, hm₀, hsub⟩ := (X.basisA _).1 ((X.isOpenMap_θ _ hR).mem_nhds ⟨1, one_mem R, map_one _⟩)
  refine ⟨m₀, hm₀, fun T g hg n => ?_⟩
  obtain ⟨m, hm, hlev⟩ := exists_level T n
  obtain ⟨y, hy⟩ := (X.range fun v => if v ∈ T then g v else 1).2 (T.finite_toSet.subset
    fun v hv => by
      by_contra h
      have h' : v ∉ T := h
      exact hv (by simp only [h', ite_false]; exact inK_one v 0))
  have hy' : ∀ v, X.comp v y ∈ Ksub v Z (m₀.factorization v.prime) := fun v => by
    rw [hy]; split_ifs with hv; exacts [hg v hv, one_mem _]
  obtain ⟨h, hh, rfl⟩ := hsub hy'
  have hc1 : X.θ c = 1 := hc
  have hpre : c * h ∈ X.preK := by
    intro v; rw [map_mul, hc1, one_mul]
    rw [Setup.InKn, Nat.factorization_one]; exact Ksub_anti (Nat.zero_le _) (hy' v)
  have hopen : IsOpen {e : X.E | c⁻¹ * e ∈ R ∧ h⁻¹ * (c⁻¹ * e) ∈ Khat X m} :=
    (hR.preimage (continuous_const_mul c⁻¹)).inter
      ((isOpen_Khat hm).preimage (by fun_prop : Continuous fun e : X.E => h⁻¹ * (c⁻¹ * e)))
  obtain ⟨_, ⟨h1, h2⟩, t, rfl⟩ := mem_closure_iff.1 (hX.dense hpre) _ hopen
    ⟨by simpa using hh, by simp⟩
  refine ⟨t, h1, fun v hv => ?_⟩
  have := mem_Khat.1 h2 v
  simp only [map_mul, map_inv, hc1, inv_one, one_mul] at this
  rw [hy, ite_eq_left hv, X.θ_ι] at this
  exact Ksub_anti (hlev v hv) this

end

end TorusLib.Mv
