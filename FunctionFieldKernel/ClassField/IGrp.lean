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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Cmp

/-! Elements of the norm group of ideles and comparison of norm groups. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

section
variable {F K L E : Type} [Field F] [Field K] [Field L] [Field E] [Algebra F K] [Algebra F L]
  [Algebra F E] [Algebra K L] [Algebra K E] [IsScalarTower F K L] [IsScalarTower F K E]
  [FiniteDimensional K L] [FiniteDimensional K E]
attribute [local instance] algC

variable {J : Type} [CommGroup J] (I : Idl F K J)

variable (L) in
/-- Ideles that differ from a principal idele by local norms. -/
def Idl.grp' : Subgroup J where
  carrier := {x | ∃ a : Kˣ, ∀ v, I.ev v x / toC v a ∈ lnrm L v}
  one_mem' := ⟨1, fun v => by simp⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, fun v => by rw [map_mul, map_mul, mul_div_mul_comm]; exact mul_mem (ha v) (hb v)⟩
  inv_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨a⁻¹, fun v => by rw [map_inv, map_inv, inv_div_inv, ← inv_div]; exact inv_mem (ha v)⟩

theorem Idl.exists_of_grp {x : J} (hx : x ∈ I.grp L) :
    ∃ a : Kˣ, ∀ v, I.ev v x / toC v a ∈ lnrm L v := by
  refine (Subgroup.closure_le (I.grp' L)).2 ?_ hx
  rintro x (⟨a, ha⟩ | hx)
  · exact ⟨a, fun v => by rw [ha, div_self']; exact one_mem _⟩
  · exact ⟨1, fun v => by rw [map_one, div_one]; exact hx v⟩

theorem mem_lnrm_of_approx [Algebra.IsSeparable K L] {v : Pl F K} {x : v.Completionˣ}
    (h : ∀ e : ℕ, ∃ y : Lˣ, x / toC v (nrm K L y) ∈ cC v e) : x ∈ lnrm L v := by
  obtain ⟨e, he⟩ := exists_cC_le_lnrm L v
  obtain ⟨y, hy⟩ := h e
  simpa using mul_mem (he hy) (nrm_mem_lnrm v y)

open scoped TensorProduct in
theorem pow_mem_lnrm (v : Pl F K) (x : v.Completionˣ) : x ^ Module.finrank K L ∈ lnrm L v :=
  mem_lnrm.2 ⟨algebraMap v.Completion (v.Completion ⊗[K] L) x, by
    rw [Algebra.norm_algebraMap, Module.finrank_baseChange]; rfl⟩

variable [FF F K] [FF F L] [FF F E] [Finite F] [IsGalois K L] [Algebra.IsSeparable K E]

/-- One global element whose norm approximates `a` at every place of `T`. -/
theorem exists_nrm_approx [IsCyclic Gal(L/K)] (T : Finset (Pl F K)) (e : ℕ) (a : Kˣ)
    (h : ∀ v ∈ T, toC v a ∈ lnrm L v) : ∃ y : Lˣ, a / nrm K L y ∈ cong T e := by
  choose! y hy using fun v hv => exists_nrm_near (h v hv) e
  obtain ⟨x, hx⟩ := exists_approx (up L T) (max e 1 * Module.finrank K L) fun w => y (dn K w)
  refine ⟨x, cong_of_forall fun v hv => ?_⟩
  have h1 : nrm K L (x / y v) ∈ cong {v} e := nrm_mem_cong fun w hw => by
    have e : dn K w = v := Finset.mem_singleton.1 (mem_up.1 hw)
    have := hx w (mem_up.2 (e ▸ hv))
    simp only [e] at this
    exact this w (Finset.mem_singleton_self w)
  have h2 := hy v hv
  rw [← map_div, toC_mem_cC] at h2
  have := div_mem h2 h1
  rwa [map_div, div_div_div_cancel_right] at this

/-- Modify `a` by a norm so that it is trivial outside `v`. -/
theorem exists_triv [IsCyclic Gal(L/K)] (D : Pl F K → ℕ) (v : Pl F K) (a : Kˣ)
    (h : ∀ w, w ≠ v → toC w a ∈ lnrm L w) :
    ∃ y : Lˣ, ∀ w, w ≠ v → Triv L D w (a / nrm K L y) := by
  classical
  obtain ⟨y, hy⟩ := exists_nrm_approx ((rams K L).erase v) ((rams K L (F := F)).sup D) a
    fun w hw => h w (Finset.ne_of_mem_erase hw)
  refine ⟨y, fun w hw => ⟨fun hr => ?_, fun _ => ?_⟩⟩
  · exact cong_anti subset_rfl (Finset.le_sup hr) (cong_single hy (Finset.mem_erase.2 ⟨hw, hr⟩))
  · rw [ord_divU]
    have := fv_dvd_lnrm (h w hw)
    rw [ord_toC] at this
    exact dvd_sub this (fv_dvd_nrm w y)

/-- An element that is a local norm outside an unramified place `v` is one at `v`. -/
theorem dvd_of_lnrm [IsCyclic Gal(L/K)] (hl : (Module.finrank K L).Prime) {v : Pl F K}
    (hv : v ∉ rams K L) (a : Kˣ) (h : ∀ w, w ≠ v → toC w a ∈ lnrm L w) :
    (fv L v : ℤ) ∣ v.ord a := by
  obtain ⟨D, hD⟩ := onePlace (F := F) hl
  obtain ⟨y, hy⟩ := exists_triv D v a h
  have := hD _ v hv hy
  rwa [ord_divU, dvd_sub_left (fv_dvd_nrm v y)] at this

/-- If an idele supported at `v` lies in the norm group, it differs there from a global
element that is a local norm elsewhere. -/
theorem Idl.exists_of_single {v : Pl F K} {x : J} (hx : ∀ w, w ≠ v → I.ev w x = 1)
    (h : x ∈ I.grp L) :
    ∃ a : Kˣ, I.ev v x / toC v a ∈ lnrm L v ∧ ∀ w, w ≠ v → toC w a ∈ lnrm L w := by
  obtain ⟨a, ha⟩ := I.exists_of_grp h
  exact ⟨a, ha v, fun w hw => by simpa [hx w hw] using ha w⟩

/-- Comparison of norm groups. -/
theorem exists_algHom_of_grp [IsCyclic Gal(L/K)] (hl : (Module.finrank K L).Prime)
    (h : I.grp E ≤ I.grp L) : Nonempty (L →ₐ[K] E) := by
  refine exists_algHom_of_split (rams K L (F := F)).finite_toSet fun u hu he hf => ?_
  obtain ⟨ρ, -⟩ := exists_emb rfl he hf
  obtain ⟨π, hπ⟩ := exists_ord_C (dn K u) 1
  obtain ⟨x, hx, hx'⟩ := I.exists_single (dn K u) (toC _ π)
  have hE : x ∈ I.grp E := Subgroup.subset_closure (Or.inr fun w => by
    by_cases hw : w = dn K u
    · subst hw; rw [lnrm_eq_top ρ]; trivial
    · rw [hx' w hw]; exact one_mem _)
  obtain ⟨a, ha, ha'⟩ := I.exists_of_single hx' (h hE)
  have h1 := fv_dvd_lnrm ha
  rw [hx, ← map_div, ord_toC, ord_divU, hπ, dvd_sub_left (dvd_of_lnrm hl hu a ha')] at h1
  have h2 : fv L (dn K u) = 1 := by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1
  have hw : dn K (abv L (dn K u)) = dn K u := dn_abv _
  have h3 := (split_dn_iff (K := K) (abv L (dn K u))).2 ⟨ram_eq_one (by rw [hw]; exact hu), h2⟩
  rwa [hw] at h3

end

end

end ClassField
