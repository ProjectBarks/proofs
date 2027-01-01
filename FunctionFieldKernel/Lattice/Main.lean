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

public import FunctionFieldKernel.Lattice.Core
public import FunctionFieldKernel.Inputs.ShortDef

/-!
# Finite stabilizers and finitely many orbits of `Γ` on the trees
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace LatticeAction

open KernelCore KernelCore.Trees Inputs

variable {Z : Setup} {F : Z.Tv → Type} [∀ i, Field (F i)] [∀ i, DVal (F i)]
  [∀ i, _root_.Algebra Z.k (F i)] {Y : Sys Z.k Z.D F}

theorem pair_of (hY : IsSys Z Y) (v : {v // v ∈ Z.S}) (hv : ∀ w ∈ Z.S, w = v.1) :
    Pair v.1 (Z.S : Set (Place Z.k)) (Y.ρ (some v)) (Y.ρ none) where
  aniso := Z.aniso
  mem := v.2
  only := hv
  kx₁ c := by rw [kx, ex_alg, hY.ord_eq]; rfl
  kx₂ c := by rw [kx, ex_alg, hY.ord_eq]; rfl
  q₁ := hY.q_eq (some v)
  q₂ := hY.q_eq none
  tr₁ x := by rw [Y.tr_ρ, hY.trd_eq]
  tr₂ x := by rw [Y.tr_ρ, hY.trd_eq]
  det₁ x := by rw [Y.det_ρ, hY.nrd_eq]
  det₂ x := by rw [Y.det_ρ, hY.nrd_eq]

theorem cases_tv (v : {v // v ∈ Z.S}) (hv : ∀ w ∈ Z.S, w = v.1) (i : Z.Tv) :
    i = none ∨ i = some v := by
  rcases i with _ | w
  · exact Or.inl rfl
  · exact Or.inr (congrArg some (Subtype.ext (hv w.1 w.2)))

theorem finite_stab (hY : IsSys Z Y) (v : {v // v ∈ Z.S}) (hv : ∀ w ∈ Z.S, w = v.1)
    (x : Tr F) : {g : Z.Gamma | Y.mv (gamU Z g) x = x}.Finite := by
  have hf := (pair_of hY v hv).finite_disc Z.isOrder
    (0 + dst (root _) (x (some v))) (0 + dst (root _) (x none))
  refine Set.Finite.of_finite_image (f := fun g : Z.Gamma => (g : Z.G).val) (hf.subset ?_)
    fun g _ h _ e => Subtype.ext (SL1.ext e)
  rintro _ ⟨g, hg, rfl⟩
  have hS : (gamU Z g : Z.D) ∈ Y.OS := (hY.mem_OS _).2 g.2.1
  have h := ((Sys.mv_eq_iff ((hY.nrd_eq _).trans (g : Z.G).norm_eq) hS x).1 hg).2
  exact ⟨g.2.1, Near.to_root (h (some v)), Near.to_root (h none)⟩

theorem exists_finset (hY : IsSys Z Y) (v : {v // v ∈ Z.S}) (hv : ∀ w ∈ Z.S, w = v.1) :
    ∃ R : Finset (Tr F), ∀ x : Tr F, ∃ g : Z.Gamma, Y.mv (gamU Z g) x ∈ R := by
  obtain ⟨C, B, hC⟩ := (pair_of hY v hv).exists_reps Z.isOrder
  have hf : (⋃ r ∈ C, {y : Tr F | tot (Y.mv r (o F)) y ≤ ∑ _i : Z.Tv, B}).Finite :=
    C.finite_toSet.biUnion fun r _ => finite_ball _ _
  refine ⟨hf.toFinset, fun x => ?_⟩
  obtain ⟨r, hr, g, hg, u, hu, d₁, d₂⟩ := hC (x (some v)) (x none)
  let γ : Z.Gamma := ⟨g, hg⟩
  have eu : u = gamU Z γ * r := Units.ext hu
  refine ⟨γ⁻¹, hf.mem_toFinset.2 (Set.mem_biUnion (Finset.mem_coe.2 hr) ?_)⟩
  change ∑ i, dst _ _ ≤ ∑ _i : Z.Tv, B
  refine Finset.sum_le_sum fun i _ => ?_
  have hd : dst (x i) (Y.mv u (o F) i) ≤ B := by
    rw [Sys.mv_apply, o, smul_root]
    rcases cases_tv v hv i with rfl | rfl
    · exact d₂
    · exact d₁
  rw [eu, Sys.mv_mul] at hd
  rw [map_inv, dst_comm, ← Sys.dst_mv Y (gamU Z γ), Sys.mv_mv_inv]
  exact hd

theorem cob : Contract.Cob := by
  intro Z hZ _ F _ _ _ Y hY
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hZ.2.1
  have hm : v ∈ Z.S := by rw [hv]; exact Finset.mem_singleton_self v
  have ho : ∀ w ∈ Z.S, w = v := fun w hw => by rwa [hv, Finset.mem_singleton] at hw
  exact ⟨finite_stab hY ⟨v, hm⟩ ho, exists_finset hY ⟨v, hm⟩ ho⟩

theorem shortOn (hY : IsSys Z Y) (v : {v // v ∈ Z.S}) (hv : ∀ w ∈ Z.S, w = v.1) :
    ShortOn Z Y := by
  have H := pair_of hY v hv
  obtain ⟨B, hB⟩ := H.exists_close Z.isOrder
  refine ⟨B, fun x => ?_⟩
  obtain ⟨u, ν, hS, hν0, hν, hdeg, d₁, d₂⟩ := hB (x (some v)) (x none)
  refine ⟨u, hS, fun i => ?_, fun i => ?_⟩
  · rw [← hν, abs_le]
    rcases cases_tv v hv i with rfl | rfl
    · change _ ≤ ordInf (up ν) ∧ ordInf (up ν) ≤ _
      rw [ordInf_coe hν0]; omega
    · change _ ≤ ordv v.1 (up ν) ∧ ordv v.1 (up ν) ≤ _
      have h1 := ordv_le_pdeg v.1 H.deg_pos hν0
      have h2 := H.int₁ ν hν0
      rw [H.kx₁] at h2; omega
  · rw [Sys.mv_apply, o, smul_root]
    rcases cases_tv v hv i with rfl | rfl
    · exact d₂
    · exact d₁

theorem short : Contract.Short := by
  intro Z hZ _ F _ _ _ Y hY
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hZ.2.1
  have hm : v ∈ Z.S := by rw [hv]; exact Finset.mem_singleton_self v
  exact shortOn hY ⟨v, hm⟩ fun w hw => by rwa [hv, Finset.mem_singleton] at hw

end LatticeAction

end
