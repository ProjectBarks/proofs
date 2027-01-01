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
public import CubicKernel.Approx.Approx

@[expose] public section

/-! # Every finite-index subgroup of G(Q) supplements Gamma -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.MPf

noncomputable section

open CubicKernel.Defs CubicKernel.Arith

section Abs

variable {ι Γ : Type} [Group Γ] {G : ι → Type} [∀ v, Group (G v)] (X : Sys ι Γ G)

/-- The system restricted to a subgroup. -/
def subSys (M : Subgroup Γ) : Sys ι M G where
  f v := (X.f v).comp M.subtype
  K := X.K
  anti := X.anti
  conj := X.conj
  ae x := X.ae x

variable {X}

/-- The closure of a finite-index subgroup has finite index. -/
theorem finiteIndex_sub (hS : X.Strong) (M : Subgroup Γ) [M.FiniteIndex] (V : Finset ι) :
    ((subSys X M).Z V).FiniteIndex := by
  classical
  let H := X.ΓV V
  let M' : Subgroup H := M.subgroupOf H
  let dg : Γ → ∀ v, G v := fun r v ↦ X.f v r
  refine finiteIndex_of_cover (MonoidHom.id _) ((subSys X M).Z V)
    (Set.finite_range fun q : H ⧸ M' ↦ (dg q.out)⁻¹) fun y ↦ ?_
  let x := y⁻¹
  choose r hr hrx using hS V x
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber fun n ↦ (QuotientGroup.mk ⟨r n, hrx n⟩ : H ⧸ M')
  have hinf : {n | (QuotientGroup.mk ⟨r n, hrx n⟩ : H ⧸ M') = q}.Infinite :=
    Set.infinite_coe_iff.1 hq
  refine ⟨(dg q.out)⁻¹, ⟨q, rfl⟩, ?_⟩
  rw [← Subgroup.inv_mem_iff]
  intro n
  obtain ⟨m, hm, hnm⟩ := hinf.exists_gt n
  have hmem : (q.out)⁻¹ * ⟨r m, hrx m⟩ ∈ M' := QuotientGroup.eq.1 (q.out_eq'.trans (Eq.symm hm))
  refine ⟨⟨_, Subgroup.mem_subgroupOf.1 hmem⟩, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact (X.ΓV V).mul_mem (inv_mem q.out.2) (hrx m) v hv
  · have := X.anti v hnm.le (hr m v hv)
    change (((y v * ((X.f v q.out)⁻¹)⁻¹)⁻¹)⁻¹) * X.f v ((q.out : Γ)⁻¹ * r m) ∈ X.K v n
    simp only [x, Pi.inv_apply, inv_inv] at this
    convert this using 1
    simp [mul_assoc]

/-- Factors without proper finite-index subgroups lie in the closure. -/
theorem mem_sub_Z [DecidableEq ι] (hS : X.Strong) (M : Subgroup Γ) [M.FiniteIndex]
    (V : Finset ι) (hB : ∀ v ∈ V, ∀ H : Subgroup (G v), H.FiniteIndex → H = ⊤)
    (x : ∀ v, G v) : x ∈ (subSys X M).Z V := by
  have := finiteIndex_sub hS M V
  have key : ∀ W : Finset ι, W ⊆ V → (fun v ↦ if v ∈ W then x v else 1) ∈ (subSys X M).Z V := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact fun _ ↦ one_mem _
    | insert v W hvW ih =>
      intro hW
      have hv : Pi.mulSingle v (x v) ∈ (subSys X M).Z V := by
        have := hB v (hW (Finset.mem_insert_self v W))
          (((subSys X M).Z V).comap (MonoidHom.mulSingle G v)) inferInstance
        have hm : x v ∈ ((subSys X M).Z V).comap (MonoidHom.mulSingle G v) :=
          this ▸ Subgroup.mem_top _
        exact hm
      convert mul_mem hv (ih ((Finset.subset_insert v W).trans hW)) using 1
      funext w
      by_cases hw : w = v
      · subst hw; simp [hvW]
      · simp [hw]
  intro n
  obtain ⟨r, hr, h⟩ := key V subset_rfl n
  exact ⟨r, hr, fun v hv ↦ by simpa [hv] using h v hv⟩

end Abs

variable {Z : Setup}

theorem at_of_ram {v : Place} (hv : Z.Ram v) (g : Z.G) : At v (val g) :=
  dp_of_inR hv (by rw [InR, nrdB_loc, nrdQ_val]; simpa using vdeep_one (v := v))

/-- `G(ℚ) = M · Γ` for every subgroup `M` of finite index. -/
theorem exists_supp (M : Subgroup Z.G) [M.FiniteIndex] (g : Z.G) :
    ∃ m ∈ M, m⁻¹ * g ∈ arith Z.φ Z.maxO.1 ∅ := by
  classical
  let V := (finite_not_Ksub g).toFinset
  have hV : ∀ v, v ∈ V ↔ Z.toLoc v g ∉ Ksub Z v 0 := fun v ↦ Set.Finite.mem_toFinset _
  obtain ⟨m, hm, hmg⟩ := mem_sub_Z (X := sys Z) strong M V
    (fun v hv ↦ eq_top_of_not_ram fun h ↦ (hV v).1 hv (mem_Ksub0_toLoc.2 (at_of_ram h g)))
    (fun v ↦ Z.toLoc v g) 0
  refine ⟨m, m.2, (mem_gamma' _).2 (mem_O_iff_dp.2 fun v ↦ mem_Ksub0_toLoc.1 ?_)⟩
  rw [map_mul, map_inv]
  by_cases hv : v ∈ V
  · simpa [subSys, sys] using inv_mem (hmg v hv)
  · exact mul_mem (inv_mem (hm v hv)) (not_not.1 (mt (hV v).2 hv))

end

end CubicKernel.Core.MPf
