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
public import DegreeSixKernel.KernelCore.Approx
public import DegreeSixKernel.KernelCore.MP.Bound
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Every finite-index subgroup of G(Q) supplements Gamma up to a finite set -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.MP

noncomputable section

open DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Ap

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

/-- At an anisotropic place `K_v` has finite index in `G_v`. -/
theorem finiteIndex_Ksub {v : Place} (hv : Anisotropic Z.D v) : (Ksub Z v 0).FiniteIndex := by
  obtain ⟨T, hT⟩ := exists_cover_an hv 0
  refine finiteIndex_of_cover (MonoidHom.id _) (Ksub Z v 0) (T.finite_toSet.image (·⁻¹)) fun g ↦ ?_
  obtain ⟨c, hc, h⟩ := hT g⁻¹
  exact ⟨c⁻¹, ⟨c, hc, rfl⟩, by simpa using inv_mem h⟩

/-- A fixed finite set `T` such that `G(ℚ) = M · T · Γ` for every subgroup `M` of finite
index. The set `T` accounts for the anisotropic places. -/
theorem exists_supp (hO : OrderApi Z) (hI : Isotropic Z) :
    ∃ T : Set Z.G, T.Finite ∧ ∀ M : Subgroup Z.G, M.FiniteIndex → ∀ g : Z.G,
      ∃ m ∈ M, ∃ t ∈ T, (m * t)⁻¹ * g ∈ arith Z.φ Z.maxO.1 ∅ := by
  classical
  have hfin : {v | Anisotropic Z.D v}.Finite := hO.finite_ram.subset fun v hv ↦ ram_of_an' hv
  let A := hfin.toFinset
  have hA : ∀ v, v ∈ A ↔ Anisotropic Z.D v := fun v ↦ Set.Finite.mem_toFinset _
  let H := (sys Z).ΓV A
  let L : Subgroup Z.G := ⨅ v ∈ A, FG Z v 0
  have : L.FiniteIndex := Subgroup.finiteIndex_iInf' _ fun v hv ↦ by
    have := finiteIndex_Ksub ((hA v).1 hv)
    unfold FG; infer_instance
  let L' : Subgroup H := L.subgroupOf H
  refine ⟨Set.range fun q : H ⧸ L' ↦ (q.out : Z.G), Set.finite_range _, fun M _ g ↦ ?_⟩
  let V := (finite_not_Ksub g).toFinset \ A
  have hV : ∀ v, v ∈ V ↔ Z.toLoc v g ∉ Ksub Z v 0 ∧ v ∉ A := fun v ↦ by simp [V]
  obtain ⟨m, hm, hmg⟩ := mem_sub_Z (X := sys Z) (strong hO) M V
    (fun v hv ↦ hI v (mt (hA v).2 ((hV v).1 hv).2)) (fun v ↦ Z.toLoc v g) 0
  have hr : (m : Z.G)⁻¹ * g ∈ H := fun v hv ↦ by
    change Z.toLoc v _ ∈ Ksub Z v 0
    rw [map_mul, map_inv]
    by_cases hvV : v ∈ V
    · simpa [subSys, sys] using inv_mem (hmg v hvV)
    · exact mul_mem (inv_mem (hm v hvV)) (not_not.1 fun h ↦ hvV ((hV v).2 ⟨h, hv⟩))
  let r : H := ⟨_, hr⟩
  let t : H := (QuotientGroup.mk r : H ⧸ L').out
  have ht : t⁻¹ * r ∈ L' := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  refine ⟨m, m.2, t, ⟨_, rfl⟩, (mem_gamma' _).2 (mem_O_iff_dp.2 fun v ↦ mem_Ksub0_toLoc.1 ?_)⟩
  rw [show ((m : Z.G) * t)⁻¹ * g = ((t⁻¹ * r : H) : Z.G) by simp [r, mul_assoc]]
  by_cases hv : v ∈ A
  · have : ((t⁻¹ * r : H) : Z.G) ∈ L := ht
    simp only [L, Subgroup.mem_iInf] at this
    exact this v hv
  · exact (t⁻¹ * r).2 v hv

end

end KernelCore.MP
end
