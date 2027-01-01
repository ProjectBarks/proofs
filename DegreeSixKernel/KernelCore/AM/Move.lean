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
public import DegreeSixKernel.KernelCore.AM.Filt
public import DegreeSixKernel.KernelCore.MP.Supp
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Moving elements by commutators. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.AM

open NumberField IsDedekindDomain WithZero TensorProduct DegreeSixKernel KernelCore KernelCore.MN KernelCore.DT KernelCore.Ord KernelCore.Ap

noncomputable section
open scoped commutatorElement

section Abs
variable {ι Γ : Type} [Group Γ] {G : ι → Type} [∀ v, Group (G v)] {X : Sys ι Γ G}

open KernelCore.MP (subSys)

/-- Global elements in level `k` on `V`. -/
def deepOn (X : Sys ι Γ G) (V : Finset ι) (k : ℕ) : Subgroup Γ := ⨅ v ∈ V, (X.K v k).comap (X.f v)

theorem mem_deepOn {V : Finset ι} {k : ℕ} {x : Γ} :
    x ∈ deepOn X V k ↔ ∀ v ∈ V, X.f v x ∈ X.K v k := by simp [deepOn, Subgroup.mem_iInf]

/-- Continuity of the commutator. -/
theorem exists_cm_close (W : Finset ι) (x y : ∀ v, G v) (n : ℕ) :
    ∃ n', ∀ r s : Γ, X.Close W n' x r → X.Close W n' y s → X.Close W n ⁅x, y⁆ ⁅r, s⁆ := by
  obtain ⟨n₁, h₁⟩ := Sys.exists_conj (X := X) W y⁻¹ n
  obtain ⟨n₂, h₂⟩ := Sys.exists_conj (X := X) W x⁻¹ n₁
  obtain ⟨n₃, h₃⟩ := Sys.exists_conj (X := X) W y n₂
  refine ⟨max n₃ (max n₂ n₁), fun r s hr hs v hv ↦ ?_⟩
  have a1 := h₃ v hv _ (X.anti v (le_max_left _ _) (hr v hv))
  have a2 := h₂ v hv _ (mul_mem (mul_mem a1 (X.anti v (by omega) (hs v hv)))
    (inv_mem (X.anti v (by omega) (hr v hv))))
  have a3 := h₁ v hv _ (mul_mem a2 (inv_mem (X.anti v (by omega) (hs v hv))))
  rw [map_commutatorElement]
  convert a3 using 1
  simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply]
  group

theorem cm_mem_Z {W : Finset ι} {M N : Subgroup Γ} (hN : ∀ a ∈ M, ∀ b ∈ M, ⁅a, b⁆ ∈ N)
    {x y : ∀ v, G v} (hx : x ∈ (subSys X M).Z W) (hy : y ∈ (subSys X M).Z W) :
    ⁅x, y⁆ ∈ (subSys X N).Z W := fun n ↦ by
  obtain ⟨n', h⟩ := exists_cm_close (X := X) W x y n
  obtain ⟨r, hr, hrx⟩ := hx n'
  obtain ⟨s, hs, hsy⟩ := hy n'
  refine ⟨⟨_, hN r r.2 s s.2⟩, fun v hv ↦ ?_, h r s hrx hsy⟩
  change X.f v ⁅(r : Γ), s⁆ ∈ X.K v 0
  rw [map_commutatorElement, commutatorElement_def]
  have hr := hr v hv
  have hs := hs v hv
  exact mul_mem (mul_mem (mul_mem hr hs) (inv_mem hr)) (inv_mem hs)

open Classical in
/-- A subgroup containing the commutators of the elements deep on `V` is dense at perfect
places outside `V`. -/
theorem exists_move_abs (hS : X.Strong) {V : Finset ι} {k : ℕ} {N : Subgroup Γ}
    (hN : ∀ a ∈ deepOn X V k, ∀ b ∈ deepOn X V k, ⁅a, b⁆ ∈ N) (T : Finset ι)
    (hT : ∀ v ∈ T, v ∉ V ∧ commutator (G v) = ⊤) (g : ∀ v, G v) (n : ℕ) :
    ∃ z ∈ N, X.Close T n g z ∧ (∀ v ∈ V, X.f v z ∈ X.K v n) ∧
      ∀ v ∉ V, v ∉ T → X.f v z ∈ X.K v 0 := by
  let W := V ∪ T
  let M := deepOn X V k
  have hM : ∀ v ∈ T, ∀ a : G v, Pi.mulSingle v a ∈ (subSys X M).Z W := fun v hv a n ↦ by
    obtain ⟨r, hr, hr'⟩ := hS W (Pi.mulSingle v a) (max n k)
    have h1 : ∀ w ∈ V, X.f w r ∈ X.K w k := fun w hw ↦ by
      have hne : w ≠ v := fun e ↦ (hT v hv).1 (e ▸ hw)
      simpa [hne] using X.anti w (le_max_right _ _) (hr w (Finset.mem_union_left _ hw))
    exact ⟨⟨r, mem_deepOn.2 h1⟩, hr', hr.mono (le_max_left _ _)⟩
  have hC : ∀ v ∈ T, Pi.mulSingle v (g v) ∈ (subSys X N).Z W := fun v hv ↦ by
    have : commutator (G v) ≤ ((subSys X N).Z W).comap (MonoidHom.mulSingle G v) :=
      Subgroup.commutator_le.2 fun a _ b _ ↦ by
        rw [Subgroup.mem_comap, map_commutatorElement]
        exact cm_mem_Z hN (hM v hv a) (hM v hv b)
    exact this ((hT v hv).2 ▸ Subgroup.mem_top _ : g v ∈ commutator (G v))
  have key : ∀ U : Finset ι, U ⊆ T →
      (fun v ↦ if v ∈ U then g v else 1) ∈ (subSys X N).Z W := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ ↦ one_mem _
    | insert v U hvU ih =>
      intro hU
      convert mul_mem (hC v (hU (Finset.mem_insert_self v U)))
        (ih ((Finset.subset_insert v U).trans hU)) using 1
      funext w
      by_cases hw : w = v
      · subst hw; simp [hvU]
      · simp [hw]
  obtain ⟨z, hz, hzc⟩ := key T subset_rfl n
  refine ⟨z, z.2, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv hvT ↦ hz v (by simp [W, hv, hvT])⟩
  · simpa [hv, subSys] using hzc v (Finset.mem_union_right _ hv)
  · have : v ∉ T := fun h ↦ (hT v h).1 hv
    simpa [this, subSys] using hzc v (Finset.mem_union_left _ hv)

end Abs

variable {Z : Setup}

theorem comm_top' {v : Place} (hv : ¬ Z.An v) : commutator (Z.Gv v) = ⊤ :=
  let ⟨_, _, _, _, h3, ⟨φ⟩⟩ := KernelCore.Loc.exists_elE (Z := Z) (v := v) hv
  KernelCore.Loc.commutator_eq_top_of_equiv φ (KernelCore.Loc.commutator_el)

theorem comm_top {v : Place} (hv : ¬ Z.Ram v) : commutator (Z.Gv v) = ⊤ :=
  comm_top' (mt ram_of_an' hv)

/-- `N` contains the commutators of elements `≡ 1` modulo level `k + 1`. -/
def Kills (S : Md) (k : ℕ) (N : Subgroup Z.G) : Prop :=
  ∀ a b : Z.G, (S.F Z).nr (k + 1) (val a) → (S.F Z).nr (k + 1) (val b) → ⁅a, b⁆ ∈ N

theorem nr_iff_FG (S : Md) {k : ℕ} {g : Z.G} :
    (S.F Z).nr k (val g) ↔ ∀ v ∈ S.V, g ∈ FG Z v k := forall₂_congr fun _ _ ↦ mem_FG.symm

/-- Moving by an element of `N`. -/
theorem Kills.move (hO : OrderApi Z) {S : Md} {k : ℕ} {N : Subgroup Z.G} (hN : Kills S k N)
    (hV : ∀ v, Z.Ram v → v ∈ S.V) (T : Finset Place) (hT : ∀ v ∈ T, v ∉ S.V)
    (g : ∀ v, Z.Gv v) (n : ℕ) :
    ∃ z ∈ N, (∀ v ∈ T, (g v)⁻¹ * Z.toLoc v z ∈ Ksub Z v n) ∧ (S.F Z).nr n (val z) ∧
      ∀ v ∉ S.V, v ∉ T → At v (val z) := by
  obtain ⟨z, hz, h1, h2, h3⟩ := exists_move_abs (X := sys Z) (V := S.V) (k := k + 1) (N := N)
    (strong hO) (fun a ha b hb ↦ hN a b ((nr_iff_FG S).2 (mem_deepOn.1 ha))
      ((nr_iff_FG S).2 (mem_deepOn.1 hb))) T (fun v hv ↦ ⟨hT v hv, comm_top (mt (hV v) (hT v hv))⟩)
    g n
  exact ⟨z, hz, h1, (nr_iff_FG S).2 h2, fun v hv hvT ↦ mem_Ksub0_toLoc.1 (h3 v hv hvT)⟩

end
end KernelCore.AM
end
