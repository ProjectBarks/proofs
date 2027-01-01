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
public import DegreeSixKernel.KernelCore.Br.Split
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Assembly of the conclusions for one set of places -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.Br

open Filter Topology

noncomputable section

open KernelCore.Gr.Abs KernelCore.Br.Cov

section

variable {G A E A' E' : Type} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group A'] [TopologicalSpace A']
  [IsTopologicalGroup A'] [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

/-- The trivial cyclic structure. -/
def cyc1 {X : Cov G A E} (h : X.C ≤ X.D) : X.Cyc :=
  ⟨1, one_mem _, 1, one_pos, fun d hd ↦ ⟨0, by simpa using h hd⟩, fun i ↦ by simp⟩

/-- The bound on central quotients, abstractly. -/
def Bound (X : Cov G A E) (Sp : Subgroup E → Prop) : Prop :=
  ∀ N : Subgroup E, N ≤ X.C → N.Normal → IsClosed (N : Set E) →
    (∀ c ∈ X.C, ∀ e, e * c * e⁻¹ * c⁻¹ ∈ N) →
    (∃ c ∈ X.C, c ^ 2 ∈ N ∧ ∀ d ∈ X.C, d ∈ N ∨ c⁻¹ * d ∈ N) ∧ (Sp N → N = X.C)

/-- The conclusions about the kernel. -/
def Concl (Y : Cov G A' E') [TopologicalSpace (Multiplicative Y.Mk)] (R : Prop) : Prop :=
  Finite Y.C ∧ Y.C ≤ Subgroup.center _ ∧
    Nonempty (Y.C ≃ₜ* PontryaginDual (Multiplicative Y.Mk)) ∧ Nat.card Y.C ≤ 2 ∧
    (R → Nat.card Y.C = 1)

theorem concl_of {Y : Cov G A' E'} [T2Space A'] [T2Space E']
    [TopologicalSpace (Multiplicative Y.Mk)]
    [DiscreteTopology (Multiplicative Y.Mk)]
    (Z : Y.Cyc) (hcen : Y.Cen) (hD0 : Y.D = ⊥) (hM : CycOf (Multiplicative Y.Mk) Z.r)
    (hT : Z.r ≤ 2) {R : Prop} (hR : R → Z.r = 1) : Concl Y R := by
  obtain ⟨a1, a2, a3, a4⟩ := concl Z hcen hD0 hM
  exact ⟨a2, a1, a3, a4 ▸ hT, fun h ↦ a4.trans (hR h)⟩

theorem D_eq_bot {X : Cov G A E} [T2Space E] (h : ∀ e, ∀ c ∈ X.C, e * c * e⁻¹ * c⁻¹ = 1) :
    X.D = ⊥ :=
  le_bot_iff.1 (Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a _ b hb ↦
    Subgroup.mem_bot.2 (h a b hb)) (by simpa using isClosed_singleton (x := (1 : E))))

theorem cen_of {X : Cov G A E} (h : ∀ e, ∀ c ∈ X.C, e * c * e⁻¹ * c⁻¹ = 1) : X.Cen :=
  fun e c hc ↦ by rw [h e c hc]; exact one_mem _

variable {X : Cov G A E} {Y : Cov G A' E'} {π : A →* A'} [T2Space A] [T2Space E] [T2Space E']
  [T2Space A'] [FirstCountableTopology A] [TopologicalSpace (Multiplicative Y.Mk)]
  [DiscreteTopology (Multiplicative Y.Mk)] {R : Prop} {Sp : Subgroup E → Prop}

theorem central' (L : Link X Y π)
    (hW : ∀ H : Subgroup A, (H.subgroupOf π.ker).FiniteIndex → π.ker ≤ H)
    (hK : ∀ a, π a ∈ Y.K → ∃ k ∈ X.K, π k = π a)
    (h : ∀ e, ∀ c ∈ X.C, e * c * e⁻¹ * c⁻¹ = 1) :
    ∀ y, ∀ c ∈ Y.C, y * c * y⁻¹ * c⁻¹ = 1 := fun y c hc ↦ by
  obtain ⟨e, rfl⟩ := L.surj_Φ hW hK y
  obtain ⟨c, hc', rfl⟩ := L.C_le_map hW hK hc
  simpa using congrArg L.Φ (h e c hc')

/-- The case of an isomorphism. -/
theorem asm_iso [FirstCountableTopology A'] (L : Link X Y π)
    (hW : ∀ H : Subgroup A, (H.subgroupOf π.ker).FiniteIndex → π.ker ≤ H)
    (hK : ∀ a, π a ∈ Y.K → ∃ k ∈ X.K, π k = π a) (hπ : Function.Injective π)
    (hK' : ∀ a, π a ∈ Y.K → a ∈ X.K) (hKX : ∀ a ∈ X.K, π a ∈ Y.K)
    (hcX : ∀ e, ∀ c ∈ X.C, e * c * e⁻¹ * c⁻¹ = 1) (hfin : X.Fin) (hinj : X.Inj)
    (hB : Bound X Sp) (hR : ¬ R) : Concl Y R := by
  have hcY := central' L hW hK hcX
  obtain ⟨⟨c, hc, hcm, hgen⟩, -⟩ := hB X.D X.D_le_C inferInstance
    (Subgroup.isClosed_topologicalClosure _) fun c hc e ↦ cen_of hcX e c hc
  obtain ⟨Z, hZ⟩ := nonempty_cyc (X := Y) (L.C_le hc) two_pos
    (by rw [← map_pow]; exact L.D_le hcm) fun d hd ↦ by
      obtain ⟨d, hd', rfl⟩ := L.C_le_map hW hK hd
      rcases hgen d hd' with hi | hi
      · exact ⟨0, by simpa using L.D_le hi⟩
      · exact ⟨1, by rw [pow_one, ← map_inv, ← map_mul]; exact L.D_le hi⟩
  have hΓ : Y.Γ = X.Γ := Subgroup.ext fun g ↦ by
    change Y.θ (Y.ι g) ∈ Y.K ↔ X.θ (X.ι g) ∈ X.K
    rw [← L.ι_eq, L.θ_eq]
    exact ⟨hK' _, hKX _⟩
  obtain ⟨μ, hμ, h1, h2⟩ := Z.exists_gen (cen_of hcY) (hfin.transfer hΓ)
    (L.inj_transfer hW hK hinj)
  exact concl_of Z (cen_of hcY) (D_eq_bot hcY) (cycOf_mult hμ h1 h2)
    (Nat.le_of_dvd two_pos hZ) fun h ↦ (hR h).elim

/-- The split case. -/
theorem asm_split (L : Link X Y π)
    (hW : ∀ H : Subgroup A, (H.subgroupOf π.ker).FiniteIndex → π.ker ≤ H)
    (hK : ∀ a, π a ∈ Y.K → ∃ k ∈ X.K, π k = π a)
    (hcX : ∀ e, ∀ c ∈ X.C, e * c * e⁻¹ * c⁻¹ = 1) (hfin : X.Fin)
    (hB : Bound X Sp) (hπ : Continuous π) (hd : ∀ g, π (X.d g) = Y.d g)
    (s : A' →* A) (hs : Continuous s) (hπs : ∀ a, π (s a) = a) (P : Subgroup A)
    (hP : P ≤ π.ker) (hSp : ∀ N, ⁅P.comap X.θ, P.comap X.θ⁆ ⊓ X.C ≤ N → Sp N) :
    Concl Y R := by
  have hcY := central' L hW hK hcX
  have hlay : L.lay = X.C := (hB L.lay inf_le_right L.lay_normal L.isClosed_lay
    fun c hc e ↦ by rw [hcX e c hc]; exact one_mem _).2 (hSp _ (L.comm_le_lay hP))
  have hCD := L.C_le_D hW hK hlay
  have h0 := Link.Mk_eq_zero (cen_of hcX) hfin hπ hd s hs hπs P hP fun N a b c d e ↦
    (hB N a b c d).2 (hSp N e)
  exact concl_of (cyc1 hCD) (cen_of hcY) (D_eq_bot hcY)
    (cycOf_one fun x ↦ Subtype.ext (h0 _ x.toAdd.2)) one_le_two fun _ ↦ rfl

end

end

end KernelCore.Br
end
