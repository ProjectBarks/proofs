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
public import DegreeSixKernel.KernelCore.Br.Inj
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Transfer of the duality hypotheses along a map of completions -/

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

open KernelCore.Gr.Abs DegreeSixKernel.Cohomology KernelCore.Br.Cov

theorem firstCountable_of {A ι : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Countable ι] (B : ι → Set A) (h1 : ∀ i, B i ∈ 𝓝 (1 : A))
    (h2 : ∀ U ∈ 𝓝 (1 : A), ∃ i, B i ⊆ U) : FirstCountableTopology A := by
  have : (𝓝 (1 : A)).IsCountablyGenerated :=
    (show (𝓝 (1 : A)).HasBasis (fun _ ↦ True) B from
      ⟨fun U ↦ ⟨fun h ↦ (h2 U h).imp fun _ h ↦ ⟨trivial, h⟩,
        fun ⟨i, _, h⟩ ↦ mem_of_superset (h1 i) h⟩⟩).isCountablyGenerated
  exact ⟨fun a ↦ by rw [← map_mul_left_nhds_one a]; infer_instance⟩

theorem mem_Mk {G A : Type} [Group G] [Group A] [TopologicalSpace A] (d : G →* A)
    {f : A × A → I} (hf : Continuous f) (hc : IsCoc f) :
    cls f hf hc ∈ (restrict (B := Discrete G) d continuous_of_discreteTopology).ker ↔
      ∃ b : G → I, ∀ g h, f (d g, d h) = b g + b h - b (g * h) := by
  rw [AddMonoidHom.mem_ker]
  refine (QuotientAddGroup.eq_zero_iff _).trans ⟨?_, ?_⟩
  · rintro ⟨b, -, hb⟩; exact ⟨b, fun g h ↦ congrFun hb (g, h)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, continuous_of_discreteTopology, funext fun p ↦ hb p.1 p.2⟩

theorem exists_cls {A : Type} [Group A] [TopologicalSpace A] (m : H2 A) :
    ∃ f hf hc, m = cls f hf hc :=
  let ⟨⟨f, hf, hc⟩, e⟩ := QuotientAddGroup.mk_surjective m; ⟨f, hf, hc, e.symm⟩

theorem cycOf_one {Q : Type} [Group Q] (h : ∀ x : Q, x = 1) : CycOf Q 1 :=
  ⟨1, fun j ↦ by simp, fun x ↦ ⟨0, by rw [pow_zero, h x]⟩⟩

namespace Link

variable {G A E A' E' : Type} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group A'] [TopologicalSpace A']
  [IsTopologicalGroup A'] [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  {X : Cov G A E} {Y : Cov G A' E'} {π : A →* A'} (L : Link X Y π)
  (hW : ∀ H : Subgroup A, (H.subgroupOf π.ker).FiniteIndex → π.ker ≤ H)
  (hK : ∀ a, π a ∈ Y.K → ∃ k ∈ X.K, π k = π a)

include hW hK in
theorem inj_transfer (L : Link X Y π) [T2Space A] [T2Space E'] (h : X.Inj) : Y.Inj := fun ψ hc hψ c hcC ↦ by
  obtain ⟨c, hc', rfl⟩ := L.C_le_map hW hK hcC
  exact h (ψ ∘ L.Φ) (hc.comp L.cont) (fun a b ↦ by simp [hψ]) c hc'

theorem _root_.KernelCore.Br.Cov.Fin.transfer {G A E A' E' : Type} [Group G] [Group A]
    [TopologicalSpace A] [Group E] [TopologicalSpace E] [Group A'] [TopologicalSpace A']
    [Group E'] [TopologicalSpace E'] {X : Cov G A E} {Y : Cov G A' E'} (h : X.Fin)
    (e : Y.Γ = X.Γ) : Y.Fin := by
  unfold Cov.Fin at *; rwa [e]

/-- The preimage of `Y.D` in `X.C`. -/
abbrev lay : Subgroup E := Y.D.comap L.Φ ⊓ X.C

theorem lay_normal : L.lay.Normal := ⟨fun x hx e ↦
  ⟨show L.Φ _ ∈ Y.D by
    rw [map_mul, map_mul, map_inv]; exact (inferInstance : Y.D.Normal).conj_mem _ hx.1 _,
    Cov.conj_mem' e hx.2⟩
⟩

theorem isClosed_lay [T2Space A] : IsClosed (L.lay : Set E) :=
  ((Subgroup.isClosed_topologicalClosure _).preimage L.cont).inter X.isClosed_C

theorem comm_le_lay {P : Subgroup A} (hP : P ≤ π.ker) :
    ⁅P.comap X.θ, P.comap X.θ⁆ ⊓ X.C ≤ L.lay := by
  refine le_inf ?_ inf_le_right
  rw [← Subgroup.map_le_iff_le_comap]
  refine (Subgroup.map_mono inf_le_left).trans ?_
  rw [Subgroup.map_commutator]
  have : (P.comap X.θ).map L.Φ ≤ Y.C := by
    rintro _ ⟨e, he, rfl⟩
    rw [MonoidHom.mem_ker, L.θ_eq]; exact hP he
  exact (Subgroup.commutator_mono this this).trans (Subgroup.le_topologicalClosure _)

include hW hK in
theorem C_le_D [T2Space A] [T2Space E'] (h : L.lay = X.C) : Y.C ≤ Y.D := by
  refine (L.C_le_map hW hK).trans ?_
  rintro _ ⟨c, hc, rfl⟩
  rw [← h] at hc; exact hc.1

/-- If every layer over which the extension splits at `P` is everything, the metaplectic
kernel of `Y` vanishes. -/
theorem Mk_eq_zero [T2Space A] [FirstCountableTopology A] (hcen : X.Cen) (hfin : X.Fin)
    (hπ : Continuous π) (hd : ∀ g, π (X.d g) = Y.d g) (s : A' →* A) (hs : Continuous s)
    (hπs : ∀ a, π (s a) = a) (P : Subgroup A) (hP : P ≤ π.ker)
    (hsplit : ∀ N : Subgroup E, N ≤ X.C → N.Normal → IsClosed (N : Set E) →
      (∀ c ∈ X.C, ∀ e, e * c * e⁻¹ * c⁻¹ ∈ N) → ⁅P.comap X.θ, P.comap X.θ⁆ ⊓ X.C ≤ N →
      N = X.C) : ∀ m ∈ Y.Mk, m = 0 := by
  intro m hm
  obtain ⟨f, hf, hc, rfl⟩ := exists_cls m
  obtain ⟨b, hb⟩ := (mem_Mk _ hf hc).1 hm
  have hf' : Continuous fun p : A × A ↦ f (π p.1, π p.2) := hf.comp (hπ.prodMap hπ)
  have hc' : IsCoc fun p : A × A ↦ f (π p.1, π p.2) := fun g h j ↦ by
    simpa only [map_mul] using hc (π g) (π h) (π j)
  obtain ⟨β, γ, hβ, hγ, h⟩ := Cov.exists_eqv_of_coc hfin hf' hc' (b := b)
    fun g h ↦ by simp only [hd]; exact hb g h
  have hγ1 : γ 1 = f (1, 1) := by
    have := h 1 1
    simp [cb, hβ.hom.one] at this
    exact (sub_eq_zero.1 this).symm
  let β' : E → I := fun e ↦ β e + γ (X.θ e) - γ 1
  have hhom : HomOn (P.comap X.θ) β' := fun x hx y hy ↦ by
    have := h x y
    simp only [MonoidHom.mem_ker.1 (hP hx), MonoidHom.mem_ker.1 (hP hy), cb, ← hγ1] at this
    rw [← sub_eq_zero]
    simp only [β', map_mul]
    rw [← sub_eq_zero.2 this]; abel
  have hβ' : ∀ c ∈ X.C, β' c = β c := fun c hc ↦ by simp [β', MonoidHom.mem_ker.1 hc]
  have hN : hβ.hom.ker = X.C := by
    refine hsplit _ (fun _ h ↦ h.1) ⟨fun x hx e ↦ ⟨Cov.conj_mem' e hx.1, ?_⟩⟩
      (hβ.cont.continuousOn.preimage_isClosed_of_isClosed X.isClosed_C
        (isClosed_singleton (x := (0 : I))))
      (fun c hc e ↦ ⟨Cov.D_le_C (X := X) (hcen e c hc),
        Cov.d_zero hβ.hom hβ.cont.continuousOn (hcen e c hc)⟩) ?_
    · rw [Cov.conj_eq hcen hβ.hom hβ.cont.continuousOn e hx.1]; exact hx.2
    · rintro x ⟨hx, hxC⟩
      refine ⟨hxC, ?_⟩
      have : ⁅P.comap X.θ, P.comap X.θ⁆ ≤ hhom.ker := Subgroup.commutator_le.2 fun a ha b hb ↦ by
        rw [commutatorElement_def]
        refine ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), ?_⟩
        rw [hhom _ (mul_mem (mul_mem ha hb) (inv_mem ha)) _ (inv_mem hb),
          hhom _ (mul_mem ha hb) _ (inv_mem ha), hhom _ ha _ hb, hhom.inv ha, hhom.inv hb]
        abel
      rw [← hβ' x hxC]; exact (this hx).2
  obtain ⟨δ, hδ, e⟩ := h.cob hβ fun c hc ↦ (show c ∈ hβ.hom.ker by rw [hN]; exact hc).2

  refine cls_zero_iff.2 ⟨fun a ↦ δ (s a) + γ (s a), (hδ.comp hs).add (hγ.comp hs), ?_⟩
  rintro ⟨x, y⟩
  have := congrFun e (s x, s y)
  simp only [hπs, cb, ← map_mul] at this ⊢
  rw [sub_eq_iff_eq_add.1 this]; abel

end Link

end

end KernelCore.Br
end
