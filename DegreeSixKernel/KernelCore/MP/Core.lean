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
public import DegreeSixKernel.KernelCore.MP.Induct
public import DegreeSixKernel.KernelCore.MP.Supp
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The invariant core of a finite-index subgroup -/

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

theorem finiteIndex_iInf_of {ι κ Γ : Type} [Group Γ] [Finite κ] (L : ι → Subgroup Γ)
    [∀ i, (L i).FiniteIndex] (f : ι → κ) (h : ∀ i j, f i = f j → L i = L j) :
    (⨅ i, L i).FiniteIndex := by
  have e : ⨅ i, L i = ⨅ r : Set.range f, L r.2.choose :=
    le_antisymm (le_iInf fun r ↦ iInf_le _ _) (le_iInf fun i ↦
      iInf_le_of_le ⟨f i, i, rfl⟩ (h _ _ (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, f j = f i))).le)
  rw [e]; exact Subgroup.finiteIndex_iInf fun _ ↦ inferInstance

variable {Z : Setup}

/-- The intersection of all `Dˣ`-conjugates. -/
def core (N : Subgroup Z.G) : Subgroup Z.G := ⨅ d : Z.Dˣ, N.comap (cjX d)

theorem mem_core {N : Subgroup Z.G} {g : Z.G} : g ∈ core N ↔ ∀ d, cjX d g ∈ N :=
  Subgroup.mem_iInf

theorem inv_core (N : Subgroup Z.G) : Inv (core N) := fun e g hg ↦
  mem_core.2 fun d ↦ cjX_mul d e g ▸ mem_core.1 hg _

theorem core_le (N : Subgroup Z.G) : core N ≤ N := fun g hg ↦ by
  simpa using mem_core.1 hg 1

theorem finiteIndex_core [Group.FG Z.Gamma] (hO : OrderApi Z) (hI : Isotropic Z)
    (N : Subgroup Z.G) [N.Normal] [N.FiniteIndex] : (core N).FiniteIndex := by
  obtain ⟨T, hT, hs⟩ := exists_supp hO hI
  have := hT.to_subtype
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 (inferInstance : Group.FG Z.Gamma)
  have := hSf.to_subtype
  let f : Z.Dˣ → (S → Z.G ⧸ N) × (T → Z.G ⧸ N) := fun d ↦
    (fun s ↦ QuotientGroup.mk (cjX d s.1), fun t ↦ QuotientGroup.mk (cjX d t))
  have key : ∀ d e, f d = f e → N.comap (cjX d) = N.comap (cjX e) := fun d e h ↦ by
    ext g
    obtain ⟨m, hm, t, ht, hγ⟩ := hs (N.comap (cjX d) ⊓ N.comap (cjX e)) inferInstance g
    have hle : Subgroup.closure S ≤ MonoidHom.eqLocus
        ((QuotientGroup.mk' N).comp ((cjX d).comp (arith Z.φ Z.maxO.1 ∅).subtype))
        ((QuotientGroup.mk' N).comp ((cjX e).comp (arith Z.φ Z.maxO.1 ∅).subtype)) :=
      (Subgroup.closure_le _).2 fun s hs ↦ congrFun (congrArg Prod.fst h) ⟨s, hs⟩
    rw [hS] at hle
    have h1 : ((cjX d ((m * t)⁻¹ * g) : Z.G) : Z.G ⧸ N) = cjX e ((m * t)⁻¹ * g) :=
      hle (Subgroup.mem_top (⟨_, hγ⟩ : Z.Gamma))
    have h2 : ((cjX d t : Z.G) : Z.G ⧸ N) = cjX e t := congrFun (congrArg Prod.snd h) ⟨t, ht⟩
    have hd : ((cjX d m : Z.G) : Z.G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 hm.1
    have he : ((cjX e m : Z.G) : Z.G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 hm.2
    simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hd, he, h2] at h1
    rw [Subgroup.mem_comap, Subgroup.mem_comap, ← QuotientGroup.eq_one_iff,
      ← QuotientGroup.eq_one_iff, mul_left_cancel h1]
  exact finiteIndex_iInf_of (fun d ↦ N.comap (cjX d)) f key

/-- Margulis–Platonov for finite quotients. -/
theorem mp_of [Group.FG Z.Gamma] (hO : OrderApi Z) (hI : Isotropic Z) (hA : AbelianMP Z) :
    KernelCore.MP Z := fun N _ _ ↦ by
  have := finiteIndex_core hO hI N
  obtain ⟨k, hk0, hk⟩ := opn_of_inv hA _ (inv_core N)
  exact ⟨k, hk0, fun g hg ↦ core_le N (hk g hg)⟩

end

end KernelCore.MP
end
