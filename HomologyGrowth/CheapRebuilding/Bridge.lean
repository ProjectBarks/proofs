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

public import HomologyGrowth.CheapRebuilding.Bar
public import HomologyGrowth.Defs

@[expose] public section

/-!
# Comparison with group homology
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
open CategoryTheory
variable {B : Type} {R : Type} [CommRing R] {Q : Type} [AddCommGroup Q] [Module R Q]

/-- A detector induces an injection on the homology of a chain complex of modules. -/
theorem Det.embed (K : ChainComplex (ModuleCat.{0} R) ℕ) (j : ℕ) {deg : B → ℕ} {d : Mp B B} {r : ℕ}
    {φ : RC R B →ₗ[R] Q} (hφ : Det R deg d r φ) (ι : K.X j →ₗ[R] RC R B)
    (ι' : K.X (j + 1) →ₗ[R] RC R B)
    (hinj : Function.Injective ι)
    (hs : ∀ x, RS (fun b => deg b = r) (ι x))
    (hs' : ∀ x, RS (fun b => deg b = r + 1) (ι' x))
    (hd' : ∀ x, extR R d (ι' x) = ι ((K.d (j + 1) j).hom x))
    (hsurj : ∀ c, RS (fun b => deg b = r + 1) c → ∃ x, ι' x = c)
    (hcyc : ∀ z : K.cycles j, extR R d (ι ((K.iCycles j).hom z)) = 0) :
    ∃ ψ : K.homology j →ₗ[R] Q, Function.Injective ψ := by
  let k : K.X j ⟶ ModuleCat.of.{0} R Q := ModuleCat.ofHom (φ ∘ₗ ι)
  have hk : K.d (j + 1) j ≫ k = 0 := by
    ext x
    change φ (ι ((K.d (j + 1) j).hom x)) = 0
    rw [← hd']; exact hφ.bd _ (hs' x)
  let ψ : K.homology j ⟶ ModuleCat.of.{0} R Q :=
    K.homologyι j ≫ K.descOpcycles k (j + 1) (ChainComplex.prev ℕ j) hk
  have hψ : ∀ z : K.cycles j, ψ.hom ((K.homologyπ j).hom z) = φ (ι ((K.iCycles j).hom z)) := by
    intro z
    have : K.homologyπ j ≫ ψ = K.iCycles j ≫ k := by
      simp only [ψ, HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles]
    exact congrArg (fun f => f.hom z) this
  refine ⟨ψ.hom, (injective_iff_map_eq_zero _).2 fun y hy => ?_⟩
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ j)).1 inferInstance y
  change ψ.hom ((K.homologyπ j).hom z) = 0 at hy
  rw [hψ] at hy
  obtain ⟨c, hc, e⟩ := hφ.det _ (hs _) (hcyc z) hy
  obtain ⟨x, rfl⟩ := hsurj c hc
  rw [hd'] at e
  have hz : z = (K.toCycles (j + 1) j).hom x := by
    apply (ModuleCat.mono_iff_injective (K.iCycles j)).1 inferInstance
    have h1 : (K.iCycles j).hom ((K.toCycles (j + 1) j).hom x) = (K.d (j + 1) j).hom x :=
      congrArg (fun f => f.hom x) (K.toCycles_i (j + 1) j)
    change (K.iCycles j).hom z = (K.iCycles j).hom _
    rw [h1]
    exact hinj e.symm
  change (K.homologyπ j).hom z = 0
  rw [hz]
  exact congrArg (fun f => f.hom x) (K.toCycles_comp_homologyπ (j + 1) j)

section grp
variable (G S : Type) [Group G] [CommRing S]

abbrev inh : ChainComplex (ModuleCat.{0} S) ℕ :=
  groupHomology.inhomogeneousChains (Rep.trivial S G S)

/-- Inclusion of one degree of the inhomogeneous chains. -/
def ιb (j : ℕ) : ((Fin j → G) →₀ S) →ₗ[S] RC S (BarI G) :=
  Finsupp.linearCombination S fun g => single (⟨j, g⟩ : BarI G) 1

/-- Projection to one degree. -/
def πb (j : ℕ) : RC S (BarI G) →ₗ[S] ((Fin j → G) →₀ S) :=
  Finsupp.linearCombination S fun x => if h : x.1 = j then single (h ▸ x.2) 1 else 0

variable {G S}

@[simp] theorem ιb_single (j : ℕ) (g : Fin j → G) (a : S) :
    ιb G S j (single g a) = single (⟨j, g⟩ : BarI G) a := by simp [ιb]

theorem πb_ιb (j : ℕ) (x : (Fin j → G) →₀ S) : πb G S j (ιb G S j x) = x := by
  have : πb G S j ∘ₗ ιb G S j = LinearMap.id := rm_ext fun g => by simp [πb]
  exact LinearMap.congr_fun this x

theorem ιb_inj (j : ℕ) : Function.Injective (ιb G S j) :=
  Function.LeftInverse.injective (πb_ιb j)

theorem rs_ιb (j : ℕ) (x : (Fin j → G) →₀ S) : RS (fun b => barDeg b = j + 1) (ιb G S j x) :=
  RS.map (p := fun _ => True) (fun _ _ => trivial) _ fun g _ => by
    rw [ιb_single]; exact RS.sgl (p := fun b => barDeg b = j + 1) rfl _

theorem ιb_surj (j : ℕ) (c : RC S (BarI G)) (hc : RS (fun b => barDeg b = j + 1) c) :
    ∃ x, ιb G S j x = c := by
  refine ⟨πb G S j c, ?_⟩
  refine hc.congr (ιb G S j ∘ₗ πb G S j) LinearMap.id ?_
  rintro ⟨n, g⟩ (h : n + 1 = j + 1)
  obtain rfl : n = j := by omega
  simp [πb]

/-- The inhomogeneous differential with trivial coefficients. -/
def inhD (j : ℕ) : ((Fin (j + 1) → G) →₀ S) →ₗ[S] ((Fin j → G) →₀ S) :=
  (groupHomology.inhomogeneousChains.d (Rep.trivial S G S) j).hom

theorem inh_d (j : ℕ) : (inh G S).d (j + 1) j = ModuleCat.ofHom (inhD j) :=
  groupHomology.inhomogeneousChains.d_def _ j

theorem ιb_d (j : ℕ) (x : (Fin (j + 1) → G) →₀ S) :
    extR S barD (ιb G S (j + 1) x) = ιb G S j (inhD j x) := by
  have : extR S barD ∘ₗ ιb G S (j + 1) = ιb G S j ∘ₗ inhD j := rm_ext fun g => by
    have e : inhD (S := S) j (single g 1) = single (fun i => g i.succ) 1 +
        ∑ i : Fin (j + 1), (-1 : S) ^ ((i : ℕ) + 1) • single (Fin.contractNth i (· * ·) g) 1 :=
      groupHomology.inhomogeneousChains.d_single (A := Rep.trivial S G S) j g (1 : S)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e, ιb_single, extR_single, one_smul,
      barD_succ, barD1]
    simp only [map_add, map_sum, ιb_single, cst_single, Int.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_smul, ιb_single, cst_single, Int.cast_one, ← Int.cast_smul_eq_zsmul S]
    simp
  exact LinearMap.congr_fun this x

/-- A detector on the bar complex embeds group homology. -/
theorem embed_hom {Q : Type} [AddCommGroup Q] [Module S Q] (j : ℕ) {φ : RC S (BarI G) →ₗ[S] Q} (hφ : Det S barDeg barD (j + 1) φ) :
    ∃ ψ : HomologyGrowth.Hom G S j →ₗ[S] Q, Function.Injective ψ := by
  refine hφ.embed (inh G S) j (ιb G S j) (ιb G S (j + 1)) (ιb_inj j) (rs_ιb j) (rs_ιb (j + 1))
    (fun x => by rw [inh_d]; exact ιb_d j x) (ιb_surj (j + 1)) fun z => ?_
  rcases j with _ | j
  · have := (rs_ιb (G := G) (S := S) 0 (((inh G S).iCycles 0).hom z)).transfer barD 0
      (by rintro ⟨n, g⟩ (h : n + 1 = 0 + 1); obtain rfl : n = 0 := by omega
          simp)
    rwa [extR_zero] at this
  · have h0 : ((inh G S).d (j + 1) j).hom (((inh G S).iCycles (j + 1)).hom z) = 0 :=
      congrArg (fun f => f.hom z) ((inh G S).iCycles_d (j + 1) j)
    rw [inh_d] at h0
    refine (ιb_d j _).trans ?_
    rw [show inhD j _ = 0 from h0, map_zero]

end grp

end
end CheapRebuilding
