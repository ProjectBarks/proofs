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
public import DegreeSixKernel.LayerExclusion.NL.Factors
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The kernel of the layer and its centralizer

`N₂` is the intersection of all conjugates of the base kernel. An element centralizes `C / N₂` exactly when it acts trivially on every factor. We prove the case of Prasad-Rapinchuk, Lemma 2.3 (arXiv:1503.03713) that Section 12 uses: a normal subgroup of `A` inside the stabilizer, with no proper subgroup of finite index, is covered by the centralizer of `C / N₂`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.NL

open MulAut

variable {E A Φ : Type} [Group E] [Group A] [Group Φ] {θ : E →* A}

/-- `g` acts trivially on the factor `f`. -/
def trivialSub (f : θ.ker →* Φ) : Subgroup E where
  carrier := {g | Carries g f f 1}
  one_mem' := Carries.one f
  mul_mem' := fun {g h} hg hh => by
    have := Carries.mul hg hh
    rwa [mul_one] at this
  inv_mem' := fun {g} hg => by
    have := Carries.inv hg
    rwa [inv_one] at this

/-- The automorphism induced by an element of the normalizer of a factor. -/
noncomputable def stabAut [IsSimpleGroup Φ] {f : θ.ker →* Φ} {hf : Function.Surjective f}
    (g : stabSub f hf) : MulAut Φ := Exists.choose (g.2 : ∃ α, Carries (g : E) f f α)

theorem carries_stabAut [IsSimpleGroup Φ] {f : θ.ker →* Φ} {hf : Function.Surjective f}
    (g : stabSub f hf) : Carries (g : E) f f (stabAut g) :=
  Exists.choose_spec (g.2 : ∃ α, Carries (g : E) f f α)

/-- The action of the normalizer of a factor on that factor. -/
noncomputable def stabAct [IsSimpleGroup Φ] (f : θ.ker →* Φ) (hf : Function.Surjective f) :
    stabSub f hf →* MulAut Φ where
  toFun := stabAut
  map_one' := (carries_stabAut _).unique hf (Carries.one f)
  map_mul' g h := (carries_stabAut _).unique hf ((carries_stabAut g).mul (carries_stabAut h))

/-- `g` centralizes `C` modulo `N`. -/
def CentralizesMod (θ : E →* A) (N : Subgroup E) (g : E) : Prop :=
  ∀ c ∈ θ.ker, g * c * g⁻¹ * c⁻¹ ∈ N

namespace Socle

variable [IsSimpleGroup Φ] (L : Socle θ Φ)

/-- `N₂`, the intersection of the kernels of all factors, as a subgroup of `E`. -/
noncomputable def core : Subgroup E := (⨅ i : L.Idx, (L.fac i).ker).map θ.ker.subtype

theorem core_le : L.core ≤ θ.ker := Subgroup.map_subtype_le _

theorem coe_mem_core (c : θ.ker) : (c : E) ∈ L.core ↔ ∀ i, L.fac i c = 1 := by
  rw [core, Subgroup.mem_map]
  constructor
  · rintro ⟨d, hd, hdc⟩
    obtain rfl : d = c := Subtype.ext hdc
    simpa [Subgroup.mem_iInf] using hd
  · intro h
    exact ⟨c, by simpa [Subgroup.mem_iInf] using h, rfl⟩

instance : L.core.Normal := by
  refine ⟨fun n hn g => ?_⟩
  let c : θ.ker := ⟨n, L.core_le hn⟩
  have hc := (L.coe_mem_core c).1 hn
  refine (L.coe_mem_core (conjNormal g c)).2 fun j => ?_
  have := L.carries_aut_of_eq g (i := (θ g)⁻¹ • j) (j := j) (smul_inv_smul _ _) c
  rw [this, hc, map_one]

/-- The quotient `C / N₂` is not central in `E / N₂`. -/
theorem not_central : ¬ ∀ g : E, CentralizesMod θ L.core g := by
  intro h
  obtain ⟨a, b, hab⟩ := L.nonabelian
  obtain ⟨c, rfl⟩ := L.fac_surj L.i₀ a
  obtain ⟨d, rfl⟩ := L.fac_surj L.i₀ b
  have := (L.coe_mem_core (c * d * c⁻¹ * d⁻¹)).1 (h c d d.2) L.i₀
  simp only [map_mul, map_inv] at this
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  exact hab this

theorem centralizesMod_iff (g : E) :
    CentralizesMod θ L.core g ↔ ∀ i, Carries g (L.fac i) (L.fac i) 1 := by
  constructor
  · intro h i c
    have := (L.coe_mem_core (conjNormal g c * c⁻¹)).1 (h c c.2) i
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    exact this
  · intro h c hc
    refine (L.coe_mem_core (conjNormal g ⟨c, hc⟩ * (⟨c, hc⟩ : θ.ker)⁻¹)).2 fun i => ?_
    rw [map_mul, map_inv, h i]
    simp

/-- A normal subgroup of `A` inside the stabilizer fixes every factor. -/
theorem smul_eq_of_normal (G : Subgroup A) [G.Normal] (hG : G ≤ L.stab) {x : A} (hx : x ∈ G)
    (i : L.Idx) : x • i = i := by
  induction i using QuotientGroup.induction_on with
  | H y =>
    change ((x * y : A) : L.Idx) = y
    rw [eq_comm, QuotientGroup.eq]
    exact hG (by simpa [mul_assoc] using Subgroup.Normal.conj_mem (H := G) x hx y⁻¹)

/-- The elements of `E` over `G` acting trivially on the factors in `J`. -/
noncomputable def trivOn (G : Subgroup A) (J : Finset L.Idx) : Subgroup E :=
  G.comap θ ⊓ ⨅ i ∈ J, trivialSub (L.fac i)

theorem mem_trivOn {G : Subgroup A} {J : Finset L.Idx} {g : E} :
    g ∈ L.trivOn G J ↔ θ g ∈ G ∧ ∀ i ∈ J, Carries g (L.fac i) (L.fac i) 1 := by
  simp only [trivOn, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_iInf]
  rfl

/-- For finitely many factors, the centralizer over `G` maps onto `G`. -/
theorem exists_lift_trivOn [Finite Φ] (G : Subgroup A) [G.Normal] (hG : G ≤ L.stab)
    (hfin : ∀ H : Subgroup G, H.FiniteIndex → H = ⊤) (J : Finset L.Idx) {x : A} (hx : x ∈ G) :
    ∃ g ∈ L.trivOn G J, θ g = x := by
  have : Finite (MulAut Φ) := MulEquiv.finite_left
  let H := G.comap θ
  let ρ : H →* (J → MulAut Φ) := MonoidHom.pi fun i =>
    (stabAct (L.fac i) (L.fac_surj i)).comp
      (Subgroup.inclusion (K := stabSub (L.fac i) (L.fac_surj i)) (H := H) fun g hg =>
        ⟨_, L.carries_aut_of_eq g (L.smul_eq_of_normal G hG hg i)⟩)
  let pr : H →* G := θ.subgroupComap G
  have hpr : Function.Surjective pr := fun y => ⟨⟨L.lift y, by
    change θ (L.lift y) ∈ G; simp⟩, Subtype.ext (L.apply_lift y)⟩
  have : (ρ.ker.map pr).FiniteIndex := by
    refine ⟨fun h0 => ?_⟩
    have h1 := Subgroup.index_map_dvd ρ.ker hpr
    rw [h0, zero_dvd_iff] at h1
    exact Subgroup.FiniteIndex.index_ne_zero h1
  have htop := hfin _ this
  obtain ⟨g, hg, hgx⟩ : (⟨x, hx⟩ : G) ∈ ρ.ker.map pr := htop ▸ Subgroup.mem_top _
  refine ⟨g, L.mem_trivOn.2 ⟨g.2, fun i hi => ?_⟩, congrArg Subtype.val hgx⟩
  have h1 : ρ g ⟨i, hi⟩ = 1 := congrFun (MonoidHom.mem_ker.1 hg) _
  have h2 := carries_stabAut
    (Subgroup.inclusion (K := stabSub (L.fac i) (L.fac_surj i)) (H := H) (fun g hg =>
        ⟨_, L.carries_aut_of_eq g (L.smul_eq_of_normal G hG hg i)⟩) g)
  change Carries (g : E) _ _ (ρ g ⟨i, hi⟩) at h2
  rwa [h1] at h2

/-- **Prasad-Rapinchuk, Lemma 2.3, in the form used in Section 12.** If a normal subgroup
`G` of `A` with no proper finite-index subgroup fixes the base factor, then every element
of `G` has a lift centralizing `C / N₂`. -/
theorem exists_centralizing_lift [Finite Φ] [TopologicalSpace E] (G : Subgroup A) [G.Normal]
    (hG : G ≤ L.stab) (hfin : ∀ H : Subgroup G, H.FiniteIndex → H = ⊤)
    (hcomp : ∀ x, IsCompact (θ ⁻¹' {x}))
    (hclosed : ∀ i, IsClosed (trivialSub (L.fac i) : Set E)) {x : A} (hx : x ∈ G) :
    ∃ g, θ g = x ∧ CentralizesMod θ L.core g := by
  obtain ⟨g, hgx, hg⟩ := (hcomp x).inter_iInter_nonempty
    (fun i => (trivialSub (L.fac i) : Set E)) hclosed fun J => by
      obtain ⟨g, hg, hgx⟩ := L.exists_lift_trivOn G hG hfin J hx
      exact ⟨g, hgx, Set.mem_iInter₂.2 (L.mem_trivOn.1 hg).2⟩
  exact ⟨g, hgx, (L.centralizesMod_iff g).2 (Set.mem_iInter.1 hg)⟩

end Socle

end LayerExclusion.NL
end
