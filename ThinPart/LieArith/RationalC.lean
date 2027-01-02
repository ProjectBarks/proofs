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

public import ThinPart.Shared.Defs
public import ThinPart.LieArith.Commens
public import ThinPart.LieArith.OvergroupReal

@[expose] public section

set_option linter.all false

/-!
# Rationality of lattices containing a congruence subgroup
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Matrix ThinPart Shared

noncomputable section

/-- **Commensurability.** The image in `G` of a congruence subgroup has finite index in every
discrete subgroup containing it. -/
theorem Proj.finiteIndex_imgG {k : Type} [Field k] [NumberField k] {D n m : ℕ}
    {ck : Bracket D k} {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ} (P : Proj ck c φ)
    (hn : 0 < n) (hc : IsSemisimple c) (hproj : IsRealProjection ck c φ)
    {ρ : Vec D k →ₗ[k] Mat m k} (hρ : IsFaithfulRep ck ρ) {N : ℕ} (hN : 0 < N)
    (Γ : Subgroup (AdjointGroup c)) [DiscreteTopology Γ]
    (hΓ : P.imgG (imgK ρ (congF ρ N)) ≤ Γ) :
    ((P.imgG (imgK ρ (congF ρ N))).subgroupOf Γ).FiniteIndex := by
  obtain ⟨n', c', ψ, hc', -, hdim, h1, h2, h3⟩ := hproj
  have P' : Proj ck c' ψ := by
    refine ⟨P.simple, h2, ?_⟩
    have := congrArg (Submodule.map (LinearMap.snd ℝ (Vec n ℝ) (Vec n' ℝ))) h3
    rwa [Submodule.map_span, Submodule.map_top,
      LinearMap.range_eq_top.2 LinearMap.snd_surjective, ← Set.range_comp] at this
  exact finiteIndex_imgG_of_full P P' (proj_fullMap P.simple h1 h2 h3) hn hc hc' hdim hρ hN Γ hΓ

/-- The image of the congruence subgroup in `G`. -/
def congG {A : Amb} (P : Arith A) : Subgroup A.G := P.pr.imgG (imgK P.ρ (congF P.ρ P.N))

theorem mem_congG {A : Amb} (P : Arith A) {γ : A.G} :
    γ ∈ congG P ↔ ∃ h ∈ congruenceSet P.ρ P.N, ∃ g, IsAdjointImage P.ρ h g ∧
      Realizes P.φ g (mat γ) := by
  rw [congG, Proj.mem_imgG]
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨h, hh, hg⟩ := (mem_imgK_congF P.faithful).1 ha
    exact ⟨h, hh, a, hg, e ▸ P.pr.real_mulVec a⟩
  · rintro ⟨h, hh, g, hg, hr⟩
    obtain ⟨⟨a, rfl⟩, -⟩ := preserves_of_isAdjointImage P.faithful hh hg
    exact ⟨a, (mem_imgK_congF P.faithful).2 ⟨h, hh, hg⟩, P.pr.real_eq hr⟩

theorem congG_le {A : Amb} (P : Arith A) : congG P ≤ P.Γ := fun γ hγ => by
  obtain ⟨h, hh, g, hg, hr⟩ := (mem_congG P).1 hγ
  exact P.contains h hh g hg γ hr

/-- The image of the congruence subgroup has finite index in `Γ`. -/
theorem finiteIndex_congG {A : Amb} (P : Arith A) : ((congG P).subgroupOf P.Γ).FiniteIndex :=
  have := P.discrete
  P.pr.finiteIndex_imgG A.adm.1 A.adm.2.1 P.proj P.faithful P.N_pos P.Γ (congG_le P)

/-- **Rationality.** -/
theorem rational (A : Amb) (hd : DensityC A) : RationalC A := fun P => by
  have := finiteIndex_congG P
  obtain ⟨σ, hσ, haut, hint, -, L, hfg, hsp, hst⟩ :=
    P.pr.exists_lattice_of_finiteIndex_real A.adm.1 A.adm.2.1 P.faithful P.N P.Γ
      ((congG P).subgroupOf P.Γ) (fun γ hγ => (mem_congG P).1 hγ) (hd P.toLat)
  refine ⟨⟨σ, hσ, haut, hint, ?_, L, ⟨hfg, hsp⟩, hst⟩⟩
  refine P.pr.span_eq_top_of_ad_mem A.adm.1 ?_ fun x => ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, map_mul σ a b⟩
  · refine Submodule.span_mono ?_ (hd P.toLat ⊤ inferInstance (P.φ x))
    rintro _ ⟨γ, -, rfl⟩
    exact ⟨σ γ, ⟨γ, rfl⟩, hσ γ⟩

end

end LieArith
