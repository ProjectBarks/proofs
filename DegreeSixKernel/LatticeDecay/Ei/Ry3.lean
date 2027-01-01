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
public import DegreeSixKernel.LatticeDecay.Ei.Ry2
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Families of equal ray class. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace LatticeDecay.Ei.Ry

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open Classical LatticeDecay.Dn

variable {L : Type} [Field L] [NumberField L] {m k : ℕ}

/-- The ray class group. -/
abbrev Ray.G (R : Ray L m k) : Type := RayClassGroup (md (BN.abvSet L m) R.j)

instance (R : Ray L m k) : Finite R.G := inferInstanceAs (Finite (RayClassGroup _))

/-- The components of a family. -/
def cmp (S : Finset (Plc L)) (c : Plc L → Lˣ) (v : Plc L) : Lˣ := if v ∈ S then c v else 1

theorem Ray.rel (R : Ray L m k) (hm : m ≠ 0) {S S₀ : Finset (Plc L)} {c c₀ : Plc L → Lˣ}
    (hS : ∀ v ∈ S, ¬ BN.Abv m v) (hS₀ : ∀ v ∈ S₀, ¬ BN.Abv m v) (he : R.cl S c = R.cl S₀ c₀) :
    ∃ α : Lˣ, BN.Nr m k (α : L) ∧ ∀ v, ¬ BN.Abv m v →
      BN.vl v ((α : L) * ((cmp S c v / cmp S₀ c₀ v : Lˣ) : L)) = 1 := by
  let e : Plc L → Lˣ := fun v ↦ cmp S c v / cmp S₀ c₀ v
  have he' : ∀ v ∈ S ∪ S₀, ¬ BN.Abv m v := fun v hv ↦
    (Finset.mem_union.1 hv).elim (hS v) (hS₀ v)
  have hcl : R.cl (S ∪ S₀) e = 1 := by
    have : idl (S ∪ S₀) e = idl S c / idl S₀ c₀ := by
      simp only [idl, e, cmp, map_div, Finset.prod_div_distrib]
      congr 1
      · refine (Finset.prod_subset Finset.subset_union_left fun v _ hv ↦ ?_).symm.trans
          (Finset.prod_congr rfl fun v hv ↦ by rw [if_pos hv])
        rw [if_neg hv, map_one, map_one]
      · refine (Finset.prod_subset Finset.subset_union_right fun v _ hv ↦ ?_).symm.trans
          (Finset.prod_congr rfl fun v hv ↦ by rw [if_pos hv])
        rw [if_neg hv, map_one, map_one]
    rw [Ray.cl, this, map_div, div_eq_one]; exact he
  obtain ⟨α, hα, hα'⟩ := R.of_cl hm he' hcl
  refine ⟨α, hα, fun v hv ↦ ?_⟩
  have h4 := hα' v hv
  have h5 : ((if v ∈ S ∪ S₀ then e v else 1 : Lˣ)) = e v := by
    split_ifs with h
    · rfl
    · rw [Finset.mem_union, not_or] at h; simp [e, cmp, h.1, h.2]
  rwa [h5] at h4

theorem Ray.approx (R : Ray L m k) (hm : m ≠ 0) (B : Finset (Plc ℚ))
    {S : Finset (Plc L)} (hS : ∀ v ∈ S, ¬ BN.Abv m v) (c : Plc L → Lˣ) :
    ∃ α : Lˣ, BN.Nr m k (α : L) ∧ ∀ v, ¬ BN.Abv m v → v ∉ good B →
      BN.vl v ((α : L) * (cmp S c v : L)) = 1 := R.exists_approx hm B hS c

theorem Ray.gen' (R : Ray L m k) (hm : m ≠ 0) (B : Finset (Plc ℚ)) :
    ∃ P : Finset (Plc L), (∀ v ∈ P, v ∈ good B ∧ ¬ BN.Abv m v) ∧
      ∀ (S : Finset (Plc L)) (c : Plc L → Lˣ), (∀ v ∈ S, ¬ BN.Abv m v) →
        ∃ α : Lˣ, BN.Nr m k (α : L) ∧ ∀ v, ¬ BN.Abv m v → v ∉ P →
          BN.vl v ((α : L) * (cmp S c v : L)) = 1 := R.exists_gen hm B

end LatticeDecay.Ei.Ry
end
end
