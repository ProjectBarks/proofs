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

public import FunctionFieldKernel.Crit.Words.Event
public import FunctionFieldKernel.Crit.Defs

/-!
# The regular representation on functions with zero coset sums

For `K` between `Φ^J` and `Aut(Φ)^J`, the complex functions on `K` with zero sum on every
coset of `Φ^J` form a unitary representation of `K` under right translation, with no
nonzero `Φ^J`-invariant vectors.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Words

open Finset

theorem innerAut_eq (Φ J : Type) [Group Φ] : innerAut Φ J = inner := rfl

theorem inner_mem {Φ J : Type} [Group Φ] {K : Subgroup (J → MulAut Φ)}
    (hK : (innerAut Φ J).range ≤ K) (b : J → Φ) : inner b ∈ K := hK ⟨b, rfl⟩

variable {Φ J : Type} [Group Φ] [Fintype Φ] [Fintype J] [DecidableEq J]
  (K : Subgroup (J → MulAut Φ)) [Fintype K] (hK : ∀ b : J → Φ, inner b ∈ K)

omit [Fintype Φ] [Fintype J] [DecidableEq J] in
theorem l2norm_eq (v : EuclideanSpace ℂ K) : l2norm (WithLp.ofLp v) = ‖v‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

/-- Right translation on `ℓ²(K)`. -/
noncomputable def shift (g : K) : EuclideanSpace ℂ K ≃ₗᵢ[ℂ] EuclideanSpace ℂ K :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulRight g).symm

omit [Fintype Φ] [Fintype J] [DecidableEq J] in
theorem shift_apply (g : K) (v : EuclideanSpace ℂ K) (x : K) : shift K g v x = v (x * g) := rfl

/-- Functions on `K` with zero sum on every coset of `Φ^J`. -/
def ZeroSpace : Submodule ℂ (EuclideanSpace ℂ K) :=
  (cosetZeroSub (innerIn K hK)).comap (WithLp.linearEquiv 2 ℂ (K → ℂ)).toLinearMap

omit [Fintype K] in
theorem mem_zeroSpace {v : EuclideanSpace ℂ K} :
    v ∈ ZeroSpace K hK ↔ CosetZero (innerIn K hK) (WithLp.ofLp v) := Iff.rfl

theorem shift_mem (g : K) {v : EuclideanSpace ℂ K} (hv : v ∈ ZeroSpace K hK) :
    shift K g v ∈ ZeroSpace K hK :=
  (mem_zeroSpace K hK).2 (((mem_zeroSpace K hK).1 hv).right g _ (innerIn_mul K hK g))

/-- The right regular representation of `K` on `ZeroSpace`. -/
noncomputable def zeroRep : URep K (ZeroSpace K hK) where
  toFun g :=
    { toFun := fun v => ⟨shift K g v, shift_mem K hK g v.2⟩
      invFun := fun v => ⟨shift K g⁻¹ v, shift_mem K hK g⁻¹ v.2⟩
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl
      left_inv := fun v => Subtype.ext (by ext x; simp [shift_apply])
      right_inv := fun v => Subtype.ext (by ext x; simp [shift_apply])
      norm_map' := fun v => (shift K g).norm_map v }
  map_one' := by
    ext v x
    change v.1 (x * 1) = v.1 x
    rw [mul_one]
  map_mul' g h := by
    ext v x
    change v.1 (x * (g * h)) = v.1 (x * g * h)
    rw [mul_assoc]

theorem zeroRep_apply (g : K) (v : ZeroSpace K hK) (x : K) :
    (zeroRep K hK g v).1 x = v.1 (x * g) := rfl

theorem zeroRep_inv (v : ZeroSpace K hK) (hv : ∀ b, zeroRep K hK (innerIn K hK b) v = v) :
    v = 0 := by
  have := ((mem_zeroSpace K hK).1 v.2).eq_zero (𝕜 := ℂ) fun b x =>
    congrArg (fun w : ZeroSpace K hK => w.1 x) (hv b)
  exact Subtype.ext (by ext x; exact congrFun this x)

end Crit.Words
