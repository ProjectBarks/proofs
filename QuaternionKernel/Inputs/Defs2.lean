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

public import QuaternionKernel.Inputs.Defs
public import QuaternionKernel.Semilocal.Witness

/-!
# Further contracts
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Inputs

open QuaternionKernel NumberField

/-- **Margulis' endgame** (Platonov–Rapinchuk, Lemmas 9.11 and 9.13 and the end of §9.2),
stated inside an ambient group `H`.

`F` and `N ≤ F` are normal in `H`, `F/N` is finite and `K` is central in `H`. Assume that
modulo `K N` the squares of elements of `H` are exactly the elements of `F`, that `F/N` has
no character of prime order, that every element of `F/N` is conjugate in `F/N` to its
inverse, and that for every normal subgroup `C` of finite index containing `K` and `N` and
every `x`, some coset `x N` meets an abelian subgroup `L` with `H = L F C`. Then `F ≤ N`. -/
def MargulisCrit : Prop :=
  ∀ (H : Type) [Group H] (F N K : Subgroup H),
    F.Normal → N.Normal → N ≤ F → N.relIndex F ≠ 0 → K ≤ Subgroup.center H →
    (∀ x : H, ∃ f ∈ F, ∃ s ∈ K, x * x = f * s) →
    (∀ f ∈ F, ∃ (x : H), ∃ s ∈ K, ∃ n ∈ N, f = x * x * s * n) →
    (∀ q : ℕ, q.Prime → ∀ φ : H → ZMod q,
      (∀ g ∈ F, ∀ h ∈ F, φ (g * h) = φ g + φ h) → (∀ n ∈ N, φ n = 0) → ∀ g ∈ F, φ g = 0) →
    (∀ f ∈ F, ∃ g ∈ F, g * f * g⁻¹ * f ∈ N) →
    (∀ C : Subgroup H, C.Normal → C.FiniteIndex → K ≤ C → N ≤ C →
      ∀ x : H, ∃ L : Subgroup H, (∀ a ∈ L, ∀ b ∈ L, a * b = b * a) ∧
        (∃ n ∈ N, x * n ∈ L) ∧ ∀ h : H, ∃ l ∈ L, ∃ f ∈ F, ∃ c ∈ C, h = l * f * c) →
    F ≤ N

/-- The core of `SemiFull`, in the setting of `Semilocal.Env` with `V` a set of ramified
places. Let `N` be a normal subgroup of finite index in the norm-one group `E.S`, dense in
the congruence subgroup `E.F r`, such that `E.F r / (N ⊓ E.F r)` has no character of prime
order. Then `E.F r ≤ N`. -/
def SemiCore : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (E : Semilocal.Env k),
    (∀ v ∈ E.V, Aniso (QuaternionKernel.Algebra.emb v E.X.a) (QuaternionKernel.Algebra.emb v E.X.b)) →
    ∀ (N : Subgroup E.U) (r : ℕ), N ≤ E.S →
      (∀ g ∈ E.S, ∀ n ∈ N, g * n * g⁻¹ ∈ N) → N.relIndex E.S ≠ 0 →
      (∀ g ∈ E.F r, ∀ e : ℕ, ∃ n ∈ N, n⁻¹ * g ∈ E.F e) →
      (∀ q : ℕ, q.Prime → ∀ φ : E.U → ZMod q,
        (∀ g ∈ E.F r, ∀ h ∈ E.F r, φ (g * h) = φ g + φ h) →
        (∀ n ∈ N, n ∈ E.F r → φ n = 0) → ∀ g ∈ E.F r, φ g = 0) →
      E.F r ≤ N

end Inputs
