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
public import DegreeSixKernel.KernelCore.Ap.Filt
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Interfaces between the three parts of `Orbits` (§§2, 4–6 of the written proof)

* `EichC`: Eichler's theorem in the centralizer `Cn` of `s` and the auxiliary primes
  (Lemmas 5 and 11 of the written proof).
* `FrontC`: the involution, the fixed places `V` and a global model over each admissible cubic
  that is already deep on `V` (§§2, 5, Lemma 8 of the written proof).
* `BackC`: `Req`, local pairs outside `V`, the correction at auxiliary primes and the count
  (§§5, 6 of the written proof), assembled into `Contract.Orbits`.

Local data at a place `v` are always given by global representatives in `Z.D`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace KernelCore.Ob

open KernelCore KernelCore.Ord KernelCore.Ap DegreeSixKernel NumberField Polynomial

noncomputable section
/-! ## Cubics -/

/-- The value of `f = z³ - a z² + b z - c` at `z`. -/
def ev {R : Type*} [Ring R] (f : Cub) (z : R) : R := z ^ 3 - f.a * z ^ 2 + f.b * z - f.c

/-- `x₀ + x₁ z + x₂ z²`. -/
def lin3 {R : Type*} [Ring R] (z x₀ x₁ x₂ : R) : R := x₀ + x₁ * z + x₂ * z ^ 2

/-- The cubic with root `d z` when `f` has root `z`. -/
def scl (d : ℕ) (f : Cub) : Cub := ⟨d * f.a, d ^ 2 * f.b, d ^ 3 * f.c⟩

/-- The matrix of multiplication by `x₀ + x₁ z + x₂ z²` on the basis `1, z, z²` of `R[z]/(f)`. -/
def mulM {R : Type*} [CommRing R] (f : Cub) (x₀ x₁ x₂ : R) : Matrix (Fin 3) (Fin 3) R :=
  let A : R := f.a
  let B : R := f.b
  let C : R := f.c
  !![x₀, C * x₂, C * (x₁ + A * x₂);
     x₁, x₀ - B * x₂, C * x₂ - B * (x₁ + A * x₂);
     x₂, x₁ + A * x₂, x₀ - B * x₂ + A * (x₁ + A * x₂)]

/-- The norm of `x₀ + x₁ z + x₂ z²` in `R[z]/(f)`. -/
def nm3 {R : Type*} [CommRing R] (f : Cub) (x₀ x₁ x₂ : R) : R := (mulM f x₀ x₁ x₂).det

variable {Z : Setup}

/-! ## The centralizer and its centre -/

/-- `x ∈ Cnˣ`, where `Cn` is the centralizer of `s`. -/
def UnC (I : Invol Z) (x : Z.D) : Prop := Commute x I.s ∧ x ≠ 0

/-- `k0 = ℚ(√r)` as an abstract algebra. -/
abbrev K0 (I : Invol Z) : Type := QuadraticAlgebra ℚ (I.r : ℚ) 0

/-- The image of `α + β √r` in `D`. -/
def kq (I : Invol Z) (z : K0 I) : Z.D := z.re • (1 : Z.D) + z.im • I.s

/-- The prime `p` splits in `k0` (and is odd and prime to `r`). -/
def SplK (I : Invol Z) (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ I.r ∧ ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 - I.r

/-! ## Eichler -/

/-- `u ∈ U_v`: a unit of `O_v` in `Cn`, congruent to `1` modulo `q^k` when `v ∈ V`. -/
def InU (I : Invol Z) (V : Finset Place) (k : ℕ) (v : Place) (u : Z.D) : Prop :=
  UnC I u ∧ At v u ∧ At v u⁻¹ ∧ (v ∈ V → GD v k (u - 1))

/-- A family of local targets in `Cnˣ`. -/
def Tgt (I : Invol Z) (x : Place → Z.D) : Prop :=
  (∀ v, UnC I (x v)) ∧ {v | x v ≠ 1}.Finite

/-- The targets `x`, `y` have the same reduced norm on `V` and the same valuation of it
elsewhere. -/
def Compat (V : Finset Place) (x y : Place → Z.D) : Prop :=
  ∀ v, (v ∈ V → nrdQ (x v) = nrdQ (y v)) ∧
    GQ v 0 (nrdQ (x v) / nrdQ (y v)) ∧ GQ v 0 (nrdQ (y v) / nrdQ (x v))

/-- Eichler's theorem for `Cn` relative to `∏ U_v`, with auxiliary primes. -/
structure Eich (I : Invol Z) (V : Finset Place) (k : ℕ) where
  Cl : Type
  [grp : CommGroup Cl]
  [fin : Fintype Cl]
  /-- The class of the reduced norm of `x` placed at `v`. -/
  cl : Place → Z.D → Cl
  cl_mul : ∀ v x y, UnC I x → UnC I y → cl v (x * y) = cl v x * cl v y
  cl_fin : ∀ x, UnC I x → {v | cl v x ≠ 1}.Finite
  /-- A global element has trivial total class. -/
  cl_glob : ∀ x, UnC I x → ∏ᶠ v, cl v x = 1
  cl_unit : ∀ v x, InU I V k v x → cl v x = 1
  /-- The class of an element of `Cn` with reduced norm `c`, placed at `v`. -/
  cn : Place → K0 I → Cl
  /-- On `k0[θ]`, for `θ` a root of an irreducible cubic, the class is that of the norm. -/
  cl_nm : ∀ (v : Place) (f : Cub) (θ : Z.D) (x₀ x₁ x₂ : K0 I), Irreducible (f.poly ℚ) →
    Commute θ I.s → ev f θ = 0 → nm3 f x₀ x₁ x₂ ≠ 0 →
    cl v (lin3 θ (kq I x₀) (kq I x₁) (kq I x₂)) = cn v (nm3 f x₀ x₁ x₂)
  /-- **Lemma 5.** A target of trivial class is realized by a global element. -/
  lift : ∀ x, Tgt I x → ∏ᶠ v, cl v (x v) = 1 → ∃ ξ, UnC I ξ ∧ ∀ v, InU I V k v (ξ⁻¹ * x v)
  /-- Auxiliary primes. -/
  Aux : Finset Place
  aux : ∀ p ∈ Aux, p ∉ V ∧ ¬ Z.Ram p ∧ 7 < p.prime ∧ SplK I p.prime
  /-- At auxiliary primes `cn` is unchanged by local units. -/
  cn_congr : ∀ p ∈ Aux, ∀ c u : K0 I, c ≠ 0 → u ≠ 0 → At p (kq I u) → At p (kq I u)⁻¹ →
    cn p (u * c) = cn p c
  /-- `π p` generates one prime of `k0` above `p`; its conjugate is `star (π p)`. -/
  π : Place → K0 I
  gen : ∀ p ∈ Aux, At p (kq I (π p)) ∧ At p (kq I (star (π p))) ∧
    GQ p 1 (QuadraticAlgebra.norm (π p)) ∧ ¬ GQ p 2 (QuadraticAlgebra.norm (π p))
  /-- Exponents below `e` suffice. -/
  e : ℕ
  e_pos : 0 < e
  /-- **Lemma 11.** Multiplying the class of `x p` by that of `π^(i+i')` and the class of `y p`
  by that of `π̄^i π^i'` at each `p ∈ Aux` kills both total classes. -/
  solve : ∀ x y, Tgt I x → Tgt I y → Compat V x y →
    ∃ i i' : Place → ℕ, (∀ p, i p < e ∧ i' p < e) ∧
      (∏ᶠ v, cl v (x v)) * ∏ p ∈ Aux, cn p (π p) ^ (i p + i' p) = 1 ∧
      (∏ᶠ v, cl v (y v)) *
        ∏ p ∈ Aux, cn p (star (π p)) ^ i p * cn p (π p) ^ i' p = 1

attribute [instance] Eich.grp Eich.fin

/-- **Contract.** Eichler's theorem holds for every `V ⊇ B` and every depth. -/
def EichC : Prop :=
  ∀ (Z : Setup), OrderApi Z → StrongApprox Z → ∀ I : Invol Z, ∃ B : Finset Place,
    ∀ V : Finset Place, B ⊆ V → ∀ k : ℕ, Nonempty (Eich I V k)

/-! ## The global model -/

/-- A quaternion model over `h = 1 + w` ((2.1) of the written proof): `g = a + j`, `a'` the conjugate of `a`. -/
structure QMod (I : Invol Z) {L : Type} [Field L] [NumberField L] (w : 𝓞 L) where
  ψ : L →ₐ[ℚ] Z.D
  a : Z.D
  a' : Z.D
  j : Z.D
  g : Z.G
  cs : ∀ y, Commute (ψ y) I.s
  ca : ∀ y, Commute (ψ y) a
  cj : ∀ y, Commute (ψ y) j
  a_s : Commute a I.s
  j_s : j * I.s = -(I.s * j)
  j_a : j * a = a' * j
  norm : a * a' = ψ (1 + (w : L))
  jsq : j * j = ψ w
  g_eq : val g = a + j
  g_inv : val g⁻¹ = a' - j
  h : I.hOf g = ψ (1 + (w : L))
  /-- The centralizer of `s` and `ψ w` is `ψ(L) + ψ(L) s`. -/
  cen : ∀ x, Commute x I.s → Commute x (ψ w) → ∃ y z : L, x = ψ y + ψ z * I.s
  /-- Its elements commuting with `j` lie in `ψ(L)`. -/
  cenF : ∀ x, Commute x I.s → Commute x (ψ w) → Commute x j → ∃ y : L, x = ψ y

/-- Every prime factor of `N` outside `m` splits in `k0`, except possibly `n` dividing once. -/
def AdmN (I : Invol Z) (m n : ℕ) (N : ℤ) : Prop :=
  N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m → (p : ℤ) ∣ N → SplK I p ∨ (p = n ∧ ¬ (p : ℤ) ^ 2 ∣ N)

/-- The conditions on `f` outside the fixed places. -/
def Adm (I : Invol Z) (m : ℕ) (f : Cub) : Prop :=
  (∀ x : ℝ, ev f x = 0 → -1 < x ∧ x < 0) ∧ (∃ n, AdmN I m n f.nh) ∧ ∃ n, AdmN I m n f.c

/-- The fixed places and the condition imposed there. -/
structure Fix (I : Invol Z) (B : Finset Place) (k : ℕ) where
  V : Finset Place
  sub : B ⊆ V
  ne : V.Nonempty
  /-- Outside `V` the prime is at least `5`, prime to `r`, and `D` splits. -/
  out : ∀ v ∉ V, 5 ≤ v.prime ∧ ¬ (v.prime : ℤ) ∣ I.r ∧ ¬ Z.Ram v
  /-- `w = m^c u` on `V`, `m = modV V`. -/
  c : ℕ
  c_pos : 0 < c
  /-- The cubic of the reference generator `u`. -/
  f₀ : Cub
  f₀_irr : ∀ v ∈ V, ∀ x : ZMod v.prime, ev f₀ x ≠ 0
  f₀_unit : ∀ v ∈ V, ¬ (v.prime : ℤ) ∣ f₀.c
  /-- The depth of the congruence. -/
  K : ℕ
  K_ge : 3 * c < K
  /-- **Lemma 8.** -/
  make : ∀ f : Cub, f.Cong (modV V ^ K) (scl (modV V ^ c) f₀) → Adm I (modV V) f →
    ∀ (L : Type) [Field L] [NumberField L] (w : 𝓞 L), IsField L f w →
    ∃ M : QMod I w, ∀ v ∈ V, GD v k (val M.g - 1) ∧ GD v k (I.tOf M.g - 1) ∧
      ∀ y : 𝓞 L, At v (M.ψ y)

/-- **Contract.** -/
def FrontC : Prop :=
  ∀ (Z : Setup), OrderApi Z → ∃ I : Invol Z, ∀ (B : Finset Place) (k : ℕ), Nonempty (Fix I B k)

/-- **Contract.** -/
def BackC : Prop := EichC → FrontC → Contract.Orbits

end

end KernelCore.Ob
end
