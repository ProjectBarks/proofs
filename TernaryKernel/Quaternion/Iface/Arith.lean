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

public import TernaryKernel.Quaternion.Defs.Completion

/-!
# Arithmetic vocabulary: valuations, residues, quadratic extensions
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField IsDedekindDomain

namespace Full

noncomputable section

variable {k : Type} [Field k] [NumberField k]

/-! ## Places and ideals -/

/-- The absolute norm of an ideal. -/
def absNm (I : Ideal (𝓞 k)) : ℝ := Ideal.absNorm I

/-- `q_v = Nm(v)`. -/
def resCard (v : Place k) : ℕ := Ideal.absNorm v.asIdeal

/-- The residue characteristic `p_v`. -/
def resChar (v : Place k) : ℕ := (resCard v).minFac

/-- `v` has odd residue characteristic. -/
def OddRes (v : Place k) : Prop := (2 : 𝓞 k) ∉ v.asIdeal

/-- The additive valuation `ord_v` on `k` (`0` at `0`). -/
def ordv (v : Place k) (x : k) : ℤ := -WithZero.log (v.valuation k x)

/-- `ord_v x ≥ n`, also for `x = 0`. -/
def OrdGe (v : Place k) (n : ℤ) (x : k) : Prop := v.valuation k x ≤ WithZero.exp (-n)

/-- The product of the places in `T`. -/
def prodV (T : Finset (Place k)) : Ideal (𝓞 k) := ∏ v ∈ T, v.asIdeal

/-- `I` is nonzero and prime to `T`. -/
def PrimeTo (T : Finset (Place k)) (I : Ideal (𝓞 k)) : Prop := I ≠ ⊥ ∧ ∀ v ∈ T, ¬ I ≤ v.asIdeal

/-- `I` is nonzero and supported on `T`. -/
def SuppOn (T : Finset (Place k)) (I : Ideal (𝓞 k)) : Prop :=
  I ≠ ⊥ ∧ ∀ v : Place k, I ≤ v.asIdeal → v ∈ T

open Classical in
/-- The part of the ideal `(b)` supported outside `T`. -/
def outIdl (T : Finset (Place k)) (b : 𝓞 k) : Ideal (𝓞 k) :=
  ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})).filter
    fun p => p ∉ T.image fun v => v.asIdeal).prod

/-- `ord_v x = 1`. -/
def OrdOne (v : Place k) (x : 𝓞 k) : Prop := x ∈ v.asIdeal ∧ x ∉ v.asIdeal ^ 2

/-- `x` is integral at every finite place outside `S`. -/
def SInt (S : Finset (Place k)) (x : k) : Prop := ∀ v ∉ S, v.valuation k x ≤ 1

/-! ## Squares -/

/-- `x` is a square in `k_v`. -/
def LocSq (v : Place k) (x : k) : Prop := IsSquare (algebraMap k (Kv v) x)

/-- `x` is a unit at `v` whose residue is a square. -/
def UnitSq (v : Place k) (x : k) : Prop :=
  ∃ a d : 𝓞 k, a ∉ v.asIdeal ∧ d ∉ v.asIdeal ∧ x * d = a ∧ ResSq v (a * d)

/-- `x` is a square times a unit at `v` whose residue is a square. At an odd place this
says that `x ≠ 0` is a square in `k_v`. -/
def SqAt (v : Place k) (x : k) : Prop := ∃ c : k, c ≠ 0 ∧ UnitSq v (x * (c * c))

/-- `t² - 4` is a unit and a square at `v`. At an odd place, for the trace `t` of
`g ∈ K_v`, this says that `g` is shallow. -/
def ShallowTr (v : Place k) (t : k) : Prop := UnitSq v (t ^ 2 - 4)

/-! ## Quadratic extensions -/

/-- `x + y√F` is an algebraic integer. -/
def QInt (F x y : k) : Prop := IsIntegral ℤ (2 * x) ∧ IsIntegral ℤ (x ^ 2 - F * y ^ 2)

/-- `x + y√F` is a norm-one S-unit of `k(√F)`. -/
def SUnit (S : Finset (Place k)) (F x y : k) : Prop := x ^ 2 - F * y ^ 2 = 1 ∧ SInt S (2 * x)

/-- The coordinates of `(x + y√F)^n`. -/
def qpow (F : k) (s : k × k) : ℕ → k × k
  | 0 => (1, 0)
  | n + 1 => ((qpow F s n).1 * s.1 + F * (qpow F s n).2 * s.2,
      (qpow F s n).1 * s.2 + (qpow F s n).2 * s.1)

/-- `L = k(√F)`. -/
def IsQuad (F : k) (L : Type) [Field L] [Algebra k L] : Prop :=
  Module.finrank k L = 2 ∧ ¬ IsSquare F ∧ ∃ α : L, α ^ 2 = algebraMap k L F

/-- A model of `k(√F)`. -/
structure QuadField (F : k) where
  L : Type
  [field : Field L]
  [nf : NumberField L]
  [alg : Algebra k L]
  isQuad : IsQuad F L

attribute [instance] QuadField.field QuadField.nf QuadField.alg

/-- Every nonsquare `F` has a model of `k(√F)`. -/
theorem nonempty_quadField {F : k} (hF : ¬ IsSquare F) : Nonempty (QuadField F) := by
  have : Fact (∀ r : k, r ^ 2 ≠ F + 0 * r) := ⟨fun r hr => hF ⟨r, by rw [← sq, hr]; ring⟩⟩
  have : NumberField (QuadraticAlgebra k F 0) := NumberField.of_module_finite k _
  refine ⟨⟨QuadraticAlgebra k F 0, QuadraticAlgebra.finrank_eq_two _ _, hF, ⟨0, 1⟩, ?_⟩⟩
  ext <;> simp [sq]

/-- `|Cl(L)| Reg_L`. -/
def hR (L : Type) [Field L] [NumberField L] : ℝ := classNumber L * Units.regulator L

/-- `|disc L|`. -/
def absDisc (L : Type) [Field L] [NumberField L] : ℝ := |(discr L : ℝ)|

/-! ## The family -/

/-- `h = A + c² z`. -/
def famH (A c z : 𝓞 k) : 𝓞 k := A + c ^ 2 * z

/-- `F = z h`. -/
def radF (A c z : 𝓞 k) : 𝓞 k := z * famH A c z

/-- The trace `2 + 4c²z/A` of `t = (A + 2c²z + 2c√F)/A`. -/
def famTr (A c z : 𝓞 k) : k := 2 + 4 * (c : k) ^ 2 * z / A

/-! ## Embeddings -/

/-- `k(√F)` embeds into `D` through `r`, the image of `√F`. -/
def IsRoot (Q : Alg) (F : Q.k) (r : Q.D) : Prop := r * r = algebraMap Q.k Q.D F

/-- The image of `x + y√F` under the embedding sending `√F` to `r`. -/
def qelt (Q : Alg) (r : Q.D) (x y : Q.k) : Q.D := algebraMap Q.k Q.D x + y • r

/-- No place at which `D` ramifies splits in `k(√F)`. -/
def Embeddable (Q : Alg) (F : Q.k) : Prop :=
  ¬ IsSquare F ∧ (∀ v, Q.Ram v → ¬ LocSq v F) ∧ ∀ w, Q.Om w → (w.embedding F).re < 0

end

end Full
