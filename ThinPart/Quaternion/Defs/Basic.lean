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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Quaternion division algebras over number fields

The algebra `(a, b)_k`, its reduced norm, the group `SL₁`, ramification at finite and
archimedean places, and conditions on the finite part `S` of a set of
places. The full set of places is `S` together with all archimedean places.
-/

open NumberField IsDedekindDomain
open scoped Quaternion

namespace GapTheory.QF

noncomputable section

/-! ## The algebra and its norm -/

/-- The quaternion algebra `(a, b)_R` with `i² = a`, `j² = b`, `ij = -ji`. -/
abbrev Quat {R : Type} [CommRing R] (a b : R) : Type := QuaternionAlgebra R a 0 b

section Norm

variable {R : Type} [CommRing R] {a b : R}

/-- The reduced norm. -/
def nrd (x : Quat a b) : R := x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2

/-- The reduced trace. -/
def trd (x : Quat a b) : R := 2 * x.re

@[simp] theorem nrd_one : nrd (1 : Quat a b) = 1 := by simp [nrd]

@[simp] theorem nrd_mul (x y : Quat a b) : nrd (x * y) = nrd x * nrd y := by
  simp only [nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

@[simp] theorem nrd_star (x : Quat a b) : nrd (star x) = nrd x := by simp [nrd]

theorem star_mul_self (x : Quat a b) : star x * x = algebraMap R _ (nrd x) := by
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> simp [nrd] <;> ring

/-- Base change of coordinates along a ring homomorphism. -/
def qmap {R' : Type} [CommRing R'] (f : R →+* R') : Quat a b →+* Quat (f a) (f b) where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem qmap_re {R' : Type} [CommRing R'] (f : R →+* R') (x : Quat a b) :
    (qmap f x).re = f x.re := rfl
@[simp] theorem qmap_imI {R' : Type} [CommRing R'] (f : R →+* R') (x : Quat a b) :
    (qmap f x).imI = f x.imI := rfl
@[simp] theorem qmap_imJ {R' : Type} [CommRing R'] (f : R →+* R') (x : Quat a b) :
    (qmap f x).imJ = f x.imJ := rfl
@[simp] theorem qmap_imK {R' : Type} [CommRing R'] (f : R →+* R') (x : Quat a b) :
    (qmap f x).imK = f x.imK := rfl

theorem nrd_qmap {R' : Type} [CommRing R'] (f : R →+* R') (x : Quat a b) :
    nrd (qmap f x) = f (nrd x) := by simp [nrd]

variable (a b) in
/-- The reduced norm is anisotropic: `(a, b)_R` is a division algebra when `R` is a field. -/
def Aniso : Prop := ∀ x : Quat a b, nrd x = 0 → x = 0

variable (a b) in
/-- `SL₁`, the group of elements of reduced norm one. -/
@[ext] structure SL1 where
  val : Quat a b
  norm_eq : nrd val = 1

namespace SL1

instance : One (SL1 a b) := ⟨⟨1, nrd_one⟩⟩

instance : Mul (SL1 a b) :=
  ⟨fun x y => ⟨x.val * y.val, by rw [nrd_mul, x.norm_eq, y.norm_eq, mul_one]⟩⟩

instance : Inv (SL1 a b) := ⟨fun x => ⟨star x.val, by rw [nrd_star, x.norm_eq]⟩⟩

@[simp] theorem val_one : (1 : SL1 a b).val = 1 := rfl
@[simp] theorem val_mul (x y : SL1 a b) : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_inv (x : SL1 a b) : x⁻¹.val = star x.val := rfl

instance : Group (SL1 a b) where
  mul_assoc _ _ _ := SL1.ext (mul_assoc _ _ _)
  one_mul _ := SL1.ext (one_mul _)
  mul_one _ := SL1.ext (mul_one _)
  inv_mul_cancel x := SL1.ext (by rw [val_mul, val_inv, star_mul_self, x.norm_eq, map_one, val_one])

/-- The reduced trace. -/
def tr (x : SL1 a b) : R := trd x.val

/-- Base change along a ring homomorphism. -/
def map {R' : Type} [CommRing R'] (f : R →+* R') : SL1 a b →* SL1 (f a) (f b) where
  toFun x := ⟨qmap f x.val, by rw [nrd_qmap, x.norm_eq, map_one]⟩
  map_one' := SL1.ext (map_one _)
  map_mul' x y := SL1.ext (map_mul (qmap f) x.val y.val)

end SL1

end Norm

/-! ## Places -/

/-- The finite places of `k`. -/
abbrev Place (k : Type) [Field k] [NumberField k] : Type := HeightOneSpectrum (𝓞 k)

/-- The completion `k_v`. -/
abbrev Kv {k : Type} [Field k] [NumberField k] (v : Place k) : Type := v.adicCompletion k

/-- The ring of integers `O_v` of `k_v`. -/
abbrev Ov {k : Type} [Field k] [NumberField k] (v : Place k) : Type := v.adicCompletionIntegers k

/-! ## A quaternion division algebra over a number field -/

/-- A quaternion division algebra `(a, b)_k` over a number field `k`. -/
structure Alg where
  k : Type
  [field : Field k]
  [nf : NumberField k]
  a : k
  b : k
  aniso : Aniso a b

attribute [instance] Alg.field Alg.nf

namespace Alg

variable (Q : Alg)

/-- The algebra `D`. -/
abbrev D : Type := Quat Q.a Q.b

/-- The group `G(k) = SL₁(D)`. -/
abbrev G : Type := SL1 Q.a Q.b

/-- The local algebra `D_v`. -/
abbrev Dv (v : Place Q.k) : Type := Quat (algebraMap Q.k (Kv v) Q.a) (algebraMap Q.k (Kv v) Q.b)

/-- The local group `G_v`. -/
abbrev Gv (v : Place Q.k) : Type := SL1 (algebraMap Q.k (Kv v) Q.a) (algebraMap Q.k (Kv v) Q.b)

/-- The embedding `D → D_v`. -/
def loc (v : Place Q.k) : Q.D →+* Q.Dv v := qmap (algebraMap Q.k (Kv v))

/-- The embedding `G(k) → G_v`. -/
def toLoc (v : Place Q.k) : Q.G →* Q.Gv v := SL1.map (algebraMap Q.k (Kv v))

/-- `v ∈ Ram`: `D` ramifies at the finite place `v`. -/
def Ram (v : Place Q.k) : Prop :=
  Aniso (algebraMap Q.k (Kv v) Q.a) (algebraMap Q.k (Kv v) Q.b)

/-- `w ∈ Om`: `D` ramifies at the archimedean place `w`, that is, `w` is real and `a`, `b`
are negative at `w`. -/
def Om (w : InfinitePlace Q.k) : Prop :=
  w.IsReal ∧ (w.embedding Q.a).re < 0 ∧ (w.embedding Q.b).re < 0

/-- `Inf`, the archimedean places at which `D` splits. -/
abbrev Inf : Type := {w : InfinitePlace Q.k // ¬ Q.Om w}

instance : Fintype Q.Inf := @Subtype.fintype _ _ (Classical.decPred _) _

/-- The number `|Inf|` of archimedean places at which `D` splits. -/
def nInf : ℕ := Fintype.card Q.Inf

/-- `Inf` contains a real place. -/
def HasReal : Prop := ∃ w : Q.Inf, w.1.IsReal

/-- Conditions on the finite part `S` of the set of places: `S` avoids
`Ram`, the `S`-rank is at least two, and `S` is nonempty or `Inf` contains a real place. -/
def InScope (S : Finset (Place Q.k)) : Prop :=
  (∀ v ∈ S, ¬ Q.Ram v) ∧ 2 ≤ Q.nInf + S.card ∧ (S.Nonempty ∨ Q.HasReal)

/-- Minimal admissible sets of places. -/
def Reduced (S : Finset (Place Q.k)) : Prop :=
  (∀ v ∈ S, ¬ Q.Ram v) ∧
    ((Q.nInf ≤ 1 ∧ Q.nInf + S.card = 2) ∨ (2 ≤ Q.nInf ∧ Q.HasReal ∧ S.card = 0) ∨
      (2 ≤ Q.nInf ∧ ¬ Q.HasReal ∧ S.card = 1))

end Alg

end

end GapTheory.QF
