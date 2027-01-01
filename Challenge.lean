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

public import Mathlib

/-!
# The congruence subgroup property for quaternion division algebras

Let `D` be a quaternion division algebra over a number field `k` and `G = SL₁(D)` the group of
elements of reduced norm one. Let `S` be a finite set of places of `k` containing all
archimedean places, such that `D` splits at every finite place of `S` and at two or more places
of `S`, one of them finite or real. Then the congruence kernel of `G` for `S` is trivial, and
every subgroup of finite index in the S-arithmetic group `Γ` contains a principal congruence
subgroup.

J.-P. Serre asked in 1970 whether the congruence kernel of a simply connected simple group is
finite whenever the sum of the relative ranks at the places of `S` is at least two. The case of
an indefinite algebra over `ℚ` with one inverted prime is Y. Ihara's problem (Kourovka Notebook,
Problem 5.33). N. Avni and C. Meiri (2026) recorded the case of the Hamilton quaternions with two
inverted primes as open.

In the code below the field `S` holds only the finite places; all archimedean places are always
included. "Theorem 1" is `Conclusion` and "Reduction 2" is the reduction to the minimal
sets `Alg.Reduced`.

*References:*
- J.-P. Serre, *Le problème des groupes de congruence pour SL₂*, Ann. of Math. 92 (1970),
  489–527, p. 489, footnote 1. [JSTOR](https://www.jstor.org/stable/1970630)
- E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved problems in group theory. The Kourovka
  Notebook*, No. 21 (2026), Problem 5.33. [arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300v52)
- N. Avni and C. Meiri, *Conjugacy width in higher-rank arithmetic groups*, Proc. ICM 2026,
  vol. 3, 172–186, Conjecture 1.11. [SIAM](https://epubs.siam.org/doi/full/10.1137/25M1804352)
- G. Prasad and A. S. Rapinchuk, *Developments on the congruence subgroup problem after the work
  of Bass, Milnor and Serre*. [arXiv:0809.1622v2](https://arxiv.org/abs/0809.1622v2)
-/

@[expose] public section

section
/-!
## Quaternion division algebras over number fields

The algebra `(a, b)_k`, its reduced norm, the group `SL₁`, ramification at finite and
archimedean places, and the hypotheses of Theorem 1 on the finite part `S` of the set of
places. The full set of places of Theorem 1 is `S` together with all archimedean places.
-/

open NumberField IsDedekindDomain
open scoped Quaternion

namespace QuaternionKernel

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
structure SL1 where
  val : Quat a b
  norm_eq : nrd val = 1

@[ext] theorem SL1.ext {x y : SL1 a b} (h : x.val = y.val) : x = y :=
  SL1.casesOn (motive := fun x => ∀ y : SL1 a b, x.val = y.val → x = y) x
    (fun _ _ y h => SL1.casesOn (motive := fun y => _ = y.val → _ = y) y (fun _ _ h => by subst h; rfl) h) y h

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

/-- The hypotheses of Theorem 1 on the finite part `S` of the set of places: `S` avoids
`Ram`, the `S`-rank is at least two, and `S` is nonempty or `Inf` contains a real place. -/
def InScope (S : Finset (Place Q.k)) : Prop :=
  (∀ v ∈ S, ¬ Q.Ram v) ∧ 2 ≤ Q.nInf + S.card ∧ (S.Nonempty ∨ Q.HasReal)

/-- The minimal sets of Reduction 2. -/
def Reduced (S : Finset (Place Q.k)) : Prop :=
  (∀ v ∈ S, ¬ Q.Ram v) ∧
    ((Q.nInf ≤ 1 ∧ Q.nInf + S.card = 2) ∨ (2 ≤ Q.nInf ∧ Q.HasReal ∧ S.card = 0) ∨
      (2 ≤ Q.nInf ∧ ¬ Q.HasReal ∧ S.card = 1))

end Alg

end

end QuaternionKernel
end

section
/-!
## Orders, the group `Γ` and its congruence subgroups

A `Setup` is a quaternion division algebra with a maximal order `O` and a finite set `S`
of finite places. `Γ` is the group of norm-one units of `O_S = O ⊗ O_{k,S}`.
-/

open NumberField IsDedekindDomain

namespace QuaternionKernel

noncomputable section

section Defs

/-- Scalars from a subring act compatibly with multiplication. -/
instance towerQ {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {a b : F} :
    IsScalarTower R (Quat a b) (Quat a b) :=
  ⟨fun r x y => by
    simp only [smul_eq_mul]
    rw [Algebra.smul_def r x, Algebra.smul_def r (x * y), mul_assoc]⟩

instance commQ {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {a b : F} :
    SMulCommClass R (Quat a b) (Quat a b) :=
  ⟨fun r x y => by
    simp only [smul_eq_mul]
    rw [Algebra.smul_def r y, Algebra.smul_def r (x * y),
      ← mul_assoc, ← mul_assoc, Algebra.commutes r x]⟩

variable {k : Type} [Field k] [NumberField k] {a b : k}

/-- An `O_k`-order of `(a, b)_k`: a finitely generated subring spanning the algebra. -/
structure IsOrder (O : Submodule (𝓞 k) (Quat a b)) : Prop where
  fg : O.FG
  one_mem : (1 : Quat a b) ∈ O
  mul_mem : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O
  span : Submodule.span k (O : Set (Quat a b)) = ⊤

/-- A maximal order. -/
def IsMaxOrder (O : Submodule (𝓞 k) (Quat a b)) : Prop := Maximal IsOrder O

variable (W : Set (Place k))

/-- `s ≠ 0` and every prime divisor of `s` lies in `W`. -/
def Supp (s : 𝓞 k) : Prop := s ≠ 0 ∧ ∀ v : Place k, s ∈ v.asIdeal → v ∈ W

/-- Levels: nonzero ideals of `O_k` prime to `W`. -/
abbrev Level : Type := {I : Ideal (𝓞 k) // I ≠ ⊥ ∧ ∀ v ∈ W, ¬ I ≤ v.asIdeal}

/-- The exponent of `v` in the ideal `I`. -/
def expo (v : Place k) (I : Ideal (𝓞 k)) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal

variable {W}

theorem supp_one : Supp W 1 :=
  ⟨one_ne_zero, fun v h => absurd ((Ideal.eq_top_iff_one _).2 h) v.isPrime.ne_top⟩

theorem Supp.mul {s t : 𝓞 k} (hs : Supp W s) (ht : Supp W t) : Supp W (s * t) :=
  ⟨mul_ne_zero hs.1 ht.1, fun v h => (v.isPrime.mem_or_mem h).elim (hs.2 v) (ht.2 v)⟩

/-- `x` lies in the `W`-order `O ⊗ O_{k,W}`. -/
def InOS (O : Submodule (𝓞 k) (Quat a b)) (W : Set (Place k)) (x : Quat a b) : Prop :=
  ∃ s : 𝓞 k, Supp W s ∧ s • x ∈ O

/-- `x` lies in `I (O ⊗ O_{k,W})`. -/
def InIOS (O : Submodule (𝓞 k) (Quat a b)) (W : Set (Place k)) (I : Ideal (𝓞 k))
    (x : Quat a b) : Prop :=
  ∃ s : 𝓞 k, Supp W s ∧ s • x ∈ I • O

variable {O : Submodule (𝓞 k) (Quat a b)}

theorem InOS.mul (hO : IsOrder O) {x y : Quat a b} (hx : InOS O W x) (hy : InOS O W y) :
    InOS O W (x * y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  exact ⟨s * t, hs.mul ht, by rw [← smul_mul_smul_comm]; exact hO.mul_mem _ hx _ hy⟩

theorem InOS.mul_left (hO : IsOrder O) {I : Ideal (𝓞 k)} {x y : Quat a b} (hx : InOS O W x)
    (hy : InIOS O W I y) : InIOS O W I (x * y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  refine ⟨s * t, hs.mul ht, ?_⟩
  rw [← smul_mul_smul_comm]
  generalize s • x = x' at hx
  generalize t • y = y' at hy
  refine Submodule.smul_induction_on hy (fun r hr z hz => ?_) (fun z w hz hw => ?_)
  · rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr (hO.mul_mem _ hx _ hz)
  · rw [mul_add]; exact add_mem hz hw

theorem InIOS.add {I : Ideal (𝓞 k)} {x y : Quat a b} (hx : InIOS O W I x)
    (hy : InIOS O W I y) : InIOS O W I (x + y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  refine ⟨s * t, hs.mul ht, ?_⟩
  rw [smul_add]
  refine add_mem ?_ ?_
  · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ hx
  · rw [mul_smul]; exact Submodule.smul_mem _ _ hy

theorem InIOS.neg {I : Ideal (𝓞 k)} {x : Quat a b} (hx : InIOS O W I x) : InIOS O W I (-x) := by
  obtain ⟨s, hs, hx⟩ := hx
  exact ⟨s, hs, by rw [smul_neg]; exact neg_mem hx⟩

/-- The group of norm-one units of `O ⊗ O_{k,W}`. Since orders are closed under
conjugation, the second condition is implied by the first. -/
def gammaW (hO : IsOrder O) (W : Set (Place k)) : Subgroup (SL1 a b) where
  carrier := {g | InOS O W g.val ∧ InOS O W (star g.val)}
  one_mem' := by
    have h : InOS O W (1 : Quat a b) := ⟨1, supp_one, by rw [one_smul]; exact hO.one_mem⟩
    exact ⟨h, by rw [SL1.val_one, star_one]; exact h⟩
  mul_mem' hx hy := ⟨hx.1.mul hO hy.1, by
    rw [SL1.val_mul, star_mul]; exact hy.2.mul hO hx.2⟩
  inv_mem' hx := ⟨hx.2, by rw [SL1.val_inv, star_star]; exact hx.1⟩

theorem mem_gammaW (hO : IsOrder O) {g : SL1 a b} :
    g ∈ gammaW hO W ↔ InOS O W g.val ∧ InOS O W (star g.val) := Iff.rfl

/-- The principal congruence subgroup of level `I`. -/
def congW (hO : IsOrder O) (W : Set (Place k)) (I : Ideal (𝓞 k)) : Subgroup (gammaW hO W) where
  carrier := {g | InIOS O W I ((g : SL1 a b).val - 1)}
  one_mem' := ⟨1, supp_one, by simp⟩
  mul_mem' {g h} hg hh := by
    have e : ((g * h : gammaW hO W) : SL1 a b).val - 1 =
        (g : SL1 a b).val * ((h : SL1 a b).val - 1) + ((g : SL1 a b).val - 1) := by
      rw [Subgroup.coe_mul, SL1.val_mul, mul_sub, mul_one, sub_add_sub_cancel]
    change InIOS O W I _
    rw [e]; exact (g.2.1.mul_left hO hh).add hg
  inv_mem' {g} hg := by
    have e : ((g⁻¹ : gammaW hO W) : SL1 a b).val - 1 =
        -(((g⁻¹ : gammaW hO W) : SL1 a b).val * ((g : SL1 a b).val - 1)) := by
      rw [mul_sub, mul_one, ← SL1.val_mul, ← Subgroup.coe_mul, inv_mul_cancel,
        OneMemClass.coe_one, SL1.val_one, neg_sub]
    change InIOS O W I _
    rw [e]; exact ((g⁻¹).2.1.mul_left hO hg).neg

end Defs

/-- A quaternion division algebra `D` with a maximal order `O` and a finite set `S` of
finite places. -/
structure Setup extends Alg where
  O : Submodule (𝓞 k) (Quat a b)
  maxO : IsMaxOrder O
  S : Finset (Place k)

namespace Setup

variable (Z : Setup)

theorem isOrder : IsOrder Z.O := Z.maxO.1

/-- The same algebra and order with another set of finite places. -/
def withS (S : Finset (Place Z.k)) : Setup := { Z with S := S }

/-- `x ∈ O_S`. -/
def InS (x : Z.D) : Prop := InOS Z.O (Z.S : Set (Place Z.k)) x

/-- `Γ`, the norm-one elements of `O_S`. -/
def Gamma : Subgroup Z.G := gammaW Z.isOrder (Z.S : Set (Place Z.k))

/-- Levels: nonzero ideals of `O_k` prime to `S`. -/
abbrev Lev : Type := Level (Z.S : Set (Place Z.k))

/-- The principal congruence subgroup `Γ(lev)`. -/
def cong (l : Z.Lev) : Subgroup Z.Gamma := congW Z.isOrder _ l.1

/-- The finite-index form of the congruence subgroup property. -/
def CSP : Prop := ∀ H : Subgroup Z.Gamma, H.FiniteIndex → ∃ l : Z.Lev, Z.cong l ≤ H

/-- The finite places outside `S`. -/
abbrev Out : Type := {v : Place Z.k // v ∉ Z.S}

/-- The completion `O ⊗ O_v` of the order. -/
def Ocomp (v : Place Z.k) : Submodule (Ov v) (Z.Dv v) :=
  Submodule.span (Ov v) (Z.loc v '' (Z.O : Set Z.D))

/-- `g ∈ K_v(n)`: `g ≡ 1` modulo `ϖ_v^n (O ⊗ O_v)`. For `n = 0` this is `K_v`. -/
def InK (v : Place Z.k) (n : ℕ) (g : Z.Gv v) : Prop :=
  g.val - 1 ∈ (IsLocalRing.maximalIdeal (Ov v) ^ n) • Z.Ocomp v

/-- `g ∈ K_v(lev)`. -/
def InKl (v : Place Z.k) (l : Z.Lev) (g : Z.Gv v) : Prop := Z.InK v (expo v l.1) g

end Setup

end

end QuaternionKernel
end

section
/-!
## The adelic group, the S-arithmetic completion

`G(A_S)` is the restricted product of the local groups `G_v` over the finite places
`v ∉ S`, with respect to the groups `K_v`. `Ghat` is the completion of `G(k)` for the
topology having the finite-index subgroups of `Γ` as a basis of neighbourhoods of `1`.
Both enter through `Completion`, whose fields determine them up to unique isomorphism.
-/

open NumberField
open scoped Topology

namespace QuaternionKernel

noncomputable section

/-- The S-arithmetic completion of `G(k)` over the adelic group `G(A_S)`. -/
structure Completion (Z : Setup) where
  /-- The adelic group `G(A_S)`. -/
  A : Type
  [grpA : Group A]
  [topA : TopologicalSpace A]
  [isTopA : IsTopologicalGroup A]
  /-- The component at `v`. -/
  comp : ∀ v : Z.Out, A →* Z.Gv v.1
  /-- The inclusion of the factor `G_v`. -/
  incl : ∀ v : Z.Out, Z.Gv v.1 →* A
  comp_incl : ∀ v g, comp v (incl v g) = g
  comp_incl_ne : ∀ v w, w ≠ v → ∀ g, comp w (incl v g) = 1
  ext : ∀ x y : A, (∀ v, comp v x = comp v y) → x = y
  /-- `A` is the restricted product of the `G_v` with respect to the `K_v`. -/
  range : ∀ f : ∀ v : Z.Out, Z.Gv v.1,
    (∃ x : A, ∀ v, comp v x = f v) ↔ {v : Z.Out | ¬ Z.InK v.1 0 (f v)}.Finite
  /-- The principal congruence subgroups `K(lev)` form a basis of neighbourhoods of `1`. -/
  basisA : ∀ U : Set A, U ∈ 𝓝 (1 : A) ↔ ∃ l : Z.Lev, {x : A | ∀ v : Z.Out, Z.InKl v.1 l (comp v x)} ⊆ U
  /-- The S-arithmetic completion `Ghat`. -/
  E : Type
  [grpE : Group E]
  [topE : TopologicalSpace E]
  [isTopE : IsTopologicalGroup E]
  [t2E : T2Space E]
  /-- The projection `θ : Ghat → G(A_S)`. -/
  θ : E →* A
  continuous_θ : Continuous θ
  isOpenMap_θ : IsOpenMap θ
  surjective_θ : Function.Surjective θ
  /-- The embedding of `G(k)`. -/
  ι : Z.G →* E
  θ_ι : ∀ g v, comp v (θ (ι g)) = Z.toLoc v.1 g
  dense_ι : DenseRange ι
  /-- `θ⁻¹(K)` is compact. -/
  compact : IsCompact {e : E | ∀ v : Z.Out, Z.InK v.1 0 (comp v (θ e))}
  /-- Open subgroups form a basis of neighbourhoods of `1` in `Ghat`. -/
  basisE : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U
  /-- Every finite-index subgroup of `Γ` is open in the topology induced from `Ghat`. -/
  universal : ∀ H : Subgroup Z.Gamma, H.FiniteIndex →
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ g : Z.Gamma, ι g ∈ U ↔ g ∈ H

attribute [instance] Completion.grpA Completion.topA Completion.isTopA Completion.grpE
  Completion.topE Completion.isTopE Completion.t2E

/-- The congruence kernel `C = ker θ`. -/
abbrev Completion.C {Z : Setup} (X : Completion Z) : Subgroup X.E := X.θ.ker

end

end QuaternionKernel
end

section
/-!
## The conclusion and the witnesses
-/

open NumberField

namespace QuaternionKernel

/-- **Theorem 1.** For every quaternion division algebra over a number field, every maximal
order and every admissible set of places, the congruence kernel is trivial and every
finite-index subgroup of `Γ` contains a principal congruence subgroup. -/
def Conclusion : Prop :=
  ∀ Z : Setup, Z.InScope Z.S → (∀ X : Completion Z, X.C = ⊥) ∧ Z.CSP

/-- A completion exists for every admissible set of places. -/
def CompletionsExist : Prop := ∀ Z : Setup, Z.InScope Z.S → Nonempty (Completion Z)

/-- Any two completions are isomorphic over `G(k)` and over `G(A_S)`. -/
def CompletionsUnique : Prop :=
  ∀ (Z : Setup) (X Y : Completion Z), ∃ f : X.E ≃ₜ* Y.E, (∀ g, f (X.ι g) = Y.ι g) ∧
    ∀ e v, Y.comp v (Y.θ (f e)) = X.comp v (X.θ e)

/-- Every four-dimensional central division algebra over a number field is some `(a, b)_k`,
and every quaternion division algebra has a maximal order. -/
def AlgebrasCovered : Prop :=
  (∀ (k : Type) [Field k] [NumberField k] (B : Type) [DivisionRing B] [_root_.Algebra k B]
    [_root_.Algebra.IsCentral k B], Module.finrank k B = 4 →
      ∃ a b : k, Aniso a b ∧ Nonempty (B ≃ₐ[k] Quat a b)) ∧
    ∀ Q : Alg, ∃ O : Submodule (𝓞 Q.k) Q.D, IsMaxOrder O

/-- `Γ` has a proper subgroup of finite index. -/
def ProperSubgroup : Prop :=
  ∀ Z : Setup, Z.InScope Z.S → ∃ H : Subgroup Z.Gamma, H.FiniteIndex ∧ H ≠ ⊤

/-- Every principal congruence subgroup of `Γ` is infinite. -/
def InfiniteCong : Prop :=
  ∀ Z : Setup, Z.InScope Z.S → ∀ l : Z.Lev, Infinite (Z.cong l)

/-- Some admissible setup of the shape of Reduction 2 satisfies `P`. -/
def Instance (P : Setup → Prop) : Prop := ∃ Z : Setup, Z.InScope Z.S ∧ Z.Reduced Z.S ∧ P Z

/-- One instance of each main configuration, and some instance over every number field. -/
def Instances : Prop :=
  -- `D` ramifies at every archimedean place; two finite places.
  Instance (fun Z => Z.nInf = 0 ∧ Z.S.card = 2) ∧
  -- `D` splits at one archimedean place, which is real; one finite place.
  Instance (fun Z => Z.nInf = 1 ∧ Z.HasReal ∧ Z.S.card = 1) ∧
  -- `D` splits at one archimedean place, which is complex; one finite place.
  Instance (fun Z => Z.nInf = 1 ∧ ¬ Z.HasReal ∧ Z.S.card = 1) ∧
  -- `D` splits at two or more archimedean places, one of them real; no finite place.
  Instance (fun Z => 2 ≤ Z.nInf ∧ Z.HasReal ∧ Z.S.card = 0) ∧
  -- `D` splits at two or more archimedean places, all complex; one finite place.
  Instance (fun Z => 2 ≤ Z.nInf ∧ ¬ Z.HasReal ∧ Z.S.card = 1) ∧
  -- A dyadic finite place.
  Instance (fun Z => ∃ v ∈ Z.S, (2 : 𝓞 Z.k) ∈ v.asIdeal) ∧
  -- `-1` is a square in `k`.
  Instance (fun Z => IsSquare (-1 : Z.k)) ∧
  -- Every number field carries an instance.
  ∀ (k : Type) [Field k] [NumberField k], Instance fun Z => Nonempty (Z.k ≃+* k)

/-- The definitions are not degenerate. -/
def Witness : Prop :=
  AlgebrasCovered ∧ CompletionsExist ∧ CompletionsUnique ∧ ProperSubgroup ∧
    InfiniteCong ∧ Instances

end QuaternionKernel
end

namespace QuaternionKernel

/-- **The congruence subgroup property for `SL₁(D)`**, where `D` is a quaternion division algebra
over a number field. For every admissible set of places the congruence kernel is trivial and every
finite-index subgroup of `Γ` contains a principal congruence subgroup.

This answers Serre's question (Ann. of Math. 92 (1970), p. 489, footnote 1) for these groups,
except when `S` has only archimedean places and `D` splits only at complex ones. It covers the
finite-index case of Ihara's problem when `D` splits at the inverted prime. The second conjunct,
`Witness`, checks that the definitions are not degenerate. -/
theorem congruence_subgroup_property : Conclusion ∧ Witness := sorry

end QuaternionKernel
