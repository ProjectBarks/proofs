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
# Definitions

The definitions used in the statement of `Challenge.lean`, repeated verbatim for the proof.
-/

@[expose] public section

section
open scoped Quaternion

namespace KernelCore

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

end

end KernelCore
end

namespace FunctionFieldKernel

open IsDedekindDomain KernelCore
open scoped WithZero Topology

noncomputable section

variable (F : Type) [Field F]

/-- The ring `F[T]`. -/
abbrev A : Type := Polynomial F

/-- The finite places of `k`. -/
abbrev Place : Type := HeightOneSpectrum (Polynomial F)

variable {F}

/-- The completion `k_v`. -/
abbrev Kv (v : Place F) : Type := v.adicCompletion (RatFunc F)

/-- The ring of integers `O_v` of `k_v`. -/
abbrev Ov (v : Place F) : Type := v.adicCompletionIntegers (RatFunc F)

variable (F) in
open Classical in
/-- The valuation at `∞`, with `ord_∞ = -deg`. -/
def vinf : Valuation (RatFunc F) ℤᵐ⁰ := RatFunc.inftyValuation F

variable (F) in
/-- The completion `k_∞ = F((1/T))`. -/
abbrev Kinf : Type := (vinf F).Completion

variable (F) in
/-- The embedding `k → k_∞`. -/
def toInf : RatFunc F →+* Kinf F :=
  (UniformSpace.Completion.coeRingHom : WithVal (vinf F) →+* Kinf F).comp
    (WithVal.equiv (vinf F)).symm.toRingHom

/-! ## A quaternion division algebra over `k` -/

variable (F) in
/-- A quaternion division algebra `(a, b)_k`. -/
structure Alg where
  a : RatFunc F
  b : RatFunc F
  aniso : Aniso a b

namespace Alg

variable (Q : Alg F)

/-- The algebra `D`. -/
abbrev D : Type := Quat Q.a Q.b

/-- The group `G(k) = SL₁(D)`. -/
abbrev G : Type := SL1 Q.a Q.b

/-- The local algebra `D_v`. -/
abbrev Dv (v : Place F) : Type :=
  Quat (algebraMap (RatFunc F) (Kv v) Q.a) (algebraMap (RatFunc F) (Kv v) Q.b)

/-- The local group `G_v`. -/
abbrev Gv (v : Place F) : Type :=
  SL1 (algebraMap (RatFunc F) (Kv v) Q.a) (algebraMap (RatFunc F) (Kv v) Q.b)

/-- The embedding `D → D_v`. -/
def loc (v : Place F) : Q.D →+* Q.Dv v := qmap (algebraMap (RatFunc F) (Kv v))

/-- The embedding `G(k) → G_v`. -/
def toLoc (v : Place F) : Q.G →* Q.Gv v := SL1.map (algebraMap (RatFunc F) (Kv v))

/-- `D` ramifies at the finite place `v`. -/
def Ram (v : Place F) : Prop :=
  Aniso (algebraMap (RatFunc F) (Kv v) Q.a) (algebraMap (RatFunc F) (Kv v) Q.b)

/-- `D` ramifies at `∞`. -/
def RamInf : Prop := Aniso (toInf F Q.a) (toInf F Q.b)

/-- The hypotheses on the finite part `S` of the set `{∞} ∪ S`: `D` splits at `∞`, `S` is
nonempty and `D` splits at every place of `S`. -/
def InScope (S : Finset (Place F)) : Prop :=
  ¬ Q.RamInf ∧ S.Nonempty ∧ ∀ v ∈ S, ¬ Q.Ram v

end Alg

/-! ## Orders, the group `Γ` and its congruence subgroups -/

section Defs

variable {a b : RatFunc F}

/-- An `F[T]`-order of `(a, b)_k`: a finitely generated subring spanning the algebra. -/
structure IsOrder (O : Submodule (A F) (Quat a b)) : Prop where
  fg : O.FG
  one_mem : (1 : Quat a b) ∈ O
  mul_mem : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O
  span : Submodule.span (RatFunc F) (O : Set (Quat a b)) = ⊤

/-- A maximal order. -/
def IsMaxOrder (O : Submodule (A F) (Quat a b)) : Prop := Maximal IsOrder O

variable (W : Set (Place F))

/-- `s ≠ 0` and every prime divisor of `s` lies in `W`. -/
def Supp (s : A F) : Prop := s ≠ 0 ∧ ∀ v : Place F, s ∈ v.asIdeal → v ∈ W

/-- Levels: nonzero ideals of `F[T]` prime to `W`. -/
abbrev Level : Type := {I : Ideal (A F) // I ≠ ⊥ ∧ ∀ v ∈ W, ¬ I ≤ v.asIdeal}

/-- The exponent of `v` in the ideal `I`. -/
def expo (v : Place F) (I : Ideal (A F)) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal

variable {W}

theorem supp_one : Supp W 1 :=
  ⟨one_ne_zero, fun v h => absurd ((Ideal.eq_top_iff_one _).2 h) v.isPrime.ne_top⟩

theorem Supp.mul {s t : A F} (hs : Supp W s) (ht : Supp W t) : Supp W (s * t) :=
  ⟨mul_ne_zero hs.1 ht.1, fun v h => (v.isPrime.mem_or_mem h).elim (hs.2 v) (ht.2 v)⟩

/-- `x` lies in the `W`-order `O ⊗ O_{k,W}`. -/
def InOS (O : Submodule (A F) (Quat a b)) (W : Set (Place F)) (x : Quat a b) : Prop :=
  ∃ s : A F, Supp W s ∧ s • x ∈ O

/-- `x` lies in `I (O ⊗ O_{k,W})`. -/
def InIOS (O : Submodule (A F) (Quat a b)) (W : Set (Place F)) (I : Ideal (A F))
    (x : Quat a b) : Prop :=
  ∃ s : A F, Supp W s ∧ s • x ∈ I • O

variable {O : Submodule (A F) (Quat a b)}

theorem InOS.mul (hO : IsOrder O) {x y : Quat a b} (hx : InOS O W x) (hy : InOS O W y) :
    InOS O W (x * y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  exact ⟨s * t, hs.mul ht, by rw [← smul_mul_smul_comm]; exact hO.mul_mem _ hx _ hy⟩

theorem InOS.mul_left (hO : IsOrder O) {I : Ideal (A F)} {x y : Quat a b} (hx : InOS O W x)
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

theorem InIOS.add {I : Ideal (A F)} {x y : Quat a b} (hx : InIOS O W I x)
    (hy : InIOS O W I y) : InIOS O W I (x + y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  refine ⟨s * t, hs.mul ht, ?_⟩
  rw [smul_add]
  refine add_mem ?_ ?_
  · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ hx
  · rw [mul_smul]; exact Submodule.smul_mem _ _ hy

theorem InIOS.neg {I : Ideal (A F)} {x : Quat a b} (hx : InIOS O W I x) : InIOS O W I (-x) := by
  obtain ⟨s, hs, hx⟩ := hx
  exact ⟨s, hs, by rw [smul_neg]; exact neg_mem hx⟩

/-- The group of norm-one units of `O ⊗ O_{k,W}`. Since orders are closed under
conjugation, the second condition is implied by the first. -/
def gammaW (hO : IsOrder O) (W : Set (Place F)) : Subgroup (SL1 a b) where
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
def congW (hO : IsOrder O) (W : Set (Place F)) (I : Ideal (A F)) : Subgroup (gammaW hO W) where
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

variable (F) in
/-- A quaternion division algebra `D` with a maximal `F[T]`-order `O` and the finite part
`S` of the set of places `{∞} ∪ S`. -/
structure Setup extends Alg F where
  O : Submodule (A F) (Quat a b)
  maxO : IsMaxOrder O
  S : Finset (Place F)

namespace Setup

variable (Z : Setup F)

theorem isOrder : IsOrder Z.O := Z.maxO.1

/-- The same algebra and order with another set of finite places. -/
def withS (S : Finset (Place F)) : Setup F := { Z with S := S }

/-- `x ∈ O_S`. -/
def InS (x : Z.D) : Prop := InOS Z.O (Z.S : Set (Place F)) x

/-- `Γ`, the norm-one elements of `O_S`. -/
def Gamma : Subgroup Z.G := gammaW Z.isOrder (Z.S : Set (Place F))

/-- Levels: nonzero ideals of `F[T]` prime to `S`. -/
abbrev Lev : Type := Level (Z.S : Set (Place F))

/-- The principal congruence subgroup `Γ(lev)`. -/
def cong (l : Z.Lev) : Subgroup Z.Gamma := congW Z.isOrder _ l.1

/-- The finite-index form of the congruence subgroup property. -/
def CSP : Prop := ∀ H : Subgroup Z.Gamma, H.FiniteIndex → ∃ l : Z.Lev, Z.cong l ≤ H

/-- The finite places outside `S`. -/
abbrev Out : Type := {v : Place F // v ∉ Z.S}

/-- The completion `O ⊗ O_v` of the order. -/
def Ocomp (v : Place F) : Submodule (Ov v) (Z.Dv v) :=
  Submodule.span (Ov v) (Z.loc v '' (Z.O : Set Z.D))

/-- `g ∈ K_v(n)`: `g ≡ 1` modulo `ϖ_v^n (O ⊗ O_v)`. For `n = 0` this is `K_v`. -/
def InK (v : Place F) (n : ℕ) (g : Z.Gv v) : Prop :=
  g.val - 1 ∈ (IsLocalRing.maximalIdeal (Ov v) ^ n) • Z.Ocomp v

/-- `g ∈ K_v(lev)`. -/
def InKl (v : Place F) (l : Z.Lev) (g : Z.Gv v) : Prop := Z.InK v (expo v l.1) g

end Setup

/-- The S-arithmetic completion of `G(k)` over the adelic group `G(A_S)`. -/
structure Completion (Z : Setup F) where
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
abbrev Completion.C {Z : Setup F} (X : Completion Z) : Subgroup X.E := X.θ.ker

/-- The finite-index form of the claim, with a principal level: every finite-index
subgroup of `Γ` contains `{g ∈ Γ | g - 1 ∈ c O_S}` for some nonzero `c ∈ F[T]` prime to
every place of `S`. -/
def Setup.CSPPrincipal (Z : Setup F) : Prop :=
  ∀ H : Subgroup Z.Gamma, H.FiniteIndex → ∃ c : A F, c ≠ 0 ∧ (∀ v ∈ Z.S, c ∉ v.asIdeal) ∧
    congW Z.isOrder (Z.S : Set (Place F)) (Ideal.span {c}) ≤ H

variable (F) in
/-- For every admissible setup over `F(T)`, the congruence kernel is trivial and every
finite-index subgroup of `Γ` contains a principal congruence subgroup. -/
def Holds : Prop :=
  ∀ Z : Setup F, Z.InScope Z.S → (∀ X : Completion Z, X.C = ⊥) ∧ Z.CSPPrincipal

/-! ## Witnesses -/

variable (F) in
/-- The witnesses over one field `F`. -/
structure WitnessAt : Prop where
  /-- Every four-dimensional central division algebra over `k` is some `(a, b)_k`. -/
  present : ∀ (B : Type) [DivisionRing B] [_root_.Algebra (RatFunc F) B]
    [_root_.Algebra.IsCentral (RatFunc F) B], Module.finrank (RatFunc F) B = 4 →
      ∃ a b : RatFunc F, Aniso a b ∧ Nonempty (B ≃ₐ[RatFunc F] Quat a b)
  /-- Every quaternion division algebra has a maximal order. -/
  order : ∀ Q : Alg F, ∃ O : Submodule (A F) Q.D, IsMaxOrder O
  /-- Every monic irreducible polynomial generates a finite place. -/
  place : ∀ P : A F, P.Monic → Irreducible P → ∃ v : Place F, v.asIdeal = Ideal.span {P}
  /-- A completion exists for every admissible setup. -/
  exists_completion : ∀ Z : Setup F, Z.InScope Z.S → Nonempty (Completion Z)
  /-- Any two completions are isomorphic over `G(k)` and over `G(A_S)`. -/
  unique : ∀ Z : Setup F, Z.InScope Z.S → ∀ (X Y : Completion Z), ∃ f : X.E ≃ₜ* Y.E,
    (∀ g, f (X.ι g) = Y.ι g) ∧ ∀ e v, Y.comp v (Y.θ (f e)) = X.comp v (X.θ e)
  /-- `Γ` has a proper subgroup of finite index. -/
  proper : ∀ Z : Setup F, Z.InScope Z.S → ∃ H : Subgroup Z.Gamma, H.FiniteIndex ∧ H ≠ ⊤
  /-- Every principal congruence subgroup of `Γ` is infinite. -/
  infinite : ∀ Z : Setup F, Z.InScope Z.S → ∀ l : Z.Lev, Infinite (Z.cong l)
  /-- There is an admissible setup with exactly one finite place. -/
  one : ∃ Z : Setup F, Z.InScope Z.S ∧ Z.S.card = 1
  /-- There is an admissible setup with two finite places. -/
  two : ∃ Z : Setup F, Z.InScope Z.S ∧ Z.S.card = 2

/-- **Main theorem.** For every odd prime `p` there is `Q₀` such that the conclusion holds
over `F(T)` for every finite field `F` of characteristic `p` whose cardinality `q`
satisfies `q > Q₀` and `q ≡ 1 mod 4`. Over each such field the definitions are also
shown not to be degenerate. -/
def Conclusion : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Finite F],
    ringChar F = p → Q₀ < Nat.card F → Nat.card F % 4 = 1 → Holds F ∧ WitnessAt F

/-- For every odd prime `p` there are arbitrarily large finite fields of characteristic
`p` with `q ≡ 1 mod 4`. -/
def FieldsExist : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ Q₀ : ℕ, ∃ (F : Type) (_ : Field F) (_ : Finite F),
    ringChar F = p ∧ Q₀ < Nat.card F ∧ Nat.card F % 4 = 1

end

end FunctionFieldKernel
