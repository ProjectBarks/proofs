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

public import ThinPart.Quaternion.Defs.Basic

@[expose] public section

set_option linter.all false

/-!
# Orders, the group `Γ` and its congruence subgroups

A `Setup` is a quaternion division algebra with a maximal order `O` and a finite set `S`
of finite places. `Γ` is the group of norm-one units of `O_S = O ⊗ O_{k,S}`.
-/

open NumberField IsDedekindDomain

namespace GapTheory.QF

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
      rw [Subgroup.coe_mul, SL1.val_mul, mul_sub, mul_one]; abel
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

end GapTheory.QF
