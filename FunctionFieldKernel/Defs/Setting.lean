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

public import FunctionFieldKernel.Defs.Base

/-!
# The internal setting

`KernelCore.Alg`, `KernelCore.Setup` and `KernelCore.Completion` mirror the objects of the statement over a
bundled rational function field. `KernelCore.Quat`, `KernelCore.nrd`, `KernelCore.trd`, `KernelCore.qmap`,
`KernelCore.Aniso`, `KernelCore.SL1`, `KernelCore.towerQ` and `KernelCore.commQ` are shared with the statement.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

open IsDedekindDomain
open scoped Quaternion

namespace KernelCore

noncomputable section

/-- A quaternion division algebra `(a, b)_k` over a rational function field `k`. -/
structure Alg where
  k : Type
  [field : Field k]
  [nf : FFld k]
  [rat : RatF k]
  a : k
  b : k
  aniso : Aniso a b

attribute [instance] Alg.field Alg.nf Alg.rat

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

/-- The local algebra `D_∞`. -/
abbrev Dinf : Type := Quat (toInf Q.k Q.a) (toInf Q.k Q.b)

/-- The local group `G_∞`. -/
abbrev Ginf : Type := SL1 (toInf Q.k Q.a) (toInf Q.k Q.b)

/-- The embedding `D → D_∞`. -/
def locInf : Q.D →+* Q.Dinf := qmap (toInf Q.k)

/-- The embedding `G(k) → G_∞`. -/
def toLocInf : Q.G →* Q.Ginf := SL1.map (toInf Q.k)

/-- `D` ramifies at `∞`. -/
def RamInf : Prop := Aniso (toInf Q.k Q.a) (toInf Q.k Q.b)

/-- The hypotheses on the finite part `S` of the set of places `{∞} ∪ S`. -/
def InScope (S : Finset (Place Q.k)) : Prop :=
  ¬ Q.RamInf ∧ S.Nonempty ∧ ∀ v ∈ S, ¬ Q.Ram v

/-- The minimal sets of the reduction: `{∞, P}`. -/
def Reduced (S : Finset (Place Q.k)) : Prop :=
  ¬ Q.RamInf ∧ S.card = 1 ∧ ∀ v ∈ S, ¬ Q.Ram v

end Alg

section Defs

variable {k : Type} [Field k] [FFld k] {a b : k}

/-- An `O_k`-order of `(a, b)_k`: a finitely generated subring spanning the algebra. -/
structure IsOrder (O : Submodule (OInt k) (Quat a b)) : Prop where
  fg : O.FG
  one_mem : (1 : Quat a b) ∈ O
  mul_mem : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O
  span : Submodule.span k (O : Set (Quat a b)) = ⊤

/-- A maximal order. -/
def IsMaxOrder (O : Submodule (OInt k) (Quat a b)) : Prop := Maximal IsOrder O

variable (W : Set (Place k))

/-- `s ≠ 0` and every prime divisor of `s` lies in `W`. -/
def Supp (s : OInt k) : Prop := s ≠ 0 ∧ ∀ v : Place k, s ∈ v.asIdeal → v ∈ W

/-- Levels: nonzero ideals of `O_k` prime to `W`. -/
abbrev Level : Type := {I : Ideal (OInt k) // I ≠ ⊥ ∧ ∀ v ∈ W, ¬ I ≤ v.asIdeal}

/-- The exponent of `v` in the ideal `I`. -/
def expo (v : Place k) (I : Ideal (OInt k)) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal

variable {W}

theorem supp_one : Supp W 1 :=
  ⟨one_ne_zero, fun v h => absurd ((Ideal.eq_top_iff_one _).2 h) v.isPrime.ne_top⟩

theorem Supp.mul {s t : OInt k} (hs : Supp W s) (ht : Supp W t) : Supp W (s * t) :=
  ⟨mul_ne_zero hs.1 ht.1, fun v h => (v.isPrime.mem_or_mem h).elim (hs.2 v) (ht.2 v)⟩

/-- `x` lies in the `W`-order `O ⊗ O_{k,W}`. -/
def InOS (O : Submodule (OInt k) (Quat a b)) (W : Set (Place k)) (x : Quat a b) : Prop :=
  ∃ s : OInt k, Supp W s ∧ s • x ∈ O

/-- `x` lies in `I (O ⊗ O_{k,W})`. -/
def InIOS (O : Submodule (OInt k) (Quat a b)) (W : Set (Place k)) (I : Ideal (OInt k))
    (x : Quat a b) : Prop :=
  ∃ s : OInt k, Supp W s ∧ s • x ∈ I • O

variable {O : Submodule (OInt k) (Quat a b)}

theorem InOS.mul (hO : IsOrder O) {x y : Quat a b} (hx : InOS O W x) (hy : InOS O W y) :
    InOS O W (x * y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  exact ⟨s * t, hs.mul ht, by rw [← smul_mul_smul_comm]; exact hO.mul_mem _ hx _ hy⟩

theorem InOS.mul_left (hO : IsOrder O) {I : Ideal (OInt k)} {x y : Quat a b} (hx : InOS O W x)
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

theorem InIOS.add {I : Ideal (OInt k)} {x y : Quat a b} (hx : InIOS O W I x)
    (hy : InIOS O W I y) : InIOS O W I (x + y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  refine ⟨s * t, hs.mul ht, ?_⟩
  rw [smul_add]
  refine add_mem ?_ ?_
  · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ hx
  · rw [mul_smul]; exact Submodule.smul_mem _ _ hy

theorem InIOS.neg {I : Ideal (OInt k)} {x : Quat a b} (hx : InIOS O W I x) : InIOS O W I (-x) := by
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
def congW (hO : IsOrder O) (W : Set (Place k)) (I : Ideal (OInt k)) : Subgroup (gammaW hO W) where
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
  O : Submodule (OInt k) (Quat a b)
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

open scoped Topology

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

/-- The conclusion over every rational function field. -/
def Conclusion : Prop :=
  ∀ Z : Setup, Z.InScope Z.S → (∀ X : Completion Z, X.C = ⊥) ∧ Z.CSP

/-- A completion exists for every admissible set of places. -/
def CompletionsExist : Prop := ∀ Z : Setup, Z.InScope Z.S → Nonempty (Completion Z)

/-- Any two completions are isomorphic over `G(k)` and over `G(A_S)`. -/
def CompletionsUnique : Prop :=
  ∀ (Z : Setup) (X Y : Completion Z), ∃ f : X.E ≃ₜ* Y.E, (∀ g, f (X.ι g) = Y.ι g) ∧
    ∀ e v, Y.comp v (Y.θ (f e)) = X.comp v (X.θ e)

/-- Every four-dimensional central division algebra is some `(a, b)_k`, and every
quaternion division algebra has a maximal order. -/
def AlgebrasCovered : Prop :=
  (∀ (k : Type) [Field k] [FFld k] [RatF k] (B : Type) [DivisionRing B] [_root_.Algebra k B]
    [_root_.Algebra.IsCentral k B], Module.finrank k B = 4 →
      ∃ a b : k, Aniso a b ∧ Nonempty (B ≃ₐ[k] Quat a b)) ∧
    ∀ Q : Alg, ∃ O : Submodule (OInt Q.k) Q.D, IsMaxOrder O

/-- `Γ` has a proper subgroup of finite index. -/
def ProperSubgroup : Prop :=
  ∀ Z : Setup, Z.InScope Z.S → ∃ H : Subgroup Z.Gamma, H.FiniteIndex ∧ H ≠ ⊤

/-- Every principal congruence subgroup of `Γ` is infinite. -/
def InfiniteCong : Prop :=
  ∀ Z : Setup, Z.InScope Z.S → ∀ l : Z.Lev, Infinite (Z.cong l)

/-- Over every rational function field there are admissible setups with one and with two
finite places. -/
def Instances : Prop :=
  ∀ (k : Type) [Field k] [FFld k] [RatF k], ∀ n : ℕ, n = 1 ∨ n = 2 →
    ∃ (a b : k) (_ : Aniso a b) (O : Submodule (OInt k) (Quat a b)) (_ : IsMaxOrder O)
      (S : Finset (Place k)), S.card = n ∧
        (Alg.InScope { k := k, a := a, b := b, aniso := ‹_› } S)

/-- The definitions are not degenerate. -/
def Witness : Prop :=
  AlgebrasCovered ∧ CompletionsExist ∧ CompletionsUnique ∧ ProperSubgroup ∧
    InfiniteCong ∧ Instances

end

end KernelCore
