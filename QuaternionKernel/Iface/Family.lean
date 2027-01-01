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

public import QuaternionKernel.Iface.Arith

/-!
# Shared vocabulary for Section 3 and Lemma 15

`Defect` is the fixed data chosen by `orbits`. `Fixed` is the fixed data of Section 3,
built on top of it by `squares`.
-/

@[expose] public section

open NumberField IsDedekindDomain

namespace QuaternionKernel

noncomputable section

/-! ## Shallow and good elements -/

/-- `s` is shallow at `v`. -/
def Shallow {Z : Setup} (v : Place Z.k) (s : Z.Gamma) : Prop := ShallowTr v (s : Z.G).tr

/-- GoodSet elements of level `l`. -/
def GoodSet {Z : Setup} (Qv : Finset (Place Z.k)) (l : Z.Lev) : Set Z.Gamma :=
  {t | t ∈ Z.cong l ∧ ∃ s : Z.Gamma, t * s = s * t ∧ ∃ v ∈ Qv, Shallow v s}

/-! ## The family -/

/-- `A` is supported on `S` and `c` is prime to `S`. -/
def FamParams (Z : Setup) (A c : 𝓞 Z.k) : Prop :=
  Supp (Z.S : Set (Place Z.k)) A ∧ c ≠ 0 ∧ ∀ v ∈ Z.S, c ∉ v.asIdeal

/-- The signs of `F` at the real places. -/
def FamSigns (Z : Setup) (F : Z.k) : Prop :=
  ∀ w : InfinitePlace Z.k, w.IsReal →
    (Z.Om w → (w.embedding F).re < 0) ∧ (¬ Z.Om w → 0 < (w.embedding F).re)

/-- Every place of `Qv` divides `c` and splits in `k(√F)`. -/
def FamSplits {k : Type} [Field k] [NumberField k] (Qv : Finset (Place k)) (A c z : 𝓞 k) :
    Prop :=
  ∀ v ∈ Qv, c ∈ v.asIdeal ∧ UnitSq v (radF A c z)

/-! ## The defect of the embeddings -/

/-- The fixed defect of the embeddings of Lemma 15: a set `E` of odd places outside `S`
and a nonzero `m₀` supported on `E`. -/
structure Defect (Z : Setup) where
  E : Finset (Place Z.k)
  m₀ : 𝓞 Z.k
  E_spec : ∀ q ∈ E, q ∉ Z.S ∧ OddRes q
  supp : Supp (E : Set (Place Z.k)) m₀
  /-- An odd exponent carrying every norm-one S-unit into `O_{k,S} + m₀ O_{L,S}`. -/
  e : ℕ
  odd : Odd e

namespace Defect

variable {Z : Setup} (δ : Defect Z)

/-- Every place of `E` divides `F` exactly once. -/
def Fits (F : 𝓞 Z.k) : Prop := ∀ q ∈ δ.E, OrdOne q F

/-- `x + y√F` is a norm-one S-unit lying in `O_{k,S} + m₀ O_{L,S}`. -/
def DeepUnit (F x y : Z.k) : Prop :=
  SUnit Z.S F x y ∧ ∀ q ∈ δ.E, OrdGe q (ordv q δ.m₀) y

/-- The embedding `√F ↦ r` carries `m₀ O_L` into `O`. -/
def Embeds (F : Z.k) (r : Z.D) : Prop :=
  IsRoot Z.toAlg F r ∧ ∀ x y : Z.k, QInt F x y → δ.m₀ • qelt Z.toAlg r x y ∈ Z.O

/-- The `e`-th power of every norm-one S-unit lies in `O_{k,S} + m₀ O_{L,S}`. -/
def Deepens : Prop :=
  ∀ F : 𝓞 Z.k, δ.Fits F → ∀ x y : Z.k, SUnit Z.S F x y →
    δ.DeepUnit F (qpow (F : Z.k) (x, y) δ.e).1 (qpow (F : Z.k) (x, y) δ.e).2

/-- **Lemma 15.** At least `κ |Cl(L)|` embeddings, pairwise inequivalent under the
stabilizer of `O` in `Γ`. -/
def ManyOrbits : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ F : 𝓞 Z.k, Embeddable Z.toAlg F → δ.Fits F →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra Z.k L], IsQuad (F : Z.k) L →
      ∃ P : Finset Z.D, κ * classNumber L ≤ P.card ∧ (∀ r ∈ P, δ.Embeds F r) ∧
        ∀ r ∈ P, ∀ r' ∈ P, ∀ g : Z.Gamma, (g : Z.G).val ∈ Z.O →
          (g : Z.G).val * r * star (g : Z.G).val = r' → r = r'

end Defect

/-! ## Fixed data of Section 3 -/

/-- `b` represents a class of the Selmer group `B₀`. -/
def InB₀ {k : Type} [Field k] [NumberField k] (T₀ : Finset (Place k)) (b : k) : Prop :=
  b ≠ 0 ∧ ∀ q ∉ T₀, Even (ordv q b)

/-- The fixed places of Section 3. -/
structure Fixed (Z : Setup) where
  δ : Defect Z
  /-- The fixed set `T₀`. -/
  T₀ : Finset (Place Z.k)
  /-- The prime factors of `q₀`. -/
  q₀ : Finset (Place Z.k)
  S_sub : Z.S ⊆ T₀
  q₀_sub : ∀ q ∈ q₀, q ∈ T₀ ∧ q ∉ Z.S
  E_sub : δ.E ⊆ q₀
  ram_sub : ∀ q, Z.Ram q → q ∈ q₀
  /-- `T₀` contains the primes above 2 and 3, hence every prime of norm below 5. -/
  small : ∀ q : Place Z.k, (6 : 𝓞 Z.k) ∈ q.asIdeal → q ∈ T₀
  /-- The place `q_*`. -/
  star_mem : IsSquare (-1 : Z.k) ∨ ∃ q ∈ q₀, OddRes q ∧ ¬ ResSq q (-1)
  /-- The places of `T₀` generate the class group. -/
  partner : ∀ e : Ideal (𝓞 Z.k), e ≠ ⊥ →
    ∃ r : Ideal (𝓞 Z.k), SuppOn T₀ r ∧ ∃ b : 𝓞 Z.k, e * r = Ideal.span {b}
  /-- Generators of `B₀`. -/
  r : ℕ
  basis : Fin r → 𝓞 Z.k
  basis_supp : ∀ i, Supp (T₀ : Set (Place Z.k)) (basis i)
  basis_span : ∀ b : Z.k, InB₀ T₀ b →
    ∃ I : Finset (Fin r), IsSquare (b * ((∏ i ∈ I, basis i : 𝓞 Z.k) : Z.k))

namespace Fixed

variable {Z : Setup} (B : Fixed Z)

/-- `[b]`, the part of `(b)` outside `T₀`. -/
def cls (b : 𝓞 Z.k) : Ideal (𝓞 Z.k) := outIdl B.T₀ b

/-- Admissible places. -/
def Adm (v : Place Z.k) : Prop := v ∉ B.T₀ ∧ ResSq v (-1)

/-- An admissible set of `m` places. -/
def AdmSet (m : ℕ) (Qv : Finset (Place Z.k)) : Prop :=
  Qv.card = m ∧ (∀ v ∈ Qv, B.Adm v) ∧
    ∀ b : Z.k, InB₀ B.T₀ b → ¬ IsSquare b → ¬ IsSquare (-b) → ∃ v ∈ Qv, ¬ SqAt v b

/-- `I` is nonzero and prime to `T₀ ∪ Qv`. -/
def PrimeTQ (Qv : Finset (Place Z.k)) (I : Ideal (𝓞 Z.k)) : Prop :=
  PrimeTo B.T₀ I ∧ PrimeTo Qv I

/-- `Det(e) = 0`. -/
def InD₀ (Qv : Finset (Place Z.k)) (e : Ideal (𝓞 Z.k)) : Prop :=
  ∃ b : Z.k, b ≠ 0 ∧ (∀ v ∈ Qv, SqAt v b) ∧
    ∀ q ∉ B.T₀, Even (ordv q b - (expo q e : ℤ))

/-- The pair `(z, h)` is clean for `Qv`. -/
def Clean (Qv : Finset (Place Z.k)) (z h : 𝓞 Z.k) : Prop :=
  ∀ e : Ideal (𝓞 Z.k), e ∣ B.cls (z * h) → B.InD₀ Qv e →
    e = 1 ∨ e = B.cls z ∨ e = B.cls h ∨ e = B.cls (z * h)

/-- `(z) = q₀ [z]` and `(h) = [h]`. -/
def Shaped (A c z : 𝓞 Z.k) : Prop :=
  z ≠ 0 ∧ Ideal.span {z} = prodV B.q₀ * B.cls z ∧ PrimeTo B.T₀ (Ideal.span {famH A c z})

/-- A member of the family. -/
structure Member (A c z : 𝓞 Z.k) : Prop where
  params : FamParams Z A c
  shaped : B.Shaped A c z
  sqfree : Squarefree (B.cls (radF A c z))
  nontriv : B.cls (radF A c z) ≠ 1
  splitS : ∀ v ∈ Z.S, LocSq v (radF A c z)
  signs : FamSigns Z (radF A c z)

/-- **Lemma 5.** A clean member of the family has a norm-one S-unit in
`O_{k,S} + m₀ O_{L,S}` with shallow trace at some place of `Qv`. -/
def ShallowUnit : Prop :=
  B.δ.Deepens → ∀ m Qv, B.AdmSet m Qv → ∀ A c z, B.Member A c z → FamSplits Qv A c z →
    B.Clean Qv z (famH A c z) →
      ∃ x y : Z.k, ∃ v ∈ Qv, B.δ.DeepUnit (radF A c z) x y ∧ ShallowTr v (2 * x)

end Fixed

/-! ## Detectors -/

/-- `a` is a unit modulo `V`. -/
def UnitMod {k : Type} [Field k] [NumberField k] (V : Ideal (𝓞 k)) (a : 𝓞 k) : Prop :=
  ∀ v : Place k, V ≤ v.asIdeal → a ∉ v.asIdeal

/-- A homomorphism `det` from the ideals prime to `excl` to a finite group `G`, induced on
principal ideals by a surjective character `chi` modulo `V`. -/
structure Detector {k : Type} [Field k] [NumberField k] (excl : Finset (Place k)) where
  G : Type
  [grp : AddCommGroup G]
  [fin : Fintype G]
  two : ∀ x : G, x + x = 0
  V : Ideal (𝓞 k)
  V_supp : SuppOn excl V
  det : Ideal (𝓞 k) → G
  det_mul : ∀ a b, PrimeTo excl a → PrimeTo excl b → det (a * b) = det a + det b
  chi : 𝓞 k → G
  chi_mul : ∀ a b, UnitMod V a → UnitMod V b → chi (a * b) = chi a + chi b
  chi_congr : ∀ a b, UnitMod V a → a - b ∈ V → chi a = chi b
  chi_surj : ∀ x : G, ∃ a : 𝓞 k, UnitMod V a ∧ chi a = x
  det_span : ∀ b : 𝓞 k, PrimeTo excl (Ideal.span {b}) → det (Ideal.span {b}) = chi b

attribute [instance] Detector.grp Detector.fin

/-- The detector attached to an admissible set. -/
structure Fixed.Det {Z : Setup} (B : Fixed Z) (Qv : Finset (Place Z.k)) where
  excl : Finset (Place Z.k)
  mem_excl : ∀ v, v ∈ excl ↔ v ∈ B.T₀ ∨ v ∈ Qv
  D : Detector excl
  V_eq : D.V = prodV Qv
  card : 2 ^ Qv.card ≤ 2 ^ B.r * Fintype.card D.G
  det_zero : ∀ e, PrimeTo excl e → (D.det e = 0 ↔ B.InD₀ Qv e)
  det_cls : ∀ b : 𝓞 Z.k, b ≠ 0 → (∀ v ∈ Qv, b ∉ v.asIdeal) → D.det (B.cls b) = D.chi b
  det_cof : ∀ A c z : 𝓞 Z.k, FamParams Z A c → B.Shaped A c z → (∀ v ∈ Qv, c ∈ v.asIdeal) →
    D.det (B.cls (famH A c z)) = 0

/-- What `squares` provides for one choice of fixed data. -/
def Fixed.Api {Z : Setup} (B : Fixed Z) : Prop :=
  B.ShallowUnit ∧ ∀ m Qv, B.AdmSet m Qv → Nonempty (B.Det Qv)

/-- What `orbits` provides for one choice of the defect. -/
def Defect.Api {Z : Setup} (δ : Defect Z) : Prop := δ.Deepens ∧ δ.ManyOrbits

end

end QuaternionKernel
