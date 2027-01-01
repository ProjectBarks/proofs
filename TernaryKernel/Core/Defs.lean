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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Defs

/-!
# Shared definitions for the congruence kernel of `SU₃`

Numbered lemmas, propositions and sections refer to `PROOF.md`.

The inner proof shows `Z.CSP`, the congruence subgroup property for `S = {∞, p}` and the
diagonal form `⟨1, b₁, b₂⟩` over `ℚ(√-δ)`. `Bridge` derives the main statement from it.

To keep `Completion` indexed by all places, `Z.Gv Z.p` is the trivial group; the genuine
local group at `p` is `Z.Gloc Z.p`.

Each statement in `CoreLib.Contract` is an implication from the statements it uses to the
statement it provides.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CoreLib

open NumberField IsDedekindDomain Filter TernaryKernel
open scoped Topology Matrix

noncomputable section

/-! ## Quadratic algebras and matrices -/

/-- `3 × 3` matrices. -/
abbrev M3 (R : Type) : Type := Matrix (Fin 3) (Fin 3) R

/-- `SL₃(R)`. -/
abbrev SL3 (R : Type) [CommRing R] : Type := Matrix.SpecialLinearGroup (Fin 3) R

/-- `R[√-δ]`, with coordinates `re + im √-δ`. -/
abbrev QA (R : Type) [CommRing R] (δ : ℕ) : Type := QuadraticAlgebra R (-(δ : R)) 0

/-- Conjugation. -/
def cjQ {R : Type} [CommRing R] {δ : ℕ} : QA R δ →+* QA R δ where
  toFun x := ⟨x.re, -x.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' _ _ := by ext <;> simp; ring
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp; ring

/-- `x ↦ x.re + x.im r`. -/
def evQ {R S : Type} [CommRing R] [CommRing S] {δ : ℕ} (f : R →+* S) (r : S) (x : QA R δ) : S :=
  f x.re + f x.im * r

/-- Change of coefficients. -/
def mapQ {R S : Type} [CommRing R] [CommRing S] {δ : ℕ} (f : R →+* S) : QA R δ →+* QA S δ where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- The Gram matrix `diag(1, b₁, b₂)`. -/
def gram {R : Type} [CommRing R] (b₁ b₂ : ℕ) : M3 R := Matrix.diagonal ![1, (b₁ : R), (b₂ : R)]

/-- `SU(⟨1, b₁, b₂⟩)` over `R`. -/
def SUq (R : Type) [CommRing R] (δ b₁ b₂ : ℕ) : Subgroup (SL3 (QA R δ)) := SU cjQ (gram b₁ b₂)

/-- The underlying matrix. -/
abbrev mat {R : Type} [CommRing R] {H : Subgroup (SL3 R)} (g : H) : M3 R := ((g : SL3 R) : M3 R)

theorem map_gram {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (b₁ b₂ : ℕ) :
    (gram b₁ b₂ : M3 R).map f = gram b₁ b₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gram]

/-- Change of coefficients on `SU`. -/
def mapSU {R S : Type} [CommRing R] [CommRing S] {δ b₁ b₂ : ℕ} (f : R →+* S) :
    SUq R δ b₁ b₂ →* SUq S δ b₁ b₂ :=
  ((Matrix.SpecialLinearGroup.map (mapQ f)).comp (SUq R δ b₁ b₂).subtype).codRestrict _ fun g ↦ by
    have h : (mat g)ᵀ * gram b₁ b₂ * (mat g).map cjQ = gram b₁ b₂ := g.2
    change ((mat g).map (mapQ f))ᵀ * gram b₁ b₂ * ((mat g).map (mapQ f)).map cjQ = gram b₁ b₂
    have e : ((mat g).map (mapQ f)).map cjQ = ((mat g).map cjQ).map (mapQ f) := by
      ext i j <;> simp [cjQ, mapQ]
    rw [e, ← Matrix.transpose_map, ← map_gram (mapQ (δ := δ) f), ← Matrix.map_mul,
      ← Matrix.map_mul, h]

/-- `c = diag(1, -1, -1)`. -/
def halfTurn {R : Type} [CommRing R] : M3 R := Matrix.diagonal ![1, -1, -1]

/-- `c` in the second basis. -/
def swapMat {R : Type} [CommRing R] : M3 R := !![0, 1, 0; 1, 0, 0; 0, 0, -1]

/-- `g` fixes `e₀`; for `g ∈ SU` this means `g ∈ H = SU(P)`. -/
def InH {R : Type} [CommRing R] (g : M3 R) : Prop := g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 2 0 = 0

/-- `x ∈ p^n ℤ_v`. -/
def VDeep (v : Place) (n : ℤ) (x : Kv v) : Prop := Valued.v x ≤ WithZero.exp (-n)

/-- `g ≡ 1 mod p^n`, entrywise. -/
def SLCong {v : Place} (n : ℕ) (g : SL3 (Kv v)) : Prop :=
  ∀ i j, VDeep v n ((g : M3 (Kv v)) i j - (1 : M3 (Kv v)) i j)

/-- `g = diag(d)`. -/
def IsDiag {R : Type} [CommRing R] (g : SL3 R) (d : Fin 3 → R) : Prop :=
  (g : M3 R) = Matrix.diagonal d

/-- `v` splits `ℚ(√-δ)`. -/
def SplitsQ (δ : ℕ) (v : Place) : Prop := ∃ r : Kv v, r * r = -(δ : Kv v)

/-- `x ∈ ℤ[1/p]`. -/
def PInt (p : ℕ) (x : ℚ) : Prop := ∃ (k : ℕ) (a : ℤ), (p : ℚ) ^ k * x = a

/-- Every entry of `g` lies in `ℤ[1/p][√-δ]`. -/
def MInt (p : ℕ) {δ : ℕ} (g : M3 (QA ℚ δ)) : Prop := ∀ i j, PInt p (g i j).re ∧ PInt p (g i j).im

/-! ## The setup -/

/-- The form `⟨1, b₁, b₂⟩` over `ℚ(√-δ)` and the inverted split prime `p`. -/
structure Setup where
  δ : ℕ
  b₁ : ℕ
  b₂ : ℕ
  p : Place
  pos : 0 < δ ∧ 0 < b₁ ∧ 0 < b₂
  splits : SplitsQ δ p
  /-- `Γ`, the stabilizer of `ℤ[1/p][√-δ]³`. -/
  Gam : Subgroup (SUq ℚ δ b₁ b₂)
  mem_Gam : ∀ g, g ∈ Gam ↔ MInt p.prime (mat g) ∧ MInt p.prime (mat g⁻¹)
  /-- The half-turn `c`. -/
  c : Gam
  c_eq : mat (c : SUq ℚ δ b₁ b₂) = halfTurn

namespace Setup

variable (Z : Setup)

/-- `K = ℚ(√-δ)`. -/
abbrev K : Type := QA ℚ Z.δ

/-- `G(ℚ)`. -/
abbrev G : Type := SUq ℚ Z.δ Z.b₁ Z.b₂

/-- `Γ`. -/
abbrev Gamma : Type := Z.Gam

/-- The underlying matrix of `Γ`. -/
abbrev elt (g : Z.Gamma) : M3 Z.K := mat (g : Z.G)

/-- `ζ(g) = h(g e₀, e₀)`. -/
def zeta (g : Z.G) : Z.K := mat g 0 0

/-- `K_v = ℚ_v[√-δ]`. -/
abbrev Kloc (v : Place) : Type := QA (Kv v) Z.δ

/-- The embedding `K → K_v`. -/
def loc (v : Place) : Z.K →+* Z.Kloc v := mapQ (algebraMap ℚ (Kv v))

/-- `G(ℚ_v)`, at every place. -/
abbrev Gloc (v : Place) : Subgroup (SL3 (Z.Kloc v)) := SUq (Kv v) Z.δ Z.b₁ Z.b₂

open Classical in
/-- The factor at `v` of `G(𝔸_{∞,p})`: `G(ℚ_v)` for `v ≠ p` and the trivial group at `p`. -/
def GvS (v : Place) : Subgroup (SL3 (Z.Kloc v)) := if v = Z.p then ⊥ else Z.Gloc v

/-- `G_v` for `v ≠ p`; trivial at `p`. -/
abbrev Gv (v : Place) : Type := Z.GvS v

theorem GvS_eq {v : Place} (h : v ≠ Z.p) : Z.GvS v = Z.Gloc v := ite_eq_right h

theorem GvS_p : Z.GvS Z.p = ⊥ := ite_eq_left rfl

/-- The underlying matrix of `G_v`. -/
abbrev lval {v : Place} (g : Z.Gv v) : M3 (Z.Kloc v) := mat g

open Classical in
/-- The map `G(ℚ) → G_v`; trivial at `p`. -/
def toLoc (v : Place) : Z.G →* Z.Gv v :=
  if h : v = Z.p then 1 else
    (MulEquiv.subgroupCongr (Z.GvS_eq h).symm).toMonoidHom.comp (mapSU (algebraMap ℚ (Kv v)))

/-- `x ∈ p^n ℤ_v[√-δ]`. -/
def InOv (v : Place) (n : ℕ) (x : Z.Kloc v) : Prop := VDeep v n x.re ∧ VDeep v n x.im

/-- `g ∈ K_v(n)`; for `n = 0` this is `K_v`. -/
def InK (v : Place) (n : ℕ) (g : Z.Gv v) : Prop :=
  ∀ i j, Z.InOv v n ((Z.lval g - 1) i j)

/-- `g ∈ K_v(ord_v n)`. -/
def InKn (v : Place) (n : ℕ) (g : Z.Gv v) : Prop := Z.InK v (n.factorization v.prime) g

/-- `g ≡ 1 mod n` outside `p`. -/
def InNO (n : ℕ) (g : Z.G) : Prop := ∀ v, Z.InKn v n (Z.toLoc v g)

/-- The congruence subgroup property. -/
def CSP : Prop := ∀ H : Subgroup Z.Gamma, H.FiniteIndex →
  ∃ n : ℕ, n ≠ 0 ∧ ∀ g : Z.Gamma, Z.InNO n g → g ∈ H

/-- A multiple of every exceptional prime. -/
def bad : ℕ := 2 * Z.δ * Z.b₁ * Z.b₂

/-- `v` is a good prime: odd, different from `p`, prime to `δ b₁ b₂`. Then `D` splits at `v`
and `ℤ_v[√-δ]³` is self-dual. -/
def GoodPl (v : Place) : Prop := v ≠ Z.p ∧ ¬ v.prime ∣ Z.bad

/-- `v` splits `K`. -/
def Spl (v : Place) : Prop := SplitsQ Z.δ v

/-- An admissible place: a good prime splitting `K`. -/
def Adm (v : Place) : Prop := Z.GoodPl v ∧ Z.Spl v

/-- The double coset `Γ_H g Γ_H`. -/
def orbit (g : Z.Gamma) : Set Z.Gamma :=
  {h | ∃ x y : Z.Gamma, InH (Z.elt x) ∧ InH (Z.elt y) ∧ h = x * g * y}

/-- `A = p^J`. -/
def A (J : ℕ) : ℕ := Z.p.prime ^ J

end Setup

/-- The norm of `x + y √-δ`. -/
def nm (δ : ℕ) (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + δ * z.2 ^ 2

/-- `z ≡ 1 mod p` and `nm z ≤ A²/4`. -/
def InDisc (δ p A : ℕ) (z : ℤ × ℤ) : Prop :=
  (p : ℤ) ∣ z.1 - 1 ∧ (p : ℤ) ∣ z.2 ∧ 4 * nm δ z ≤ (A : ℤ) ^ 2

/-- `ζ = (x + y √-δ)/A`. -/
def zetaOf (δ A : ℕ) (z : ℤ × ℤ) : QA ℚ δ := ⟨(z.1 : ℚ) / A, (z.2 : ℚ) / A⟩

/-- The values of `ζ` used at scale `J`. -/
def Setup.AdmZeta (Z : Setup) (J : ℕ) (ζ : Z.K) : Prop :=
  ∃ z : ℤ × ℤ, InDisc Z.δ Z.p.prime (Z.A J) z ∧ ζ = zetaOf Z.δ (Z.A J) z

/-! ## Local models and congruence subgroups -/

/-- The identification `G_v ≅ SL₃(ℚ_v)` induced by `√-δ ↦ r`. -/
structure MatModel (Z : Setup) (v : Place) where
  r : Kv v
  r_sq : r * r = -(Z.δ : Kv v)
  e : Z.Gv v ≃* SL3 (Kv v)
  e_eq : ∀ g i j, (e g : M3 (Kv v)) i j = evQ (RingHom.id _) r (Z.lval g i j)
  mem_K : ∀ n g, SLCong n (e g) ↔ Z.InK v n g

/-- Facts about places and congruence subgroups. -/
structure OrderApi (Z : Setup) : Prop where
  finite_bad : {v | ¬ Z.GoodPl v}.Finite
  infinite_adm : {v | Z.Adm v}.Infinite
  model : ∀ v, Z.Adm v → Nonempty (MatModel Z v)
  mem_gamma : ∀ g : Z.G, g ∈ Z.Gam ↔ ∀ v, Z.InK v 0 (Z.toLoc v g)
  /-- `K_v(n)` is a subgroup, normal in `K_v`, of finite index. -/
  subgroup : ∀ (v : Place) (n : ℕ), ∃ H : Subgroup (Z.Gv v), (∀ g, g ∈ H ↔ Z.InK v n g) ∧
    ∀ c g, Z.InK v 0 c → g ∈ H → c * g * c⁻¹ ∈ H
  anti : ∀ (v : Place) (m n : ℕ) (g : Z.Gv v), m ≤ n → Z.InK v n g → Z.InK v m g
  index : ∀ (v : Place) (n : ℕ), ∃ T : Finset (Z.Gv v), ∀ g, Z.InK v 0 g →
    ∃ c ∈ T, Z.InK v n (c⁻¹ * g)
  /-- `Γ(n)` is a normal subgroup of finite index. -/
  cong : ∀ n : ℕ, n ≠ 0 → ∃ H : Subgroup Z.Gamma, H.Normal ∧ H.FiniteIndex ∧
    ∀ g : Z.Gamma, g ∈ H ↔ Z.InNO n g

/-- Strong approximation: `G(ℚ)` is dense in `G(𝔸_{∞,p})`. -/
def StrongApprox (Z : Setup) : Prop :=
  ∀ (T : Finset Place) (g : ∀ v, Z.Gv v) (n : ℕ), n ≠ 0 →
    ∃ x : Z.G, (∀ v ∈ T, Z.InKn v n ((g v)⁻¹ * Z.toLoc v x)) ∧
      ∀ v ∉ T, Z.InK v 0 (Z.toLoc v x)

/-- No local group has a proper subgroup of finite index. -/
def LocSimple (Z : Setup) : Prop :=
  ∀ (v : Place) (H : Subgroup (Z.Gv v)), H.FiniteIndex → H = ⊤

/-- Every normal subgroup of a local group containing a noncentral element is the whole
group. -/
def LocNormal (Z : Setup) : Prop :=
  ∀ (v : Place) (H : Subgroup (Z.Gv v)), H.Normal → ∀ g ∈ H, g ∉ Subgroup.center (Z.Gv v) →
    H = ⊤

/-! ## The completion -/

/-- The arithmetic completion of `G(ℚ)` over `G(𝔸_{∞,p})`, the restricted product of the
`G_v` with respect to the `K_v`. -/
structure Completion (Z : Setup) where
  A : Type
  [grpA : Group A]
  [topA : TopologicalSpace A]
  [isTopA : IsTopologicalGroup A]
  comp : ∀ v : Place, A →* Z.Gv v
  incl : ∀ v : Place, Z.Gv v →* A
  comp_incl : ∀ v g, comp v (incl v g) = g
  comp_incl_ne : ∀ v w, w ≠ v → ∀ g, comp w (incl v g) = 1
  ext : ∀ x y : A, (∀ v, comp v x = comp v y) → x = y
  range : ∀ f : ∀ v, Z.Gv v,
    (∃ x : A, ∀ v, comp v x = f v) ↔ {v : Place | ¬ Z.InK v 0 (f v)}.Finite
  /-- The subgroups `K(n)` form a basis of neighbourhoods of `1`. -/
  basisA : ∀ U : Set A, U ∈ 𝓝 (1 : A) ↔
    ∃ n : ℕ, n ≠ 0 ∧ {x : A | ∀ v, Z.InKn v n (comp v x)} ⊆ U
  E : Type
  [grpE : Group E]
  [topE : TopologicalSpace E]
  [isTopE : IsTopologicalGroup E]
  [t2E : T2Space E]
  θ : E →* A
  continuous_θ : Continuous θ
  isOpenMap_θ : IsOpenMap θ
  surjective_θ : Function.Surjective θ
  ι : Z.G →* E
  θ_ι : ∀ g v, comp v (θ (ι g)) = Z.toLoc v g
  dense_ι : DenseRange ι
  compact : IsCompact {e : E | ∀ v, Z.InK v 0 (comp v (θ e))}
  basisE : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U
  universal : ∀ H : Subgroup Z.Gamma, H.FiniteIndex →
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ g : Z.Gamma, ι g ∈ U ↔ g ∈ H

attribute [instance] Completion.grpA Completion.topA Completion.isTopA Completion.grpE
  Completion.topE Completion.isTopE Completion.t2E

/-- The commutator `a b a⁻¹ b⁻¹`. -/
def commElt {G : Type} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

namespace Completion

variable {Z : Setup} (X : Completion Z)

/-- The congruence kernel. -/
abbrev C : Subgroup X.E := X.θ.ker

/-- `K(n)` in `G(𝔸_{∞,p})`. -/
def Kn (n : ℕ) : Set X.A := {x | ∀ v, Z.InKn v n (X.comp v x)}

/-- `θ⁻¹(K)`, the profinite completion of `Γ`. -/
def preK : Set X.E := X.θ ⁻¹' X.Kn 1

/-- The image of `g ∈ Γ`. -/
abbrev ofG (g : Z.Gamma) : X.E := X.ι g

/-- Conjugation on the kernel. -/
def cj (e : X.E) (c : X.C) : X.C := ⟨e * c * e⁻¹, X.θ.normal_ker.conj_mem _ c.2 e⟩

/-- `C = cl([C, C])`. -/
def TopPerfect : Prop := (commutator X.C).topologicalClosure = ⊤

/-- `N` is a closed subgroup of `C`, normal in `Ghat`. -/
def IsLayer (N : Subgroup X.E) : Prop := N ≤ X.C ∧ N.Normal ∧ IsClosed (N : Set X.E)

/-- `C/N` is central in `Ghat/N`. -/
def Central (N : Subgroup X.E) : Prop := ∀ c ∈ X.C, ∀ e : X.E, commElt e c ∈ N

/-- `v ∈ Z(C/N)`: `v` is admissible and every element of `G_v` has a lift centralizing
`C/N`. -/
def InZ (N : Subgroup X.E) (v : Place) : Prop :=
  Z.Adm v ∧ ∀ g : Z.Gv v, ∃ e : X.E, X.θ e = X.incl v g ∧ ∀ c ∈ X.C, commElt e c ∈ N

/-- Basic facts about the completion. -/
structure Api : Prop where
  mem_gamma : ∀ g : Z.G, g ∈ Z.Gam ↔ X.θ (X.ι g) ∈ X.Kn 1
  mem_cong : ∀ n : ℕ, n ≠ 0 → ∀ g : Z.Gamma, Z.InNO n g ↔ X.θ (X.ofG g) ∈ X.Kn n
  subgroup : ∀ n : ℕ, n ≠ 0 → ∃ H : Subgroup X.A, (H : Set X.A) = X.Kn n ∧
    IsOpen (H : Set X.A) ∧ ∀ c ∈ X.Kn 1, ∀ h ∈ H, c * h * c⁻¹ ∈ H
  dense : X.preK ⊆ closure (Set.range X.ofG)
  compact_C : IsCompact (X.C : Set X.E)
  closed_θ : IsClosedMap X.θ
  /-- Every neighbourhood of `1` contains all of `K` outside finitely many places. -/
  tail : ∀ U ∈ 𝓝 (1 : X.A), ∃ V₀ : Finset Place,
    ∀ x : X.A, (∀ v, Z.InK v 0 (X.comp v x) ∧ (v ∈ V₀ → X.comp v x = 1)) → x ∈ U
  commute : ∀ (v : Place) (g : Z.Gv v) (x : X.A), X.comp v x = 1 → Commute (X.incl v g) x

end Completion

/-- The completion exists and its kernel vanishes exactly when `Γ` has the congruence
subgroup property. -/
def GroupApi (Z : Setup) : Prop :=
  Nonempty (Completion Z) ∧ ∀ X : Completion Z, (X.C = ⊥ ↔ Z.CSP) ∧ X.Api

/-! ## Lemma 2 -/

/-- `G(ℚ)` has no proper normal subgroup of finite index. -/
def MP (Z : Setup) : Prop := ∀ N : Subgroup Z.G, N.Normal → N.FiniteIndex → N = ⊤

/-- `g ∈ K_v(n)` for every `v ∈ V`. -/
def DeepOn (Z : Setup) (V : Finset Place) (n : ℕ) (g : Z.G) : Prop :=
  ∀ v ∈ V, Z.InK v n (Z.toLoc v g)

/-- Every homomorphism to `𝔽_q` from a `V`-adic congruence subgroup of `G(ℚ)` vanishes on a
deeper one. -/
def SemiAb (Z : Setup) : Prop :=
  ∀ (V : Finset Place) (m q : ℕ), q.Prime → ∀ φ : Z.G → ZMod q,
    (∀ g h, DeepOn Z V m g → DeepOn Z V m h → φ (g * h) = φ g + φ h) →
    ∃ n : ℕ, ∀ g, DeepOn Z V n g → φ g = 0

/-- No nontrivial quotient of `C` is central: the metaplectic kernel vanishes. -/
def NoCentral (Z : Setup) : Prop :=
  ∀ (X : Completion Z) (N : Subgroup X.E), X.IsLayer N → X.Central N → N = X.C

/-- A noncentral quotient of `C` is moved by infinitely many admissible places. -/
def Moving (Z : Setup) : Prop :=
  ∀ (X : Completion Z) (N : Subgroup X.E), X.IsLayer N → ¬ X.Central N →
    {v : Place | Z.Adm v ∧ ¬ X.InZ N v}.Infinite

/-! ## Data and good elements -/

/-- A datum of Section 3, with the model at `v` in which good elements are read. -/
structure Datum (Z : Setup) where
  v : Place
  k0 : ℕ
  mfix : ℕ
  adm : Z.Adm v
  M : MatModel Z v
  k0_pos : 1 ≤ k0
  mfix_pos : mfix ≠ 0
  coprime : ¬ v.prime ∣ mfix

namespace Datum

variable {Z : Setup} (d : Datum Z)

/-- The image of `g` in the model at `v`. -/
def img (g : Z.Gamma) : SL3 (Kv d.v) := d.M.e (Z.toLoc d.v g)

/-- `Good`: `t = [g, c]` is `≡ 1 mod mfix` outside `v`, some `s ∈ Γ` commutes with `t`, and in
an integral frame `k` we have `c = swapMat`, `t = diag(l, l⁻¹, 1)` with `ord_v(l - 1) = k0`
and `s = diag(a, a, b)` with `1 ≤ ord_v(a/b - 1) < lv`. -/
def Good (lv : ℕ) : Set Z.Gamma :=
  {g | (∀ w, w ≠ d.v → Z.InKn w d.mfix (Z.toLoc w (commElt g Z.c : Z.Gamma))) ∧
    ∃ (s : Z.Gamma) (k : SL3 (Kv d.v)) (l a b : Kv d.v), Commute (commElt g Z.c) s ∧
      SLCong 0 k ∧ ((k⁻¹ * d.img Z.c * k : SL3 (Kv d.v)) : M3 (Kv d.v)) = swapMat ∧
      IsDiag (k⁻¹ * d.img (commElt g Z.c) * k) ![l, l⁻¹, 1] ∧
      VDeep d.v d.k0 (l - 1) ∧ ¬ VDeep d.v (d.k0 + 1) (l - 1) ∧
      IsDiag (k⁻¹ * d.img s * k) ![a, a, b] ∧
      VDeep d.v 1 (a / b - 1) ∧ ¬ VDeep d.v lv (a / b - 1)}

end Datum

/-! ## The criterion -/

/-- The mass of a set under a finitely supported measure. -/
def mass {Γ : Type*} (μ : Γ →₀ ℝ) (A : Set Γ) : ℝ :=
  open Classical in ∑ g ∈ μ.support, if g ∈ A then μ g else 0

/-- Upper equidistribution in finite quotients, with an error polynomial in `|Q|`. -/
def Equidistributes {Γ : Type} [Group Γ] (X : ℕ → ℝ) (μ : ℕ → Γ →₀ ℝ) : Prop :=
  ∃ (C₃ c₃ : ℝ) (a : ℕ), 0 < C₃ ∧ 0 < c₃ ∧ ∀ᶠ J : ℕ in atTop,
    ∀ (Q : Type) [Group Q] [Finite Q] (pr : Γ →* Q), Function.Surjective pr → ∀ Ev : Set Q,
      mass (μ J) (pr ⁻¹' Ev) ≤
        Nat.card Ev / Nat.card Q + C₃ * (Nat.card Q : ℝ) ^ a * X J ^ (-c₃)

/-- `good` is not covered by an exponentially small subset of a finite quotient with
`log |Q| ≤ L`. -/
def NoCover {Γ : Type} [Group Γ] (good : Set Γ) (L T : ℝ) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (pr : Γ →* Q), Function.Surjective pr → ∀ Inv : Set Q,
    Real.log (Nat.card Q) ≤ L → (Nat.card Inv : ℝ) ≤ Real.exp (-T) * Nat.card Q →
    ¬ good ⊆ pr ⁻¹' Inv

/-- **Proposition 11**. For large `T` there is a depth `lv > k0` with `C T ≤ v^lv` such
that `Good lv` is not covered in quotients with `log |Q| ≤ D (v^lv)^e`. `Good` grows with
`lv`. -/
def Supply (Z : Setup) : Prop :=
  ∀ (d : Datum Z) (C D : ℝ) (e : ℕ), ∀ᶠ T in atTop, ∃ lv : ℕ, d.k0 < lv ∧
    C * T ≤ (d.v.prime : ℝ) ^ lv ∧ NoCover (d.Good lv) (D * ((d.v.prime : ℝ) ^ lv) ^ e) T

/-! ## Counting -/

/-- `q ≡ ±1 mod v^j`. -/
def BadPrime (v j q : ℕ) : Prop :=
  ((v ^ j : ℕ) : ℤ) ∣ (q : ℤ) - 1 ∨ ((v ^ j : ℕ) : ℤ) ∣ (q : ℤ) + 1

/-- The fixed parameters of a family. `E` is a multiple of every prime that must not divide
`M = (A² - nm z)/D₀`; members lie in one class modulo `mod`. -/
structure Fam where
  δ : ℕ
  p : ℕ
  v : ℕ
  mod : ℕ
  D₀ : ℕ
  E : ℕ
  δ_pos : 0 < δ
  p_prime : p.Prime
  v_prime : v.Prime
  v_ne : v ≠ 2 ∧ v ≠ p ∧ ¬ v ∣ δ
  pos : mod ≠ 0 ∧ D₀ ≠ 0 ∧ E ≠ 0
  v_dvd : v ∣ D₀
  E_dvd : ∀ q : ℕ, q.Prime → q ∣ 2 * δ * p * v * mod * D₀ → q ∣ E

namespace Fam

variable (F : Fam)

/-- `A = p^J`. -/
def A (J : ℕ) : ℕ := F.p ^ J

/-- `z ≡ r mod mod`. -/
def Cong (r z : ℤ × ℤ) : Prop := (F.mod : ℤ) ∣ z.1 - r.1 ∧ (F.mod : ℤ) ∣ z.2 - r.2

/-- The class of `r` is usable at scale `J`. -/
def Ok (J : ℕ) (r : ℤ × ℤ) : Prop :=
  (F.p : ℤ) ∣ r.1 - 1 ∧ (F.p : ℤ) ∣ r.2 ∧ F.p ∣ F.mod ∧
    ∀ z, F.Cong r z → ∃ m : ℤ, (F.A J : ℤ) ^ 2 - nm F.δ z = F.D₀ * m ∧ IsCoprime m F.E

/-- `M = (A² - nm z)/D₀`. -/
def M (J : ℕ) (z : ℤ × ℤ) : ℕ := (((F.A J : ℤ) ^ 2 - nm F.δ z) / F.D₀).toNat

/-- `z` is a member of the family at scale `J` that is not bad for the exponent `j`. -/
def Member (J j : ℕ) (r z : ℤ × ℤ) : Prop :=
  F.Cong r z ∧ InDisc F.δ F.p (F.A J) z ∧ ∀ q ∈ (F.M J z).primeFactors, ¬ BadPrime F.v j q

end Fam

/-- **Proposition 10**: for an exponent `j ≥ 1` with `v^j = O(J^κ)` for any given `κ > 0`, every usable
class contains `≫ A²` members that are not bad. -/
def Count : Prop :=
  ∀ F : Fam, ∀ κ : ℝ, 0 < κ → ∃ (c C : ℝ), 0 < c ∧ ∀ᶠ J : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧
    (F.v : ℝ) ^ j ≤ C * (J : ℝ) ^ κ ∧ ∀ r, F.Ok J r →
      ∃ S : Finset (ℤ × ℤ), c * (F.A J : ℝ) ^ 2 ≤ S.card ∧ ∀ z ∈ S, F.Member J j r z

/-! ## Masses and the measure -/

/-- **Lemmas 3–5**: `≫ A⁴` good elements in distinct double cosets of `Γ_H`. -/
def Orbits (Z : Setup) : Prop :=
  ∀ d : Datum Z, ∀ κ : ℝ, 0 < κ → ∃ (c C : ℝ), 0 < c ∧ ∀ᶠ J : ℕ in atTop, ∃ (lv : ℕ) (R : Finset Z.Gamma),
    (d.v.prime : ℝ) ^ lv ≤ C * (J : ℝ) ^ κ ∧ c * (Z.A J : ℝ) ^ 4 ≤ R.card ∧
    (∀ g ∈ R, g ∈ d.Good lv ∧ Z.AdmZeta J (Z.zeta g)) ∧
    ∀ g ∈ R, ∀ g' ∈ R, g' ∈ Z.orbit g → g = g'

/-- **Lemmas 6, 7**: an equidistributing measure giving each double coset of `Γ_H` with
admissible `ζ` mass `≫ A⁻⁴`. -/
def Shell (Z : Setup) : Prop :=
  ∃ (μ : ℕ → Z.Gamma →₀ ℝ) (c : ℝ), 0 < c ∧ (∀ J g, 0 ≤ μ J g) ∧
    Equidistributes (fun J ↦ (Z.A J : ℝ)) μ ∧
    ∀ᶠ J : ℕ in atTop, ∀ g : Z.Gamma, Z.AdmZeta J (Z.zeta g) →
      c / (Z.A J : ℝ) ^ 4 ≤ mass (μ J) (Z.orbit g)

/-! ## Layers -/

/-- **Proposition 13.** The kernel is topologically perfect. -/
def AbelianLayers (Z : Setup) : Prop := ∀ X : Completion Z, X.TopPerfect

/-- **Section 9.** The kernel is trivial once it is topologically perfect. -/
def NonabelianLayers (Z : Setup) : Prop := ∀ X : Completion Z, X.TopPerfect → X.C = ⊥

/-! ## The parts of the proof -/

namespace Contract

/-- The facts used by every part working with the completion. -/
def Base (Z : Setup) : Prop := OrderApi Z ∧ StrongApprox Z ∧ CoreLib.GroupApi Z

def Orders : Prop := ∀ Z : Setup, OrderApi Z
def Approx : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z
def GroupApi : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → CoreLib.GroupApi Z
def LocSimple : Prop := ∀ Z : Setup, OrderApi Z → CoreLib.LocSimple Z
def LocNormal : Prop := ∀ Z : Setup, OrderApi Z → CoreLib.LocNormal Z
/-- The main statement follows from the congruence subgroup property of setups. -/
def Bridge : Prop :=
  (∀ Z : Setup, Base Z ∧ CoreLib.LocSimple Z ∧ Z.CSP) →
    _root_.TernaryKernel.Statement
def Count : Prop := CoreLib.Count
def Orbits : Prop := CoreLib.Count →
  ∀ Z : Setup, OrderApi Z → StrongApprox Z → CoreLib.Orbits Z
def Shell : Prop := ∀ Z : Setup, OrderApi Z → CoreLib.Shell Z
def Supply : Prop :=
  ∀ Z : Setup, OrderApi Z → CoreLib.Orbits Z → CoreLib.Shell Z → CoreLib.Supply Z
def MP : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → CoreLib.LocSimple Z →
  CoreLib.MP Z
def SemiAb : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → CoreLib.SemiAb Z
def NoCentral : Prop := ∀ Z : Setup, Base Z → CoreLib.LocSimple Z → CoreLib.MP Z →
  CoreLib.SemiAb Z → CoreLib.NoCentral Z
def Moving : Prop := ∀ Z : Setup, Base Z → CoreLib.LocSimple Z →
  CoreLib.LocNormal Z → CoreLib.MP Z →
  CoreLib.NoCentral Z → CoreLib.Moving Z
/-- The facts used in the exclusion of layers. -/
def LayerBase (Z : Setup) : Prop :=
  Base Z ∧ CoreLib.NoCentral Z ∧ CoreLib.Moving Z ∧ CoreLib.Supply Z
def Abelian : Prop := ∀ Z : Setup, LayerBase Z → AbelianLayers Z
def Nonabelian : Prop := ∀ Z : Setup, LayerBase Z → NonabelianLayers Z

end Contract

end

end CoreLib
