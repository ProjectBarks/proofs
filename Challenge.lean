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
# Stretch factors from Penner's construction for bi-Perron numbers

Fried asked in 1985 (Problem 2) whether every algebraic unit `λ > 1` whose Galois conjugates lie
in the annulus `{1/λ ≤ |z| ≤ λ}`, with at most one on either boundary, has a power that is the
stretch factor of a pseudo-Anosov homeomorphism. Such numbers are now called bi-Perron numbers.

Pankau, and then Liechti and Pankau, answered the question affirmatively when all conjugates
are real or lie on the unit circle, using Thurston's construction. Shin and Strenner proved that
no power of a pseudo-Anosov map whose stretch factor has a conjugate on the unit circle arises
from Penner's construction, and wrote that they did not know whether there are other
obstructions.

The main theorem `offCircle_iff_pennerPower` shows that for stretch factors, up to taking powers
and with the surface free to vary, there are none: a bi-Perron number has a power realized by
Penner's construction exactly when no conjugate lies on the unit circle. Combined with the theorem of Liechti and Pankau, this answers Fried's
question for every bi-Perron number except those with both a conjugate on the unit circle and a
conjugate outside `ℝ ∪ S¹`. Further consequences realize every real number field as a trace
field and answer the first part of Question 4.2(1) of Yazdi on the Perron–Frobenius degree.

All surfaces are closed and orientable. Pseudo-Anosov maps are defined as affine automorphisms
of half-translation structures. The labels Theorem A, Corollaries B, C, D and Remark 6.2 are
those used inside this development.

*References:*
- D. Fried, *Growth rate of surface homeomorphisms and flow equivalence*, Ergodic Theory Dynam.
  Systems 5 (1985), 539–563. [doi:10.1017/S0143385700003151](https://doi.org/10.1017/S0143385700003151)
- R. C. Penner, *A construction of pseudo-Anosov homeomorphisms*, Trans. Amer. Math. Soc. 310
  (1988), 179–197.
- A. Fathi, *Démonstration d'un théorème de Penner sur la composition des twists de Dehn*,
  Bull. Soc. Math. France 120 (1992), 467–484.
- W. P. Thurston, *On the geometry and dynamics of diffeomorphisms of surfaces*, Bull. Amer.
  Math. Soc. 19 (1988), 417–431.
- H. Shin and B. Strenner, *Pseudo-Anosov mapping classes not arising from Penner's
  construction*, Geom. Topol. 19 (2015), 3645–3656. [arXiv:1410.6974](https://arxiv.org/abs/1410.6974)
- J. Pankau, *Salem number stretch factors and totally real fields arising from Thurston's
  construction*, Geom. Topol. 24 (2020), 1695–1716. [arXiv:1711.06374](https://arxiv.org/abs/1711.06374)
- L. Liechti and J. Pankau, *The geometry of bi-Perron numbers with real or unimodular Galois
  conjugates*, Int. Math. Res. Not. 2022, no. 23, 18526–18540.
  [arXiv:2009.03647](https://arxiv.org/abs/2009.03647)
- M. Yazdi, *Lower bound for the Perron–Frobenius degrees of Perron numbers*, Ergodic Theory
  Dynam. Systems 41 (2021), 1264–1280. [arXiv:1711.06885](https://arxiv.org/abs/1711.06885)
- D. Margalit, *Problems, questions, and conjectures about mapping class groups*, Proc. Sympos.
  Pure Math. 102 (2019), 157–186. [arXiv:1806.08773](https://arxiv.org/abs/1806.08773)
- B. Strenner, *Algebraic degrees of pseudo-Anosov stretch factors*, Geom. Funct. Anal. 27
  (2017), 1497–1539. [arXiv:1506.06412](https://arxiv.org/abs/1506.06412)
- K. Calta and J. Smillie, *Algebraically periodic translation surfaces*,
  [arXiv:math/0703567](https://arxiv.org/abs/math/0703567)
- K. Calta and T. A. Schmidt, *Infinitely many lattice surfaces with special pseudo-Anosov maps*,
  J. Mod. Dyn. 7 (2013), 239–254. [arXiv:1210.1293](https://arxiv.org/abs/1210.1293)
- B. Strenner, *Lifts of pseudo-Anosov homeomorphisms of nonorientable surfaces have vanishing
  SAF invariant*, Math. Res. Lett. 25 (2018), 677–685. [arXiv:1604.05614](https://arxiv.org/abs/1604.05614)
-/

@[expose] public section

namespace Fried

section
open Polynomial

/-! ### Bi-Perron numbers -/

/-- `z` is a Galois conjugate of `lam` over `ℚ` (including `lam` itself). -/
def IsConj (lam : ℝ) (z : ℂ) : Prop := aeval z (minpoly ℚ lam) = 0

/-- A bi-Perron number, as in Liechti–Pankau, arXiv:2009.03647, §1: a real algebraic unit
`lam > 1` all of whose Galois conjugates have modulus in `(1/lam, lam)`, except `lam` itself
and possibly one of `±1/lam`. This expresses the condition in Problem 2 of Fried (1985). -/
def IsBiPerron (lam : ℝ) : Prop :=
  1 < lam ∧ IsIntegral ℤ lam ∧ IsIntegral ℤ lam⁻¹ ∧
    ∀ z : ℂ, IsConj lam z → z ≠ (lam : ℂ) →
      z = ((lam⁻¹ : ℝ) : ℂ) ∨ z = ((-lam⁻¹ : ℝ) : ℂ) ∨ (lam⁻¹ < ‖z‖ ∧ ‖z‖ < lam)

/-- No Galois conjugate lies on the unit circle. -/
def OffCircle (lam : ℝ) : Prop := ∀ z : ℂ, IsConj lam z → ‖z‖ ≠ 1

/-- Every Galois conjugate is real or lies on the unit circle. -/
def RealOrCircle (lam : ℝ) : Prop := ∀ z : ℂ, IsConj lam z → z.im = 0 ∨ ‖z‖ = 1

open Classical in
/-- `μ(lam)`: `lam ^ 2` when `-1/lam` is a conjugate of `lam`, else `lam`. -/
noncomputable def mu (lam : ℝ) : ℝ := if IsConj lam ((-lam⁻¹ : ℝ) : ℂ) then lam ^ 2 else lam

/-- The algebraic degree over `ℚ`. -/
noncomputable def degree (lam : ℝ) : ℕ := (minpoly ℚ lam).natDegree

/-- The trace field `ℚ(lam + 1/lam)` of a stretch factor `lam` (Strenner, arXiv:1506.06412, §1). -/
noncomputable def traceField (lam : ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {lam + lam⁻¹}

/-- `ρ` is the spectral radius of the real matrix `M`: an eigenvalue of largest modulus. -/
def IsSpectralRadius {V : Type} [Fintype V] (M : Matrix V V ℝ) (ρ : ℝ) : Prop :=
  (∃ w : V → ℝ, w ≠ 0 ∧ M.mulVec w = ρ • w) ∧
    ∀ (z : ℂ) (y : V → ℂ), y ≠ 0 → (M.map (fun x : ℝ => (x : ℂ))).mulVec y = z • y → ‖z‖ ≤ ρ

/-- There is a nonnegative integral aperiodic (primitive) matrix of size `n` with spectral
radius `ρ`, in the sense of Yazdi, arXiv:1711.06885, §1. -/
def HasPFMatrix (ρ : ℝ) (n : ℕ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℕ, 0 < n ∧ (∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (M ^ k) i j) ∧
    IsSpectralRadius (M.map (fun a : ℕ => (a : ℝ))) ρ

/-- No nonnegative integral aperiodic matrix of size at most `N` has spectral radius `ρ`.
When some such matrix exists, as it does for every stretch factor (Fried 1985, p. 543; not
proved here), this says that the Perron–Frobenius degree of `ρ`, the least size of such a
matrix (Yazdi, arXiv:1711.06885, §1), exceeds `N`. -/
def PFDegreeGt (ρ : ℝ) (N : ℕ) : Prop := ∀ n ≤ N, ¬ HasPFMatrix ρ n

end

section
open Set Filter Topology

/-! ### The plane and linear maps -/

/-- The coordinate plane. -/
abbrev Plane := ℝ × ℝ

/-- A real `2 × 2` matrix, acting on the plane. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- The action of a matrix on the plane. -/
def act (M : Mat2) (p : Plane) : Plane := (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)

/-- `diag(λ, 1/λ)`. -/
noncomputable def stretch (lam : ℝ) : Mat2 := !![lam, 0; 0, lam⁻¹]

/-- Near `p`, the map `g` is `q ↦ M q + c`. -/
def AffineNear (g : Plane → Plane) (M : Mat2) (p : Plane) : Prop :=
  ∃ c : Plane, ∀ᶠ q in 𝓝 p, g q = act M q + c

/-! ### Orientation -/

/-- The unit circle run once counterclockwise for `t ∈ [0, 1]`. -/
noncomputable def unitLoop (t : ℝ) : Plane := (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))

/-- The loop `γ` on `[0, 1]` winds once counterclockwise around `0`: it is homotopic in the
punctured plane to the counterclockwise unit circle. -/
def WindsOnce (γ : ℝ → Plane) : Prop :=
  ∃ H : ℝ × ℝ → Plane, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ≠ 0) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = unitLoop t) ∧ ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ t

/-- The (injective, continuous) map `g` on `U` preserves orientation at `p`: some circle about
`p` bounding a disc in `U` is sent to a loop winding once counterclockwise about `g p`. -/
def OrientationPreservingAt (g : Plane → Plane) (U : Set Plane) (p : Plane) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ v : Plane, v.1 ^ 2 + v.2 ^ 2 ≤ r ^ 2 → p + v ∈ U) ∧
    WindsOnce fun t => g (p + r • unitLoop t) - g p

/-- A chart on a surface. -/
abbrev Chart (X : Type) [TopologicalSpace X] := OpenPartialHomeomorph X Plane

/-- The transition from chart `e` to chart `e'` preserves orientation at `x`. -/
def ChartsAgreeAt {X : Type} [TopologicalSpace X] (e e' : Chart X) (x : X) : Prop :=
  OrientationPreservingAt (fun p => e' (e.symm p)) {p | p ∈ e.target ∧ e.symm p ∈ e'.source} (e x)

/-! ### Surfaces -/

/-- A closed connected oriented topological surface. The orientation is an atlas with
orientation-preserving transitions covering all but finitely many points. -/
structure Surface where
  carrier : Type
  [top : TopologicalSpace carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  [t2 : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  locallyEuclidean : ∀ x : carrier, ∃ e : Chart carrier, x ∈ e.source
  atlas : Set (Chart carrier)
  atlas_finite_compl : {x | ∀ e ∈ atlas, x ∉ e.source}.Finite
  atlas_oriented : ∀ e ∈ atlas, ∀ e' ∈ atlas, ∀ x ∈ e.source ∩ e'.source, ChartsAgreeAt e e' x

attribute [instance] Surface.top Surface.compact Surface.connected Surface.t2
  Surface.secondCountable

instance : CoeSort Surface Type := ⟨Surface.carrier⟩

/-- The parametrization `g : U → S` of an open piece of the plane is compatible with the
orientation of `S` at `p`. -/
def Surface.PositiveAt (S : Surface) (g : Plane → S) (U : Set Plane) (p : Plane) : Prop :=
  ∃ e ∈ S.atlas, g p ∈ e.source ∧
    OrientationPreservingAt (fun q => e (g q)) {q | q ∈ U ∧ g q ∈ e.source} p

/-- `f` as a continuous map. -/
def toC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) : C(X, Y) := ⟨f, f.continuous⟩

/-- Homotopic homeomorphisms. -/
def Homotopic {S : Surface} (f g : S ≃ₜ S) : Prop := (toC f).Homotopic (toC g)

/-- The `n`-th power of a homeomorphism. -/
def hpow {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) : ℕ → X ≃ₜ X
  | 0 => Homeomorph.refl X
  | n + 1 => (hpow f n).trans f

/-- The composite of a list of homeomorphisms, the first acting first. -/
def hcomp {X : Type} [TopologicalSpace X] (l : List (X ≃ₜ X)) : X ≃ₜ X :=
  l.foldl (fun g h => g.trans h) (Homeomorph.refl X)

/-! ### Half-translation structures and pseudo-Anosov maps -/

/-- Complex numbers as points of the plane. -/
def ofC (z : ℂ) : Plane := (z.re, z.im)

/-- Near `x`, chart `e'` is `±e + c`. -/
def HalfTransNear {X : Type} [TopologicalSpace X] (e e' : Chart X) (x : X) : Prop :=
  AffineNear (fun p => e' (e.symm p)) 1 (e x) ∨ AffineNear (fun p => e' (e.symm p)) (-1) (e x)

/-- `s` is a cone point with `k` prongs (cone angle `kπ`) for the flat atlas `A`.
In a topological chart `e` centered at `s`, written through `z ↦ exp z`, the flat coordinates
are locally `± L (exp (k z / 2)) + c`, that is `± L (w ^ (k/2)) + c`, for a fixed linear `L`
of positive determinant. -/
def IsConePoint {X : Type} [TopologicalSpace X] (A : Set (Chart X)) (s : X) (k : ℕ) : Prop :=
  ∃ (e : Chart X) (R : ℝ) (L : Mat2), s ∈ e.source ∧ e s = 0 ∧ 0 < L.det ∧
    (∀ w : ℂ, ‖w‖ < Real.exp R → ofC w ∈ e.target) ∧
    ∀ z : ℂ, z.re < R → ∃ c ∈ A, e.symm (ofC (Complex.exp z)) ∈ c.source ∧
      ∃ (ε : ℝ) (t : Plane), (ε = 1 ∨ ε = -1) ∧ ∀ᶠ z' in 𝓝 z,
        c (e.symm (ofC (Complex.exp z'))) = ε • act L (ofC (Complex.exp ((k : ℂ) / 2 * z'))) + t

/-- A half-translation structure: equivalently, a transverse pair of singular measured
foliations (horizontal and vertical leaves, measured by `|dy|` and `|dx|`). -/
structure FlatStructure (S : Surface) where
  sing : Set S
  sing_finite : sing.Finite
  atlas : Set (Chart S)
  atlas_sub : ∀ c ∈ atlas, c.source ⊆ singᶜ
  atlas_cover : ∀ x ∉ sing, ∃ c ∈ atlas, x ∈ c.source
  atlas_compat : ∀ c ∈ atlas, ∀ c' ∈ atlas, ∀ x ∈ c.source ∩ c'.source, HalfTransNear c c' x
  cone : ∀ s ∈ sing, ∃ k, 2 ≤ k ∧ IsConePoint atlas s k
  oriented : ∃ c ∈ atlas, ∃ p ∈ c.target, S.PositiveAt c.symm c.target p

/-- All transitions are translations: both foliations are orientable. -/
def FlatStructure.IsTranslation {S : Surface} (F : FlatStructure S) : Prop :=
  ∀ c ∈ F.atlas, ∀ c' ∈ F.atlas, ∀ x ∈ c.source ∩ c'.source,
    AffineNear (fun p => c' (c.symm p)) 1 (c x)

/-- `f` is affine for `F` with derivative `M` or `-M`. -/
def FlatStructure.IsAffine {S : Surface} (F : FlatStructure S) (f : S ≃ₜ S) (M : Mat2) : Prop :=
  ∀ x ∉ F.sing, f x ∉ F.sing → ∃ c ∈ F.atlas, ∃ c' ∈ F.atlas, x ∈ c.source ∧ f x ∈ c'.source ∧
    (AffineNear (fun p => c' (f (c.symm p))) M (c x) ∨
      AffineNear (fun p => c' (f (c.symm p))) (-M) (c x))

/-- `f` is a pseudo-Anosov homeomorphism with stretch factor `lam`: an affine automorphism of a
half-translation structure with derivative `±diag(lam, 1/lam)` (compare Thurston 1988, p. 430). It preserves orientation, since
the structure is oriented compatibly with `S` and the derivative has determinant `1`. -/
def IsPseudoAnosov {S : Surface} (f : S ≃ₜ S) (lam : ℝ) : Prop :=
  1 < lam ∧ ∃ F : FlatStructure S, F.IsAffine f (stretch lam)

/-- The same, with orientable invariant foliations. -/
def IsPseudoAnosovOrientable {S : Surface} (f : S ≃ₜ S) (lam : ℝ) : Prop :=
  1 < lam ∧ ∃ F : FlatStructure S, F.IsTranslation ∧ F.IsAffine f (stretch lam)

/-- `lam` is the stretch factor of some pseudo-Anosov homeomorphism of some closed orientable
surface. -/
def IsStretchFactor (lam : ℝ) : Prop := ∃ (S : Surface) (f : S ≃ₜ S), IsPseudoAnosov f lam

/-! ### Curves -/

/-- A closed curve. -/
abbrev Loop (X : Type) [TopologicalSpace X] := C(UnitAddCircle, X)

/-- The reversed curve. -/
def Loop.rev {X : Type} [TopologicalSpace X] (c : Loop X) : Loop X :=
  c.comp ⟨Neg.neg, continuous_neg⟩

/-- An essential simple closed curve. -/
def IsEssential {X : Type} [TopologicalSpace X] (c : Loop X) : Prop :=
  Function.Injective c ∧ ¬ c.Nullhomotopic

/-- Same unoriented free homotopy class. -/
def SameClass {X : Type} [TopologicalSpace X] (c d : Loop X) : Prop :=
  c.Homotopic d ∨ c.Homotopic (Loop.rev d)

/-- The number of crossings of two parametrized curves. -/
noncomputable def crossings {X : Type} [TopologicalSpace X] (c d : Loop X) : ℕ∞ :=
  {st : UnitAddCircle × UnitAddCircle | c st.1 = d st.2}.encard

/-- Geometric intersection number of the class of `c` with the fixed curve `d`: the least number
of crossings of `d` by a curve freely homotopic to `c`. When `d` is an essential simple closed
curve this is the usual geometric intersection number. -/
noncomputable def intersectionNumber {X : Type} [TopologicalSpace X] (c d : Loop X) : ℕ∞ :=
  ⨅ (c' : Loop X) (_ : c.Homotopic c'), crossings c' d

/-- Every component of the complement of `K` is an open disc. -/
def Fills {X : Type} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ x ∉ K, Nonempty (connectedComponentIn Kᶜ x ≃ₜ Metric.ball (0 : ℂ) 1)

/-- Two multicurves `A`, `B` in minimal position whose union fills `S`. As in Shin–Strenner,
arXiv:1410.6974, §1, on a closed surface. Parallel curves in one multicurve are not excluded. -/
structure FillingPair (S : Surface) (A B : Type) where
  curve : A ⊕ B → Loop S
  finite : Finite (A ⊕ B)
  essential : ∀ v, IsEssential (curve v)
  disjoint : ∀ v w, v ≠ w → v.isLeft = w.isLeft → Disjoint (range (curve v)) (range (curve w))
  minimal : ∀ a b, crossings (curve (.inl a)) (curve (.inr b)) ≠ ⊤ ∧
    crossings (curve (.inl a)) (curve (.inr b)) = intersectionNumber (curve (.inl a)) (curve (.inr b))
  fills : Fills (⋃ v, range (curve v))

/-! ### Dehn twists -/

/-- The closed strip covering the annulus. -/
def strip : Set Plane := {p | p.2 ∈ Icc (0 : ℝ) 1}

/-- The open strip covering the interior of the annulus. -/
def openStrip : Set Plane := {p | p.2 ∈ Ioo (0 : ℝ) 1}

/-- An embedded oriented annulus, parametrized by `(θ, t) ∈ ℝ/ℤ × [0, 1]`. The interior is
embedded; the two boundary circles may touch, as for a cylinder of a flat surface. -/
structure Annulus (S : Surface) where
  param : Plane → S
  periodic : ∀ p ∈ strip, param (p.1 + 1, p.2) = param p
  continuousOn : ContinuousOn param strip
  injOn : ∀ p ∈ openStrip, ∀ q ∈ openStrip, param p = param q → p.2 = q.2 ∧ ∃ n : ℤ, q.1 = p.1 + n
  isOpen_image : ∀ U ⊆ openStrip, IsOpen U → IsOpen (param '' U)
  core : Loop S
  core_eq : ∀ θ : ℝ, core θ = param (θ, 1 / 2)
  oriented : ∃ p ∈ openStrip, S.PositiveAt param openStrip p

/-- `f` is a Dehn twist about `c`, positive (`(θ, t) ↦ (θ + t, t)` up to the profile `τ`) or
negative (`(θ, t) ↦ (θ - t, t)`), supported in an annulus about `c`. -/
def IsDehnTwist {S : Surface} (c : Loop S) (pos : Bool) (f : S ≃ₜ S) : Prop :=
  ∃ (N : Annulus S) (τ : ℝ → ℝ), SameClass c N.core ∧ range c ⊆ N.param '' strip ∧
    ContinuousOn τ (Icc 0 1) ∧ τ 0 = 0 ∧ τ 1 = (if pos then 1 else -1) ∧
    (∀ p ∈ strip, f (N.param p) = N.param (p.1 + τ p.2, p.2)) ∧
    ∀ x ∉ N.param '' openStrip, f x = x

/-! ### Penner's construction -/

/-- Penner's construction (1988, Theorem 3.1): a product of positive twists about `A` and negative twists
about `B` using every curve. -/
structure PennerMap (S : Surface) (A B : Type) extends FillingPair S A B where
  twist : A ⊕ B → S ≃ₜ S
  isTwist : ∀ v, IsDehnTwist (curve v) v.isLeft (twist v)
  word : List (A ⊕ B)
  covers : ∀ v, v ∈ word

/-- The product of the twists, the first letter acting first. -/
def PennerMap.prod {S : Surface} {A B : Type} (P : PennerMap S A B) : S ≃ₜ S :=
  hcomp (P.word.map P.twist)

/-- `f` arises from Penner's construction: it is homotopic to such a product of twists. -/
def ArisesFromPenner {S : Surface} (f : S ≃ₜ S) : Prop :=
  ∃ (a b : ℕ) (P : PennerMap S (Fin a) (Fin b)), Homotopic f P.prod

/-! ### Genus -/

/-- The loop `γ` in `ℝ/ℤ` has winding number `n`. -/
def HasWinding (γ : Loop UnitAddCircle) (n : ℤ) : Prop :=
  ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧ (∀ t : ℝ, (ℓ t : UnitAddCircle) = γ t) ∧ ℓ 1 = ℓ 0 + n

/-- Genus at least `2`: four classes in `H¹(S; ℤ)` and four loops with invertible pairing
matrix, so the first Betti number is at least `4`. -/
def GenusAtLeastTwo (S : Surface) : Prop :=
  ∃ (φ : Fin 4 → C(S, UnitAddCircle)) (γ : Fin 4 → Loop S) (W : Matrix (Fin 4) (Fin 4) ℤ),
    (∀ i j, HasWinding ((φ i).comp (γ j)) (W i j)) ∧ W.det ≠ 0

/-! ### Conditions on stretch factors -/

/-- Some power of `lam` is the stretch factor of a pseudo-Anosov
homeomorphism of a closed orientable surface that arises from Penner's construction. -/
def PennerPower (lam : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ (S : Surface) (f : S ≃ₜ S), IsPseudoAnosov f (lam ^ k) ∧ ArisesFromPenner f

/-- On some surface of genus at least `2` there is a pseudo-Anosov homeomorphism `f` with
stretch factor `mu lam` such that some power `f ^ m`, `m ≥ 1`, arises from Penner's
construction. -/
def RootOfPenner (lam : ℝ) : Prop :=
  ∃ (S : Surface) (m : ℕ) (f : S ≃ₜ S), GenusAtLeastTwo S ∧ 1 ≤ m ∧
    IsPseudoAnosov f (mu lam) ∧ ArisesFromPenner (hpow f m)

/-- Some power of `lam` is a stretch factor. -/
def StretchPower (lam : ℝ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ IsStretchFactor (lam ^ k)

/-! ### Surfaces glued from parallelograms -/

noncomputable section

/-- One cell per crossing. The right side of `q` is glued to the left side of `right q`, the
top side of `q` to the bottom side of `up q`, by translations. Cycles of `right` are the rows
(curves of `A`), cycles of `up` the columns (curves of `B`). -/
structure Gluing (A B Q : Type) where
  finite : Finite Q
  row : Q → A
  col : Q → B
  right : Equiv.Perm Q
  up : Equiv.Perm Q
  sameCycle_right : ∀ q q', right.SameCycle q q' ↔ row q = row q'
  sameCycle_up : ∀ q q', up.SameCycle q q' ↔ col q = col q'
  row_surj : Function.Surjective row
  col_surj : Function.Surjective col
  nonempty : Nonempty Q
  connected : ∀ q q', Relation.ReflTransGen (fun x y => right x = y ∨ up x = y) q q'

/-- The closed unit square. -/
def unitSq : Set Plane := Icc 0 1 ×ˢ Icc 0 1

/-- The open unit square. -/
def openSq : Set Plane := Ioo 0 1 ×ˢ Ioo 0 1

namespace Gluing
variable {A B Q : Type} (G : Gluing A B Q)

/-- The generating identifications of boundary points. -/
inductive Glue : Q × Plane → Q × Plane → Prop
  | right (q : Q) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : Glue (q, (1, y)) (G.right q, (0, y))
  | up (q : Q) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Glue (q, (x, 1)) (G.up q, (x, 0))

/-- Flat shapes of the cells: cell `q` is the parallelogram spanned by `ex (col q)` (its bottom
side) and `ey (row q)` (its left side). Rectangles have `ex b = (w b, 0)`, `ey a = (0, h a)`. -/
structure Shape (A B : Type) where
  ex : B → Plane
  ey : A → Plane

/-- Every cell has positive orientation. -/
def Shape.Valid (σ : Shape A B) : Prop :=
  ∀ q, 0 < (σ.ex (G.col q)).1 * (σ.ey (G.row q)).2 - (σ.ex (G.col q)).2 * (σ.ey (G.row q)).1

/-- Flat coordinates inside cell `q`. -/
def coord (σ : Shape A B) (q : Q) (p : Plane) : Plane := p.1 • σ.ex (G.col q) + p.2 • σ.ey (G.row q)

end Gluing

/-- A realization of the gluing `G` as the surface `S`. -/
structure Realization {A B Q : Type} (G : Gluing A B Q) (S : Surface) where
  cell : Q → Plane → S
  continuousOn : ∀ q, ContinuousOn (cell q) unitSq
  surj : ∀ x, ∃ q, ∃ p ∈ unitSq, cell q p = x
  eq_iff : ∀ q q', ∀ p ∈ unitSq, ∀ p' ∈ unitSq,
    cell q p = cell q' p' ↔ Relation.EqvGen G.Glue (q, p) (q', p')
  oriented : ∀ q, S.PositiveAt (cell q) openSq (1 / 2, 1 / 2)

namespace Realization
variable {A B Q : Type} {G : Gluing A B Q} {S : Surface} (R : Realization G S)

/-- The vertices of the glued cells. -/
def vertices : Set S := {x | ∃ q, R.cell q (0, 0) = x}

/-- `F` is the flat structure of the shaped cells, read through the linear map `L`. -/
def IsFlatOf (σ : Gluing.Shape A B) (L : Mat2) (F : FlatStructure S) : Prop :=
  F.sing ⊆ R.vertices ∧ ∀ q, ∀ p ∈ openSq, ∃ c ∈ F.atlas, R.cell q p ∈ c.source ∧
    ∃ t : Plane, ∀ᶠ p' in 𝓝 p, c (R.cell q p') = act L (G.coord σ q p') + t

end Realization

end

end

/-! ### The Sah–Arnoux–Fathi invariant -/

namespace Fields
open Polynomial IntermediateField Finset Matrix

/-- The space `ℝ ∧_ℚ ℝ`. -/
noncomputable abbrev Wedge := ⋀[ℚ]^2 ℝ

/-- Auxiliary lemma for `wedge`. -/
lemma update0 (a b c : ℝ) : Function.update ![a, b] 0 c = ![c, b] := by
  ext i; fin_cases i <;> rfl
/-- Auxiliary lemma for `wedge`. -/
lemma update1 (a b c : ℝ) : Function.update ![a, b] 1 c = ![a, c] := by
  ext i; fin_cases i <;> rfl

/-- The product `a ∧_ℚ b`. -/
noncomputable def wedge : ℝ →ₗ[ℚ] ℝ →ₗ[ℚ] Wedge :=
  LinearMap.mk₂ ℚ (fun a b => exteriorPower.ιMulti ℚ 2 ![a, b])
    (fun a a' b => by
      simpa only [update0] using (exteriorPower.ιMulti ℚ 2 (M := ℝ)).map_update_add ![a, b] 0 a a')
    (fun c a b => by
      simpa only [update0] using (exteriorPower.ιMulti ℚ 2 (M := ℝ)).map_update_smul ![a, b] 0 c a)
    (fun a b b' => by
      simpa only [update1] using (exteriorPower.ιMulti ℚ 2 (M := ℝ)).map_update_add ![a, b] 1 b b')
    (fun c a b => by
      simpa only [update1] using (exteriorPower.ιMulti ℚ 2 (M := ℝ)).map_update_smul ![a, b] 1 c b)

/-- The projection under a linear form `π` of the `J` invariant `∑ i, p i ∧ p (i+1)` of the
polygon with vertices `p 0, …, p (n-1)` (the invariant of Kenyon and Smillie, as in Calta–Schmidt, arXiv:1210.1293, §2.2). -/
noncomputable def polyJ (π : Plane → ℝ) {n : ℕ} (p : Fin n → Plane) : Wedge :=
  ∑ i, wedge (π (p i)) (π (p (finRotate n i)))

/-- The projected `J` invariant of the parallelogram with sides `a`, `b`. -/
noncomputable def paraJ (π : Plane → ℝ) (o a b : Plane) : Wedge :=
  polyJ π ![o, o + a, o + a + b, o + b]

/-- The first coordinate, measuring the vertical foliation. -/
def dx : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ

/-- The second coordinate, measuring the horizontal foliation. -/
def dy : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

/-- The linear map of the plane given by a matrix. -/
def actL (L : Mat2) : Plane →ₗ[ℝ] ℝ × ℝ where
  toFun := act L
  map_add' p q := by ext <;> simp [act] <;> ring
  map_smul' c p := by ext <;> simp [act] <;> ring

section Glued
variable {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q] [DecidableEq A] [DecidableEq B]

/-- The Sah–Arnoux–Fathi invariant of the foliation measured by the linear form `π` on the
translation surface glued from the cells of `G` with shape `σ`: the projection under `π` of
the sum of the `J` invariants of the cells (Calta–Smillie, arXiv:math/0703567, §2). -/
noncomputable def shapeSAF (G : Gluing A B Q) (σ : Gluing.Shape A B) (π : Plane → ℝ) : Wedge :=
  ∑ q, paraJ π 0 (σ.ex (G.col q)) (σ.ey (G.row q))

end Glued

/-- `F` is the translation structure of a glued surface on which both coordinate foliations
have vanishing Sah–Arnoux–Fathi invariant, computed from one decomposition into
parallelograms. -/
def FlatSAFZero {S : Surface} (F : FlatStructure S) : Prop :=
  ∃ (A B Q : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype Q) (G : Gluing A B Q)
    (R : Realization G S) (σ : Gluing.Shape A B) (L : Mat2),
    Gluing.Shape.Valid G σ ∧ 0 < L.det ∧ R.IsFlatOf σ L F ∧
      shapeSAF G σ (dx ∘ₗ actL L) = 0 ∧ shapeSAF G σ (dy ∘ₗ actL L) = 0

end Fields

end Fried

/-! ### Main results -/

namespace Fried

/-- **Theorem A.** For every bi-Perron number `lam`, no Galois conjugate of `lam` lies on the unit
circle if and only if some power `lam ^ k`, `k ≥ 1`, is the stretch factor of a pseudo-Anosov
homeomorphism of a closed orientable surface arising from Penner's construction. Moreover, when
no conjugate lies on the unit circle, `mu lam` itself is the stretch factor of a pseudo-Anosov
homeomorphism `f` of a surface of genus at least `2` such that some power of `f` arises from
Penner's construction.

The implication `PennerPower lam → OffCircle lam` is due to Shin and Strenner
(arXiv:1410.6974, Proposition 2.3 and Corollary 2.5). The other direction is new. For stretch
factors, up to powers and with the surface free, it answers their question whether there are
other obstructions (§1 of the same paper). -/
theorem offCircle_iff_pennerPower :
  ∀ lam : ℝ, IsBiPerron lam → (OffCircle lam ↔ PennerPower lam) ∧ (OffCircle lam → RootOfPenner lam) :=
  sorry

/-- **Corollary B.** A bi-Perron number `lam` has a power that is a stretch factor on a closed
orientable surface, provided that no conjugate lies on the unit circle or that every conjugate
is real or on the unit circle. In particular this holds whenever `lam` has odd degree or degree
at most `6`.

This answers Problem 2 of Fried (1985), also Question 10.3 of Margalit (arXiv:1806.08773),
for every bi-Perron number except those with both a conjugate on the unit circle and a
conjugate outside `ℝ ∪ S¹`. The case `RealOrCircle lam` is Theorem 1 of Liechti and Pankau (arXiv:2009.03647). -/
theorem exists_stretchPower :
  ∀ lam : ℝ, IsBiPerron lam →
    ((OffCircle lam ∨ RealOrCircle lam) → StretchPower lam) ∧
    ((Odd (degree lam) ∨ degree lam ≤ 6) → StretchPower lam) :=
  sorry

/-- **Corollary C.** Every number field `K ⊆ ℝ` is the trace field `ℚ(lam + 1/lam)` of the stretch
factor `lam` of a pseudo-Anosov homeomorphism of a closed orientable surface.

Calta and Smillie (arXiv:math/0703567) wrote that it was not known which fields occur as trace
fields of surfaces with pseudo-Anosov automorphisms. The case of totally real `K` is Theorem B
of Pankau (arXiv:1711.06374). -/
theorem exists_traceField_eq :
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K →
    ∃ (S : Surface) (f : S ≃ₜ S) (lam : ℝ), IsPseudoAnosov f lam ∧ traceField lam = K :=
  sorry

/-- **Corollary D.** For every `N` there is a stretch factor `lam` on a closed orientable surface,
of algebraic degree `6`, that is not the spectral radius of any nonnegative integral aperiodic
matrix of size at most `N`.

This answers the first part of Question 4.2(1) of Yazdi (arXiv:1711.06885v3), which asks for
stretch factors of constant algebraic degree and arbitrarily large Perron–Frobenius degree.
The proof uses numbers from Yazdi's construction; the statement asserts existence only. -/
theorem exists_pfDegreeGt :
  ∀ N : ℕ, ∃ lam : ℝ, IsStretchFactor lam ∧ degree lam = 6 ∧ PFDegreeGt lam N :=
  sorry

/-- **Remark 6.2**, algebraic part. For every number field `K ⊆ ℝ` of degree at least `3` there is
a pseudo-Anosov homeomorphism of a closed orientable surface with orientable invariant
foliations and stretch factor `lam` such that `ℚ(lam) = ℚ(lam + 1/lam) = K`. -/
theorem exists_adjoin_eq_traceField :
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K → 3 ≤ Module.finrank ℚ K →
    ∃ (S : Surface) (f : S ≃ₜ S) (lam : ℝ), IsPseudoAnosovOrientable f lam ∧
      IntermediateField.adjoin ℚ {lam} = K ∧ traceField lam = K :=
  sorry

/-- **Remark 6.2.** For every number field `K ⊆ ℝ` of degree at least `3` there is an affine
automorphism `f`, with derivative `±diag(lam, 1/lam)` and `lam > 1`, of a translation structure
`F` on a closed orientable surface, such that `ℚ(lam) = ℚ(lam + 1/lam) = K` and both invariant
foliations of `F` have vanishing Sah–Arnoux–Fathi invariant, computed from one decomposition
of `F` into parallelograms.

That `ℚ(lam) = ℚ(lam + 1/lam)` characterizes vanishing of this invariant is the criterion of
Calta and Schmidt (arXiv:1210.1293), stated as Lemma 2.1 of Strenner (arXiv:1604.05614).
Independence of the invariant from the choice of decomposition is not formalized here. -/
theorem exists_safZero :
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K → 3 ≤ Module.finrank ℚ K →
    ∃ (S : Surface) (f : S ≃ₜ S) (lam : ℝ) (F : FlatStructure S), 1 < lam ∧ F.IsTranslation ∧
      F.IsAffine f (stretch lam) ∧ IntermediateField.adjoin ℚ {lam} = K ∧ traceField lam = K ∧
      Fields.FlatSAFZero F :=
  sorry

end Fried
