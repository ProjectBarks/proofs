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

public import Fried.Final.Assembly
public import Fried.Anosov.Main
public import Fried.NormalForm.Split
public import Fried.Invariance.Main
public import Fried.Final.CoreGood
public import Fried.NormalForm.Agree
public import Fried.Growth.Main
public import Fried.StretchBound
public import Fried.Invariance.Upper
public import Fried.Stretch.Main
public import Fried.Thurston.Main
public import Fried.Yazdi.Main
public import Fried.Fields.SAFContract

/-!
# Solution

The theorems stated in `Challenge.lean`, with their proofs.
-/

public section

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
  theoremA_of Fried.Anosov.cyclicAnosov (pennerStretch_of_model (Fried.NormalForm.pennerNormalForm_of Fried.Invariance.realizeFilling (Fried.NormalForm.twistUnique_of Fried.Final.coreGood Fried.NormalForm.sidesAgree)) Fried.Growth.modelGrowth (Fried.modelInvariance_of_le Fried.Invariance.growthLeStretch Fried.Stretch.stretchLeGrowth))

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
  corollaryB_of Fried.Anosov.cyclicAnosov Fried.Thurston.thurstonGeometry

/-- **Corollary C.** Every number field `K ⊆ ℝ` is the trace field `ℚ(lam + 1/lam)` of the stretch
factor `lam` of a pseudo-Anosov homeomorphism of a closed orientable surface.

Calta and Smillie (arXiv:math/0703567) wrote that it was not known which fields occur as trace
fields of surfaces with pseudo-Anosov automorphisms. The case of totally real `K` is Theorem B
of Pankau (arXiv:1711.06374). -/
theorem exists_traceField_eq :
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K →
    ∃ (S : Surface) (f : S ≃ₜ S) (lam : ℝ), IsPseudoAnosov f lam ∧ traceField lam = K :=
  corollaryC_of Fried.Anosov.cyclicAnosov

/-- **Corollary D.** For every `N` there is a stretch factor `lam` on a closed orientable surface,
of algebraic degree `6`, that is not the spectral radius of any nonnegative integral aperiodic
matrix of size at most `N`.

This answers the first part of Question 4.2(1) of Yazdi (arXiv:1711.06885v3), which asks for
stretch factors of constant algebraic degree and arbitrarily large Perron–Frobenius degree.
The proof uses numbers from Yazdi's construction; the statement asserts existence only. -/
theorem exists_pfDegreeGt :
  ∀ N : ℕ, ∃ lam : ℝ, IsStretchFactor lam ∧ degree lam = 6 ∧ PFDegreeGt lam N :=
  corollaryD_of Fried.Anosov.cyclicAnosov Fried.Yazdi.yazdi

/-- **Remark 6.2**, algebraic part. For every number field `K ⊆ ℝ` of degree at least `3` there is
a pseudo-Anosov homeomorphism of a closed orientable surface with orientable invariant
foliations and stretch factor `lam` such that `ℚ(lam) = ℚ(lam + 1/lam) = K`. -/
theorem exists_adjoin_eq_traceField :
  ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K → 3 ≤ Module.finrank ℚ K →
    ∃ (S : Surface) (f : S ≃ₜ S) (lam : ℝ), IsPseudoAnosovOrientable f lam ∧
      IntermediateField.adjoin ℚ {lam} = K ∧ traceField lam = K :=
  remark62_of Fried.Anosov.cyclicAnosov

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
  remark62SAF_of Fried.Anosov.cyclicAnosovFlat Fried.Fields.safVanishes

end Fried
