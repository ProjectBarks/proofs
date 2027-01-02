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

import all Mathlib.Algebra.Homology.Factorizations.CM5a
import all Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
import all Mathlib.CategoryTheory.Limits.ConstructLimitMap
import all Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import all Mathlib.NumberTheory.FLT.Three
import all Mathlib.NumberTheory.LSeries.WienerIkehara
import all Mathlib.RingTheory.ClassGroup.Basic
import all Mathlib.RingTheory.Coalgebra.IsFrobenius
import all TauCeti.RingTheory.DedekindDomain.Factorization
import all TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import ThinPart.OrbitGeom.TH90
public import ThinPart.OrbitGeom.TGood
public import ThinPart.OrbitGeom.TDens

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open NumberField IsDedekindDomain IntermediateField AddSubgroup NumberField.Chebotarev

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

theorem undk_psm (g : L ≃ₐ[k] L) (w : Pr L) : (psm g w).under (𝓞 k) = w.under (𝓞 k) :=
  HeightOneSpectrum.ext (Ideal.under_smul (𝓞 k) w.asIdeal g)

theorem free'_iff_mem (w : Pr L) : Free' k w ↔ w.under (𝓞 k) ∈ frobeniusPrimeSet k L 1 := by
  rw [free'_iff, mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank,
    ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot k L _ w.asIdeal]

theorem finite_above {E : Type} [Field E] [NumberField E] [Algebra k E] {S : Set (Pr k)}
    (hS : S.Finite) : {w : Pr E | w.under (𝓞 k) ∈ S}.Finite :=
  HeightOneSpectrum.primesAbove_finite (𝓞 k) (𝓞 E) hS

theorem exists_free_cls (c : ClassGroup (𝓞 L)) {B : Set (Pr L)} (hB : B.Finite) :
    ∃ w : Pr L, w.classGroupMk = c ∧ Free' k w ∧ ∀ g : L ≃ₐ[k] L, psm g w ∉ B := by
  obtain ⟨w, h1, h2, h3⟩ := exists_prime_cls c (finite_above (E := L)
    ((ramifiedPrimes k L).finite_toSet.union (hB.image (HeightOneSpectrum.under (𝓞 k)))))
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, not_or] at h3
  refine ⟨w, h1, (free'_iff_mem w).2 ?_, fun g hg => h3.2 ⟨_, hg, undk_psm g w⟩⟩
  have := h3.1
  rw [mem_ramifiedPrimes_iff, not_not] at this
  refine (mem_frobeniusPrimeSet_one_iff_inertiaDeg_eq_one this w.asIdeal).2 ?_
  have h4 := mt (TauCeti.mem_higherDegreePrimes_of_one_lt_inertiaDeg (K := k) (𝔓 := w))
    (mt TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.1 (not_not.2 h2))
  have := Ideal.inertiaDeg_pos w.asIdeal (𝓞 k)
  omega


theorem exists_psm {w w' : Pr L} (h : w.under (𝓞 k) = w'.under (𝓞 k)) :
    ∃ g : L ≃ₐ[k] L, psm g w = w' := by
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 k) (𝓞 L) (L ≃ₐ[k] L)
    w.asIdeal w'.asIdeal (congrArg HeightOneSpectrum.asIdeal h)
  exact ⟨g, HeightOneSpectrum.ext hg.symm⟩

/-- A finite family of completely split orbits of primes. -/
structure Fam (k L ι : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    [Fintype ι] where
  w : ι → Pr L
  free : ∀ i, Free' k (w i)
  sep : ∀ i j (g : L ≃ₐ[k] L), psm g (w i) = w j → i = j

theorem exists_fam (W : Set (Pr L)) (hW : W.Finite) (hf : ∀ w ∈ W, Free' k w) :
    ∃ (ι : Type) (_ : Fintype ι) (F : Fam k L ι), (∀ i, F.w i ∈ W) ∧
      ∀ w ∈ W, ∃ i, ∃ g : L ≃ₐ[k] L, psm g (F.w i) = w := by
  let v : W → Pr k := fun w => w.1.under (𝓞 k)
  have := hW.to_subtype
  have : Fintype (Set.range v) := Fintype.ofFinite _
  refine ⟨Set.range v, inferInstance, ⟨fun i => (i.2.choose).1, fun i => hf _ i.2.choose.2,
    fun i j g e => Subtype.ext ?_⟩, fun i => i.2.choose.2, fun w hw => ?_⟩
  · rw [← i.2.choose_spec, ← j.2.choose_spec]
    exact (undk_psm g _).symm.trans (congrArg _ e)
  · exact ⟨⟨v ⟨w, hw⟩, _, rfl⟩, exists_psm (Exists.choose_spec (⟨_, rfl⟩ : ∃ c, v c = v ⟨w, hw⟩))⟩

namespace Fam
variable {ι : Type} [Fintype ι] (F : Fam k L ι)

/-- The prime at `(i, g)`. -/
def pr (q : ι × (L ≃ₐ[k] L)) : Pr L := psm q.2 (F.w q.1)

theorem pr_mul (i : ι) (g h : L ≃ₐ[k] L) : F.pr (i, g * h) = psm g (F.pr (i, h)) := psm_mul _ _ _

theorem free_pr (q : ι × (L ≃ₐ[k] L)) : Free' k (F.pr q) := (F.free q.1).psm q.2

theorem psm_inv {g h : L ≃ₐ[k] L} {w w' : Pr L} (e : psm g w = psm h w') :
    psm (h⁻¹ * g) w = w' := by rw [psm_mul, e, ← psm_mul, inv_mul_cancel, psm_one]

theorem pr_inj : Function.Injective F.pr := by
  rintro ⟨i, g⟩ ⟨j, h⟩ e
  have e' := psm_inv (k := k) e
  obtain rfl := F.sep i j _ e'
  rw [inv_mul_eq_one.1 (show h⁻¹ * g = 1 from F.free i _ (congrArg HeightOneSpectrum.asIdeal e'))]

theorem psm_psm_inv (g : L ≃ₐ[k] L) (v : Pr L) : psm g (psm g⁻¹ v) = v := by
  rw [← psm_mul, mul_inv_cancel, psm_one]

theorem range_psm (v : Pr L) (g : L ≃ₐ[k] L) : psm g v ∈ Set.range F.pr ↔ v ∈ Set.range F.pr := by
  have : ∀ (g : L ≃ₐ[k] L) v, v ∈ Set.range F.pr → psm g v ∈ Set.range F.pr := by
    rintro g _ ⟨⟨i, h⟩, rfl⟩; exact ⟨(i, g * h), F.pr_mul _ _ _⟩
  exact ⟨fun h => by simpa [← psm_mul, psm_one] using this g⁻¹ _ h, this g v⟩

/-- The divisor of `x` on the family. -/
def dv : Fld L →+ (ι → (L ≃ₐ[k] L) → ℤ) where
  toFun x i g := ordH (F.pr (i, g)) x
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem dv_app (x : Fld L) (i : ι) (g : L ≃ₐ[k] L) : F.dv x i g = ordH (F.pr (i, g)) x := rfl

theorem dv_hom : Hom (gact k L) (fact _ ι) F.dv := fun g x => by
  ext i h
  rw [fact_app, dv_app, dv_app, ← ordH_psm g (F.pr (i, g⁻¹ * h)), ← pr_mul, mul_inv_cancel_left]

/-- The divisor of `x` off the family. -/
def dvo : Fld L →+ (Pr L → ℤ) :=
  AddMonoidHom.mk' (fun x v => if v ∈ Set.range F.pr then 0 else ordH v x) fun x y => by
    ext v; simp only [Pi.add_apply, map_add]; split_ifs <;> simp

theorem dvo_app (x : Fld L) (v : Pr L) :
    F.dvo x v = if v ∈ Set.range F.pr then 0 else ordH v x := rfl

/-- Elements that are units off the family. -/
abbrev SU : AddSubgroup (Fld L) := F.dvo.ker

theorem mem_SU {x : Fld L} : x ∈ F.SU ↔ ∀ v ∉ Set.range F.pr, ordH v x = 0 := by
  rw [AddMonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun v => by by_cases h : v ∈ Set.range F.pr <;> simp [dvo_app, h]

theorem stable_SU : (gact k L).Stable F.SU := fun g x hx => F.mem_SU.2 fun v hv => by
  rw [← psm_psm_inv g v, ordH_psm]
  exact F.mem_SU.1 hx _ (mt (F.range_psm v _).1 hv)

theorem mem_ofU_of_dv {x : Fld L} (hx : x ∈ F.SU) (h : F.dv x = 0) : x ∈ ofU.range :=
  mem_ofU.2 fun v => by
    by_cases hv : v ∈ Set.range F.pr
    · obtain ⟨q, rfl⟩ := hv; exact congrFun (congrFun h q.1) q.2
    · exact F.mem_SU.1 hx v hv

theorem ofU_le_SU : ofU.range ≤ F.SU := fun _ hx => F.mem_SU.2 fun v _ => mem_ofU.1 hx v

theorem dv_of_ofU {x : Fld L} (hx : x ∈ ofU.range) : F.dv x = 0 := by
  ext; exact mem_ofU.1 hx _

/-- The class of a divisor. -/
def cl : (ι → (L ≃ₐ[k] L) → ℤ) →+ Cl L :=
  (clsD F.pr).comp (AddMonoidHom.mk' Function.uncurry fun _ _ => rfl)

theorem cl_eq_zero (d : ι → (L ≃ₐ[k] L) → ℤ) : F.cl d = 0 ↔ d ∈ F.SU.map F.dv := by
  change clsD F.pr (Function.uncurry d) = 0 ↔ _
  rw [clsD_eq_zero F.pr_inj]
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, F.mem_SU.2 h2, funext fun i => funext fun g => h1 (i, g)⟩,
    fun ⟨x, h2, e⟩ => ⟨x, fun q => congrFun (congrFun e q.1) q.2, F.mem_SU.1 h2⟩⟩

theorem cl_mem (i : ι) (g : L ≃ₐ[k] L) : Additive.ofMul (F.pr (i, g)).classGroupMk ∈ F.cl.range := by
  refine ⟨fun i' g' => if (i', g') = (i, g) then 1 else 0, ?_⟩
  change ∑ q, (if (q.1, q.2) = (i, g) then (1 : ℤ) else 0) • Additive.ofMul (F.pr q).classGroupMk = _
  simp

theorem ker_cl : F.cl.ker = F.SU.map F.dv := by ext d; exact F.cl_eq_zero d

theorem index_ne_zero : (F.SU.map F.dv).index ≠ 0 := by
  rw [← ker_cl, index_ker]; exact Nat.card_pos.ne'

theorem index_SU (h : Function.Surjective F.cl) : (F.SU.map F.dv).index = classNumber L := by
  rw [← ker_cl, index_ker, AddMonoidHom.range_eq_top.2 h, card_top,
    classNumber, ← Nat.card_eq_fintype_card]; rfl

/-- `S`-units fixed by `H`. -/
abbrev SUH (H : Subgroup (L ≃ₐ[k] L)) : AddSubgroup (Fld L) := F.SU ⊓ (gact k L).fix H

/-- Divisors of elements fixed by `H`. -/
abbrev P (H : Subgroup (L ≃ₐ[k] L)) : AddSubgroup (ι → (L ≃ₐ[k] L) → ℤ) := (F.SUH H).map F.dv

theorem dv_fix {H : Subgroup (L ≃ₐ[k] L)} {x : Fld L} (hx : x ∈ (gact k L).fix H) :
    F.dv x ∈ (fact _ ι).fix H := fun g hg => by rw [← F.dv_hom, hx g hg]

theorem dv_cn (σ : L ≃ₐ[k] L) (p : ℕ) (x : Fld L) :
    F.dv (cn ((gact k L).op σ) p x) = cn ((fact _ ι).op σ) p (F.dv x) := by
  simp only [cn_app, map_sum, Act.it_app, F.dv_hom _]

end Fam

end

end OrbitGeom.Tor
