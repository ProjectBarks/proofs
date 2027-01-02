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

public import ThinPart.WeightModel.Glob
public import ThinPart.GapTheory.FiltCov

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # The compatible model in the form of `Model` and `Ctl` -/

open NumberField
open Shared (Amb Arith Rat)
open GapTheory.Lat (lieLat stab_lieLat)

section
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D} {F : Type} [Field F] [CharZero F]
  {P : Cv.Rep (dat S h) F} {u : Cv.Pr (dat S h) F}

theorem IsM.bd (hP : IsM P) (hu : u ∈ P.G0) :
    GapTheory.Lift.BD (bk S) (u.1 : Mat (nn S) F) := (hP.mem_bdG hu).1

theorem IsM.det_bk (hP : IsM P) (hu : u ∈ P.G0) (i : Fin S.r) :
    (GapTheory.Lift.bk (bk S) i (u.1 : Mat (nn S) F)).det = 1 :=
  (GapTheory.Lift.det_bk' (blk := bk S) i _).trans (hP.det_cmp hu i)

end

section
variable {S : RSys} {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L]
  [Algebra k L] {c : Bracket D L} {R : RFr S c} {X : Can R} {M : Submodule (𝓞 k) (Vec D k)}
  {b : 𝓞 k}

/-- The model required by the constructor of the filtration. -/
theorem Fit.model (h : Fit X M b) (hb : b ≠ 0) : GapTheory.Flt.Model M (bk S) X.τ b :=
  GapTheory.Flt.Model.of_glob hb h.int h.back h.gen

/-- Control of an element of the cover acting through a map preserving `M`. -/
theorem Fit.ctl' (h : Fit X M b) {F : Type} [Field F] [CharZero F] [Algebra L F]
    {P : Cv.Rep (dat S R.card_eq) F} (hP : IsM P) {u : Cv.Pr (dat S R.card_eq) F}
    (hu : u ∈ P.G0) {g : Mat D k} (hg : ∀ y ∈ M, g *ᵥ y ∈ M)
    (hact : ∀ y, cju u.1 ((X.τ y).map (algebraMap L F)) =
      (X.τ (g.map (algebraMap k L) *ᵥ y)).map (algebraMap L F)) :
    GapTheory.Lift.Ctl (bk S) (algebraMap (𝓞 k) (𝓞 L) b) (u.1 : (Mat (nn S) F)ˣ) :=
  ⟨hP.bd hu, hP.det_bk hu, fun p q hpq l m => by
    obtain ⟨A, e, hA⟩ := h.ctl u.1 g hg hact p q hpq
    exact ⟨A l m, (congrFun (congrFun e l) m).symm, mem_intMat.1 hA l m⟩⟩

/-- The same over `L`, in the form of `Cov.int_u`. -/
theorem Fit.int_u (h : Fit X M b) {P : Cv.Rep (dat S R.card_eq) L} (hP : IsM P)
    {u : Cv.Pr (dat S R.card_eq) L} (hu : u ∈ P.G0) {g : Mat D k} (hg : ∀ y ∈ M, g *ᵥ y ∈ M)
    (hact : ∀ y, cju u.1 (X.τ y) = X.τ (g.map (algebraMap k L) *ᵥ y)) :
    algebraMap k L b • (u.1 : Mat (nn S) L) ∈ intMat L (nn S) :=
  mem_intMat.2 ((h.ctl' hP hu hg hact).isIntegral' (X := (u.1 : Mat (nn S) L)) rfl)

end

theorem Fit.ctl_norm {A : Amb} {P : Arith A} {r : Rat P} {S : RSys} {L F : Type} [Field L]
    [NumberField L] [Algebra P.k L] [Field F] [CharZero F] [Algebra L F] {c : Bracket P.D L}
    {R : RFr S c} {X : Can R} {b : 𝓞 P.k} (h : Fit X (lieLat r) b)
    {Q : Cv.Rep (dat S R.card_eq) F} (hQ : IsM Q) {u : Cv.Pr (dat S R.card_eq) F}
    (hu : u ∈ Q.G0) {g : (Mat P.D P.k)ˣ} (hg : g ∈ normK r)
    (hact : ∀ y, cju u.1 ((X.τ y).map (algebraMap L F)) =
      (X.τ ((g : Mat P.D P.k).map (algebraMap P.k L) *ᵥ y)).map (algebraMap L F)) :
    GapTheory.Lift.Ctl (bk S) (algebraMap (𝓞 P.k) (𝓞 L) b) (u.1 : (Mat (nn S) F)ˣ) :=
  h.ctl' hQ hu (fun _ => stab_lieLat hg) hact

end

end WeightModel.HW
