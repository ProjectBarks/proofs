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

public import HomologyGrowth.FormTheory.Quad
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
public import TauCeti.Topology.Algebra.GroupWithZero.Squares

@[expose] public section

/-!
# Local squares at finite places
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open HomologyGrowth NumberField TauCeti Filter Topology

noncomputable section

variable {F : Type} [Field F] [NumberField F] (v : FinPlace F)

/-- If the diagonal form `⟨w⟩` represents a nonzero square over `F_v`, it does so at a
global vector. -/
theorem exists_locSq {n : ℕ} (w : Fin n → F) (t : Fin n → v.adicCompletion F)
    (h0 : ∑ i, algebraMap F _ (w i) * (t i * t i) ≠ 0)
    (hsq : IsSquare (∑ i, algebraMap F (v.adicCompletion F) (w i) * (t i * t i))) :
    ∃ s : Fin n → F, ∑ i, w i * (s i * s i) ≠ 0 ∧ LocSq (∑ i, w i * (s i * s i)) (.inr v) := by
  let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  have h2 : (2 : v.adicCompletion F) ≠ 0 := two_ne_zero
  have hopen : IsOpen {u : (v.adicCompletion F)ˣ | IsSquare u} := by
    simpa only [← square_eq_range_powMonoidHom, Subgroup.coe_square]
      using isOpen_range_powMonoidHom h2
  let q : (Fin n → v.adicCompletion F) → v.adicCompletion F :=
    fun t ↦ ∑ i, algebraMap F _ (w i) * (t i * t i)
  have hq : Continuous q := by fun_prop
  have hev := (hq.tendsto t).eventually_isSquare_div (hopen.mem_nhds .one) h0
  have hd : DenseRange (Pi.map fun _ : Fin n ↦ algebraMap F (v.adicCompletion F)) :=
    DenseRange.piMap fun _ ↦ v.denseRange_algebraMap F
  obtain ⟨s, hs0, hs⟩ := hd.mem_nhds hev
  have e : q (Pi.map (fun _ : Fin n ↦ algebraMap F (v.adicCompletion F)) s) =
      algebraMap F _ (∑ i, w i * (s i * s i)) := by
    simp [q, Pi.map]
  change q _ ≠ 0 at hs0
  change IsSquare (q _ / q t) at hs
  rw [e] at hs0 hs
  refine ⟨s, fun h ↦ hs0 (by rw [h, map_zero]), ?_⟩
  have := hs.mul hsq
  rwa [div_mul_cancel₀ _ h0] at this

/-- If `⟨a, w⟩` is isotropic over `F_v`, then `-a ⟨w⟩` represents a local square at a global
vector. -/
theorem exists_locSq_of_iso {n : ℕ} {a : F} (ha : a ≠ 0) (w : Fin n → F) (hw : ∀ i, w i ≠ 0)
    (hiso : ∃ (t0 : v.adicCompletion F) (t : Fin n → v.adicCompletion F),
      (t0 ≠ 0 ∨ t ≠ 0) ∧
        algebraMap F _ a * (t0 * t0) + ∑ i, algebraMap F _ (w i) * (t i * t i) = 0) :
    ∃ s : Fin n → F, -(a * ∑ i, w i * (s i * s i)) ≠ 0 ∧
      LocSq (-(a * ∑ i, w i * (s i * s i))) (.inr v) := by
  let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  let _ : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
  let ι := algebraMap F (v.adicCompletion F)
  have hι : ∀ {b : F}, b ≠ 0 → ι b ≠ 0 := fun hb ↦ (map_ne_zero ι).mpr hb
  let W : Fin (n + 1) → (v.adicCompletion F)ˣ :=
    Fin.cons (Units.mk0 _ (hι ha)) fun i ↦ Units.mk0 _ (hι (hw i))
  obtain ⟨t0, t, ht, hsum⟩ := hiso
  have hni : ¬ (presentedForm ⟨n + 1, W⟩).Anisotropic := by
    intro hA
    have := hA (Fin.cons t0 t) (by
      rw [presentedForm_apply]
      simpa [W, ι, Fin.sum_univ_succ] using hsum)
    rcases ht with ht | ht
    · exact ht (congrFun this 0)
    · exact ht (funext fun i ↦ congrFun this i.succ)
  obtain ⟨u, hu⟩ := (QuadraticMap.represents_iff _ _).mp
    (QuadraticMap.mem_unitValueSet.mp ((not_anisotropic_presentedForm_succ_iff W).mp hni))
  have hu' : ∑ i, ι (w i) * (u i * u i) = -ι a := by
    have := hu
    change presentedForm ⟨n, _⟩ u = _ at this
    rw [presentedForm_apply] at this
    simpa [W] using this
  have e : ∑ i, ι (-(a) * w i) * (u i * u i) = ι a * ι a := by
    rw [show ι a * ι a = -ι a * -ι a by ring]
    nth_rw 2 [← hu']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_neg]; ring
  obtain ⟨s, hs0, hs⟩ := exists_locSq v (fun i ↦ -(a) * w i) u
    (by change ∑ i, ι _ * _ ≠ 0; rw [e]; exact mul_ne_zero (hι ha) (hι ha)) ⟨_, e⟩
  have e2 : ∑ i, -(a) * w i * (s i * s i) = -(a * ∑ i, w i * (s i * s i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e2] at hs0 hs
  exact ⟨s, hs0, hs⟩

/-- Every five-dimensional diagonal form is isotropic over `F_v`. -/
theorem iso_five {a : F} (ha : a ≠ 0) (w : Fin 4 → F) (hw : ∀ i, w i ≠ 0) :
    ∃ (t0 : v.adicCompletion F) (t : Fin 4 → v.adicCompletion F),
      (t0 ≠ 0 ∨ t ≠ 0) ∧
        algebraMap F _ a * (t0 * t0) + ∑ i, algebraMap F _ (w i) * (t i * t i) = 0 := by
  let _ : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  let _ : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
  let ι := algebraMap F (v.adicCompletion F)
  have hι : ∀ {b : F}, b ≠ 0 → ι b ≠ 0 := fun hb ↦ (map_ne_zero ι).mpr hb
  let W : Fin 5 → (v.adicCompletion F)ˣ :=
    Fin.cons (Units.mk0 _ (hι ha)) fun i ↦ Units.mk0 _ (hι (hw i))
  have h := not_anisotropic_presentedForm_five W
  simp only [QuadraticMap.Anisotropic, not_forall] at h
  obtain ⟨u, hu, hu0⟩ := h
  rw [presentedForm_apply] at hu
  refine ⟨u 0, fun i ↦ u i.succ, ?_, by simpa [W, ι, Fin.sum_univ_succ] using hu⟩
  by_contra hc
  push Not at hc
  apply hu0
  funext i
  refine Fin.cases hc.1 (fun i ↦ congrFun hc.2 i) i

end

end FormTheory
