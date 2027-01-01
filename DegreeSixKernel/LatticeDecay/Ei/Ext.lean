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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.Cls
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Generation of the class group and the abstract form of Lemma 11. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
open Classical

namespace CG
variable {ι G : Type} [CommGroup G] {C : CG ι G} {f f' : ι → G}

/-- The class of a constant family. -/
theorem finprod_const (hfin : ∀ g, {v | g ∉ C.W v}.Finite) {g : G} (hg : g ∈ C.Gm) :
    (Function.mulSupport fun v ↦ C.cl v g).Finite ∧ ∏ᶠ v, C.cl v g = 1 := by
  let T := C.V ∪ (hfin g).toFinset
  have hT : ∀ v ∉ T, g ∈ C.W v := fun v hv ↦ by_contra fun h ↦
    hv (Finset.mem_union_right _ ((hfin g).mem_toFinset.2 h))
  refine ⟨T.finite_toSet.subset fun v hv ↦ by_contra fun h ↦ hv (cl_of_mem (hT v h)), ?_⟩
  rw [← tot_cst hg hT]
  refine finprod_congr fun v ↦ ?_
  unfold cst; split_ifs with hv
  · rfl
  · rw [cl_of_mem (hT v hv), cl_one]

/-- Families supported outside `V`. -/
def Off (C : CG ι G) (f : ι → G) : Prop := (Function.mulSupport f).Finite ∧ ∀ v ∈ C.V, f v = 1

theorem Off.ad (h : C.Off f) : C.Ad f := ad_off h.1 h.2

theorem Off.map (h : C.Off f) (φ : G →* G) : C.Off fun v ↦ φ (f v) :=
  ⟨h.1.subset fun v hv e ↦ hv (by simp [e]), fun v hv ↦ by simp [h.2 v hv]⟩

theorem Off.pow (h : C.Off f) (n : ℕ) : C.Off (f ^ n) :=
  ⟨h.1.subset fun v hv e ↦ hv (by simp [e]), fun v hv ↦ by simp [h.2 v hv]⟩

theorem off_sgl {p : ι} (hp : p ∉ C.V) (c : G) : C.Off (Pi.mulSingle p c : ι → G) :=
  ⟨(Set.finite_singleton p).subset Pi.mulSupport_mulSingle_subset, fun v hv ↦
    Pi.mulSingle_eq_of_ne (fun e : v = p ↦ hp (e ▸ hv)) _⟩

/-- A family outside `V` agreeing with `f` up to `W`. -/
theorem exists_off (hfin : {v | v ∉ C.V ∧ f v ∉ C.W v}.Finite) :
    ∃ f', C.Off f' ∧ ∀ v ∉ C.V, f v / f' v ∈ C.W v := by
  refine ⟨fun v ↦ if v ∈ hfin.toFinset then f v else 1,
    ⟨hfin.subset fun v hv ↦ by_contra fun h ↦ hv (if_neg (mt hfin.mem_toFinset.1 h)),
      fun v hv ↦ if_neg fun h ↦ (hfin.mem_toFinset.1 h).1 hv⟩, fun v hv ↦ ?_⟩
  dsimp only; split_ifs with h
  · rw [div_self']; exact one_mem _
  · rw [div_one]; exact by_contra fun h' ↦ h (hfin.mem_toFinset.2 ⟨hv, h'⟩)

/-- Comparing `f` with `f'` after correction by `g`. -/
theorem tot_eq_of_corr (h : C.Ad f) (h' : C.Ad f') {g : G} (hg : g ∈ C.Gm)
    (hc : ∀ v, g⁻¹ * f v / f' v ∈ C.W v) : C.tot f = C.tot f' := by
  rw [← div_eq_one, ← tot_div h h']
  exact (tot_eq_one (h.div h')).2 ⟨g, hg, fun v ↦ by
    rw [Pi.div_apply, ← mul_div_assoc]; exact hc v⟩

theorem tot_mem {H : Subgroup C.Cl} (h : C.Ad f) (hH : ∀ v, C.cl v (f v) ∈ H) : C.tot f ∈ H := by
  rw [C.tot_eq_sum h.fin.toFinset fun v hv ↦ h.fin.mem_toFinset.2 hv]
  exact prod_mem fun v _ ↦ hH v

/-- `c / σ c`. -/
def quo (σ : G →* G) : G →* G where
  toFun c := c / σ c
  map_one' := by simp
  map_mul' c d := by rw [map_mul, mul_div_mul_comm]

theorem quo_apply (σ : G →* G) (c : G) : quo σ c = c / σ c := rfl

theorem quo_mem {σ : G →* G} {H : Subgroup G} (hH : ∀ c ∈ H, σ c ∈ H) {c : G} (h : c ∈ H) :
    quo σ c ∈ H := div_mem h (hH c h)

/-- Data for generation and solving. -/
structure Ext (C : CG ι G) where
  fin : ∀ g, {v | g ∉ C.W v}.Finite
  σ : G →* G
  σσ : ∀ c, σ (σ c) = c
  σG : ∀ c ∈ C.Gm, σ c ∈ C.Gm
  σW : ∀ v ∉ C.V, ∀ c ∈ C.W v, σ c ∈ C.W v
  cube : ∀ c, c ^ 3 ∈ C.Gm
  D : Subgroup G
  DG : D ≤ C.Gm
  σD : ∀ c ∈ D, σ c ∈ D
  DW : ∀ c ∈ D, ∀ v ∈ C.V, c ∈ C.W v
  D₁ : ι → Subgroup G
  σD₁ : ∀ v, ∀ c ∈ D₁ v, σ c ∈ D₁ v
  D₁W : ∀ v ∈ C.V, ∀ c ∈ D₁ v, c ∈ C.Gm → c ∈ C.W v
  near : ∀ f, C.Ad f → ∃ g ∈ C.Gm, ∀ v ∈ C.V, f v / g ∈ D₁ v
  near3 : ∀ f, C.Ad f → (∀ v ∈ C.V, f v * σ (f v) = 1) → ∃ g, ∀ v ∈ C.V, f v / quo σ g ∈ D₁ v
  Good : ι → Prop
  good : ∀ p, Good p → p ∉ C.V
  app : ∀ B : Finset ι, ∀ f, C.Off f → ∃ α ∈ D, ∀ v ∉ C.V, ¬ (Good v ∧ v ∉ B) →
    α * f v ∈ C.W v
  A₀ : Finset ι
  A₀_good : ∀ p ∈ A₀, Good p
  gen : ∀ f, C.Off f → ∃ α ∈ D, ∀ v ∉ C.V, v ∉ A₀ → α * f v ∈ C.W v
  R : Type
  [fR : Finite R]
  r : (ι → G) → R
  rel : ∀ f f', C.Off f → C.Off f' → r f = r f' → ∃ α ∈ D, ∀ v ∉ C.V, α * (f v / f' v) ∈ C.W v
  π₀ : ι → G
  loc : ∀ p, Good p → ∀ c, ∃ i j : ℤ, c / (π₀ p ^ i * σ (π₀ p) ^ j) ∈ C.W p
  loc' : ∀ p, Good p → ∀ c, ∃ i : ℤ, quo σ c / quo σ (π₀ p) ^ i ∈ C.W p

namespace Ext
variable (X : C.Ext)
include X

theorem fin_mul (h : C.Ad f) (g : G) : {v | v ∉ C.V ∧ g * f v ∉ C.W v}.Finite :=
  (h.fin.union (X.fin g)).subset fun v hv ↦ by
    by_contra hn
    simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hv.2 (by rw [hn.1, mul_one]; exact hn.2)

/-- Replacing `f` by a family outside `V` after correction by `g`. -/
theorem exists_rep_of (h : C.Ad f) {g : G} (hg : g ∈ C.Gm) (hV : ∀ v ∈ C.V, g⁻¹ * f v ∈ C.W v) :
    ∃ f', C.Off f' ∧ C.tot f = C.tot f' ∧ ∀ v ∉ C.V, g⁻¹ * f v / f' v ∈ C.W v := by
  obtain ⟨f', h', hc⟩ := exists_off (f := fun v ↦ g⁻¹ * f v) (X.fin_mul h g⁻¹)
  refine ⟨f', h', tot_eq_of_corr h h'.ad hg fun v ↦ ?_, hc⟩
  by_cases hv : v ∈ C.V
  · rw [h'.2 v hv, div_one]; exact hV v hv
  · exact hc v hv

theorem exists_rep (h : C.Ad f) : ∃ f', C.Off f' ∧ C.tot f = C.tot f' := by
  obtain ⟨g, hg, hV⟩ := X.near f h
  obtain ⟨f', h', e, -⟩ := X.exists_rep_of h hg fun v hv ↦ by
    rw [← div_eq_inv_mul]; exact X.D₁W v hv _ (hV v hv) (div_mem (h.ok v hv) hg)
  exact ⟨f', h', e⟩

/-- The class of an off family lies in `H` if its corrected components do. -/
theorem mem_of_app {H : Subgroup C.Cl} (h : C.Off f) {α : G} (hα : α ∈ X.D)
    (hH : ∀ v ∉ C.V, C.cl v (α * f v) ∈ H) : C.tot f ∈ H := by
  obtain ⟨f', h', e, hc⟩ := X.exists_rep_of h.ad (inv_mem (X.DG hα)) fun v hv ↦ by
    rw [inv_inv, h.2 v hv, mul_one]; exact X.DW α hα v hv
  rw [e]
  refine tot_mem h'.ad fun v ↦ ?_
  by_cases hv : v ∈ C.V
  · rw [h'.2 v hv, cl_one]; exact one_mem _
  · have := hc v hv
    rw [inv_inv] at this
    rw [← cl_congr (h'.ad.ok v) this]; exact hH v hv

theorem finite : Finite C.Cl := by
  have := X.fR
  have hrep : ∀ x : C.Cl, ∃ f, C.Off f ∧ C.tot f = x := fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H a =>
      obtain ⟨f', h', e⟩ := X.exists_rep (f := a.1) a.2
      exact ⟨f', h', e.symm.trans (C.tot_eq_mk a)⟩
  choose f hf e using hrep
  refine Finite.of_injective (fun x ↦ X.r (f x)) fun x y hxy ↦ ?_
  obtain ⟨α, hα, h⟩ := X.rel _ _ (hf x) (hf y) hxy
  have ho : C.Off (f x / f y) := ⟨((hf x).1.union (hf y).1).subset
    (Function.mulSupport_div _ _), fun v hv ↦ by simp [(hf x).2 v hv, (hf y).2 v hv]⟩
  have := X.mem_of_app (H := ⊥) ho hα fun v hv ↦ cl_of_mem (h v hv)
  rwa [tot_div (hf x).ad (hf y).ad, Subgroup.mem_bot, div_eq_one, e, e] at this

theorem ok {p : ι} (hp : X.Good p) (c : G) : C.Ok p c := fun h ↦ absurd h (X.good p hp)

omit X in
/-- The subgroup generated by the `π p`. -/
def H₁ (A : Finset ι) (π : ι → G) : Subgroup C.Cl := Subgroup.closure ((fun p ↦ C.cl p (π p)) '' A)

/-- The subgroup generated by the `π p / σ (π p)`. -/
def H₂ (A : Finset ι) (π : ι → G) : Subgroup C.Cl :=
  Subgroup.closure ((fun p ↦ C.cl p (π p) / C.cl p (X.σ (π p))) '' A)

theorem exists_step {A : Finset ι} {π : ι → G} (h : H₁ (C := C) A π ≠ ⊤) :
    ∃ p, X.Good p ∧ p ∉ A ∧ ∃ c, (c = X.π₀ p ∨ c = X.σ (X.π₀ p)) ∧ C.cl p c ∉ H₁ A π := by
  by_contra hn
  push Not at hn
  apply h
  refine eq_top_iff.2 fun x _ ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H a =>
    obtain ⟨f, hf, e⟩ := X.exists_rep (f := a.1) a.2
    change C.mkc a ∈ _
    rw [← C.tot_eq_mk a, e]
    obtain ⟨α, hα, happ⟩ := X.app A f hf
    refine X.mem_of_app hf hα fun v hv ↦ ?_
    by_cases hg : X.Good v ∧ v ∉ A
    · obtain ⟨i, j, hij⟩ := X.loc v hg.1 (α * f v)
      rw [cl_congr (X.ok hg.1 _) hij, cl_mul (X.ok hg.1 _) (X.ok hg.1 _), cl_zpow hv, cl_zpow hv]
      exact mul_mem (zpow_mem (hn v hg.1 hg.2 _ (Or.inl rfl)) i)
        (zpow_mem (hn v hg.1 hg.2 _ (Or.inr rfl)) j)
    · rw [cl_of_mem (happ v hv hg)]; exact one_mem _

/-- Choosing auxiliary places and orientations that generate. -/
theorem exists_aux : ∃ (A : Finset ι) (π : ι → G),
    (X.A₀ ⊆ A ∧ ∀ p ∈ A, X.Good p ∧ (π p = X.π₀ p ∨ π p = X.σ (X.π₀ p))) ∧ H₁ (C := C) A π = ⊤ := by
  have := X.finite
  suffices ∀ (n : ℕ) (A : Finset ι) (π : ι → G), Nat.card C.Cl - Nat.card (H₁ (C := C) A π) = n →
      (X.A₀ ⊆ A ∧ ∀ p ∈ A, X.Good p ∧ (π p = X.π₀ p ∨ π p = X.σ (X.π₀ p))) →
      ∃ (A : Finset ι) (π : ι → G),
        (X.A₀ ⊆ A ∧ ∀ p ∈ A, X.Good p ∧ (π p = X.π₀ p ∨ π p = X.σ (X.π₀ p))) ∧ H₁ (C := C) A π = ⊤ from
    this _ X.A₀ X.π₀ rfl ⟨subset_rfl, fun p hp ↦ ⟨X.A₀_good p hp, Or.inl rfl⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A π hn hA
  by_cases htop : H₁ (C := C) A π = ⊤
  · exact ⟨A, π, hA, htop⟩
  obtain ⟨p, hp, hpA, c, hc, hcH⟩ := X.exists_step htop
  let π' := Function.update π p c
  have hne : ∀ q ∈ A, π' q = π q := fun q hq ↦ Function.update_of_ne (fun e : q = p ↦ hpA (e ▸ hq)) _ _
  have hlt : H₁ (C := C) A π < H₁ (insert p A) π' := by
    refine lt_of_le_of_ne (Subgroup.closure_mono ?_) fun e ↦ hcH ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, Finset.mem_insert_of_mem hq, by simp only [hne q hq]⟩
    · rw [e]; exact Subgroup.subset_closure ⟨p, Finset.mem_insert_self _ _, by simp [π']⟩
  have h1 := Subgroup.card_lt_of_lt hlt
  have h2 := Subgroup.card_le_card_group (H₁ (C := C) (insert p A) π')
  refine ih _ (by omega) (insert p A) π' rfl ⟨hA.1.trans (Finset.subset_insert _ _), fun q hq ↦ ?_⟩
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact ⟨hp, by simpa [π'] using hc⟩
  · rw [hne q hq]; exact hA.2 q hq

theorem quo_W {v : ι} (hv : v ∉ C.V) {c : G} (h : c ∈ C.W v) : quo X.σ c ∈ C.W v :=
  quo_mem (X.σW v hv) h

section Solve
variable {A : Finset ι} {π : ι → G}
  (hA : X.A₀ ⊆ A ∧ ∀ p ∈ A, X.Good p ∧ (π p = X.π₀ p ∨ π p = X.σ (X.π₀ p)))
include hA

theorem cl_quo_mem {p : ι} (hp : p ∈ A) (c : G) : C.cl p (quo X.σ c) ∈ X.H₂ A π := by
  obtain ⟨hg, hor⟩ := hA.2 p hp
  have h0 : C.cl p (quo X.σ (π p)) ∈ X.H₂ A π := by
    rw [quo_apply, cl_div (X.ok hg _) (X.ok hg _)]; exact Subgroup.subset_closure ⟨p, hp, rfl⟩
  have h1 : C.cl p (quo X.σ (X.π₀ p)) ∈ X.H₂ A π := by
    rcases hor with e | e
    · rwa [e] at h0
    · rwa [e, quo_apply, X.σσ, ← inv_div, cl_inv (X.ok hg _), inv_mem_iff] at h0
  obtain ⟨i, hi⟩ := X.loc' p hg c
  rw [cl_congr (X.ok hg _) hi, cl_zpow (X.good p hg)]
  exact zpow_mem h1 i

/-- Classes of `f / σ f` outside `V`. -/
theorem off_mem (h : C.Off f) : C.tot (fun v ↦ quo X.σ (f v)) ∈ X.H₂ A π := by
  obtain ⟨α, hα, happ⟩ := X.gen f h
  refine X.mem_of_app (h.map (quo X.σ)) (quo_mem X.σD hα) fun v hv ↦ ?_
  rw [← map_mul]
  by_cases hvA : v ∈ X.A₀
  · exact X.cl_quo_mem hA (hA.1 hvA) _
  · rw [cl_of_mem (X.quo_W hv (happ v hv hvA))]; exact one_mem _

/-- A family that is close on `V` to `quo σ g` and of the form `quo σ ∘ h` elsewhere. -/
theorem corr_mem (h : C.Ad f) {h' : ι → G} (hh : C.Off h')
    (hoff : ∀ v ∉ C.V, f v / quo X.σ (h' v) ∈ C.W v) {g : G} (hg : quo X.σ g ∈ C.Gm)
    (hV : ∀ v ∈ C.V, f v / quo X.σ g ∈ X.D₁ v) : C.tot f ∈ X.H₂ A π := by
  obtain ⟨h₂, hh₂, hc⟩ := exists_off (f := fun v ↦ g⁻¹ * h' v) (X.fin_mul hh.ad g⁻¹)
  rw [tot_eq_of_corr h (hh₂.map (quo X.σ)).ad hg fun v ↦ ?_]
  · exact X.off_mem hA hh₂
  by_cases hv : v ∈ C.V
  · simp only [hh₂.2 v hv, map_one, div_one, ← div_eq_inv_mul]; exact X.D₁W v hv _ (hV v hv) (div_mem (h.ok v hv) hg)
  · have := mul_mem (hoff v hv) (X.quo_W hv (hc v hv))
    convert this using 1
    simp only [map_div, map_mul, map_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_div]
    abel

/-- The class of a family of norm one lies in `H₂`. -/
theorem mem_H₂ (h : C.Ad f) (hV : ∀ v ∈ C.V, f v * X.σ (f v) = 1) {h' : ι → G} (hh : C.Off h')
    (hoff : ∀ v ∉ C.V, f v / quo X.σ (h' v) ∈ C.W v) : C.tot f ∈ X.H₂ A π := by
  obtain ⟨g, hg, hgV⟩ := X.near f h
  have h2 : C.tot f ^ 2 ∈ X.H₂ A π := by
    rw [← tot_pow h]
    refine X.corr_mem hA (h.pow 2) (hh.pow 2) (fun v hv ↦ ?_) (quo_mem X.σG hg) fun v hv ↦ ?_
    · rw [Pi.pow_apply, Pi.pow_apply, map_pow, ← div_pow]; exact pow_mem (hoff v hv) 2
    · have e : quo X.σ (f v) = f v ^ 2 := by
        rw [quo_apply, eq_inv_of_mul_eq_one_right (hV v hv), div_inv_eq_mul, sq]
      rw [Pi.pow_apply, ← e, ← map_div]; exact quo_mem (X.σD₁ v) (hgV v hv)
  have h3 : C.tot f ^ 3 ∈ X.H₂ A π := by
    rw [← tot_pow h]
    obtain ⟨g', hg'⟩ := X.near3 f h hV
    refine X.corr_mem hA (h.pow 3) (hh.pow 3) (fun v hv ↦ ?_) (g := g' ^ 3)
      (by rw [map_pow]; exact X.cube _) fun v hv ↦ ?_
    · rw [Pi.pow_apply, Pi.pow_apply, map_pow, ← div_pow]; exact pow_mem (hoff v hv) 3
    · rw [Pi.pow_apply, map_pow, ← div_pow]; exact pow_mem (hg' v hv) 3
  have := div_mem h3 h2
  rwa [pow_succ, mul_div_cancel_left] at this

theorem solve [Finite C.Cl] (htop : H₁ (C := C) A π = ⊤) (h : C.Ad f) (h' : C.Ad f')
    (hV : ∀ v ∈ C.V, (f / f') v * X.σ ((f / f') v) = 1) {h₂ : ι → G} (hh : C.Off h₂)
    (hoff : ∀ v ∉ C.V, (f / f') v / quo X.σ (h₂ v) ∈ C.W v) :
    ∃ i i' : ι → ℕ, (∀ p, i p < Nat.card C.Cl ∧ i' p < Nat.card C.Cl) ∧
      C.tot f * ∏ p ∈ A, C.cl p (π p) ^ (i p + i' p) = 1 ∧
      C.tot f' * ∏ p ∈ A, C.cl p (X.σ (π p)) ^ i p * C.cl p (π p) ^ i' p = 1 := by
  refine solve_abs A (fun p ↦ C.cl p (π p)) (fun p ↦ C.cl p (X.σ (π p))) ?_ ?_
  · change _ ∈ H₁ A π; rw [htop]; trivial
  · rw [← tot_div h h']; exact X.mem_H₂ hA (h.div h') hV hh hoff

end Solve
end Ext
end CG

end

end LatticeDecay.Ei
end
