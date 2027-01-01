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

public import FunctionFieldKernel.Crit.Criterion.Displace

/-!
# Point tests on elementary abelian 2-groups and a sign representation

For a surjection onto a finite abelian group `Q` of exponent two and order `2 ^ L`, the event
`{1}` gives a test with `θ = 1 / |Q|`, `fn = 1_{1} - θ` and `η = 1 / L`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Criterion

open Finset

section Point

variable {Q : Type} [CommGroup Q] [Fintype Q] [DecidableEq Q]

/-- The centered indicator of the identity. -/
noncomputable def pointFn (x : Q) : ℝ := (if x = 1 then 1 else 0) - 1 / Fintype.card Q

theorem sum_pointFn : ∑ x : Q, pointFn x = 0 := by
  have : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [pointFn, sum_sub_distrib]

omit [DecidableEq Q] in
theorem sum_eq_zero_of_mem_span {fn : Q → ℝ} (hfn : ∑ x, fn x = 0) {f : Q → ℂ}
    (hf : f ∈ translateSpan fn) : ∑ x, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, rfl⟩ := hf
    rw [show ∑ x, rtrans s (fun x => (fn x : ℂ)) x = ∑ x, (fn x : ℂ) from
      Fintype.sum_equiv (Equiv.mulRight s) _ (fun x => (fn x : ℂ)) fun _ => rfl]
    exact_mod_cast hfn
  | zero => simp
  | add f g _ _ hf hg => simp [sum_add_distrib, hf, hg]
  | smul a f _ hf => simp [← mul_sum, hf]

omit [DecidableEq Q] in
theorem inv_card_le_one : 1 / (Fintype.card Q : ℝ) ≤ 1 :=
  (div_le_one (by exact_mod_cast Fintype.card_pos)).2 (by exact_mod_cast Fintype.card_pos)

/-- The point test attached to a surjection onto `Q`. -/
noncomputable def pointTest {Γ : Type} [Group Γ] {H : Subgroup Γ} (hom : H →* Q)
    (hhom : Function.Surjective hom) (hexp : ∀ g : Q, g * g = 1) (L : ℕ) (hL1 : 1 ≤ L)
    (hL : Fintype.card Q ≤ 2 ^ L) : Test H where
  Q := Q
  hom := hom
  hom_surjective := hhom
  event := {1}
  θ := 1 / Fintype.card Q
  θ_nonneg := by positivity
  fn := pointFn
  fn_mem x := by
    have h1 := inv_card_le_one (Q := Q)
    have h0 : 0 ≤ 1 / (Fintype.card Q : ℝ) := by positivity
    unfold pointFn
    split_ifs <;> constructor <;> linarith
  majorize x := by
    by_cases hx : x = 1 <;> simp [pointFn, hx]
  η := 1 / L
  η_pos := by positivity
  η_le_one := (div_le_one (by positivity)).2 (by exact_mod_cast hL1)
  displacing U hU S hS f hf hf0 := by
    obtain ⟨s, hs, h⟩ := exists_gen_disp hexp hL S hS f (sum_eq_zero_of_mem_span sum_pointFn
      (hU.1 hf)) hf0
    refine ⟨s, hs, ?_⟩
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact h

variable {Γ : Type} [Group Γ] {H : Subgroup Γ} (hom : H →* Q)
    (hhom : Function.Surjective hom) (hexp : ∀ g : Q, g * g = 1) (L : ℕ) (hL1 : 1 ≤ L)
    (hL : Fintype.card Q ≤ 2 ^ L)

theorem mem_pointTest_lift (g : Γ) :
    g ∈ (pointTest hom hhom hexp L hL1 hL).lift ↔ ∃ h : g ∈ H, hom ⟨g, h⟩ = 1 := Iff.rfl

theorem one_mem_pointTest_lift : (1 : Γ) ∈ (pointTest hom hhom hexp L hL1 hL).lift :=
  ⟨H.one_mem, map_one hom⟩

end Point

/-! ### A sign representation -/

/-- The sign character of `ℤ/2` acting on `ℂ`. -/
noncomputable def signRep : URep (Multiplicative (ZMod 2)) ℂ where
  toFun z := if z = 1 then 1 else LinearIsometryEquiv.neg ℂ
  map_one' := by simp
  map_mul' a b := by
    have key : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a * b = 1 := by decide
    ext
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb, key a b ha hb]

theorem displacing_signRep {G : Type} [Group G] (χ : G →* Multiplicative (ZMod 2))
    (hχ : Function.Surjective χ) : Displacing (signRep.comp χ) 1 := by
  intro S hS v hv
  by_contra hc
  push Not at hc
  have hle : (⊤ : Subgroup G) ≤ χ.ker := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    by_contra hne
    have hne : χ s ≠ 1 := hne
    have h := hc s hs
    have e : signRep.comp χ s v - v = (-2 : ℂ) * v := by
      simp [signRep, hne]; ring
    rw [e, norm_mul, hv] at h
    norm_num at h
  obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd 1)
  have : χ g = 1 := hle (Subgroup.mem_top g)
  rw [hg] at this
  exact absurd this (by decide)

end Crit.Criterion
