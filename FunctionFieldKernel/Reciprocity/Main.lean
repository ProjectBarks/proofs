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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Reciprocity.Bridge

/-! Uniqueness of the product formula on a quadratic torus, from the Kummer pair. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

namespace Reciprocity

open Inputs ClassField Inputs.Quadratic

noncomputable section

open KernelCore (FFld Fq RatF Place Kv LocSq resCard)

attribute [local instance] algC

variable {k : Type} [Field k] [FFld k]

theorem term_of_not {v : Place k} {d : k} (h : ¬ LocSq v d) {q : ℕ}
    (c : Kv v → Kv v → ZMod q) (x y : k × k) : term v d c x y = 0 := ite_eq_right h

theorem symQ_of_not_dvd {f : kˣ} [Fact (¬ IsSquare (f : k))] {v : Place k} (h : LocSq v f)
    {q : ℕ} {c : Kv v → Kv v → ZMod q} (C : TameSym v c) (hd : ¬ q ∣ resCard v - 1)
    (x y : (QE (f : k))ˣ) : symQ h c x y = 0 :=
  C.dvd hd _ _ (cU v _).ne_zero (cU v _).ne_zero

theorem symQ_quo {f : kˣ} [Fact (¬ IsSquare (f : k))] {v : Place k} (h : LocSq v f)
    {q : ℕ} {c : Kv v → Kv v → ZMod q} (C : TameSym v c) {x b : (QE (f : k))ˣ}
    (ho : Orth q (wAt h) (quo x) (cjU b)⁻¹) : symQ h c (quo x) (quo b) = symQ h c (quo x) b := by
  rw [show quo b = b * (cjU b)⁻¹ from div_eq_mul_inv _ _, (tsymQ h C).mr, (tsymQ h C).orth ho,
    add_zero]

open Classical in
/-- The case of a given pair of places. -/
theorem symZero_at (P : PairAll) {q : ℕ} (hq : q.Prime) (f : kˣ) [Fact (¬ IsSquare (f : k))]
    {B : Finset (Place k)} {n : ℕ} {s : Place k} (hs : s ∉ B) (hsq : LocSq s f)
    {c : ∀ v : Place k, Kv v → Kv v → ZMod q}
    (hc : ∀ v, Counted B (some s) v → Good q v ∧ v.valuation k f = 1 ∧ TameSym v (c v))
    (hsum : ∀ x y : k × k, qnrd (f : k) x ≠ 0 → qnrd (f : k) y = 1 → (∀ v ∈ B, QNear v n x ∧ QNear v n y) →
      ∀ T : Finset (Place k), (∀ v ∉ T, Counted B (some s) v → QUnit v f x ∧ QUnit v f y) →
        ∑ v ∈ T, (if Counted B (some s) v then term v f (c v) x y else 0) = 0)
    {v : Place k} (hv : Counted B (some s) v) (hvq : LocSq v f) : SymZero (c v) := by
  have C := (hc v hv).2.2
  by_cases hd : q ∣ resCard v - 1; swap
  · exact C.dvd hd
  have ne : ∀ {u u' : Place k} (h : LocSq u f) (h' : LocSq u' f), u ≠ u' →
      dn k (wAt h) ≠ dn k (wAt h') := fun h h' hn e => hn (pl_inj (by rwa [dn_embPl, dn_embPl] at e))
  have out : ∀ {u : Place k} (h : LocSq u f), u ∉ B → dn k (wAt h) ∉ plS B := fun h hn => by
    rwa [dn_embPl, pl_mem_plS]
  obtain ⟨x, b, hx, hb, hx1, hb0, hbn, hbo, hall⟩ := pair_torus (P (Fq k) (QE (f : k))) hq
    (cjP_embPl_ne (rho hvq)) (cjP_embPl_ne (rho hsq)) (ne hvq hsq fun e => hv.2 (e ▸ rfl))
    (out hvq hv.1) (out hsq hs) (depB f B n) (dvd_wAt hvq hd)
  have h0 := hsum _ _ (qnrd_ne_zero x) (qnrd_quo b)
    (fun u hu => ⟨qnear_of_cong hx hu, qnear_of_cong (quo_mem_congB hb) hu⟩)
    (insert v (fin (suppQ x ∪ suppQ (quo b)))) fun u hu hcu => by
      rw [Finset.mem_insert, mem_fin, Finset.mem_union, not_or, not_or] at hu
      exact ⟨qunit_of_notMem (hc u hcu).2.1 hu.2.1, qunit_of_notMem (hc u hcu).2.1 hu.2.2⟩
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_insert_self _ _) fun u _ huv => ?_,
    ite_eq_left hv, term_crd hvq, symQ_quo hvq C hbo] at h0
  · exact symZero_of (zero_of_pull (tsymC C) (rho hvq) ((tsymQ hvq C).zero_of hq hx1 hb0 hbn h0))
  split_ifs with hcu
  swap; · rfl
  by_cases huq : LocSq u f; swap
  · exact term_of_not huq _ _ _
  have Cu := (hc u hcu).2.2
  rw [term_crd huq]
  by_cases hdu : q ∣ resCard u - 1; swap
  · exact symQ_of_not_dvd huq Cu hdu _ _
  exact (tsymQ huq Cu).orth (hall _ (ne huq hvq huv) (ne huq hsq fun e => hcu.2 (e ▸ rfl))
    (out huq hcu.1) (dvd_wAt huq hdu))

/-- Uniqueness of the product formula from the Kummer pair. -/
theorem recip_of (P : PairAll) : Recip k := by
  intro q hq d hd B n s c hs hc hsum v hv hvq
  rcases s with _ | s
  · exact hs.elim
  have : Fact (¬ IsSquare ((Units.mk0 d (KernelCore.Embed.ne_zero_of_not_isSquare hd) : kˣ) : k)) := ⟨hd⟩
  exact symZero_at P hq (Units.mk0 d (KernelCore.Embed.ne_zero_of_not_isSquare hd)) hs.1 hs.2 hc
    hsum hv hvq

end

end Reciprocity
