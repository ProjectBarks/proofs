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

public import FunctionFieldKernel.Reciprocity.Quad
public import FunctionFieldKernel.Quadratic.Crit

/-! Uniqueness of the product formula on a quadratic torus. -/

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

open KernelCore (FFld Fq OInt RatF Place Kv LocSq resCard VUnit VDeep)
open scoped WithZero

attribute [local instance] algC

variable {k : Type} [Field k] [FFld k]

/-! ### Residue fields and supports -/

/-- Reduction of integers. -/
def redI (v : Place k) : OInt k →+* (pl v).ResidueField :=
  (IsLocalRing.residue _).comp ((algebraMap (OInt k) k).codRestrict (pl v).integers
    fun x => deep_int.1 (deep_int0 v x))

theorem redI_eq (v : Place k) (x : OInt k) : redI v x = res (pl v) x := (res_eq (deep_int0 v x)).symm

theorem resCard_eq (v : Place k) : resCard v = Nat.card (pl v).ResidueField := by
  have hker : RingHom.ker (redI v) = v.asIdeal := by
    ext x
    rw [RingHom.mem_ker, redI_eq, ← deep_int1, ← not_iff_not, ← Ne, res_ne_zero (deep_int0 v x)]
  have hsurj : Function.Surjective (redI v) := fun c => by
    obtain ⟨x, hx, rfl⟩ := exists_res (pl v) c
    obtain ⟨y, hy⟩ := exists_int_cong hx
    exact ⟨y, (redI_eq v y).trans ((res_eq_iff (deep_int0 v y) hx).2 hy)⟩
  rw [resCard, Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hker]
  exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv

/-- The finite places in a finite set of places. -/
def fin (S : Finset (PK k)) : Finset (Place k) :=
  (S.finite_toSet.preimage (pl_inj (k := k)).injOn).toFinset

theorem mem_fin {S : Finset (PK k)} {v : Place k} : v ∈ fin S ↔ pl v ∈ S :=
  Set.Finite.mem_toFinset _

/-! ### Symbols on the completion -/

/-- `cE v` on units. -/
def cU (v : Place k) : (pl v).Completionˣ →* (Kv v)ˣ := Units.map ((cE v).toRingHom : _ →* Kv v)

@[simp] theorem coe_cU (v : Place k) (x : (pl v).Completionˣ) : (cU v x : Kv v) = cE v x := rfl

/-- A symbol read on the other completion. -/
def symC {v : Place k} {q : ℕ} (c : Kv v → Kv v → ZMod q) (x y : (pl v).Completionˣ) : ZMod q :=
  c (cU v x) (cU v y)

theorem vunit_cE {v : Place k} {x : (pl v).Completionˣ} (h : (cp (pl v)).ord x = 0) :
    VUnit v (cU v x) := by
  rw [VUnit, coe_cU, cE_val, (cp (pl v)).valuation_eq_exp_neg_ord x.ne_zero, h]; simp

theorem vdeep_cE {v : Place k} {x : (pl v).Completionˣ} (h : x ∈ cong {cp (pl v)} 1) :
    VDeep v 1 ((cU v x : Kv v) - 1) := by
  rw [VDeep, coe_cU, ← map_one (cE v), ← map_sub, cE_val]; exact mem_cong11.1 h

theorem tsymC {v : Place k} {q : ℕ} {c : Kv v → Kv v → ZMod q} (C : TameSym v c) :
    TSym q (cp (pl v)) (symC c) where
  mr x y z := by simp only [symC, map_mul, Units.val_mul]; exact C.mul_right _ _ _ (cU v x).ne_zero (cU v y).ne_zero (cU v z).ne_zero
  skew x y := C.skew _ _ (cU v x).ne_zero (cU v y).ne_zero
  stein x y h := C.steinberg _ _ (cU v x).ne_zero (cU v y).ne_zero (by
    rw [coe_cU, coe_cU, ← map_add, h, map_one])
  units x y hx hy := C.units _ _ (vunit_cE hx) (vunit_cE hy)
  deep x y h := C.deep _ _ (cU v x).ne_zero (vdeep_cE h)

theorem exists_cU (v : Place k) {x : Kv v} (hx : x ≠ 0) : ∃ y, (cU v y : Kv v) = x :=
  ⟨Units.mk0 ((cE v).symm x) ((map_ne_zero _).2 hx), (cE v).apply_symm_apply x⟩

theorem symZero_of {v : Place k} {q : ℕ} {c : Kv v → Kv v → ZMod q}
    (h : ∀ x y, symC c x y = 0) : SymZero c := fun x y hx hy => by
  obtain ⟨x, rfl⟩ := exists_cU v hx
  obtain ⟨y, rfl⟩ := exists_cU v hy
  exact h x y

/-! ### The embedding at a split place -/

section Emb
variable {f : kˣ} [Fact (¬ IsSquare (f : k))]

theorem rootAt_mul {v : Place k} (h : LocSq v f) :
    rootAt v f * rootAt v f = algebraMap k (Kv v) f := by
  obtain ⟨r, hr⟩ := h
  exact Classical.epsilon_spec (p := fun s : Kv v => s * s = algebraMap k (Kv v) f) ⟨r, hr.symm⟩

/-- The embedding used by `evAt`. -/
def rho {v : Place k} (h : LocSq v f) : QE (f : k) →ₐ[k] (pl v).Completion :=
  qlift ((cE v).symm (rootAt v f)) (by rw [← map_mul, rootAt_mul h, cE_symm_alg])

theorem cE_rho {v : Place k} (h : LocSq v f) (z : QE (f : k)) :
    cE v (rho h z) = evAt v f (crd z) := by
  rw [map_crd, show rho h (qe (f : k) 0 1) = (cE v).symm (rootAt v f) by simp [rho, qlift_apply],
    map_add, map_mul, cE_alg, cE_alg, RingEquiv.apply_symm_apply]
  rfl

/-- The place induced by `rho`. -/
abbrev wAt {v : Place k} (h : LocSq v f) : Pl (Fq k) (QE (f : k)) := embPl (rho h)

/-- The symbol read on `k(√f)`. -/
def symQ {v : Place k} (h : LocSq v f) {q : ℕ} (c : Kv v → Kv v → ZMod q)
    (x y : (QE (f : k))ˣ) : ZMod q := symC c (eU (rho h) x) (eU (rho h) y)

theorem tsymQ {v : Place k} (h : LocSq v f) {q : ℕ} {c : Kv v → Kv v → ZMod q}
    (C : TameSym v c) : TSym q (wAt h) (symQ h c) := tsym_pull (tsymC C) (rho h)

theorem term_crd {v : Place k} (h : LocSq v f) {q : ℕ} (c : Kv v → Kv v → ZMod q)
    (x y : (QE (f : k))ˣ) : term v f c (crd (x : QE (f : k))) (crd (y : QE (f : k))) =
      symQ h c (quo x) y := by
  rw [term, ite_eq_left h, symQ, symC, quo, map_div, map_div, Units.val_div_eq_div_val]
  simp only [coe_cU, coe_eU, cE_rho, coe_cjU, crd_cj]

theorem dvd_wAt {v : Place k} (h : LocSq v f) {q : ℕ} (hd : q ∣ resCard v - 1) :
    q ∣ Nat.card (wAt h).ResidueField - 1 := by
  rw [card_up (by rw [dn_embPl]; exact split_of_emb (rho h)), dn_embPl, ← resCard_eq]; exact hd

/-! ### Depth and units in coordinates -/

open Classical in
/-- The places of `B`. -/
def plS (B : Finset (Place k)) : Finset (PK k) := B.image pl

theorem pl_mem_plS {B : Finset (Place k)} {v : Place k} : pl v ∈ plS B ↔ v ∈ B := by
  classical exact pl_inj.mem_finset_image

/-- A depth working on all of `B`. -/
def depB (f : kˣ) (B : Finset (Place k)) (n : ℕ) : ℕ := B.sup fun v => dep f (pl v) n

theorem qnear_of_cong {B : Finset (Place k)} {n : ℕ} {x : (QE (f : k))ˣ}
    (hx : x ∈ cong (up (QE (f : k)) (plS B)) (depB f B n)) {v : Place k} (hv : v ∈ B) :
    QNear v n (crd (x : QE (f : k))) := by
  obtain ⟨w, hw⟩ : ∃ w : Pl (Fq k) (QE (f : k)), dn k w = pl v := ⟨_, dn_abv _⟩
  have hm : w ∈ up (QE (f : k)) (plS B) := mem_up.2 (hw ▸ pl_mem_plS.2 hv)
  have := crd_of_cong (n := n) (hw ▸ Finset.le_sup (f := fun v => dep f (pl v) n) hv)
    (cong_single hx hm) (cong_single hx (cjP_mem_up hm))
  rw [hw] at this; exact this

theorem quo_mem_congB {S : Finset (PK k)} {e : ℕ} {x : (QE (f : k))ˣ}
    (hx : x ∈ cong (up (QE (f : k)) S) e) : quo x ∈ cong (up (QE (f : k)) S) e := fun w hw =>
  mem_cong1.1 (quo_mem_cong (cong_single hx hw) (cong_single hx (cjP_mem_up hw)))

open Classical in
/-- Places below the support of `x`. -/
def suppQ (x : (QE (f : k))ˣ) : Finset (PK k) := (pdiv (Fq k) x).support.image (dn k)

theorem ord_of_notMem {x : (QE (f : k))ˣ} {w : Pl (Fq k) (QE (f : k))}
    (h : dn k w ∉ suppQ x) : w.ord x = 0 := by
  classical
  by_contra h'
  exact h (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 (by rwa [pdiv_apply])))

theorem qunit_of_notMem {x : (QE (f : k))ˣ} {v : Place k} (hf : v.valuation k f = 1)
    (h : pl v ∉ suppQ x) : QUnit v f (crd (x : QE (f : k))) := by
  obtain ⟨w, hw⟩ : ∃ w : Pl (Fq k) (QE (f : k)), dn k w = pl v := ⟨_, dn_abv _⟩
  rw [← hw] at h
  have h1 := ord_of_notMem h
  have h2 : w.ord (cjU x) = 0 := by rw [ord_cjU]; exact ord_of_notMem (by rwa [dn_cjP])
  have hf0 : (dn k w).ord f = 0 := hw ▸ (val_one_iff f).1 hf
  have h3 := deep_crd w (a := 0) le_rfl (z := x) (by rw [hf0]; simpa using deep_of_ord0 h1)
    (by rw [hf0]; simpa using deep_of_ord0 h2)
  rw [hw] at h3
  refine ⟨h3.1, h3.2, (val_one_iff (Units.mk0 _ (qnrd_ne_zero x))).2 ?_⟩
  rw [← hw, ← ord_inc_eq_zero (w := w), coe_inc, Units.val_mk0, ← mul_cj, ← coe_cjU,
    ← Units.val_mul, ord_mulU, h1, h2, add_zero]

end Emb

end

end Reciprocity
