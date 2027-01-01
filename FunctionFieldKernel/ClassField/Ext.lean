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

public import FunctionFieldKernel.ClassField.RayMain
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
public import TauCeti.FieldTheory.FunctionField.Different.Divisor
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm

/-! Places and divisors in finite extensions of function fields. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]

variable (K) in
/-- The place below. -/
abbrev dn (w : Pl F L) : Pl F K := w.restrict F K
variable (K) in
/-- Ramification index. -/
abbrev ram (w : Pl F L) : ℕ := TauCeti.Place.ramificationIdx K w
variable (K) in
/-- Residue degree. -/
abbrev ine (w : Pl F L) : ℕ := TauCeti.Place.relativeDegree F K w

theorem ram_pos (w : Pl F L) : 0 < ram K w := TauCeti.Place.ramificationIdx_pos K w
theorem ine_pos (w : Pl F L) : 0 < ine K w := TauCeti.Place.one_le_relativeDegree F K w

theorem ord_alg (w : Pl F L) (x : K) : w.ord (algebraMap K L x) = ram K w * (dn K w).ord x :=
  w.ord_algebraMap_restrict F K x

theorem deg_up (w : Pl F L) : w.degree = (dn K w).degree * ine K w :=
  w.degree_eq_degree_restrict_mul_relativeDegree F K

variable (L) in
/-- The places above `v`. -/
def fib (v : Pl F K) : Finset (Pl F L) :=
  (TauCeti.Place.finite_setOf_restrict_eq (k' := F) (F' := L) F K v).toFinset

theorem mem_fib {v : Pl F K} {w : Pl F L} : w ∈ fib L v ↔ dn K w = v := Set.Finite.mem_toFinset _

theorem self_mem_fib (w : Pl F L) : w ∈ fib L (dn K w) := mem_fib.2 rfl

open Classical in
variable (L) in
/-- The places above `S`. -/
def up (S : Finset (Pl F K)) : Finset (Pl F L) := S.biUnion (fib L)

theorem mem_up {S : Finset (Pl F K)} {w : Pl F L} : w ∈ up L S ↔ dn K w ∈ S := by
  classical simp [up, mem_fib]

theorem card_fib_le (v : Pl F K) : (fib L v).card ≤ Module.finrank K L := by
  rw [fib, ← Set.ncard_eq_toFinset_card _ (TauCeti.Place.finite_setOf_restrict_eq F K v)]
  exact TauCeti.Place.ncard_setOf_restrict_eq_le_finrank F K v

variable (L) in
/-- `v` splits completely in `L`. -/
abbrev Split (v : Pl F K) : Prop := v.IsSplitCompletely (k' := F) (F' := L)

theorem card_fib_of_split {v : Pl F K} (h : Split L v) : (fib L v).card = Module.finrank K L := by
  rw [fib, ← Set.ncard_eq_toFinset_card _ (TauCeti.Place.finite_setOf_restrict_eq F K v)]
  exact (v.isSplitCompletely_def).1 h

theorem split_iff_card {v : Pl F K} : Split L v ↔ (fib L v).card = Module.finrank K L := by
  rw [fib, ← Set.ncard_eq_toFinset_card _ (TauCeti.Place.finite_setOf_restrict_eq F K v)]
  exact v.isSplitCompletely_def

theorem split_iff [Algebra.IsSeparable K L] {v : Pl F K} :
    Split L v ↔ ∀ w : Pl F L, dn K w = v → ram K w = 1 ∧ ine K w = 1 :=
  v.isSplitCompletely_iff_forall_ramificationIdx_eq_one_and_relativeDegree_eq_one

theorem ine_of_split {v : Pl F K} (h : Split L v) {w : Pl F L} (hw : dn K w = v) : ine K w = 1 :=
  TauCeti.Place.IsSplitCompletely.relativeDegree_eq_one h hw

theorem ram_of_split {v : Pl F K} (h : Split L v) {w : Pl F L} (hw : dn K w = v) : ram K w = 1 :=
  TauCeti.Place.IsSplitCompletely.ramificationIdx_eq_one h hw

variable (K L) in
/-- `Kˣ → Lˣ`. -/
def inc : Kˣ →* Lˣ := Units.map (algebraMap K L : K →* L)

variable (K L) in
/-- The norm `Lˣ → Kˣ`. -/
def nrm : Lˣ →* Kˣ := Units.map (Algebra.norm K)

@[simp] theorem coe_inc (x : Kˣ) : (inc K L x : L) = algebraMap K L x := rfl
@[simp] theorem coe_nrm (x : Lˣ) : (nrm K L x : K) = Algebra.norm K (x : L) := rfl

theorem inc_inj : Function.Injective (inc K L) := Units.map_injective (algebraMap K L).injective

/-- The action of an automorphism on `Lˣ`. -/
def gal (σ : Gal(L/K)) : Lˣ →* Lˣ := Units.map (σ : L →* L)

@[simp] theorem coe_gal (σ : Gal(L/K)) (x : Lˣ) : (gal σ x : L) = σ x := rfl

theorem gal_inc (σ : Gal(L/K)) (x : Kˣ) : gal σ (inc K L x) = inc K L x := Units.ext (σ.commutes _)

theorem nrm_inc (x : Kˣ) : nrm K L (inc K L x) = x ^ Module.finrank K L :=
  Units.ext (by simp [Algebra.norm_algebraMap])

theorem ord_gal (σ : Gal(L/K)) (w : Pl F L) (x : L) : w.ord (σ x) = (σ⁻¹ • w).ord x := by
  rw [TauCeti.Place.ord_smul]; rfl

theorem dn_smul (σ : Gal(L/K)) (w : Pl F L) : dn K (σ • w) = dn K w :=
  TauCeti.Place.restrict_smul σ w

theorem deep_alg {w : Pl F L} {a : ℤ} {x : K} :
    Deep w (ram K w * a) (algebraMap K L x) ↔ Deep (dn K w) a x := by
  by_cases hx : x = 0
  · subst hx; simp [deep_zero]
  rw [deep_iff hx, deep_iff (by simpa using hx), ord_alg]
  exact mul_le_mul_iff_right₀ (by exact_mod_cast ram_pos w)

theorem deep_alg_of_le {w : Pl F L} {a b : ℤ} {x : K} (h : Deep (dn K w) a x)
    (hb : b ≤ ram K w * a) : Deep w b (algebraMap K L x) := (deep_alg.2 h).mono hb

theorem deep_alg0 {w : Pl F L} {x : K} : Deep w 0 (algebraMap K L x) ↔ Deep (dn K w) 0 x := by
  simpa using deep_alg (w := w) (a := 0) (x := x)

theorem deep_of_nonneg {v : Pl F K} {a : ℤ} {x : K} : Deep v a x ↔ 0 ≤ v.ord x - a ∨ x = 0 := by
  by_cases hx : x = 0
  · simp [hx, deep_zero]
  · simp [hx, deep_iff hx]

theorem deep_int {v : Pl F K} {x : K} : Deep v 0 x ↔ x ∈ v.integers := Iff.trans deep_zero_iff Iff.rfl

theorem deep_gal {σ : Gal(L/K)} {w : Pl F L} {a : ℤ} {x : L} :
    Deep w a (σ x) ↔ Deep (σ⁻¹ • w) a x := by
  unfold Deep; rw [TauCeti.Place.valuation_smul]; rfl

variable [FF F K] [FF F L]

theorem ff_ext (F K L : Type) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] [FiniteDimensional K L] [FF F K] : FF F L :=
  ⟨(ff (F := F) (K := K)).finite_extension⟩

theorem sum_fib (v : Pl F K) : ∑ w ∈ fib L v, ram K w * ine K w = Module.finrank K L :=
  TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField F K ff v
    fun _ => mem_fib

variable (L) in
/-- Some place above `v`. -/
def abv (v : Pl F K) : Pl F L := (TauCeti.Place.restrict_surjective (k' := F) (F' := L) ff v).choose

theorem dn_abv (v : Pl F K) : dn K (abv L v) = v :=
  (TauCeti.Place.restrict_surjective (k' := F) (F' := L) ff v).choose_spec

theorem finite_ram [Algebra.IsSeparable K L] : {w : Pl F L | ram K w ≠ 1}.Finite :=
  TauCeti.Place.finite_setOf_ramificationIdx_ne_one F K ff

variable (K L) in
/-- The ramified places. -/
def rams [Algebra.IsSeparable K L] : Finset (Pl F K) :=
  open Classical in (finite_ram (F := F) (K := K) (L := L)).toFinset.image (dn K)

theorem ram_eq_one [Algebra.IsSeparable K L] {w : Pl F L} (h : dn K w ∉ rams K L) : ram K w = 1 := by
  classical
  by_contra h'
  exact h (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 h'))

variable (K L) in
/-- The norm of divisors. -/
def dnorm : Dv F L →+ Dv F K :=
  Finsupp.liftAddHom fun w => (Finsupp.singleAddHom (dn K w)).comp (AddMonoidHom.mulLeft (ine K w))

theorem dnorm_single (w : Pl F L) (n : ℤ) :
    dnorm K L (Finsupp.single w n) = Finsupp.single (dn K w) (ine K w * n) :=
  Finsupp.liftAddHom_apply_single _ _ _

open Classical in
theorem dnorm_apply (D : Dv F L) (v : Pl F K) :
    dnorm K L D v = ∑ w ∈ fib L v, ine K w * D w := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add w n D _ _ ih =>
    rw [map_add, Finsupp.add_apply, ih, dnorm_single]
    simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib, Finsupp.single_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq, mem_fib]

theorem deg_dnorm (D : Dv F L) : Divisor.degree (dnorm K L D) = Divisor.degree D := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add w n D _ _ ih =>
    rw [map_add, map_add, map_add, ih, dnorm_single, Divisor.degree_single, Divisor.degree_single,
      deg_up (K := K) w]
    push_cast; ring

theorem ord_inc (w : Pl F L) (x : Kˣ) : w.ord (inc K L x) = ram K w * (dn K w).ord x := ord_alg w (x : K)

theorem ord_inc_eq_zero {w : Pl F L} {x : Kˣ} : w.ord (inc K L x) = 0 ↔ (dn K w).ord x = 0 := by
  rw [ord_inc (L := L)]; simp [(ram_pos (K := K) w).ne']

section Galois
variable [IsGalois K L]

theorem split_dn_iff (w : Pl F L) : Split L (dn K w) ↔ ram K w = 1 ∧ ine K w = 1 :=
  w.isSplitCompletely_iff_ramificationIdx_eq_one_and_relativeDegree_eq_one

theorem exists_smul {w w' : Pl F L} (h : dn K w = dn K w') : ∃ σ : Gal(L/K), σ • w = w' :=
  TauCeti.Place.exists_smul_eq_of_restrict_eq h

theorem ram_eq {w w' : Pl F L} (h : dn K w = dn K w') : ram K w = ram K w' :=
  TauCeti.Place.ramificationIdx_eq_of_restrict_eq h

theorem ine_eq {w w' : Pl F L} (h : dn K w = dn K w') : ine K w = ine K w' :=
  TauCeti.Place.relativeDegree_eq_of_restrict_eq h

theorem card_fib_mul (w : Pl F L) :
    (fib L (dn K w)).card * (ram K w * ine K w) = Module.finrank K L := by
  rw [fib, ← Set.ncard_eq_toFinset_card _ (TauCeti.Place.finite_setOf_restrict_eq F K _)]
  exact w.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank

theorem inc_nrm (x : Lˣ) : inc K L (nrm K L x) = ∏ σ : Gal(L/K), gal σ x :=
  Units.ext (by rw [Units.coe_prod]; exact Algebra.norm_eq_prod_automorphisms K _)

theorem ord_nrm_mul (w : Pl F L) (x : Lˣ) :
    ram K w * (dn K w).ord (nrm K L x) = ∑ σ : Gal(L/K), (σ • w).ord x := by
  rw [← ord_inc (L := L), inc_nrm, Units.coe_prod, w.ord_prod _ fun σ _ => (gal σ x).ne_zero]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ord_gal σ w x

/-- The order of a norm in a Galois extension. -/
theorem ord_nrm (v : Pl F K) (x : Lˣ) : v.ord (nrm K L x) = ∑ w ∈ fib L v, ine K w * w.ord x := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w : Pl F L, dn K w = v := ⟨_, dn_abv v⟩
  have h1 : ∑ w' ∈ fib L (dn K w), (ram K w * (dn K w).ord (nrm K L x) : ℤ) =
      ∑ σ ∈ (Finset.univ : Finset Gal(L/K)), ∑ w' ∈ fib L (dn K w), w'.ord x := by
    have h0 : ∀ w' ∈ fib L (dn K w), (ram K w * (dn K w).ord (nrm K L x) : ℤ) =
        ∑ σ : Gal(L/K), (σ • w').ord x := fun w' hw' => by
      have e := mem_fib.1 hw'
      have := ord_nrm_mul (K := K) w' x
      rwa [ram_eq e, e] at this
    rw [Finset.sum_congr rfl h0, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Finset.sum_nbij' (fun w' : Pl F L => σ • w') (fun w' : Pl F L => σ⁻¹ • w') (fun w' h => ?_) (fun w' h => ?_) (by simp) (by simp)
      fun _ _ => rfl <;> rw [mem_fib, dn_smul] <;> exact mem_fib.1 h
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, ← card_fib_mul (K := K) w, nsmul_eq_mul, nsmul_eq_mul] at h1
  rw [Finset.sum_congr rfl fun w' hw' => by rw [ine_eq (mem_fib.1 hw')], ← Finset.mul_sum]
  have hc : (0 : ℤ) < (fib L (dn K w)).card * ram K w := by
    have := Finset.card_pos.2 ⟨w, self_mem_fib (K := K) w⟩
    have := ram_pos (K := K) w
    positivity
  refine mul_left_cancel₀ hc.ne' ?_
  push_cast at h1
  linear_combination h1

theorem dnorm_pdiv (x : Lˣ) : dnorm K L (pdiv F x) = pdiv F (nrm K L x) :=
  Finsupp.ext fun v => by rw [dnorm_apply, pdiv_apply, ord_nrm (L := L)]; simp

end Galois

end

end ClassField
