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
public import DegreeSixKernel.LatticeDecay.Ei.Plc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # An abstract class group of families. -/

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

/-- Data for a class group of families. -/
structure CG (ι G : Type) [CommGroup G] where
  V : Finset ι
  Gm : Subgroup G
  W : ι → Subgroup G
  le : ∀ v ∈ V, W v ≤ Gm

namespace CG
variable {ι G : Type} [CommGroup G] (C : CG ι G)

/-- `c` is admissible at `v`. -/
def Ok (v : ι) (c : G) : Prop := v ∈ C.V → c ∈ C.Gm

theorem ok_one (v : ι) : C.Ok v 1 := fun _ ↦ one_mem _
variable {C} in
theorem Ok.mul {v : ι} {c d : G} (h : C.Ok v c) (h' : C.Ok v d) : C.Ok v (c * d) :=
  fun hv ↦ mul_mem (h hv) (h' hv)
variable {C} in
theorem Ok.inv {v : ι} {c : G} (h : C.Ok v c) : C.Ok v c⁻¹ := fun hv ↦ inv_mem (h hv)
variable {C} in
theorem Ok.div {v : ι} {c d : G} (h : C.Ok v c) (h' : C.Ok v d) : C.Ok v (c / d) :=
  fun hv ↦ div_mem (h hv) (h' hv)
variable {C} in
theorem Ok.pow {v : ι} {c : G} (h : C.Ok v c) (n : ℕ) : C.Ok v (c ^ n) :=
  fun hv ↦ pow_mem (h hv) n

/-- Admissible families. -/
def Adm : Subgroup (ι → G) where
  carrier := {c | (Function.mulSupport c).Finite ∧ ∀ v, C.Ok v (c v)}
  one_mem' := ⟨by simp, C.ok_one⟩
  mul_mem' h h' := ⟨(h.1.union h'.1).subset (Function.mulSupport_mul _ _),
    fun v ↦ (h.2 v).mul (h'.2 v)⟩
  inv_mem' h := ⟨by simpa using h.1, fun v ↦ (h.2 v).inv⟩

/-- Families matched by a global element. -/
def Triv (c : ι → G) : Prop := ∃ g ∈ C.Gm, ∀ v, g⁻¹ * c v ∈ C.W v

def Rel : Subgroup C.Adm where
  carrier := {c | C.Triv c.1}
  one_mem' := ⟨1, one_mem _, fun v ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    refine ⟨g * g', mul_mem hg hg', fun v ↦ ?_⟩
    convert mul_mem (h v) (h' v) using 1
    simp only [Subgroup.coe_mul, Pi.mul_apply, mul_inv, div_eq_mul_inv]; ac_rfl
  inv_mem' := by
    rintro a ⟨g, hg, h⟩
    refine ⟨g⁻¹, inv_mem hg, fun v ↦ ?_⟩
    convert inv_mem (h v) using 1
    simp [mul_comm]

/-- The class group. -/
abbrev Cl : Type := C.Adm ⧸ C.Rel

/-- The class of an admissible family. -/
def mkc (c : C.Adm) : C.Cl := QuotientGroup.mk c

theorem mkc_mul (c d : C.Adm) : C.mkc (c * d) = C.mkc c * C.mkc d := rfl
theorem mkc_inv (c : C.Adm) : C.mkc c⁻¹ = (C.mkc c)⁻¹ := rfl
theorem mkc_one : C.mkc 1 = 1 := rfl
theorem mkc_eq_one {c : C.Adm} : C.mkc c = 1 ↔ C.Triv c.1 := QuotientGroup.eq_one_iff c

/-- The family concentrated at `v`. -/
def sgl (v : ι) (c : G) (h : C.Ok v c) : C.Adm :=
  ⟨Pi.mulSingle v c, (Set.finite_singleton v).subset Pi.mulSupport_mulSingle_subset, fun w ↦ by
    by_cases e : w = v
    · subst e; rwa [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne e]; exact C.ok_one w⟩

/-- The class of `c` at `v`. -/
def cl (v : ι) (c : G) : C.Cl := if h : C.Ok v c then C.mkc (C.sgl v c h) else 1

variable {C} {v : ι} {c d : G}

theorem cl_eq (h : C.Ok v c) : C.cl v c = C.mkc (C.sgl v c h) := dif_pos h

@[simp] theorem cl_one : C.cl v 1 = 1 := by
  rw [cl_eq (C.ok_one v), ← mkc_one]; congr 1; exact Subtype.ext (Pi.mulSingle_one v)

theorem cl_mul (h : C.Ok v c) (h' : C.Ok v d) : C.cl v (c * d) = C.cl v c * C.cl v d := by
  rw [cl_eq h, cl_eq h', cl_eq (h.mul h'), ← mkc_mul]; congr 1
  exact Subtype.ext (Pi.mulSingle_mul (f := fun _ ↦ G) v c d)

theorem cl_inv (h : C.Ok v c) : C.cl v c⁻¹ = (C.cl v c)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← cl_mul h.inv h, inv_mul_cancel, cl_one])

theorem cl_div (h : C.Ok v c) (h' : C.Ok v d) : C.cl v (c / d) = C.cl v c / C.cl v d := by
  rw [div_eq_mul_inv, cl_mul h h'.inv, cl_inv h', div_eq_mul_inv]

theorem cl_pow (h : C.Ok v c) (n : ℕ) : C.cl v (c ^ n) = C.cl v c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, cl_mul (h.pow n) h, ih]

theorem cl_of_mem (h : c ∈ C.W v) : C.cl v c = 1 := by
  rw [cl_eq fun hv ↦ C.le v hv h, mkc_eq_one]
  refine ⟨1, one_mem _, fun w ↦ ?_⟩
  simp only [inv_one, one_mul, sgl]
  by_cases e : w = v
  · subst e; rwa [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _

theorem cl_congr (h : C.Ok v c) (h' : d / c ∈ C.W v) : C.cl v d = C.cl v c := by
  have := cl_mul (c := d / c) (fun hv ↦ C.le v hv h') h
  rwa [div_mul_cancel, cl_of_mem h', one_mul] at this

theorem cl_zpow (hv : v ∉ C.V) (c : G) (n : ℤ) : C.cl v (c ^ n) = C.cl v c ^ n := by
  have ok : ∀ c, C.Ok v c := fun c h ↦ absurd h hv
  cases n with
  | ofNat n => simp [cl_pow (ok c)]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, cl_inv (ok _), cl_pow (ok c)]

variable (C)

/-- The total class of a family. -/
def tot (f : ι → G) : C.Cl := ∏ᶠ v, C.cl v (f v)

theorem fin_supp {f : ι → G} (h : (Function.mulSupport f).Finite) :
    (Function.mulSupport fun v ↦ C.cl v (f v)).Finite :=
  h.subset fun v hv e ↦ hv (by simp [e])

theorem tot_eq_sum {f : ι → G} (T : Finset ι) (h : ∀ v, f v ≠ 1 → v ∈ T) :
    C.tot f = ∏ v ∈ T, C.cl v (f v) :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ h v fun e ↦ hv (by simp [e])

theorem coe_prod {κ : Type} (T : Finset κ) (f : κ → C.Adm) :
    ((∏ i ∈ T, f i : C.Adm) : ι → G) = ∏ i ∈ T, (f i : ι → G) :=
  map_prod C.Adm.subtype f T

theorem tot_eq_mk (a : C.Adm) : C.tot a.1 = C.mkc a := by
  let T := a.2.1.toFinset
  have hT : ∀ v, a.1 v ≠ 1 → v ∈ T := fun v hv ↦ a.2.1.mem_toFinset.2 hv
  rw [C.tot_eq_sum T hT]
  have e : a = ∏ v ∈ T, C.sgl v (a.1 v) (a.2.2 v) := by
    apply Subtype.ext
    rw [coe_prod]; funext w
    rw [Finset.prod_apply]
    simp only [sgl]
    rw [Finset.prod_pi_mulSingle]
    split_ifs with hw
    · rfl
    · exact by_contra fun h ↦ hw (hT w h)
  conv_rhs => rw [e]
  rw [show C.mkc (∏ v ∈ T, C.sgl v (a.1 v) (a.2.2 v)) =
    ∏ v ∈ T, C.mkc (C.sgl v (a.1 v) (a.2.2 v)) from map_prod (QuotientGroup.mk' C.Rel) _ _]
  exact Finset.prod_congr rfl fun v _ ↦ cl_eq _

variable {C} {f f' : ι → G}

/-- Admissible families as a predicate. -/
def Ad (C : CG ι G) (f : ι → G) : Prop := f ∈ C.Adm

theorem Ad.fin (h : C.Ad f) : (Function.mulSupport f).Finite := h.1
theorem Ad.ok (h : C.Ad f) (v : ι) : C.Ok v (f v) := h.2 v
theorem Ad.mul (h : C.Ad f) (h' : C.Ad f') : C.Ad (f * f') := C.Adm.mul_mem h h'
theorem Ad.inv (h : C.Ad f) : C.Ad f⁻¹ := C.Adm.inv_mem h
theorem Ad.div (h : C.Ad f) (h' : C.Ad f') : C.Ad (f / f') := C.Adm.div_mem h h'
theorem Ad.pow (h : C.Ad f) (n : ℕ) : C.Ad (f ^ n) := C.Adm.pow_mem h n

theorem tot_eq_one (h : C.Ad f) : C.tot f = 1 ↔ C.Triv f :=
  (Iff.of_eq (congrArg (· = 1) (C.tot_eq_mk ⟨f, h⟩))).trans C.mkc_eq_one

theorem tot_mul (h : C.Ad f) (h' : C.Ad f') : C.tot (f * f') = C.tot f * C.tot f' := by
  rw [tot, tot, tot, ← finprod_mul_distrib (C.fin_supp h.fin) (C.fin_supp h'.fin)]
  exact finprod_congr fun v ↦ cl_mul (h.ok v) (h'.ok v)

theorem tot_inv (h : C.Ad f) : C.tot f⁻¹ = (C.tot f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← tot_mul h.inv h, inv_mul_cancel]; exact (tot_eq_one C.Adm.one_mem).2
      ⟨1, one_mem _, fun v ↦ by simp⟩)

theorem tot_div (h : C.Ad f) (h' : C.Ad f') : C.tot (f / f') = C.tot f / C.tot f' := by
  rw [div_eq_mul_inv, tot_mul h h'.inv, tot_inv h', div_eq_mul_inv]

theorem tot_pow (h : C.Ad f) (n : ℕ) : C.tot (f ^ n) = C.tot f ^ n := by
  rw [show C.tot (f ^ n) = C.mkc ((⟨f, h⟩ : C.Adm) ^ n) from C.tot_eq_mk ((⟨f, h⟩ : C.Adm) ^ n),
    show C.tot f = C.mkc ⟨f, h⟩ from C.tot_eq_mk ⟨f, h⟩]
  exact map_pow (QuotientGroup.mk' C.Rel) _ _

theorem tot_congr (h : C.Ad f) (h' : ∀ v, f' v / f v ∈ C.W v) : C.tot f' = C.tot f :=
  finprod_congr fun v ↦ cl_congr (h.ok v) (h' v)

/-- The family equal to `g` on `T`. -/
def cst (T : Finset ι) (g : G) : ι → G := fun v ↦ if v ∈ T then g else 1

theorem ad_cst {g : G} (hg : g ∈ C.Gm) (T : Finset ι) : C.Ad (cst T g) :=
  ⟨T.finite_toSet.subset fun v hv ↦ by_contra fun h ↦ hv (if_neg h), fun v _ ↦ by
    unfold cst; split_ifs
    · exact hg
    · exact one_mem _⟩

theorem tot_cst {g : G} (hg : g ∈ C.Gm) {T : Finset ι} (hT : ∀ v ∉ T, g ∈ C.W v) :
    C.tot (cst T g) = 1 := (tot_eq_one (ad_cst hg T)).2 ⟨g, hg, fun v ↦ by
  unfold cst; split_ifs with hv
  · rw [inv_mul_cancel]; exact one_mem _
  · rw [mul_one]; exact inv_mem (hT v hv)⟩

/-- Correcting a family by a global element does not change its class. -/
theorem exists_corr (h : C.Ad f) {g : G} (hg : g ∈ C.Gm) (hfin : {v | g ∉ C.W v}.Finite) :
    ∃ f' : ι → G, C.Ad f' ∧ C.tot f' = C.tot f ∧ (∀ v, g⁻¹ * f v / f' v ∈ C.W v) := by
  let T := (h.fin.union hfin).toFinset
  have hT : ∀ v ∉ T, f v = 1 ∧ g ∈ C.W v := fun v hv ↦ by
    simpa [T] using hv
  refine ⟨f / cst T g, h.div (ad_cst hg T), ?_, fun v ↦ ?_⟩
  · rw [tot_div h (ad_cst hg T), tot_cst hg fun v hv ↦ (hT v hv).2, div_one]
  · simp only [Pi.div_apply, cst]
    split_ifs with hv
    · rw [div_eq_inv_mul (f v) g, div_self']; exact one_mem _
    · rw [(hT v hv).1, div_one, div_one, mul_one]; exact inv_mem (hT v hv).2

/-- A family supported outside `V`. -/
theorem ad_off (h : (Function.mulSupport f).Finite) (hV : ∀ v ∈ C.V, f v = 1) : C.Ad f :=
  ⟨h, fun v hv ↦ by rw [hV v hv]; exact one_mem _⟩

theorem tot_mem_of_off {H : Subgroup C.Cl} {A : Finset ι} (h : C.Ad f) {g : G} (hg : g ∈ C.Gm)
    (h1 : ∀ v, v ∉ A → g⁻¹ * f v ∈ C.W v) (h2 : ∀ v ∈ A, C.cl v (g⁻¹ * f v) ∈ H) :
    C.tot f ∈ H := by
  let f' : ι → G := fun v ↦ if v ∈ A then g⁻¹ * f v else 1
  have h' : C.Ad f' := ⟨A.finite_toSet.subset fun v hv ↦ by_contra fun hn ↦ hv (if_neg hn),
    fun v hv ↦ by
      simp only [f']; split_ifs
      · exact mul_mem (inv_mem hg) (h.ok v hv)
      · exact one_mem _⟩
  have : C.tot (f / f') = 1 := (tot_eq_one (h.div h')).2 ⟨g, hg, fun v ↦ by
    simp only [Pi.div_apply, f']; split_ifs with hv
    · rw [div_eq_mul_inv, ← mul_assoc, mul_inv_cancel]; exact one_mem _
    · rw [div_one]; exact h1 v hv⟩
  rw [tot_div h h', div_eq_one] at this
  rw [this, C.tot_eq_sum A fun v hv ↦ by_contra fun hn ↦ hv (if_neg hn)]
  exact prod_mem fun v hv ↦ by simp only [f', if_pos hv]; exact h2 v hv

/-- Finiteness from a finite generating set of torsion elements. -/
theorem finite_of_gen (S : Finset C.Cl) (hS : ∀ s ∈ S, IsOfFinOrder s)
    (h : ∀ f, C.Ad f → C.tot f ∈ Subgroup.closure (S : Set C.Cl)) : Finite C.Cl := by
  have htop : Subgroup.closure (S : Set C.Cl) = ⊤ := eq_top_iff.2 fun x _ ↦ by
    induction x using QuotientGroup.induction_on with
    | H a => have := h a.1 a.2; rwa [C.tot_eq_mk a] at this
  have : Group.FG C.Cl := Group.isMulFG_iff.2 ⟨S, htop⟩
  have ht : CommGroup.torsion C.Cl = ⊤ := eq_top_iff.2 (htop ▸ (Subgroup.closure_le _).2 hS)
  exact CommGroup.finite_of_fg_isMulTorsion _ fun x ↦ (show x ∈ CommGroup.torsion C.Cl from ht ▸ trivial)

end CG

/-- Exponents below the order of the group suffice. -/
theorem exists_exp {ι Q : Type} [CommGroup Q] [Finite Q] (A : Finset ι) (a : ι → Q) {x : Q}
    (hx : x ∈ Subgroup.closure (a '' A)) :
    ∃ i : ι → ℕ, (∀ p, i p < Nat.card Q) ∧ ∏ p ∈ A, a p ^ i p = x := by
  have hn : 0 < Nat.card Q := Nat.card_pos
  let R : Q → Prop := fun x ↦ ∃ i : ι → ℕ, ∏ p ∈ A, a p ^ i p = x
  have hmul : ∀ x y, R x → R y → R (x * y) := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, by simp [pow_add, Finset.prod_mul_distrib]⟩
  have hpow : ∀ x (n : ℕ), R x → R (x ^ n) := by
    rintro _ n ⟨i, rfl⟩
    exact ⟨fun p ↦ i p * n, by simp [pow_mul, Finset.prod_pow]⟩
  have hR : R x := by
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨Pi.single p 1, by simp [Pi.single_apply, apply_ite, Finset.mem_coe.1 hp]⟩
    | one => exact ⟨0, by simp⟩
    | mul x y _ _ hx hy => exact hmul x y hx hy
    | inv x _ hx =>
      convert hpow x (Nat.card Q - 1) hx using 1
      rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel hn, pow_card_eq_one']
  obtain ⟨i, rfl⟩ := hR
  exact ⟨fun p ↦ i p % Nat.card Q, fun p ↦ Nat.mod_lt _ hn,
    Finset.prod_congr rfl fun p _ ↦ pow_mod_natCard _ _⟩

/-- The abstract form of `solve`. -/
theorem solve_abs {ι Q : Type} [CommGroup Q] [Finite Q] (A : Finset ι) (a b : ι → Q) {x y : Q}
    (hx : x ∈ Subgroup.closure (a '' A))
    (hxy : x / y ∈ Subgroup.closure ((fun p ↦ a p / b p) '' A)) :
    ∃ i i' : ι → ℕ, (∀ p, i p < Nat.card Q ∧ i' p < Nat.card Q) ∧
      x * ∏ p ∈ A, a p ^ (i p + i' p) = 1 ∧
      y * ∏ p ∈ A, b p ^ i p * a p ^ i' p = 1 := by
  obtain ⟨i, hi, e⟩ := exists_exp A (fun p ↦ a p / b p) (inv_mem hxy)
  have h1 : (∏ p ∈ A, a p ^ i p) ∈ Subgroup.closure (a '' A) :=
    prod_mem fun p hp ↦ pow_mem (Subgroup.subset_closure (Set.mem_image_of_mem a hp)) _
  obtain ⟨i', hi', e'⟩ := exists_exp A a (inv_mem (mul_mem hx h1))
  refine ⟨i, i', fun p ↦ ⟨hi p, hi' p⟩, ?_, ?_⟩
  · simp only [pow_add, Finset.prod_mul_distrib, e', ← mul_assoc, mul_inv_cancel]
  · rw [Finset.prod_mul_distrib, e']
    simp only [div_pow, Finset.prod_div_distrib] at e
    rw [div_eq_iff_eq_mul] at e
    rw [e]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_div, ofMul_one]
    abel

end

end LatticeDecay.Ei
end
