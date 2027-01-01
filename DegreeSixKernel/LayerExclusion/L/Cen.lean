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
public import DegreeSixKernel.LayerExclusion.L.Inv
public import DegreeSixKernel.LayerExclusion.L.InvSet
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Central extensions with kernel of exponent two -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open scoped commutatorElement

theorem cm_eq_one {G : Type*} [Group G] {a b : G} : cm a b = 1 ↔ Commute a b := by
  rw [cm, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]; rfl

theorem map_cm {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) :
    f (cm a b) = cm (f a) (f b) := by simp [cm]

theorem cm_mem_ker {G H : Type*} [Group G] [Group H] {f : G →* H} {a b : G} :
    cm a b ∈ f.ker ↔ Commute (f a) (f b) := by
  rw [MonoidHom.mem_ker, map_cm, cm_eq_one]

/-- `π` is a central extension whose kernel has exponent dividing two. -/
structure Cen2 {B A : Type*} [Group B] [Group A] (π : B →* A) : Prop where
  surj : Function.Surjective π
  cen : ∀ z, π z = 1 → ∀ b, Commute z b
  sq : ∀ z, π z = 1 → z * z = 1

namespace Cen2

variable {B A : Type*} [Group B] [Group A] {π : B →* A} (h : Cen2 π)
include h

/-- A chosen lift. -/
def lf (a : A) : B := Function.surjInv h.surj a

@[simp] theorem π_lf (a : A) : π (h.lf a) = a := Function.surjInv_eq h.surj a

omit h in
theorem exists_of_eq {b b' : B} (e : π b = π b') : ∃ z, π z = 1 ∧ b' = b * z :=
  ⟨b⁻¹ * b', by simp [e], by simp⟩

theorem cm_cen {a b : B} (hab : Commute (π a) (π b)) (c : B) : Commute (cm a b) c :=
  h.cen _ (cm_mem_ker.2 hab) c

theorem cm_mul_cen_left {z : B} (hz : π z = 1) (a b : B) : cm (a * z) b = cm a b := by
  have : a * z * b * (a * z)⁻¹ = a * (z * b) * z⁻¹ * a⁻¹ := by group
  rw [cm, cm, this, (h.cen z hz b).eq]; group

theorem cm_mul_cen_right {z : B} (hz : π z = 1) (a b : B) : cm a (b * z) = cm a b := by
  have : a * (b * z) * a⁻¹ * (b * z)⁻¹ = a * b * (z * a⁻¹) * z⁻¹ * b⁻¹ := by group
  rw [cm, cm, this, (h.cen z hz a⁻¹).eq]; group

theorem cm_congr {a a' b b' : B} (ha : π a = π a') (hb : π b = π b') : cm a b = cm a' b' := by
  obtain ⟨z, hz, rfl⟩ := exists_of_eq ha
  obtain ⟨w, hw, rfl⟩ := exists_of_eq hb
  rw [h.cm_mul_cen_left hz, h.cm_mul_cen_right hw]

theorem commute_congr {a a' b b' : B} (ha : π a = π a') (hb : π b = π b')
    (hc : Commute a b) : Commute a' b' := by
  rw [← cm_eq_one, ← h.cm_congr ha hb, cm_eq_one]; exact hc

theorem conj_congr {a a' : B} (ha : π a = π a') (b : B) : a * b * a⁻¹ = a' * b * a'⁻¹ := by
  obtain ⟨z, hz, rfl⟩ := exists_of_eq ha
  rw [mul_assoc a z, (h.cen z hz b).eq]; group

/-- The square of a lift does not depend on the lift. -/
theorem sq_congr {a a' : B} (ha : π a = π a') : a * a = a' * a' := by
  obtain ⟨z, hz, rfl⟩ := exists_of_eq ha
  calc a * a = a * a * (z * z) := by rw [h.sq z hz, mul_one]
    _ = a * (a * z) * z := by group
    _ = a * (z * a) * z := by rw [(h.cen z hz a).eq]
    _ = _ := by group

theorem pow_mul_cen {z : B} (hz : π z = 1) (a : B) (n : ℕ) : (a * z) ^ n = a ^ n * z ^ n :=
  (h.cen z hz a).symm.mul_pow n

theorem odd_pow_cen {z : B} (hz : π z = 1) {n : ℕ} (hn : Odd n) : z ^ n = z := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, pow_mul, pow_two, h.sq z hz, one_pow, one_mul]

/-- Two lifts of one element agree if odd powers of both lie in a subgroup meeting the
kernel trivially. -/
theorem eq_of_odd {O : Subgroup B} (hO : ∀ z ∈ O, π z = 1 → z = 1) {a b : B} (e : π a = π b)
    {m n : ℕ} (hm : Odd m) (hn : Odd n) (ha : a ^ m ∈ O) (hb : b ^ n ∈ O) : a = b := by
  obtain ⟨z, hz, rfl⟩ := exists_of_eq e
  have h1 : a ^ (m * n) ∈ O := by rw [pow_mul]; exact pow_mem ha n
  have h2 : (a * z) ^ (m * n) ∈ O := by rw [pow_mul']; exact pow_mem hb m
  rw [h.pow_mul_cen hz, h.odd_pow_cen hz (hm.mul hn)] at h2
  rw [hO z ((Subgroup.mul_mem_cancel_left _ h1).1 h2) hz, mul_one]

theorem cm_mul_left {a a' b : B} (hb : Commute (π a') (π b)) :
    cm (a * a') b = cm a' b * cm a b := by
  have : cm (a * a') b = a * cm a' b * a⁻¹ * cm a b := by simp only [cm]; group
  rw [this, ← (h.cm_cen hb a).eq, mul_inv_cancel_right]

theorem cm_mul_right {a b b' : B} (hb : Commute (π a) (π b')) :
    cm a (b * b') = cm a b * cm a b' := by
  have : cm a (b * b') = cm a b * (b * cm a b' * b⁻¹) := by simp only [cm]; group
  rw [this, ← (h.cm_cen hb b).eq, mul_inv_cancel_right]

/-- Lifts of squares commute with lifts of commuting elements. -/
theorem commute_sq {a b : B} (hab : Commute (π a) (π b)) : Commute (a * a) b := by
  rw [← cm_eq_one, h.cm_mul_left hab]
  exact h.sq _ (cm_mem_ker.2 hab)

/-- The subgroup of elements whose image commutes with `π b`. -/
def cenB (π : B →* A) (b : B) : Subgroup B := (Subgroup.centralizer {π b}).comap π

omit h in
theorem mem_cenB {a b : B} : a ∈ cenB π b ↔ Commute (π a) (π b) := by
  simp [cenB, Subgroup.mem_centralizer_singleton_iff]

/-- The commutator homomorphism `a ↦ [a, b]`. -/
def cmHom (b : B) : cenB π b →* B where
  toFun a := cm a b
  map_one' := by simp [cm]
  map_mul' x y := by
    rw [Subgroup.coe_mul, h.cm_mul_left (mem_cenB.1 y.2)]
    exact (h.cm_cen (mem_cenB.1 y.2) _).eq

/-- Commutators of lifts commute with lifts of elements commuting with both. -/
theorem commute_cm {a a' b : B} (h1 : Commute (π a) (π b)) (h2 : Commute (π a') (π b)) :
    Commute (cm a a') b := by
  rw [← cm_eq_one]
  have := map_cm (h.cmHom b) ⟨a, mem_cenB.2 h1⟩ ⟨a', mem_cenB.2 h2⟩
  change cm (cm a a') b = cm (cm a b) (cm a' b) at this
  rw [this, cm_eq_one]
  exact h.cm_cen h1 _

/-- Lifts of elements of a perfect group commute with lifts of elements commuting with it. -/
theorem commute_of_perfect {L : Type*} [Group L] (hL : commutator L = ⊤) (f : L →* A) {b : B}
    (hb : ∀ g, Commute (f g) (π b)) {a : B} {g : L} (ha : π a = f g) : Commute a b := by
  let φ : L →* B :=
    { toFun := fun g => cm (h.lf (f g)) b
      map_one' := by
        rw [h.cm_congr (a' := 1) (by simp) rfl]; simp [cm]
      map_mul' := fun g g' => by
        have k : Commute (π (h.lf (f g'))) (π b) := by rw [π_lf]; exact hb g'
        rw [h.cm_congr (a' := h.lf (f g) * h.lf (f g')) (by simp) rfl, h.cm_mul_left k]
        exact (h.cm_cen k _).eq }
  have hle : commutator L ≤ φ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, commutatorElement_def]
    change φ (cm x y) = 1
    rw [map_cm, cm_eq_one]
    exact h.cm_cen (by rw [π_lf]; exact hb x) _
  rw [hL, top_le_iff] at hle
  have : cm (h.lf (f g)) b = 1 := MonoidHom.mem_ker.1 (hle ▸ Subgroup.mem_top g)
  exact h.commute_congr (by rw [π_lf, ha]) rfl (cm_eq_one.1 this)

/-- The canonical lift of a square: the square of any lift of `a`. -/
def sqL (a : A) : B := h.lf a * h.lf a

@[simp] theorem π_sqL (a : A) : π (h.sqL a) = a * a := by simp [sqL]

theorem sqL_eq {a : A} {b : B} (e : π b = a) : h.sqL a = b * b :=
  h.sq_congr (by rw [π_lf, e])

theorem commute_sqL {a : A} {b : B} (ha : Commute a (π b)) : Commute (h.sqL a) b :=
  h.commute_sq (by rwa [π_lf])

theorem conj_sqL {a : A} (b : B) : b * h.sqL a * b⁻¹ = h.sqL (π b * a * (π b)⁻¹) := by
  rw [h.sqL_eq (a := π b * a * (π b)⁻¹) (b := b * h.lf a * b⁻¹) (by simp), sqL]; group

theorem map_sqL (f : B →* B) (g : A →* A) (hf : ∀ b, π (f b) = g (π b)) (a : A) :
    f (h.sqL a) = h.sqL (g a) := by
  rw [h.sqL_eq (a := g a) (b := f (h.lf a)) (by simp [hf]), sqL, map_mul]

/-- The canonical lift of a one-parameter group `u : V → A` on which `2` is invertible:
the fourth power of a lift of `u (x / 4)`. -/
def canL {V : Type*} [AddCommGroup V] [Module ℚ V] (u : Multiplicative V →* A) :
    Multiplicative V →* B :=
  have key : ∀ x y : V, h.sqL (u (.ofAdd ((1 / 2 : ℚ) • (x + y)))) =
      h.sqL (u (.ofAdd ((1 / 2 : ℚ) • x))) * h.sqL (u (.ofAdd ((1 / 2 : ℚ) • y))) := by
    intro x y
    have hcm : ∀ s t : V, Commute (u (.ofAdd s)) (u (.ofAdd t)) := fun s t =>
      (Commute.all _ _).map u
    rw [h.sqL_eq (b := h.sqL (u (.ofAdd ((1 / 4 : ℚ) • x))) * h.sqL (u (.ofAdd ((1 / 4 : ℚ) • y))))
      (by
        simp only [map_mul, π_sqL, ← map_mul u, ← ofAdd_add]
        congr 2; module),
      h.sqL_eq (a := u (.ofAdd ((1 / 2 : ℚ) • x))) (b := h.sqL (u (.ofAdd ((1 / 4 : ℚ) • x))))
      (by simp only [π_sqL, ← map_mul, ← ofAdd_add]; congr 2; module),
      h.sqL_eq (a := u (.ofAdd ((1 / 2 : ℚ) • y))) (b := h.sqL (u (.ofAdd ((1 / 4 : ℚ) • y))))
      (by simp only [π_sqL, ← map_mul, ← ofAdd_add]; congr 2; module)]
    have hc := h.commute_sqL (a := u (.ofAdd ((1 / 4 : ℚ) • y)))
      (b := h.sqL (u (.ofAdd ((1 / 4 : ℚ) • x)))) (by rw [π_sqL]; exact (hcm _ _).mul_right (hcm _ _))
    rw [mul_assoc, ← mul_assoc (h.sqL (u (.ofAdd ((1 / 4 : ℚ) • y)))), hc.eq]; group
  MonoidHom.mk' (fun x => h.sqL (u (.ofAdd ((1 / 2 : ℚ) • x.toAdd)))) fun x y => key _ _

theorem π_canL {V : Type*} [AddCommGroup V] [Module ℚ V] (u : Multiplicative V →* A) (x : V) :
    π (h.canL u (.ofAdd x)) = u (.ofAdd x) := by
  change π (h.sqL _) = _
  rw [π_sqL, ← map_mul, ← ofAdd_add, toAdd_ofAdd, ← add_smul]
  norm_num

theorem canL_eq {V : Type*} [AddCommGroup V] [Module ℚ V] (u : Multiplicative V →* A) (x : V) :
    h.canL u (.ofAdd x) = h.sqL (u (.ofAdd ((1 / 2 : ℚ) • x))) := rfl

theorem commute_canL {V : Type*} [AddCommGroup V] [Module ℚ V] (u : Multiplicative V →* A)
    {x : V} {b : B} (hb : Commute (u (.ofAdd ((1 / 2 : ℚ) • x))) (π b)) :
    Commute (h.canL u (.ofAdd x)) b := h.commute_sqL hb

end Cen2

end
end LayerExclusion.L
end
