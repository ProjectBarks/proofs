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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Local.Field

@[expose] public section

set_option linter.all false

/-!
# Basic objects for `SL₂(F)`

The group `G F = SL₂(F)`, its standard elements, the filtration `ϖ ^ k O`, and the
principal congruence subgroups.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Local

open Matrix
open scoped MatrixGroups

/-- The group `SL₂(F)`. -/
abbrev G (F : Type) [Field F] : Type := SL(2, F)

/-- `2 × 2` matrices over `F`. -/
abbrev M2 (F : Type) : Type := Matrix (Fin 2) (Fin 2) F

variable {F : Type} [Field F] [LField F]

/-! ### Entries -/

/-- The element `[[a, b], [c, d]]`. -/
def mk2 (a b c d : F) (h : a * d - b * c = 1) : G F :=
  SpecialLinearGroup.mk !![a, b; c, d] (by rwa [det_fin_two_of])

@[simp] theorem mk2_00 (a b c d : F) (h) : mk2 a b c d h 0 0 = a := rfl
@[simp] theorem mk2_01 (a b c d : F) (h) : mk2 a b c d h 0 1 = b := rfl
@[simp] theorem mk2_10 (a b c d : F) (h) : mk2 a b c d h 1 0 = c := rfl
@[simp] theorem mk2_11 (a b c d : F) (h) : mk2 a b c d h 1 1 = d := rfl

/-- The underlying matrix. -/
abbrev mat (g : G F) : M2 F := g.1

@[simp] theorem mat_mul (g h : G F) : mat (g * h) = mat g * mat h := rfl
@[simp] theorem mat_one : mat (1 : G F) = 1 := rfl
@[simp] theorem mat_pow (g : G F) (n : ℕ) : mat (g ^ n) = mat g ^ n := rfl

theorem mat_mul_inv (g : G F) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
theorem mat_inv_mul (g : G F) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl

theorem det_eq (g : G F) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
  (det_fin_two _).symm.trans g.2

theorem ext2 {g h : G F} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1) (h10 : g 1 0 = h 1 0)
    (h11 : g 1 1 = h 1 1) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem forall2 {P : Fin 2 → Fin 2 → Prop} (h00 : P 0 0) (h01 : P 0 1) (h10 : P 1 0)
    (h11 : P 1 1) : ∀ i j, P i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

@[simp] theorem mul_apply (g h : G F) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  change ((mat g) * (mat h)) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem inv_00 (g : G F) : (g⁻¹) 0 0 = g 1 1 := by
  rw [SpecialLinearGroup.SL2_inv_expl]; rfl
@[simp] theorem inv_01 (g : G F) : (g⁻¹) 0 1 = -g 0 1 := by
  rw [SpecialLinearGroup.SL2_inv_expl]; rfl
@[simp] theorem inv_10 (g : G F) : (g⁻¹) 1 0 = -g 1 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]; rfl
@[simp] theorem inv_11 (g : G F) : (g⁻¹) 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]; rfl

@[simp] theorem one_00 : (1 : G F) 0 0 = 1 := rfl
@[simp] theorem one_01 : (1 : G F) 0 1 = 0 := rfl
@[simp] theorem one_10 : (1 : G F) 1 0 = 0 := rfl
@[simp] theorem one_11 : (1 : G F) 1 1 = 1 := rfl

/-! ### Standard elements -/

/-- The upper unipotent `[[1, x], [0, 1]]`. -/
def un (x : F) : G F := mk2 1 x 0 1 (by ring)

/-- The lower unipotent `[[1, 0], [x, 1]]`. -/
def lo (x : F) : G F := mk2 1 0 x 1 (by ring)

/-- The Weyl element `[[0, 1], [-1, 0]]`. -/
def wl : G F := mk2 0 1 (-1) 0 (by ring)

@[simp] theorem un_00 (x : F) : un x 0 0 = 1 := rfl
@[simp] theorem un_01 (x : F) : un x 0 1 = x := rfl
@[simp] theorem un_10 (x : F) : un x 1 0 = 0 := rfl
@[simp] theorem un_11 (x : F) : un x 1 1 = 1 := rfl
@[simp] theorem lo_00 (x : F) : lo x 0 0 = 1 := rfl
@[simp] theorem lo_01 (x : F) : lo x 0 1 = 0 := rfl
@[simp] theorem lo_10 (x : F) : lo x 1 0 = x := rfl
@[simp] theorem lo_11 (x : F) : lo x 1 1 = 1 := rfl
@[simp] theorem wl_00 : (wl : G F) 0 0 = 0 := rfl
@[simp] theorem wl_01 : (wl : G F) 0 1 = 1 := rfl
@[simp] theorem wl_10 : (wl : G F) 1 0 = -1 := rfl
@[simp] theorem wl_11 : (wl : G F) 1 1 = 0 := rfl

/-- The diagonal element `diag(u, u⁻¹)`. -/
noncomputable def dg : Fˣ →* G F where
  toFun u := mk2 u 0 0 (u⁻¹ : Fˣ) (by simp)
  map_one' := by apply ext2 <;> simp
  map_mul' u v := by apply ext2 <;> simp [mul_comm]

@[simp] theorem dg_00 (u : Fˣ) : dg u 0 0 = u := rfl
@[simp] theorem dg_01 (u : Fˣ) : dg u 0 1 = 0 := rfl
@[simp] theorem dg_10 (u : Fˣ) : dg u 1 0 = 0 := rfl
@[simp] theorem dg_11 (u : Fˣ) : dg u 1 1 = (u : F)⁻¹ := Units.val_inv_eq_inv_val u

@[simp] theorem un_zero : un (0 : F) = 1 := by apply ext2 <;> rfl
@[simp] theorem lo_zero : lo (0 : F) = 1 := by apply ext2 <;> rfl

theorem un_add (x y : F) : un (x + y) = un x * un y := by apply ext2 <;> simp [add_comm]
theorem lo_add (x y : F) : lo (x + y) = lo x * lo y := by apply ext2 <;> simp

theorem un_neg (x : F) : un (-x) = (un x)⁻¹ := by apply ext2 <;> simp
theorem lo_neg (x : F) : lo (-x) = (lo x)⁻¹ := by apply ext2 <;> simp

theorem un_pow (x : F) (n : ℕ) : un x ^ n = un ((n : F) * x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← un_add]; congr 1; push_cast; ring

theorem lo_pow (x : F) (n : ℕ) : lo x ^ n = lo ((n : F) * x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← lo_add]; congr 1; push_cast; ring

theorem un_injective : Function.Injective (un (F := F)) := fun _ _ h => congrArg (fun g : G F => g 0 1) h

theorem dg_mul_un_mul_inv (u : Fˣ) (x : F) :
    dg u * un x * (dg u)⁻¹ = un ((u : F) ^ 2 * x) := by
  apply ext2 <;> simp
  ring

theorem dg_mul_lo_mul_inv (u : Fˣ) (x : F) :
    dg u * lo x * (dg u)⁻¹ = lo ((u : F)⁻¹ ^ 2 * x) := by
  apply ext2 <;> simp
  ring

theorem wl_mul_un_mul_inv (x : F) : wl * un x * wl⁻¹ = lo (-x) := by
  apply ext2 <;> simp

theorem wl_mul_lo_mul_inv (x : F) : wl * lo x * wl⁻¹ = un (-x) := by
  apply ext2 <;> simp

theorem wl_mul_dg_mul_inv (u : Fˣ) : wl * dg u * wl⁻¹ = dg u⁻¹ := by
  apply ext2 <;> simp

/-- The uniformizer as a unit of `F`. -/
noncomputable def πu : Fˣ := Units.mk0 (π F) π_ne_zero

@[simp] theorem coe_πu : ((πu : Fˣ) : F) = π F := rfl

/-- `b = diag(ϖ, ϖ⁻¹)`. -/
noncomputable def b : G F := dg πu

/-! ### Filtration on matrices -/

/-- Every entry of `A` lies in `ϖ ^ k O`. -/
def MSm (k : ℤ) (A : M2 F) : Prop := ∀ i j, Sm k (A i j)

namespace MSm

variable {k l : ℤ} {A B : M2 F}

theorem zero (k : ℤ) : MSm k (0 : M2 F) := fun _ _ => Sm.zero k

theorem mono (h : MSm l A) (hkl : k ≤ l) : MSm k A := fun i j => (h i j).mono hkl

theorem add (hA : MSm k A) (hB : MSm k B) : MSm k (A + B) := fun i j => (hA i j).add (hB i j)

theorem sub (hA : MSm k A) (hB : MSm k B) : MSm k (A - B) := fun i j => (hA i j).sub (hB i j)

theorem neg (hA : MSm k A) : MSm k (-A) := fun i j => (hA i j).neg

theorem mul (hA : MSm k A) (hB : MSm l B) : MSm (k + l) (A * B) := fun i j => by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

theorem mul' {m : ℤ} (hA : MSm k A) (hB : MSm l B) (h : m ≤ k + l) : MSm m (A * B) :=
  (hA.mul hB).mono h

theorem smul {c : F} (hc : Sm k c) (hA : MSm l A) : MSm (k + l) (c • A) :=
  fun i j => hc.mul (hA i j)

theorem nsmul (hA : MSm k A) (n : ℕ) : MSm k (n • A) := fun i j => by
  rw [Matrix.smul_apply, nsmul_eq_mul]
  exact (Sm.natCast n).mul' (hA i j) (by omega)

theorem one : MSm 0 (1 : M2 F) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · exact Sm.one
  · exact Sm.zero _

theorem pow (hA : MSm 0 A) (n : ℕ) : MSm 0 (A ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; exact ih.mul' hA le_rfl

end MSm

/-! ### Congruence subgroups -/

theorem msm_sub_one_iff {k : ℤ} {g : G F} :
    MSm k ((mat g) - 1) ↔ Sm k (g 0 0 - 1) ∧ Sm k (g 0 1) ∧ Sm k (g 1 0) ∧ Sm k (g 1 1 - 1) :=
  ⟨fun h => ⟨by simpa using h 0 0, by simpa using h 0 1, by simpa using h 1 0,
      by simpa using h 1 1⟩,
    fun ⟨h0, h1, h2, h3⟩ => forall2 (by simpa using h0) (by simpa using h1) (by simpa using h2)
      (by simpa using h3)⟩

theorem msm_inv_sub_one {k : ℤ} {g : G F} (h : MSm k ((mat g) - 1)) :
    MSm k ((mat g⁻¹) - 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := msm_sub_one_iff.1 h
  exact msm_sub_one_iff.2 ⟨by simpa using h3, by simpa using h1.neg, by simpa using h2.neg,
    by simpa using h0⟩

theorem msm_mul_sub_one {k : ℤ} (hk : 0 ≤ k) {A B : M2 F} (hA : MSm k (A - 1))
    (hB : MSm k (B - 1)) : MSm k (A * B - 1) := by
  have : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
  rw [this]
  exact ((hA.mul' hB (by omega)).add hA).add hB

variable (F) in
/-- The principal congruence subgroup `K(m)`; `K(0) = SL₂(O)`. -/
def cong (m : ℕ) : Subgroup (G F) where
  carrier := {g | MSm m ((mat g) - 1)}
  mul_mem' := fun ha hb => msm_mul_sub_one (Int.natCast_nonneg m) ha hb
  one_mem' := by
    change MSm m ((1 : M2 F) - 1)
    simpa using MSm.zero _
  inv_mem' := msm_inv_sub_one

variable (F) in
/-- `K = SL₂(O)`. -/
abbrev K : Subgroup (G F) := cong F 0

theorem mem_cong {m : ℕ} {g : G F} : g ∈ cong F m ↔ MSm m ((mat g) - 1) := Iff.rfl

theorem mem_cong' {m : ℕ} {g : G F} :
    g ∈ cong F m ↔ Sm m (g 0 0 - 1) ∧ Sm m (g 0 1) ∧ Sm m (g 1 0) ∧ Sm m (g 1 1 - 1) :=
  msm_sub_one_iff

theorem msm_of_mem_cong {m : ℕ} {g : G F} (h : g ∈ cong F m) : MSm 0 (mat g) := by
  simpa using ((mem_cong.1 h).mono (Int.natCast_nonneg m)).add MSm.one

theorem mem_K {g : G F} : g ∈ K F ↔ ∀ i j, Sm 0 (g i j) :=
  ⟨msm_of_mem_cong, fun h => by
    change MSm ((0 : ℕ) : ℤ) _
    simpa using MSm.sub (A := (mat g)) h MSm.one⟩

theorem mem_K' {g : G F} :
    g ∈ K F ↔ Sm 0 (g 0 0) ∧ Sm 0 (g 0 1) ∧ Sm 0 (g 1 0) ∧ Sm 0 (g 1 1) :=
  ⟨fun h => ⟨mem_K.1 h _ _, mem_K.1 h _ _, mem_K.1 h _ _, mem_K.1 h _ _⟩,
    fun ⟨h0, h1, h2, h3⟩ => mem_K.2 (forall2 h0 h1 h2 h3)⟩

theorem cong_anti {m n : ℕ} (h : m ≤ n) : cong F n ≤ cong F m :=
  fun _ hg => (mem_cong.1 hg).mono (by exact_mod_cast h)

theorem cong_le_K (m : ℕ) : cong F m ≤ K F := cong_anti (Nat.zero_le m)

/-- `K(m)` is normalized by `K`. -/
theorem conj_mem_cong {m : ℕ} {g h : G F} (hg : g ∈ K F) (hh : h ∈ cong F m) :
    g * h * g⁻¹ ∈ cong F m := by
  rw [mem_cong]
  have e : (mat (g * h * g⁻¹)) - 1 =
      (mat g) * ((mat h) - 1) * (mat g⁻¹) := by
    rw [mul_sub, sub_mul, mul_one, mat_mul_inv]; rfl
  rw [e]
  exact ((msm_of_mem_cong hg).mul' (mem_cong.1 hh) (m := m) (by omega)).mul'
    (msm_of_mem_cong (inv_mem hg)) (by omega)

instance (m : ℕ) : ((cong F m).subgroupOf (K F)).Normal :=
  ⟨fun _ hn g => conj_mem_cong g.2 hn⟩

@[simp] theorem un_mem_cong {m : ℕ} {x : F} : un x ∈ cong F m ↔ Sm m x := by
  simp [mem_cong']

@[simp] theorem lo_mem_cong {m : ℕ} {x : F} : lo x ∈ cong F m ↔ Sm m x := by
  simp [mem_cong']

@[simp] theorem wl_mem_K : (wl : G F) ∈ K F := by
  simp [mem_K', Sm.one, Sm.one.neg]

theorem dg_mem_K {u : Fˣ} (h : vl (u : F) = 1) : dg u ∈ K F :=
  mem_K'.2 ⟨sm_of_unit h, Sm.zero _, Sm.zero _, by rw [dg_11]; exact sm_of_unit (unit_inv h)⟩

theorem unit_of_dg_mem_K {u : Fˣ} (h : dg u ∈ K F) : vl (u : F) = 1 := by
  obtain ⟨h0, -, -, h3⟩ := mem_K'.1 h
  rw [dg_00] at h0; rw [dg_11] at h3
  refine vl_eq_one_of h0 fun h' => not_sm_one_one (F := F) ?_
  have := h'.mul' h3 (m := 1) (by omega)
  rwa [mul_inv_cancel₀ u.ne_zero] at this

theorem dg_mem_cong {m : ℕ} {u : Fˣ} (h : Sm m ((u : F) - 1)) (hu : vl ((u : F)) = 1) :
    dg u ∈ cong F m := by
  refine mem_cong'.2 ⟨h, by simp, by simp, ?_⟩
  have : (u : F)⁻¹ - 1 = -((u : F) - 1) * (u : F)⁻¹ := by
    field_simp; ring
  rw [dg_11, this, sm_unit_mul_iff (unit_inv hu)]
  exact h.neg

/-- Diagonal entries of elements of `K(m)`, `m ≥ 1`, are units. -/
theorem unit_diag_of_mem_cong {m : ℕ} (hm : 1 ≤ m) {g : G F} (hg : g ∈ cong F m) :
    vl (g 0 0) = 1 ∧ vl (g 1 1) = 1 := by
  obtain ⟨h0, -, -, h3⟩ := mem_cong'.1 hg
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  exact ⟨unit_of_sm_sub_one (h0.mono hm'), unit_of_sm_sub_one (h3.mono hm')⟩

/-! ### The unipotent filtration -/

variable (F) in
/-- `Un(k) = un(ϖ ^ k O)`. -/
def Un (k : ℤ) : Subgroup (G F) where
  carrier := {g | ∃ x, Sm k x ∧ un x = g}
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, hx.add hy, un_add x y⟩
  one_mem' := ⟨0, Sm.zero k, un_zero⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hx.neg, un_neg x⟩

@[simp] theorem un_mem_Un {k : ℤ} {x : F} : un x ∈ Un F k ↔ Sm k x :=
  ⟨fun ⟨_, hx, e⟩ => un_injective e ▸ hx, fun h => ⟨x, h, rfl⟩⟩

theorem Un_anti {k l : ℤ} (h : k ≤ l) : Un F l ≤ Un F k :=
  fun _ ⟨x, hx, e⟩ => ⟨x, hx.mono h, e⟩

theorem Un_le_cong (m : ℕ) : Un F m ≤ cong F m := by
  rintro _ ⟨x, hx, rfl⟩; exact un_mem_cong.2 hx

/-! ### Conjugation by powers of `b` -/

theorem b_pow (e : ℕ) : (b : G F) ^ e = dg (πu ^ e) := (map_pow dg _ _).symm

/-- Conjugation by `b ^ (-e)`. -/
theorem bconj_entries (e : ℕ) (g : G F) :
    ((b ^ e)⁻¹ * g * b ^ e : G F) 0 0 = g 0 0 ∧
    ((b ^ e)⁻¹ * g * b ^ e : G F) 0 1 = g 0 1 * π F ^ (-(2 * e : ℤ)) ∧
    ((b ^ e)⁻¹ * g * b ^ e : G F) 1 0 = g 1 0 * π F ^ (2 * e : ℤ) ∧
    ((b ^ e)⁻¹ * g * b ^ e : G F) 1 1 = g 1 1 := by
  have hp := π_ne_zero (F := F)
  rw [b_pow]
  simp only [mul_apply, inv_00, inv_01, inv_10, inv_11, dg_00, dg_01, dg_10, dg_11,
    Units.val_pow_eq_pow_val, coe_πu, _root_.zpow_neg, show (2 * e : ℤ) = ((2 * e : ℕ) : ℤ) by push_cast; rfl,
    _root_.zpow_natCast]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `g ∈ b ^ e K(m) b ^ (-e)` in terms of entries. -/
theorem bconj_mem_cong_iff {m : ℕ} (e : ℕ) (g : G F) :
    (b ^ e)⁻¹ * g * b ^ e ∈ cong F m ↔
      Sm m (g 0 0 - 1) ∧ Sm (m + 2 * e) (g 0 1) ∧ Sm (m - 2 * e) (g 1 0) ∧ Sm m (g 1 1 - 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := bconj_entries e g
  rw [mem_cong', h0, h1, h2, h3]
  have e1 : Sm m (g 0 1 * π F ^ (-(2 * e : ℤ))) ↔ Sm (m + 2 * e) (g 0 1) := by
    rw [← sm_π_zpow_mul_iff (k := m + 2 * e) (l := -(2 * e : ℤ)) (x := g 0 1), add_neg_cancel_right]
  have e2 : Sm m (g 1 0 * π F ^ (2 * e : ℤ)) ↔ Sm (m - 2 * e) (g 1 0) := by
    rw [← sm_π_zpow_mul_iff (k := m - 2 * e) (l := (2 * e : ℤ)) (x := g 1 0), sub_add_cancel]
  rw [e1, e2]

/-- `K(m) ∩ b ^ e K(m) b ^ (-e)`. -/
theorem mem_cong_and_bconj_iff {m : ℕ} (e : ℕ) (g : G F) :
    g ∈ cong F m ∧ (b ^ e)⁻¹ * g * b ^ e ∈ cong F m ↔ g ∈ cong F m ∧ Sm (m + 2 * e) (g 0 1) := by
  refine and_congr_right fun hg => ?_
  obtain ⟨h0, -, h2, h3⟩ := mem_cong'.1 hg
  rw [bconj_mem_cong_iff]
  exact ⟨fun h => h.2.1, fun h => ⟨h0, h, h2.mono (by omega), h3⟩⟩

theorem bconj_mem_cong {m : ℕ} (e : ℕ) {g : G F} (hg : g ∈ cong F (m + 2 * e)) :
    (b ^ e)⁻¹ * g * b ^ e ∈ cong F m :=
  ((mem_cong_and_bconj_iff e g).2 ⟨cong_anti (by omega) hg, by
    simpa using (mem_cong'.1 hg).2.1⟩).2

end GapTheory.QF.Local

end
