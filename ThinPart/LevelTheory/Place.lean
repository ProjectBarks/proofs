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

public import ThinPart.LevelTheory.ExpIndex
public import ThinPart.LevelTheory.Scalars

@[expose] public section

set_option linter.all false

/-!
# Discretely valued fields and lattices of vectors and matrices

A `Place F` is a discrete valuation ring `O` in a field `F` of characteristic zero, with
uniformizer `π`, residue characteristic `p`, ramification `e` and `q` residue classes.
`P.Ds i`, `P.Dv i` and `P.Dm i` say that a scalar, a vector or a matrix is divisible by `π ^ i`.
-/

namespace LevelTheory

open Finset Matrix

noncomputable section

/-- If elements of `H` with the same label differ by an element of `N`, the relative index of
`N` in `H` is finite and at most the number of labels. -/
theorem addRelIndex_of_label {G κ : Type*} [AddCommGroup G] [Finite κ] [Nonempty κ]
    {N H : AddSubgroup G} (f : H → κ) (hf : ∀ h h' : H, f h = f h' → (h' : G) - h ∈ N) :
    N.relIndex H ≠ 0 ∧ N.relIndex H ≤ Nat.card κ := by
  have hinj : Function.Injective fun q : H ⧸ N.addSubgroupOf H => f q.out := fun q q' e => by
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientAddGroup.eq.2 (show -(q.out : G) + q'.out ∈ N by
      rw [← sub_eq_neg_add]; exact hf _ _ e)
  have := Finite.of_injective _ hinj
  exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective _ hinj⟩

/-- A discretely valued field with finite residue field. -/
structure Place (F : Type) [Field F] where
  O : Subring F
  π : F
  π_ne : π ≠ 0
  π_mem : π ∈ O
  p : ℕ
  prime : p.Prime
  /-- The valuation of `p`. -/
  e : ℕ
  p_inv : π ^ e * (p : F)⁻¹ ∈ O
  unit : ∀ m : ℕ, ¬ p ∣ m → (m : F)⁻¹ ∈ O
  factor : ∀ a ∈ O, a ≠ 0 → ∃ (i : ℕ) (u : F), u ∈ O ∧ u⁻¹ ∈ O ∧ u ≠ 0 ∧ a = u * π ^ i
  q : ℕ
  two_le : 2 ≤ q
  R : Fin q → F
  R_mem : ∀ r, R r ∈ O
  R_inj : ∀ r r', r ≠ r' → (R r - R r') * π⁻¹ ∉ O
  R_surj : ∀ a ∈ O, ∃ r, (a - R r) * π⁻¹ ∈ O

namespace Place

variable {F : Type} [Field F] (P : Place F) {i j k : ℤ} {a b : F}

instance : NeZero P.q := ⟨by have := P.two_le; omega⟩

/-! ### Scalars -/

/-- `a` is divisible by `π ^ i`. -/
def Ds (i : ℤ) (a : F) : Prop := P.π ^ (-i) * a ∈ P.O

variable {P}

theorem Ds.zero (i : ℤ) : P.Ds i 0 := by simp [Ds]
theorem Ds.add (h : P.Ds i a) (h' : P.Ds i b) : P.Ds i (a + b) := by
  rw [Ds, mul_add]; exact add_mem h h'
theorem Ds.neg (h : P.Ds i a) : P.Ds i (-a) := by rw [Ds, mul_neg]; exact neg_mem h
theorem Ds.sub (h : P.Ds i a) (h' : P.Ds i b) : P.Ds i (a - b) := by
  rw [Ds, mul_sub]; exact sub_mem h h'
theorem Ds.sum {ι : Type*} {s : Finset ι} {f : ι → F} (h : ∀ t ∈ s, P.Ds i (f t)) :
    P.Ds i (∑ t ∈ s, f t) := by
  rw [Ds, mul_sum]; exact sum_mem h
theorem Ds.mul (h : P.Ds i a) (h' : P.Ds j b) : P.Ds (i + j) (a * b) := by
  rw [Ds, neg_add, zpow_add₀ P.π_ne, mul_mul_mul_comm]; exact mul_mem h h'
theorem ds_zero_iff : P.Ds 0 a ↔ a ∈ P.O := by simp [Ds]
theorem Ds.one : P.Ds 0 1 := ds_zero_iff.2 (one_mem _)
theorem ds_zpow (i : ℤ) : P.Ds i (P.π ^ i) := by
  rw [Ds, ← zpow_add₀ P.π_ne]; simp
theorem Ds.mono (h : P.Ds i a) (hji : j ≤ i) : P.Ds j a := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hji)
  simpa using h.mul (show P.Ds (j - i) 1 by
    rw [Ds, mul_one, neg_sub, hm, zpow_natCast]; exact pow_mem P.π_mem _)
theorem Ds.mul' (h : P.Ds i a) (h' : P.Ds j b) (hk : k ≤ i + j) : P.Ds k (a * b) :=
  (h.mul h').mono hk
theorem ds_zpow_mul (m : ℤ) : P.Ds (i + m) (P.π ^ m * a) ↔ P.Ds i a := by
  rw [Ds, Ds, ← mul_assoc, ← zpow_add₀ P.π_ne, show -(i + m) + m = -i by ring]

/-! ### Vectors and matrices -/

variable {n : ℕ} {x y : Fin n → F} {M N : Matrix (Fin n) (Fin n) F}

variable (P) in
/-- Every coordinate of `x` is divisible by `π ^ i`. -/
def Dv (i : ℤ) (x : Fin n → F) : Prop := ∀ l, P.Ds i (x l)

variable (P) in
/-- Every entry of `M` is divisible by `π ^ i`. -/
def Dm (i : ℤ) (M : Matrix (Fin n) (Fin n) F) : Prop := ∀ l m, P.Ds i (M l m)

namespace Dv
theorem zero (i : ℤ) : P.Dv i (0 : Fin n → F) := fun _ => Ds.zero i
theorem add (h : P.Dv i x) (h' : P.Dv i y) : P.Dv i (x + y) := fun l => (h l).add (h' l)
theorem neg (h : P.Dv i x) : P.Dv i (-x) := fun l => (h l).neg
theorem sub (h : P.Dv i x) (h' : P.Dv i y) : P.Dv i (x - y) := fun l => (h l).sub (h' l)
theorem mono (h : P.Dv i x) (hji : j ≤ i) : P.Dv j x := fun l => (h l).mono hji
theorem sum {ι : Type*} {s : Finset ι} {f : ι → Fin n → F} (h : ∀ t ∈ s, P.Dv i (f t)) :
    P.Dv i (∑ t ∈ s, f t) := fun l => by rw [Finset.sum_apply]; exact Ds.sum fun t ht => h t ht l
theorem smul (h : P.Ds i a) (h' : P.Dv j x) : P.Dv (i + j) (a • x) := fun l => h.mul (h' l)
theorem single (l : Fin n) : P.Dv 0 (Pi.single l 1 : Fin n → F) := fun m => by
  rw [Pi.single_apply]; split_ifs; exacts [Ds.one, Ds.zero 0]
theorem zpow_smul (m : ℤ) : P.Dv (i + m) (P.π ^ m • x) ↔ P.Dv i x :=
  forall_congr' fun _ => ds_zpow_mul m
end Dv

namespace Dm
theorem zero (i : ℤ) : P.Dm i (0 : Matrix (Fin n) (Fin n) F) := fun _ _ => Ds.zero i
theorem one : P.Dm 0 (1 : Matrix (Fin n) (Fin n) F) := fun l m => by
  by_cases h : l = m
  · subst h; rw [one_apply_eq]; exact Ds.one
  · rw [one_apply_ne h]; exact Ds.zero 0
theorem add (h : P.Dm i M) (h' : P.Dm i N) : P.Dm i (M + N) := fun l m => (h l m).add (h' l m)
theorem neg (h : P.Dm i M) : P.Dm i (-M) := fun l m => (h l m).neg
theorem sub (h : P.Dm i M) (h' : P.Dm i N) : P.Dm i (M - N) := fun l m => (h l m).sub (h' l m)
theorem mono (h : P.Dm i M) (hji : j ≤ i) : P.Dm j M := fun l m => (h l m).mono hji
theorem sum {ι : Type*} {s : Finset ι} {f : ι → Matrix (Fin n) (Fin n) F}
    (h : ∀ t ∈ s, P.Dm i (f t)) : P.Dm i (∑ t ∈ s, f t) := fun l m => by
  rw [Matrix.sum_apply]; exact Ds.sum fun t ht => h t ht l m
theorem smul (h : P.Ds i a) (h' : P.Dm j M) : P.Dm (i + j) (a • M) := fun l m => h.mul (h' l m)
theorem mul (h : P.Dm i M) (h' : P.Dm j N) : P.Dm (i + j) (M * N) := fun l m => by
  rw [Matrix.mul_apply]; exact Ds.sum fun t _ => (h l t).mul (h' t m)
theorem mul' (h : P.Dm i M) (h' : P.Dm j N) (hk : k ≤ i + j) : P.Dm k (M * N) :=
  (h.mul h').mono hk
theorem app (h : P.Dm i M) (h' : P.Dv j x) : P.Dv (i + j) (M *ᵥ x) := fun l => by
  simp only [mulVec, dotProduct]; exact Ds.sum fun t _ => (h l t).mul (h' t)
theorem trace (h : P.Dm i M) : P.Ds i M.trace := Ds.sum fun t _ => h t t
theorem of_mulVec (h : ∀ l, P.Dv i (M *ᵥ Pi.single l 1)) : P.Dm i M := fun l m => by
  simpa using h m l
theorem zpow_smul (m : ℤ) : P.Dm (i + m) (P.π ^ m • M) ↔ P.Dm i M :=
  forall_congr' fun _ => forall_congr' fun _ => ds_zpow_mul m
end Dm

variable (P n)

/-- The lattice `π ^ i O ^ n`. -/
def vlat (i : ℤ) : AddSubgroup (Fin n → F) where
  carrier := {x | P.Dv i x}
  zero_mem' := Dv.zero i
  add_mem' := Dv.add
  neg_mem' := Dv.neg

/-- The lattice `π ^ i M_n(O)`. -/
def mlat (i : ℤ) : AddSubgroup (Matrix (Fin n) (Fin n) F) where
  carrier := {M | P.Dm i M}
  zero_mem' := Dm.zero i
  add_mem' := Dm.add
  neg_mem' := Dm.neg

/-- The filtration of `M_n(F)`. -/
def filt : AlgFilt F (Matrix (Fin n) (Fin n) F) where
  π := P.π
  π_ne := P.π_ne
  M := P.mlat n
  anti _ _ h _ hM := Dm.mono hM h
  smul_mem m _ _ := Dm.zpow_smul m
  one_mem := Dm.one
  mul_mem := Dm.mul

variable {P n}

theorem mem_filt : M ∈ (P.filt n).M i ↔ P.Dm i M := Iff.rfl

theorem rat_smul_eq [CharZero F] {W : Type*} [AddCommGroup W] [Module F W] [Module ℚ W]
    (r : ℚ) (w : W) : r • w = (r : F) • w := (Rat.cast_smul_eq_qsmul F r w).symm

theorem denom [CharZero F] : (P.filt n).Denom P.p P.e where
  prime := P.prime
  div_p {i M} h := by
    rw [rat_smul_eq (F := F), Rat.cast_inv, Rat.cast_natCast]
    have : P.Ds (-P.e) (P.p : F)⁻¹ := by simpa [Ds] using P.p_inv
    exact (Dm.smul this h).mono (by omega)
  div_unit {m i M} hm h := by
    rw [rat_smul_eq (F := F), Rat.cast_inv, Rat.cast_natCast]
    exact (Dm.smul (ds_zero_iff.2 (P.unit m hm)) h).mono (by omega)

/-! ### Counting -/

open scoped Classical in
variable (P) in
/-- The residue class of `π ^ (-i) a`. -/
def res (i : ℤ) (a : F) : Fin P.q :=
  if h : P.Ds i a then (P.R_surj _ h).choose else 0

theorem ds_sub_of_res {a b : F} (ha : P.Ds i a) (hb : P.Ds i b) (h : P.res i a = P.res i b) :
    P.Ds (i + 1) (b - a) := by
  rw [res, res, dite_eq_left ha, dite_eq_left hb] at h
  have h1 := (P.R_surj _ ha).choose_spec
  have h2 := (P.R_surj _ hb).choose_spec
  rw [h] at h1
  unfold Ds
  convert sub_mem h2 h1 using 1
  rw [neg_add, zpow_add₀ P.π_ne, _root_.zpow_neg_one]; ring

theorem vlat_index (i : ℤ) : (P.vlat n (i + 1)).relIndex (P.vlat n i) ≠ 0 ∧
    (P.vlat n (i + 1)).relIndex (P.vlat n i) ≤ P.q ^ n := by
  simpa using addRelIndex_of_label (N := P.vlat n (i + 1)) (H := P.vlat n i)
    (fun x l => P.res i (x.1 l)) fun x y h l => ds_sub_of_res (x.2 l) (y.2 l) (congrFun h l)

theorem mlat_index (i : ℤ) : (P.mlat n (i + 1)).relIndex (P.mlat n i) ≠ 0 ∧
    (P.mlat n (i + 1)).relIndex (P.mlat n i) ≤ P.q ^ (n * n) := by
  simpa [pow_mul] using addRelIndex_of_label (N := P.mlat n (i + 1)) (H := P.mlat n i)
    (fun x l m => P.res i (x.1 l m)) fun x y h l m =>
      ds_sub_of_res (x.2 l m) (y.2 l m) (congrFun (congrFun h l) m)

theorem mlat_index_add (i : ℤ) (m : ℕ) : (P.mlat n (i + m)).relIndex (P.mlat n i) ≠ 0 ∧
    (P.mlat n (i + m)).relIndex (P.mlat n i) ≤ P.q ^ (n * n * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, ← AddSubgroup.relIndex_mul_relIndex (P.mlat n (i + m + 1))
      (P.mlat n (i + m)) (P.mlat n i) (fun _ h => Dm.mono h (by omega))
      (fun _ h => Dm.mono h (by omega)), Nat.mul_succ, pow_add, mul_comm]
    exact ⟨mul_ne_zero ih.1 (mlat_index _).1, Nat.mul_le_mul ih.2 (mlat_index _).2⟩

/-- The scalars attached to a lattice on which `O` acts. -/
def dvr {W : Type*} [AddCommGroup W] [Module F W] (S : FiltLie F W) (hπ : S.π = P.π)
    (hS : ∀ a ∈ P.O, ∀ (j : ℤ) (x : W), x ∈ S.L j → a • x ∈ S.L j) : DVRData S P.q where
  O := P.O
  π_mem := hπ ▸ P.π_mem
  smul_mem := hS
  factor := hπ ▸ P.factor
  R := P.R
  R_mem := P.R_mem
  R_inj := hπ ▸ P.R_inj

end Place

end

end LevelTheory
