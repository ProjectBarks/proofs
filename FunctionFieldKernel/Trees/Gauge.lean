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

public import Mathlib

/-!
# The gauge of `2 × 2` matrices over a discretely valued field

`K` is a field with a surjective valuation to `ℤᵐ⁰` and finite residue field.
`ex x = -ord x` is the exponent of `x`, and `Bd k x` says `ex x ≤ k`.
`top A` is the largest exponent of an entry of `A`. For invertible `A`,
`len A = 2 top A - ex (det A)` is the distance in the Bruhat-Tits tree between the
standard lattice and its image under `A`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Trees

noncomputable section

set_option linter.unusedSectionVars false

/-- A surjective discrete valuation on `K` with finite residue field. -/
class DVal (K : Type) [Field K] where
  /-- The valuation, normalized so that a uniformizer has value `exp (-1)`. -/
  val : Valuation K (WithZero (Multiplicative ℤ))
  /-- A uniformizer. -/
  unif : K
  val_unif : val unif = WithZero.exp (-1 : ℤ)
  finite_res : Finite (IsLocalRing.ResidueField val.valuationSubring)

/-- `2 × 2` matrices. -/
abbrev M2 (K : Type) := Matrix (Fin 2) (Fin 2) K

/-- The group `GL₂(K)`. -/
abbrev G2 (K : Type) [Field K] := GL (Fin 2) K

/-- The valuation of `K`. -/
abbrev val {K : Type} [Field K] [DVal K] : Valuation K (WithZero (Multiplicative ℤ)) := DVal.val

/-- The chosen uniformizer of `K`. -/
abbrev unif (K : Type) [Field K] [DVal K] : K := DVal.unif

/-- The valuation ring of `K`. -/
abbrev Ints (K : Type) [Field K] [DVal K] := (val (K := K)).valuationSubring

/-- The residue field of `K`. -/
abbrev Res (K : Type) [Field K] [DVal K] := IsLocalRing.ResidueField (Ints K)

instance finiteRes (K : Type) [Field K] [DVal K] : Finite (Res K) := DVal.finite_res

/-- The cardinality of the residue field. -/
def qres (K : Type) [Field K] [DVal K] : ℕ := Nat.card (Res K)

theorem two_le_qres (K : Type) [Field K] [DVal K] : 2 ≤ qres K :=
  Finite.one_lt_card

variable {K : Type} [Field K] [DVal K]

/-! ### Exponents -/

/-- `val x ≤ exp k`, that is `-k ≤ ord x`. -/
def Bd (k : ℤ) (x : K) : Prop := val x ≤ WithZero.exp k

/-- The exponent `-ord x` (junk value `0` at `0`). -/
def ex (x : K) : ℤ := WithZero.log (val x)

theorem val_ne {x : K} (hx : x ≠ 0) : val x ≠ 0 := (Valuation.ne_zero_iff _).2 hx

theorem val_eq_ex {x : K} (hx : x ≠ 0) : val x = WithZero.exp (ex x) :=
  (WithZero.exp_log (val_ne hx)).symm

theorem bd_iff {k : ℤ} {x : K} (hx : x ≠ 0) : Bd k x ↔ ex x ≤ k :=
  (WithZero.log_le_iff_le_exp (val_ne hx)).symm

theorem bd_zero (k : ℤ) : Bd k (0 : K) := by
  rw [Bd, map_zero]; exact zero_le

theorem bd_ex (x : K) : Bd (ex x) x := WithZero.le_exp_log

theorem Bd.mono {k l : ℤ} {x : K} (h : Bd k x) (hkl : k ≤ l) : Bd l x :=
  le_trans h (WithZero.exp_le_exp.2 hkl)

theorem Bd.add {k : ℤ} {x y : K} (hx : Bd k x) (hy : Bd k y) : Bd k (x + y) :=
  Valuation.map_add_le _ hx hy

theorem bd_neg {k : ℤ} {x : K} : Bd k (-x) ↔ Bd k x := by
  unfold Bd; rw [Valuation.map_neg]

theorem Bd.neg {k : ℤ} {x : K} (hx : Bd k x) : Bd k (-x) := bd_neg.2 hx

theorem Bd.sub {k : ℤ} {x y : K} (hx : Bd k x) (hy : Bd k y) : Bd k (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem Bd.mul {k l : ℤ} {x y : K} (hx : Bd k x) (hy : Bd l y) : Bd (k + l) (x * y) := by
  unfold Bd at *
  rw [map_mul, WithZero.exp_add]
  exact mul_le_mul' hx hy

theorem ex_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ex (x * y) = ex x + ex y := by
  unfold ex; rw [map_mul, WithZero.log_mul (val_ne hx) (val_ne hy)]

theorem ex_inv (x : K) : ex x⁻¹ = -ex x := by
  unfold ex; rw [map_inv₀, WithZero.log_inv]

theorem ex_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ex (x / y) = ex x - ex y := by
  rw [div_eq_mul_inv, ex_mul hx (inv_ne_zero hy), ex_inv]; ring

theorem ex_one : ex (1 : K) = 0 := by simp [ex]

theorem ex_neg (x : K) : ex (-x) = ex x := by simp [ex]

theorem val_unif : val (unif K) = WithZero.exp (-1 : ℤ) := DVal.val_unif

theorem ex_unif : ex (unif K) = -1 := by rw [ex, val_unif, WithZero.log_exp]

theorem unif_ne : unif K ≠ 0 := by
  intro h
  have := val_unif (K := K)
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem bd_unif : Bd (-1) (unif K) := val_unif.le

theorem ex_pow (x : K) (n : ℕ) : ex (x ^ n) = n * ex x := by
  unfold ex; rw [map_pow, WithZero.log_pow, nsmul_eq_mul]

theorem ex_zpow (x : K) (n : ℤ) : ex (x ^ n) = n * ex x := by
  unfold ex; rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]

theorem bd_mul_left {c x : K} (hc : c ≠ 0) {k : ℤ} : Bd (ex c + k) (c * x) ↔ Bd k x := by
  by_cases hx : x = 0
  · subst hx; rw [mul_zero]; exact iff_of_true (bd_zero _) (bd_zero _)
  · rw [bd_iff (mul_ne_zero hc hx), bd_iff hx, ex_mul hc hx]; omega

theorem bd_zero_iff {x : K} : Bd 0 x ↔ val x ≤ 1 := by simp [Bd]

theorem bd_neg_one_iff {x : K} : Bd (-1) x ↔ val x < 1 := by
  by_cases hx : x = 0
  · subst hx; exact iff_of_true (bd_zero _) (by rw [map_zero]; exact zero_lt_one)
  · rw [bd_iff hx, val_eq_ex hx, WithZero.exp_lt_one_iff]; omega

theorem bd_one : Bd 0 (1 : K) := by simpa [ex_one] using bd_ex (1 : K)

theorem ex_eq_zero_iff {x : K} (hx : x ≠ 0) : ex x = 0 ↔ val x = 1 := by
  rw [val_eq_ex hx, WithZero.exp_eq_one]

theorem not_bd_iff {k : ℤ} {x : K} : ¬ Bd k x ↔ x ≠ 0 ∧ k < ex x := by
  by_cases hx : x = 0
  · subst hx; simp [bd_zero]
  · rw [bd_iff hx]; simp [hx]

/-! ### Matrices -/

theorem forall_fin2 {P : Fin 2 → Fin 2 → Prop} :
    (∀ i j, P i j) ↔ P 0 0 ∧ P 0 1 ∧ P 1 0 ∧ P 1 1 := by
  simp [Fin.forall_fin_two, and_assoc]

theorem mul_apply2 {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The adjugate. -/
def adj {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![A 1 1, -A 0 1; -A 1 0, A 0 0]

theorem mul_adj {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * adj A = A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply2, adj, Matrix.det_fin_two] <;> ring

theorem adj_mul {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    adj A * A = A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply2, adj, Matrix.det_fin_two] <;> ring

theorem det_adj {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (adj A).det = A.det := by
  simp [adj, Matrix.det_fin_two]; ring

/-- Every entry of `A` has exponent at most `k`. -/
def MBd (k : ℤ) (A : M2 K) : Prop := ∀ i j, Bd k (A i j)

theorem MBd.mono {k l : ℤ} {A : M2 K} (h : MBd k A) (hkl : k ≤ l) : MBd l A :=
  fun i j => (h i j).mono hkl

theorem MBd.mul {k l : ℤ} {A B : M2 K} (hA : MBd k A) (hB : MBd l B) : MBd (k + l) (A * B) :=
  fun i j => by rw [mul_apply2]; exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

theorem MBd.add {k : ℤ} {A B : M2 K} (hA : MBd k A) (hB : MBd k B) : MBd k (A + B) :=
  fun i j => (hA i j).add (hB i j)

theorem MBd.sub {k : ℤ} {A B : M2 K} (hA : MBd k A) (hB : MBd k B) : MBd k (A - B) :=
  fun i j => (hA i j).sub (hB i j)

theorem MBd.det {k : ℤ} {A : M2 K} (hA : MBd k A) : Bd (k + k) A.det := by
  rw [Matrix.det_fin_two]; exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

theorem mbd_adj {k : ℤ} {A : M2 K} : MBd k (adj A) ↔ MBd k A := by
  unfold MBd
  rw [forall_fin2, forall_fin2]
  simp only [adj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, bd_neg]
  tauto

theorem mbd_smul {c : K} (hc : c ≠ 0) {k : ℤ} {A : M2 K} :
    MBd (ex c + k) (c • A) ↔ MBd k A :=
  forall₂_congr fun _ _ => bd_mul_left hc

theorem mbd_one : MBd 0 (1 : M2 K) := by
  intro i j
  by_cases h : i = j
  · subst h; simpa [ex_one] using bd_ex (1 : K)
  · rw [Matrix.one_apply_ne h]; exact bd_zero _

theorem exists_topEntry (A : M2 K) : ∃ i j, ∀ k l, val (A k l) ≤ val (A i j) := by
  obtain ⟨⟨i, j⟩, -, h⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun ij => val (A ij.1 ij.2)) Finset.univ_nonempty
  exact ⟨i, j, fun k l => h (k, l) (Finset.mem_univ _)⟩

/-- An entry of largest value. -/
def topEntry (A : M2 K) : K := A (exists_topEntry A).choose (exists_topEntry A).choose_spec.choose

/-- The exponent of the largest entry. -/
def top (A : M2 K) : ℤ := ex (topEntry A)

theorem val_le_topEntry (A : M2 K) (i j : Fin 2) : val (A i j) ≤ val (topEntry A) :=
  (exists_topEntry A).choose_spec.choose_spec i j

theorem topEntry_mem (A : M2 K) : ∃ i j, A i j = topEntry A := ⟨_, _, rfl⟩

theorem topEntry_ne_zero {A : M2 K} (hA : A.det ≠ 0) : topEntry A ≠ 0 := by
  intro h
  have : A = 0 := by
    ext i j
    have := val_le_topEntry A i j
    rw [h, map_zero] at this
    exact (Valuation.zero_iff _).1 (le_zero_iff.1 this)
  exact hA (by rw [this, Matrix.det_zero])

theorem mbd_iff {A : M2 K} (hA : A.det ≠ 0) {k : ℤ} : MBd k A ↔ top A ≤ k := by
  constructor
  · intro h
    obtain ⟨i, j, hij⟩ := topEntry_mem A
    exact (bd_iff (topEntry_ne_zero hA)).1 (hij ▸ h i j)
  · intro h i j
    exact (val_le_topEntry A i j).trans ((bd_ex (topEntry A)).mono h)

theorem mbd_top {A : M2 K} (hA : A.det ≠ 0) : MBd (top A) A := (mbd_iff hA).2 le_rfl

theorem top_eq {A : M2 K} (hA : A.det ≠ 0) {k : ℤ} (h1 : MBd k A) (h2 : ¬ MBd (k - 1) A) :
    top A = k := by
  rw [mbd_iff hA] at h1 h2; omega

theorem top_smul {c : K} (hc : c ≠ 0) {A : M2 K} (hA : A.det ≠ 0) :
    top (c • A) = ex c + top A := by
  have h : (c • A).det ≠ 0 := by rw [Matrix.det_smul]; simp [hc, hA]
  apply top_eq h ((mbd_smul hc).2 (mbd_top hA))
  rw [add_sub_assoc, mbd_smul hc, mbd_iff hA]; omega

theorem top_adj {A : M2 K} (hA : A.det ≠ 0) : top (adj A) = top A :=
  top_eq (by rwa [det_adj]) (mbd_adj.2 (mbd_top hA)) (by rw [mbd_adj, mbd_iff hA]; omega)

theorem ex_det_le {A : M2 K} (hA : A.det ≠ 0) : ex A.det ≤ top A + top A :=
  (bd_iff hA).1 (mbd_top hA).det

/-! ### Length -/

/-- The matrix of an element of `GL₂`. -/
abbrev mat (g : G2 K) : M2 K := (g : M2 K)

theorem det_ne (g : G2 K) : (mat g).det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero

/-- The element of `GL₂` given by an invertible matrix. -/
def gl (A : M2 K) (h : A.det ≠ 0) : G2 K := Matrix.GeneralLinearGroup.mkOfDetNeZero A h

@[simp] theorem mat_gl (A : M2 K) (h : A.det ≠ 0) : mat (gl A h) = A := rfl

@[simp] theorem mat_mul (g h : G2 K) : mat (g * h) = mat g * mat h := rfl

@[simp] theorem mat_one : mat (1 : G2 K) = 1 := rfl

theorem mat_inv (g : G2 K) : mat g⁻¹ = (mat g).det⁻¹ • adj (mat g) := by
  have : mat g * ((mat g).det⁻¹ • adj (mat g)) = 1 := by
    rw [Matrix.mul_smul, mul_adj, smul_smul, inv_mul_cancel₀ (det_ne g), one_smul]
  calc mat g⁻¹ = mat g⁻¹ * (mat g * ((mat g).det⁻¹ • adj (mat g))) := by rw [this, mul_one]
    _ = _ := by rw [← mul_assoc, ← mat_mul, inv_mul_cancel, mat_one, one_mul]

/-- The exponent of the determinant. -/
def dex (g : G2 K) : ℤ := ex (mat g).det

theorem dex_mul (g h : G2 K) : dex (g * h) = dex g + dex h := by
  unfold dex; rw [mat_mul, Matrix.det_mul, ex_mul (det_ne g) (det_ne h)]

theorem dex_one : dex (1 : G2 K) = 0 := by simp [dex, ex_one]

theorem dex_inv (g : G2 K) : dex g⁻¹ = -dex g := by
  have := dex_mul g g⁻¹
  rw [mul_inv_cancel, dex_one] at this; omega

theorem dex_le (g : G2 K) : dex g ≤ 2 * top (mat g) := by
  have := ex_det_le (det_ne g); unfold dex; omega

/-- The distance from the standard lattice to its image under `g`. -/
def len (g : G2 K) : ℕ := (2 * top (mat g) - dex g).toNat

theorem len_eq (g : G2 K) : (len g : ℤ) = 2 * top (mat g) - dex g :=
  Int.toNat_of_nonneg (sub_nonneg.2 (dex_le g))

theorem len_one : len (1 : G2 K) = 0 := by
  have h := dex_le (1 : G2 K)
  have h2 : top (mat (1 : G2 K)) ≤ 0 := (mbd_iff (det_ne 1)).1 mbd_one
  have h3 := len_eq (1 : G2 K)
  rw [dex_one] at h h3; omega

theorem len_inv (g : G2 K) : len g⁻¹ = len g := by
  have h1 := len_eq g
  have h2 := len_eq g⁻¹
  rw [dex_inv, mat_inv, top_smul (inv_ne_zero (det_ne g)) (by rw [det_adj]; exact det_ne g),
    top_adj (det_ne g), ex_inv] at h2
  unfold dex at h1 h2; omega

theorem len_mul_le (g h : G2 K) : len (g * h) ≤ len g + len h := by
  have h1 := len_eq g
  have h2 := len_eq h
  have h3 := len_eq (g * h)
  have h4 : top (mat (g * h)) ≤ top (mat g) + top (mat h) :=
    (mbd_iff (det_ne (g * h))).1 ((mbd_top (det_ne g)).mul (mbd_top (det_ne h)))
  rw [dex_mul] at h3; omega

theorem len_mod_two (g : G2 K) : ((len g : ℤ) - dex g) % 2 = 0 := by
  have := len_eq g; omega

theorem len_mul_mod_two (g h : G2 K) : len (g * h) % 2 = (len g + len h) % 2 := by
  have h1 := len_mod_two g
  have h2 := len_mod_two h
  have h3 := len_mod_two (g * h)
  rw [dex_mul] at h3; omega

theorem len_mul_right {h : G2 K} (hh : len h = 0) (g : G2 K) : len (g * h) = len g := by
  have h1 := len_mul_le g h
  have h2 := len_mul_le (g * h) h⁻¹
  rw [mul_inv_cancel_right, len_inv] at h2; omega

theorem len_mul_left {h : G2 K} (hh : len h = 0) (g : G2 K) : len (h * g) = len g := by
  have h1 := len_mul_le h g
  have h2 := len_mul_le h⁻¹ (h * g)
  rw [inv_mul_cancel_left, len_inv] at h2; omega

/-- The stabilizer `Kˣ GL₂(𝒪)` of the standard lattice class. -/
def stab (K : Type) [Field K] [DVal K] : Subgroup (G2 K) where
  carrier := {g | len g = 0}
  mul_mem' {a b} ha hb := by
    change len (a * b) = 0; rw [len_mul_right hb]; exact ha
  one_mem' := len_one
  inv_mem' {a} ha := by change len a⁻¹ = 0; rw [len_inv]; exact ha

theorem mem_stab {g : G2 K} : g ∈ stab K ↔ len g = 0 := Iff.rfl

/-- For `g` of unit determinant, `len g ≤ 2a` exactly when `ϖ^a g` is integral. -/
theorem len_le_iff {g : G2 K} (hg : dex g = 0) (a : ℕ) :
    len g ≤ 2 * a ↔ MBd a (mat g) := by
  rw [mbd_iff (det_ne g)]
  have := len_eq g; omega

theorem len_le_iff' (g : G2 K) (n : ℕ) (k : ℤ) (hk : 2 * k = dex g + n) :
    len g ≤ n ↔ MBd k (mat g) := by
  rw [mbd_iff (det_ne g)]
  have := len_eq g; omega

end

end KernelCore.Trees
