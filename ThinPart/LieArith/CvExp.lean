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

public import ThinPart.LieArith.CoverAdj
public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
public import TauCeti.RingTheory.Nilpotent.Log

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

/-! # Graded and filtered matrices and the coroot cocharacter of an `sl₂` triple -/

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [Field F] {m : ℕ}

/-! ### Exponentials and conjugation -/

theorem nilExp_map {F' : Type} [Field F'] (e : F →+* F') (A : Mat m F) :
    nilExp (A.map e) = (nilExp A).map e := by
  ext a b
  simp only [nilExp, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum,
    smul_eq_mul, map_mul, map_inv₀, map_natCast]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.map_pow]; rfl

theorem cju_sub (u : (Mat m F)ˣ) (A B : Mat m F) : cju u (A - B) = cju u A - cju u B := by
  simp [cju, mul_sub, sub_mul]
theorem cju_neg (u : (Mat m F)ˣ) (A : Mat m F) : cju u (-A) = -cju u A := by simp [cju]
theorem cju_comm (u : (Mat m F)ˣ) (A B : Mat m F) :
    cju u (A * B - B * A) = cju u A * cju u B - cju u B * cju u A := by
  rw [cju_sub, cju_mul, cju_mul]
theorem cju_inj (u : (Mat m F)ˣ) : Function.Injective (cju u) :=
  Function.LeftInverse.injective (fun A => cju_inv_cju (A := A) u)
theorem cju_nilExp (u : (Mat m F)ˣ) (A : Mat m F) : cju u (nilExp A) = nilExp (cju u A) := by
  simp only [cju, nilExp, mul_sum, sum_mul, Units.conj_pow, mul_smul_comm, smul_mul_assoc]
theorem nilp_cju (u : (Mat m F)ˣ) {A : Mat m F} (h : IsNilpotent A) : IsNilpotent (cju u A) :=
  let ⟨n, hn⟩ := h; ⟨n, by rw [cju, Units.conj_pow, hn, mul_zero, zero_mul]⟩

theorem nilExp_intw {A B T : Mat m F} (h : T * A = B * T) : T * nilExp A = nilExp B * T := by
  have hp : ∀ i : ℕ, T * A ^ i = B ^ i * T := fun i => SemiconjBy.pow_right h i
  simp only [nilExp, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, hp]

theorem nilExp_zero : nilExp (0 : Mat m F) = 1 := by simp [nilExp, sum_range_succ']

theorem commute_nilExp {A B : Mat m F} (h : Commute A B) : Commute (nilExp A) B :=
  (nilExp_intw h.symm.eq).symm

/-! ### Filtrations -/

section Filt
variable (d : Fin m → ℤ)

/-- `A` raises the degree by at least `c`. -/
def Up (c : ℤ) (A : Mat m F) : Prop := ∀ i j, d i < d j + c → A i j = 0

variable {d}

namespace Up
variable {c c' : ℤ} {A B : Mat m F}

theorem mono (h : Up d c A) (hc : c' ≤ c) : Up d c' A := fun i j hij => h i j (by omega)
theorem zero (c : ℤ) : Up d c (0 : Mat m F) := fun _ _ _ => rfl
theorem add (h : Up d c A) (h' : Up d c B) : Up d c (A + B) := fun i j e => by
  simp [h i j e, h' i j e]
theorem neg (h : Up d c A) : Up d c (-A) := fun i j e => by simp [h i j e]
theorem sub (h : Up d c A) (h' : Up d c B) : Up d c (A - B) := fun i j e => by
  simp [h i j e, h' i j e]
theorem smul (h : Up d c A) (r : F) : Up d c (r • A) := fun i j e => by simp [h i j e]
theorem sum {ι : Type*} {s : Finset ι} {A : ι → Mat m F} (h : ∀ i ∈ s, Up d c (A i)) :
    Up d c (∑ i ∈ s, A i) := fun i j e => by
  rw [Matrix.sum_apply]; exact sum_eq_zero fun l hl => h l hl i j e
theorem one : Up d 0 (1 : Mat m F) := fun i j e => one_apply_ne (by rintro rfl; omega)
theorem mul (h : Up d c A) (h' : Up d c' B) : Up d (c + c') (A * B) := fun i j e => by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : d i < d l + c
  · rw [h i l hl, zero_mul]
  · rw [h' l j (by omega), mul_zero]
theorem pow (h : Up d c A) (n : ℕ) : Up d (n * c) (A ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; convert ih.mul h using 1; push_cast; ring
theorem comm (h : Up d c A) (h' : Up d c' B) : Up d (c + c') (A * B - B * A) :=
  (h.mul h').sub (add_comm c' c ▸ h'.mul h)
end Up

variable (d) in
/-- A bound exceeding all differences of degrees. -/
def bnd : ℕ := 2 * ∑ i, (d i).natAbs + 2

theorem lt_bnd (i j : Fin m) : d i - d j < bnd d := by
  have h : ∀ i, (d i).natAbs ≤ ∑ i, (d i).natAbs := fun i =>
    single_le_sum (f := fun i => (d i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have := h i; have := h j
  unfold bnd; omega

theorem bnd_pos : 0 < bnd d := Nat.succ_pos _
theorem one_lt_bnd : 1 < bnd d := Nat.lt_add_of_pos_left (Nat.succ_pos _)

theorem Up.eq_zero {c : ℤ} {A : Mat m F} (h : Up d c A) (hc : bnd d ≤ c) : A = 0 :=
  Matrix.ext fun i j => h i j (by have := lt_bnd (d := d) i j; omega)

theorem Up.pow_bnd {A : Mat m F} (h : Up d 1 A) : A ^ bnd d = 0 :=
  (h.pow _).eq_zero (by simp)

theorem Up.nilp {A : Mat m F} (h : Up d 1 A) : IsNilpotent A := ⟨_, h.pow_bnd⟩

/-- The truncated logarithm. -/
def nlog (A : Mat m F) : Mat m F :=
  ∑ i ∈ range (m + 1), (((-1 : F) ^ (i + 1)) / i) • (A - 1) ^ i

theorem nilExp_sub_one (A : Mat m F) :
    nilExp A - 1 = ∑ i ∈ range m, (((i + 1).factorial : F)⁻¹) • A ^ (i + 1) := by
  rw [nilExp, sum_range_succ']; simp

theorem Up.exp_sub {c : ℤ} {A : Mat m F} (h : Up d c A) (hc : 0 ≤ c) : Up d c (nilExp A - 1) := by
  rw [nilExp_sub_one]
  exact Up.sum fun i _ => ((h.pow _).mono (by push_cast; nlinarith [Int.natCast_nonneg i])).smul _

theorem Up.nlog_up {c : ℤ} {A : Mat m F} (h : Up d c (A - 1)) (hc : 0 ≤ c) : Up d c (nlog A) := by
  rw [Cv.nlog, sum_range_succ']
  simp only [Nat.cast_zero, div_zero, zero_smul, add_zero]
  exact Up.sum fun i _ => ((h.pow _).mono (by push_cast; nlinarith [Int.natCast_nonneg i])).smul _

theorem Up.pow_sub {c : ℤ} {A B : Mat m F} (hA : Up d 1 A) (hB : Up d 1 B) (h : Up d c (A - B))
    (n : ℕ) : Up d (c + n) (A ^ (n + 1) - B ^ (n + 1)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e : A ^ (n + 1 + 1) - B ^ (n + 1 + 1) = (A ^ (n + 1) - B ^ (n + 1)) * A +
        B ^ (n + 1) * (A - B) := by rw [pow_succ, pow_succ]; noncomm_ring
    rw [e]
    exact ((ih.mul hA).mono (by push_cast; omega)).add
      (((hB.pow _).mul h).mono (by push_cast; omega))

theorem Up.psum_sub {c : ℤ} {A B : Mat m F} (hA : Up d 1 A) (hB : Up d 1 B)
    (h : Up d c (A - B)) (r : ℕ → F) (hr : r 0 = 1) :
    Up d (c + 1) ((∑ i ∈ range m, r i • A ^ (i + 1)) - (∑ i ∈ range m, r i • B ^ (i + 1)) -
      (A - B)) := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; exact fun i => i.elim0
  obtain ⟨m', hm'⟩ : ∃ m', range m = range (m' + 1) := ⟨m - 1, by congr 1; omega⟩
  rw [← sum_sub_distrib, hm', sum_range_succ']
  simp only [hr, one_smul, zero_add, pow_one, add_sub_cancel_right]
  refine Up.sum fun i _ => ?_
  rw [← smul_sub]
  exact ((hA.pow_sub hB h (i + 1)).mono (by push_cast; omega)).smul _

theorem Up.exp_sub_exp {c : ℤ} {A B : Mat m F} (hA : Up d 1 A) (hB : Up d 1 B)
    (h : Up d c (A - B)) : Up d (c + 1) (nilExp A - nilExp B - (A - B)) := by
  have e : nilExp A - nilExp B - (A - B) = (nilExp A - 1) - (nilExp B - 1) - (A - B) := by abel
  rw [e, nilExp_sub_one, nilExp_sub_one]
  exact hA.psum_sub hB h (fun i => (((i + 1).factorial : F)⁻¹)) (by simp)


/-- Vectors supported in degrees at least `c`. -/
def UpV (d : Fin m → ℤ) (c : ℤ) (x : Vec m F) : Prop := ∀ i, d i < c → x i = 0

theorem Up.mv {d : Fin m → ℤ} {c c' : ℤ} {A : Mat m F} {x : Vec m F} (h : Up d c A)
    (hx : UpV d c' x) : UpV d (c + c') (A *ᵥ x) := fun i e => by
  change ∑ j, A i j * x j = 0
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : d i < d j + c
  · rw [h i j hj, zero_mul]
  · rw [hx j (by omega), mul_zero]

theorem UpV.mono {d : Fin m → ℤ} {c c' : ℤ} {x : Vec m F} (h : UpV d c x) (hc : c' ≤ c) :
    UpV d c' x := fun i e => h i (by omega)

end Filt

variable [CharZero F]

theorem nilExp_add {A B : Mat m F} (hc : Commute A B) (hA : IsNilpotent A)
    (hB : IsNilpotent B) : nilExp (A + B) = nilExp A * nilExp B := by
  rw [nilExp_eq hA, nilExp_eq hB, nilExp_eq (hc.isNilpotent_add hA hB),
    IsNilpotent.exp_add_of_commute hc hA hB]

/-- The exponential of a nilpotent matrix in `GL_m`, and `1` otherwise. -/
def ex (A : Mat m F) : (Mat m F)ˣ :=
  open Classical in if h : IsNilpotent A then expU h else 1

theorem coe_ex {A : Mat m F} (h : IsNilpotent A) : (ex A : Mat m F) = nilExp A := by
  rw [ex, dif_pos h, coe_expU, nilExp_eq h]

theorem ex_zero : ex (0 : Mat m F) = 1 := Units.ext (by
  rw [coe_ex IsNilpotent.zero, nilExp_zero]; rfl)

theorem ex_add {A B : Mat m F} (hc : Commute A B) (hA : IsNilpotent A) (hB : IsNilpotent B) :
    ex (A + B) = ex A * ex B := Units.ext (by
  rw [Units.val_mul, coe_ex hA, coe_ex hB, coe_ex (hc.isNilpotent_add hA hB),
    nilExp_add hc hA hB])

theorem ex_smul_add {A : Mat m F} (h : IsNilpotent A) (s t : F) :
    ex ((s + t) • A) = ex (s • A) * ex (t • A) := by
  rw [add_smul]
  exact ex_add (((Commute.refl A).smul_left s).smul_right t) (isNilpotent_smul' h s)
    (isNilpotent_smul' h t)

theorem ex_neg {A : Mat m F} (h : IsNilpotent A) : ex (-A) = (ex A)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← ex_add (Commute.refl A).neg_right h h.neg,
    add_neg_cancel, ex_zero])

theorem conj_ex (u : (Mat m F)ˣ) {A : Mat m F} (h : IsNilpotent A) :
    u * ex A * u⁻¹ = ex (cju u A) := Units.ext (by
  rw [coe_ex (nilp_cju u h), ← cju_nilExp, ← coe_ex h]; rfl)

theorem ex_intw {A B : Mat m F} {u : (Mat m F)ˣ} (hA : IsNilpotent A) (hB : IsNilpotent B)
    (h : (u : Mat m F) * A = B * u) : u * ex A = ex B * u := Units.ext (by
  rw [Units.val_mul, Units.val_mul, coe_ex hA, coe_ex hB]; exact nilExp_intw h)

theorem map_ex {F' : Type} [Field F'] [CharZero F'] (e : F →+* F') {A : Mat m F}
    (h : IsNilpotent A) : Units.map (e.mapMatrix (m := Fin m)).toMonoidHom (ex A) = ex (A.map e) :=
  Units.ext (by
    rw [coe_ex (A := A.map e) (h.map e.mapMatrix), nilExp_map, ← coe_ex h]; rfl)

theorem nlog_eq {A : Mat m F} (h : IsNilpotent (A - 1)) : nlog A = IsNilpotent.log A := by
  rw [IsNilpotent.log_eq_sum (pow_eq_zero_of_le (Nat.le_succ m) (pow_card_eq_zero h)), nlog]
  refine sum_congr rfl fun i _ => ?_
  rw [← Rat.cast_smul_eq_qsmul F]; push_cast; rfl

theorem nlog_exp {A : Mat m F} (h : IsNilpotent A) : nlog (nilExp A) = A := by
  rw [nilExp_eq h, nlog_eq (IsNilpotent.isNilpotent_exp_sub_one h), IsNilpotent.log_exp h]

theorem exp_nlog {A : Mat m F} (h : IsNilpotent (A - 1)) : nilExp (nlog A) = A := by
  rw [nlog_eq h, nilExp_eq (IsNilpotent.isNilpotent_log h), IsNilpotent.exp_log h]

/-! ### Diagonal matrices -/

/-- `diag(d)` in `GL_m`. -/
def dgU (d : Fin m → Fˣ) : GL (Fin m) F :=
  ⟨diagonal fun j => (d j : F), diagonal fun j => ((d j)⁻¹ : Fˣ),
    by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩

@[simp] theorem coe_dgU (d : Fin m → Fˣ) : (dgU d : Mat m F) = diagonal fun j => (d j : F) := rfl

/-- `dgU` as a homomorphism. -/
def dgUH : (Fin m → Fˣ) →* GL (Fin m) F where
  toFun := dgU
  map_one' := Units.ext (by simp)
  map_mul' d e := Units.ext (by simp [diagonal_mul_diagonal])

@[simp] theorem dgUH_apply (d : Fin m → Fˣ) : dgUH d = dgU d := rfl

theorem cju_dg_apply (d : Fin m → Fˣ) (A : Mat m F) (j l : Fin m) :
    cju (dgU d) A j l = (d j : F) * A j l * ((d l)⁻¹ : Fˣ) := by
  change (diagonal _ * A * diagonal _ : Mat m F) j l = _
  rw [mul_diagonal, diagonal_mul]

/-- Conjugating a matrix of constant shift by a diagonal matrix. -/
theorem cju_dg {d : Fin m → Fˣ} {A : Mat m F} {c : Fˣ}
    (h : ∀ j l, A j l ≠ 0 → d j = c * d l) : cju (dgU d) A = (c : F) • A := by
  ext j l
  rw [cju_dg_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h0 : A j l = 0
  · simp [h0]
  · rw [h j l h0, mul_right_comm, ← Units.val_mul, mul_inv_cancel_right]

/-! ### Graded matrices -/

variable (lam : Fin m → ℤ)

/-- `A` raises the weight `lam` by `2d`. -/
def Gr (d : ℤ) (A : Mat m F) : Prop := ∀ j l, lam j ≠ lam l + 2 * d → A j l = 0

/-- The diagonal matrix `diag(lam)`. -/
def dgZ : Mat m F := diagonal fun j => (lam j : F)

variable {lam}

theorem gr_iff {d : ℤ} {A : Mat m F} :
    Gr lam d A ↔ dgZ lam * A - A * dgZ lam = ((2 * d : ℤ) : F) • A := by
  constructor
  · intro h
    ext j l
    simp only [dgZ, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases e : lam j = lam l + 2 * d
    · rw [e]; push_cast; ring
    · simp [h j l e]
  · intro h j l e
    by_contra h0
    have := congrFun (congrFun h j) l
    simp only [dgZ, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
      smul_eq_mul] at this
    refine e ?_
    have : (lam j : F) = ((lam l + 2 * d : ℤ) : F) :=
      mul_right_cancel₀ h0 (by push_cast at this ⊢; linear_combination this)
    exact_mod_cast this

theorem Gr.mul {d e : ℤ} {A B : Mat m F} (hA : Gr lam d A) (hB : Gr lam e B) :
    Gr lam (d + e) (A * B) := fun j l hne => by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases h : lam j = lam i + 2 * d
  · rw [hB i l (by omega), mul_zero]
  · rw [hA j i h, zero_mul]

theorem Gr.pow {d : ℤ} {A : Mat m F} (hA : Gr lam d A) (i : ℕ) : Gr lam (i * d) (A ^ i) := by
  induction i with
  | zero => intro j l h; simp only [pow_zero, Matrix.one_apply]; split_ifs with e <;> simp_all
  | succ i ih => rw [pow_succ]; convert ih.mul hA using 1; push_cast; ring

theorem Gr.isNilpotent {d : ℤ} {A : Mat m F} (hA : Gr lam d A) (hd : d ≠ 0) :
    IsNilpotent A := by
  let N : ℕ := ∑ j, (lam j).natAbs
  have hN : ∀ j, (lam j).natAbs ≤ N := fun j =>
    single_le_sum (f := fun j => (lam j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  refine ⟨N + 1, ?_⟩
  ext j l
  refine hA.pow (N + 1) j l fun e => ?_
  have h1 := hN j
  have h2 := hN l
  have : ((N + 1 : ℕ) : ℤ) ≤ |((N + 1 : ℕ) : ℤ) * d| := by
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hd)
  rw [show ((N + 1 : ℕ) : ℤ) * d = (lam j - lam l) / 2 by omega] at this
  push_cast at this
  rcases abs_cases ((lam j - lam l) / 2) with h | h <;> omega

/-! ### Families scaled by the grading -/

variable (lam) in
/-- `B` is obtained from `A` by scaling entries of degree `d` by `t^d`. -/
def Sc (t : Fˣ) (A B : Mat m F) : Prop :=
  ∀ j l, (A j l = 0 ∧ B j l = 0) ∨
    ∃ d : ℤ, lam j = lam l + 2 * d ∧ B j l = ((t ^ d : Fˣ) : F) * A j l

theorem Sc.mul {t : Fˣ} {A B A' B' : Mat m F} (h : Sc lam t A B) (h' : Sc lam t A' B') :
    Sc lam t (A * A') (B * B') := fun j l => by
  have key : ∀ i, (A j i * A' i l = 0 ∧ B j i * B' i l = 0) ∨
      ∃ d : ℤ, lam j = lam l + 2 * d ∧
        B j i * B' i l = ((t ^ d : Fˣ) : F) * (A j i * A' i l) := fun i => by
    rcases h j i with ⟨h1, h2⟩ | ⟨d, h1, h2⟩
    · simp [h1, h2]
    rcases h' i l with ⟨h3, h4⟩ | ⟨e, h3, h4⟩
    · simp [h3, h4]
    exact .inr ⟨d + e, by omega, by rw [h2, h4, _root_.zpow_add, Units.val_mul]; ring⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hp : Even (lam j - lam l)
  · obtain ⟨d, hd⟩ := hp
    refine .inr ⟨d, by omega, ?_⟩
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases key i with ⟨h1, h2⟩ | ⟨e, h1, h2⟩
    · simp [h1, h2]
    · rwa [show e = d by omega] at h2
  · refine .inl ⟨sum_eq_zero fun i _ => ?_, sum_eq_zero fun i _ => ?_⟩ <;>
      rcases key i with ⟨h1, h2⟩ | ⟨e, h1, h2⟩ <;> first | assumption | exact absurd ⟨e, by omega⟩ hp

theorem Gr.sc {d : ℤ} {A : Mat m F} (hA : Gr lam d A) (t : Fˣ) :
    Sc lam t (nilExp A) (nilExp (((t ^ d : Fˣ) : F) • A)) := fun j l => by
  simp only [nilExp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, _root_.smul_pow]
  by_cases hp : Even (lam j - lam l)
  · obtain ⟨e, he⟩ := hp
    refine .inr ⟨e, by omega, ?_⟩
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : lam j = lam l + 2 * (i * d)
    · rw [show e = d * i by rw [mul_comm]; omega, _root_.zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
      ring
    · simp [hA.pow i j l hi]
  · have : ∀ i : ℕ, (A ^ i) j l = 0 := fun i => hA.pow i j l fun h => hp ⟨i * d, by omega⟩
    simp [this]

theorem Gr.neg {d : ℤ} {A : Mat m F} (hA : Gr lam d A) : Gr lam d (-A) := fun j l h => by
  simp [hA j l h]

/-! ### The triple -/

variable (lam) in
/-- An `sl₂` triple of matrices with Cartan element `diag(lam)`. -/
structure Tri (E Fm : Mat m F) : Prop where
  ne : (dgZ lam : Mat m F) ≠ 0
  e : Gr lam 1 E
  f : Gr lam (-1) Fm
  ef : E * Fm - Fm * E = dgZ lam

/-- `w(t) = exp(tE) exp(-t⁻¹ Fm) exp(tE)`. -/
def wy (E Fm : Mat m F) (t : F) : GL (Fin m) F :=
  ex (t • E) * ex ((-t⁻¹) • Fm) * ex (t • E)

namespace Tri

variable {E Fm : Mat m F} (T : Tri lam E Fm)
include T

theorem nE : IsNilpotent E := T.e.isNilpotent one_ne_zero
theorem nF : IsNilpotent Fm := T.f.isNilpotent (by decide)

theorem sl2 : IsSl2Triple (dgZ lam) E Fm where
  h_ne_zero := T.ne
  lie_e_f := T.ef
  lie_h_e_nsmul := by
    rw [Ring.lie_def, gr_iff.1 T.e, two_smul, ← two_smul F]; norm_num
  lie_h_f_nsmul := by
    rw [Ring.lie_def, gr_iff.1 T.f, two_smul, ← two_smul F, ← neg_smul]; norm_num

theorem wy_one : wy E Fm 1 = TauCeti.weylUnit T.nE T.nF := Units.ext (by
  simp [wy, coe_ex T.nE, coe_ex T.nF.neg, nilExp_eq T.nE, nilExp_eq T.nF.neg])

theorem cju_wy {y : Mat m F} {c : F} (he : y * E - E * y = c • E)
    (hf : y * Fm - Fm * y = -(c • Fm)) : cju (wy E Fm 1) y = y - c • dgZ lam := by
  rw [T.wy_one]
  exact TauCeti.weylUnit_conj_of_lie_eq_smul T.sl2 T.nE T.nF (K := F) he hf

theorem wy_anti {j l : Fin m} (h : (wy E Fm 1 : Mat m F) j l ≠ 0) : lam j = -lam l := by
  have h1 : cju (wy E Fm 1) (dgZ lam) = -dgZ lam := by
    rw [T.cju_wy (c := 2) (by simpa using gr_iff.1 T.e) (by simpa using gr_iff.1 T.f),
      two_smul]; abel
  have := congrFun (congrFun ((cju_eq_iff _).1 h1) j) l
  simp only [dgZ, diagonal_neg, mul_diagonal, diagonal_mul] at this
  have : (lam j : F) = ((-lam l : ℤ) : F) := mul_right_cancel₀ h (by push_cast; linear_combination this)
  exact_mod_cast this

theorem wy_eq (t : Fˣ) : wy E Fm t = dgU (fun j => t ^ lam j) * wy E Fm 1 := by
  have hE : Sc lam t (nilExp E) (nilExp ((t : F) • E)) := by simpa using T.e.sc t
  have hF : Sc lam t (nilExp (-Fm)) (nilExp ((-(t : F)⁻¹) • Fm)) := by
    simpa using T.f.neg.sc t
  have h := (hE.mul hF).mul hE
  have c1 : (wy E Fm 1 : Mat m F) = nilExp E * nilExp (-Fm) * nilExp E := by
    simp [wy, coe_ex T.nE, coe_ex T.nF.neg]
  have ct : (wy E Fm t : Mat m F) =
      nilExp ((t : F) • E) * nilExp ((-(t : F)⁻¹) • Fm) * nilExp ((t : F) • E) := by
    simp only [wy, Units.val_mul, coe_ex (isNilpotent_smul' T.nE _), coe_ex (isNilpotent_smul' T.nF _)]
  rw [← c1, ← ct] at h
  refine Units.ext ?_
  rw [Units.val_mul, coe_dgU]
  ext j l
  rw [diagonal_mul]
  rcases h j l with ⟨h1, h2⟩ | ⟨d, h1, h2⟩
  · simp [h1, h2]
  rw [h2]
  by_cases h0 : (wy E Fm 1 : Mat m F) j l = 0
  · simp [h0]
  have := T.wy_anti h0
  rw [show d = lam j by omega]

/-- The coroot cocharacter. -/
theorem ratio_eq (t : Fˣ) : wy E Fm t * (wy E Fm 1)⁻¹ = dgU fun j => t ^ lam j := by
  rw [T.wy_eq, mul_inv_cancel_right]

end Tri

end

end LieArith.Cv
