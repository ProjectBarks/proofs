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

public import TernaryKernel.Bridge.Model
public import TernaryKernel.Bridge.Comm

/-!
# Comparison of lattices and of their stabilizers
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.Br

open TernaryKernel NumberField Abs
open CoreLib (QA cjQ mapQ gram SUq Setup OrderApi)
open scoped Matrix

noncomputable section

/-! ## Common multiples -/

/-- `P` is stable under passing to multiples. -/
def Up (P : ℕ → Prop) : Prop := ∀ m k, P m → P (m * k)

theorem exists_common_mul {ι : Type*} [Finite ι] {P : ι → ℕ → Prop} (hU : ∀ i, Up (P i))
    (h : ∀ i, ∃ m, m ≠ 0 ∧ P i m) : ∃ m, m ≠ 0 ∧ ∀ i, P i m := by
  have := Fintype.ofFinite ι
  choose m hm hP using h
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ => hm i, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hk]; exact hU i _ _ (hP i)

theorem up_mem {X : Type*} [AddCommGroup X] {M : Type*} [SetLike M X] [AddSubgroupClass M X]
    (A : M) (x : X) : Up fun m => m • x ∈ A := fun m k h => by
  change (m * k) • x ∈ A
  rw [mul_comm, mul_smul]; exact nsmul_mem h k

/-! ## `S`-integers -/

variable {S : Finset Place}

/-- `q` is integral outside `S`. -/
def SI (S : Finset Place) (q : ℚ) : Prop := ∀ v : Place, v ∉ S → algebraMap ℚ (Kv v) q ∈ Ov v

theorem si_iff (q : ℚ) : SI S q ↔ SuppIn S q.den :=
  ⟨fun h => (suppIn_den_iff S q).2 fun v => h v.1 v.2,
    fun h v hv => (suppIn_den_iff S q).1 h ⟨v, hv⟩⟩

theorem exists_int_of_den {q : ℚ} {m : ℕ} (h : q.den ∣ m) : ∃ z : ℤ, (z : ℚ) = m * q := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * q.num, ?_⟩
  push_cast
  rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]

theorem exists_si_int {ι : Type*} [Fintype ι] (q : ι → ℚ) (h : ∀ i, SI S (q i)) :
    ∃ m, SuppIn S m ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = m * q i :=
  ⟨_, suppIn_prod _ _ fun i _ => (si_iff _).1 (h i), fun i =>
    exists_int_of_den (Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i))⟩

theorem si_of_suppIn {m : ℕ} (hm : SuppIn S m) {q : ℚ} (h : SI S (m * q)) : SI S q :=
  fun v hv => by
    have := mul_mem (inv_natCast_mem_Ov (mt (hm.2 v) hv)) (h v hv)
    rwa [map_mul, map_natCast, inv_mul_cancel_left₀ (natCast_ne_zero' v hm.1)] at this

theorem dp_fac_iff {v : Place} {n : ℕ} (hn : n ≠ 0) (x : Kv v) :
    Dp v (n.factorization v.prime) x ↔ (n : Kv v)⁻¹ * x ∈ Ov v := by
  rw [Dp.vdeep, vdeep_iff (valued_of_factorization v hn)]

/-! ## The standard lattice -/

section Std

variable {Z : Setup}

/-- `x` is integral outside `S`. -/
def QI (S : Finset Place) (x : Z.K) : Prop := SI S x.re ∧ SI S x.im

/-- The standard lattice over the `S`-integers. -/
def std (Z : Setup) (S : Finset Place) : AddSubgroup (Fin 3 → Z.K) where
  carrier := {y | ∀ i, QI S (y i)}
  add_mem' hx hy i := ⟨fun v hv => by
      change algebraMap ℚ _ (_ + _) ∈ _; rw [map_add]; exact add_mem ((hx i).1 v hv) ((hy i).1 v hv),
    fun v hv => by
      change algebraMap ℚ _ (_ + _) ∈ _; rw [map_add]; exact add_mem ((hx i).2 v hv) ((hy i).2 v hv)⟩
  zero_mem' _ := ⟨fun v _ => by change algebraMap ℚ _ 0 ∈ _; rw [map_zero]; exact zero_mem _,
    fun v _ => by change algebraMap ℚ _ 0 ∈ _; rw [map_zero]; exact zero_mem _⟩
  neg_mem' hx i := ⟨fun v hv => by
      change algebraMap ℚ _ (-_) ∈ _; rw [map_neg]; exact neg_mem ((hx i).1 v hv),
    fun v hv => by
      change algebraMap ℚ _ (-_) ∈ _; rw [map_neg]; exact neg_mem ((hx i).2 v hv)⟩

theorem mem_std {y : Fin 3 → Z.K} : y ∈ std Z S ↔ ∀ i, QI S (y i) := Iff.rfl

theorem qi_iff (x : Z.K) : QI S x ↔ ∀ v, v ∉ S → QDp 0 (Z.loc v x) := by
  simp only [QDp, Dp.zero_iff]
  exact ⟨fun h v hv => ⟨h.1 v hv, h.2 v hv⟩, fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩⟩

theorem std_of_suppIn {m : ℕ} (hm : SuppIn S m) {y : Fin 3 → Z.K} (h : m • y ∈ std Z S) :
    y ∈ std Z S := fun i => by
  have h1 := (h i).1; have h2 := (h i).2
  change SI S (m • (y i).re) at h1; change SI S (m • (y i).im) at h2
  rw [nsmul_eq_mul] at h1 h2
  exact ⟨si_of_suppIn hm h1, si_of_suppIn hm h2⟩

/-- Division by `n`. -/
def dv {X : Type*} [AddCommGroup X] [Module ℚ X] (n : ℕ) (x : X) : X := (n : ℚ)⁻¹ • x

theorem nsmul_dv {X : Type*} [AddCommGroup X] [Module ℚ X] {n : ℕ} (hn : n ≠ 0) (x : X) :
    n • dv n x = x := by
  rw [dv, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn),
    one_smul]

theorem dv_nsmul {X : Type*} [AddCommGroup X] [Module ℚ X] {n : ℕ} (hn : n ≠ 0) (x : X) :
    dv n (n • x) = x := by
  rw [dv, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn),
    one_smul]

theorem dv_mul {X : Type*} [AddCommGroup X] [Module ℚ X] (m n : ℕ) (x : X) :
    dv (m * n) x = dv m (dv n x) := by
  rw [dv, dv, dv, smul_smul, Nat.cast_mul, mul_inv]

theorem map_dv {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (f : X →+ Y) (n : ℕ) (x : X) : f (dv n x) = dv n (f x) := map_rat_smul f _ x

theorem loc_dv (v : Place) (n : ℕ) (x : Z.K) :
    (Z.loc v (dv n x)).re = (n : Kv v)⁻¹ * (Z.loc v x).re ∧
      (Z.loc v (dv n x)).im = (n : Kv v)⁻¹ * (Z.loc v x).im := by
  constructor
  · change algebraMap ℚ (Kv v) ((n : ℚ)⁻¹ * x.re) = _ * algebraMap ℚ (Kv v) x.re
    rw [map_mul, map_inv₀, map_natCast]
  · change algebraMap ℚ (Kv v) ((n : ℚ)⁻¹ * x.im) = _ * algebraMap ℚ (Kv v) x.im
    rw [map_mul, map_inv₀, map_natCast]

theorem qi_dv_iff {n : ℕ} (hn : n ≠ 0) (x : Z.K) :
    QI S (dv n x) ↔ ∀ v, v ∉ S → QDp (n.factorization v.prime) (Z.loc v x) := by
  rw [qi_iff]
  refine forall₂_congr fun v _ => ?_
  rw [QDp, QDp, Dp.zero_iff, Dp.zero_iff, (loc_dv v n x).1, (loc_dv v n x).2, dp_fac_iff hn,
    dp_fac_iff hn]

/-- Matrices integral outside `S`. -/
def MI (S : Finset Place) (A : Mat Z.K) : Prop := ∀ i j, QI S (A i j)

theorem mi_iff (A : Mat Z.K) : MI S A ↔ ∀ v, v ∉ S → MQDp 0 (A.map (Z.loc v)) :=
  ⟨fun h v hv i j => (qi_iff _).1 (h i j) v hv, fun h i j => (qi_iff _).2 fun v hv => h v hv i j⟩

theorem mi_dv_iff {n : ℕ} (hn : n ≠ 0) (A : Mat Z.K) :
    MI S (dv n A) ↔ ∀ v, v ∉ S → MQDp (n.factorization v.prime) (A.map (Z.loc v)) :=
  ⟨fun h v hv i j => (qi_dv_iff hn _).1 (h i j) v hv,
    fun h i j => (qi_dv_iff hn _).2 fun v hv => h v hv i j⟩

theorem loc_mulVec (v : Place) (A : Mat Z.K) (y : Fin 3 → Z.K) (i : Fin 3) :
    Z.loc v ((A *ᵥ y) i) = (A.map (Z.loc v) *ᵥ fun j => Z.loc v (y j)) i :=
  RingHom.map_mulVec _ _ _ i

theorem MI.mulVec {A : Mat Z.K} (hA : MI S A) {y : Fin 3 → Z.K} (hy : y ∈ std Z S) :
    A *ᵥ y ∈ std Z S := fun i => (qi_iff _).2 fun v hv => by
  rw [loc_mulVec]
  exact QDp.sum (n := 0) fun j _ =>
    QDp.mul (m := 0) (n := 0) ((mi_iff A).1 hA v hv i j) ((qi_iff _).1 (hy j) v hv)

theorem MI.mul {A B : Mat Z.K} (hA : MI S A) (hB : MI S B) : MI S (A * B) :=
  (mi_iff _).2 fun v hv => by
    rw [Matrix.map_mul]; exact MQDp.mul (m := 0) (n := 0) ((mi_iff A).1 hA v hv) ((mi_iff B).1 hB v hv)

theorem MI.sub {A B : Mat Z.K} (hA : MI S A) (hB : MI S B) : MI S (A - B) :=
  (mi_iff _).2 fun v hv => by
    rw [Matrix.map_sub _ (map_sub _)]; exact ((mi_iff A).1 hA v hv).sub ((mi_iff B).1 hB v hv)

theorem MI.add {A B : Mat Z.K} (hA : MI S A) (hB : MI S B) : MI S (A + B) :=
  (mi_iff _).2 fun v hv => by
    rw [Matrix.map_add _ (map_add _)]; exact ((mi_iff A).1 hA v hv).add ((mi_iff B).1 hB v hv)

theorem mi_one : MI S (1 : Mat Z.K) :=
  (mi_iff _).2 fun v _ => by rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact mqdp_one

theorem single_mem_std (j : Fin 3) : (Pi.single j 1 : Fin 3 → Z.K) ∈ std Z S := fun i =>
  (qi_iff _).2 fun v _ => by
    by_cases h : i = j
    · subst h; rw [Pi.single_eq_same, map_one]; exact QDp.one
    · rw [Pi.single_eq_of_ne h, map_zero]; exact QDp.zero 0

theorem mi_of_mulVec {A : Mat Z.K} (h : ∀ j, A *ᵥ Pi.single j 1 ∈ std Z S) : MI S A :=
  fun i j => by simpa using h j i

theorem dv_mulVec (n : ℕ) (A : Mat Z.K) (y : Fin 3 → Z.K) : dv n A *ᵥ y = dv n (A *ᵥ y) :=
  Matrix.smul_mulVec _ _ _

theorem mulVec_dv (n : ℕ) (A : Mat Z.K) (y : Fin 3 → Z.K) : A *ᵥ dv n y = dv n (A *ᵥ y) :=
  Matrix.mulVec_smul _ _ _

theorem mi_of_dv {n : ℕ} (hn : n ≠ 0) {A : Mat Z.K} (h : MI S (dv n A)) : MI S A :=
  (mi_iff _).2 fun v hv i j => ((mi_dv_iff hn A).1 h v hv i j).mono (Nat.zero_le _)

theorem exists_std (y : Fin 3 → Z.K) : ∃ m, m ≠ 0 ∧ m • y ∈ std Z S := by
  obtain ⟨m, hm, h⟩ := exists_common_mul (ι := Fin 3 × Bool)
    (P := fun i m => (if i.2 then (y i.1).re else (y i.1).im).den ∣ m)
    (fun _ _ _ h => h.mul_right _) fun i => ⟨_, Rat.den_nz _, dvd_rfl⟩
  refine ⟨m, hm, fun i => ?_⟩
  have key : ∀ q : ℚ, q.den ∣ m → SI S (m • q) := fun q hq v _ => by
    obtain ⟨z, hz⟩ := exists_int_of_den hq
    rw [nsmul_eq_mul, ← hz, map_intCast]; exact intCast_mem _ _
  exact ⟨key _ (h (i, true)), key _ (h (i, false))⟩

/-- The six generators of the standard lattice. -/
def gen (Z : Setup) (i : Fin 3 × Bool) : Fin 3 → Z.K :=
  Pi.single i.1 (if i.2 then ⟨0, 1⟩ else 1)

theorem gen_mem_std (i : Fin 3 × Bool) : gen Z i ∈ std Z S := fun j => by
  unfold gen
  by_cases h : j = i.1
  · subst h; rw [Pi.single_eq_same]
    split_ifs
    · exact ⟨fun v _ => by change algebraMap ℚ _ 0 ∈ _; rw [map_zero]; exact zero_mem _,
        fun v _ => by change algebraMap ℚ _ 1 ∈ _; rw [map_one]; exact one_mem _⟩
    · exact (qi_iff _).2 fun v _ => by rw [map_one]; exact QDp.one
  · rw [Pi.single_eq_of_ne h]; exact (qi_iff _).2 fun v _ => by rw [map_zero]; exact QDp.zero 0

/-- An additive group containing the generators and divisible by `S`-units contains the
standard lattice. -/
theorem std_le (A : AddSubgroup (Fin 3 → Z.K)) (hA : ∀ i, gen Z i ∈ A)
    (hd : ∀ m, SuppIn S m → ∀ y, m • y ∈ A → y ∈ A) {y : Fin 3 → Z.K} (hy : y ∈ std Z S) :
    y ∈ A := by
  let q : Fin 3 × Bool → ℚ := fun i => if i.2 then (y i.1).im else (y i.1).re
  obtain ⟨m, hm, hz⟩ := exists_si_int q fun i => by
    simp only [q]; split_ifs
    exacts [(hy i.1).2, (hy i.1).1]
  choose z hz using hz
  refine hd m hm y ?_
  have e : m • y = ∑ i, z i • gen Z i := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · have h1 := hz (j, true); have h0 := hz (j, false)
      simp only [q, gen, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
        Pi.single_eq_same, Pi.smul_apply] at h1 h0 ⊢
      refine QuadraticAlgebra.ext ?_ ?_
      · change (m • (y j).re) = z (j, true) • (0 : ℚ) + z (j, false) • (1 : ℚ)
        rw [nsmul_eq_mul, ← h0]; simp
      · change (m • (y j).im) = z (j, true) • (1 : ℚ) + z (j, false) • (0 : ℚ)
        rw [nsmul_eq_mul, ← h1]; simp
    · intro i _ hi
      simp [gen, Pi.single_eq_of_ne hi.symm]
    · simp
  rw [e]
  exact sum_mem fun i _ => zsmul_mem (hA i) _

end Std

end

end LayerLib.Br
