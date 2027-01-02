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

public import ThinPart.LieArith.LieBridge
public import ThinPart.LieArith.Hankel
public import ThinPart.LevelTheory.Casimir

@[expose] public section

set_option linter.all false

/-!
# Ultraproducts of fields of growing characteristic

A statement about all fields of large characteristic holds if it holds eventually along every
ultraproduct of fields whose characteristic tends to infinity. Adapted from
an earlier Lean development on super-approximation from the same proof search.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Filter Matrix Finset ThinPart

noncomputable section

/-- Sequences vanishing along `U`. -/
def nullIdeal (k : ℕ → Type) [∀ n, Field (k n)] (U : Ultrafilter ℕ) : Ideal (∀ n, k n) where
  carrier := {a | ∀ᶠ n in (U : Filter ℕ), a n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := fun {a b} ha hb => by
    filter_upwards [ha, hb] with n h1 h2
    simp [h1, h2]
  smul_mem' := fun c a ha => by
    filter_upwards [ha] with n h1
    simp [h1]

theorem nullIdeal_max {k : ℕ → Type} [∀ n, Field (k n)] (U : Ultrafilter ℕ) :
    (nullIdeal k U).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x le hx hJ => ?_⟩
  · obtain ⟨n, hn⟩ := Eventually.exists h
    exact one_ne_zero hn
  · have : 1 - (fun n => (x n)⁻¹) * x ∈ nullIdeal k U :=
      (Ultrafilter.eventually_not.2 hx).mono fun n hn => by simp [hn]
    simpa using J.add_mem (le this) (J.mul_mem_left (fun n => (x n)⁻¹) hJ)

theorem ev_all {U : Ultrafilter ℕ} {α : ℕ → Type} [∀ n, Nonempty (α n)] {P : ∀ n, α n → Prop}
    (h : ∀ a : ∀ n, α n, ∀ᶠ n in (U : Filter ℕ), P n (a n)) :
    ∀ᶠ n in (U : Filter ℕ), ∀ a, P n a := by
  have : ∀ n, ∃ a, P n a → ∀ b, P n b := fun n => by
    by_cases e : ∀ b, P n b
    · exact ⟨Classical.arbitrary _, fun _ => e⟩
    · obtain ⟨b, hb⟩ := not_forall.1 e
      exact ⟨b, fun x => (hb x).elim⟩
  choose a ha using this
  exact (h a).mono ha

theorem ev_ex {U : Ultrafilter ℕ} {α : ℕ → Type} [∀ n, Nonempty (α n)] {P : ∀ n, α n → Prop}
    (h : ∀ᶠ n in (U : Filter ℕ), ∃ a, P n a) :
    ∃ a : ∀ n, α n, ∀ᶠ n in (U : Filter ℕ), P n (a n) := by
  by_contra e
  have := ev_all (U := U) (P := fun n a => ¬ P n a) fun a =>
    Ultrafilter.eventually_not.2 fun x => e ⟨a, x⟩
  obtain ⟨n, ⟨a, h1⟩, h2⟩ := (h.and this).exists
  exact h2 a h1

/-- An ultraproduct of fields of unbounded characteristic. -/
structure UP where
  p : ℕ → ℕ
  F : ℕ → Type
  [fld : ∀ n, Field (F n)]
  [chr : ∀ n, CharP (F n) (p n)]
  U : Ultrafilter ℕ
  tendsto : Tendsto p U atTop
  K : Type
  [field : Field K]
  [cz : CharZero K]
  π : (∀ n, F n) →+* K
  surj' : Function.Surjective π
  zero' : ∀ a, π a = 0 ↔ ∀ᶠ n in (U : Filter ℕ), a n = 0

attribute [instance] UP.fld UP.chr UP.field UP.cz

/-- `P` holds for all fields of large characteristic. -/
def Large (P : ∀ (F : Type) [Field F], ℕ → Prop) : Prop :=
  ∃ p₀ : ℕ, ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p₀ < p → P F p

/-- The compactness principle. -/
theorem large_of_up {P : ∀ (F : Type) [Field F], ℕ → Prop}
    (h : ∀ W : UP, ∀ᶠ n in (W.U : Filter ℕ), P (W.F n) (W.p n)) : Large P := by
  by_contra hc
  unfold Large at hc
  push Not at hc
  choose F fld p chr hlt hP using hc
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have ht : Tendsto p U atTop := by
    have h1 : Tendsto p atTop atTop := tendsto_atTop_mono (fun j => (hlt j).le) tendsto_id
    have h2 : (U : Filter ℕ) ≤ atTop := by
      rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
    exact h1.mono_left h2
  have := nullIdeal_max (k := F) U
  let K := (∀ n, F n) ⧸ nullIdeal F U
  let : Field K := Ideal.Quotient.field _
  let π : (∀ n, F n) →+* K := Ideal.Quotient.mk _
  have hz : ∀ a, π a = 0 ↔ ∀ᶠ n in (U : Filter ℕ), a n = 0 :=
    fun _ => Ideal.Quotient.eq_zero_iff_mem
  have : CharZero K := charZero_of_inj_zero fun m hm => by
    rw [← map_natCast π m, hz] at hm
    by_contra hne
    obtain ⟨j, h1, h2⟩ := (hm.and (ht.eventually_gt_atTop m)).exists
    have h3 : (m : F j) = 0 := by simpa using h1
    have h4 := (CharP.cast_eq_zero_iff (F j) (p j) m).1 h3
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h4) (by omega)
  obtain ⟨n, hn⟩ := (h ⟨p, F, U, ht, K, π, Ideal.Quotient.mk_surjective, hz⟩).exists
  exact hP n hn

theorem Large.and {P Q : ∀ (F : Type) [Field F], ℕ → Prop} (h : Large P) (h' : Large Q) :
    Large fun F _ p => P F p ∧ Q F p :=
  let ⟨a, ha⟩ := h; let ⟨b, hb⟩ := h'
  ⟨max a b, fun F _ p _ hlt => ⟨ha F p (by omega), hb F p (by omega)⟩⟩

theorem Large.mono {P Q : ∀ (F : Type) [Field F], ℕ → Prop} (h : Large P)
    (h' : ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], P F p → Q F p) : Large Q :=
  let ⟨a, ha⟩ := h; ⟨a, fun F _ p _ hlt => h' F p (ha F p hlt)⟩

theorem Large.gt (m : ℕ) : Large fun _ _ p => m < p := ⟨m, fun _ _ _ _ h => h⟩

theorem Large.all {ι : Type} [Finite ι] {P : ι → ∀ (F : Type) [Field F], ℕ → Prop}
    (h : ∀ i, Large (P i)) : Large fun F _ p => ∀ i, P i F p := by
  choose a ha using h
  obtain ⟨b, hb⟩ := (Set.finite_range a).bddAbove
  exact ⟨b, fun F _ p _ hlt i => ha i F p ((hb ⟨i, rfl⟩).trans_lt hlt)⟩

namespace UP

variable (W : UP)

/-- `P` holds along the ultrafilter. -/
abbrev Ev (P : ℕ → Prop) : Prop := ∀ᶠ n in (W.U : Filter ℕ), P n

theorem ev_gt (m : ℕ) : W.Ev fun n => m < W.p n := W.tendsto.eventually_gt_atTop m

variable {W}

theorem ev_imp {P Q : ℕ → Prop} : (W.Ev P → W.Ev Q) ↔ W.Ev fun n => P n → Q n :=
  Ultrafilter.eventually_imp.symm

theorem zero_iff {a : ∀ n, W.F n} : W.π a = 0 ↔ W.Ev fun n => a n = 0 := W.zero' a

theorem eq_iff {a b : ∀ n, W.F n} : W.π a = W.π b ↔ W.Ev fun n => a n = b n := by
  rw [← sub_eq_zero, ← map_sub, zero_iff]; simp [sub_eq_zero]

theorem ne_iff {a b : ∀ n, W.F n} : W.π a ≠ W.π b ↔ W.Ev fun n => a n ≠ b n := by
  rw [Ne, eq_iff, ← Ultrafilter.eventually_not]

theorem ne_zero_iff {a : ∀ n, W.F n} : W.π a ≠ 0 ↔ W.Ev fun n => a n ≠ 0 := by
  rw [Ne, zero_iff, ← Ultrafilter.eventually_not]

theorem surj (x : W.K) : ∃ a, W.π a = x := W.surj' x

theorem π_natCast (m : ℕ) : W.π (fun n => (m : W.F n)) = m := map_natCast W.π m

theorem π_mul (a b : ∀ n, W.F n) : W.π (fun n => a n * b n) = W.π a * W.π b := map_mul W.π a b
theorem π_pow (a : ∀ n, W.F n) (k : ℕ) : W.π (fun n => a n ^ k) = W.π a ^ k := map_pow W.π a k

theorem π_inv (a : ∀ n, W.F n) : W.π (fun n => (a n)⁻¹) = (W.π a)⁻¹ := by
  by_cases h : W.π a = 0
  · rw [h, _root_.inv_zero, zero_iff]
    exact (zero_iff.1 h).mono fun n hn => by simp [hn]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one W.π, eq_iff]
    exact (ne_zero_iff.1 h).mono fun n hn => by simp [hn]

theorem π_sum {ι : Type*} (s : Finset ι) (f : ι → ∀ n, W.F n) :
    W.π (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, W.π (f i) := by
  rw [← map_sum]; congr 1; ext n; simp

/-! ### Vectors -/

variable (W) in
/-- The limit of a sequence of vectors. -/
def v {σ : Type} (a : ∀ n, σ → W.F n) : σ → W.K := fun i => W.π fun n => a n i

variable {σ : Type}

theorem v_apply (a : ∀ n, σ → W.F n) (i : σ) : W.v a i = W.π fun n => a n i := rfl
theorem v_surj (x : σ → W.K) : ∃ a, W.v a = x :=
  ⟨fun n i => (surj (x i)).choose n, funext fun i => (surj (x i)).choose_spec⟩
theorem v_eq [Finite σ] {a b : ∀ n, σ → W.F n} : W.v a = W.v b ↔ W.Ev fun n => a n = b n := by
  simp only [funext_iff, v_apply, eq_iff, Ev, eventually_all]
@[simp] theorem v_add (a b : ∀ n, σ → W.F n) : W.v (fun n => a n + b n) = W.v a + W.v b :=
  funext fun _ => map_add W.π _ _
@[simp] theorem v_zero : W.v (fun n => (0 : σ → W.F n)) = 0 := funext fun _ => map_zero W.π
@[simp] theorem v_smul (c : ∀ n, W.F n) (a : ∀ n, σ → W.F n) :
    W.v (fun n => c n • a n) = W.π c • W.v a := funext fun _ => map_mul W.π _ _
theorem v_single [DecidableEq σ] (i : σ) :
    W.v (fun n => (Pi.single i 1 : σ → W.F n)) = Pi.single i 1 := by
  ext j; by_cases h : j = i
  · subst h; simp only [v_apply, Pi.single_eq_same]; exact map_one W.π
  · simp only [v_apply, Pi.single_eq_of_ne h]; exact map_zero W.π

/-! ### Matrices -/

variable {D : ℕ}

variable (W D) in
/-- The limit of a sequence of matrices. -/
def m : (∀ n, Mat D (W.F n)) →+* Mat D W.K :=
  W.π.mapMatrix.comp (Matrix.piRingEquiv (ι := ℕ) (n := Fin D) (β := W.F)).symm.toRingHom

theorem m_apply (a : ∀ n, Mat D (W.F n)) (i j : Fin D) : W.m D a i j = W.π fun n => a n i j := rfl

theorem m_surj (x : Mat D W.K) : ∃ a, W.m D a = x := by
  obtain ⟨a, h⟩ := v_surj (W := W) (σ := Fin D × Fin D) fun ij => x ij.1 ij.2
  exact ⟨fun n => Matrix.of fun i j => a n (i, j), Matrix.ext fun i j => congrFun h (i, j)⟩

theorem m_eq {a b : ∀ n, Mat D (W.F n)} :
    W.m D a = W.m D b ↔ ∀ᶠ n in (W.U : Filter ℕ), a n = b n := by
  simp only [← Matrix.ext_iff, m_apply, eq_iff, Ev, eventually_all]

theorem m_zero {a : ∀ n, Mat D (W.F n)} : W.m D a = 0 ↔ W.Ev fun n => a n = 0 := by
  rw [← map_zero (W.m D), m_eq]; rfl

theorem m_one {a : ∀ n, Mat D (W.F n)} : W.m D a = 1 ↔ W.Ev fun n => a n = 1 := by
  rw [← map_one (W.m D), m_eq]; rfl

@[simp] theorem m_add (a b : ∀ n, Mat D (W.F n)) : W.m D (fun n => a n + b n) = W.m D a + W.m D b :=
  map_add _ a b
@[simp] theorem m_sub (a b : ∀ n, Mat D (W.F n)) : W.m D (fun n => a n - b n) = W.m D a - W.m D b :=
  map_sub _ a b
@[simp] theorem m_mul (a b : ∀ n, Mat D (W.F n)) : W.m D (fun n => a n * b n) = W.m D a * W.m D b :=
  map_mul _ a b
@[simp] theorem m_pow (a : ∀ n, Mat D (W.F n)) (k : ℕ) : W.m D (fun n => a n ^ k) = W.m D a ^ k :=
  map_pow _ a k
@[simp] theorem m_one' : W.m D (fun _ => 1) = 1 := map_one _
@[simp] theorem m_zero' : W.m D (fun _ => 0) = 0 := map_zero _
@[simp] theorem m_smul (c : ∀ n, W.F n) (a : ∀ n, Mat D (W.F n)) :
    W.m D (fun n => c n • a n) = W.π c • W.m D a := Matrix.ext fun _ _ => map_mul W.π _ _

theorem m_sum {ι : Type*} (s : Finset ι) (f : ι → ∀ n, Mat D (W.F n)) :
    W.m D (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, W.m D (f i) := by
  rw [← map_sum]; congr 1; funext n; exact (Finset.sum_apply n s f).symm

theorem m_mulVec (a : ∀ n, Mat D (W.F n)) (x : ∀ n, Vec D (W.F n)) :
    W.v (fun n => a n *ᵥ x n) = W.m D a *ᵥ W.v x := by
  ext i
  simp only [v_apply, mulVec, dotProduct, π_sum, m_apply]
  exact sum_congr rfl fun j _ => map_mul W.π _ _

theorem m_trace (a : ∀ n, Mat D (W.F n)) : W.π (fun n => (a n).trace) = (W.m D a).trace :=
  π_sum _ _

/-- The sequence of matrices as a matrix of sequences. -/
abbrev pm (a : ∀ n, Mat D (W.F n)) : Mat D (∀ n, W.F n) :=
  (Matrix.piRingEquiv (ι := ℕ) (n := Fin D) (β := W.F)).symm a

theorem pm_eval (a : ∀ n, Mat D (W.F n)) (n : ℕ) :
    (pm a).map (Pi.evalRingHom W.F n) = a n := rfl

theorem m_det (a : ∀ n, Mat D (W.F n)) : W.π (fun n => (a n).det) = (W.m D a).det := by
  have : (fun n => (a n).det) = (pm a).det :=
    funext fun n => ((Pi.evalRingHom W.F n).map_det (pm a)).symm
  rw [this]; exact W.π.map_det _

theorem m_hgram (k : ℕ) (a : ∀ n, Mat D (W.F n)) :
    W.π (fun n => LieArith.hgram k (a n)) = LieArith.hgram k (W.m D a) := by
  have : (fun n => LieArith.hgram k (a n)) = LieArith.hgram k (pm a) :=
    funext fun n => (LieArith.map_hgram (Pi.evalRingHom W.F n) k (pm a)).symm
  rw [this]; exact LieArith.map_hgram W.π k (pm a)

theorem m_unit {a : ∀ n, Mat D (W.F n)} : IsUnit (W.m D a) ↔ W.Ev fun n => IsUnit (a n) := by
  simp only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← m_det, ne_zero_iff]

theorem m_inv (a : ∀ n, Mat D (W.F n)) : W.m D (fun n => (a n)⁻¹) = (W.m D a)⁻¹ := by
  by_cases h : IsUnit (W.m D a)
  · refine (inv_eq_left_inv ?_).symm
    rw [← m_mul, m_one]
    exact (m_unit.1 h).mono fun n hn => nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hn)
  · rw [nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).2 h), m_zero]
    exact (Ultrafilter.eventually_not.2 (mt m_unit.2 h)).mono fun n hn =>
      nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).2 hn)

/-! ### Brackets -/

variable (W) in
/-- The limit of a sequence of brackets. -/
def b (c : ∀ n, Bracket D (W.F n)) : Bracket D W.K := fun i j l => W.π fun n => c n i j l

variable (c : ∀ n, Bracket D (W.F n))

theorem b_ad (x : ∀ n, Vec D (W.F n)) : W.m D (fun n => ad (c n) (x n)) = ad (W.b c) (W.v x) := by
  ext l j
  simp only [ad, of_apply, m_apply, π_sum, π_mul]; rfl

theorem b_br (x y : ∀ n, Vec D (W.F n)) :
    W.v (fun n => br (c n) (x n) (y n)) = br (W.b c) (W.v x) (W.v y) := by
  simp only [← LieArith.ad_mulVec, m_mulVec, b_ad]

theorem b_killingMat : W.m D (fun n => killingMat (c n)) = killingMat (W.b c) := by
  ext i j
  simp only [killingMat, of_apply, killing, m_apply, m_trace, m_mul, b_ad, v_single]

theorem b_proj (a : ∀ n, Mat D (W.F n)) :
    W.v (fun n => Ad.proj (c n) (a n)) = Ad.proj (W.b c) (W.m D a) := by
  ext i
  simp only [v_apply, Ad.proj_apply, Ad.dual, Ad.bas, m_trace, m_mul, b_ad, m_mulVec, m_inv,
    b_killingMat, v_single]

theorem b_semi : IsSemisimple (W.b c) ↔ W.Ev fun n => IsSemisimple (c n) := by
  have h1 : (∀ x, br (W.b c) x x = 0) ↔ W.Ev fun n => ∀ x, br (c n) x x = 0 :=
    ⟨fun h => ev_all fun x => by simpa [← v_eq, b_br] using h (W.v x), fun h x => by
      obtain ⟨x, rfl⟩ := v_surj x
      simpa [← v_eq, b_br] using h.mono fun n hn => hn (x n)⟩
  have h2 : (∀ x y z, br (W.b c) x (br (W.b c) y z) =
      br (W.b c) (br (W.b c) x y) z + br (W.b c) y (br (W.b c) x z)) ↔ W.Ev fun n =>
      ∀ x y z, br (c n) x (br (c n) y z) = br (c n) (br (c n) x y) z + br (c n) y (br (c n) x z) :=
    ⟨fun h => ev_all fun x => ev_all fun y => ev_all fun z => by
      simpa [← v_eq, b_br] using h (W.v x) (W.v y) (W.v z), fun h x y z => by
      obtain ⟨x, rfl⟩ := v_surj x; obtain ⟨y, rfl⟩ := v_surj y; obtain ⟨z, rfl⟩ := v_surj z
      simpa [← v_eq, b_br] using h.mono fun n hn => hn (x n) (y n) (z n)⟩
  have h3 : IsUnit (killingMat (W.b c)).det ↔ W.Ev fun n => IsUnit (killingMat (c n)).det := by
    simp only [isUnit_iff_ne_zero, ← b_killingMat, ← m_det, ne_zero_iff]
  exact ⟨fun h => by
    filter_upwards [h1.1 h.1, h2.1 h.2, h3.1 h.3] with n a b c using ⟨a, b, c⟩,
    fun h => ⟨h1.2 (h.mono fun _ h => h.1), h2.2 (h.mono fun _ h => h.2),
      h3.2 (h.mono fun _ h => h.3)⟩⟩

theorem b_pres (g : ∀ n, Mat D (W.F n)) :
    PreservesBracket (W.b c) (W.m D g) ↔ W.Ev fun n => PreservesBracket (c n) (g n) := by
  unfold PreservesBracket
  refine ⟨fun h => ev_all fun x => ev_all fun y => ?_, fun h x y => ?_⟩
  · simpa [← v_eq, b_br, m_mulVec] using h (W.v x) (W.v y)
  · obtain ⟨x, rfl⟩ := v_surj x; obtain ⟨y, rfl⟩ := v_surj y
    simpa [← v_eq, b_br, m_mulVec] using h.mono fun n hn => hn (x n) (y n)

end UP

end

end LevelTheory.Loc
