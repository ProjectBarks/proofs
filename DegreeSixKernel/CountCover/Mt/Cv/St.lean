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
public import DegreeSixKernel.CountCover.Mt.Cv.Cov
public import DegreeSixKernel.CountCover.Mt.Cv.Grp
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Canonical lifts of transvections over a division ring

A `Sys G D r` is a group `G` of invertible `r × r` matrices over a division ring `D`
containing all elementary transvections. In a central extension of `G` by `ZMod n` we lift
the transvections canonically and compute with Weyl and diagonal elements.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

namespace CountCover.Mt

open Matrix Cov

section Mat

variable {D : Type} [DivisionRing D] {r : ℕ}

/-- The transvection matrix. -/
abbrev tm (i j : Fin r) (t : D) : Matrix (Fin r) (Fin r) D := 1 + single i j t

theorem tm_add {i j : Fin r} (h : i ≠ j) (s t : D) : tm i j (s + t) = tm i j s * tm i j t := by
  simp [tm, mul_add, add_mul, single_mul_single_of_ne _ _ _ _ h.symm, single_add, add_assoc,
    add_comm (single i j s)]

theorem tm_comm {i j k l : Fin r} (h1 : j ≠ k) (h2 : l ≠ i) (s t : D) :
    tm i j s * tm k l t = tm k l t * tm i j s := by
  simp only [tm, mul_add, add_mul, mul_one, one_mul, single_mul_single_of_ne _ _ _ _ h1,
    single_mul_single_of_ne _ _ _ _ h2, add_zero]
  abel

theorem tm_chev {i j k : Fin r} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s t : D) :
    tm i j s * tm j k t = tm i k (s * t) * (tm j k t * tm i j s) := by
  simp only [tm, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hjk.symm,
    single_mul_single_of_ne _ _ _ _ hik.symm, single_mul_single_of_ne _ _ _ _ hik,
    single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ hjk, add_zero]
  abel

theorem tm_mul_apply (i j : Fin r) (t : D) (M : Matrix (Fin r) (Fin r) D) (a b : Fin r) :
    (tm i j t * M) a b = M a b + if a = i then t * M j b else 0 := by
  rw [tm, add_mul, one_mul, Matrix.add_apply]
  split_ifs with h
  · subst h; rw [single_mul_apply_same]
  · rw [single_mul_apply_of_ne _ _ _ _ _ h]

/-- The monomial matrix sending the `j`-th basis vector to `a j` times the `σ j`-th. -/
def mon (σ : Equiv.Perm (Fin r)) (a : Fin r → Dˣ) : Matrix (Fin r) (Fin r) D :=
  Matrix.of fun i j => if i = σ j then (a j : D) else 0

theorem mon_apply (σ : Equiv.Perm (Fin r)) (a : Fin r → Dˣ) (i j : Fin r) :
    mon σ a i j = if i = σ j then (a j : D) else 0 := rfl

@[simp] theorem mon_self (σ : Equiv.Perm (Fin r)) (a : Fin r → Dˣ) (j : Fin r) :
    mon σ a (σ j) j = a j := by simp [mon_apply]

theorem mon_mul_apply (σ : Equiv.Perm (Fin r)) (a : Fin r → Dˣ) (M : Matrix (Fin r) (Fin r) D)
    (i j : Fin r) : (mon σ a * M) (σ i) j = a i * M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [mon_apply, hk.symm]
  · simp

theorem mul_mon_apply (σ : Equiv.Perm (Fin r)) (a : Fin r → Dˣ) (M : Matrix (Fin r) (Fin r) D)
    (i j : Fin r) : (M * mon σ a) i j = M i (σ j) * a j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp
  · intro k _ hk; simp [mon_apply, hk]
  · simp

theorem mon_mul (σ τ : Equiv.Perm (Fin r)) (a b : Fin r → Dˣ) :
    mon σ a * mon τ b = mon (σ * τ) fun j => a (τ j) * b j := by
  ext i j
  rw [mul_mon_apply]
  rw [mon_apply, mon_apply]
  by_cases h : i = σ (τ j)
  · simp [h]
  · simp [h]

theorem mon_one (a : Fin r → Dˣ) : mon 1 a = diagonal fun i => (a i : D) := by
  ext i j; by_cases h : i = j <;> simp [mon_apply, diagonal_apply, h]

theorem mon_inj {σ τ : Equiv.Perm (Fin r)} {a b : Fin r → Dˣ} (h : mon σ a = mon τ b) :
    σ = τ ∧ a = b := by
  obtain rfl : σ = τ := Equiv.ext fun j => by
    have := congrFun (congrFun h (σ j)) j
    rw [mon_self, mon_apply] at this
    split_ifs at this with e
    · exact e
    · exact absurd this (a j).ne_zero
  exact ⟨rfl, funext fun j => Units.ext (by simpa using congrFun (congrFun h (σ j)) j)⟩

theorem mon_tm (σ : Equiv.Perm (Fin r)) (a : Fin r → Dˣ) (i j : Fin r) (t : D) :
    mon σ a * tm i j t = tm (σ i) (σ j) (a i * t * ((a j)⁻¹ : Dˣ)) * mon σ a := by
  rw [tm, tm, mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext p q
  obtain ⟨p, rfl⟩ := σ.surjective p
  rw [mon_mul_apply, mul_mon_apply, single_apply, single_apply]
  by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq]

/-- The entries of the Weyl matrix. -/
def wa (i j : Fin r) (u : Dˣ) : Fin r → Dˣ := fun l => if l = j then u else if l = i then -u⁻¹ else 1

/-- The entries of `h_ij(u)`. -/
def ha (i j : Fin r) (u : Dˣ) : Fin r → Dˣ := fun l => if l = i then u else if l = j then u⁻¹ else 1

@[simp] theorem ha_left (i j : Fin r) (u : Dˣ) : ha i j u i = u := by simp [ha]
theorem ha_right {i j : Fin r} (h : i ≠ j) (u : Dˣ) : ha i j u j = u⁻¹ := by simp [ha, h.symm]
theorem ha_other {i j l : Fin r} (h : l ≠ i) (h' : l ≠ j) (u : Dˣ) : ha i j u l = 1 := by
  simp [ha, h, h']

theorem tm_w {i j : Fin r} (h : i ≠ j) (u : Dˣ) :
    tm i j (u : D) * tm j i (-(u : D)⁻¹) * tm i j (u : D) = mon (Equiv.swap i j) (wa i j u) := by
  have hu := u.ne_zero
  have e1 : tm i j (u : D) * tm j i (-(u : D)⁻¹) * tm i j (u : D) =
      1 + single i j (u : D) + single j i (-(u : D)⁻¹) + single i i (-1) + single j j (-1) := by
    simp only [tm, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h.symm, add_zero,
      mul_neg, neg_mul, mul_inv_cancel₀ hu, inv_mul_cancel₀ hu, neg_neg, one_mul, mul_one, ← single_neg]
    abel
  rw [e1]
  ext p q
  simp only [Matrix.add_apply, Matrix.one_apply, single_apply, mon_apply, wa]
  by_cases hqj : q = j
  · subst hqj
    by_cases hpi : p = i
    · subst hpi; simp [h, h.symm]
    · by_cases hpq : p = q
      · subst hpq; simp [h, h.symm]
      · simp [h, h.symm, hpi, Ne.symm hpi, hpq, Ne.symm hpq]
  · by_cases hqi : q = i
    · subst hqi
      by_cases hpj : p = j
      · subst hpj; simp [h, h.symm]
      · by_cases hpq : p = q
        · subst hpq; simp [h, h.symm]
        · simp [h, h.symm, hpj, Ne.symm hpj, hpq, Ne.symm hpq]
    · rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]
      simp [hqi, hqj, Ne.symm hqi, Ne.symm hqj]

theorem mon_h {i j : Fin r} (h : i ≠ j) (u : Dˣ) :
    mon (Equiv.swap i j) (wa i j u) * mon (Equiv.swap i j) (wa i j (-1)) = mon 1 (ha i j u) := by
  rw [mon_mul, Equiv.swap_mul_self]
  congr 1
  funext l
  by_cases hi : l = i
  · subst hi; simp [wa, ha, h]
  · by_cases hj : l = j
    · subst hj; simp [wa, ha, h, h.symm]
    · simp [wa, ha, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem exists_third (hr : 3 ≤ r) (i j : Fin r) : ∃ k : Fin r, k ≠ i ∧ k ≠ j := by
  by_contra hc
  push Not at hc
  have : (Finset.univ : Finset (Fin r)) ⊆ {i, j} := fun k _ => by
    by_cases hk : k = i
    · simp [hk]
    · simp [hc k hk]
  have h2 := (Finset.card_le_card this).trans Finset.card_le_two
  rw [Finset.card_fin] at h2
  omega

end Mat

variable (G D : Type) [Group G] [DivisionRing D] (r : ℕ) in
/-- A group of matrices containing the elementary transvections. -/
structure Sys where
  m : G →* Matrix (Fin r) (Fin r) D
  inj : Function.Injective m
  x : Fin r → Fin r → D → G
  m_x : ∀ i j t, i ≠ j → m (x i j t) = tm i j t
  three : 3 ≤ r

variable (G E D : Type) [Group G] [Group E] [DivisionRing D] (r n : ℕ) in
/-- A central extension of a group of matrices. -/
structure St where
  S : Sys G D r
  C : Cov G E n

namespace St

variable {G E D : Type} [Group G] [Group E] [DivisionRing D] {r n : ℕ} [CharZero D] [NeZero n]
variable (Z : St G E D r n)

/-- The matrix of an element of the cover. -/
abbrev M (e : E) : Matrix (Fin r) (Fin r) D := Z.S.m (Z.C.θ e)

theorem M_mul (e f : E) : Z.M (e * f) = Z.M e * Z.M f := by simp [M]
theorem M_one : Z.M 1 = 1 := by simp [M]

variable {Z} in
theorem θ_eq {e f : E} (h : Z.M e = Z.M f) : Z.C.θ e = Z.C.θ f := Z.S.inj h

/-- The canonical lift of `x_ij(t)`. -/
def X (i j : Fin r) : D → E := Z.C.can (Z.S.x i j)

/-- The Weyl element. -/
def W (i j : Fin r) (u : Dˣ) : E := Z.X i j u * Z.X j i (-(u : D)⁻¹) * Z.X i j u

/-- The diagonal element. -/
def H (i j : Fin r) (u : Dˣ) : E := Z.W i j u * Z.W i j (-1)

/-- `e` lies over the monomial matrix `mon σ a`. -/
def Mon (e : E) (σ : Equiv.Perm (Fin r)) (a : Fin r → Dˣ) : Prop := Z.M e = mon σ a

/-- `e` lies over the diagonal matrix with entries `a`. -/
abbrev Dg (e : E) (a : Fin r → Dˣ) : Prop := Z.Mon e 1 a

variable {Z} {i j k l : Fin r}

theorem par (h : i ≠ j) : Par (Z.S.x i j) := fun s t =>
  Z.S.inj (by rw [map_mul, Z.S.m_x _ _ _ h, Z.S.m_x _ _ _ h, Z.S.m_x _ _ _ h, tm_add h])

theorem θ_X (h : i ≠ j) (t : D) : Z.C.θ (Z.X i j t) = Z.S.x i j t := θ_can (par h) t

theorem M_X (h : i ≠ j) (t : D) : Z.M (Z.X i j t) = tm i j t := by
  rw [M, θ_X h, Z.S.m_x _ _ _ h]

theorem X_add (h : i ≠ j) (s t : D) : Z.X i j (s + t) = Z.X i j s * Z.X i j t :=
  par_can (par h) s t

theorem X_zero (h : i ≠ j) : Z.X i j 0 = 1 := (par_can (par h)).zero

theorem X_neg (h : i ≠ j) (t : D) : Z.X i j (-t) = (Z.X i j t)⁻¹ := (par_can (par h)).neg t

theorem x_comm (h : i ≠ j) (h' : k ≠ l) (h1 : j ≠ k) (h2 : l ≠ i) (s t : D) :
    Commute (Z.S.x i j s) (Z.S.x k l t) :=
  Z.S.inj (by rw [map_mul, map_mul, Z.S.m_x _ _ _ h, Z.S.m_x _ _ _ h', tm_comm h1 h2])

theorem X_comm (h : i ≠ j) (h' : k ≠ l) (h1 : j ≠ k) (h2 : l ≠ i) (s t : D) :
    Commute (Z.X i j s) (Z.X k l t) :=
  can_comm (par h) s fun s' => by rw [θ_X h']; exact x_comm h h' h1 h2 s' t

theorem X_chev (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s t : D) :
    Z.X i j s * Z.X j k t = Z.X i k (s * t) * (Z.X j k t * Z.X i j s) :=
  can_chev (par hij) (par hjk) (par hik)
    (fun s t => Z.S.inj (by
      simp only [map_mul, Z.S.m_x _ _ _ hij, Z.S.m_x _ _ _ hjk, Z.S.m_x _ _ _ hik]
      exact tm_chev hij hjk hik s t))
    (fun r s => x_comm hik hij hik.symm hij.symm r s)
    (fun r t => x_comm hik hjk hjk.symm hik.symm r t) s t

theorem X_cmr (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s t : D) :
    cmr (Z.X i j s) (Z.X j k t) = Z.X i k (s * t) := by
  rw [cmr, X_chev hij hjk hik]; group

/-- Conjugation of canonical lifts. -/
theorem X_conj (h : i ≠ j) (h' : k ≠ l) {e : E} (a b : D)
    (he : ∀ t, Z.M e * tm i j t = tm k l (a * t * b) * Z.M e) (t : D) :
    e * Z.X i j t = Z.X k l (a * t * b) * e :=
  can_conj (fun t => a * t * b) (fun t => by rw [mul_dv, dv_mul])
    (fun t => Z.S.inj (by rw [map_mul, map_mul, Z.S.m_x _ _ _ h, Z.S.m_x _ _ _ h']; exact he t)) t

/-! ### Monomial elements -/

variable {e f : E} {σ τ : Equiv.Perm (Fin r)} {a b : Fin r → Dˣ}

theorem Mon.mul (he : Z.Mon e σ a) (hf : Z.Mon f τ b) :
    Z.Mon (e * f) (σ * τ) fun j => a (τ j) * b j := by
  rw [Mon, M_mul, he, hf, mon_mul]

theorem Mon.inv (he : Z.Mon e σ a) : Z.Mon e⁻¹ σ⁻¹ fun j => (a (σ⁻¹ j))⁻¹ := by
  have : Z.M e * mon σ⁻¹ (fun j => (a (σ⁻¹ j))⁻¹) = Z.M e * Z.M e⁻¹ := by
    rw [← M_mul, mul_inv_cancel, M_one, he, mon_mul, mul_inv_cancel, mon_one]
    simp
  calc Z.M e⁻¹ = Z.M e⁻¹ * (Z.M e * Z.M e⁻¹) := by rw [← M_mul, ← M_mul]; simp
    _ = _ := by rw [← this, ← mul_assoc, ← M_mul, inv_mul_cancel, M_one, one_mul]

theorem Mon.congr (he : Z.Mon e σ a) (hσ : σ = τ) (ha : a = b) : Z.Mon e τ b := hσ ▸ ha ▸ he

theorem mon_one' : Z.Mon 1 1 fun _ => 1 := by rw [Mon, M_one, mon_one]; simp

theorem Dg.mul' (he : Z.Dg e a) (hf : Z.Dg f b) : Z.Dg (e * f) fun j => a j * b j :=
  (Mon.mul he hf).congr (mul_one _) rfl

theorem Dg.inv' (he : Z.Dg e a) : Z.Dg e⁻¹ fun j => (a j)⁻¹ :=
  (Mon.inv he).congr inv_one rfl

theorem Dg.cmr' (he : Z.Dg e a) (hf : Z.Dg f b) :
    Z.Dg (cmr e f) fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹ :=
  ((he.mul' hf).mul' he.inv').mul' hf.inv'

theorem Mon.X (he : Z.Mon e σ a) (h : i ≠ j) (t : D) :
    e * Z.X i j t = Z.X (σ i) (σ j) (a i * t * ((a j)⁻¹ : Dˣ)) * e :=
  X_conj h (σ.injective.ne h) _ _ (fun t => by rw [he]; exact mon_tm σ a i j t) t

theorem Mon.X' (he : Z.Mon e σ a) (h : i ≠ j) {t t' : D} (hk : σ i = k) (hl : σ j = l)
    (ht : (a i : D) * t = t' * a j) : e * Z.X i j t = Z.X k l t' * e := by
  subst hk hl
  rw [he.X h, ht, Units.mul_inv_cancel_right]

theorem Mon.X_rev (he : Z.Mon e σ a) (h : i ≠ j) (t : D) :
    ∃ t', Z.X (σ i) (σ j) t * e = e * Z.X i j t' :=
  ⟨((a i)⁻¹ : Dˣ) * t * a j, (he.X' h rfl rfl (by simp [mul_assoc])).symm⟩

theorem Mon.W (he : Z.Mon e σ a) (h : i ≠ j) (u : Dˣ) :
    e * Z.W i j u = Z.W (σ i) (σ j) (a i * u * (a j)⁻¹) * e := by
  have h1 := he.X' h (t := u) (t' := ((a i * u * (a j)⁻¹ : Dˣ) : D)) rfl rfl (by simp)
  have h2 := he.X' h.symm (t := -(u : D)⁻¹) (t' := -((a i * u * (a j)⁻¹ : Dˣ) : D)⁻¹) rfl rfl
    (by simp [mul_assoc])
  simp only [St.W]
  rw [← mul_assoc, ← mul_assoc, h1, mul_assoc _ e, h2, ← mul_assoc, mul_assoc _ e, h1]
  simp only [mul_assoc]

theorem Mon.W' (he : Z.Mon e σ a) (h : i ≠ j) {u v : Dˣ} (hk : σ i = k) (hl : σ j = l)
    (hv : a i * u * (a j)⁻¹ = v) : e * Z.W i j u = Z.W k l v * e := by
  subst hk hl hv; exact he.W h u

theorem W_neg (h : i ≠ j) (u : Dˣ) : Z.W i j (-u) = (Z.W i j u)⁻¹ := by
  simp only [W, Units.val_neg, inv_neg, neg_neg, X_neg h, X_neg h.symm, inv_inv, _root_.mul_inv_rev,
    mul_assoc]

theorem H_one (h : i ≠ j) : Z.H i j 1 = 1 := by rw [H, W_neg h, mul_inv_cancel]

theorem W_eq (h : i ≠ j) (u : Dˣ) : Z.W i j u = Z.H i j u * Z.W i j 1 := by
  rw [H, W_neg h, inv_mul_cancel_right]

theorem W_W (h : i ≠ j) (u v : Dˣ) : Z.W i j u * (Z.W i j v)⁻¹ = Z.H i j u * (Z.H i j v)⁻¹ := by
  unfold H; group

theorem mon_W (h : i ≠ j) (u : Dˣ) : Z.Mon (Z.W i j u) (Equiv.swap i j) (wa i j u) := by
  rw [Mon, W, M_mul, M_mul, M_X h, M_X h.symm, tm_w h]

theorem dg_H (h : i ≠ j) (u : Dˣ) : Z.Dg (Z.H i j u) (ha i j u) := by
  rw [Dg, Mon, H, M_mul, mon_W h, mon_W h, mon_h h]

theorem W_alt (h : i ≠ j) (u : Dˣ) :
    Z.W i j u = Z.X j i (-(u : D)⁻¹) * Z.X i j u * Z.X j i (-(u : D)⁻¹) := by
  have h1 : Z.W i j u * Z.X i j u = Z.X j i (-(u : D)⁻¹) * Z.W i j u :=
    (mon_W h u).X' h (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _) (by simp [wa, h])
  rw [W] at h1 ⊢
  exact mul_right_cancel (h1.trans (by simp only [mul_assoc]))

theorem W_swap (h : i ≠ j) (u : Dˣ) : Z.W j i u = Z.W i j (-u⁻¹) := by
  rw [W_alt h]; simp [W]

theorem X_eq_Y (h : i ≠ j) (u : Dˣ) :
    Z.X i j u = Z.X j i (u : D)⁻¹ * Z.W i j u * Z.X j i (u : D)⁻¹ := by
  rw [W_alt h, X_neg h.symm]; group

/-- Conjugating a diagonal element by a monomial element. -/
theorem Mon.H (he : Z.Mon e σ a) (h : i ≠ j) (u : Dˣ) :
    e * Z.H i j u =
      Z.H (σ i) (σ j) (a i * u * (a j)⁻¹) * (Z.H (σ i) (σ j) (a i * (a j)⁻¹))⁻¹ * e := by
  rw [← W_W (σ.injective.ne h), ← W_neg (σ.injective.ne h), St.H,
    ← mul_assoc, he.W h, mul_assoc _ e, he.W' h rfl rfl (v := -(a i * (a j)⁻¹)) (by simp),
    ← mul_assoc]

theorem Mon.H' (he : Z.Mon e σ a) (h : i ≠ j) {u v w : Dˣ} (hk : σ i = k) (hl : σ j = l)
    (hv : a i * u * (a j)⁻¹ = v) (hw : a i * (a j)⁻¹ = w) :
    e * Z.H i j u = Z.H k l v * (Z.H k l w)⁻¹ * e := by
  subst hk hl hv hw; exact he.H h u

end St

end CountCover.Mt

end
end
