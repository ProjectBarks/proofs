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

public import OddDegreeKernel.Forms.Density
import all OddDegreeKernel.Forms.Density

/-! # Counting classes of SLₙ(ℤ/q) modulo divisors of q -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.D

open Matrix Finset Inputs

attribute [local instance] Classical.propDecidable

noncomputable section

variable {d : ℕ}

/-- The cast from `ℤ`. -/
abbrev zc (R : Type) [CommRing R] : ℤ →+* R := Int.castRingHom R

/-- Applying a ring homomorphism entrywise. -/
abbrev mmap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (X : Mat d R) : Mat d S :=
  X.map φ

section Ring
variable {R S : Type} [CommRing R] [CommRing S]

theorem mmap_mul (φ : R →+* S) (X Y : Mat d R) : mmap φ (X * Y) = mmap φ X * mmap φ Y :=
  Matrix.map_mul
theorem mmap_transpose (φ : R →+* S) (X : Mat d R) : mmap φ Xᵀ = (mmap φ X)ᵀ := rfl
theorem mmap_one (φ : R →+* S) : mmap φ (1 : Mat d R) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)
theorem det_mmap (φ : R →+* S) (X : Mat d R) : (mmap φ X).det = φ X.det := (φ.map_det X).symm

/-- The pullback of a form. -/
def pb (X B : Mat d R) : Mat d R := Xᵀ * B * X

theorem pb_pb (X Y B : Mat d R) : pb X (pb Y B) = pb (Y * X) B := by
  simp only [pb, transpose_mul, Matrix.mul_assoc]

theorem pb_one (B : Mat d R) : pb 1 B = B := by simp [pb]

theorem adj_mul {X : Mat d R} (h : X.det = 1) : X.adjugate * X = 1 := by
  rw [adjugate_mul, h, one_smul]

end Ring

/-- Reduction of an integral matrix. -/
abbrev cm (n : ℕ) (X : Mat d ℤ) : Mat d (ZMod n) := mmap (zc (ZMod n)) X

/-- An integral lift. -/
def lf {d q : ℕ} (X : Mat d (ZMod q)) : Mat d ℤ := X.map fun a => (ZMod.cast a : ℤ)

theorem cm_lf {d q : ℕ} (X : Mat d (ZMod q)) : cm q (lf X) = X := by
  ext i j; simp [lf]

theorem cm_congr {n k : ℕ} (h : k ∣ n) {X Y : Mat d ℤ} (e : cm n X = cm n Y) : cm k X = cm k Y := by
  have := congrArg (mmap (ZMod.castHom h (ZMod k))) e
  have c : ∀ X : Mat d ℤ, mmap (ZMod.castHom h (ZMod k)) (cm n X) = cm k X := fun X => by ext i j; simp
  rwa [c, c] at this

theorem cm_pb {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (X B : Mat d R) :
    mmap φ (pb X B) = pb (mmap φ X) (mmap φ B) := by
  rw [pb, pb, mmap_mul, mmap_mul, mmap_transpose]

theorem cm_add (n : ℕ) (X Y : Mat d ℤ) : cm n (X + Y) = cm n X + cm n Y := by ext i j; simp
theorem cm_sub (n : ℕ) (X Y : Mat d ℤ) : cm n (X - Y) = cm n X - cm n Y := by ext i j; simp
theorem cm_mul (n : ℕ) (X Y : Mat d ℤ) : cm n (X * Y) = cm n X * cm n Y := mmap_mul _ _ _
theorem cm_one (n : ℕ) : cm n (1 : Mat d ℤ) = 1 := mmap_one _

/-- Entrywise divisibility. -/
def Dv (n : ℕ) (X : Mat d ℤ) : Prop := ∀ i j, (n : ℤ) ∣ X i j

theorem cm_eq_zero {n : ℕ} {X : Mat d ℤ} : cm n X = 0 ↔ Dv n X := by
  rw [← Matrix.ext_iff]; simp [Dv, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem cm_eq_iff {n : ℕ} {X Y : Mat d ℤ} : cm n X = cm n Y ↔ Dv n (X - Y) := by
  rw [← cm_eq_zero, cm_sub, sub_eq_zero]

theorem Dv.mono {n k : ℕ} {X : Mat d ℤ} (h : Dv n X) (hk : k ∣ n) : Dv k X :=
  fun i j => (Int.natCast_dvd_natCast.2 hk).trans (h i j)

theorem Dv.exists {n : ℕ} {X : Mat d ℤ} (h : Dv n X) : ∃ Y : Mat d ℤ, X = (n : ℤ) • Y :=
  ⟨X.map (· / n), by ext i j; simp [Int.mul_ediv_cancel' (h i j)]⟩

theorem dv_smul {n k : ℕ} (hn : n ≠ 0) {Y : Mat d ℤ} : Dv (n * k) ((n : ℤ) • Y) ↔ Dv k Y := by
  simp [Dv, mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hn)]

theorem cm_smul_self (n : ℕ) (Y : Mat d ℤ) : cm n ((n : ℤ) • Y) = 0 :=
  cm_eq_zero.2 fun i j => dvd_mul_right _ _

theorem cm_smul_inj {n k : ℕ} (hn : n ≠ 0) {Y Y' : Mat d ℤ} :
    cm (n * k) ((n : ℤ) • Y) = cm (n * k) ((n : ℤ) • Y') ↔ cm k Y = cm k Y' := by
  rw [cm_eq_iff, cm_eq_iff, ← smul_sub, dv_smul hn]

/-! ### Elements of `SL₃(ℤ/q)` -/

abbrev Gq (d q : ℕ) := SLn d (ZMod q)

/-- The underlying matrix. -/
def mt {d q : ℕ} (x : Gq d q) : Mat d (ZMod q) := x.1

theorem mt_mul {d q : ℕ} (x y : Gq d q) : mt (x * y) = mt x * mt y := rfl
theorem mt_one {d q : ℕ} : mt (1 : Gq d q) = 1 := rfl
theorem det_mt {d q : ℕ} (x : Gq d q) : (mt x).det = 1 := x.2

/-- Reduction modulo `n`. -/
def rd (n : ℕ) {d q : ℕ} (x : Gq d q) : Mat d (ZMod n) := cm n (lf (mt x))

section
variable {d q n : ℕ}

theorem rd_eq (h : n ∣ q) {x : Gq d q} {X : Mat d ℤ} (e : cm q X = mt x) : rd n x = cm n X :=
  cm_congr h ((cm_lf _).trans e.symm)

theorem rd_mul (h : n ∣ q) (x y : Gq d q) : rd n (x * y) = rd n x * rd n y := by
  rw [rd_eq h (X := lf (mt x) * lf (mt y)) (by rw [cm_mul, cm_lf, cm_lf, mt_mul]), cm_mul]; rfl

theorem rd_one (h : n ∣ q) : rd n (1 : Gq d q) = 1 := by
  rw [rd_eq h (X := 1) (by rw [cm_one, mt_one]), cm_one]

theorem det_rd (h : n ∣ q) (x : Gq d q) : (rd n x).det = 1 := by
  have h1 : (((lf (mt x)).det : ℤ) : ZMod q) = ((1 : ℤ) : ZMod q) := by
    have := det_mmap (zc (ZMod q)) (lf (mt x))
    rw [show mmap (zc (ZMod q)) (lf (mt x)) = mt x from cm_lf _, det_mt] at this
    simpa using this.symm
  have h2 : (q : ℤ) ∣ 1 - (lf (mt x)).det := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((Int.natCast_dvd_natCast.2 h).trans h2)
  rw [rd, cm, det_mmap]
  simpa using h3

theorem rd_congr {k : ℕ} (h : k ∣ n) {x y : Gq d q} (e : rd n x = rd n y) : rd k x = rd k y :=
  cm_congr h e

theorem rd_self (x : Gq d q) : rd q x = mt x := cm_lf _

theorem rd_inv_mul (h : n ∣ q) {x y : Gq d q} : rd n (x⁻¹ * y) = 1 ↔ rd n x = rd n y := by
  have e : rd n y = rd n x * rd n (x⁻¹ * y) := by rw [← rd_mul h, mul_inv_cancel_left]
  constructor
  · intro e'; rw [e, e', mul_one]
  · intro e'
    rw [← e'] at e
    have := congrArg ((rd n x).adjugate * ·) e
    simpa [← Matrix.mul_assoc, adj_mul (det_rd h x)] using this.symm

end

/-! ### Counting classes -/

/-- The classes modulo `n` met by `T`. -/
def cl (n : ℕ) {d q : ℕ} (T : Finset (Gq d q)) : Finset (Mat d (ZMod n)) := T.image (rd n)

/-- The number of classes modulo `n` met by `T`. -/
def nc (n : ℕ) {d q : ℕ} (T : Finset (Gq d q)) : ℕ := (cl n T).card

section
variable {d q n k : ℕ} [NeZero q]

theorem nc_self (T : Finset (Gq d q)) : nc q T = T.card :=
  card_image_of_injective _ fun x y e => Subtype.ext (show mt x = mt y by simpa [rd_self] using e)

theorem nc_pos {T : Finset (Gq d q)} (h : T.Nonempty) : 0 < nc n T := card_pos.2 (h.image _)

/-- If each fibre of `f` meets at most `μ` classes, then `T` meets at most `μ` times as many
classes as `f` has values. -/
theorem nc_le_mul {β : Type} [DecidableEq β] (T : Finset (Gq d q)) (f : Gq d q → β) (μ : ℕ)
    (hμ : ∀ x ∈ T, nc k (T.filter fun y => f y = f x) ≤ μ) : nc k T ≤ μ * (T.image f).card := by
  have : T.image (rd k) ⊆ (T.image f).biUnion fun c => (T.filter fun y => f y = c).image (rd k) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    exact mem_biUnion.2 ⟨f x, mem_image_of_mem _ hx, mem_image_of_mem _ (mem_filter.2 ⟨hx, rfl⟩)⟩
  refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ μ fun c hc => ?_).trans_eq
    (mul_comm _ _))
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
  exact hμ x hx

theorem nc_le_of_code {β : Type} [DecidableEq β] (T : Finset (Gq d q)) (f : Gq d q → β) (C : Finset β)
    (hC : ∀ x ∈ T, f x ∈ C) (hf : ∀ x ∈ T, ∀ y ∈ T, f x = f y → rd k x = rd k y) :
    nc k T ≤ C.card := by
  have := nc_le_mul (k := k) T f 1 fun x hx => card_le_one.2 fun a ha b hb => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
    rw [mem_filter] at hy hz
    exact hf y hy.1 z hz.1 (hy.2.trans hz.2.symm)
  rw [one_mul] at this
  exact this.trans (card_le_card (image_subset_iff.2 hC))

/-- Upper bound for one step: `S` contains the differences. -/
theorem nc_step_le (hk : n * k ∣ q) (T S : Finset (Gq d q))
    (hS : ∀ x ∈ T, ∀ y ∈ T, rd n (x⁻¹ * y) = 1 → x⁻¹ * y ∈ S) :
    nc (n * k) T ≤ nc (n * k) S * nc n T := by
  have hn : n ∣ q := (dvd_mul_right n k).trans hk
  refine nc_le_mul (k := n * k) T (rd n) _ fun x hx => ?_
  refine le_trans (card_le_card fun c hc => ?_) (card_image_le (f := (rd (n * k) x * ·)))
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
  rw [mem_filter] at hy
  exact mem_image.2 ⟨_, mem_image_of_mem _ (hS x hx y hy.1 ((rd_inv_mul hn).2 hy.2.symm)),
    by rw [← rd_mul hk, mul_inv_cancel_left]⟩

/-- Lower bound for one step. -/
theorem le_nc_step (hk : n * k ∣ q) (S : Finset (Gq d q)) (hS : ∀ y ∈ S, rd n y = 1) :
    nc (n * k) S * nc n (univ : Finset (Gq d q)) ≤ nc (n * k) (univ : Finset (Gq d q)) := by
  have hn : n ∣ q := (dvd_mul_right n k).trans hk
  let f : Mat d (ZMod (n * k)) → Mat d (ZMod n) := mmap (ZMod.castHom (dvd_mul_right n k) (ZMod n))
  have hf : ∀ x : Gq d q, f (rd (n * k) x) = rd n x := fun x => by ext i j; simp [f, rd]
  refine mul_card_image_le_card_of_maps_to (f := f) (fun c hc => ?_) _ fun c hc => ?_
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    rw [hf]; exact mem_image_of_mem _ (mem_univ x)
  obtain ⟨x, -, rfl⟩ := mem_image.1 hc
  have hinj : Function.Injective (rd (n * k) x * ·) := fun a b e => by
    simpa [← Matrix.mul_assoc, adj_mul (det_rd hk x)] using
      congrArg ((rd (n * k) x).adjugate * ·) e
  rw [nc, ← card_image_of_injective _ hinj]
  refine card_le_card fun c hc => ?_
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hd
  rw [← rd_mul hk]
  exact mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), by rw [hf, rd_mul hn, hS y hy, mul_one]⟩

end

end

end DirectPart.D
