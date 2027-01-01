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

public import OddDegreeKernel.Density.Glob
import all OddDegreeKernel.Density.Glob

/-! # One lifting step for SLn d and for the isometries -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.D

open Matrix Finset Inputs

attribute [local instance] Classical.propDecidable

noncomputable section

variable {d q n p : ℕ} [NeZero q]

/-- The elements congruent to `1` modulo `n`. -/
def kr (d q n : ℕ) [NeZero q] : Finset (Gq d q) := univ.filter fun y => rd n y = 1

theorem mem_kr {y : Gq d q} : y ∈ kr d q n ↔ rd n y = 1 := by simp [kr]

/-- The isometries of `B`. -/
def iso (d q : ℕ) [NeZero q] (B : Mat d ℤ) : Finset (Gq d q) :=
  univ.filter fun y => pb (mt y) (cm q B) = cm q B

theorem mem_iso {B : Mat d ℤ} {y : Gq d q} : y ∈ iso d q B ↔ pb (mt y) (cm q B) = cm q B := by simp [iso]

theorem mul_inv_mem_iso {B : Mat d ℤ} {x y : Gq d q}
    (e : pb (mt x) (cm q B) = pb (mt y) (cm q B)) : y * x⁻¹ ∈ iso d q B := by
  rw [mem_iso, mt_mul, ← pb_pb, ← e, pb_pb, ← mt_mul, mul_inv_cancel, mt_one, pb_one]

/-! ### Many elements in the kernel -/

/-- All positions except `(i₀, i₀)`. -/
abbrev Pos (i₀ : Fin d) : Type := {e : Fin d × Fin d // e ≠ (i₀, i₀)}

/-- The matrix with entries `c` and zero at `(i₀, i₀)`. -/
def tl0 (i₀ : Fin d) (c : Pos i₀ → ℤ) : Mat d ℤ :=
  of fun i j => if h : (i, j) = (i₀, i₀) then 0 else c ⟨(i, j), h⟩

/-- A traceless matrix. -/
def tl (i₀ : Fin d) (c : Pos i₀ → ℤ) : Mat d ℤ :=
  tl0 i₀ c - single i₀ i₀ (trace (tl0 i₀ c))

theorem tl_apply (i₀ : Fin d) (c : Pos i₀ → ℤ) (e : Pos i₀) : tl i₀ c e.1.1 e.1.2 = c e := by
  obtain ⟨⟨i, j⟩, h⟩ := e
  have h' : ¬ (i₀ = i ∧ i₀ = j) := fun ⟨e1, e2⟩ => h (by rw [← e1, ← e2])
  have h'' : ¬ (i = i₀ ∧ j = i₀) := fun e => h' ⟨e.1.symm, e.2.symm⟩
  simp [tl, tl0, h, h', h'']

theorem det_tl (n : ℤ) (i₀ : Fin d) (c : Pos i₀ → ℤ) : n ^ 2 ∣ (1 + n • tl i₀ c).det - 1 := by
  have : trace (tl i₀ c) = 0 := by simp [tl]
  rw [det_one_add_smul, this]
  exact ⟨(det (1 + (Polynomial.X : Polynomial ℤ) • (tl i₀ c).map Polynomial.C)).divX.divX.eval n,
    by ring⟩

/-- Every prime dividing `q` divides `n`. -/
def Full (q n : ℕ) : Prop := ∀ r, r.Prime → r ∣ q → r ∣ n

theorem exists_inv (hf : Full q n) (t : ℤ) : ∃ e : ℤ, (q : ℤ) ∣ e * (1 + n * t) - 1 := by
  have hc : IsCoprime (1 + n * t) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd h
    have h1 : (r : ℤ) ∣ q := (Int.natCast_dvd_natCast.2 hd).trans (Int.gcd_dvd_right _ _)
    have h2 : (r : ℤ) ∣ 1 + n * t := (Int.natCast_dvd_natCast.2 hd).trans (Int.gcd_dvd_left _ _)
    have h3 : (r : ℤ) ∣ n := Int.natCast_dvd_natCast.2 (hf r hr (Int.natCast_dvd_natCast.1 h1))
    have h4 : (r : ℤ) ∣ 1 := (dvd_add_left (h3.mul_right t)).1 h2
    exact hr.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h4))
  obtain ⟨u, v, huv⟩ := hc
  exact ⟨u, -v, by linear_combination huv⟩

theorem exists_lift (hf : Full q n) (hk : n * p ∣ q) (hp : p ∣ n) (i₀ : Fin d)
    (c : Pos i₀ → ℤ) :
    ∃ y : Gq d q, rd (n * p) y = cm (n * p) (1 + (n : ℤ) • tl i₀ c) := by
  obtain ⟨t, ht⟩ := det_tl n i₀ c
  replace ht : (1 + (n : ℤ) • tl i₀ c).det = 1 + n ^ 2 * t := by linear_combination ht
  obtain ⟨e, he⟩ := exists_inv hf (n * t)
  set X := (1 + (n : ℤ) • tl i₀ c)
  let D : Mat d ℤ := diagonal fun i => if i = i₀ then e else 1
  have hD : (cm q (D * X)).det = 1 := by
    rw [cm, det_mmap, det_mul, det_diagonal, ht]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (e * (1 + n * (n * t))) q).2 he
    simpa [D, show (n : ℤ) ^ 2 * t = n * (n * t) by ring] using this.symm
  refine ⟨⟨cm q (D * X), hD⟩, (rd_eq hk (X := D * X) rfl).trans ?_⟩
  have hnp : ((n * p : ℕ) : ℤ) ∣ (n : ℤ) * (n * t) := by
    push_cast; exact mul_dvd_mul_left _ ((Int.natCast_dvd_natCast.2 hp).mul_right t)
  have he1 : (e : ZMod (n * p)) = 1 := by
    have h1 : ((n * p : ℕ) : ℤ) ∣ e - 1 := by
      have := dvd_sub ((Int.natCast_dvd_natCast.2 hk).trans he) (hnp.mul_left e)
      convert this using 1; ring
    simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub 1 e _).2 h1).symm
  have : cm (n * p) D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i = i₀ <;> simp [D, he1, hi]
    · simp [D, hij]
  rw [cm_mul, this, one_mul]

theorem le_nc_kr (i₀ : Fin d) (hf : Full q n) (hk : n * p ∣ q) (hp : p ∣ n) (hp0 : 0 < p) :
    p ^ (d * d - 1) ≤ nc (n * p) (kr d q n) := by
  have hn : n ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) ((dvd_mul_right n p).trans hk)
  choose y hy using fun c : Pos i₀ → Fin p => exists_lift hf hk hp i₀ fun i => (c i : ℕ)
  have : (univ : Finset (Pos i₀ → Fin p)).card ≤ nc (n * p) (kr d q n) := by
    refine card_le_card_of_injOn (fun c => rd (n * p) (y c)) (fun c _ => ?_) fun c _ c' _ e => ?_
    · refine mem_image_of_mem _ (mem_kr.2 ?_)
      have := cm_congr (dvd_mul_right n p) (hy c)
      rw [cm_add, cm_one, cm_smul_self, add_zero] at this; exact this
    · simp only [hy, cm_add, add_right_inj, cm_smul_inj hn] at e
      ext i
      rw [cm_eq_iff] at e
      have h9 := e i.1.1 i.1.2
      simp only [Matrix.sub_apply, tl_apply] at h9
      exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 (Int.modEq_iff_dvd.2 h9).symm)
        (c i).2 (c' i).2
  simpa using this

/-! ### Few isometries in the kernel -/

/-- The quotient `(y - 1)/n`. -/
def quo (n : ℕ) (y : Gq d q) : Mat d ℤ := (lf (mt y) - 1).map (· / n)

theorem eq_quo {y : Gq d q} (hy : rd n y = 1) : lf (mt y) = 1 + (n : ℤ) • quo n y := by
  rw [← cm_one] at hy
  have h : (n : ℤ) • quo n y = lf (mt y) - 1 := by
    ext i j; exact Int.mul_ediv_cancel' (cm_eq_iff.1 hy i j)
  rw [h]; abel

theorem rd_eq_of_quo (hn : n ≠ 0) {y z : Gq d q} (hy : rd n y = 1) (hz : rd n z = 1)
    (e : cm p (quo n y) = cm p (quo n z)) : rd (n * p) y = rd (n * p) z := by
  unfold rd; rw [eq_quo hy, eq_quo hz, cm_add, cm_add, (cm_smul_inj hn).2 e]

/-- Skew-symmetric modulo `p`, with vanishing diagonal. -/
def Skw (p : ℕ) (Z : Mat d ℤ) : Prop := Dv p (Z + Zᵀ) ∧ ∀ i, (p : ℤ) ∣ Z i i

/-- Positions above the diagonal. -/
abbrev Up (d : ℕ) : Type := {e : Fin d × Fin d // e.1 < e.2}

theorem card_up (d : ℕ) : Fintype.card (Up d) = pairs d := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
    Nat.choose_two_right, pairs]

def up3 (p : ℕ) (Z : Mat d ℤ) : Up d → ZMod p := fun e => Z e.1.1 e.1.2

theorem Skw.eq {Z Z' : Mat d ℤ} (h : Skw p Z) (h' : Skw p Z') (e : up3 p Z = up3 p Z') :
    cm p Z = cm p Z' := by
  have a : ∀ Z : Mat d ℤ, Skw p Z → ∀ i j, ((Z j i : ℤ) : ZMod p) = -Z i j := fun Z h i j => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h.1 i j)
    simp at this; linear_combination this
  have b : ∀ Z : Mat d ℤ, Skw p Z → ∀ i, ((Z i i : ℤ) : ZMod p) = 0 := fun Z h i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h.2 i)
  have u : ∀ i j, i < j → ((Z i j : ℤ) : ZMod p) = Z' i j := fun i j hij =>
    congrFun e ⟨(i, j), hij⟩
  ext i j
  change ((Z i j : ℤ) : ZMod p) = Z' i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact u i j hij
  · rw [b Z h, b Z' h']
  · rw [a Z h j i, a Z' h' j i, u j i hij]

theorem pb_expand (n : ℤ) (Y : Mat d ℤ) {B : Mat d ℤ} (hB : Bᵀ = B) :
    pb (1 + n • Y) B - B = n • (B * Y + (B * Y)ᵀ + n • pb Y B) := by
  simp only [pb, transpose_add, transpose_one, transpose_smul, transpose_mul, hB, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_smul, Matrix.mul_assoc]
  abel

/-- The steps in which the diagonal is controlled. -/
def Ctl (q n p : ℕ) : Prop := p ≠ 2 ∨ (4 ∣ n ∧ n * 4 ∣ q)

theorem skw_quo {B : Mat d ℤ} (hB : Bᵀ = B) (hk : n * p ∣ q) (hp : p.Prime) (hpn : p ∣ n)
    (hc : Ctl q n p) {y : Gq d q} (hy : rd n y = 1) (hi : y ∈ iso d q B) :
    Skw p (B * quo n y) := by
  have hn : n ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) ((dvd_mul_right n p).trans hk)
  set Z := B * quo n y
  set W := pb (quo n y) B
  have h0 : Dv q ((n : ℤ) • (Z + Zᵀ + (n : ℤ) • W)) := by
    rw [← pb_expand _ _ hB, ← eq_quo hy, ← cm_eq_iff, cm, cm_pb]
    exact (congrArg (pb · _) (cm_lf _)).trans (mem_iso.1 hi)
  have h1 : ∀ k, n * k ∣ q → ∀ i j, (k : ℤ) ∣ Z i j + Z j i + n * W i j := fun k hk i j =>
    (dv_smul hn).1 (h0.mono hk) i j
  have h2 : Dv p (Z + Zᵀ) := fun i j =>
    (dvd_add_left ((Int.natCast_dvd_natCast.2 hpn).mul_right _)).1 (h1 p hk i j)
  refine ⟨h2, fun i => ?_⟩
  rcases hc with hc | ⟨h4, h4'⟩
  · have : (p : ℤ) ∣ 2 * Z i i := by rw [two_mul]; exact h2 i i
    refine ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd this).resolve_left fun h => hc ?_
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h)
  · by_cases hp2 : p = 2
    · subst hp2
      have h5 : ((4 : ℕ) : ℤ) ∣ Z i i + Z i i :=
        (dvd_add_left ((Int.natCast_dvd_natCast.2 h4).mul_right _)).1 (h1 4 h4' i i)
      omega
    · have : (p : ℤ) ∣ 2 * Z i i := by rw [two_mul]; exact h2 i i
      refine ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd this).resolve_left fun h => hp2 ?_
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h)

/-- The isometries congruent to `1` modulo `n`. -/
def ki (d q n : ℕ) [NeZero q] (B : Mat d ℤ) : Finset (Gq d q) := kr d q n ∩ iso d q B

theorem nc_ki_le_crude (hk : n * p ∣ q) (hp0 : 0 < p) (B : Mat d ℤ) :
    nc (n * p) (ki d q n B) ≤ p ^ (d * d) := by
  have : NeZero p := ⟨hp0.ne'⟩
  have hn : n ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) ((dvd_mul_right n p).trans hk)
  have := nc_le_of_code (k := n * p) (ki d q n B) (fun y => cm p (quo n y)) univ
    (fun _ _ => mem_univ _) fun y hy z hz e =>
      rd_eq_of_quo hn (mem_kr.1 (mem_inter.1 hy).1) (mem_kr.1 (mem_inter.1 hz).1) e
  rwa [card_univ, ← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod,
    Nat.card_fin] at this

theorem nc_ki_le {B : Mat d ℤ} (hB : Unimod B) (hk : n * p ∣ q) (hp : p.Prime) (hpn : p ∣ n)
    (hc : Ctl q n p) : nc (n * p) (ki d q n B) ≤ p ^ pairs d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hn : n ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) ((dvd_mul_right n p).trans hk)
  have hS : ∀ y ∈ ki d q n B, rd n y = 1 ∧ Skw p (B * quo n y) := fun y hy =>
    ⟨mem_kr.1 (mem_inter.1 hy).1, skw_quo hB.1 hk hp hpn hc (mem_kr.1 (mem_inter.1 hy).1)
      (mem_inter.1 hy).2⟩
  have := nc_le_of_code (k := n * p) (ki d q n B) (fun y => up3 p (B * quo n y)) univ
    (fun _ _ => mem_univ _) fun y hy z hz e => by
      refine rd_eq_of_quo hn (hS y hy).1 (hS z hz).1 ?_
      have := congrArg (cm p B.adjugate * ·) ((hS y hy).2.eq (hS z hz).2 e)
      simpa only [← cm_mul, ← Matrix.mul_assoc, adj_mul hB.2, Matrix.one_mul] using this
  simpa [card_up] using this

end

end DirectPart.D
