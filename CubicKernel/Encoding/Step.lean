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

public import CubicKernel.Base
public import CubicKernel.Encoding.Glob

@[expose] public section

/-! # One lifting step for SL3 and for the isometries -/

set_option linter.all false

namespace CubicKernel.Arith.En

open Matrix Finset CubicKernel.Core CubicKernel.Core.BB CubicKernel.Forms

attribute [local instance] Classical.propDecidable

noncomputable section

variable {q n p : ℕ} [NeZero q]

/-- The elements congruent to `1` modulo `n`. -/
def kr (q n : ℕ) [NeZero q] : Finset (Gq q) := univ.filter fun y => rd n y = 1

theorem mem_kr {y : Gq q} : y ∈ kr q n ↔ rd n y = 1 := by simp [kr]

/-- The isometries of `B`. -/
def iso (q : ℕ) [NeZero q] (B : M3 ℤ) : Finset (Gq q) :=
  univ.filter fun y => pb (mt y) (cm q B) = cm q B

theorem mem_iso {B : M3 ℤ} {y : Gq q} : y ∈ iso q B ↔ pb (mt y) (cm q B) = cm q B := by simp [iso]

theorem mul_inv_mem_iso {B : M3 ℤ} {x y : Gq q}
    (e : pb (mt x) (cm q B) = pb (mt y) (cm q B)) : y * x⁻¹ ∈ iso q B := by
  rw [mem_iso, mt_mul, ← pb_pb, ← e, pb_pb, ← mt_mul, mul_inv_cancel, mt_one, pb_one]

/-! ### Many elements in the kernel -/

/-- A traceless matrix. -/
def tl (c : Fin 8 → ℤ) : M3 ℤ := !![c 0, c 1, c 2; c 3, c 4, c 5; c 6, c 7, -c 0 - c 4]

def rd8 {R : Type} (X : M3 R) : Fin 8 → R := ![X 0 0, X 0 1, X 0 2, X 1 0, X 1 1, X 1 2, X 2 0, X 2 1]

theorem rd8_tl (c : Fin 8 → ℤ) : rd8 (tl c) = c := by ext i; fin_cases i <;> rfl

theorem det_tl (n : ℤ) (c : Fin 8 → ℤ) : n ^ 2 ∣ (1 + n • tl c).det - 1 := by
  rw [det_fin_three]
  simp [tl]
  generalize c 0 = a, c 1 = b, c 2 = d, c 3 = e, c 4 = f, c 5 = g, c 6 = h, c 7 = i
  exact ⟨a * f - (a + f) * (a + f) - g * i - b * e - d * h +
    n * (a * (-f * (a + f) - g * i) - b * (-e * (a + f) - g * h) + d * (e * i - f * h)), by ring⟩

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

theorem exists_lift (hf : Full q n) (hk : n * p ∣ q) (hp : p ∣ n) (c : Fin 8 → ℤ) :
    ∃ y : Gq q, rd (n * p) y = cm (n * p) (1 + (n : ℤ) • tl c) := by
  obtain ⟨t, ht⟩ := det_tl n (c)
  replace ht : (1 + (n : ℤ) • tl c).det = 1 + n ^ 2 * t := by linear_combination ht
  obtain ⟨e, he⟩ := exists_inv hf (n * t)
  set X := (1 + (n : ℤ) • tl c)
  let D : M3 ℤ := diagonal ![e, 1, 1]
  have hD : (cm q (D * X)).det = 1 := by
    rw [cm, det_mmap, det_mul, det_diagonal, ht]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (e * (1 + n * (n * t))) q).2 he
    simpa [D, Fin.prod_univ_three, show (n : ℤ) ^ 2 * t = n * (n * t) by ring] using this.symm
  refine ⟨⟨cm q (D * X), hD⟩, (rd_eq hk (X := D * X) rfl).trans ?_⟩
  have hnp : ((n * p : ℕ) : ℤ) ∣ (n : ℤ) * (n * t) := by
    push_cast; exact mul_dvd_mul_left _ ((Int.natCast_dvd_natCast.2 hp).mul_right t)
  have he1 : (e : ZMod (n * p)) = 1 := by
    have h1 : ((n * p : ℕ) : ℤ) ∣ e - 1 := by
      have := dvd_sub ((Int.natCast_dvd_natCast.2 hk).trans he) (hnp.mul_left e)
      convert this using 1; ring
    simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub 1 e _).2 h1).symm
  have : cm (n * p) D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, he1]
  rw [cm_mul, this, one_mul]

theorem le_nc_kr (hf : Full q n) (hk : n * p ∣ q) (hp : p ∣ n) (hp0 : 0 < p) :
    p ^ 8 ≤ nc (n * p) (kr q n) := by
  have hn : n ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) ((dvd_mul_right n p).trans hk)
  choose y hy using fun c : Fin 8 → Fin p => exists_lift hf hk hp fun i => (c i : ℕ)
  have : (univ : Finset (Fin 8 → Fin p)).card ≤ nc (n * p) (kr q n) := by
    refine card_le_card_of_injOn (fun c => rd (n * p) (y c)) (fun c _ => ?_) fun c _ d _ e => ?_
    · refine mem_image_of_mem _ (mem_kr.2 ?_)
      have := cm_congr (dvd_mul_right n p) (hy c)
      rw [cm_add, cm_one, cm_smul_self, add_zero] at this; exact this
    · simp only [hy, cm_add, add_right_inj, cm_smul_inj hn] at e
      ext i
      rw [cm_eq_iff] at e
      have h9 : (p : ℤ) ∣ rd8 (tl (fun i => ((c i : ℕ) : ℤ)) - tl fun i => ((d i : ℕ) : ℤ)) i := by
        fin_cases i <;> exact e _ _
      have h8 : ∀ a b : Fin 8 → ℤ, rd8 (tl a - tl b) i = a i - b i := fun a b => by
        fin_cases i <;> rfl
      rw [h8] at h9
      exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 (Int.modEq_iff_dvd.2 h9).symm)
        (c i).2 (d i).2
  simpa using this

/-! ### Few isometries in the kernel -/

/-- The quotient `(y - 1)/n`. -/
def quo (n : ℕ) (y : Gq q) : M3 ℤ := (lf (mt y) - 1).map (· / n)

theorem eq_quo {y : Gq q} (hy : rd n y = 1) : lf (mt y) = 1 + (n : ℤ) • quo n y := by
  rw [← cm_one] at hy
  have h : (n : ℤ) • quo n y = lf (mt y) - 1 := by
    ext i j; exact Int.mul_ediv_cancel' (cm_eq_iff.1 hy i j)
  rw [h]; abel

theorem rd_eq_of_quo (hn : n ≠ 0) {y z : Gq q} (hy : rd n y = 1) (hz : rd n z = 1)
    (e : cm p (quo n y) = cm p (quo n z)) : rd (n * p) y = rd (n * p) z := by
  unfold rd; rw [eq_quo hy, eq_quo hz, cm_add, cm_add, (cm_smul_inj hn).2 e]

/-- Skew-symmetric modulo `p`, with vanishing diagonal. -/
def Skw (p : ℕ) (Z : M3 ℤ) : Prop := Dv p (Z + Zᵀ) ∧ ∀ i, (p : ℤ) ∣ Z i i

def up3 (p : ℕ) (Z : M3 ℤ) : Vec3 (ZMod p) := ![Z 0 1, Z 0 2, Z 1 2]

theorem Skw.eq {Z Z' : M3 ℤ} (h : Skw p Z) (h' : Skw p Z') (e : up3 p Z = up3 p Z') :
    cm p Z = cm p Z' := by
  have key : ∀ Z, Skw p Z → cm p Z = (!![0, Z 0 1, Z 0 2; -Z 0 1, 0, Z 1 2; -Z 0 2, -Z 1 2, 0] : M3 (ZMod p)) := by
    intro Z ⟨h1, h2⟩
    have a : ∀ i j, ((Z j i : ℤ) : ZMod p) = -Z i j := fun i j => by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h1 i j)
      simp at this; linear_combination this
    have b : ∀ i, ((Z i i : ℤ) : ZMod p) = 0 := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h2 i)
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, a 0 1, a 0 2, a 1 2]
  have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
  simp [up3] at e0 e1 e2
  rw [key Z h, key Z' h', e0, e1, e2]

theorem pb_expand (n : ℤ) (Y : M3 ℤ) {B : M3 ℤ} (hB : Bᵀ = B) :
    pb (1 + n • Y) B - B = n • (B * Y + (B * Y)ᵀ + n • pb Y B) := by
  simp only [pb, transpose_add, transpose_one, transpose_smul, transpose_mul, hB, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_smul, Matrix.mul_assoc]
  abel

/-- The steps in which the diagonal is controlled. -/
def Ctl (q n p : ℕ) : Prop := p ≠ 2 ∨ (4 ∣ n ∧ n * 4 ∣ q)

theorem skw_quo {B : M3 ℤ} (hB : Bᵀ = B) (hk : n * p ∣ q) (hp : p.Prime) (hpn : p ∣ n)
    (hc : Ctl q n p) {y : Gq q} (hy : rd n y = 1) (hi : y ∈ iso q B) :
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
def ki (q n : ℕ) [NeZero q] (B : M3 ℤ) : Finset (Gq q) := kr q n ∩ iso q B

theorem nc_ki_le_crude (hk : n * p ∣ q) (hp0 : 0 < p) (B : M3 ℤ) :
    nc (n * p) (ki q n B) ≤ p ^ 9 := by
  have : NeZero p := ⟨hp0.ne'⟩
  have hn : n ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) ((dvd_mul_right n p).trans hk)
  have := nc_le_of_code (k := n * p) (ki q n B) (fun y => cm p (quo n y)) univ
    (fun _ _ => mem_univ _) fun y hy z hz e =>
      rd_eq_of_quo hn (mem_kr.1 (mem_inter.1 hy).1) (mem_kr.1 (mem_inter.1 hz).1) e
  rwa [card_univ, ← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod,
    show Nat.card (Fin 3) * Nat.card (Fin 3) = 9 by simp] at this

theorem nc_ki_le {B : M3 ℤ} (hB : Unimod B) (hk : n * p ∣ q) (hp : p.Prime) (hpn : p ∣ n)
    (hc : Ctl q n p) : nc (n * p) (ki q n B) ≤ p ^ 3 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hn : n ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) ((dvd_mul_right n p).trans hk)
  have hS : ∀ y ∈ ki q n B, rd n y = 1 ∧ Skw p (B * quo n y) := fun y hy =>
    ⟨mem_kr.1 (mem_inter.1 hy).1, skw_quo hB.1 hk hp hpn hc (mem_kr.1 (mem_inter.1 hy).1)
      (mem_inter.1 hy).2⟩
  have := nc_le_of_code (k := n * p) (ki q n B) (fun y => up3 p (B * quo n y)) univ
    (fun _ _ => mem_univ _) fun y hy z hz e => by
      refine rd_eq_of_quo hn (hS y hy).1 (hS z hz).1 ?_
      have := congrArg (cm p B.adjugate * ·) ((hS y hy).2.eq (hS z hz).2 e)
      simpa only [← cm_mul, ← Matrix.mul_assoc, adj_mul hB.2, Matrix.one_mul] using this
  simpa using this

end

end CubicKernel.Arith.En
