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

public import OddDegreeKernel.Sieve.Fibers

/-! Boundedly many factorizations `f = h² k` with prescribed
top coefficients and constant term. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Polynomial Finset

noncomputable section

section Ser

variable {R : Type} [CommRing R]

/-- `1 + ∑ aᵢ z^(i+1)`. -/
def ser {m : ℕ} (a : Fin m → R) : R[X] := 1 + ∑ i : Fin m, monomial (i.1 + 1) (a i)

theorem ser_coeff_zero {m : ℕ} (a : Fin m → R) : (ser a).coeff 0 = 1 := by
  simp [ser, finsetSum_coeff, coeff_monomial]

theorem ser_coeff_succ {m : ℕ} (a : Fin m → R) (i : Fin m) : (ser a).coeff (i.1 + 1) = a i := by
  rw [ser, coeff_add, coeff_one, finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_monomial, Finsupp.single_eq_of_ne (fun h => hj (Fin.ext (by omega)))]
  · simp

theorem ser_deg {m : ℕ} (a : Fin m → R) : (ser a).natDegree ≤ m := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _
    fun i _ => (natDegree_monomial_le _).trans i.2))

theorem ser_coeff_gt {m : ℕ} (a : Fin m → R) {i : ℕ} (h : m < i) : (ser a).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt ((ser_deg a).trans_lt h)

theorem map_ser {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ} (a : Fin m → R) :
    (ser a).map φ = ser fun i => φ (a i) := by
  simp [ser, Polynomial.map_sum]

/-- The monic polynomial with the reversed coefficients. -/
def mon {m : ℕ} (a : Fin m → R) : R[X] := (ser a).reflect m

theorem mon_coeff {m : ℕ} (a : Fin m → R) {i : ℕ} (h : i ≤ m) :
    (mon a).coeff i = (ser a).coeff (m - i) := by
  rw [mon, coeff_reflect, revAt_le h]

theorem mon_deg_le {m : ℕ} (a : Fin m → R) : (mon a).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [mon, coeff_reflect, revAt_eq_self_of_lt hi, ser_coeff_gt a hi]

theorem mon_monic [Nontrivial R] {m : ℕ} (a : Fin m → R) : (mon a).Monic ∧ (mon a).natDegree = m := by
  have h1 : (mon a).coeff m = 1 := by rw [mon_coeff a le_rfl, Nat.sub_self, ser_coeff_zero]
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (mon_deg_le a) (by rw [h1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hd, h1], hd⟩

/-- Coefficients of a monic polynomial, from the top. -/
def top (m : ℕ) (f : R[X]) : Fin m → R := fun i => f.coeff (m - (i.1 + 1))

theorem mon_top {m : ℕ} {f : R[X]} (hf : f.Monic) (hm : f.natDegree = m) : mon (top m f) = f := by
  ext i
  rcases lt_trichotomy i m with h | rfl | h
  · rw [mon_coeff _ h.le]
    have := ser_coeff_succ (top m f) ⟨m - i - 1, by omega⟩
    simp only [Nat.sub_add_cancel (show 1 ≤ m - i by omega)] at this
    rw [this, top]
    congr 1; simp only; omega
  · rw [mon_coeff _ le_rfl, Nat.sub_self, ser_coeff_zero, ← hm, hf.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt ((mon_deg_le _).trans_lt h),
      coeff_eq_zero_of_natDegree_lt (hm ▸ h)]

/-- `H² K`. -/
def sqp {d e : ℕ} (x : Fin d ⊕ Fin e → R) : R[X] := ser (x ∘ Sum.inl) ^ 2 * ser (x ∘ Sum.inr)

theorem sqp_deg {d e : ℕ} (x : Fin d ⊕ Fin e → R) : (sqp x).natDegree ≤ d + d + e :=
  natDegree_mul_le.trans (add_le_add (by
    rw [sq]; exact natDegree_mul_le.trans (add_le_add (ser_deg _) (ser_deg _))) (ser_deg _))

theorem mon_sq {d e : ℕ} (x : Fin d ⊕ Fin e → R) :
    mon (x ∘ Sum.inl) ^ 2 * mon (x ∘ Sum.inr) = (sqp x).reflect (d + d + e) := by
  rw [sqp, sq, sq, reflect_mul _ _ (natDegree_mul_le.trans (add_le_add (ser_deg _) (ser_deg _)))
    (ser_deg _), reflect_mul _ _ (ser_deg _) (ser_deg _)]
  rfl

theorem mon_sq_coeff {d e : ℕ} (x : Fin d ⊕ Fin e → R) {i : ℕ} (h : i ≤ d + d + e) :
    (mon (x ∘ Sum.inl) ^ 2 * mon (x ∘ Sum.inr)).coeff (d + d + e - i) = (sqp x).coeff i := by
  rw [mon_sq, coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self h]

end Ser

open UniqueFactorizationMonoid

/-- The Mason–Stothers step. -/
theorem ser_trivial {d e : ℕ} (hd : 1 ≤ d) (x : Fin d ⊕ Fin e → ℂ)
    (h0 : ∀ i, (1 ≤ i ∧ i + d < d + d + e) ∨ i = d + d + e → (sqp x).coeff i = 0) : x = 0 := by
  classical
  set H := ser (x ∘ Sum.inl) with hH
  set K := ser (x ∘ Sum.inr) with hK
  set F := sqp x with hF
  have hFe : F = H ^ 2 * K := rfl
  have hH0 : H.coeff 0 = 1 := ser_coeff_zero _
  have hK0 : K.coeff 0 = 1 := ser_coeff_zero _
  have hF0 : F.coeff 0 = 1 := by rw [hFe, sq]; simp [mul_coeff_zero, hH0, hK0]
  have hHn : H ≠ 0 := fun h => by simp [h] at hH0
  have hKn : K ≠ 0 := fun h => by simp [h] at hK0
  have hFn : F ≠ 0 := fun h => by simp [h] at hF0
  have hdeg : F.natDegree = 2 * H.natDegree + K.natDegree := by
    rw [hFe, natDegree_mul (pow_ne_zero _ hHn) hKn, natDegree_pow]
  have hHd : H.natDegree ≤ d := ser_deg _
  have hKd : K.natDegree ≤ e := ser_deg _
  have hlt : F.natDegree < d + d + e := by
    refine lt_of_le_of_ne (sqp_deg x) fun h => ?_
    have := leadingCoeff_ne_zero.2 hFn
    rw [leadingCoeff, h, h0 _ (Or.inr rfl)] at this
    exact this rfl
  have hzero : F.natDegree = 0 := by
    by_contra hne
    obtain ⟨Z, hZ⟩ : (X : ℂ[X]) ^ (d + e) ∣ F - 1 := X_pow_dvd_iff.2 fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp [hF0]
      · simp [coeff_one, hi0.ne', h0 i (Or.inl ⟨hi0, by omega⟩)]
    have hc : F - 1 ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h, natDegree_one])
    have hZn : Z ≠ 0 := fun h => hc (by rw [hZ, h, mul_zero])
    have hcd : (F - 1).natDegree = F.natDegree := by
      rw [← C_1, natDegree_sub_C]
    have hZd : d + e + Z.natDegree = F.natDegree := by
      rw [← hcd, hZ, natDegree_mul (pow_ne_zero _ X_ne_zero) hZn, natDegree_X_pow]
    have habc := Polynomial.abc hFn (neg_ne_zero.2 (one_ne_zero (α := ℂ[X]))) (neg_ne_zero.2 hc)
      isCoprime_one_right.neg_right (by ring)
    rcases habc with ⟨hle, -⟩ | ⟨hder, -⟩
    · have hW : H * K * (X * Z) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hHn hKn) (mul_ne_zero X_ne_zero hZn)
      have hrad : radical (F * -1 * -(F - 1)) ∣ H * K * (X * Z) := by
        refine (exists_dvd_pow_iff_radical_dvd ?_).1 ⟨d + e + 2, ?_⟩
        · exact mul_ne_zero (mul_ne_zero hFn (by simp)) (neg_ne_zero.2 hc)
        rw [mul_neg_one, neg_mul_neg, hZ, hFe, mul_pow, mul_pow, mul_pow]
        refine mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_pow_self _ (by omega)))
          (mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_pow_self _ (by omega)))
      have h1 := natDegree_le_of_dvd hrad hW
      have h2 : (H * K * (X * Z)).natDegree ≤ H.natDegree + K.natDegree + (1 + Z.natDegree) :=
        natDegree_mul_le.trans (add_le_add natDegree_mul_le
          (natDegree_mul_le.trans (by rw [natDegree_X])))
      omega
    · exact hne (derivative_eq_zero.1 hder)
  have hz : ∀ {m : ℕ} (a : Fin m → ℂ), (ser a).natDegree = 0 → ∀ i, a i = 0 := fun a ha i => by
    rw [← ser_coeff_succ a i]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  funext v
  rcases v with i | i
  · exact hz _ (show H.natDegree = 0 by omega) i
  · exact hz _ (show K.natDegree = 0 by omega) i

open Fibers

section Graded

variable {σ : Type} [Fintype σ] (w : σ → ℕ)

/-- Each coefficient has weight equal to its index. -/
def Gr (P : (MvPolynomial σ ℤ)[X]) : Prop := ∀ i, Hom w (P.coeff i) i

variable {w}

theorem Gr.mul {P Q : (MvPolynomial σ ℤ)[X]} (hP : Gr w P) (hQ : Gr w Q) : Gr w (P * Q) :=
  fun i => by
    rw [coeff_mul]
    refine hom_sum _ fun j hj => ?_
    have := (hP j.1).mul (hQ j.2)
    rwa [mem_antidiagonal.1 hj] at this

theorem gr_ser {m : ℕ} (v : Fin m → σ) (hv : ∀ i, w (v i) = i.1 + 1) :
    Gr w (ser fun i => MvPolynomial.X (v i)) := fun i => by
  rcases i with _ | i
  · rw [ser_coeff_zero]; exact hom_one _
  by_cases hi : i < m
  · have := ser_coeff_succ (fun i => (MvPolynomial.X (v i) : MvPolynomial σ ℤ)) ⟨i, hi⟩
    rw [this, ← hv ⟨i, hi⟩]; exact hom_X _ _
  · rw [ser_coeff_gt _ (by omega)]; exact hom_zero _ _

end Graded

/-- The weights. -/
def wts {d e : ℕ} : Fin d ⊕ Fin e → ℕ := Sum.elim (fun i => i.1 + 1) fun i => i.1 + 1

/-- The observed indices. -/
def obs (d e : ℕ) : Option (Fin (d + e - 1)) → ℕ
  | none => d + d + e
  | some i => i.1 + 1

/-- Boundedly many factorizations in each fiber. -/
theorem exists_sq_fiber_le {d e : ℕ} (hd : 1 ≤ d) :
    ∃ C q₀ : ℕ, ∀ (k : Type) [Field k], q₀ < ringChar k → ∀ S : Finset (Fin d ⊕ Fin e → k),
      (∀ x ∈ S, ∀ y ∈ S, ∀ i, (1 ≤ i ∧ i + d < d + d + e) ∨ i = d + d + e →
        (sqp x).coeff i = (sqp y).coeff i) → S.card ≤ C := by
  let P : (MvPolynomial (Fin d ⊕ Fin e) ℤ)[X] := sqp MvPolynomial.X
  have hP : Gr wts P := by
    have h1 := gr_ser (w := wts (d := d) (e := e)) Sum.inl fun _ => rfl
    have h2 := gr_ser (w := wts (d := d) (e := e)) Sum.inr fun _ => rfl
    simp only [P, sqp, sq]
    exact (h1.mul h1).mul h2
  have hev : ∀ {k : Type} [CommRing k] (x : Fin d ⊕ Fin e → k) i, ev x (P.coeff i) =
      (sqp x).coeff i := fun x i => by
    rw [← coeff_map]; simp [P, sqp, map_ser, ev, Function.comp_def]
  have hobs : ∀ j i, obs d e j = i → (1 ≤ i ∧ i + d < d + d + e) ∨ i = d + d + e := by
    rintro (_ | j) _ rfl
    · exact Or.inr rfl
    · have := j.2; left; simp only [obs]; omega
  obtain ⟨C, q₀, h⟩ := exists_card_fiber_le (w := wts) (f := fun j => P.coeff (obs d e j))
    (o := obs d e) (fun j => hP _) (fun j => by
      rcases hobs j _ rfl with h | h <;> omega) fun x hx => ser_trivial hd x fun i hi => by
      rw [← hev]
      rcases hi with hi | rfl
      · have := hx (some ⟨i - 1, by omega⟩)
        simpa only [obs, Nat.sub_add_cancel hi.1] using this
      · exact hx none
  exact ⟨C, q₀, fun k _ hk S hS => h k (Or.inr hk) S fun x hx y hy j => by
    rw [hev, hev]; exact hS x hx y hy _ (hobs j _ rfl)⟩

end

end CountPart.Sv
