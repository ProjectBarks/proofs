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

public import SuperApproximation.BoundedAffine.Kernels

/-!
# The action of congruence elements on `V`

At large primes, if `Ad g ≡ 1 + p^j ad x` modulo `p^(j+1)` and `σ g ≡ 1` modulo `p^j`, then
`σ g ≡ 1 + p^j f x` modulo `p^(j+1)`. We raise `g` to the power `p^16` and compare the
logarithms.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared Matrix
open Calculus (Dp deep_iff dp_plog dp_plog_rem)
open Calculus.Ad (tp vp PVec dp_sqm_iff dp_tp_int ds_smul_dp mat_eq_sum extM extM_apply extM_tp
  tp_smul extV extV_apply extV_vp)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### `p`-th powers -/

section Pow
variable {R : Type*} [Ring R]

/-- Expansion of `(1 + X)^n` up to second order. -/
theorem one_add_pow_expand (X : R) (n : ℕ) :
    ∃ Y : R, (1 + X) ^ n = 1 + n • X + n.choose 2 • (X * X) + X * X * X * Y := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Y, hY⟩ := ih
    refine ⟨n.choose 2 • 1 + Y + Y * X, ?_⟩
    rw [pow_succ, hY, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, add_smul,
      one_smul, mul_assoc]
    abel

/-- `(1 + X)^p ≡ 1 + p X` modulo `p^(j+2)` for `X ≡ 0` modulo `p^j`. -/
theorem dv_pow_prime {p j : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hj : 1 ≤ j) {A : R}
    (hA : Dv (p ^ j) (A - 1)) : Dv (p ^ (j + 2)) (A ^ p - 1 - p • (A - 1)) := by
  obtain ⟨Y, hY⟩ := one_add_pow_expand (A - 1) p
  rw [add_sub_cancel] at hY
  obtain ⟨c, hc⟩ := hp.dvd_choose_self two_ne_zero hp2
  have h2 : Dv (p ^ (j + 2)) (p.choose 2 • ((A - 1) * (A - 1))) := by
    rw [hc, mul_smul]
    refine (Dv.smul_smul p ((hA.mul hA).nsmul c)).of_dvd ?_
    rw [← pow_add, ← pow_succ']
    exact pow_dvd_pow p (by omega)
  have h3 : Dv (p ^ (j + 2)) ((A - 1) * (A - 1) * (A - 1) * Y) := by
    refine (((hA.mul hA).mul hA).mul_right Y).of_dvd ?_
    rw [← pow_add, ← pow_add]
    exact pow_dvd_pow p (by omega)
  convert h2.add h3 using 1
  rw [hY]; abel

theorem dv_pow_aux {p j k : ℕ} {A : R} (hA : Dv (p ^ j) (A - 1))
    (ih : Dv (p ^ (j + k + 1)) (A ^ p ^ k - 1 - p ^ k • (A - 1))) :
    Dv (p ^ (j + k)) (A ^ p ^ k - 1) := by
  have h := hA.smul_smul (p ^ k)
  rw [← pow_add, add_comm] at h
  simpa using (ih.of_dvd (pow_dvd_pow p (Nat.le_succ _))).add h

theorem dv_pow_prime_pow {p j : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hj : 1 ≤ j) {A : R}
    (hA : Dv (p ^ j) (A - 1)) (k : ℕ) :
    Dv (p ^ (j + k + 1)) (A ^ p ^ k - 1 - p ^ k • (A - 1)) := by
  induction k with
  | zero => simpa using Dv.zero
  | succ k ih =>
    have hA' := dv_pow_aux hA ih
    have h1 := dv_pow_prime hp hp2 (by omega) hA'
    have h2 := ih.smul_smul p
    rw [← pow_succ'] at h2
    rw [pow_succ p k, pow_mul, show j + (k + 1) + 1 = j + k + 2 by ring]
    rw [show j + k + 1 + 1 = j + k + 2 by ring] at h2
    convert h1.add h2 using 1
    rw [smul_sub p (A ^ p ^ k - 1), _root_.smul_smul, mul_comm p]; abel

end Pow

/-! ### Integral forms of `f` and of a transfer map -/

section Link
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-- `f` on the basis, over `ℤ`. -/
def fZ (i : Fin M.𝔤.D) : ZMat M.n := (exists_zq (M.f_int _ (intV_eb i))).choose

theorem zq_fZ (i : Fin M.𝔤.D) : zq _ (fZ M i) = M.f (eb i) :=
  (exists_zq (M.f_int _ (intV_eb i))).choose_spec

/-- `f` over any commutative ring. -/
def fG {R : Type*} [CommRing R] : (Fin M.𝔤.D → R) →ₗ[R] Matrix (Fin M.n) (Fin M.n) R :=
  Fintype.linearCombination R fun i => (Int.castRingHom R).mapMatrix (fZ M i)

theorem fG_apply {R : Type*} [CommRing R] (x : Fin M.𝔤.D → R) :
    fG M x = ∑ i, x i • (Int.castRingHom R).mapMatrix (fZ M i) := rfl

theorem lin_eq_sum {D n : ℕ} (f : QVec D →ₗ[ℚ] QMat n) (x : QVec D) :
    f x = ∑ i, x i • f (eb i) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [map_sum]

theorem fG_rat (x : QVec M.𝔤.D) : fG M x = M.f x := by
  rw [fG_apply, lin_eq_sum M.f x]
  exact sum_congr rfl fun i _ => by rw [← zq_fZ]

theorem map_fG {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin M.𝔤.D → R) :
    f.mapMatrix (fG M x) = fG M (f ∘ x) := by
  rw [fG_apply, fG_apply, map_sum]
  refine sum_congr rfl fun i _ => Matrix.ext fun a b => ?_
  simp

theorem sqm_fG (x : SVec q₀ M.𝔤.D) : sqm q₀ _ (fG M x) = M.f (sqv x) := by
  rw [map_fG, fG_rat]

theorem dv_fG {m : ℕ} {x : SVec q₀ M.𝔤.D} (h : Dv m x) : Dv m (fG M x) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨fG M y, map_nsmul _ _ _⟩

theorem dv_adG {m : ℕ} {x : SVec q₀ M.𝔤.D} (h : Dv m x) : Dv m (adG M.𝔤 x) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨adG M.𝔤 y, map_nsmul _ _ _⟩

/-- A linear left inverse of `ad`. -/
def adInv (𝔤 : LieModel) : QMat 𝔤.D →ₗ[ℚ] QVec 𝔤.D :=
  (killing 𝔤.ad)⁻¹.mulVecLin ∘ₗ LinearMap.pi fun i =>
    traceLinearMap (Fin 𝔤.D) ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (𝔤.ad (eb i))

theorem adInv_ad (𝔤 : LieModel) (x : QVec 𝔤.D) : adInv 𝔤 (𝔤.ad x) = x := krec_ad 𝔤 x

/-- The transfer of an adjoint operator to `V`. -/
def trF : QMat M.𝔤.D →ₗ[ℚ] QMat M.n := M.f ∘ₗ adInv M.𝔤

theorem trF_ad (x : QVec M.𝔤.D) : trF M (M.𝔤.ad x) = M.f x := by
  rw [trF, LinearMap.comp_apply, adInv_ad]

/-- A common denominator of the transfer map. -/
theorem exists_trZ : ∃ N : ℕ, 0 < N ∧ ∃ Z : Fin M.𝔤.D → Fin M.𝔤.D → ZMat M.n,
    ∀ a b, zq _ (Z a b) = (N : ℚ) • trF M (single a b 1) := by
  obtain ⟨N, hN, h⟩ := exists_common_den fun t : (Fin M.𝔤.D × Fin M.𝔤.D) × (Fin M.n × Fin M.n) =>
    trF M (single t.1.1 t.1.2 1) t.2.1 t.2.2
  choose Z hZ using fun a b => exists_zq (x := (N : ℚ) • trF M (single a b 1))
    fun i j => h ((a, b), (i, j))
  exact ⟨N, hN, Z, hZ⟩

/-- The map with prescribed values on the matrix units. -/
def trG {R : Type*} [CommRing R] {D n : ℕ} (Z : Fin D → Fin D → ZMat n)
    (X : Matrix (Fin D) (Fin D) R) : Matrix (Fin n) (Fin n) R :=
  ∑ a, ∑ b, X a b • (Int.castRingHom R).mapMatrix (Z a b)

theorem map_trG {R S : Type*} [CommRing R] [CommRing S] {D n : ℕ} (f : R →+* S)
    (Z : Fin D → Fin D → ZMat n) (X : Matrix (Fin D) (Fin D) R) :
    f.mapMatrix (trG Z X) = trG Z (f.mapMatrix X) := by
  simp only [trG, map_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => Matrix.ext fun i j => by simp

theorem dv_trG {D n m : ℕ} (Z : Fin D → Fin D → ZMat n) {X : SMat q₀ D} (h : Dv m X) :
    Dv m (trG Z X) :=
  Dv.sum _ _ fun a _ => Dv.sum _ _ fun b _ => by
    obtain ⟨y, hy⟩ := dv_smat_iff.1 h a b
    exact ⟨y • (Int.castRingHom _).mapMatrix (Z a b), by rw [hy, smul_assoc]⟩

theorem trG_sub {R : Type*} [CommRing R] {D n : ℕ} (Z : Fin D → Fin D → ZMat n)
    (X Y : Matrix (Fin D) (Fin D) R) : trG Z (X - Y) = trG Z X - trG Z Y := by
  simp [trG, sub_smul, sum_sub_distrib]

theorem trG_nsmul {R : Type*} [CommRing R] {D n : ℕ} (Z : Fin D → Fin D → ZMat n) (m : ℕ)
    (X : Matrix (Fin D) (Fin D) R) : trG Z (m • X) = m • trG Z X := by
  simp only [trG, smul_sum, Matrix.smul_apply, smul_assoc]

variable {M} {N : ℕ} {Z : Fin M.𝔤.D → Fin M.𝔤.D → ZMat M.n}

theorem trG_rat (hZ : ∀ a b, zq _ (Z a b) = (N : ℚ) • trF M (single a b 1))
    (X : QMat M.𝔤.D) : trG Z X = (N : ℚ) • trF M X := by
  conv_rhs => rw [Calculus.Ad.mat_eq_sum X]
  simp only [trG, map_sum, map_smul, smul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [show (Int.castRingHom ℚ).mapMatrix (Z a b) = _ from hZ a b, smul_comm]

theorem trG_adG (hZ : ∀ a b, zq _ (Z a b) = (N : ℚ) • trF M (single a b 1))
    (x : SVec q₀ M.𝔤.D) : trG Z (adG M.𝔤 x) = N • fG M x := by
  apply sqm_inj
  rw [map_trG, sqm_adG, trG_rat hZ, trF_ad, map_nsmul, sqm_fG, Nat.cast_smul_eq_nsmul]

/-! ### Comparison of logarithms -/

section Padic
variable {p : ℕ} [hp : Fact p.Prime]


theorem dp_trG (Z : Fin M.𝔤.D → Fin M.𝔤.D → ZMat M.n) {i : ℤ} {X : PMat p M.𝔤.D}
    (h : Dp i X) : Dp i (extM (fun Y => tp p (trG Z Y)) X) := by
  rw [extM_apply]
  refine Dp.sum fun a _ => Dp.sum fun b _ => ?_
  have : trG Z (single a b (1 : ℚ)) = zq _ (Z a b) := by
    simp [trG, single_apply, ite_and]
  rw [this]
  simpa using Dp.smul (h a b) (dp_tp_int (p := p) (intM_zq (Z a b)))

theorem trP_tp (Z : Fin M.𝔤.D → Fin M.𝔤.D → ZMat M.n) (X : QMat M.𝔤.D) :
    extM (fun Y => tp p (trG Z Y)) (tp p X) = tp p (trG Z X) := by
  let F : QMat M.𝔤.D →ₗ[ℚ] QMat M.n :=
    { toFun := trG Z
      map_add' := fun X Y => by simp [trG, add_smul, sum_add_distrib]
      map_smul' := fun r X => by simp [trG, smul_sum, mul_smul] }
  exact extM_tp (tp p).toAddMonoidHom tp_smul F X

theorem trP_adq (hZ : ∀ a b, zq _ (Z a b) = (N : ℚ) • trF M (single a b 1))
    (x : PVec p M.𝔤.D) :
    extM (fun Y => tp p (trG Z Y)) (extP p M.𝔤.ad x) = N • extP p M.f x := by
  simp only [extP, map_sum, map_smul, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Calculus.Ad.tp_eq, trP_tp, trG_rat hZ, trF_ad, tp_smul, Rat.cast_natCast,
    Nat.cast_smul_eq_nsmul, smul_comm]; rfl

/-- At depth at least `16` the two logarithms correspond. -/
theorem dv_trG_deep (hZ : ∀ a b, zq _ (Z a b) = (N : ℚ) • trF M (single a b 1))
    (hq : ¬ p ∣ q₀) {a : ℕ} (ha : 16 ≤ a) {g : gen Ω} (hA : Dv (p ^ a) (sA M.toModel g - 1))
    (hS : Dv (p ^ a) (sS M g - 1)) :
    Dv (p ^ (a + 1)) (N • (sS M g - 1) - trG Z (sA M.toModel g - 1)) := by
  have eA : sqm q₀ _ (sA M.toModel g - 1) = M.A g - 1 := by rw [map_sub, map_one]; rfl
  have eS : sqm q₀ _ (sS M g - 1) = M.S g - 1 := by rw [map_sub, map_one]; rfl
  rw [dp_sqm_iff hq, eA, map_sub, map_one] at hA
  rw [dp_sqm_iff hq, eS, map_sub, map_one] at hS
  rw [dp_sqm_iff hq, map_sub, map_nsmul, map_trG, eA, eS, map_sub, map_nsmul, ← trP_tp,
    map_sub, map_sub, map_one, map_one]
  obtain ⟨x, hx, hx'⟩ := M.log_f p hq g (deep_iff.2 (hA.mono (by omega)))
    (deep_iff.2 (hS.mono (by omega)))
  change plog (tp p (M.A g)) = _ at hx
  change plog (tp p (M.S g)) = _ at hx'
  have r1 := dp_trG Z ((dp_plog_rem (by omega) hA).mono (j := (a + 1 : ℕ)) (by omega))
  have r2 := ((dp_plog_rem (by omega) hS).mono (j := (a + 1 : ℕ)) (by omega)).nsmul N
  rw [map_sub, hx, trP_adq hZ, ← hx'] at r1
  rw [smul_sub] at r2
  exact r2.symm.trans r1

end Padic

theorem dv_of_nsmul_coprime {p n : ℕ} (hp : p ∈ moduli q₀) (hN : p.Coprime N) {X : SMat q₀ n}
    (h : Dv p (N • X)) : Dv p X := by
  rw [dv_iff_smod hp] at h ⊢
  rw [map_nsmul] at h
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h i) j
  rw [Matrix.smul_apply, nsmul_eq_mul] at this
  exact ((ZMod.isUnit_iff_coprime N p).2 hN.symm).mul_right_eq_zero.1 this

variable (M)

/-- `σ g ≡ 1 + p^j f x` modulo `p^(j+1)`. -/
def LayF (p j : ℕ) (g : gen Ω) (x : SVec q₀ M.𝔤.D) : Prop :=
  Dv (p ^ j * p) (sS M g - 1 - p ^ j • fG M x)

/-- The action on `V` in the `j`-th layer is given by `f`. -/
def FLink (p : ℕ) : Prop := ∀ j, 1 ≤ j → ∀ g x, g ∈ M.kH (p ^ j) →
  LayS M.toModel (p ^ j) p g x → LayF M p j g x

theorem exists_link : ∃ p₀ : ℕ, ∀ p, p.Prime → ¬ p ∣ q₀ → p₀ < p → FLink M p := by
  obtain ⟨N, hN, Z, hZ⟩ := exists_trZ M
  refine ⟨max N 2, fun p hp hq hlt j hj g x hg hx => ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hlt
  have := Fact.mk hp
  have hm := pow_mem_moduli hp hq j
  have hS := dv_sS M hm hg
  have hA := hx.dv
  -- raise to the power `p^16`
  have up : ∀ {n : ℕ} (A : SMat q₀ n), Dv (p ^ j) (A - 1) →
      Dv (p ^ (j + 16)) (A ^ p ^ 16 - 1) := fun A h =>
    dv_pow_aux h (dv_pow_prime_pow hp h2 hj h 16)
  have hd := dv_trG_deep (p := p) hZ hq (a := j + 16) (by omega) (g := g ^ p ^ 16)
    (by rw [map_pow]; exact up _ hA) (by rw [map_pow]; exact up _ hS)
  rw [map_pow, map_pow] at hd
  have e1 := (dv_pow_prime_pow hp h2 hj hS 16).nsmul N
  have e2 := dv_trG Z (dv_pow_prime_pow hp h2 hj hA 16)
  rw [trG_sub, trG_nsmul] at e2
  rw [smul_sub, smul_comm N] at e1
  have hdown : Dv (p ^ (j + 1)) (N • (sS M g - 1) - trG Z (sA M.toModel g - 1)) := by
    refine dv_of_nsmul_smat (m := p ^ 16) (pow_pos hp.pos _) ?_
    rw [← pow_add, show 16 + (j + 1) = j + 16 + 1 by ring]
    convert (hd.sub e1).add e2 using 1
    rw [smul_sub]; abel
  have h3 := hdown.add (dv_trG Z hx)
  rw [trG_sub Z (_ - 1), trG_nsmul, trG_adG hZ, sub_add_sub_cancel, smul_comm (p ^ j),
    ← smul_sub] at h3
  obtain ⟨Y, hY⟩ : Dv (p ^ j) (sS M g - 1 - p ^ j • fG M x) := hS.sub (Dv.smul _ _)
  rw [LayF, hY]
  rw [hY, smul_comm, pow_succ] at h3
  exact (dv_of_nsmul_coprime (prime_mem_moduli hp hq) (coprime_of_lt hp hN h1)
    (dv_of_nsmul_smat (pow_pos hp.pos _) h3)).smul_smul _

end Link

end

end Expansion
