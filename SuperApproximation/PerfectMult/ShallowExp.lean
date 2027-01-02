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

public import SuperApproximation.Return.NilCalc
public import SuperApproximation.Perfect.Group
public import TauCeti.RingTheory.Nilpotent.Log

@[expose] public section

set_option linter.all false

open SuperApproximation Shared Finset Matrix
open Calculus (Dp br sc dp_sc sc_sc sc_add sc_sub sc_neg sc_nat dp_plog dp_pexp deep_iff sc_sc_neg)
open Calculus.Ad
open ModelSetup
open ModelSetup.PO
open scoped commutatorElement

namespace SumProduct.PT

noncomputable section

/-!
# Logarithms of shallow unipotent elements at large primes

If `g - 1` is nilpotent modulo a large prime `p`, the rescaled logarithm of `g ^ p ^ m` is
integral and its exponential recovers `g` modulo `p ^ n`.
-/

open Polynomial (X aeval)
open Calculus (texp tlog Filt texp_eq tlog_eq map_texp map_tlog rat_smul)
open IsNilpotent (exp log)

/-! ### The order filtration on polynomials -/

/-- The coefficients below `k` vanish. -/
def ordX (k : ℕ) : AddSubgroup (Polynomial ℚ) where
  carrier := {f | ∀ i < k, f.coeff i = 0}
  add_mem' ha hb i hi := by rw [Polynomial.coeff_add, ha i hi, hb i hi, add_zero]
  zero_mem' i _ := Polynomial.coeff_zero i
  neg_mem' ha i hi := by rw [Polynomial.coeff_neg, ha i hi, neg_zero]

theorem mem_ordX {k : ℕ} {f : Polynomial ℚ} : f ∈ ordX k ↔ ∀ i < k, f.coeff i = 0 := Iff.rfl

theorem ordX_anti {k l : ℕ} (h : k ≤ l) : ordX l ≤ ordX k := fun _ hf i hi => hf i (by omega)

/-- The order filtration, stretched by the factor `8`. -/
def xF : Filt (Polynomial ℚ) where
  F j := ordX ((j + 7) / 8).toNat
  anti i j h := ordX_anti (by omega)
  one_mem := fun i hi => absurd hi (by omega)
  mul_mem {i j x y} hx hy := by
    rw [mem_ordX, ← Polynomial.X_pow_dvd_iff] at hx hy ⊢
    exact (pow_dvd_pow _ (show _ ≤ ((i + 7) / 8).toNat + ((j + 7) / 8).toNat by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul hx hy)
  div_mem {i x} n _ hx := ordX_anti (k := ((i - n + 1 + 7) / 8).toNat) (by omega)
    (show _ ∈ ordX ((i + 7) / 8).toNat from fun k hk => by
      rw [Polynomial.coeff_smul, hx k hk, smul_zero])

theorem xF_X : (X : Polynomial ℚ) ∈ xF.F 8 := fun i hi => by
  rw [Polynomial.coeff_X, if_neg (by omega)]

theorem xF_all (f : Polynomial ℚ) : f ∈ xF.F 0 := fun i hi => absurd hi (by omega)

theorem ordX_of_xF {J : ℕ} {f : Polynomial ℚ} (h : f ∈ xF.F ((8 * J : ℕ) : ℤ)) : f ∈ ordX J :=
  ordX_anti (l := (((((8 * J : ℕ) : ℤ)) + 7) / 8).toNat) (by omega) h

/-- The formal logarithm. -/
def fL (K : ℕ) : Polynomial ℚ := tlog K (1 + X)

theorem xF_g : (1 + X : Polynomial ℚ) - 1 ∈ xF.F 8 := by rw [add_sub_cancel_left]; exact xF_X

theorem xF_pow {K : ℕ} (hK : 2 ≤ K) (N : ℕ) :
    (1 + X : Polynomial ℚ) ^ N - texp K (N • fL K) ∈ xF.F K := by
  have h1 : (1 + X : Polynomial ℚ) - texp K (fL K) ∈ xF.F K :=
    Filt.symm_mem (Filt.texp_tlog hK (by omega) xF_g)
  have h2 : ∀ N : ℕ, (1 + X : Polynomial ℚ) ^ N - texp K (fL K) ^ N ∈ xF.F K := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have e : (1 + X : Polynomial ℚ) ^ (N + 1) - texp K (fL K) ^ (N + 1) =
          ((1 + X) ^ N - texp K (fL K) ^ N) * (1 + X) +
            texp K (fL K) ^ N * ((1 + X) - texp K (fL K)) := by ring
      rw [e]
      exact add_mem (xF.mul' ih (xF_all _) (by omega)) (xF.mul' (xF_all _) h1 (by omega))
  exact Filt.trans_mem (h2 N) (Filt.texp_nsmul hK (by omega) (Filt.tlog_mem (by omega) xF_g) N)

/-! ### Nilpotent matrices -/

theorem nilp_pow {F : Type} [Field F] {d : ℕ} {x : Matrix (Fin d) (Fin d) F}
    (h : IsNilpotent x) : x ^ d = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have h2 : x.charpoly = Polynomial.X ^ Fintype.card (Fin d) := sub_eq_zero.mp h.eq_zero
  have h3 := Matrix.aeval_self_charpoly x
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3

/-! ### Integral polynomials -/

section Int
variable {p d : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- Polynomials with `p`-integral coefficients. -/
def ip : Subring (Polynomial ℚ) where
  carrier := {f | ∀ i, Ds 0 (f.coeff i : ℚ_[p])}
  mul_mem' {a b} ha hb i := by
    rw [Polynomial.coeff_mul, Rat.cast_sum]
    exact Ds.sum fun t _ => by rw [Rat.cast_mul]; exact ((ha t.1).mul (hb t.2)).mono (by omega)
  one_mem' i := by
    rw [Polynomial.coeff_one]; split_ifs
    exacts [by rw [Rat.cast_one]; exact Ds.one, by rw [Rat.cast_zero]; exact Ds.zero 0]
  add_mem' ha hb i := by rw [Polynomial.coeff_add, Rat.cast_add]; exact (ha i).add (hb i)
  zero_mem' i := by rw [Polynomial.coeff_zero, Rat.cast_zero]; exact Ds.zero 0
  neg_mem' ha i := by rw [Polynomial.coeff_neg, Rat.cast_neg]; exact (ha i).neg

theorem ip_X : (X : Polynomial ℚ) ∈ ip p := fun i => by
  rw [Polynomial.coeff_X]; split_ifs
  exacts [by rw [Rat.cast_one]; exact Ds.one, by rw [Rat.cast_zero]; exact Ds.zero 0]

theorem ip_smul {c : ℚ} (hc : Ds 0 (c : ℚ_[p])) {f : Polynomial ℚ} (hf : f ∈ ip p) :
    c • f ∈ ip p := fun i => by
  rw [Polynomial.coeff_smul, smul_eq_mul, Rat.cast_mul]; exact (hc.mul (hf i)).mono (by omega)

theorem ds_inv_fact {K i : ℕ} (hK : K < p) (hi : i ≤ K) :
    Ds 0 ((((i.factorial : ℚ)⁻¹ : ℚ)) : ℚ_[p]) := by
  rw [Rat.cast_inv, Rat.cast_natCast]
  exact ds_inv_coprime (hp.out.coprime_iff_not_dvd.2 fun h =>
    absurd (hp.out.dvd_factorial.1 h) (by omega)).symm

theorem ds_lterm {K i : ℕ} (hK : K < p) (hi : i < K) :
    Ds 0 ((((-1 : ℚ) ^ (i + 1 + 1) / (i + 1 : ℕ)) : ℚ) : ℚ_[p]) := by
  have h1 : Ds 0 ((((-1 : ℤ) ^ (i + 1 + 1) : ℤ)) : ℚ_[p]) := Ds.int _
  have h2 : Ds 0 ((i + 1 : ℕ) : ℚ_[p])⁻¹ := ds_inv_coprime (hp.out.coprime_iff_not_dvd.2
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have := (h1.mul h2).mono (j := 0) (by omega)
  push_cast at this ⊢
  rwa [div_eq_mul_inv]

theorem ip_texp {K : ℕ} (hK : K < p) {f : Polynomial ℚ} (hf : f ∈ ip p) : texp K f ∈ ip p := by
  rw [texp_eq]
  exact add_mem (one_mem _) (sum_mem fun i hi =>
    ip_smul (ds_inv_fact hK (mem_range.1 hi)) (pow_mem hf _))

theorem ip_tlog {K : ℕ} (hK : K < p) {f : Polynomial ℚ} (hf : f ∈ ip p) : tlog K f ∈ ip p := by
  rw [tlog_eq]
  exact sum_mem fun i hi => ip_smul (ds_lterm hK (mem_range.1 hi))
    (pow_mem (sub_mem hf (one_mem _)) _)

/-! ### Congruences of matrices -/

variable {i j : ℤ} {x y z w : PMat p d}

theorem dp_qsmul {c : ℚ} (hc : Ds 0 (c : ℚ_[p])) (hx : Dp i x) : Dp i (c • x) := by
  rw [rat_smul]; exact (ds_smul_dp hc hx).mono (by omega)

theorem dp_pow0 (hx : Dp 0 x) (k : ℕ) : Dp 0 (x ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Dp.one
  | succ k ih => rw [pow_succ]; exact ih.mul' hx (by omega)

theorem cg_mul (ha : Dp i (x - y)) (hb : Dp i (z - w)) (hy : Dp 0 y) (hz : Dp 0 z) :
    Dp i (x * z - y * w) := by
  have e : x * z - y * w = (x - y) * z + y * (z - w) := by noncomm_ring
  rw [e]; exact (ha.mul' hz (by omega)).add (hy.mul' hb (by omega))

theorem cg_pow (hx : Dp 0 x) (hy : Dp 0 y) (h : Dp i (x - y)) (k : ℕ) :
    Dp i (x ^ k - y ^ k) := by
  induction k with
  | zero => simpa using Dp.zero i
  | succ k ih => rw [pow_succ, pow_succ]; exact cg_mul ih h (dp_pow0 hy k) hx

theorem cg_inv (h : Dp i (x - y)) (hz : Dp 0 z) (hw : Dp 0 w) (h1 : z * x = 1) (h2 : y * w = 1) :
    Dp i (z - w) := by
  have e : z - w = z * (y - x) * w := by
    rw [mul_sub, sub_mul, h1, one_mul, mul_assoc, h2, mul_one]
  rw [e]; exact (hz.mul' (k := i) h.symm (by omega)).mul' hw (by omega)

theorem dp_texp {K : ℕ} (hK : K < p) (hx : Dp i x) (hi : 0 ≤ i) : Dp i (texp K x - 1) := by
  rw [texp_eq, add_sub_cancel_left]
  exact Dp.sum fun k hk => dp_qsmul (ds_inv_fact hK (mem_range.1 hk)) (by
    rw [pow_succ]; exact (dp_pow0 (hx.mono hi) k).mul' hx (by omega))

theorem dp_tlog' {K : ℕ} (hK : K < p) (hx : Dp i (x - 1)) (hi : 0 ≤ i) : Dp i (tlog K x) := by
  rw [tlog_eq]
  exact Dp.sum fun k hk => dp_qsmul (ds_lterm hK (mem_range.1 hk)) (by
    rw [pow_succ]; exact (dp_pow0 (hx.mono hi) k).mul' hx (by omega))

theorem cg_texp {K : ℕ} (hK : K < p) (hx : Dp 0 x) (hy : Dp 0 y) (h : Dp i (x - y)) :
    Dp i (texp K x - texp K y) := by
  rw [texp_eq, texp_eq, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact Dp.sum fun k hk => by
    rw [← smul_sub]; exact dp_qsmul (ds_inv_fact hK (mem_range.1 hk)) (cg_pow hx hy h _)

theorem cg_tlog {K : ℕ} (hK : K < p) (hx : Dp 0 x) (hy : Dp 0 y) (h : Dp i (x - y)) :
    Dp i (tlog K x - tlog K y) := by
  rw [tlog_eq, tlog_eq, ← sum_sub_distrib]
  exact Dp.sum fun k hk => by
    rw [← smul_sub]
    exact dp_qsmul (ds_lterm hK (mem_range.1 hk)) (cg_pow (hx.sub Dp.one) (hy.sub Dp.one)
      (by rwa [sub_sub_sub_cancel_right]) _)

/-! ### Exact exponentials -/

theorem texp_nil {K : ℕ} (hK : d ≤ K) (h : IsNilpotent x) : texp K x = exp x :=
  ProductTheory.Ret.texp_eq_exp (pow_eq_zero_of_le (by omega) (nilp_pow h))

theorem tlog_nil {K : ℕ} (hK : d ≤ K) (h : IsNilpotent (x - 1)) : tlog K x = log x :=
  ProductTheory.Ret.tlog_eq_log (pow_eq_zero_of_le (by omega) (nilp_pow h))

theorem dp_exp (hd : d < p) (hn : IsNilpotent x) (hx : Dp i x) (hi : 0 ≤ i) :
    Dp i (exp x - 1) := by rw [← texp_nil le_rfl hn]; exact dp_texp hd hx hi

theorem dp_exp0 (hd : d < p) (hn : IsNilpotent x) (hx : Dp 0 x) : Dp 0 (exp x) :=
  (dp_exp hd hn hx le_rfl).of_sub Dp.one

theorem cg_exp (hd : d < p) (hn : IsNilpotent x) (hn' : IsNilpotent y) (hx : Dp 0 x)
    (hy : Dp 0 y) (h : Dp i (x - y)) : Dp i (exp x - exp y) := by
  rw [← texp_nil le_rfl hn, ← texp_nil le_rfl hn']; exact cg_texp hd hx hy h

theorem dp_log (hd : d < p) (hn : IsNilpotent (x - 1)) (hx : Dp i (x - 1)) (hi : 0 ≤ i) :
    Dp i (log x) := by rw [← tlog_nil le_rfl hn]; exact dp_tlog' hd hx hi

theorem cg_log (hd : d < p) (hn : IsNilpotent (x - 1)) (hn' : IsNilpotent (y - 1))
    (hx : Dp 0 x) (hy : Dp 0 y) (h : Dp i (x - y)) : Dp i (log x - log y) := by
  rw [← tlog_nil le_rfl hn, ← tlog_nil le_rfl hn']; exact cg_tlog hd hx hy h

/-! ### Evaluation -/

theorem dp_pow_mul {r : ℕ} (h : Dp 1 (x ^ r)) (t : ℕ) : Dp t (x ^ (r * t)) := by
  induction t with
  | zero => rw [mul_zero, pow_zero]; exact Dp.one
  | succ t ih => rw [mul_add, mul_one, pow_add]; exact (ih.mul h).mono (by omega)

theorem dp_aeval_ord {f : Polynomial ℚ} {r t : ℕ} (hf : f ∈ ip p) (ho : f ∈ ordX (r * t))
    (hx : Dp 0 x) (h : Dp 1 (x ^ r)) : Dp t (aeval x f) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Dp.sum fun k _ => ?_
  rcases lt_or_ge k (r * t) with hk | hk
  · rw [ho k hk, zero_smul]; exact Dp.zero _
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact dp_qsmul (hf _) (by rw [pow_add]; exact (dp_pow_mul h t).mul' (dp_pow0 hx l) (by omega))

/-! ### Shallow logarithms -/

/-- The truncation length. -/
@[irreducible] def trK (d T : ℕ) : ℕ := 8 * ((d + 1) * (T + 1))

theorem trK_ge (d T : ℕ) : T + 1 ≤ trK d T ∧ d + 1 ≤ trK d T := by
  have h1 : T + 1 ≤ (d + 1) * (T + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : d + 1 ≤ (d + 1) * (T + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold trK; omega

/-- The rescaled logarithm of `g ^ p ^ m`. -/
def lam (m : ℕ) (g : PMat p d) : PMat p d := sc (-(m : ℕ)) (plog (g ^ p ^ m))

theorem sc_lam (m : ℕ) (g : PMat p d) : sc m (lam m g) = plog (g ^ p ^ m) := sc_sc_neg _ _

theorem aeval_texp (K : ℕ) (f : Polynomial ℚ) : aeval x (texp K f) = texp K (aeval x f) :=
  map_texp (aeval x).toRingHom K f

theorem aeval_tlog (K : ℕ) (f : Polynomial ℚ) : aeval x (tlog K f) = tlog K (aeval x f) :=
  map_tlog (aeval x).toRingHom K f

/-- The formal identity evaluated at `x`. -/
theorem dp_pow_sub_texp {T : ℕ} (hK : trK d T < p) (hg : Dp 0 x)
    (hu : Dp 1 ((x - 1) ^ (d + 1))) (N : ℕ) :
    Dp T (x ^ N - texp (trK d T) (N • tlog (trK d T) x)) := by
  have eg : aeval (x - 1) (1 + X : Polynomial ℚ) = x := by simp
  have eL : aeval (x - 1) (fL (trK d T)) = tlog (trK d T) x := by rw [fL, aeval_tlog, eg]
  have ig : (1 + X : Polynomial ℚ) ∈ ip p := add_mem (one_mem _) ip_X
  have ho : (1 + X : Polynomial ℚ) ^ N - texp (trK d T) (N • fL (trK d T)) ∈
      ordX ((d + 1) * (T + 1)) := by
    unfold trK; exact ordX_of_xF (xF_pow (by have := trK_ge d T; unfold trK at this; omega) N)
  have hi : (1 + X : Polynomial ℚ) ^ N - texp (trK d T) (N • fL (trK d T)) ∈ ip p :=
    sub_mem (pow_mem ig N) (ip_texp hK (nsmul_mem (ip_tlog hK ig) N))
  have := dp_aeval_ord hi ho (hg.sub Dp.one) hu
  rw [map_sub, map_pow, eg, aeval_texp, map_nsmul, eL] at this
  exact this.mono (by omega)

theorem dp_plog_sub_of_texp {K : ℕ} (hg : Dp 2 (z - 1)) (hy : Dp 2 y) (hK : j ≤ K)
    (h : Dp j (z - texp K y)) : Dp j (plog z - y) := by
  have k2 : Dp j (z - pexp y) := h.trans ((Calculus.pexp_sub_texp hy K).mono hK).symm
  rw [← Calculus.pexp_plog hg] at k2
  exact Calculus.dp_of_pexp_sub (dp_plog le_rfl hg) hy k2

theorem lam_aux {n m K : ℕ} (hm : 2 ≤ m) (hK : K < p) (hT : n + m ≤ K) (hd : d ≤ K)
    (hy : Dp 0 y) (k0 : Dp (n + m : ℕ) (x - texp K y))
    (k1 : Dp (n + m : ℕ) (z - texp K (sc m y))) :
    Dp m (z - 1) ∧ Dp 0 (sc (-(m : ℕ)) (plog z)) ∧
      ∀ w, IsNilpotent w → Dp n (sc (-(m : ℕ)) (plog z) - w) → Dp 0 w ∧ Dp n (x - exp w) := by
  have hs : Dp m (sc m y) := dp_sc_of hy (by omega)
  have hs2 : Dp 2 (sc m y) := hs.mono (by omega)
  have hdeep : Dp m (z - 1) := (k1.mono (j := m) (by omega)).trans (dp_texp hK hs (by omega))
  have hd2 : Dp 2 (z - 1) := hdeep.mono (by omega)
  have k2 := dp_plog_sub_of_texp hd2 hs2 (by omega) k1
  have k3 : Dp n (sc (-(m : ℕ)) (plog z) - y) := by
    rw [← Calculus.sc_neg_sc m y, ← sc_sub]
    exact dp_unsc k2 (by omega)
  have hl : Dp 0 (sc (-(m : ℕ)) (plog z)) := (k3.mono (j := 0) (by omega)).of_sub hy
  refine ⟨hdeep, hl, fun w hn e => ?_⟩
  have e' := k3.symm.trans e
  have hw : Dp 0 w := (e'.symm.mono (j := 0) (by omega)).of_sub hy
  refine ⟨hw, ?_⟩
  rw [← texp_nil (x := w) hd hn]
  exact (k0.mono (j := n) (by omega)).trans (cg_texp hK hy hw e')

/-- The main estimate for shallow logarithms. -/
theorem lam_spec {n m : ℕ} (hm : 2 ≤ m) (hK : trK d (n + m) < p) (hg : Dp 0 x)
    (hu : Dp 1 ((x - 1) ^ (d + 1))) :
    Dp m (x ^ p ^ m - 1) ∧ Dp 0 (lam m x) ∧
      ∀ y, IsNilpotent y → Dp n (lam m x - y) → Dp 0 y ∧ Dp n (x - exp y) := by
  have k1 := dp_pow_sub_texp hK hg hu (p ^ m)
  have k0 := dp_pow_sub_texp hK hg hu 1
  rw [← sc_nat] at k1
  rw [pow_one, one_smul] at k0
  have hKT := trK_ge d (n + m)
  exact lam_aux hm hK (by omega) (by omega) (dp_tlog' hK (hg.sub Dp.one) le_rfl) k0 k1

end Int

/-! ### Elements of `p`-power order -/

/-- An element of `p`-power order modulo `p` is unipotent modulo `p`. -/
theorem dp_pow_of_order {q₀ d p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G]
    (ρ : G →* GL (Fin d) ℚ) (h : ∀ g, InGL q₀ (ρ g)) (hq : ¬ p ∣ q₀) {g : G} {k : ℕ}
    (hg : g ^ p ^ k ∈ kfam ρ h p) : Dp 1 ((pRep ρ p g - 1) ^ (d + 1)) := by
  have hm := Expansion.prime_mem_moduli hp.out hq
  have h1 := (dv_sub_one_iff _ hm _).1 ((redFam_kfam ρ h p hm _).1 hg)
  change Expansion.smod hm.2 (sRep ρ h (g ^ p ^ k)) = 1 at h1
  rw [map_pow, map_pow] at h1
  set a := Expansion.smod hm.2 (sRep ρ h g)
  obtain ⟨r, hr⟩ := (Commute.one_right (a - 1)).exists_add_pow_prime_pow_eq hp.out k
  have hz : (p : Expansion.RMat p d) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (Expansion.RMat p d)), ZMod.natCast_self, map_zero]
  rw [sub_add_cancel, h1, hz, one_pow] at hr
  simp only [zero_mul, add_zero] at hr
  have hr' : (a - 1) ^ p ^ k = 0 := by
    have := hr.symm; rwa [add_eq_right] at this
  have h2 : Expansion.Dv (p ^ 1) ((sRep ρ h g - 1) ^ (d + 1)) := by
    rw [pow_one, Expansion.dv_iff_smod hm, map_pow, map_sub, map_one, pow_succ, nilp_pow ⟨_, hr'⟩,
      zero_mul]
  have h3 := (dp_sqm_iff hq _ 1).1 h2
  rw [map_pow, map_sub, map_one, map_pow, map_sub, map_one] at h3
  exact h3

end

end SumProduct.PT
