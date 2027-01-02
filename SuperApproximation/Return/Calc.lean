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
public import SuperApproximation.PerfectMult.Local

/-!
# Local calculus for the return trip

`p`-th powers of matrices and of affine transformations, the vector part of the logarithm
of an affine transformation, and the exponential of a nilpotent matrix over `ℚ_p`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret.Loc

open Finset Matrix SuperApproximation
open Shared (QMat QVec PMat pexp plog AffModel affMat dv_mv dv_symm dv_trans dv_of_sub
  dv_nsmul dv_pw dv_pw' dp_pw' unpw pw_unpw dv_unpw)
open Shared.AffModel (KH_iff KA_iff dv_vP vP_mul vP_one dp_sP)
open Calculus (Dp sc dp_sc sc_nat)
open Calculus.Ad (PVec tp vp Ds Dv ds_pow ds_smul_dp dv_pow_iff)

noncomputable section

/-! ### Nilpotent matrices over a field -/

theorem pow_dim {D : ℕ} {F : Type} [Field F] {x : Matrix (Fin D) (Fin D) F}
    (hx : IsNilpotent x) : x ^ D = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hx
  have h2 : x.charpoly = Polynomial.X ^ Fintype.card (Fin D) := sub_eq_zero.mp h.eq_zero
  have h3 := Matrix.aeval_self_charpoly x
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3

theorem one_add_pow_char {D p : ℕ} [Fact p.Prime] (x : Matrix (Fin D) (Fin D) (ZMod p))
    (k : ℕ) : (1 + x) ^ p ^ k = 1 + x ^ p ^ k := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact Subsingleton.elim _ _
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  rw [add_pow_expChar_pow_of_commute p k (Commute.one_left x), one_pow]

section Mod
variable {q₀ D p : ℕ} [hp : Fact p.Prime] {a : Expansion.SMat q₀ D}

/-- An element of `p`-power order modulo `p` is unipotent modulo `p`. -/
theorem unip_of_pow (hq : ¬ p ∣ q₀) {k : ℕ} (h : Expansion.Dv p (a ^ p ^ k - 1)) :
    Expansion.Dv p ((a - 1) ^ D) := by
  have hm := Expansion.prime_mem_moduli hp.out hq
  rw [Expansion.dv_iff_smod hm] at h ⊢
  rw [map_sub, map_pow, map_one, sub_eq_zero] at h
  rw [map_pow, map_sub, map_one]
  have := one_add_pow_char (Expansion.smod hm.2 a - 1) k
  rw [add_sub_cancel, h, left_eq_add] at this
  exact pow_dim ⟨_, this⟩

theorem pow_of_unip (hq : ¬ p ∣ q₀) (hD : D ≤ p) (h : Expansion.Dv p ((a - 1) ^ D)) :
    Expansion.Dv p (a ^ p - 1) := by
  have hm := Expansion.prime_mem_moduli hp.out hq
  rw [Expansion.dv_iff_smod hm] at h ⊢
  rw [map_pow, map_sub, map_one] at h
  rw [map_sub, map_pow, map_one]
  have := one_add_pow_char (Expansion.smod hm.2 a - 1) 1
  rwa [add_sub_cancel, pow_one, pow_eq_zero_of_le hD h, add_zero, ← sub_eq_zero] at this

end Mod

variable {p D : ℕ} [hp : Fact p.Prime]

/-! ### Powers -/

theorem dp_pw_nat {j k : ℤ} {x : PMat p D} (n : ℕ) (h : Dp j x) (hk : k ≤ n + j) :
    Dp k ((p ^ n) • x) := by
  rw [← sc_nat]; exact (dp_sc.2 h).mono hk

theorem dp_one_add_pow {j : ℤ} (hj : 0 ≤ j) {X : PMat p D} (hX : Dp j X) (n : ℕ) :
    Dp (j + j) ((1 + X) ^ n - 1 - n • X) := by
  induction n with
  | zero => simpa using Dp.zero _
  | succ n ih =>
    have h1 : Dp j ((1 + X) ^ n - 1) := (ih.mono (by omega)).of_sub (hX.nsmul n)
    rw [show (1 + X) ^ (n + 1) - 1 - (n + 1) • X =
      (1 + X) ^ n - 1 - n • X + ((1 + X) ^ n - 1) * X by
      rw [pow_succ, succ_nsmul]; noncomm_ring]
    exact ih.add (h1.mul hX)

theorem dp_pow_p {j : ℕ} (hj : 1 ≤ j) {A : PMat p D} (h : Dp j (A - 1)) :
    Dp (j + 1 : ℕ) (A ^ p - 1) := by
  have h1 := dp_one_add_pow (by omega) h p
  rw [add_sub_cancel] at h1
  have h2 : Dp (j + 1 : ℕ) (p • (A - 1)) := by
    simpa using dp_pw_nat 1 h (k := (j + 1 : ℕ)) (by omega)
  exact (h1.mono (by omega)).of_sub h2

theorem dp_pow_ppow {j : ℕ} (hj : 1 ≤ j) {A : PMat p D} (h : Dp j (A - 1)) (E : ℕ) :
    Dp (E + j : ℕ) (A ^ p ^ E - 1) := by
  induction E with
  | zero => simpa using h
  | succ E ih =>
    rw [pow_succ p E, pow_mul, show E + 1 + j = E + j + 1 by omega]
    exact dp_pow_p (by omega) ih

/-- The sum of the first `n` powers. -/
def gsum {R : Type*} [Ring R] (A : R) (n : ℕ) : R := ∑ i ∈ range n, A ^ i

theorem dp_gsum {j : ℤ} (hj : 0 ≤ j) {X : PMat p D} (hX : Dp j X) (n : ℕ) :
    Dp (j + j) (gsum (1 + X) n - n • 1 - (∑ i ∈ range n, i) • X) := by
  induction n with
  | zero => simpa [gsum] using Dp.zero _
  | succ n ih =>
    rw [show gsum (1 + X) (n + 1) - (n + 1) • 1 - (∑ i ∈ range (n + 1), i) • X =
      gsum (1 + X) n - n • 1 - (∑ i ∈ range n, i) • X + ((1 + X) ^ n - 1 - n • X) by
      rw [gsum, gsum, sum_range_succ, sum_range_succ, succ_nsmul, add_nsmul]; abel]
    exact ih.add (dp_one_add_pow hj hX n)

theorem dp_gsum_p (hp2 : 2 < p) {j : ℕ} (hj : 1 ≤ j) {A : PMat p D} (h : Dp j (A - 1)) :
    Dp (j + 1 : ℕ) (gsum A p - p • 1) := by
  have h1 := dp_gsum (by omega) h p
  rw [add_sub_cancel] at h1
  have hd : p ∣ ∑ i ∈ range p, i := by
    have : p ∣ (∑ i ∈ range p, i) * 2 := by
      rw [sum_range_id_mul_two]; exact dvd_mul_right _ _
    exact (hp.out.dvd_mul.1 this).resolve_right (Nat.not_dvd_of_pos_of_lt two_pos hp2)
  obtain ⟨t, ht⟩ := hd
  rw [ht, mul_smul] at h1
  have h2 : Dp (j + 1 : ℕ) (p • t • (A - 1)) := by
    simpa using dp_pw_nat 1 (h.nsmul t) (k := (j + 1 : ℕ)) (by omega)
  exact (h1.mono (by omega)).of_sub h2

/-! ### The exponential of a nilpotent matrix -/

theorem pexp_tp {r : ℕ} {R : Submodule ℚ (QMat D)} (hn : NilLie R r) {x : QMat D}
    (hx : x ∈ R) (hd : Dp 2 (tp p x)) : pexp (tp p x) = tp p (IsNilpotent.exp x) := by
  have h0 : tp p x ^ (r + 1) = 0 := by
    rw [← map_pow, hn.pow_eq (mem_acs hx) (n := r + 1) (by omega), map_zero]
  rw [← texp_eq_exp (hn.pow_eq (mem_acs hx) (n := r + 1) (by omega)), Calculus.map_texp,
    Calculus.texp_eq, Calculus.pexp_eq_tsum hd, tsum_eq_sum (s := range r)]
  intro i hi
  rw [pow_eq_zero_of_le (show r + 1 ≤ i + 1 by rw [mem_range] at hi; omega) h0, smul_zero]

/-! ### Affine matrices -/

/-- The matrix `[[0, 0], [v, s]]`. -/
def lowM {F : Type*} [Zero F] (s : Matrix (Fin D) (Fin D) F) (v : Fin D → F) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) F :=
  Matrix.of fun i j => Fin.cases 0 (fun i => Fin.cases (v i) (fun j => s i j) j) i

@[simp] theorem lowM_zero {F : Type*} [Zero F] (s : Matrix (Fin D) (Fin D) F) (v : Fin D → F)
    (j : Fin (D + 1)) : lowM s v 0 j = 0 := rfl
@[simp] theorem lowM_col {F : Type*} [Zero F] (s : Matrix (Fin D) (Fin D) F) (v : Fin D → F)
    (i : Fin D) : lowM s v i.succ 0 = v i := rfl
@[simp] theorem lowM_blk {F : Type*} [Zero F] (s : Matrix (Fin D) (Fin D) F) (v : Fin D → F)
    (i j : Fin D) : lowM s v i.succ j.succ = s i j := rfl

theorem lowM_mul {F : Type*} [CommRing F] (s s' : Matrix (Fin D) (Fin D) F) (v v' : Fin D → F) :
    lowM s v * lowM s' v' = lowM (s * s') (s *ᵥ v') := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem lowM_pow {F : Type*} [CommRing F] (s : Matrix (Fin D) (Fin D) F) (v : Fin D → F)
    (i : ℕ) : lowM s v ^ (i + 1) = lowM (s ^ (i + 1)) (s ^ i *ᵥ v) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ih, lowM_mul, mulVec_mulVec, ← pow_succ', ← pow_succ']

theorem aff_sub_one (s : QMat D) (v : QVec D) : affMat s v - 1 = lowM (s - 1) v := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [affMat, Matrix.one_apply, (Fin.succ_ne_zero _).symm]

theorem tp_lowM (s : QMat D) (v : QVec D) : tp p (lowM s v) = lowM (tp p s) (vp p v) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem dp_lowM {a : ℤ} {s : PMat p D} {v : PVec p D} (hs : Dp a s) (hv : Dv a v) :
    Dp a (lowM s v) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Ds.zero a
  · exact Fin.cases (hv i) (fun j => hs i j) j

theorem dp_pow_ge {a : ℤ} (ha : 0 ≤ a) {s : PMat p D} (hs : Dp a s) (i : ℕ) :
    Dp (i * a) (s ^ i) := by
  induction i with
  | zero => simpa using Dp.one
  | succ i ih => rw [pow_succ]; exact ih.mul' hs (by push_cast; linarith)

/-- The vector part of the logarithm of an affine matrix. -/
theorem log_lowM {a b k : ℕ} {T : PMat p (D + 1)} {s : PMat p D} {v : PVec p D}
    (hT : T - 1 = lowM s v) (hd : Dp 2 (T - 1)) (ha : 1 ≤ a) (hs : Dp a s) (hv : Dv b v)
    (hk : k + 1 ≤ a + b) : Dv k ((fun i : Fin D => plog T i.succ 0) - v) := by
  have h1 := Calculus.plog_sub_tlog hd (k + 1)
  let q : ℕ → ℚ := fun i => ((-1 : ℚ) ^ (i + 1 + 1) / (i + 1 : ℕ))
  have e : Calculus.tlog (k + 1) T = (∑ t ∈ range k, q (t + 1) • lowM (s ^ (t + 2))
      (s ^ (t + 1) *ᵥ v)) + lowM s v := by
    rw [Calculus.Filt.tlog_eq', Calculus.Filt.tsum', sum_range_succ', hT,
      (Calculus.Filt.tame_log (V := Calculus.pfilt p (D + 1))).zero, one_smul, zero_add, pow_one]
    simp only [lowM_pow]; rfl
  rw [e] at h1
  let col : PVec p D → PMat p D := fun w => Matrix.of fun r _ => w r
  have h3 : Dp k (∑ t ∈ range k, q (t + 1) • col (s ^ (t + 1) *ᵥ v)) := by
    refine Calculus.mem_pfilt.1 (sum_mem fun t _ => ?_)
    refine Calculus.Filt.sign_div_mem (V := Calculus.pfilt p D) (i := t + 1) (j := k) ?_
    have hw : Dv (k + (t + 1 : ℕ)) (s ^ (t + 1) *ᵥ v) :=
      dv_mv (dp_pow_ge (by omega) hs (t + 1)) hv (by
        push_cast
        have : (1 : ℤ) ≤ a := by omega
        nlinarith)
    exact fun r _ => hw r
  intro i
  have h2 : Ds k ((plog T - ((∑ t ∈ range k, q (t + 1) • lowM (s ^ (t + 2))
      (s ^ (t + 1) *ᵥ v)) + lowM s v)) i.succ 0) := h1.mono (by omega) _ _
  have h4 : Ds k ((∑ t ∈ range k, q (t + 1) • col (s ^ (t + 1) *ᵥ v)) i i) := h3 i i
  convert h2.add h4 using 1
  simp [col, Matrix.sum_apply]; ring

/-! ### The affine model -/

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} {g : SuperApproximation.gen Ω}

theorem tau_sub_one (g : SuperApproximation.gen Ω) :
    tp p (Shared.glMat (M.τ g)) - 1 = lowM (M.sP p g - 1) (M.vP p g) := by
  rw [← map_one (tp p), ← map_sub, M.τ_eq, aff_sub_one, tp_lowM, map_sub, map_one]; rfl

theorem dp_tau {a : ℕ} (hq : ¬ p ∣ q₀) (h : M.KH p a g) (hv : Dv a (M.vP p g)) :
    Dp a (tp p (Shared.glMat (M.τ g)) - 1) := by
  rw [tau_sub_one]; exact dp_lowM (h.S hq) hv

theorem KH_pow (hq : ¬ p ∣ q₀) {j : ℕ} (hj : 1 ≤ j) (h : M.KH p j g) (E : ℕ) :
    M.KH p (E + j) (g ^ p ^ E) := by
  rw [KH_iff hq, Calculus.Ad.DpG, map_pow, map_pow]
  exact ⟨dp_pow_ppow hj (h.G hq) E, dp_pow_ppow hj (h.S hq) E⟩

theorem vP_pow (g : SuperApproximation.gen Ω) (n : ℕ) : M.vP p (g ^ n) = gsum (M.sP p g) n *ᵥ M.vP p g := by
  induction n with
  | zero => simp [gsum, vP_one]
  | succ n ih =>
    rw [pow_succ, vP_mul, ih, gsum, gsum, sum_range_succ, add_mulVec, map_pow]

theorem vP_pow_p (hq : ¬ p ∣ q₀) (hp2 : 2 < p) {j b : ℕ} (hj : 1 ≤ j) (h : M.KH p j g)
    (hv : Dv b (M.vP p g)) : Dv (j + 1 + b : ℕ) (M.vP p (g ^ p) - (p : ℚ_[p]) • M.vP p g) := by
  have := dv_mv (dp_gsum_p hp2 hj (h.S hq)) hv (k := (j + 1 + b : ℕ)) (by omega)
  rwa [sub_mulVec, ← vP_pow, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_mulVec, one_mulVec] at this

theorem vP_pow_ppow (hq : ¬ p ∣ q₀) (hp2 : 2 < p) {j : ℕ} (hj : 1 ≤ j) (h : M.KH p j g)
    (E : ℕ) : Dv (E + j : ℕ) (M.vP p (g ^ p ^ E) - (p : ℚ_[p]) ^ E • M.vP p g) := by
  induction E with
  | zero => simpa using Dv.zero _
  | succ E ih =>
    have h1 : Dv E (M.vP p (g ^ p ^ E)) :=
      dv_of_sub (ih.mono (by omega)) (dv_pw' (dv_vP hq g) (by omega))
    have h2 := vP_pow_p hq hp2 (by omega) (KH_pow hq hj h E) h1
    rw [pow_succ p E, pow_mul, pow_succ' (p : ℚ_[p]), mul_smul]
    refine dv_trans (h2.mono (by omega)) ?_
    rw [← smul_sub]
    simpa using dv_pw' (k := 1) ih (j := (E + 1 + j : ℕ)) (by omega)

end

end ProductTheory.Ret.Loc
