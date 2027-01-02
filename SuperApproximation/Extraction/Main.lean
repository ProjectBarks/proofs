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

public import SuperApproximation.Extraction.Selection

/-!
# Exact covers in `H ⋉ V` at large exponents
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec tp vp vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP dp_gP exists_nat_dv evAt)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} {G : Alg M} {κ : ℕ}
open Real (exp log)
open Expansion (exd exd_pos exactDvd_exd)

/-- The bookkeeping of the total loss. -/
theorem total_loss {q l : ℕ} (hq : 0 < q) (hl : l ∣ q) {J J' : Finset ℕ}
    (hJ : J ⊆ l.primeFactors) (hJ' : J' ⊆ J) {k f : ℕ → ℕ} {D₁ Z : ℕ} {x y τ : ℝ}
    (h1 : wsum (l.primeFactors \ J) l.factorization ≤ x)
    (h2 : wsum (J \ J') k ≤ y) (hk : ∀ p ∈ J, l.factorization p ≤ 2 * D₁ * k p)
    (hf : ∀ p ∈ J', f p ≤ Z * k p) (hk' : ∀ p ∈ J', D₁ * k p ≤ l.factorization p)
    (hD : 0 < D₁) (hx : x + 2 * D₁ * y + Z / D₁ * log q ≤ τ * log q) :
    ((∏ p ∈ J', p ^ f p : ℕ) : ℝ) * l ≤ (q : ℝ) ^ τ * exd l J' := by
  have hl0 : 0 < l := Nat.pos_of_dvd_of_pos hl hq
  have hs := hJ'.trans hJ
  have hP := prime_of_sub hs
  refine log_loss hq hl0 (exd_pos hs) (wprod_pos hP f) ?_
  rw [log_wprod hP, log_exd hs]
  have a1 := wsum_sdiff (e := l.factorization) hJ
  have a2 := wsum_sdiff (e := l.factorization) hJ'
  rw [← log_eq_wsum] at a1
  have a3 := wsum_le_mul (J := J \ J') fun p hp => hk p (mem_sdiff.1 hp).1
  have a4 := wsum_le_mul hf
  have a5 : (D₁ : ℝ) * wsum J' k ≤ wsum J' l.factorization := by
    have : wsum J' (fun p => D₁ * k p) = D₁ * wsum J' k := by
      rw [wsum, wsum, mul_sum]; exact sum_congr rfl fun p _ => by push_cast; ring
    exact this ▸ wsum_mono hk'
  have a6 : log l ≤ log q := Real.log_le_log (Nat.cast_pos.2 hl0)
    (Nat.cast_le.2 (Nat.le_of_dvd hq hl))
  have a7 := wsum_nonneg (l.primeFactors \ J) l.factorization
  have a8 := wsum_nonneg (J \ J') l.factorization
  have hD' : (0 : ℝ) < D₁ := Nat.cast_pos.2 hD
  have a9 : wsum J' k ≤ log q / D₁ := by rw [le_div_iff₀' hD']; linarith
  have a10 := mul_le_mul_of_nonneg_left a9 (Nat.cast_nonneg (α := ℝ) Z)
  have a11 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * D₁)
  push_cast at a3
  have : (Z : ℝ) * (log q / D₁) = Z / D₁ * log q := by ring
  linarith

theorem wprod_le {q l : ℕ} (hq : 0 < q) (hl : l ∣ q) {J : Finset ℕ} (hJ : J ⊆ l.primeFactors)
    {k : ℕ → ℕ} (hk : ∀ p ∈ J, k p ≤ l.factorization p) : ∏ p ∈ J, p ^ k p ≤ q :=
  Nat.le_of_dvd hq (((prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hk p hp)).trans
    (Expansion.exd_dvd (Nat.pos_of_dvd_of_pos hl hq).ne' hJ)).trans hl)

theorem mul_wsum_le {J : Finset ℕ} {s m : ℕ → ℕ} {D : ℕ} (h : ∀ p ∈ J, D * s p ≤ m p) :
    (D : ℝ) * wsum J s ≤ wsum J m := by
  have : wsum J (fun p => D * s p) = D * wsum J s := by
    rw [wsum, wsum, mul_sum]; exact sum_congr rfl fun p _ => by push_cast; ring
  exact this ▸ wsum_mono h

theorem wsum_le_log {q l : ℕ} (hq : 0 < q) (hl : l ∣ q) {J : Finset ℕ}
    (hJ : J ⊆ l.primeFactors) : wsum J l.factorization ≤ log q :=
  (wsum_sub hJ).trans ((log_eq_wsum l).symm.trans_le (Real.log_le_log
    (Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos hl hq)) (Nat.cast_le.2 (Nat.le_of_dvd hq hl))))

/-- The index of the ambient group. -/
theorem index_le_exp {Γ : Type} [Group Γ] {F : Set ℕ} {K : ℕ → Subgroup Γ} {N : ℕ}
    (hF : KFam F K N) {q l : ℕ} (hq : 0 < q) (hl : l ∣ q) {J : Finset ℕ}
    (hJ : J ⊆ l.primeFactors) {s : ℕ → ℕ} (hsF : ∏ p ∈ J, p ^ s p ∈ F) {D₂ : ℕ}
    (hs : ∀ p ∈ J, D₂ * s p ≤ l.factorization p) {c : ℝ} (hc0 : 0 ≤ c) (hc : (N : ℝ) ≤ D₂ * c) :
    ((K (∏ p ∈ J, p ^ s p)).index : ℝ) ≤ exp (c * log q) := by
  refine (hF.index_le hsF).trans ?_
  rw [wprod_eq (prime_of_sub hJ), ← Real.exp_nat_mul, Real.exp_le_exp]
  have a1 := (mul_wsum_le hs).trans (wsum_le_log hq hl hJ)
  have a2 := mul_le_mul_of_nonneg_right hc (wsum_nonneg J s)
  have a3 := mul_le_mul_of_nonneg_left a1 hc0
  linarith

/-- The conclusion of `VecSelectionC` at a fixed modulus. -/
def SelAt (M : AffModel q₀ d Ω) (q C : ℕ) (ϑ c : ℝ) : Prop :=
  ∀ (I : Finset ℕ) (e : ℕ → ℕ) (l : ℕ → QMat M.n) (a : ℕ → QVec M.n) (b : ℕ → ℤ),
      (∀ p ∈ I, p.Prime ∧ p.Coprime q₀ ∧ M.PrimForm p (l p) (a p)) →
      (∏ p ∈ I, p ^ e p) ≤ q →
      ∀ n : ℕ, C * Real.log q ≤ n →
        walk (gens Ω) n (fun g => ϑ * Real.log q <
          ∑ p ∈ I, (open Classical in
            if DvdS q₀ (p ^ e p) (M.formG (l p) (a p) g - b p) then e p * Real.log p else 0)) ≤
          (q : ℝ) ^ (-c)

/-- The lower bound for the depth of the ambient group. -/
def lowB (κ c₀ : ℕ) : ℕ := 8 * κ + 2 * c₀

/-- The constants of the extraction. -/
structure XPar (G : Alg M) (κ c₀ : ℕ) where
  τ : ℝ
  t₁ : ℝ
  ϑ : ℝ
  c : ℝ
  ε : ℝ
  D₁ : ℕ
  D₂ : ℕ
  T : ℕ
  h₁ : 0 < D₁
  h₂ : 0 < D₂
  hϑ : 0 < ϑ
  hc : 0 < c
  hidx : ((M.𝔤.D ^ 2 + M.n ^ 2 : ℕ) : ℝ) ≤ D₂ * (c / 2)
  hε : 2 * ε < c / 2
  hT : 320 * (M.n : ℝ) < T * (2 * ϑ)
  hZ : covZ G.R ≤ D₁
  hloss : (8 * (4 * (D₁ * D₂) : ℕ) + 2) * t₁ + 2 * D₁ * (2 * ϑ) + covZ G.R / D₁ ≤ τ

theorem XPar.scale {c₀ : ℕ} (P : XPar G κ c₀) (hκ : 16 ≤ κ) {m : ℕ}
    (hm : P.D₁ * (P.D₂ * lowB κ c₀) ≤ m) :
    4 * κ ≤ m / P.D₁ / P.D₂ ∧ m / P.D₁ / P.D₂ ≤ m / P.D₁ ∧ 8 * κ ≤ m / P.D₁ ∧
      covD G.R κ (m / P.D₁) ≤ m ∧ m ≤ 2 * P.D₁ * (m / P.D₁) ∧
      (∀ e, 4 * e ≤ m / P.D₁ / P.D₂ → e + c₀ + κ ≤ m / P.D₁ / P.D₂) ∧ κ + 16 ≤ m := by
  obtain ⟨a1, a2, a3, a4, -⟩ := scales P.h₁ P.h₂ (by unfold lowB; omega) hm
  have a5 : m / P.D₁ / P.D₂ ≤ m / P.D₁ := Nat.div_le_self _ _
  unfold lowB at a1
  have a6 := covD_le (R := G.R) (κ := κ) (k := m / P.D₁) (by omega)
  have a7 := (Nat.mul_le_mul_right (m / P.D₁) P.hZ).trans a3
  have a8 := le_covD G.R κ (m / P.D₁)
  exact ⟨by omega, a5, by omega, a6.trans a7, a4, fun e he => by omega, by omega⟩


theorem XPar.step {c₀ : ℕ} (P : XPar G κ c₀) (hκ : 16 ≤ κ) (hL : Locs G κ)
    (hS : LevSec M κ c₀) {q l l' e C₁ C₂ n : ℕ} (hq : q ∈ moduli q₀) (hq2 : 1 < q)
    (hl : l ∣ q) (hm : ∀ p ∈ l.primeFactors, P.D₁ * (P.D₂ * lowB κ c₀) ≤ l.factorization p)
    (hl' : ExactDvd l' (l * l)) (he : e ∣ l')
    (hloss : (e : ℝ) * (l * l : ℕ) ≤ ((q * q : ℕ) : ℝ) ^ P.t₁ * l') {A : Finset (gen Ω)}
    (hC : CoversIn (M.ker e) (M.ker l') (ball (A : Set (gen Ω)) C₁))
    (hA : ∀ a ∈ A, a⁻¹ ∈ A) (hn : C₂ * log q ≤ n) (hw : exp (-P.ε * log q) ≤ walk (gens Ω) n (· ∈ A))
    (hsel : SelAt M q C₂ P.ϑ P.c) :
    ∃ l' e : ℕ, ExactDvd l' l ∧ e ∣ l' ∧ (e : ℝ) * l ≤ (q : ℝ) ^ P.τ * l' ∧
      CoversIn (M.kA e) (M.kA l')
        (ball (A : Set (gen Ω)) (coreLen G P.T (M.B.factorial * C₁ + 2) (2 * P.D₁))) := by
  have hq0 : 0 < q := hq.1
  have hl0 : 0 < l := Nat.pos_of_dvd_of_pos hl hq0
  have hlog : 0 < log q := Real.log_pos (by exact_mod_cast hq2)
  have hsc := fun p (hp : p ∈ l.primeFactors) => scales P.h₁ P.h₂ (b := lowB κ c₀)
    (by unfold lowB; omega) (hm p hp)
  have hsc' := fun p (hp : p ∈ l.primeFactors) => P.scale hκ (hm p hp)
  obtain ⟨J, hJ, hJk, -, hdrop⟩ := kept_primes hq0 hl hl' he hloss
    (fun p => l.factorization p / P.D₁ / P.D₂) fun p hp => (hsc p hp).2.2.2.2
  have hlm := mem_moduli_of_dvd hq hl
  let X : XSys G κ :=
    { J := J, hJ := fun p hp => primes_of_moduli hlm p (hJ hp),
      L := fun p _ hp => Classical.choice (hL p (primes_of_moduli hlm p (hJ hp)).2),
      l := fun p => l.factorization p / P.D₁ / P.D₂, k := fun p => l.factorization p / P.D₁,
      m := l.factorization, hl := fun p hp => (hsc' p (hJ hp)).1,
      hk := fun p hp => (hsc' p (hJ hp)).2.1, hk' := fun p hp => (hsc' p (hJ hp)).2.2.1,
      hm := fun p hp => (le_covD _ _ _).trans (hsc' p (hJ hp)).2.2.2.1, hκ := hκ }
  have hll := mul_mem_moduli hlm hlm
  have hl'm := mem_moduli_of_dvd hll hl'.1
  have hem := mem_moduli_of_dvd hl'm he
  have hsec : X.Sec (ball (A : Set (gen Ω)) (M.B.factorial * C₁ + 2)) :=
    X.sec_of hS hl'm hem
      (fun p hp => (hsc' p (hJ hp)).2.2.2.2.2.1 _ (hJk p hp).1)
      (fun p hp => (pow_dvd_pow p (by
        have := (hsc' p (hJ hp)).2.2.2.2.2.2; show l.factorization p + κ + 16 ≤ _; omega)).trans
        (hJk p hp).2.1)
      hC (Nat.le_add_right _ _)
  have := M.famH.fin _ (X.md_mem X.l)
  have hkD : ∀ p ∈ J, P.D₁ * X.k p ≤ l.factorization p := fun p hp => (hsc p (hJ hp)).2.2.1
  have hk1 : ∀ p ∈ J, X.k p ≤ l.factorization p := fun p _ => Nat.div_le_self _ _
  have hsD : ∀ p ∈ J, P.D₂ * X.l p ≤ l.factorization p := fun p hp =>
    (hsc p (hJ hp)).2.1.trans (hk1 p hp)
  have hidx := index_le_exp M.famH hq0 hl hJ (X.md_mem X.l) hsD (half_pos P.hc).le P.hidx
  obtain ⟨J', hJ', hwt, hcov⟩ := X.core hsec (B := sqIn A X.H)
    (fun g hg => ⟨sqIn_le hg, ball_le (Nat.le_add_left _ _) (sqIn_subset hg)⟩)
    (θ := 2 * P.ϑ * log q) (by have := P.hϑ; positivity)
    (fun U f hf => by
      obtain ⟨g, hg, hg'⟩ := exists_good_of_walk (Expansion.inv_mem_gens M.valid.2.2) hA X.H hw
        hidx (z := -P.c * log q) (by nlinarith [P.hε])
        ((X.select hsel (wprod_le hq0 hl hJ hk1)
          (hn.trans (by exact_mod_cast Nat.le_add_right n n)) U f hf).trans_eq (rpow_exp hq0 _))
      exact ⟨g, hg, (not_lt.1 hg').trans (le_of_eq (by ring))⟩)
    P.T (by
      have h1 : ∑ i, X.wt i ≤ log q := (wsum_coe J X.k).trans_le
        ((wsum_mono hk1).trans (wsum_le_log hq0 hl hJ))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 320 * M.n)
      have h3 := mul_lt_mul_of_pos_right P.hT hlog
      nlinarith)
    (2 * P.D₁) (fun p hp => (hsc' p (hJ hp)).2.2.2.1) fun p hp => (hsc' p (hJ hp)).2.2.2.2.1
  refine ⟨exd l J', _, exactDvd_exd hl0.ne' (hJ'.trans hJ),
    prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hsc' p (hJ (hJ' hp))).2.2.2.1,
    total_loss hq0 hl hJ hJ' hdrop hwt (fun p hp => (hsc' p (hJ hp)).2.2.2.2.1)
      (fun p hp => covD_le (by have := (hsc' p (hJ (hJ' hp))).2.2.1; omega))
      (fun p hp => hkD p (hJ' hp)) P.h₁ ?_, hcov⟩
  have := mul_le_mul_of_nonneg_right P.hloss hlog.le
  push_cast at this ⊢
  linarith


theorem loss_budget {τ t₁ ϑ : ℝ} {D₁ D₂ Z : ℕ} (h₁ : 0 < D₁) (hτ : 0 < τ)
    (hZ : (Z : ℝ) ≤ D₁ * (τ / 4)) (hϑ : ϑ = τ / 16 / D₁)
    (ht : (8 * (4 * (D₁ * D₂) : ℕ) + 2) * t₁ = τ / 4) :
    (8 * (4 * (D₁ * D₂) : ℕ) + 2) * t₁ + 2 * D₁ * (2 * ϑ) + Z / D₁ ≤ τ := by
  have hD : (0 : ℝ) < D₁ := Nat.cast_pos.2 h₁
  have : (Z : ℝ) / D₁ ≤ τ / 4 := (div_le_iff₀' hD).2 hZ
  rw [ht, hϑ, show 2 * (D₁ : ℝ) * (2 * (τ / 16 / D₁)) = τ / 4 by field_simp; ring]
  linarith

/-- Exact covers in `H ⋉ V` at large exponents. -/
theorem affDeep (hO : OpenC) (hD : DeepCoverC) (hV : VecSelectionC) : AffDeepC :=
  fun q₀ d Ω M τ hτ => by
  obtain ⟨G, κ, hκ, hL⟩ := exists_loc M
  obtain ⟨c₀, hS⟩ := exists_levSec hO hL
  have hτ4 : 0 < τ / 4 := by positivity
  obtain ⟨D₀, -, hD₀⟩ := exists_nat_ge_div (covZ G.R) hτ4
  obtain ⟨D₁, h₁, hZ, hZ'⟩ : ∃ D₁ : ℕ, 0 < D₁ ∧ covZ G.R ≤ D₁ ∧ (covZ G.R : ℝ) ≤ D₁ * (τ / 4) :=
    ⟨max D₀ (covZ G.R) + 1, Nat.succ_pos _, (le_max_right _ _).trans (Nat.le_succ _),
      hD₀.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ((le_max_left _ _).trans (Nat.le_succ _))) hτ4.le)⟩
  have hD₁ : (0 : ℝ) < D₁ := Nat.cast_pos.2 h₁
  obtain ⟨c, hc, C₂, N₂, hV⟩ := hV q₀ d Ω M (τ / 16 / D₁) (by positivity)
  obtain ⟨D₂, h₂, hidx⟩ := exists_nat_ge_div ((M.𝔤.D ^ 2 + M.n ^ 2 : ℕ) : ℝ) (half_pos hc)
  obtain ⟨T, -, hT⟩ := exists_nat_ge_div (320 * (M.n : ℝ) + 1)
    (by positivity : 0 < 2 * (τ / 16 / D₁))
  set W : ℝ := 8 * (4 * (D₁ * D₂) : ℕ) + 2 with hW
  have hW0 : 0 < W := by positivity
  obtain ⟨ε₁, hε₁, C₁, L₀, N₁, hD⟩ := hD q₀ d Ω M.toModel (τ / 4 / W) (by positivity)
  let P : XPar G κ c₀ :=
    { τ := τ, t₁ := τ / 4 / W, ϑ := τ / 16 / D₁, c := c, ε := min (2 * ε₁) (c / 8),
      D₁ := D₁, D₂ := D₂, T := T, h₁ := h₁, h₂ := h₂, hϑ := by positivity, hc := hc,
      hidx := hidx, hε := by have := min_le_right (2 * ε₁) (c / 8); linarith,
      hT := by linarith, hZ := hZ,
      hloss := loss_budget h₁ hτ hZ' rfl (mul_div_cancel₀ _ hW0.ne') }
  refine ⟨P.ε, lt_min (by positivity) (by positivity),
    max (max (2 * C₁) C₂) (coreLen G P.T (M.B.factorial * C₁ + 2) (2 * P.D₁)),
    max L₀ (P.D₁ * (P.D₂ * lowB κ c₀)), max (max N₁ N₂) 2, fun q hq hN l hl hL' A hA => ?_⟩
  have hq0 : 0 < q := hq.1
  have hl0 : 0 < l := Nat.pos_of_dvd_of_pos hl.1 hq0
  obtain ⟨l', e, hl', he, hloss, hC⟩ := hD (q * q) (mul_mem_moduli hq hq)
    ((le_of_max_le_left (le_of_max_le_left hN)).trans (Nat.le_mul_self q)) (l * l) (hl.sq hq0)
    (fun p hp => by
      rw [Nat.primeFactors_mul hl0.ne' hl0.ne', union_self] at hp
      have := hL' p hp
      rw [fact_sq hl0]; omega) A
    ((hA.mono hq0 (min_le_left _ _) ((le_max_left _ _).trans (le_max_left _ _))).sq hq0 |>
      fun h => h.mono (Nat.mul_pos hq0 hq0) (by linarith) le_rfl)
  obtain ⟨hsym, n, hn, hw⟩ := hA
  rw [rpow_exp hq0] at hw
  obtain ⟨r, f, h1, h2, h3, h4⟩ := P.step hκ hL hS hq (le_of_max_le_right hN) hl.1
    (fun p hp => (le_of_max_le_right (hL' p hp).le)) hl' he hloss hC hsym
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((le_max_right _ _).trans (le_max_left _ _)))
      (Real.log_natCast_nonneg q)).trans hn) hw
    (hV q hq (le_of_max_le_right (le_of_max_le_left hN)))
  exact ⟨r, f, h1, h2, h3, fun g hg => let ⟨y, hy, h⟩ := h4 g hg; ⟨y, ball_le (le_max_right _ _) hy, h⟩⟩

end

end Shared
