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

public import SuperApproximation.Extraction.Numerics
public import SuperApproximation.Nori.Orbit
public import SuperApproximation.Local.Setup

/-!
# From a filled window to an exact cover
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Gl

open Finset
open SuperApproximation (gen)
open Shared (PMat Model ball sqIn mul_mem_ball inv_mem_ball one_mem_ball mem_ball)
open Calculus (Dp LieLat sc lmul sc_nat Sys DvdPow)
open Calculus.LieLat (F_le F_trans F_symm F_of_sub sc_mem' lmul_congr lmul_sub)
open Calculus.Ad
open Calculus.Ad.Cfg
open Classical

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}
open Shared (wsum CoversIn ExactDvd)
open Expansion (exd mfam)
open Real (log)

variable {X : Cfg M}

/-- The primes all of whose components lie in `Q`. -/
def kept (Q : Finset X.I) : Finset ℕ := X.l.primeFactors \ (univ \ Q).image _root_.Calculus.Ad.Cfg.pr

theorem kept_sub (Q : Finset X.I) : kept Q ⊆ X.l.primeFactors := sdiff_subset

theorem mem_of_kept {Q : Finset X.I} {i : X.I} (h : _root_.Calculus.Ad.Cfg.pr i ∈ kept Q) : i ∈ Q := by
  by_contra hi
  exact (mem_sdiff.1 h).2 (mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hi⟩))

theorem wsum_dropped (Q : Finset X.I) :
    wsum (X.l.primeFactors \ kept Q) X.l.factorization ≤ 2 * X.T * wt (univ \ Q) := by
  have hsub : X.l.primeFactors \ kept Q ⊆ (univ \ Q).image _root_.Calculus.Ad.Cfg.pr := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
    by_contra h3
    exact h2 (mem_sdiff.2 ⟨h1, h3⟩)
  refine (Shared.wsum_sub hsub).trans ?_
  have key : ∀ C : Finset X.I, wsum (C.image _root_.Calculus.Ad.Cfg.pr) X.l.factorization ≤ 2 * X.T * wt C := by
    intro C
    induction C using Finset.induction_on with
    | empty => simp [wsum]
    | insert i C hi ih =>
      rw [image_insert, show wt (insert i C) = u i + wt C from sum_insert hi, mul_add]
      have h0 := u_nonneg i
      by_cases hp : _root_.Calculus.Ad.Cfg.pr i ∈ C.image _root_.Calculus.Ad.Cfg.pr
      · rw [insert_eq_of_mem hp]
        have : 0 ≤ 2 * (X.T : ℝ) * u i := by positivity
        linarith
      · rw [wsum, sum_insert hp]
        refine add_le_add ?_ ih
        rw [u, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast mf_le i) (Real.log_natCast_nonneg _)
  exact key _

variable (X) in
/-- The exponent of the covered subgroup at `p`. -/
def ex (Z p : ℕ) : ℕ := Z * X.unit p + X.c

theorem ex_le {Z p : ℕ} (hZ : Z + 1 ≤ X.T) (hp : p ∈ X.l.primeFactors) :
    ex X Z p ≤ X.l.factorization p := by
  have h1 := X.big p hp
  have h2 : (Z + 1) * X.unit p ≤ X.l.factorization p :=
    (Nat.mul_le_mul_right _ hZ).trans (Nat.mul_div_le _ _)
  rw [add_mul, one_mul] at h2
  unfold ex; unfold Cfg.unit at h2 ⊢; omega

/-- A bound on the weight of the exponents `ex`. -/
theorem wsum_ex_le {Z : ℕ} {J : Finset ℕ} (hJ : J ⊆ X.l.primeFactors) :
    X.T * wsum J (ex X Z) ≤ (Z + 1) * log X.l := by
  refine (mul_le_mul_of_nonneg_left (Shared.wsum_sub hJ) (Nat.cast_nonneg _)).trans ?_
  rw [Shared.log_eq_wsum, wsum, wsum, mul_sum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)
  have h1 : ex X Z p ≤ (Z + 1) * X.unit p := by
    have := X.big p hp; unfold ex Cfg.unit; rw [add_mul, one_mul]; omega
  have h2 : X.T * ex X Z p ≤ (Z + 1) * X.l.factorization p :=
    calc X.T * ex X Z p ≤ X.T * ((Z + 1) * X.unit p) := Nat.mul_le_mul_left _ h1
      _ = (Z + 1) * (X.T * X.unit p) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  exact_mod_cast h2

/-- A filled window gives an exact cover on the primes that lost no component. -/
theorem cover_of_fl {A : Set (gen Ω)} {B Z : ℕ} {Q : Finset X.I} (hZ : X.na ≤ Z)
    (hZT : Z + 1 ≤ X.T) (hF : Fl A B Q (dp Z) X.S.m) :
    ∃ l' e, ExactDvd l' X.l ∧ e ∣ l' ∧
      X.T * (log e + log X.l - log l') ≤ (Z + 1) * log X.l + 2 * X.T * X.T * wt (univ \ Q) ∧
      CoversIn (M.ker e) (M.ker l') (ball A B) := by
  set J := kept Q
  have hJ : J ⊆ X.l.primeFactors := kept_sub Q
  have hpr := Shared.prime_of_sub hJ
  have he : ∏ p ∈ J, p ^ ex X Z p ∈ Shared.moduli q₀ :=
    prod_mem_moduli _ _ fun p hp => Shared.prime_of_mem_pf X.hl (hJ hp)
  have hl' : exd X.l J ∈ Shared.moduli q₀ :=
    Shared.mem_moduli_of_dvd X.hl (Expansion.exd_dvd X.hl.1.ne' hJ)
  refine ⟨exd X.l J, _, Expansion.exactDvd_exd X.hl.1.ne' hJ,
    prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (ex_le hZT (hJ hp)), ?_, fun g hg => ?_⟩
  · have h1 := Shared.wsum_sdiff (e := X.l.factorization) hJ
    rw [← Shared.log_eq_wsum] at h1
    rw [Shared.log_wprod hpr, Shared.log_exd hJ,
      show ∀ a b c : ℝ, a + b - c = a + (b - c) from fun _ _ _ => by ring,
      show log X.l - wsum J X.l.factorization = wsum (X.l.primeFactors \ J) X.l.factorization by
        linarith]

    have h2 := wsum_ex_le (Z := Z) hJ
    have h3 := mul_le_mul_of_nonneg_left (wsum_dropped Q) (Nat.cast_nonneg (α := ℝ) X.T)
    linarith
  have hg' : ∀ i : X.I, _root_.Calculus.Ad.Cfg.pr i ∈ J → DpG (_root_.Calculus.Ad.Cfg.pr i) M 16 g ∧ _root_.Calculus.Ad.Cfg.lg i g ∈ (cp i).lat.F (dp Z i) :=
    fun i hi => by
      have h1 : DpG (_root_.Calculus.Ad.Cfg.pr i) M (dp Z i + X.c) g := by
        have := mem_ker_of_dvd (p := _root_.Calculus.Ad.Cfg.pr i) he (dvd_prod_of_mem (fun p => p ^ ex X Z p) hi) hg
          (ndvd i)
        exact_mod_cast this
      have h2 := (sixteen_le i).trans (dp_mono hZ i)
      have h3 : DpG (_root_.Calculus.Ad.Cfg.pr i) M 16 g := h1.mono (by omega)
      exact ⟨h3, lg_mem_of (by omega) h3 h1⟩
  obtain ⟨y, hy, hyH, hy'⟩ := hF (fun i => if _root_.Calculus.Ad.Cfg.pr i ∈ J then _root_.Calculus.Ad.Cfg.lg i g else 0) fun i _ => by
    split_ifs with h
    · exact (hg' i h).2
    · exact zero_mem _
  refine ⟨y, hy.1, (mfam M).mem_of_ppow hl' fun p hp => ?_⟩
  rw [Expansion.pf_exd hJ] at hp
  rw [Expansion.fact_exd X.hl.1.ne' hJ hp]
  obtain ⟨hpp, hnd⟩ := Shared.prime_of_mem_pf X.hl (hJ hp)
  have := Fact.mk hpp
  let s : X.l.primeFactors := ⟨p, hJ hp⟩
  have hcomp : ∀ κ : Comp p M.𝔤, Dp (X.l.factorization p) (κ.e * (lgP p M g - lgP p M y)) :=
    fun κ => by
      have := (hy' ⟨s, κ⟩ (mem_of_kept hp)).2
      simp only [show _root_.Calculus.Ad.Cfg.pr (⟨s, κ⟩ : X.I) ∈ J from hp, ite_true] at this
      rw [mul_sub]
      exact Comp.F_dp this
  rw [mem_ker_iff hnd]
  by_cases hne : Nonempty (Comp p M.𝔤)
  · obtain ⟨κ⟩ := hne
    rw [dpG_inv_mul_iff (dpG16 (i := ⟨s, κ⟩) hyH).two (hg' ⟨s, κ⟩ hp).1.two,
      ← Comp.sum_proj (lgP p M g - lgP p M y)]
    exact Dp.sum fun κ _ => hcomp κ
  · have : IsEmpty (Comp p M.𝔤) := not_nonempty_iff.1 hne
    have h0 : ∀ x : PMat p M.𝔤.D, x = 0 := fun x => by
      rw [← Comp.sum_proj x]; simp
    unfold DpG; rw [h0 (gP p M _ - 1)]; exact Dp.zero _

end

end StrongApprox.Gl
