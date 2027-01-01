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

public import QuaternionKernel.Ideals.Cube
public import QuaternionKernel.Ideals.Short

/-!
# Counting rough ideals in a dyadic block
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped Finset Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The family `F` is cut out, for each cofactor `s`, by classes modulo `s V` of density at
most `θ ∏_{q ∣ V} (1 - 1/N q) / N s`. -/
def Cut (V : Ideal (𝓞 K)) (θ : ℝ) (F : Finset (Ideal (𝓞 K))) : Prop :=
  ∀ s : Ideal (𝓞 K), s ≠ 0 → ∃ R : Finset (𝓞 K), Sep (s * V) R ∧
    (#R : ℝ) * eu (pf V) ≤ θ * nm V ∧ ∀ n ∈ F, ∀ a : 𝓞 K, span {a} = n * s → InCos (s * V) R a

lemma Cut.mono {V : Ideal (𝓞 K)} {θ : ℝ} {F G : Finset (Ideal (𝓞 K))} (h : Cut V θ G)
    (hFG : F ⊆ G) : Cut V θ F := fun s hs => by
  obtain ⟨R, h1, h2, h3⟩ := h s hs
  exact ⟨R, h1, h2, fun n hn => h3 n (hFG hn)⟩

lemma cut_one (F : Finset (Ideal (𝓞 K))) : Cut 1 1 F := fun s _ => by
  refine ⟨{0}, fun r hr r' hr' _ => by rw [mem_singleton.1 hr, mem_singleton.1 hr'], ?_,
    fun n _ a ha => ⟨0, mem_singleton_self _, ?_⟩⟩
  · have : pf (1 : Ideal (𝓞 K)) = ∅ := eq_empty_of_forall_notMem fun q hq =>
      (mem_pf.1 hq).1.not_dvd_one (mem_pf.1 hq).2.1
    rw [this, eu, prod_empty, nm_one]; simp
  · rw [sub_zero, mul_one, ← dvd_span_singleton, ha]; exact dvd_mul_left _ _

/-- A short element of `n`. -/
def rep (n : Ideal (𝓞 K)) : 𝓞 K := if h : n ≠ 0 then (exists_small h).choose else 0

/-- The cofactor: `(rep n) = n * cof n`. -/
def cof (n : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  if h : n ∣ span {rep n} then h.choose else 0

lemma rep_spec {n : Ideal (𝓞 K)} (hn : n ≠ 0) :
    rep n ≠ 0 ∧ Small (iroot (deg K) (absNorm n)) (rep n) ∧ span {rep n} = n * cof n := by
  have h := (exists_small hn).choose_spec
  have e : rep n = (exists_small hn).choose := dite_eq_left hn
  rw [← e] at h
  have hd : n ∣ span {rep n} := dvd_span_singleton.2 h.1
  exact ⟨h.2.1, h.2.2, by rw [cof, dite_eq_left hd]; exact hd.choose_spec⟩

lemma cof_ne_zero {n : Ideal (𝓞 K)} (hn : n ≠ 0) : cof n ≠ 0 := fun h => by
  have := (rep_spec hn).2.2
  rw [h, mul_zero, zero_eq_bot, span_singleton_eq_bot] at this
  exact (rep_spec hn).1 this

/-- Position of `a` in the cube `[-R, R]^d`. -/
def coord (R : ℕ) (a : 𝓞 K) : Fin (deg K) → ℕ := fun i => ((bas K).equivFun a i + R).toNat

lemma coord_spec {R : ℕ} {a : 𝓞 K} (ha : Small R a) :
    coord R a ∈ cube K (2 * R + 1) ∧ pt (fun _ => -(R : ℤ)) (coord R a) = a := by
  refine ⟨mem_cube.2 fun i => ?_, ?_⟩
  · have := abs_le.1 (ha i); unfold coord; omega
  · apply (bas K).equivFun.injective
    rw [pt, equivFun_vec]; funext i
    have := abs_le.1 (ha i)
    simp only [Pi.add_apply, coord]; omega

lemma log_pred_ge {v : ℕ} (hv : 5 ≤ v) : log v ≤ 2 * log (v - 1 : ℕ) ∧ 1 ≤ log v := by
  have h5 : (5 : ℝ) ≤ v := by exact_mod_cast hv
  have h4 : ((v - 1 : ℕ) : ℝ) = v - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [h4]
  constructor
  · have : log v ≤ log (((v : ℝ) - 1) ^ 2) := log_le_log (by linarith) (by nlinarith)
    rwa [log_pow, Nat.cast_ofNat] at this
  · rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]

/-- Numerical bookkeeping for one cofactor. -/
lemma main_term {r eV es eW nV ns θ Ld G H c lv : ℝ} (hθ : 0 ≤ θ) (heV : 0 < eV)
    (hes : 0 < es) (heW : eW ≤ eV * es) (hnV : 0 < nV) (hns : 0 < ns)
    (hLd : 0 ≤ Ld) (hG : 0 < G) (hc : 0 < c) (hlv : 0 < lv)
    (h1 : r * eV ≤ θ * nV) (h2 : H ≤ eW * G) (h3 : c * lv ≤ H) :
    r / (ns * nV) * Ld / G ≤ θ * Ld / (c * lv) * (es / ns) := by
  have h4 : c * lv ≤ eV * es * G := h3.trans (h2.trans (mul_le_mul_of_nonneg_right heW hG.le))
  rw [div_le_iff₀ hG]
  have h5 : r / (ns * nV) ≤ θ / (ns * eV) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hns.le]
  calc r / (ns * nV) * Ld ≤ θ / (ns * eV) * Ld := mul_le_mul_of_nonneg_right h5 hLd
    _ = θ * Ld / (c * lv) * (es / ns) * (c * lv / (eV * es)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).2 h4) (by positivity)

lemma eu_union_le {A B : Finset (Ideal (𝓞 K))} (hA : ∀ q ∈ A, Prime q)
    (hB : ∀ q ∈ B, Prime q) : eu (A ∪ B) ≤ eu A * eu B := by
  rw [eu, ← union_sdiff_self_eq_union, prod_union disjoint_sdiff]
  exact mul_le_mul_of_nonneg_left (eu_mono sdiff_subset hB) (eu_pos hA).le

variable (K) in
/-- The block bound. -/
lemma block_bound : ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ (V : Ideal (𝓞 K)) (θ : ℝ), V ≠ 0 → 0 ≤ θ →
    ∀ v w y : ℕ, 5 ≤ v → v ≤ w → 1 ≤ y → ∀ F : Finset (Ideal (𝓞 K)), Cut V θ F →
      (∀ n ∈ F, Rough w n ∧ y ≤ absNorm n ∧ absNorm n < 2 * y) →
      rsum F ≤ C * θ / log v + C' * nm V ^ deg K * (v : ℝ) ^ kap K * (y : ℝ) ^ (-(1 / deg K : ℝ)) := by
  obtain ⟨Cs, hCs, hsieve⟩ := cube_sieve K
  obtain ⟨Cn, hCn, hnorm⟩ := nm_small_le K
  obtain ⟨c, _, hc, _, hH⟩ := rsum_idealsLE_bounds K
  have hd := deg_pos K
  set S0 := idealsLE K ⌈Cn⌉₊
  have hS0 : ∀ s ∈ S0, s ≠ 0 := fun s hs => (mem_idealsLE.1 hs).1
  have hpf : ∀ (n : Ideal (𝓞 K)), ∀ q ∈ pf n, Prime q := fun n q hq => prime_of_mem_pf hq
  set A1 : ℝ := ∑ s ∈ S0, eu (pf s) / nm s
  set A2 : ℝ := ∑ s ∈ S0, nm s ^ deg K
  have hA1 : 0 ≤ A1 := sum_nonneg fun s hs => div_nonneg (eu_pos (hpf s)).le (nm_nonneg s)
  have hA2 : 0 ≤ A2 := sum_nonneg fun s _ => pow_nonneg (nm_nonneg s) _
  refine ⟨4 * 3 ^ deg K / c * (A1 + 1), 2 * 3 ^ deg K * Cs * (A2 + 1), by positivity,
    by positivity, fun V θ hV hθ v w y hv hvw hy F hcut hF => ?_⟩
  obtain ⟨hlv2, hlv1⟩ := log_pred_ge hv
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hV0 := nm_nonneg V
  -- the cube
  set r0 := iroot (deg K) (2 * y)
  set L := 2 * r0 + 1
  have hr0 : 1 ≤ r0 := one_le_iroot _ (by omega)
  have hLd : (L : ℝ) ^ deg K ≤ 2 * 3 ^ deg K * y := by
    have : L ^ deg K ≤ 2 * 3 ^ deg K * y := by
      calc L ^ deg K ≤ (3 * r0) ^ deg K := Nat.pow_le_pow_left (by omega) _
        _ = 3 ^ deg K * r0 ^ deg K := mul_pow _ _ _
        _ ≤ 3 ^ deg K * (2 * y) := Nat.mul_le_mul_left _ (iroot_pow_le hd _)
        _ = _ := by ring
    exact_mod_cast this
  set τ : ℝ := (y : ℝ) ^ (-(1 / deg K : ℝ)) with hτ
  have hτ0 : 0 < τ := rpow_pos_of_pos (by linarith) _
  have hLd1 : (L : ℝ) ^ (deg K - 1) ≤ 2 * 3 ^ deg K * y * τ := by
    have hL0 : (0 : ℝ) < L := by positivity
    have hroot : (y : ℝ) ^ (1 / deg K : ℝ) ≤ L := by
      have : (y : ℝ) ≤ (L : ℝ) ^ deg K := by
        exact_mod_cast (show y ≤ L ^ deg K from (Nat.le_mul_of_pos_left y two_pos).trans
          ((lt_iroot_succ_pow hd _).le.trans (Nat.pow_le_pow_left (by omega) _)))
      calc (y : ℝ) ^ (1 / deg K : ℝ) ≤ ((L : ℝ) ^ deg K) ^ (1 / deg K : ℝ) :=
            rpow_le_rpow (by linarith) this (by positivity)
        _ = L := by rw [one_div, pow_rpow_inv_natCast hL0.le hd.ne']
    have : (L : ℝ) ^ (deg K - 1) * L = (L : ℝ) ^ deg K := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hτ, rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hroot (by positivity)).trans (this.le.trans hLd)
  -- cofactors are bounded
  have hcof : ∀ n ∈ F, cof n ∈ S0 := fun n hn => by
    have hn0 := (hF n hn).1.1
    obtain ⟨_, hsm, he⟩ := rep_spec hn0
    have h1 := hnorm _ _ hsm
    rw [he, nm_mul] at h1
    have h2 : ((iroot (deg K) (absNorm n) : ℕ) : ℝ) ^ deg K ≤ nm n := by
      unfold nm; exact_mod_cast iroot_pow_le hd _
    have h3 : nm (cof n) ≤ Cn := le_of_mul_le_mul_left
      (by linarith [mul_le_mul_of_nonneg_left h2 hCn.le]) (nm_pos hn0)
    exact mem_idealsLE.2 ⟨cof_ne_zero hn0, Nat.cast_le.1 (h3.trans (Nat.le_ceil Cn))⟩
  -- one cofactor
  set M1 : ℝ := θ * (2 * 3 ^ deg K * y) / (c / 2 * log v)
  set M2 : ℝ := Cs * nm V ^ deg K * (v : ℝ) ^ kap K * (2 * 3 ^ deg K * y * τ)
  have hone : ∀ s ∈ S0, (#{n ∈ F | cof n = s} : ℝ) ≤
      M1 * (eu (pf s) / nm s) + M2 * nm s ^ deg K := by
    intro s hs
    have hs0 := hS0 s hs
    obtain ⟨R, hR, hRθ, hcov⟩ := hcut s hs0
    set Fs := {n ∈ F | cof n = s}
    have hFs : ∀ n ∈ Fs, n ∈ F ∧ span {rep n} = n * s := fun n hn => by
      rw [mem_filter] at hn
      exact ⟨hn.1, hn.2 ▸ (rep_spec (hF n hn.1).1.1).2.2⟩
    have hco : ∀ n ∈ Fs, coord r0 (rep n) ∈ cube K L ∧
        pt (fun _ => -(r0 : ℤ)) (coord r0 (rep n)) = rep n := fun n hn => by
      obtain ⟨hnF, _⟩ := hFs n hn
      exact coord_spec fun i => ((rep_spec (hF n hnF).1.1).2.1 i).trans
        (by exact_mod_cast iroot_mono hd (hF n hnF).2.2.le)
    set W := pf V ∪ pf s
    have hW : ∀ q ∈ W, Prime q := fun q hq =>
      (mem_union.1 hq).elim prime_of_mem_pf prime_of_mem_pf
    have hsub : pf (s * V) ⊆ W := fun q hq => by
      obtain ⟨h1, h2, _⟩ := mem_pf.1 hq
      exact (h1.dvd_or_dvd h2).elim (fun h => mem_union_right _ (mem_pf.2 ⟨h1, h, hs0⟩))
        fun h => mem_union_left _ (mem_pf.2 ⟨h1, h, hV⟩)
    have hz : 1 ≤ v - 1 := by omega
    have key := hsieve (s * V) R W (fun _ => -(r0 : ℤ)) L (v - 1) (mul_ne_zero hs0 hV) hR hsub
      (by omega) hz (Fs.image fun n => coord r0 (rep n)) ?_ ?_
    · rw [card_image_of_injOn, nm_mul] at key
      · refine key.trans (add_le_add ?_ ?_)
        · refine (main_term hθ (eu_pos (hpf V)) (eu_pos (hpf s))
            (eu_union_le (hpf V) (hpf s)) (nm_pos hV) (nm_pos hs0) (by positivity)
            (gsum_pos W hz) (half_pos hc) (lv := log v) (by linarith) hRθ (rsum_le_eu_mul_gsum hW _)
            ?_).trans ?_
          · refine le_trans ?_ (hH _ hz).1
            nlinarith
          · have := (eu_pos (hpf s)).le
            have := nm_nonneg s
            simp only [M1]; gcongr
        · have hzz : ((v - 1 : ℕ) : ℝ) ≤ v := by exact_mod_cast Nat.sub_le v 1
          have := nm_nonneg s
          calc _ ≤ Cs * (nm s * nm V) ^ deg K * (v : ℝ) ^ kap K * (2 * 3 ^ deg K * y * τ) := by
                gcongr
            _ = _ := by simp only [M2]; ring
      · intro a ha b hb e
        have e' : rep a = rep b := by
          rw [← (hco a ha).2, ← (hco b hb).2]; exact congrArg _ e
        have := (hFs a ha).2
        rw [e', (hFs b hb).2] at this
        exact (mul_right_cancel₀ hs0 this).symm
    · intro x hx
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
      exact (hco n hn).1
    · intro x hx
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
      obtain ⟨hnF, he⟩ := hFs n hn
      rw [(hco n hn).2]
      refine ⟨hcov n hnF _ he, fun q hq hqW hqz hmem => ?_⟩
      rw [← dvd_span_singleton, he] at hmem
      rcases hq.dvd_or_dvd hmem with h | h
      · have := (hF n hnF).1.2 q hq h
        have : absNorm q < w := by omega
        exact absurd ‹(w : ℝ) ≤ nm q› (not_le.2 (by unfold nm; exact_mod_cast this))
      · exact hqW (mem_union_right _ (mem_pf.2 ⟨hq, h, hs0⟩))
  have hcard : (#F : ℝ) ≤ M1 * A1 + M2 * A2 := by
    rw [card_eq_sum_card_fiberwise hcof, Nat.cast_sum]
    simp only [A1, A2, mul_sum, ← sum_add_distrib]
    exact sum_le_sum hone
  have hsum : rsum F ≤ #F / y := by
    rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun n hn => one_div_le_one_div_of_le (by linarith)
      (by unfold nm; exact_mod_cast (hF n hn).2.1)
  refine hsum.trans ?_
  rw [div_le_iff₀ (by linarith)]
  refine hcard.trans ?_
  have hlv0 : 0 < log v := by linarith
  have e : (4 * 3 ^ deg K / c * (A1 + 1) * θ / log v +
      2 * 3 ^ deg K * Cs * (A2 + 1) * nm V ^ deg K * (v : ℝ) ^ kap K * τ) * y =
      M1 * (A1 + 1) + M2 * (A2 + 1) := by
    simp only [M1, M2]; field_simp; ring
  rw [e]
  have : 0 ≤ M1 := by positivity
  have : 0 ≤ M2 := by positivity
  linarith

end

end QuaternionKernel.Ideals
