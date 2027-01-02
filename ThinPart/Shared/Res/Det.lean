/-
Original code: Peter W. Murphy, The Boundaries of Class (2026),
https://github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Adapted from modules of an earlier Lean development on quaternion groups from the same proof search
-- (after github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache-2.0).
-- Changes: module and namespace names, adaptation to the setting of this proof.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.Shared.Res.Frob

@[expose] public section

set_option linter.all false

/-!
# The determinant method bounds the mass of a nontrivial Frobenius class
-/

set_option autoImplicit false
set_option linter.all false

noncomputable section

namespace Shared.Res

open Finset Real Module NumberField Dt
open Ideal (absNorm span)
open scoped Classical

/-! ### Elementary sums -/

theorem cum_inv_le (N : ℕ) : cum (fun n => 1 / (n : ℝ)) N ≤ 1 + log N := by
  induction N with
  | zero => simp [cum]
  | succ N ih =>
    rcases N.eq_zero_or_pos with rfl | hN
    · simp [cum]
    rw [cum_succ]
    have h0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have := one_sub_inv_le_log_of_pos (div_pos h1 h0)
    rw [log_div h1.ne' h0.ne', inv_div] at this
    have e : 1 - (N : ℝ) / ((N + 1 : ℕ) : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by
      field_simp; push_cast; ring
    linarith

/-- A crude bound for the mass up to `M`. -/
theorem mass_le_crude {c : ℝ} {f : ℕ → ℝ} (hc : 0 ≤ c) (h : Wt c f) {M : ℝ} (hM : 1 ≤ M)
    (hf : ∀ n : ℕ, 0 < f n → (n : ℝ) ≤ M) (N : ℕ) :
    cum (fun n => f n / n) N ≤ c * log M * (1 + log M) := by
  have hl := log_nonneg hM
  have : cum (fun n => f n / n) N ≤ c * log M * cum (fun n => 1 / (n : ℝ)) (min N ⌊M⌋₊) := by
    rw [cum, cum, mul_sum, ← sum_filter_of_ne (p := fun n => n ≤ ⌊M⌋₊) fun n _ hn => ?_]
    · rw [show (Icc 1 N).filter (· ≤ ⌊M⌋₊) = Icc 1 (min N ⌊M⌋₊) by
        ext n; simp only [mem_filter, mem_Icc]; omega]
      refine sum_le_sum fun n hn => ?_
      rw [mul_one_div]
      refine div_le_div_of_nonneg_right ((h n).2.trans (mul_le_mul_of_nonneg_left ?_ hc))
        (Nat.cast_nonneg _)
      obtain ⟨h1, h2⟩ := mem_Icc.1 hn
      exact log_le_log (Nat.cast_pos.2 h1) ((Nat.le_floor_iff (by linarith)).1 (h2.trans
        (min_le_right _ _)))
    · by_contra h'
      have : f n = 0 := (h n).1.eq_or_lt.elim Eq.symm fun h0 => absurd (Nat.le_floor (hf n h0)) h'
      simp [this] at hn
  refine this.trans (mul_le_mul_of_nonneg_left ((cum_inv_le _).trans ?_) (mul_nonneg hc hl))
  refine add_le_add_right ?_ _
  rcases (min N ⌊M⌋₊).eq_zero_or_pos with h0 | h0
  · rwa [h0, Nat.cast_zero, log_zero]
  · exact log_le_log (Nat.cast_pos.2 h0) ((Nat.le_floor_iff (by linarith)).1 (min_le_right _ _))

theorem cum_le_cheb {c : ℝ} {f : ℕ → ℝ} (hc : 0 ≤ c) (h : Wt c f)
    (hf : ∀ n, ¬ n.Prime → f n = 0) (N : ℕ) : cum f N ≤ 2 * c * N := by
  have h1 : cum f N ≤ c * Chebyshev.theta N := by
    rw [Chebyshev.theta, Nat.floor_natCast, mul_sum, sum_filter, cum]
    refine sum_le_sum fun n _ => ?_
    split_ifs with hp
    · exact (h n).2
    · rw [hf n hp]
  have h4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith [log_two_lt_d9]
  have := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) N)).trans
    (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg N))
  linarith [mul_le_mul_of_nonneg_left this hc]

/-! ### Arithmetic of the determinant -/

theorem div_term {p R S : ℕ} (hp : 0 < p) (hR : 0 < R) {a w : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hw : 0 ≤ w) (hS : 1 ≤ a * S) (hpR : (R : ℝ) ≤ a * S * p) :
    (S : ℝ) * R ^ 2 * ((1 - a) * (w / p) - w / R) ≤ 2 * ((Hsum R S p : ℝ) * w) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h := two_mul_sum_hgt_ge p R S hp
  rw [show (∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ)) = Hsum R S p by
    rw [Hsum, Nat.cast_sum]] at h
  have key : (S : ℝ) * R ^ 2 * ((1 - a) * (1 / p) - 1 / R) ≤
      (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) := by
    have e1 : (S : ℝ) * R ^ 2 * ((1 - a) * (1 / p) - 1 / R) =
        S * R ^ 2 / p - S * R - a * S * (R ^ 2 / p) := by field_simp; ring
    have e2 : (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) =
        S * R ^ 2 / p - S * R - (R / (3 * p) + 1 / 2) * (R ^ 2 / p) := by field_simp; ring
    rw [e1, e2]
    have : (R : ℝ) / (3 * p) ≤ a * S / 3 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_right (show (R : ℝ) / (3 * p) + 1 / 2 ≤ a * S by linarith)
      (show (0 : ℝ) ≤ R ^ 2 / p by positivity)
    linarith
  have := mul_le_mul_of_nonneg_right (key.trans h) hw
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

theorem det_arith {d r s l u e a I D θ : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (ha1 : a ≤ 1 / 4)
    (hs : 1 ≤ s) (hsr : d * s ≤ a * r) (hr : d ≤ a * r) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (he : 0 ≤ e) (hue : d * u ≤ l + e) (hI : 0 ≤ I) (hθ : θ ≤ 2 * d * r)
    (h1 : s * r ^ 2 * ((1 - a) * I - θ / r) ≤ 2 * D)
    (h2 : D ≤ d * (r * s * ((s + 2) * l + (r + s) / 2 * u))) :
    I ≤ (1 + 16 * a) * l + 2 * e + 4 * d := by
  have hd0 : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by
    by_contra h; push Not at h; nlinarith
  have hsr' : s ≤ a * r := le_trans (le_mul_of_one_le_left hs0.le hd) hsr
  have h3 : 2 * (d * ((s + 2) * l + (r + s) / 2 * u)) ≤
      r * (6 * a * l + (1 + a) * (d * u)) := by
    have b1 := mul_le_mul_of_nonneg_right (show 2 * (d * (s + 2)) ≤ r * (6 * a) by linarith) hl
    have b2 := mul_le_mul_of_nonneg_right hsr' (mul_nonneg hd0.le hu)
    linarith
  have h4 : s * r ^ 2 * ((1 - a) * I - θ / r) ≤ s * r ^ 2 * (6 * a * l + (1 + a) * (d * u)) := by
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hr0.le hs0.le)
    linarith
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  have h6 : θ / r ≤ 2 * d := by rw [div_le_iff₀ hr0]; linarith
  have h7 := mul_le_mul_of_nonneg_left hue (show 0 ≤ 1 + a by linarith)
  have h8 : 0 < 1 - a := by linarith
  refine le_of_mul_le_mul_left ?_ h8
  have c1 : 6 * a + (1 + a) ≤ (1 - a) * (1 + 16 * a) := by nlinarith
  have c2 := mul_le_mul_of_nonneg_right c1 hl
  have c3 := mul_le_mul_of_nonneg_right (show 1 + a ≤ (1 - a) * 2 by linarith) he
  have c4 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (1 - a) * 4 by linarith) hd0.le
  linarith

/-! ### Nodes -/

variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [Algebra F L]

theorem ab_smul (g : L ≃ₐ[F] L) (v : InfinitePlace L) (x : 𝓞 L) :
    ab v (g • x) = ab (v.comap (g : L →+* L)) x := rfl

theorem smul_ne {θ : 𝓞 L} (hθ : IntermediateField.adjoin ℚ {(θ : L)} = ⊤) {g : L ≃ₐ[F] L}
    (hg : g ≠ 1) : g • θ - θ ≠ 0 := fun h => by
  have h1 : g (θ : L) = θ := congrArg (fun x : 𝓞 L => (x : L)) (sub_eq_zero.1 h)
  have h2 : ((g : L →+* L).toRatAlgHom) = AlgHom.id ℚ L :=
    AlgHom.ext_of_adjoin_eq_top (by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic _), hθ]; rfl) (by simpa using h1)
  exact hg (AlgEquiv.ext fun x => DFunLike.congr_fun h2 x)

/-- The node with coordinates `a`. -/
def node (θ : 𝓞 L) {T : ℕ} (a : Fin (finrank ℚ L) → Fin T) : 𝓞 L :=
  ∑ i, ((a i : ℕ) : 𝓞 L) * θ ^ (i : ℕ)

theorem node_inj {θ : 𝓞 L} (hθ : IntermediateField.adjoin ℚ {(θ : L)} = ⊤) {T : ℕ} :
    Function.Injective (node θ (T := T)) := fun a b h => by
  have hdeg : (minpoly ℚ (θ : L)).natDegree = finrank ℚ L := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), hθ,
      IntermediateField.finrank_top']
  have hli : LinearIndependent ℚ fun i : Fin (finrank ℚ L) => (θ : L) ^ (i : ℕ) :=
    (linearIndependent_pow (K := ℚ) (θ : L)).comp (Fin.cast hdeg.symm) (Fin.cast_injective _)
  have := Fintype.linearIndependent_iff.1 hli (fun i => ((a i : ℕ) : ℚ) - (b i : ℕ)) (by
    have h' := congrArg (algebraMap (𝓞 L) L) h
    simp only [node, map_sum, map_mul, map_pow, map_natCast] at h'
    simp only [sub_smul, sum_sub_distrib, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    exact sub_eq_zero.2 h')
  funext i
  exact Fin.ext (by exact_mod_cast sub_eq_zero.1 (this i))

theorem ab_node_le {θ : 𝓞 L} {W : ℝ} (hW : 1 ≤ W) (hθ : ∀ v, ab v θ ≤ W) {T : ℕ}
    (a : Fin (finrank ℚ L) → Fin T) (v : InfinitePlace L) :
    ab v (node θ a) ≤ T * (finrank ℚ L * W ^ finrank ℚ L) := by
  refine (ab_sum_le v _ _).trans ?_
  have : ∀ i ∈ (univ : Finset (Fin (finrank ℚ L))),
      ab v (((a i : ℕ) : 𝓞 L) * θ ^ (i : ℕ)) ≤ T * W ^ finrank ℚ L := fun i _ => by
    rw [ab_mul, ab_natCast, ab_pow]
    exact mul_le_mul (Nat.cast_le.2 (a i).isLt.le) ((pow_le_pow_left₀ (ab_nonneg _ _) (hθ v) _).trans
      (pow_le_pow_right₀ hW i.isLt.le)) (pow_nonneg (ab_nonneg _ _) _) (Nat.cast_nonneg _)
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### The good part of the weight -/

/-- The weight away from the primes dividing the norm of `δ`. -/
def gw (g : L ≃ₐ[F] L) (δ : 𝓞 L) (p : ℕ) : ℝ :=
  if p ∣ absNorm (span {δ}) then 0 else fw g p

/-- The weight at the primes dividing the norm of `δ`. -/
def bw (g : L ≃ₐ[F] L) (δ : 𝓞 L) (p : ℕ) : ℝ :=
  if p ∣ absNorm (span {δ}) then fw g p else 0

theorem fw_eq (g : L ≃ₐ[F] L) (δ : 𝓞 L) : fw g = fun p => gw g δ p + bw g δ p := by
  funext p; unfold gw bw; split_ifs <;> simp

theorem wt_gw (g : L ≃ₐ[F] L) (δ : 𝓞 L) : Wt (finrank ℚ L) (gw g δ) := fun p => by
  unfold gw; split_ifs
  · exact ⟨le_rfl, (wt_fw g p).1.trans (wt_fw g p).2⟩
  · exact wt_fw g p

theorem wt_bw (g : L ≃ₐ[F] L) (δ : 𝓞 L) : Wt (finrank ℚ L) (bw g δ) := fun p => by
  unfold bw; split_ifs
  · exact wt_fw g p
  · exact ⟨le_rfl, (wt_fw g p).1.trans (wt_fw g p).2⟩

theorem fw_of_not_prime (g : L ≃ₐ[F] L) {p : ℕ} (hp : ¬ p.Prime) : fw g p = 0 := by
  simp [fw, fset, hp]

theorem mass_bw_le (g : L ≃ₐ[F] L) {δ : 𝓞 L} (hδ : δ ≠ 0) (N : ℕ) :
    cum (fun n => bw g δ n / n) N ≤ finrank ℚ L * log (nm δ) := by
  have hM : absNorm (span {δ}) ≠ 0 := by simpa using hδ
  set M := absNorm (span {δ})
  calc cum (fun n => bw g δ n / n) N
      ≤ ∑ n ∈ Icc 1 N, if n ∈ M.primeFactors then finrank ℚ L * log n else 0 := by
        refine sum_le_sum fun n hn => ?_
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
        refine (div_le_self ((wt_bw g δ n).1) h1).trans ?_
        unfold bw
        by_cases hp : n.Prime
        · simp only [Nat.mem_primeFactors, hp, true_and, ne_eq, hM, not_false_eq_true, and_true]
          split_ifs
          · exact (wt_fw g n).2
          · exact le_rfl
        · rw [fw_of_not_prime g hp, ite_self]
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
          · exact le_rfl
    _ ≤ ∑ n ∈ M.primeFactors, finrank ℚ L * log n := by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun n hn => (mem_filter.1 hn).2) fun _ _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
    _ ≤ _ := by
        rw [← mul_sum, ← log_prod fun n hn => Nat.cast_ne_zero.2
          (Nat.prime_of_mem_primeFactors hn).ne_zero, ← Nat.cast_prod]
        refine mul_le_mul_of_nonneg_left (log_le_log ?_ ?_) (Nat.cast_nonneg _)
        · exact Nat.cast_pos.2 (prod_pos fun n hn => (Nat.prime_of_mem_primeFactors hn).pos)
        · exact Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) M.prod_primeFactors_dvd)

theorem sq_le_absNorm {g : L ≃ₐ[F] L} {θ : 𝓞 L} {p : ℕ} {Q : Ideal (𝓞 L)} (h : Q ∈ fset g p)
    (hd : ¬ p ∣ absNorm (span {g • θ - θ})) : p ^ 2 ≤ absNorm Q := by
  obtain ⟨hp, hQ, hF⟩ := mem_fset.1 h
  obtain ⟨f, hf, e⟩ := exists_absNorm_eq hp hQ
  rw [e]
  refine Nat.pow_le_pow_right hp.pos ?_
  by_contra h2
  obtain rfl : f = 1 := by omega
  rw [pow_one] at e
  refine hd (e ▸ map_dvd absNorm (Ideal.dvd_span_singleton.2 ?_))
  convert Q.sub_mem (pow_sub_self_mem (prime_of_mem_above hQ) hp e θ) (hF θ) using 1
  ring

theorem eq_of_mem_above {p q : ℕ} {Q : Ideal (𝓞 L)} (hp : p.Prime) (hq : q.Prime)
    (h1 : Q ∈ above L p) (h2 : Q ∈ above L q) : p = q := by
  obtain ⟨f, hf, e⟩ := exists_absNorm_eq hp h1
  obtain ⟨f', -, e'⟩ := exists_absNorm_eq hq h2
  exact (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow (e' ▸ e ▸ dvd_pow_self p hf.ne'))

/-! ### The bound -/

/-- The comparison for a given minor. -/
theorem mass_le_of_minor {ι : Type*} {g : L ≃ₐ[F] L} {f : ℕ → ℝ} {R S : ℕ} {x : ι → 𝓞 L}
    {U e a : ℝ} (hU : 1 ≤ U) (hx : ∀ i v, ab v (x i) ≤ U) (ha : 0 < a) (ha1 : a ≤ 1 / 4)
    (hS : 1 ≤ a * S) (hSR : (finrank ℚ L : ℝ) * S ≤ a * R) (hR : (finrank ℚ L : ℝ) ≤ a * R)
    (he : 0 ≤ e) (hue : finrank ℚ L * log U ≤ log R + e)
    (hf : Wt (finrank ℚ L) f) (hfg : ∀ p, f p = 0 ∨ f p = fw g p)
    (hfp : ∀ p, 0 < f p → (R : ℝ) ≤ a * S * p)
    {φ : Fin R × Fin S → ι × Fin S} (hφ : minor' R S x (fun i => g • x i) φ ≠ 0) :
    cum (fun n => f n / n) R ≤ (1 + 16 * a) * log R + 2 * e + 4 * finrank ℚ L := by
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.2 finrank_pos
  have hS1 : (1 : ℝ) ≤ S := by nlinarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hR0 : (0 : ℝ) < R := by nlinarith
  have hR1 : 1 ≤ R := by exact_mod_cast hR0
  have hSR' : S ≤ R := by
    have : (S : ℝ) ≤ R := by nlinarith
    exact_mod_cast this
  have hsize := log_nm_minor_le hR1 hSR' hU hx (w := fun i => g • x i) (fun i v => (ab_smul g v (x i)).trans_le (hx i _)) hφ
  have hI : span {minor' R S x (fun i => g • x i) φ} ≠ ⊥ := by simpa using hφ
  set P := ((Icc 1 R).filter fun p => 0 < f p).sigma (fset g)
  have hP : ∀ y ∈ P, y.1.Prime ∧ y.2 ∈ above L y.1 ∧ Frob g y.1 y.2 := fun y hy =>
    mem_fset.1 (mem_sigma.1 hy).2
  have hdiv := sum_log_le_of_pow_dvd P (fun y => y.2) (fun y => Hsum R S y.1) hI
    (fun y hy z hz hyz => by
      obtain ⟨p, Q⟩ := y
      obtain ⟨q, Q'⟩ := z
      obtain rfl : Q = Q' := hyz
      obtain rfl := eq_of_mem_above (hP _ hy).1 (hP _ hz).1 (hP _ hy).2.1 (hP _ hz).2.1
      rfl) fun y hy => ⟨prime_of_mem_above (hP y hy).2.1, Ideal.dvd_span_singleton.2
        (minor_mem_pow R S x _ (hP y hy).1.pos ((mem_above (hP y hy).1.ne_zero).1
          (hP y hy).2.1).2 (fun i => (hP y hy).2.2 _) φ)⟩
  rw [sum_sigma] at hdiv
  have hterm : ∀ p ∈ Icc 1 R, (S : ℝ) * R ^ 2 * ((1 - a) * (f p / p) - f p / R) ≤
      2 * (if 0 < f p then ∑ Q ∈ fset g p, (Hsum R S p : ℝ) * log (absNorm Q) else 0) :=
    fun p hp => by
      split_ifs with h0
      · rw [← mul_sum]
        have := div_term (mem_Icc.1 hp).1 hR1 ha (by linarith) h0.le hS (hfp p h0)
        rcases hfg p with h | h
        · exact absurd h h0.ne'
        · rwa [h] at this ⊢
      · rw [(eq_of_le_of_not_lt (hf p).1 h0).symm]; simp
  have hsum := sum_le_sum hterm
  rw [← mul_sum, ← mul_sum, ← sum_filter, sum_sub_distrib, ← mul_sum, ← sum_div] at hsum
  refine det_arith hd ha ha1 hS1 hSR hR (log_natCast_nonneg _) (log_nonneg hU) he hue
    (sum_nonneg fun n _ => div_nonneg (hf n).1 (Nat.cast_nonneg _))
    (cum_le_cheb (Nat.cast_nonneg _) hf (fun n hn => ?_) R) (hsum.trans ?_) hsize
  · rcases hfg n with h | h
    · exact h
    · rw [h, fw_of_not_prime g hn]
  · exact mul_le_mul_of_nonneg_left hdiv zero_le_two

end Shared.Res
end
