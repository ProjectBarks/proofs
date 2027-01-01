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

-- Adapted from the Lean development for quaternion division algebras cited in README.md.
-- Follows the argument of CubicKernel/Zeta/Det/Main.lean (after github.com/DrMurphyIsIn/boundaries-of-class,
-- commit d7d82c36, Apache-2.0) and reuses its lemmas. Changes: ideals of a number field, norms,
-- and parameters depending on the degree.
-- This file was also given a `module` header and its declarations were made public.

public import CubicKernel.Base
public import CubicKernel.Zeta.Split

@[expose] public section

/-!
# The determinant method bounds the mass of inert primes
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicKernel.Arith.Zeta

open NumberField Module Finset Ideal Real CubicKernel.Arith.Zeta.Det

variable {L : Type*} [Field L] [NumberField L] {ι : Type*}

/-- A maximal minor of the derivative matrix. -/
def minor' (R S : ℕ) (x w : ι → 𝓞 L) (f : Fin R × Fin S → ι × Fin S) : 𝓞 L :=
  ((derivMatrix R S S x w).submatrix id f).det

theorem le_val {Q I : Ideal (𝓞 L)} (hQ : Prime Q) (hI : I ≠ ⊥) {h : ℕ} (hd : Q ^ h ∣ I) :
    h ≤ val Q I := by
  obtain ⟨J, rfl⟩ := hd
  have hJ : J ≠ ⊥ := right_ne_zero_of_mul hI
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    rw [pow_succ', mul_assoc, val_mul hQ (mul_ne_zero (pow_ne_zero _ hQ.ne_zero) hJ)]
    exact Nat.succ_le_succ (ih (mul_ne_zero (pow_ne_zero _ hQ.ne_zero) hJ))

/-- Several prime powers dividing one ideal. -/
theorem sum_log_le_of_pow_dvd {α : Type*} (P : Finset α) (Q : α → Ideal (𝓞 L)) (e : α → ℕ)
    {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) (hinj : Set.InjOn Q P)
    (h : ∀ a ∈ P, Prime (Q a) ∧ Q a ^ e a ∣ I) :
    ∑ a ∈ P, (e a : ℝ) * log (N (Q a)) ≤ log (N I) := by
  classical
  rw [log_N_eq_sum hI, sum_multiset_map_count]
  calc _ ≤ ∑ a ∈ P, ((val (Q a) I : ℕ) : ℝ) * log (N (Q a)) := sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_val (h a ha).1 hI (h a ha).2))
          (log_N_nonneg _)
    _ = ∑ q ∈ P.image Q, ((val q I : ℕ) : ℝ) * log (N q) :=
        (sum_image (f := fun q => ((val q I : ℕ) : ℝ) * log (N q)) hinj).symm
    _ ≤ ∑ q ∈ P.image Q ∪ (fac I).toFinset, ((val q I : ℕ) : ℝ) * log (N q) :=
        sum_le_sum_of_subset_of_nonneg subset_union_left fun q _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (log_N_nonneg q)
    _ = _ := by
        rw [← sum_subset subset_union_right fun q _ hq => by
          rw [val, Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.2 hq)]; simp]
        exact sum_congr rfl fun q _ => by rw [nsmul_eq_mul]; rfl

/-! ### Size -/

theorem ab_entry_le {R S : ℕ} {x w : ι → 𝓞 L} {U : ℝ} (hU : 1 ≤ U) (v : InfinitePlace L)
    (hx : ∀ i, ab v (x i) ≤ U) (hw : ∀ i, ab v (w i) ≤ U) (i : Fin R × Fin S) (j : ι × Fin S) :
    ab v (derivMatrix R S S x w i j) ≤ (R : ℝ) ^ S * U ^ ((i.1 : ℕ) + i.2) := by
  obtain ⟨r, s⟩ := i
  obtain ⟨a, t⟩ := j
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast r.pos
  unfold derivMatrix
  simp only [ab_mul, ab_pow, ab_natCast]
  rw [mul_assoc]
  have hd : (((r : ℕ).descFactorial t : ℕ) : ℝ) ≤ (R : ℝ) ^ S := by
    exact_mod_cast ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left r.isLt.le _)).trans
      (Nat.pow_le_pow_right r.pos t.isLt.le)
  refine mul_le_mul hd ?_ (mul_nonneg (pow_nonneg (ab_nonneg _ _) _)
    (pow_nonneg (ab_nonneg _ _) _)) (by positivity)
  calc _ ≤ U ^ ((r : ℕ) - t) * U ^ (s : ℕ) :=
        mul_le_mul (pow_le_pow_left₀ (ab_nonneg _ _) (hx a) _)
          (pow_le_pow_left₀ (ab_nonneg _ _) (hw a) _) (pow_nonneg (ab_nonneg _ _) _)
          (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hU (by omega)

/-- The size of a minor at one place. -/
theorem ab_minor_le {R S : ℕ} (hSR : S ≤ R) {x w : ι → 𝓞 L} {U : ℝ} (hU : 1 ≤ U)
    (v : InfinitePlace L) (hx : ∀ i, ab v (x i) ≤ U) (hw : ∀ i, ab v (w i) ≤ U)
    (f : Fin R × Fin S → ι × Fin S) :
    ab v (minor' R S x w f) ≤ (R : ℝ) ^ ((S + 2) * (R * S)) *
      U ^ ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) := by
  have h := Size.norm_det_le_factorial_mul_prod
    ((emb v).mapMatrix ((derivMatrix R S S x w).submatrix id f))
    (fun i => (R : ℝ) ^ S * U ^ ((i.1 : ℕ) + i.2)) fun i j => by
      change ‖emb v (derivMatrix R S S x w i (f j))‖ ≤ _
      rw [norm_emb]; exact ab_entry_le hU v hx hw i (f j)
  have hcard : Fintype.card (Fin R × Fin S) = R * S := by simp
  rw [hcard, ← RingHom.map_det, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, ← pow_mul,
    card_univ, hcard] at h
  change ‖emb v (minor' R S x w f)‖ ≤ _ at h
  rw [norm_emb] at h
  refine h.trans ?_
  rw [← mul_assoc, add_mul, pow_add, mul_comm ((R : ℝ) ^ (S * (R * S)))]
  gcongr
  have : (R * S).factorial ≤ R ^ (2 * (R * S)) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by
      rw [sq]; exact Nat.mul_le_mul_left _ hSR) _)
  exact_mod_cast this

theorem log_nm_minor_le {R S : ℕ} (hR : 1 ≤ R) (hSR : S ≤ R) {x w : ι → 𝓞 L} {U : ℝ}
    (hU : 1 ≤ U) (hx : ∀ i v, ab v (x i) ≤ U) (hw : ∀ i v, ab v (w i) ≤ U)
    {f : Fin R × Fin S → ι × Fin S} (hf : minor' R S x w f ≠ 0) :
    log (nm (minor' R S x w f)) ≤ finrank ℚ L * ((R : ℝ) * S *
      ((S + 2) * log R + (R + S) / 2 * log U)) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 := nm_le_pow fun v => ab_minor_le hSR hU v (fun i => hx i v) (fun i => hw i v) f
  have h2 := log_le_log (one_pos.trans_le (one_le_nm hf)) h1
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hE : 2 * ((∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤ R * S * (R + S) := by
    exact_mod_cast two_mul_sum_rows R S
  have := mul_le_mul_of_nonneg_right hE (log_nonneg hU)
  push_cast at this ⊢
  linarith

/-! ### Nonvanishing -/

theorem exists_minor_ne_zero [Fintype ι] {R S : ℕ} (hR : R.Prime) (hSR : S ≤ R)
    (hcard : R ≤ Fintype.card ι) {x w : ι → 𝓞 L} {Q : Ideal (𝓞 L)} (hQ : Prime Q)
    (hpQ : (R : 𝓞 L) ∈ Q) (hfrob : ∀ i, x i ^ R - w i ∈ Q)
    (hinj : ∀ i j, x i - x j ∈ Q → i = j) : ∃ f, minor' R S x w f ≠ 0 := by
  have := isMaximal_of_prime hQ
  have := charP_quot hR hpQ
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let φ := Ideal.Quotient.mk Q
  have hmap : (derivMatrix R S S x w).map φ =
      derivMatrix R S S (fun i => φ (x i)) (fun i => φ (x i) ^ R) := by
    refine Matrix.ext fun rs zk => ?_
    have : φ (x zk.1) ^ R = φ (w zk.1) := by rw [← map_pow]; exact Ideal.Quotient.eq.2 (hfrob _)
    simp only [Matrix.map_apply, derivMatrix, map_mul, map_pow, map_natCast, this]
  have hLI : LinearIndependent (𝓞 L ⧸ Q) ((derivMatrix R S S x w).map φ).row := by
    rw [hmap]
    exact derivMatrix_rows_linearIndependent R hSR (Nat.mul_le_mul_right _ hcard) _
      fun i j h => hinj i j (Ideal.Quotient.eq.1 h)
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map φ _ hLI
  exact ⟨f, hf⟩

/-! ### Comparison -/

theorem div_term {p R S : ℕ} (hp : 0 < p) (hS : 50 ≤ S) (hR : 0 < R) {c : ℝ}
    (hc : (R : ℝ) ≤ c * S) :
    (S : ℝ) * R ^ 2 * (99 / 100 * (log p / p) - log p / R - c * (log p / (p : ℝ) ^ 2)) ≤
      2 * (Hsum R S p : ℝ) * log p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hS0 : (50 : ℝ) ≤ S := by exact_mod_cast hS
  have hl := log_natCast_nonneg p
  have h := Divisibility.two_mul_sum_hgt_ge p R S hp
  rw [show (∑ i : Fin R × Fin S, (Divisibility.hgt p S i.1 i.2 : ℝ)) = Hsum R S p by
    rw [Hsum, Nat.cast_sum]] at h
  have hc0 : 0 ≤ c := by
    by_contra hn; push Not at hn; nlinarith
  have key : (S : ℝ) * R ^ 2 * (99 / 100 * (1 / p) - 1 / R - c * (1 / (p : ℝ) ^ 2)) ≤
      (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) := by
    have e1 : (S : ℝ) * R ^ 2 * (99 / 100 * (1 / p) - 1 / R - c * (1 / (p : ℝ) ^ 2)) =
        S * R ^ 2 / p - S * R - (S / 100) * (R ^ 2 / p) - c * S * (R ^ 2 / p ^ 2) := by
      field_simp; ring
    have e2 : (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) =
        S * R ^ 2 / p - S * R - (1 / 2) * (R ^ 2 / p) - R / 3 * (R ^ 2 / p ^ 2) := by
      field_simp; ring
    rw [e1, e2]
    have a1 : (1 / 2 : ℝ) * (R ^ 2 / p) ≤ (S / 100) * (R ^ 2 / p) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have a2 : (R : ℝ) / 3 * (R ^ 2 / p ^ 2) ≤ c * S * (R ^ 2 / p ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have := mul_le_mul_of_nonneg_right (key.trans h) hl
  refine le_trans (le_of_eq ?_) this
  ring

theorem det_arith {n r s l u I D θ B c d : ℝ} (hn : 2 ≤ n) (hs : 50 ≤ s) (hsr : 32 * n * s ≤ r)
    (hr : 64 * n ≤ r) (hl : 0 ≤ l) (hu : 0 ≤ u) (hI : 0 ≤ I) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hθ : θ ≤ d * (3 / 2 * r)) (hB : B ≤ d)
    (h1 : s * r ^ 2 * (99 / 100 * I - θ / r - c * B) ≤ D)
    (h2 : D ≤ n * (r * s * ((s + 2) * l + (r + s) / 2 * u))) :
    I ≤ 1 / 10 * l + 11 / 20 * (n * u) + 2 * (3 / 2 + c) * d := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hns : n * s * 32 ≤ r := by linarith
  have h3 : n * ((s + 2) * l + (r + s) / 2 * u) ≤ r * (1 / 16 * l + 17 / 32 * (n * u)) := by
    have a : n * (s + 2) ≤ r / 16 := by linarith
    have b : s ≤ r / 16 := by nlinarith
    have a' := mul_le_mul_of_nonneg_right a hl
    have b' := mul_le_mul_of_nonneg_right b (mul_nonneg (by linarith : 0 ≤ n) hu)
    linarith
  have h4 : s * r ^ 2 * (99 / 100 * I - θ / r - c * B) ≤
      s * r ^ 2 * (1 / 16 * l + 17 / 32 * (n * u)) := by
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hr0.le hs0.le)
    linarith
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  have h6 : θ / r ≤ 3 / 2 * d := by rw [div_le_iff₀ hr0]; linarith
  have h7 := mul_le_mul_of_nonneg_left hB hc
  have h8 : 0 ≤ n * u := mul_nonneg (by linarith) hu
  have h9 : 0 ≤ c * d := mul_nonneg hc hd
  linarith

/-- The number of powers of the conjugate. -/
def Sof (R : ℕ) : ℕ := R / (32 * 4)

/-- The additive constant in the inert mass bound. -/
noncomputable def detC : ℝ := 2 * (3 / 2 + 64 * 4) * 1

/-- `∑ log p / p`. -/
noncomputable def rmass (P : Finset ℕ) : ℝ := ∑ p ∈ P, log p / p

theorem rmass_nonneg (P : Finset ℕ) : 0 ≤ rmass P :=
  sum_nonneg fun p _ => div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

/-- **Inert mass bound.** -/
theorem inert_mass_le (h6 : finrank ℚ L = 6) {R : ℕ} {x w : ι → 𝓞 L} {U : ℝ} (hU : 1 ≤ U)
    (hx : ∀ i v, ab v (x i) ≤ U) (hw : ∀ i v, ab v (w i) ≤ U)
    (hR : 3200 * 4 ≤ R) {f : Fin R × Fin (Sof R) → ι × Fin (Sof R)}
    (hf : minor' R _ x w f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (Q : ℕ → Ideal (𝓞 L))
    (hP : ∀ p ∈ P, Prime (Q p) ∧ p ^ 3 ≤ absNorm (Q p) ∧
      (p : 𝓞 L) ∈ Q p ∧ ∀ i, x i ^ p - w i ∈ Q p) :
    rmass P ≤ 1 / 10 * log R + 11 / 20 * (4 * log U) + detC := by
  have hS : 100 ≤ Sof R := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hSR : 32 * 4 * Sof R ≤ R := Nat.mul_div_le _ _
  have hRS : R ≤ 64 * 4 * Sof R := by
    have := Nat.lt_mul_div_succ R (show 0 < 32 * 4 by omega)
    rw [← Sof] at this
    omega
  generalize Sof R = S at *
  have hSR' : S ≤ R := by omega
  have hR0 : 0 < R := by omega
  have hsize := log_nm_minor_le hR0 hSR' hU hx hw hf
  rw [h6] at hsize
  have hpr : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)
  have hI : span {minor' R S x w f} ≠ ⊥ := by simpa using hf
  have hdiv := sum_log_le_of_pow_dvd P Q (fun p => Hsum R S p) hI (fun a ha b hb hab => by
      have := rp_eq (hP a ha).1 (hpr a ha) (hP a ha).2.2.1
      rw [hab, rp_eq (hP b hb).1 (hpr b hb) (hP b hb).2.2.1] at this
      exact this.symm) fun p hp => ⟨(hP p hp).1, dvd_span_singleton.2
      (minor_mem_pow R S x w (hpr p hp).pos (hP p hp).2.2.1 (hP p hp).2.2.2 f)⟩
  have hterm : ∀ p ∈ P, 3 / 2 * ((S : ℝ) * R ^ 2 * (99 / 100 * (log p / p) - log p / R -
      64 * 4 * (log p / (p : ℝ) ^ 2))) ≤ (Hsum R S p : ℝ) * log (N (Q p)) := fun p hp => by
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (hpr p hp).pos
    have h := div_term (S := S) (c := 64 * 4) (hpr p hp).pos (by omega) hR0
      (by exact_mod_cast hRS)
    have hN : (p : ℝ) ^ 3 ≤ N (Q p) := by rw [N]; exact_mod_cast (hP p hp).2.1
    have hl := log_le_log (by positivity) hN
    rw [log_pow] at hl
    have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Hsum R S p) : (0 : ℝ) ≤ _)
    push_cast at this
    linarith
  have hsum := (sum_le_sum hterm).trans hdiv
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← sum_div] at hsum
  have hθ := (Det.Primes.sum_log_lt_three_halves_mul hPR hR0).le
  have hB := (Det.Primes.sum_log_div_sq_lt_two_thirds hpr).le
  refine det_arith (n := 4) (c := 64 * 4) (d := 1) (by norm_num)
    (by exact_mod_cast (show 50 ≤ S by omega))
    (by exact_mod_cast hSR) (by exact_mod_cast (show 64 * 4 ≤ R by omega))
    (log_natCast_nonneg _) (log_nonneg hU) (rmass_nonneg P) (by norm_num) zero_le_one
    (by linarith) (by linarith) ((le_div_iff₀' (by norm_num : (0:ℝ) < 3/2)).2 hsum) ?_
  push_cast at hsize
  rw [div_le_iff₀ (by norm_num)]
  exact hsize.trans_eq (by ring)

end CubicKernel.Arith.Zeta
