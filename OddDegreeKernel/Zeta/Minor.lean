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

-- Follows the argument of github.com/DrMurphyIsIn/boundaries-of-class,
-- commit d7d82c36, Apache-2.0, and reuses its lemmas. Changes: ideals of a number field, norms,
-- `2 * S` derivatives, and slack scaled by a parameter.
-- This file was also given a `module` header and its declarations were made public.

public import OddDegreeKernel.Zeta.Mertens
public import OddDegreeKernel.Zeta.Rows
public import OddDegreeKernel.Zeta.Nonvan
public import OddDegreeKernel.Zeta.Det.Minor
public import OddDegreeKernel.Zeta.Det.Leibniz
import all OddDegreeKernel.Zeta.Nonvan

/-!
# The determinant method bounds the mass of prime ideals
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Zeta

open NumberField Module Finset Ideal Real CountPart.Zeta.Det

variable {L : Type*} [Field L] [NumberField L] {ι : Type*}

theorem isMaximal_of_prime {q : Ideal (𝓞 L)} (hq : Prime q) : q.IsMaximal :=
  (isPrime_of_prime hq).isMaximal hq.ne_zero

theorem charP_quot {Q : Ideal (𝓞 L)} [Q.IsMaximal] {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 L) ∈ Q) :
    CharP (𝓞 L ⧸ Q) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]; exact h)

theorem absNorm_span_p (p : ℕ) : absNorm (span {(p : 𝓞 L)}) = p ^ finrank ℚ L := by
  rw [absNorm_span_natCast, RingOfIntegers.rank]

theorem rp_eq {q : Ideal (𝓞 L)} (hq : Prime q) {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 L) ∈ q) :
    rp q = p := by
  obtain ⟨f, hf, -, -, hr, he⟩ := rp_spec hq
  have hd := map_dvd absNorm (dvd_span_singleton.2 h)
  rw [absNorm_span_p, he] at hd
  exact (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow ((dvd_pow_self _ hf.ne').trans hd))

theorem prime_of_max {q : Ideal (𝓞 L)} (hq : q.IsMaximal) {y : 𝓞 L} (hy : y ≠ 0) (hm : y ∈ q) :
    Prime q := prime_of_isPrime (fun h => hy (by simpa [h] using hm)) hq.isPrime

theorem exists_prime_above {p : ℕ} (hp : p.Prime) : ∃ q : Ideal (𝓞 L), Prime q ∧ (p : 𝓞 L) ∈ q := by
  have hne : span {(p : 𝓞 L)} ≠ ⊤ := fun e => by
    have := absNorm_span_p (L := L) p
    rw [e, absNorm_top] at this
    exact (Nat.one_lt_pow finrank_pos.ne' hp.one_lt).ne this
  obtain ⟨q, hq, hle⟩ := exists_le_maximal _ hne
  have hm : (p : 𝓞 L) ∈ q := hle (mem_span_singleton_self _)
  exact ⟨q, prime_of_max hq (Nat.cast_ne_zero.2 hp.ne_zero) hm, hm⟩

theorem prime_of_absNorm {q : Ideal (𝓞 L)} (h : (absNorm q).Prime) : Prime q :=
  prime_of_isPrime (fun e => h.ne_zero (by rw [e, absNorm_bot]))
    (isPrime_of_irreducible_absNorm h)

/-- A maximal minor of the derivative matrix. -/
def minor' (R S : ℕ) (x w : ι → 𝓞 L) (f : Fin R × Fin S → ι × Fin (2 * S)) : 𝓞 L :=
  ((derivMatrix R S (2 * S) x w).submatrix id f).det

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
    (hx : ∀ i, ab v (x i) ≤ U) (hw : ∀ i, ab v (w i) ≤ U) (i : Fin R × Fin S) (j : ι × Fin (2 * S)) :
    ab v (derivMatrix R S (2 * S) x w i j) ≤ (R : ℝ) ^ (2 * S) * U ^ ((i.1 : ℕ) + i.2) := by
  obtain ⟨r, s⟩ := i
  obtain ⟨a, t⟩ := j
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast r.pos
  unfold derivMatrix
  simp only [ab_mul, ab_pow, ab_natCast]
  rw [mul_assoc]
  have hd : (((r : ℕ).descFactorial t : ℕ) : ℝ) ≤ (R : ℝ) ^ (2 * S) := by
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
    (f : Fin R × Fin S → ι × Fin (2 * S)) :
    ab v (minor' R S x w f) ≤ (R : ℝ) ^ ((2 * S + 2) * (R * S)) *
      U ^ ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) := by
  have h := Size.norm_det_le_factorial_mul_prod
    ((emb v).mapMatrix ((derivMatrix R S (2 * S) x w).submatrix id f))
    (fun i => (R : ℝ) ^ (2 * S) * U ^ ((i.1 : ℕ) + i.2)) fun i j => by
      change ‖emb v (derivMatrix R S (2 * S) x w i (f j))‖ ≤ _
      rw [norm_emb]; exact ab_entry_le hU v hx hw i (f j)
  have hcard : Fintype.card (Fin R × Fin S) = R * S := by simp
  rw [hcard, ← RingHom.map_det, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, ← pow_mul,
    card_univ, hcard] at h
  change ‖emb v (minor' R S x w f)‖ ≤ _ at h
  rw [norm_emb] at h
  refine h.trans ?_
  rw [← mul_assoc, add_mul, pow_add, mul_comm ((R : ℝ) ^ (2 * S * (R * S)))]
  gcongr
  have : (R * S).factorial ≤ R ^ (2 * (R * S)) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by
      rw [sq]; exact Nat.mul_le_mul_left _ hSR) _)
  exact_mod_cast this

theorem log_nm_minor_le {R S : ℕ} (hR : 1 ≤ R) (hSR : S ≤ R) {x w : ι → 𝓞 L} {U : ℝ}
    (hU : 1 ≤ U) (hx : ∀ i v, ab v (x i) ≤ U) (hw : ∀ i v, ab v (w i) ≤ U)
    {f : Fin R × Fin S → ι × Fin (2 * S)} (hf : minor' R S x w f ≠ 0) :
    log (nm (minor' R S x w f)) ≤ finrank ℚ L * ((R : ℝ) * S *
      ((2 * S + 2) * log R + (R + S) / 2 * log U)) := by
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

theorem exists_minor_ne_zero [Fintype ι] {R S : ℕ} (hcard : R + S ≤ Fintype.card ι)
    {x w : ι → 𝓞 L} (hx : Function.Injective x) (hw : Function.Injective w) :
    ∃ f, minor' R S x w f ≠ 0 := by
  let φ := algebraMap (𝓞 L) L
  have hinj : Function.Injective φ := RingOfIntegers.coe_injective
  have hmap : (derivMatrix R S (2 * S) x w).map φ =
      derivMatrix R S (2 * S) (φ ∘ x) (φ ∘ w) := by
    refine Matrix.ext fun rs zk => ?_
    simp only [Matrix.map_apply, derivMatrix, map_mul, map_pow, map_natCast, Function.comp]
  have hLI := rows_indep _ _ (hinj.comp hx) (hinj.comp hw) hcard
  rw [← hmap] at hLI
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map φ _ hLI
  exact ⟨f, hf⟩

/-! ### Comparison -/

theorem div_term {p c S : ℕ} (hp : 0 < p) (hc : 1 ≤ c) (hS : c ≤ S) {l : ℝ} (hl : 0 ≤ l) :
    (S : ℝ) * (c * S) ^ 2 * ((c - 1) * (l / p) - c * (l / (c * S)) - c ^ 2 * (l / (p : ℝ) ^ 2)) ≤
      c * (2 * (Hsum (c * S) S p : ℝ) * l) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hS1 : (c : ℝ) ≤ S := by exact_mod_cast hS
  have hc0 : (0 : ℝ) < c := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h := Divisibility.two_mul_sum_hgt_ge p (c * S) S hp
  rw [show (∑ i : Fin (c * S) × Fin S, (Divisibility.hgt p S i.1 i.2 : ℝ)) = Hsum (c * S) S p by
    rw [Hsum, Nat.cast_sum]] at h
  push_cast at h
  have key : (S : ℝ) * (c * S) ^ 2 * ((c - 1) * (1 / p) - c * (1 / (c * S)) -
      c ^ 2 * (1 / (p : ℝ) ^ 2)) ≤ c * ((S : ℝ) * (c * S) * (c * S - p) / p -
        ((c : ℝ) * S) ^ 3 / (3 * p ^ 2) - ((c : ℝ) * S) ^ 2 / (2 * p)) := by
    have e1 : (S : ℝ) * (c * S) ^ 2 * ((c - 1) * (1 / p) - c * (1 / (c * S)) -
        c ^ 2 * (1 / (p : ℝ) ^ 2)) = c * (S * (c * S) ^ 2 / p - S * (c * S)) -
          S * ((c * S) ^ 2 / p) - c * (c * S) * ((c * S) ^ 2 / p ^ 2) := by
      field_simp; ring
    have e2 : (c : ℝ) * ((S : ℝ) * (c * S) * (c * S - p) / p -
        ((c : ℝ) * S) ^ 3 / (3 * p ^ 2) - ((c : ℝ) * S) ^ 2 / (2 * p)) =
          c * (S * (c * S) ^ 2 / p - S * (c * S)) -
          c / 2 * ((c * S) ^ 2 / p) - c * (c * S) / 3 * ((c * S) ^ 2 / p ^ 2) := by
      field_simp; ring
    rw [e1, e2]
    have a1 : (c : ℝ) / 2 * ((c * S) ^ 2 / p) ≤ S * ((c * S) ^ 2 / p) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have a2 : (c : ℝ) * (c * S) / 3 * ((c * S) ^ 2 / p ^ 2) ≤
        c * (c * S) * ((c * S) ^ 2 / p ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hc0 hS0]) (by positivity)
    linarith
  have := mul_le_mul_of_nonneg_right (key.trans (mul_le_mul_of_nonneg_left h hc0.le)) hl
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

/-- The arithmetic of the comparison, with `c = 64 n g`. -/
theorem det_arith {n s l u g E I D θ B : ℝ} (hn : 1 ≤ n) (hg : 1 ≤ g) (hs : 64 * n * g ≤ s)
    (hl : 0 ≤ l) (hE : 0 ≤ E) (hgu : g * u ≤ l + E)
    (hθ : θ ≤ g * (3 / 2 * (64 * n * g * s))) (hB : B ≤ g)
    (h1 : s * (64 * n * g * s) ^ 2 * ((64 * n * g - 1) * I - 64 * n * g * (θ / (64 * n * g * s)) -
      (64 * n * g) ^ 2 * B) ≤ 64 * n * g * D)
    (h2 : D ≤ 2 * (g * (64 * n * g * s * s * ((2 * s + 2) * l + (64 * n * g * s + s) / 2 * u)))) :
    2 * n * I ≤ (2 * n + 1) * l + 4 * n * (E + 2 * (64 * n * g) * g) := by
  have hng : g ≤ n * g := le_mul_of_one_le_left (by linarith) hn
  have hng' : n ≤ n * g := le_mul_of_one_le_right (by linarith) hg
  have hc : 64 * (n * g) ≤ 64 * n * g := by linarith
  generalize 64 * n * g = c at *
  have hc0 : 0 < c := by linarith
  have hs0 : 0 < s := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hr0 : 0 < c * s := by positivity
  have h3 : c * (2 * (g * (c * s * s * ((2 * s + 2) * l + (c * s + s) / 2 * u)))) ≤
      s * (c * s) ^ 2 * (8 * (g * l) + (c + 1) * (g * u)) := by
    have a : 4 * s + 4 ≤ 8 * s := by linarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (mul_nonneg hg0 hl))
      (show 0 ≤ c * (c * s * s) by positivity)
    linarith
  have h5 := le_of_mul_le_mul_left (h1.trans ((mul_le_mul_of_nonneg_left h2
    hc0.le).trans h3)) (by positivity)
  have h6 : θ / (c * s) ≤ 2 * g := by rw [div_le_iff₀ hr0]; nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 hc0.le
  have h8 := mul_le_mul_of_nonneg_left hB (show 0 ≤ c ^ 2 by positivity)
  have h9 := mul_le_mul_of_nonneg_left hgu (show 0 ≤ c + 1 by positivity)
  have h10 : (c - 1) * I ≤ (c + 1 + 8 * g) * l + (c + 1) * E + (2 * c + c ^ 2) * g := by
    calc _ ≤ 8 * (g * l) + (c + 1) * (g * u) + c * (θ / (c * s)) + c ^ 2 * B := by linarith
      _ ≤ 8 * (g * l) + (c + 1) * (l + E) + c * (2 * g) + c ^ 2 * g := by gcongr
      _ = _ := by ring
  have hc' : 0 < c - 1 := by linarith
  refine le_of_mul_le_mul_left ?_ hc'
  have k1 : 2 * n * (c + 1 + 8 * g) ≤ (c - 1) * (2 * n + 1) := by linarith
  have k2 : 2 * n * (c + 1) ≤ (c - 1) * (4 * n) := by nlinarith
  have k3 : 2 * n * (2 * c + c ^ 2) ≤ (c - 1) * (4 * n * (2 * c)) := by
    have : 2 * c + c ^ 2 ≤ (c - 1) * 4 * c := by nlinarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * n by positivity)
    linarith
  calc _ = 2 * n * ((c - 1) * I) := by ring
    _ ≤ 2 * n * ((c + 1 + 8 * g) * l + (c + 1) * E + (2 * c + c ^ 2) * g) := by gcongr
    _ = 2 * n * (c + 1 + 8 * g) * l + 2 * n * (c + 1) * E + 2 * n * (2 * c + c ^ 2) * g := by
      ring
    _ ≤ (c - 1) * (2 * n + 1) * l + (c - 1) * (4 * n) * E +
        (c - 1) * (4 * n * (2 * c)) * g := by gcongr
    _ = _ := by ring

/-- `∑ log N Q / p`. -/
noncomputable def qmass (P : Finset (Ideal (𝓞 L))) : ℝ := ∑ q ∈ P, log (N q) / rp q

theorem qmass_nonneg (P : Finset (Ideal (𝓞 L))) : 0 ≤ qmass P :=
  sum_nonneg fun q _ => div_nonneg (log_N_nonneg q) (Nat.cast_nonneg _)

/-- **Mass bound.** If `g log U ≤ log R + E` with `R = 64 n S`, then the prime ideals modulo
which `x ^ p = w` carry mass at most `(1 + 1/(2n)) log R` up to an additive error. -/
theorem qmass_le {n S : ℕ} (hn : 1 ≤ n) (hS : 64 * n * finrank ℚ L ≤ S) {x w : ι → 𝓞 L} {U E : ℝ}
    (hU : 1 ≤ U) (hE : 0 ≤ E) (hUE : finrank ℚ L * log U ≤ log (64 * n * finrank ℚ L * S : ℕ) + E)
    (hx : ∀ i v, ab v (x i) ≤ U) (hw : ∀ i v, ab v (w i) ≤ U)
    {f : Fin (64 * n * finrank ℚ L * S) × Fin S → ι × Fin (2 * S)} (hf : minor' (64 * n * finrank ℚ L * S) S x w f ≠ 0)
    (P : Finset (Ideal (𝓞 L)))
    (hP : ∀ q ∈ P, Prime q ∧ rp q ≤ 64 * n * finrank ℚ L * S ∧ ∀ i, x i ^ rp q - w i ∈ q) :
    2 * n * qmass P ≤ (2 * n + 1) * log (64 * n * finrank ℚ L * S : ℕ) +
      4 * n * (E + 2 * (64 * n * finrank ℚ L) * finrank ℚ L) := by
  have hg : 0 < finrank ℚ L := finrank_pos
  have hc : 1 ≤ 64 * n * finrank ℚ L := Nat.mul_pos (by omega) hg
  have hR0 : 0 < 64 * n * finrank ℚ L * S := Nat.mul_pos hc (by omega)
  have hSR : S ≤ 64 * n * finrank ℚ L * S := Nat.le_mul_of_pos_left _ hc
  have hsize := log_nm_minor_le hR0 hSR hU hx hw hf
  have hI : span {minor' (64 * n * finrank ℚ L * S) S x w f} ≠ ⊥ := by simpa using hf
  have hdiv := sum_log_le_of_pow_dvd P id (fun q => Hsum (64 * n * finrank ℚ L * S) S (rp q)) hI
    (Set.injOn_id _) fun q hq => ⟨(hP q hq).1, dvd_span_singleton.2
      (minor_mem_pow _ S x w (rp_prime (hP q hq).1).pos
        (rp_spec (hP q hq).1).choose_spec.2.2.1 (hP q hq).2.2 f)⟩
  have hdiv' : ∑ q ∈ P, ((64 * n * finrank ℚ L : ℕ) : ℝ) * (2 * (Hsum (64 * n * finrank ℚ L * S) S (rp q) : ℝ) *
      log (N q)) ≤ ((64 * n * finrank ℚ L : ℕ) : ℝ) * (2 * log (nm (minor' (64 * n * finrank ℚ L * S) S x w f))) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hdiv zero_le_two)) (Nat.cast_nonneg _)
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by simp only [id]; ring
  have hsum := (sum_le_sum fun q hq => div_term (rp_prime (hP q hq).1).pos hc hS
    (log_N_nonneg q)).trans hdiv'
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← sum_div] at hsum
  have hθ := sum_le_rat P (fun q hq => (hP q hq).1) (fun _ => 1) fun _ => zero_le_one
  simp only [mul_one] at hθ
  have hθ' := hθ.trans (mul_le_mul_of_nonneg_left (Det.Primes.sum_log_lt_three_halves_mul
    (n := 64 * n * finrank ℚ L * S) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      exact Nat.mem_primesLE.2 ⟨(hP q hq).2.1, rp_prime (hP q hq).1⟩) hR0).le
    (Nat.cast_nonneg _))
  have hB := sum_sq_le fun q hq => (hP q hq).1
  have hl := log_natCast_nonneg (64 * n * finrank ℚ L * S)
  generalize log ((64 * n * finrank ℚ L * S : ℕ) : ℝ) = l at *
  push_cast at hsum hsize hθ'
  exact det_arith (by exact_mod_cast hn) (by exact_mod_cast hg) (by exact_mod_cast hS) hl hE hUE hθ' hB hsum (mul_le_mul_of_nonneg_left hsize zero_le_two)

end CountPart.Zeta
