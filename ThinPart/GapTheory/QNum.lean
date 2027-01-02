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

public import ThinPart.GapTheory.QOver2
public import ThinPart.GapTheory.QSup
public import ThinPart.GapTheory.QMx
public import ThinPart.GapTheory.QDiv

@[expose] public section

set_option linter.all false

/-!
# The scale of the labels and the numerical bookkeeping
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField Module Finset Real
open NumberField.ComplexEmbedding (conjugate)
open GapTheory.QF (nrd)
open GapTheory.QF.Algebra (Q Om)
open scoped Classical

noncomputable section

/-! ### Abstract inequalities -/

/-- `x` lies between `0` and `B ^ k`. -/
def Cap (B : ℝ) (k : ℕ) (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ B ^ k

namespace Cap

variable {B x y : ℝ} {i j : ℕ}

theorem mul (hx : Cap B i x) (hy : Cap B j y) : Cap B (i + j) (x * y) :=
  ⟨mul_nonneg hx.1 hy.1, by rw [pow_add]; exact mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)⟩

theorem pow (hx : Cap B i x) (n : ℕ) : Cap B (i * n) (x ^ n) :=
  ⟨pow_nonneg hx.1 _, by rw [pow_mul]; exact pow_le_pow_left₀ hx.1 hx.2 _⟩

theorem mono (hB : 1 ≤ B) (hx : Cap B i x) (h : i ≤ j) : Cap B j x :=
  ⟨hx.1, hx.2.trans (pow_le_pow_right₀ hB h)⟩

theorem div (hx : Cap B i x) (hy : 1 ≤ y) : Cap B i (x / y) :=
  ⟨div_nonneg hx.1 (zero_le_one.trans hy), (div_le_self hx.1 hy).trans hx.2⟩

theorem one : Cap B 0 1 := ⟨zero_le_one, by simp⟩

end Cap

theorem ar_sup {p q m c l e : ℝ} (hc : c ≠ 0) (hl : l ≠ 0) :
    2 * (p * m / (l / c) ^ 2) * (q * e / (l / c) ^ 2) = 2 * e * p * q * m * c ^ 4 / l ^ 4 := by
  field_simp

theorem ar_ov {s u p l q X y : ℝ} :
    s ^ 20 * ((u * p) ^ 4 * (l ^ 8 * (q * X) ^ 2) / y) =
      s ^ 20 * p ^ 4 * l ^ 8 * q ^ 2 / y * (u ^ 4 * X ^ 2) := by ring

/-- Combining the count of labels with the count of collisions. -/
theorem ar_comb {J N v u X E M V : ℝ} (hJ : 0 ≤ J) (hv : 0 ≤ v) (hu : 0 < u) (hX : 0 < X)
    (hE : 0 ≤ E) (h1 : u * X ^ 2 ≤ E * N) (h2 : J * N * v ≤ M * (u ^ 4 * X ^ 2) * V) :
    J * v ≤ E * M * u ^ 3 * V := by
  refine le_of_mul_le_mul_right ?_ (show 0 < u * X ^ 2 by positivity)
  calc J * v * (u * X ^ 2) ≤ J * v * (E * N) := by gcongr
    _ = E * (J * N * v) := by ring
    _ ≤ E * (M * (u ^ 4 * X ^ 2) * V) := by gcongr
    _ = _ := by ring

/-- The saving of a square root of the discriminant. -/
theorem ar_save {J v W u h δ K K' V : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) (hh : 0 ≤ h) (hW : 0 ≤ W)
    (hV : 0 ≤ V) (h1 : J * v ≤ W * h * u ^ 3 * V) (h2 : u * √δ ≤ K) (h3 : h ≤ K' * δ) :
    J * √δ * v ≤ W * K' * K ^ 3 * V := by
  have hs : √δ ^ 2 = δ := sq_sqrt hδ.le
  have hK' : 0 ≤ K' * δ := hh.trans h3
  have hK'' : 0 ≤ K' := nonneg_of_mul_nonneg_left hK' hδ
  calc J * √δ * v = J * v * √δ := by ring
    _ ≤ W * h * u ^ 3 * V * √δ := by gcongr
    _ ≤ W * (K' * δ) * u ^ 3 * V * √δ := by gcongr
    _ = W * K' * (u * √δ) ^ 3 * V := by
      rw [show (u * √δ) ^ 3 = u ^ 3 * √δ ^ 2 * √δ by ring, hs]; ring
    _ ≤ _ := by gcongr

theorem ar_fin {z v w C : ℝ} {V : ℝ} (hv : 0 < v) (hV : 0 ≤ V) (h1 : z * v ≤ exp w * V)
    (h2 : w + v⁻¹ ≤ C) : z ≤ exp C * V := by
  have h3 : v⁻¹ ≤ exp v⁻¹ := by linarith [add_one_le_exp v⁻¹]
  calc z = z * v * v⁻¹ := by field_simp
    _ ≤ exp w * V * exp v⁻¹ := mul_le_mul h1 h3 (by positivity) (by positivity)
    _ = exp (w + v⁻¹) * V := by rw [exp_add]; ring
    _ ≤ _ := by gcongr

theorem ar_scale {e y : ℝ} (he : 1 ≤ e) (h : |y - 2 * e| ≤ 1) : e ≤ y ∧ y ≤ 3 * e := by
  rw [abs_le] at h; constructor <;> linarith

theorem ar_neg' {a b x y z : ℝ} (ha : a < 0) (hb : b < 0) (h : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    8 * (a * x * x + b * y * y - a * b * z * z) < 0 := by
  have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  have h1 : a * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)
  have h2 : b * y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg _)
  have h3 : 0 ≤ a * b * z ^ 2 := by positivity
  by_contra hc
  have hc' : 0 ≤ a * x ^ 2 + b * y ^ 2 - a * b * z ^ 2 := by linarith
  have e1 : a * x ^ 2 = 0 := by linarith
  have e2 : b * y ^ 2 = 0 := by linarith
  have e3 : a * b * z ^ 2 = 0 := by linarith
  simp only [mul_eq_zero, ha.ne, hb.ne, false_or, pow_eq_zero_iff two_ne_zero] at e1 e2 e3
  exact h ⟨e1, e2, e3⟩

/-! ### The scale -/

variable {K : Type} [Field K] [NumberField K]

theorem nrm_eq_prod_emb (x : K) : nrm x = ∏ σ : K →+* ℂ, ‖σ x‖ := by
  have hprod : ∏ σ : K →+* ℂ, σ x = algebraMap ℚ ℂ (Algebra.norm ℚ x) := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ x]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ => rfl
  rw [← norm_prod, hprod]; simp [nrm]

theorem nrm_le_exp {x : K} {f : (K →+* ℂ) → ℝ} (h : ∀ σ, ‖σ x‖ ≤ exp (f σ)) :
    nrm x ≤ exp (∑ σ, f σ) := by
  rw [nrm_eq_prod_emb, exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => h σ

/-- The symmetrized profile. -/
def symProf (β : (K →+* ℂ) → ℝ) (σ : K →+* ℂ) : ℝ := β σ + β (conjugate σ)

theorem symProf_mk (β : (K →+* ℂ) → ℝ) (σ : K →+* ℂ) :
    symProf β (InfinitePlace.mk σ).embedding = symProf β σ := by
  rcases InfinitePlace.embedding_mk_eq σ with e | e <;> rw [e]
  rw [symProf, symProf, add_comm]; congr 2; ext; simp

theorem sum_symProf (β : (K →+* ℂ) → ℝ) : ∑ σ, symProf β σ = 2 * ∑ σ, β σ := by
  simp only [symProf, sum_add_distrib, two_mul]
  congr 1
  exact Fintype.sum_equiv (Function.Involutive.toPerm conjugate fun σ => by ext; simp) _ _
    fun _ => rfl

theorem exp_half_sq (t : ℝ) : exp (t / 2) ^ 2 = exp t := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring

/-- A scale dominating the profile at every embedding. -/
theorem exists_scale (β : (K →+* ℂ) → ℝ) (hβ : ∀ σ, 0 ≤ β σ) :
    ∃ l : K, l ≠ 0 ∧ (∀ σ, exp (β σ) ≤ ‖σ l‖ ^ 2) ∧ 1 ≤ nrm l ∧
      nrm l ≤ exp (3 * finrank ℚ K + ∑ σ, β σ) := by
  have hγ : ∀ σ, 0 ≤ symProf β σ := fun σ => add_nonneg (hβ _) (hβ _)
  obtain ⟨l, hl⟩ := exists_approx (K := K)
    (fun w => ((2 * exp (symProf β w.embedding / 2) : ℝ) : ℂ)) one_pos
  have key : ∀ w : InfinitePlace K, exp (symProf β w.embedding / 2) ≤ w l ∧
      w l ≤ 3 * exp (symProf β w.embedding / 2) := fun w => by
    have h := hl w
    simp only [Complex.ofReal_re, ite_self] at h
    rw [← InfinitePlace.norm_embedding_eq]
    have he : 1 ≤ exp (symProf β w.embedding / 2) := one_le_exp (by linarith [hγ w.embedding])
    have h' := (abs_norm_sub_norm_le (w.embedding l) _).trans h
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h'
    exact ar_scale he h'
  have key' : ∀ σ : K →+* ℂ, exp (symProf β σ / 2) ≤ ‖σ l‖ ∧ ‖σ l‖ ≤ 3 * exp (symProf β σ / 2) :=
    fun σ => by have := key (InfinitePlace.mk σ); rwa [symProf_mk] at this
  have h1 : ∀ w : InfinitePlace K, 1 ≤ w l := fun w =>
    (one_le_exp (by linarith [hγ w.embedding])).trans (key w).1
  have hl0 : l ≠ 0 := by
    rintro rfl; have := h1 (Classical.arbitrary _); rw [map_zero] at this; linarith
  refine ⟨l, hl0, fun σ => ?_, by simpa using le_nrm zero_le_one h1, ?_⟩
  · calc exp (β σ) ≤ exp (symProf β σ) := exp_le_exp.2 (le_add_of_nonneg_right (hβ _))
      _ = exp (symProf β σ / 2) ^ 2 := (exp_half_sq _).symm
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (key' σ).1 2
  · refine (nrm_le_exp (f := fun σ => 3 + symProf β σ / 2) fun σ => (key' σ).2.trans ?_).trans
      (exp_le_exp.2 (le_of_eq ?_))
    · rw [exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (3 : ℝ)]) (exp_pos _).le
    · rw [sum_add_distrib, ← sum_div, sum_symProf, sum_const, card_univ,
        NumberField.Embeddings.card, nsmul_eq_mul]; ring

/-! ### Bounds in units of a budget -/

/-- The logarithm of the budget. -/
def budg (β : (K →+* ℂ) → ℝ) : ℝ := ∑ σ, β σ + 4 * finrank ℚ K

theorem sum_nonneg' {β : (K →+* ℂ) → ℝ} (hβ : ∀ σ, 0 ≤ β σ) : 0 ≤ ∑ σ, β σ :=
  sum_nonneg fun σ _ => hβ σ

theorem sixteen_le_budg {β : (K →+* ℂ) → ℝ} (hβ : ∀ σ, 0 ≤ β σ) : 16 ≤ exp (budg β) := by
  have hd : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  calc (16 : ℝ) = 2 ^ 4 := by norm_num
    _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)]) _
    _ = exp 4 := by rw [← exp_nat_mul]; norm_num
    _ ≤ _ := exp_le_exp.2 (by rw [budg]; linarith [sum_nonneg' hβ])

theorem cap_pow {β : (K →+* ℂ) → ℝ} (hβ : ∀ σ, 0 ≤ β σ) {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 16) :
    Cap (exp (budg β)) 1 (c ^ finrank ℚ K) := by
  refine ⟨by positivity, ?_⟩
  have h16 : (16 : ℝ) ≤ exp 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)]) _
      _ = exp 4 := by rw [← exp_nat_mul]; norm_num
  rw [pow_one]
  calc c ^ finrank ℚ K ≤ exp 4 ^ finrank ℚ K := pow_le_pow_left₀ h0 (hc.trans h16) _
    _ = exp (4 * finrank ℚ K) := by rw [← exp_nat_mul, mul_comm]
    _ ≤ _ := exp_le_exp.2 (by rw [budg]; linarith [sum_nonneg' hβ])

theorem cap_nrm {β : (K →+* ℂ) → ℝ} {x : K} (h : ∀ σ, ‖σ x‖ ≤ exp (β σ)) :
    Cap (exp (budg β)) 1 (nrm x) :=
  ⟨nrm_nonneg _, by rw [pow_one]; exact (nrm_le_exp h).trans (exp_le_exp.2
    (le_add_of_nonneg_right (by positivity)))⟩

theorem cap_scale {β : (K →+* ℂ) → ℝ} (hβ : ∀ σ, 0 ≤ β σ) {l : K}
    (h : nrm l ≤ exp (3 * finrank ℚ K + ∑ σ, β σ)) : Cap (exp (budg β)) 1 (nrm l) :=
  ⟨nrm_nonneg _, by rw [pow_one]; exact h.trans (exp_le_exp.2 (by
    rw [budg]; linarith [(Nat.cast_nonneg (finrank ℚ K) : (0 : ℝ) ≤ _)]))⟩

/-- Hypotheses on the budget `B`. -/
structure Bud (K : Type) [Field K] [NumberField K] (B : ℝ) : Prop where
  big : 16 ≤ B
  pw : ∀ c : ℝ, 0 ≤ c → c ≤ 16 → Cap B 1 (c ^ finrank ℚ K)

theorem bud {β : (K →+* ℂ) → ℝ} (hβ : ∀ σ, 0 ≤ β σ) : Bud K (exp (budg β)) :=
  ⟨sixteen_le_budg hβ, fun _ => cap_pow hβ⟩

variable {B : ℝ} {a b l : K}

theorem Bud.one_le (H : Bud K B) : 1 ≤ B := by linarith [H.big]

theorem Bud.const (H : Bud K B) {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 16) : Cap B 1 c :=
  ⟨h0, by rw [pow_one]; exact hc.trans H.big⟩

theorem Bud.nat (H : Bud K B) (n : ℕ) [n.AtLeastTwo] (hn : n ≤ 16) :
    Cap B 1 (nrm (OfNat.ofNat n : K)) := by
  rw [nrmOfNat]; exact H.pw _ (Nat.cast_nonneg _) (by exact_mod_cast hn)

theorem Bud.supE_le (H : Bud K B) (hl : 1 ≤ nrm l) {c m : K} (hc0 : c ≠ 0)
    (hc : Cap B 3 (nrm c)) (hm : Cap B 4 (nrm m)) {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 2) :
    supE l c m E ≤ B ^ 20 := by
  have hl0 : nrm l ≠ 0 := by linarith
  rw [supE, nrm_div, ar_sup (nrm_pos hc0).ne' hl0]
  have := ((((((H.const (c := 2 * E) (by positivity) (by linarith)).mul
    (H.pw 8 (by norm_num) (by norm_num))).mul (H.pw 2 (by norm_num) (by norm_num))).mul
    hm).mul (hc.pow 4)).div (one_le_pow₀ hl (n := 4)))
  exact (this.mono H.one_le (by norm_num)).2

theorem Bud.ovB_le (H : Bud K B) (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (ha : Cap B 1 (nrm a)) (hb : Cap B 1 (nrm b)) (hl : Cap B 1 (nrm l))
    (T : ℕ) : ovB' a b l T ≤ B ^ 120 * (u1 K ^ 4 * scX K T ^ 2) := by
  have hy : 1 ≤ nrm (16 * a ^ 2 * b ^ 2) := one_le_nrm
    (((intOfNat 16).mul (ia.pow 2)).mul (ib.pow 2)) (by simp [ha0, hb0])
  have hs : Cap B 5 (nrm (den0 a b)) := by
    rw [den0, nrm_mul, nrm_mul, nrm_pow, nrm_pow]
    exact ((H.nat 8 (by norm_num)).mul (ha.pow 2)).mul (hb.pow 2)
  have := ((((hs.pow 20).mul ((H.pw 6 (by norm_num) (by norm_num)).pow 4)).mul
    (hl.pow 8)).mul ((H.pw 2 (by norm_num) (by norm_num)).pow 2)).div hy
  rw [ovB', imgB, cnt, Fintype.card_fin, ar_ov]
  exact mul_le_mul_of_nonneg_right (this.mono H.one_le (by norm_num)).2 (by positivity)

theorem Bud.cls_le (H : Bud K B) (ha : Cap B 1 (nrm a)) (hb : Cap B 1 (nrm b)) {N : ℝ}
    (hN : N ≤ 2 ^ (finrank ℚ K + 1) * nrm (4 * den0 a b) * classNumber K) :
    N ≤ B ^ 10 * classNumber K := by
  rw [den0, nrm_mul, nrm_mul, nrm_mul, nrm_pow, nrm_pow, pow_succ] at hN
  have := (((H.pw 2 (by norm_num) (by norm_num)).mul (H.const (c := 2) (by norm_num)
    (by norm_num))).mul ((H.nat 4 (by norm_num)).mul
    (((H.nat 8 (by norm_num)).mul (ha.pow 2)).mul (hb.pow 2))))
  exact hN.trans (mul_le_mul_of_nonneg_right (this.mono H.one_le (by norm_num)).2
    (Nat.cast_nonneg _))

/-! ### The supply in both cases -/

theorem Bud.supply (H : Bud K B) (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (ha : Cap B 1 (nrm a)) (hb : Cap B 1 (nrm b)) (hl0 : l ≠ 0)
    (hl : 1 ≤ nrm l) {w : InfinitePlace K} (hw : ¬ Om a b w) : Supply a b l (B ^ 20) := by
  have h1 : Cap B 0 (nrm (1 : K)) := by rw [nrm_one]; exact Cap.one
  by_cases h : QF.Algebra.Splits a b
  · refine (supply_split' ha0 hb0 ia ib h hl0).mono (H.supE_le hl (mu_ne ha0 hb0) ?_
      (h1.mono H.one_le (by norm_num)) (by norm_num) le_rfl)
    rw [mu, nrm_mul, nrm_mul]; exact ((H.nat 2 (by norm_num)).mul ha).mul hb
  · let X : QF.Approx.Ctx K := ⟨a, b, QF.Approx.itg_of_isIntegral ia,
      QF.Approx.itg_of_isIntegral ib, fun _ => QF.Algebra.nrd_ne_zero_of_not_splits ha0 hb0 h⟩
    refine (supply_div' (X := X) hw hl0).mono (H.supE_le hl one_ne_zero
      (h1.mono H.one_le (by norm_num)) ?_ (by norm_num) (by norm_num))
    change Cap B 4 (nrm (8 * a ^ 2 * b))
    rw [nrm_mul, nrm_mul, nrm_pow]
    exact ((H.nat 8 (by norm_num)).mul (ha.pow 2)).mul hb

/-- At a compact place the form is negative. -/
theorem neg_of_om {σ : K →+* ℂ} (h : Om a b (InfinitePlace.mk σ)) {x : Q K a b}
    (hx : ¬ (x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0)) :
    (σ (8 * (a * x.imI * x.imI + b * x.imJ * x.imJ - a * b * x.imK * x.imK))).re < 0 := by
  obtain ⟨hw, ha, hb⟩ := h
  have e : ∀ y, (σ y).re = InfinitePlace.embedding_of_isReal hw y := fun y => by
    have := congrArg Complex.re (InfinitePlace.embedding_of_isReal_apply hw y)
    rw [Complex.ofReal_re] at this
    rw [this]
    rcases InfinitePlace.embedding_mk_eq σ with e | e <;> simp [e]
  rw [e]
  simp only [map_mul, map_add, map_sub, map_ofNat]
  refine ar_neg' ha hb fun ⟨h1, h2, h3⟩ => hx ⟨?_, ?_, ?_⟩ <;>
    exact (map_eq_zero _).1 ‹_›

end

end GapTheory
