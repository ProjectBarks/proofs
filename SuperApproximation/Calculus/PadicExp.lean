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

public import SuperApproximation.Shared.Definitions
public import SuperApproximation.Calculus.ExpCalc

/-!
# The `p`-adic exponential and logarithm on matrices

`Dp i x` means `x ∈ p^i M_d(ℤ_p)` for an integer `i`. We identify the series `pexp` and
`plog` with limits of their truncations and prove `ExpCalcC` and `ExactSumC`.
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Shared Filter Topology

noncomputable section

variable {p d : ℕ} [hp : Fact p.Prime]

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem p_pos : (0 : ℝ) < p := zero_lt_one.trans one_lt_p

theorem p_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

/-- `x ∈ p^i M_d(ℤ_p)`. -/
def Dp (i : ℤ) (x : PMat p d) : Prop := ∀ a b, ‖x a b‖ ≤ (p : ℝ) ^ (-i)

theorem deep_iff {a : ℕ} {x : PMat p d} : Deep a x ↔ Dp a x := by
  simp only [Deep, Dp, zpow_neg, zpow_natCast]

namespace Dp
variable {i j k : ℤ} {x y : PMat p d}

theorem mono (h : Dp i x) (hij : j ≤ i) : Dp j x := fun a b =>
  (h a b).trans (zpow_le_zpow_right₀ one_lt_p.le (by omega))

theorem zero (i : ℤ) : Dp i (0 : PMat p d) := fun a b => by
  simpa using (zpow_pos (p_pos (p := p)) (-i)).le

theorem add (hx : Dp i x) (hy : Dp i y) : Dp i (x + y) := fun a b =>
  (Padic.nonarchimedean _ _).trans (max_le (hx a b) (hy a b))

theorem neg (hx : Dp i x) : Dp i (-x) := fun a b => by simpa using hx a b

theorem sub (hx : Dp i x) (hy : Dp i y) : Dp i (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → PMat p d} (h : ∀ t ∈ s, Dp i (f t)) :
    Dp i (∑ t ∈ s, f t) :=
  sum_induction f (Dp i) (fun _ _ => add) (zero i) h

theorem one : Dp 0 (1 : PMat p d) := fun a b => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem mul (hx : Dp i x) (hy : Dp j y) : Dp (i + j) (x * y) := fun a b => by
  rw [Matrix.mul_apply]
  refine sum_induction _ (fun t : ℚ_[p] => ‖t‖ ≤ (p : ℝ) ^ (-(i + j)))
    (fun _ _ h h' => (Padic.nonarchimedean _ _).trans (max_le h h'))
    (by simpa using (zpow_pos (p_pos (p := p)) (-(i + j))).le) fun c _ => ?_
  rw [norm_mul, neg_add, zpow_add₀ p_pos.ne']
  exact mul_le_mul (hx a c) (hy c b) (norm_nonneg _) (zpow_pos p_pos _).le

theorem mul' (hx : Dp i x) (hy : Dp j y) (hk : k ≤ i + j) : Dp k (x * y) := (hx.mul hy).mono hk

theorem smul {r : ℚ_[p]} (hr : ‖r‖ ≤ (p : ℝ) ^ (-j)) (hx : Dp i x) : Dp (j + i) (r • x) :=
  fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, neg_add, zpow_add₀ p_pos.ne']
    exact mul_le_mul hr (hx a b) (norm_nonneg _) (zpow_pos p_pos _).le

theorem zpow_smul_iff (r : ℤ) : Dp (r + i) ((p : ℚ_[p]) ^ r • x) ↔ Dp i x := by
  refine forall₂_congr fun a b => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Padic.norm_p_zpow, neg_add,
    zpow_add₀ p_pos.ne', mul_le_mul_iff_right₀ (zpow_pos p_pos _)]

theorem zsmul (hx : Dp i x) (n : ℤ) : Dp i (n • x) := fun a b => by
  rw [Matrix.smul_apply, zsmul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one n)).trans (hx a b)

theorem nsmul (hx : Dp i x) (n : ℕ) : Dp i (n • x) := by
  simpa using hx.zsmul n

theorem trans {z : PMat p d} (h1 : Dp i (x - y)) (h2 : Dp i (y - z)) : Dp i (x - z) := by
  simpa using h1.add h2

theorem symm (h : Dp i (x - y)) : Dp i (y - x) := by simpa using h.neg

theorem of_sub {z : PMat p d} (h1 : Dp i (x - z)) (h2 : Dp i z) : Dp i x := by
  simpa using h1.add h2

theorem isClosed (i : ℤ) : IsClosed {x : PMat p d | Dp i x} := by
  have : {x : PMat p d | Dp i x} = ⋂ a, ⋂ b, {x : PMat p d | ‖x a b‖ ≤ (p : ℝ) ^ (-i)} := by
    ext x; simp [Dp]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_le (continuous_id.matrix_elem a b).norm continuous_const

theorem of_tendsto {f : ℕ → PMat p d} (hf : Tendsto f atTop (𝓝 x))
    (h : ∀ᶠ n in atTop, Dp i (f n)) : Dp i x :=
  (isClosed i).mem_of_tendsto hf h

theorem eq_zero (h : ∀ i : ℕ, Dp i x) : x = 0 := by
  ext a b
  by_contra hne
  have hpos : 0 < ‖x a b‖ := norm_pos_iff.2 hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ (one_lt_p (p := p)))
  have := h n a b
  rw [zpow_neg, zpow_natCast, ← inv_pow] at this
  exact absurd this (not_le.2 hn)

theorem eq_of_sub (h : ∀ i : ℕ, Dp i (x - y)) : x = y := sub_eq_zero.1 (eq_zero h)

theorem exists_bound (x : PMat p d) : ∃ i : ℤ, Dp i x := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ a, ∑ b, ‖x a b‖) (one_lt_p (p := p))
  refine ⟨-n, fun a b => ?_⟩
  rw [neg_neg, zpow_natCast]
  refine le_trans ?_ hn.le
  exact (single_le_sum (f := fun b => ‖x a b‖) (fun _ _ => norm_nonneg _) (mem_univ b)).trans
    (single_le_sum (f := fun a => ∑ b, ‖x a b‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ a))

theorem tendsto_zero {f : ℕ → PMat p d} (h : ∀ i : ℕ, ∀ᶠ n in atTop, Dp i (f n)) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  rw [show (0 : PMat p d) a b = 0 from rfl, tendsto_zero_iff_norm_tendsto_zero,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_p (p := p)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h n)
  refine ⟨N, fun m hm => ?_⟩
  have := hN m hm a b
  rw [zpow_neg, zpow_natCast, ← inv_pow] at this
  simpa using this.trans_lt hn

theorem summable {f : ℕ → PMat p d} (h : ∀ i : ℕ, ∀ᶠ n in atTop, Dp i (f n)) :
    Summable f := by
  have ht := tendsto_zero h
  refine Pi.summable.2 fun a => Pi.summable.2 fun b => ?_
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ht a) b

end Dp

theorem rat_smul (r : ℚ) (x : PMat p d) : r • x = (r : ℚ_[p]) • x :=
  (Rat.cast_smul_eq_qsmul ℚ_[p] r x).symm

theorem norm_inv_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    ‖((n.factorial : ℚ_[p]))⁻¹‖ ≤ (p : ℝ) ^ (-(1 - (n : ℤ))) := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.factorial_ne_zero),
    Padic.valuation_natCast, ← zpow_neg, neg_neg]
  have := multiplicity_factorial_lt_of_ne_zero (p := p) (n := n) (by omega)
  exact zpow_le_zpow_right₀ one_lt_p.le (by omega)

variable (p d) in
/-- The filtration `p^i M_d(ℤ_p)`. -/
def pfilt : Filt (PMat p d) where
  F i :=
    { carrier := {x | Dp i x}
      add_mem' := Dp.add
      zero_mem' := Dp.zero i
      neg_mem' := Dp.neg }
  anti _ _ h _ hx := Dp.mono hx h
  one_mem := Dp.one
  mul_mem := Dp.mul
  div_mem {i x} n hn hx := by
    change Dp _ _
    rw [rat_smul]
    push_cast
    exact (Dp.smul (norm_inv_factorial_le hn) hx).mono (by omega)

theorem mem_pfilt {i : ℤ} {x : PMat p d} : x ∈ (pfilt p d).F i ↔ Dp i x := Iff.rfl

/-! ### Convergence -/

section Conv
variable {q : ℕ → ℚ} {x : PMat p d}

theorem tame_term (hq : Filt.Tame (V := pfilt p d) q) (hx : Dp 2 x) (i : ℕ) :
    Dp (i + 2) (q i • x ^ (i + 1)) :=
  hq.mem (mem_pfilt.2 (Dp.mono ((pfilt p d).pow_mem hx (i + 1)) (by push_cast; omega)))

theorem tame_summable (hq : Filt.Tame (V := pfilt p d) q) (hx : Dp 2 x) :
    Summable fun i => q i • x ^ (i + 1) :=
  Dp.summable fun n => eventually_atTop.2 ⟨n, fun i hi => (tame_term hq hx i).mono (by omega)⟩

theorem tame_tail (hq : Filt.Tame (V := pfilt p d) q) (hx : Dp 2 x) (K : ℕ) :
    Dp K ((∑' i, q i • x ^ (i + 1)) - Filt.tsum' q K x) := by
  rw [Filt.tsum', ← (tame_summable hq hx).sum_add_tsum_nat_add K, add_sub_cancel_left]
  refine Dp.of_tendsto ((summable_nat_add_iff K).2 (tame_summable hq hx)).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => Dp.sum fun i _ => (tame_term hq hx _).mono (by omega))

end Conv

theorem dpow_eq (x : PMat p d) (k : ℕ) : dpow x k = ((k.factorial : ℚ_[p])⁻¹) • x ^ k := by
  rw [dpow, rat_smul]; push_cast; rfl

theorem lterm_eq (x : PMat p d) (k : ℕ) :
    lterm x (k + 1) = (((-1 : ℚ_[p]) ^ k) / ((k : ℚ_[p]) + 1)) • x ^ (k + 1) := by
  rw [lterm, rat_smul]; push_cast; congr 1; ring

theorem pexp_eq_tsum {x : PMat p d} (hx : Dp 2 x) :
    pexp x = 1 + ∑' i : ℕ, ((i + 1).factorial : ℚ)⁻¹ • x ^ (i + 1) := by
  have hs : Summable fun i => dpow x i :=
    (summable_nat_add_iff 1).1 (tame_summable Filt.tame_exp hx)
  have : pexp x = ∑' i, dpow x i := by simp only [pexp, dpow_eq]
  rw [this, hs.tsum_eq_zero_add]
  simp [dpow]

theorem plog_eq_tsum (g : PMat p d) :
    plog g = ∑' i : ℕ, ((-1 : ℚ) ^ (i + 1 + 1) / (i + 1 : ℕ)) • (g - 1) ^ (i + 1) := by
  refine tsum_congr fun i => ?_
  exact lterm_eq (g - 1) i |>.symm

theorem pexp_sub_texp {x : PMat p d} (hx : Dp 2 x) (K : ℕ) : Dp K (pexp x - texp K x) := by
  rw [pexp_eq_tsum hx, Filt.texp_eq', add_sub_add_left_eq_sub]
  exact tame_tail Filt.tame_exp hx K

theorem plog_sub_tlog {g : PMat p d} (hg : Dp 2 (g - 1)) (K : ℕ) :
    Dp K (plog g - tlog K g) := by
  rw [plog_eq_tsum, Filt.tlog_eq']
  exact tame_tail Filt.tame_log hg K

/-! ### Transfer from truncations -/

/-- `f K` approximates the integral matrix `x` to depth `K`. -/
structure Apx (f : ℕ → PMat p d) (x : PMat p d) : Prop where
  mem : Dp 0 x
  sub : ∀ K : ℕ, Dp K (x - f K)

namespace Apx
variable {f g : ℕ → PMat p d} {x y : PMat p d}

theorem const (hx : Dp 0 x) : Apx (fun _ => x) x := ⟨hx, fun K => by simpa using Dp.zero K⟩

theorem mem' (h : Apx f x) (K : ℕ) : Dp 0 (f K) := by
  simpa using h.mem.sub ((h.sub K).mono (j := 0) (by omega))

theorem mul (h : Apx f x) (h' : Apx g y) : Apx (fun K => f K * g K) (x * y) := by
  refine ⟨h.mem.mul h'.mem, fun K => ?_⟩
  have : x * y - f K * g K = (x - f K) * y + f K * (y - g K) := by noncomm_ring
  rw [this]
  exact ((h.sub K).mul' h'.mem (by omega)).add ((h.mem' K).mul' (h'.sub K) (by omega))

theorem pow (h : Apx f x) (n : ℕ) : Apx (fun K => f K ^ n) (x ^ n) := by
  induction n with
  | zero => simpa using const (Dp.one (p := p) (d := d))
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem dp {i : ℤ} (h : Apx f x) (hf : ∀ K : ℕ, 3 ≤ K → i ≤ K → Dp i (f K)) : Dp i x :=
  ((h.sub (i.toNat + 3)).mono (by omega)).of_sub (hf _ (by omega) (by omega))

theorem dp_sub {i : ℤ} (h : Apx f x) (hf : ∀ K : ℕ, 3 ≤ K → i ≤ K → Dp i (f K - y)) :
    Dp i (x - y) :=
  ((h.sub (i.toNat + 3)).mono (by omega)).trans (hf _ (by omega) (by omega))

theorem eq (h : Apx f x) (h' : Apx g y) (hf : ∀ K : ℕ, 3 ≤ K → Dp K (f K - g K)) : x = y :=
  Dp.eq_of_sub fun K => (((h.sub (K + 3)).trans (hf _ (by omega))).trans
    (h'.sub (K + 3)).symm).mono (by omega)

theorem eq_const (h : Apx f x) (hf : ∀ K : ℕ, 3 ≤ K → Dp K (f K - y)) : x = y :=
  Dp.eq_of_sub fun K => ((h.sub (K + 3)).trans (hf _ (by omega))).mono (by omega)

end Apx

variable {a b i j : ℤ} {x y g h : PMat p d}

theorem dp_pexp (ha : 2 ≤ a) (hx : Dp a x) : Dp a (pexp x - 1) := by
  have hx2 := hx.mono ha
  have := (pexp_sub_texp hx2 (a.toNat + 3)).mono (j := a) (by omega)
  exact this.trans (Filt.texp_sub_one_mem (V := pfilt p d) (by omega) hx)

theorem dp_plog (ha : 2 ≤ a) (hg : Dp a (g - 1)) : Dp a (plog g) := by
  have := (plog_sub_tlog (hg.mono ha) (a.toNat + 3)).mono (j := a) (by omega)
  exact this.of_sub (Filt.tlog_mem (V := pfilt p d) (by omega) hg)

theorem dp_zero_of_sub_one (hg : Dp 2 (g - 1)) : Dp 0 g := (hg.mono (by omega)).of_sub Dp.one

theorem apx_pexp (hx : Dp 2 x) : Apx (fun K => texp K x) (pexp x) :=
  ⟨dp_zero_of_sub_one (dp_pexp le_rfl hx), pexp_sub_texp hx⟩

theorem dp_mul_sub_one (ha : 0 ≤ a) (hg : Dp a (g - 1)) (hh : Dp a (h - 1)) :
    Dp a (g * h - 1) := Filt.mul_sub_one_mem (V := pfilt p d) ha hg hh

theorem dp_plog_sub (hg : Dp 2 (g - 1)) (hh : Dp 2 (h - 1)) (hd : Dp j (g - h)) :
    Dp j (plog g - plog h) := by
  have h1 := plog_sub_tlog hg (j.toNat + 3)
  have h2 := plog_sub_tlog hh (j.toNat + 3)
  exact (h1.mono (j := j) (by omega)).trans ((Dp.trans
    (Filt.tlog_sub_mem (V := pfilt p d) (by omega) hg hh hd) (h2.symm.mono (by omega))))

theorem dp_pexp_sub (hx : Dp 2 x) (hy : Dp 2 y) (hd : Dp j (x - y)) :
    Dp j (pexp x - pexp y) := by
  have h1 := pexp_sub_texp hx (j.toNat + 3)
  have h2 := pexp_sub_texp hy (j.toNat + 3)
  exact (h1.mono (j := j) (by omega)).trans ((Dp.trans
    (Filt.texp_sub_mem (V := pfilt p d) (by omega) hx hy hd) (h2.symm.mono (by omega))))

theorem dp_of_pexp_sub (hx : Dp 2 x) (hy : Dp 2 y) (hd : Dp j (pexp x - pexp y)) :
    Dp j (x - y) := by
  have h1 := (pexp_sub_texp hx (j.toNat + 3)).mono (j := j) (by omega)
  have h2 := (pexp_sub_texp hy (j.toNat + 3)).mono (j := j) (by omega)
  exact (Filt.texp_sub_mem_iff (V := pfilt p d) (K := j.toNat + 3) (by omega) le_rfl hx hy).1
    ((h1.symm.trans hd).trans h2)

theorem dp_pexp_rem (ha : 2 ≤ a) (hx : Dp a x) : Dp (a + a - 1) (pexp x - 1 - x) := by
  have h1 := (pexp_sub_texp (hx.mono ha) ((a + a).toNat + 3)).mono (j := a + a - 1) (by omega)
  have h2 : Dp (a + a - 1) (texp ((a + a).toNat + 3) x - 1 - x) :=
    Filt.texp_rem (V := pfilt p d) (by omega) (by omega) hx
  convert h1.add h2 using 1; abel

theorem dp_plog_rem (ha : 2 ≤ a) (hg : Dp a (g - 1)) : Dp (a + a - 1) (plog g - (g - 1)) := by
  have h1 := (plog_sub_tlog (hg.mono ha) ((a + a).toNat + 3)).mono (j := a + a - 1) (by omega)
  exact h1.trans (Filt.tlog_rem (V := pfilt p d) (by omega) (by omega) hg)

theorem apx_plog {f : ℕ → PMat p d} (hf : Apx f g) (hg : Dp 2 (g - 1)) :
    Apx (fun K => tlog (K + 3) (f (K + 3))) (plog g) := by
  refine ⟨(dp_plog le_rfl hg).mono (by omega), fun K => ?_⟩
  have hd : Dp ((K + 3 : ℕ)) (g - f (K + 3)) := hf.sub _
  have hf2 : Dp 2 (f (K + 3) - 1) := (hd.symm.mono (by omega)).trans hg
  exact ((dp_plog_sub hg hf2 hd).trans (plog_sub_tlog hf2 _)).mono (by omega)

/-- Transfer of a statement about the logarithm. -/
theorem apx_plog_dp {f : ℕ → PMat p d} (hf : Apx f g) (hg : Dp 2 (g - 1))
    (hK : ∀ K : ℕ, 3 ≤ K → j ≤ K → Dp j (tlog K (f K) - y)) : Dp j (plog g - y) :=
  (apx_plog hf hg).dp_sub fun K _ hK' => hK _ (by omega) (by omega)

theorem plog_pexp (hx : Dp 2 x) : plog (pexp x) = x :=
  (apx_plog (apx_pexp hx) (dp_pexp le_rfl hx)).eq_const fun K _ =>
    Dp.mono (Filt.tlog_texp (V := pfilt p d) (by omega) le_rfl hx) (by omega)

theorem pexp_plog (hg : Dp 2 (g - 1)) : pexp (plog g) = g :=
  (apx_pexp (dp_plog le_rfl hg)).eq_const fun K hK =>
    Dp.trans (Filt.texp_sub_mem (V := pfilt p d) (by omega) (dp_plog le_rfl hg)
      (Filt.tlog_mem (V := pfilt p d) (by omega) hg) (plog_sub_tlog hg K))
      (Filt.texp_tlog (V := pfilt p d) (by omega) le_rfl hg)

theorem pexp_mul_neg (hx : Dp 2 x) : pexp x * pexp (-x) = 1 :=
  ((apx_pexp hx).mul (apx_pexp hx.neg)).eq_const fun K _ =>
    Filt.texp_mul_neg (V := pfilt p d) (by omega) le_rfl hx

theorem pexp_neg_mul (hx : Dp 2 x) : pexp (-x) * pexp x = 1 := by
  simpa using pexp_mul_neg hx.neg

theorem pexp_pow (hx : Dp 2 x) (n : ℕ) : pexp x ^ n = pexp (n • x) :=
  ((apx_pexp hx).pow n).eq (apx_pexp (hx.nsmul n)) fun K _ =>
    Filt.texp_nsmul (V := pfilt p d) (by omega) le_rfl hx n

theorem pexp_zero : pexp (0 : PMat p d) = 1 := by
  simpa using (pexp_pow (Dp.zero (p := p) (d := d) 2) 0).symm

theorem plog_one : plog (1 : PMat p d) = 0 := by
  rw [← pexp_zero, plog_pexp (Dp.zero 2)]

theorem plog_mul (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : Dp a x) (hy : Dp b y) :
    Dp (a + b - 2) (plog (pexp x * pexp y) - (x + y)) :=
  apx_plog_dp ((apx_pexp (hx.mono ha)).mul (apx_pexp (hy.mono hb)))
    (dp_mul_sub_one (by omega) (dp_pexp le_rfl (hx.mono ha)) (dp_pexp le_rfl (hy.mono hb)))
    fun K _ hK => Filt.tlog_texp_mul (V := pfilt p d) (by omega) ha hb hx hy hK le_rfl

/-- `log (exp (-x) exp y) = y - x + O(p^(j+a-2))` when `y - x ∈ p^j M_d(ℤ_p)`. -/
theorem plog_neg_mul (ha : 2 ≤ a) (haj : a ≤ j) (hx : Dp a x) (hxy : Dp j (y - x)) :
    Dp (j + a - 2) (plog (pexp (-x) * pexp y) - (y - x)) :=
  have hy : Dp 2 y := (hxy.mono (ha.trans haj)).of_sub (hx.mono ha)
  apx_plog_dp ((apx_pexp (hx.mono ha).neg).mul (apx_pexp hy))
    (dp_mul_sub_one (by omega) (dp_pexp le_rfl (hx.mono ha).neg) (dp_pexp le_rfl hy))
    fun K _ hK => Filt.tlog_neg_mul (V := pfilt p d) (by omega) ha haj hx hxy hK le_rfl

theorem pexp_neg_mul_sub_one (hx : Dp 2 x) (y : PMat p d) :
    pexp (-x) * pexp y - 1 = pexp (-x) * (pexp y - pexp x) := by
  rw [mul_sub, pexp_neg_mul hx]

theorem dp_neg_mul_iff (hx : Dp 2 x) (hy : Dp 2 y) :
    Dp j (pexp (-x) * pexp y - 1) ↔ Dp j (y - x) := by
  rw [pexp_neg_mul_sub_one hx]
  constructor
  · intro h
    have := (apx_pexp hx).mem.mul' h (k := j) (by omega)
    rw [← mul_assoc, pexp_mul_neg hx, one_mul] at this
    exact dp_of_pexp_sub hy hx this
  · exact fun h => (apx_pexp hx.neg).mem.mul' (dp_pexp_sub hy hx h) (by omega)

theorem conj_rem (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : Dp a x) (hy : Dp b y) :
    Dp (a + a + b - 4) (pexp x * y * pexp (-x) - y - (x * y - y * x)) := by
  rw [sub_sub]
  exact (((apx_pexp (hx.mono ha)).mul (Apx.const (hy.mono (by omega)))).mul
    (apx_pexp (hx.mono ha).neg)).dp_sub fun K hK hK' => by
      rw [← sub_sub]
      exact Filt.conj_rem (V := pfilt p d) hK ha hb hx hy hK' le_rfl

theorem dp_comm_sub_one {g' h' : PMat p d} (hg : Dp a (g - 1)) (hh : Dp b (h - 1))
    (hg' : g * g' = 1) (hh' : h * h' = 1) (mg : Dp 0 g') (mh : Dp 0 h') :
    Dp (a + b) (g * h * g' * h' - 1) := by
  have e : g * h * g' * h' - 1 = ((g - 1) * (h - 1) - (h - 1) * (g - 1)) * g' * h' := by
    have : ((g - 1) * (h - 1) - (h - 1) * (g - 1)) = g * h - h * g := by noncomm_ring
    rw [this, sub_mul, sub_mul, mul_assoc h g, hg', mul_one, hh']
  rw [e]
  exact (((hg.mul hh).sub (hh.mul' hg (by omega))).mul' mg (k := a + b) (by omega)).mul' mh
    (by omega)

theorem dp_comm (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : Dp a x) (hy : Dp b y) :
    Dp (a + b) (pexp x * pexp y * pexp (-x) * pexp (-y) - 1) :=
  dp_comm_sub_one (dp_pexp ha hx) (dp_pexp hb hy) (pexp_mul_neg (hx.mono ha))
    (pexp_mul_neg (hy.mono hb)) (apx_pexp (hx.mono ha).neg).mem (apx_pexp (hy.mono hb).neg).mem

theorem plog_comm (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : Dp a x) (hy : Dp b y) :
    Dp (a + b + min a b - 4)
      (plog (pexp x * pexp y * pexp (-x) * pexp (-y)) - (x * y - y * x)) :=
  apx_plog_dp ((((apx_pexp (hx.mono ha)).mul (apx_pexp (hy.mono hb))).mul
    (apx_pexp (hx.mono ha).neg)).mul (apx_pexp (hy.mono hb).neg))
    ((dp_comm ha hb hx hy).mono (by omega))
    fun K hK hK' => Filt.tlog_comm (V := pfilt p d) hK ha hb hx hy hK' (by omega) (by omega)

/-- The exponential calculus in `M_d(ℤ_p)`. -/
theorem expCalc : Shared.ExpCalcC := by
  intro p d _ a b x y ha hb hx hy
  rw [deep_iff] at hx hy
  have ha' : (2 : ℤ) ≤ a := by omega
  have hb' : (2 : ℤ) ≤ b := by omega
  have hx2 := hx.mono ha'
  have hy2 := hy.mono hb'
  have hx1 : Dp a (1 + x - 1) := by rwa [add_sub_cancel_left]
  simp only [deep_iff]
  refine ⟨dp_pexp ha' hx, plog_pexp hx2, dp_plog ha' hx1, pexp_plog (hx1.mono ha'),
    pexp_mul_neg hx2, fun k => by rw [Nat.cast_smul_eq_nsmul, pexp_pow hx2],
    dp_mul_sub_one (by omega) (dp_pexp (by omega) (hx.mono (by omega)))
      (dp_pexp (by omega) (hy.mono (by omega))),
    (plog_mul ha' hb' hx hy).mono (by omega), (plog_comm ha' hb' hx hy).mono (by omega),
    (dp_comm ha' hb' hx hy).mono (by omega), (conj_rem ha' hb' hx hy).mono (by omega),
    fun j _ _ => dp_neg_mul_iff hx2 hy2⟩

/-! ### The exact-sum word -/

theorem apx_word {N : ℕ} (W : List (Fin N × Bool)) {x : Fin N → PMat p d}
    (hx : ∀ i, Dp 2 (x i)) : Apx (fun K => Filt.tword K W x) (evalWord W x) := by
  induction W with
  | nil => exact Apx.const Dp.one
  | cons t W ih =>
    have e1 : evalWord (t :: W) x =
        (if t.2 then pexp (x t.1) else pexp (-x t.1)) * evalWord W x := rfl
    rw [e1]
    refine Apx.mul (f := fun K => if t.2 then texp K (x t.1) else texp K (-x t.1)) ?_ ih
    split_ifs
    · exact apx_pexp (hx _)
    · exact apx_pexp (hx _).neg

theorem dp_word {N : ℕ} (W : List (Fin N × Bool)) {x : Fin N → PMat p d} (ha : 2 ≤ a)
    (hx : ∀ i, Dp a (x i)) : Dp a (evalWord W x - 1) := by
  induction W with
  | nil => simpa [evalWord] using Dp.zero (p := p) (d := d) a
  | cons t W ih =>
    refine dp_mul_sub_one (by omega) (g := if t.2 then pexp (x t.1) else pexp (-x t.1)) ?_ ih
    split_ifs
    · exact dp_pexp ha (hx _)
    · exact dp_pexp ha (hx _).neg

/-- **The exact-sum word.** -/
theorem exactSum : Shared.ExactSumC := by
  intro N k
  obtain ⟨w, D, hD, hw⟩ := exists_isSumWord.{0} (Fin N) (3 * k + 2)
  rw [← FreeGroup.mk_toWord (x := w)] at hw
  refine ⟨w.toWord, D, 16, hD, fun p d a _ x ha hx => ?_⟩
  simp only [deep_iff] at hx ⊢
  have ha' : (2 : ℤ) ≤ a := by omega
  have hw1 := dp_word w.toWord ha' hx
  refine ⟨hw1, ?_⟩
  obtain ⟨r, hr1, hr2, hr3⟩ : ∃ r : ℕ, 2 * r ≤ a ∧ a ≤ 3 * r ∧ 1 ≤ r :=
    ⟨a / 2, by omega, by omega, by omega⟩
  let V := (pfilt p d).coarse r (by omega)
  have hV : ∀ i : ℤ, ∀ z, z ∈ V.F i ↔ Dp (r * i) z := fun _ _ => Iff.rfl
  have hxV : ∀ i, x i ∈ V.F 2 := fun i => (hV _ _).2 ((hx i).mono (by omega))
  have hle : k * a ≤ r * (3 * k + 2) := by nlinarith
  have hle' : ((k * a : ℕ) : ℤ) ≤ r * ((3 * k + 2 : ℕ) : ℤ) := by exact_mod_cast hle
  rw [Nat.cast_smul_eq_nsmul, ← natCast_zsmul]
  refine apx_plog_dp (apx_word w.toWord fun i => (hx i).mono ha') (hw1.mono ha')
    fun K hK hK' => ?_
  have hK2 : (k * a : ℤ) ≤ r * K := by
    push_cast at hK'
    nlinarith [(by exact_mod_cast hr3 : (1 : ℤ) ≤ r), (Nat.cast_nonneg K : (0 : ℤ) ≤ K)]
  refine ((hV _ _).1 (Filt.tlog_tword (V := V) (K := K) hw (by omega) le_rfl hxV
    (j := min (K : ℤ) (3 * k + 2 : ℕ)) (min_le_left _ _) (by omega))).mono ?_
  rcases min_choice (K : ℤ) (3 * k + 2 : ℕ) with h | h <;> rw [h]
  · exact_mod_cast hK2
  · exact hle'

end

end Calculus
