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

public import SuperApproximation.Calculus.Lattice
public import SuperApproximation.Nori.Separability

/-!
# Decomposition of a number field over `ℚ_p`, seen inside matrices
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open Shared (QMat QVec PMat toP IntM IntV LieModel)
open scoped TensorProduct NumberField
open NumberField (integralBasis)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
set_option linter.unusedSimpArgs false

/-! ### The spectral norm -/

section Spec
variable {p : ℕ} [hp : Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L]

variable (p) in
/-- The spectral norm. -/
abbrev sn (x : L) : ℝ := spectralNorm ℚ_[p] L x

theorem sn_mul (x y : L) : sn p (x * y) = sn p x * sn p y := spectralAlgNorm_mul x y
theorem sn_one : sn p (1 : L) = 1 := spectralNorm_one
theorem sn_nonneg (x : L) : 0 ≤ sn p x := spectralNorm_nonneg x
theorem sn_pow (x : L) (n : ℕ) : sn p (x ^ n) = sn p x ^ n := by
  induction n with
  | zero => simp [sn_one]
  | succ n ih => rw [pow_succ, pow_succ, sn_mul, ih]
theorem sn_smul (r : ℚ_[p]) (x : L) : sn p (r • x) = ‖r‖ * sn p x :=
  spectralNorm_smul r (Algebra.IsAlgebraic.isAlgebraic x)
theorem sn_zsmul (r : ℤ) (x : L) : sn p ((p : ℚ_[p]) ^ r • x) = (p : ℝ) ^ (-r) * sn p x := by
  rw [sn_smul, Padic.norm_p_zpow]
theorem sn_inv (x : L) : sn p x⁻¹ = (sn p x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, sn, spectralNorm_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← sn_mul, mul_inv_cancel₀ hx, sn_one])
theorem sn_pos {x : L} (hx : x ≠ 0) : 0 < sn p x :=
  spectralNorm_zero_lt hx (Algebra.IsAlgebraic.isAlgebraic x)
theorem sn_add_le {x y : L} {R : ℝ} (hx : sn p x ≤ R) (hy : sn p y ≤ R) : sn p (x + y) ≤ R :=
  (isNonarchimedean_spectralNorm x y).trans (max_le hx hy)
theorem sn_int_mul (z : ℤ) (x : L) : sn p ((z : L) * x) ≤ sn p x := by
  rw [← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℚ_[p], sn_smul]
  exact mul_le_of_le_one_left (sn_nonneg x) (Padic.norm_int_le_one z)

theorem ds_trace {x : L} (hx : sn p x ≤ 1) : Ds 0 (Algebra.trace ℚ_[p] L x) := by
  rw [trace_eq_finrank_mul_minpoly_nextCoeff]
  have h := (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x))).1 hx
  have : Ds 0 (minpoly ℚ_[p] x).nextCoeff := by
    unfold Polynomial.nextCoeff
    split_ifs
    · exact Ds.zero 0
    · simpa [Ds] using h _
  simpa using (Ds.nat _).mul this.neg

/-- Elements whose powers are bounded have norm at most one. -/
theorem sn_le_one_of_pow {x : L} (R : ℝ) (h : ∀ n : ℕ, sn p x ^ n ≤ R) : sn p x ≤ 1 := by
  by_contra hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (not_le.1 hc)
  exact absurd (h n) (not_le.2 hn)

end Spec

/-! ### Dual bases -/

section
variable (K : Type) [Field K] [NumberField K]

/-- Index of an integral basis. -/
abbrev KI : Type := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

/-- An integral basis. -/
def ob (j : KI K) : 𝓞 K := NumberField.RingOfIntegers.basis K j

open Classical in
/-- The trace dual basis. -/
def db (j : KI K) : K := (integralBasis K).traceDual j

variable {K}

theorem sum_db (a : K) : ∑ j, Algebra.trace ℚ K (a * ob K j) • db K j = a := by
  classical
  conv_rhs => rw [← (integralBasis K).traceDual.sum_repr a]
  simp [ob, db]

theorem sum_ob (a : K) : ∑ j, Algebra.trace ℚ K (a * db K j) • (ob K j : K) = a := by
  classical
  conv_rhs => rw [← (integralBasis K).sum_repr a]
  refine sum_congr rfl fun j _ => ?_
  have := Module.Basis.traceDual_repr_apply (integralBasis K).traceDual a j
  rw [Module.Basis.traceDual_traceDual] at this
  simp [ob, db, this]

theorem exists_int_ob (a : 𝓞 K) : ∃ z : KI K → ℤ, ∑ j, (z j : K) * ob K j = a := by
  refine ⟨fun j => (NumberField.RingOfIntegers.basis K).repr a j, ?_⟩
  have := congrArg (algebraMap (𝓞 K) K) ((NumberField.RingOfIntegers.basis K).sum_repr a)
  rw [map_sum] at this
  simpa [ob] using this

end
section
variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [NumberField K]

/-- `ℚ_p ⊗ K`. -/
abbrev KA : Type := ℚ_[p] ⊗[ℚ] K

variable {K}

theorem trace_tmul (a : K) : Algebra.trace ℚ_[p] (KA p K) (1 ⊗ₜ a) = (Algebra.trace ℚ K a : ℚ_[p]) := by
  rw [Algebra.trace_apply, ← Algebra.baseChange_lmul, LinearMap.trace_baseChange]; rfl

theorem tmul_eq (r : ℚ_[p]) (a : K) : (r ⊗ₜ a : KA p K) = r • (1 ⊗ₜ a : KA p K) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem KA_expand (u v : KI K → K)
    (h : ∀ a, ∑ j, Algebra.trace ℚ K (a * u j) • v j = a) (x : KA p K) :
    ∑ j, Algebra.trace ℚ_[p] (KA p K) (x * (1 ⊗ₜ u j)) • (1 ⊗ₜ v j : KA p K) = x:= by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    rw [tmul_eq]
    conv_rhs => rw [← h a]
    simp only [smul_mul_assoc, map_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, trace_tmul,
      TensorProduct.tmul_sum, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_smul, TensorProduct.tmul_smul, Rat.cast_smul_eq_qsmul]
  | add x y hx hy =>
    simp only [add_mul, map_add, add_smul, sum_add_distrib, hx, hy]

/-! ### Decomposition into fields -/

variable (K) in
/-- A decomposition of `ℚ_p ⊗ K` into fields. -/
structure KDec where
  n : ℕ
  L : Fin n → Type
  [field : ∀ k, Field (L k)]
  [alg : ∀ k, Algebra ℚ_[p] (L k)]
  E : KA p K ≃ₐ[ℚ_[p]] ∀ k, L k

attribute [instance] KDec.field KDec.alg

variable (K) in
theorem nonempty_kdec : Nonempty (KDec p K) := by
  have := Algebra.FormallyEtale.of_isSeparable ℚ K
  obtain ⟨I, _, L, _, _, E, _⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod ℚ_[p] (KA p K)).1 inferInstance
  have := Fintype.ofFinite I
  let f := (Fintype.equivFin I).symm
  exact ⟨⟨Fintype.card I, fun k => L (f k), E.trans (AlgEquiv.piCongrLeft' ℚ_[p] L f.symm)⟩⟩

variable (K) in
def kdec : KDec p K := (nonempty_kdec p K).some

namespace KDec
variable {p} (C : KDec p K)

/-- Projection to a factor. -/
def pr (k : Fin C.n) : KA p K →ₐ[ℚ_[p]] C.L k := (Pi.evalAlgHom ℚ_[p] C.L k).comp C.E.toAlgHom

/-- Inclusion of a factor. -/
def inc (k : Fin C.n) : C.L k →ₗ[ℚ_[p]] KA p K :=
  C.E.symm.toLinearMap ∘ₗ LinearMap.single ℚ_[p] C.L k

instance (k : Fin C.n) : FiniteDimensional ℚ_[p] (C.L k) :=
  Module.Finite.of_surjective (C.pr k).toLinearMap fun x =>
    ⟨C.inc k x, by simp [pr, inc]⟩

theorem pr_apply (k : Fin C.n) (x : KA p K) : C.pr k x = C.E x k := rfl
theorem E_inc (k : Fin C.n) (x : C.L k) : C.E (C.inc k x) = Pi.single k x := by simp [inc]
@[simp] theorem pr_inc (k : Fin C.n) (x : C.L k) : C.pr k (C.inc k x) = x := by simp [pr_apply, E_inc]
theorem inc_mul (k : Fin C.n) (x y : C.L k) : C.inc k (x * y) = C.inc k x * C.inc k y :=
  C.E.injective (by simp only [map_mul, E_inc, Pi.single_mul])
theorem inc_mul_right (k : Fin C.n) (x : C.L k) (y : KA p K) :
    C.inc k x * y = C.inc k (x * C.pr k y) := C.E.injective (by
  rw [map_mul, E_inc, E_inc]; ext l
  by_cases h : l = k
  · subst h; simp [pr_apply]
  · simp [h])
theorem inc_mul_inc {k l : Fin C.n} (h : k ≠ l) (x : C.L k) (y : C.L l) :
    C.inc k x * C.inc l y = 0 := by
  rw [inc_mul_right, pr_apply, E_inc, Pi.single_eq_of_ne h, mul_zero, map_zero]
theorem sum_inc (y : KA p K) : ∑ k, C.inc k (C.pr k y) = y := C.E.injective (by
  rw [map_sum]; simp only [E_inc, pr_apply]; exact Finset.univ_sum_single _)
theorem inc_inj (k : Fin C.n) : Function.Injective (C.inc k) :=
  Function.LeftInverse.injective (C.pr_inc k)

theorem trace_inc (k : Fin C.n) (x : C.L k) :
    Algebra.trace ℚ_[p] (KA p K) (C.inc k x) = Algebra.trace ℚ_[p] (C.L k) x := by
  rw [Algebra.trace_apply, Algebra.trace_apply]
  have h1 : Algebra.lmul ℚ_[p] (KA p K) (C.inc k x) =
      (C.inc k ∘ₗ Algebra.lmul ℚ_[p] (C.L k) x) ∘ₗ (C.pr k).toLinearMap :=
    LinearMap.ext fun y => (C.inc_mul_right k x y)
  rw [h1, LinearMap.trace_comp_comm']
  congr 1
  exact LinearMap.ext fun y => C.pr_inc k _

theorem sn_ob (k : Fin C.n) (j : KI K) : sn p (C.pr k (1 ⊗ₜ (ob K j : K))) ≤ 1 := by
  let f : K →+* C.L k := (C.pr k).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  change sn p (f (ob K j)) ≤ 1
  set R := ∑ l, sn p (f (ob K l))
  have hR : 0 ≤ R := sum_nonneg fun _ _ => sn_nonneg _
  refine sn_le_one_of_pow R fun n => ?_
  obtain ⟨z, hz⟩ := exists_int_ob (ob K j ^ n)
  rw [← sn_pow, show f (ob K j) ^ n = f ((ob K j ^ n : 𝓞 K) : K) by simp, ← hz, map_sum]
  refine sum_induction _ (fun y => sn p y ≤ R) (fun _ _ => sn_add_le) (by simpa [sn, spectralNorm_zero] using hR)
    fun l _ => ?_
  rw [map_mul, map_intCast]
  exact (sn_int_mul _ _).trans
    (single_le_sum (f := fun l => sn p (f (ob K l))) (fun _ _ => sn_nonneg _) (mem_univ l))

theorem n_le : C.n ≤ Module.finrank ℚ K := by
  have h : Module.finrank ℚ_[p] (KA p K) = Module.finrank ℚ K := Module.finrank_baseChange
  rw [← h, C.E.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  calc C.n = ∑ _k : Fin C.n, 1 := by simp
    _ ≤ _ := sum_le_sum fun k _ => Module.finrank_pos

end KDec

/-! ### Inside matrices -/

/-- A faithful multiplicative embedding of `K` into matrices. -/
structure KEmb (K : Type) [Field K] [NumberField K] (D : ℕ) where
  s : K →ₗ[ℚ] QMat D
  mul : ∀ a b, s (a * b) = s a * s b
  inj : Function.Injective s
  int : ∀ a : 𝓞 K, IntM (s a)

namespace KEmb
variable {D : ℕ} (S : KEmb K D)

/-- The trace, extended to all matrices. -/
def tr : QMat D →ₗ[ℚ] ℚ :=
  Algebra.trace ℚ K ∘ₗ (S.s.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 S.inj)).choose

theorem tr_s (a : K) : S.tr (S.s a) = Algebra.trace ℚ K a := by
  rw [tr, LinearMap.comp_apply, ← LinearMap.comp_apply _ S.s,
    (S.s.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 S.inj)).choose_spec]; rfl

/-- `s` over `ℚ_p`. -/
def sp (a : K) : PMat p D := tp p (S.s a)

/-- The trace over `ℚ_p`. -/
def trq : PMat p D →ₗ[ℚ_[p]] ℚ_[p] := extM fun y => (S.tr y : ℚ_[p])

theorem trq_tp (y : QMat D) : S.trq p (tp p y) = S.tr y :=
  extM_tp (Rat.castHom ℚ_[p]).toAddMonoidHom (fun r v => by simp) S.tr y

/-- `s` over `ℚ_p` as a linear map. -/
def spL : K →ₗ[ℚ] PMat p D where
  toFun := S.sp p
  map_add' a b := by simp [sp]
  map_smul' r a := by rw [sp, sp, map_smul, tp_smul]; rfl

/-- `s` on `ℚ_p ⊗ K`. -/
def φ : KA p K →ₗ[ℚ_[p]] PMat p D := LinearMap.liftBaseChange ℚ_[p] (S.spL p)

variable {p}

@[simp] theorem φ_tmul (a : K) : S.φ p (1 ⊗ₜ a) = S.sp p a := LinearMap.liftBaseChange_one_tmul ..
@[simp] theorem φ_one : S.φ p 1 = S.sp p 1 := S.φ_tmul 1

theorem φ_mul (x y : KA p K) : S.φ p (x * y) = S.φ p x * S.φ p y:= by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul r' b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change (r * r') • S.sp p (a * b) = (r • S.sp p a) * (r' • S.sp p b)
      simp only [sp, S.mul, map_mul, smul_mul_smul_comm]

theorem trq_φ (x : KA p K) : S.trq p (S.φ p x) = Algebra.trace ℚ_[p] (KA p K) x:= by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | tmul r a => rw [tmul_eq, map_smul, map_smul, map_smul, φ_tmul, sp, trq_tp, tr_s, trace_tmul]

theorem expand_φ (u v : KI K → K)
    (h : ∀ a, ∑ j, Algebra.trace ℚ K (a * u j) • v j = a) (x : KA p K) :
    ∑ j, S.trq p (S.φ p x * S.sp p (u j)) • S.sp p (v j) = S.φ p x := by
  conv_rhs => rw [← KA_expand p u v h x]
  simp only [map_sum, map_smul, φ_mul, φ_tmul]
  simp only [← φ_tmul, ← φ_mul, trq_φ]

theorem range_φ : LinearMap.range (S.φ p) = spanP (Set.range S.s) := by
  rw [φ, LinearMap.range_liftBaseChange, spanP, ← Set.range_comp]; rfl

theorem φ_inj : Function.Injective (S.φ p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rw [← KA_expand p _ _ sum_db x]
  refine sum_eq_zero fun j _ => ?_
  rw [← S.trq_φ, φ_mul, hx, zero_mul, map_zero, zero_smul]

theorem dp_sp (a : 𝓞 K) : Dp 0 (S.sp p a) := dp_tp_int (S.int a)

theorem sp_mul (a b : K) : S.sp p (a * b) = S.sp p a * S.sp p b := by rw [sp, S.mul, map_mul]; rfl

variable (p) in
/-- The embedding of a factor. -/
def ι (k : Fin (kdec p K).n) : (kdec p K).L k →ₗ[ℚ_[p]] PMat p D := S.φ p ∘ₗ (kdec p K).inc k

variable {k : Fin (kdec p K).n}

theorem ι_apply (x : (kdec p K).L k) : S.ι p k x = S.φ p ((kdec p K).inc k x) := rfl
theorem ι_mul (x y : (kdec p K).L k) : S.ι p k (x * y) = S.ι p k x * S.ι p k y := by
  rw [ι_apply, KDec.inc_mul, φ_mul]; rfl
theorem ι_mul_φ (x : (kdec p K).L k) (y : KA p K) :
    S.ι p k x * S.φ p y = S.ι p k (x * (kdec p K).pr k y) := by
  rw [ι_apply, ι_apply, ← φ_mul, KDec.inc_mul_right]
theorem ι_ne : S.ι p k 1 ≠ 0 := fun h =>
  one_ne_zero ((kdec p K).inc_inj k (S.φ_inj (by simpa [ι_apply] using h)))

/-- The standing bounds at one prime. -/
structure Bd (c : ℕ) : Prop where
  db : ∀ j, Dp (-c) (S.sp p (db K j))
  tr : ∀ (i : ℤ) y, Dp i y → Ds (i - c) (S.trq p y)

variable {c : ℕ}

theorem Bd.dp_ι {S : KEmb K D} (h : S.Bd (p := p) c) {x : (kdec p K).L k} (hx : sn p x ≤ 1) :
    Dp (-c) (S.ι p k x) := by
  rw [ι_apply, ← S.expand_φ _ _ sum_db]
  refine Dp.sum fun j _ => ?_
  rw [← ι_apply, ← φ_tmul, ι_mul_φ, ι_apply, trq_φ, KDec.trace_inc]
  have : sn p (x * (kdec p K).pr k (1 ⊗ₜ (ob K j : K))) ≤ 1 := by
    rw [sn_mul]; exact (mul_le_of_le_one_right (sn_nonneg _) ((kdec p K).sn_ob k j)).trans hx
  simpa using ds_smul_dp (ds_trace this) (h.db j)

theorem Bd.dp_ι' {S : KEmb K D} {k : Fin (kdec p K).n} (h : S.Bd (p := p) c) {x : (kdec p K).L k} {i : ℤ}
    (hx : sn p x ≤ (p : ℝ) ^ (-i)) : Dp (i - c) (S.ι p k x) := by
  have h1 : sn p ((p : ℚ_[p]) ^ (-i) • x) ≤ 1 := by
    rw [sn_zsmul, neg_neg]
    calc _ ≤ (p : ℝ) ^ i * (p : ℝ) ^ (-i) := mul_le_mul_of_nonneg_left hx (zpow_pos p_pos _).le
      _ = 1 := by rw [← zpow_add₀ p_pos.ne']; simp
  have h2 := (dp_sc (i := i)).2 (h.dp_ι h1)
  rw [map_smul, sc, smul_smul, ← zpow_add₀ p_ne] at h2
  simpa [sub_eq_add_neg] using h2

theorem Bd.sn_le {S : KEmb K D} {k : Fin (kdec p K).n} (h : S.Bd (p := p) c) {x : (kdec p K).L k} (hx : Dp 0 (S.ι p k x)) :
    sn p x ≤ 1 := by
  by_contra hc
  push Not at hc
  have hx0 : x ≠ 0 := by rintro rfl; rw [sn, spectralNorm_zero] at hc; linarith
  have hpow : ∀ n : ℕ, Dp 0 (S.ι p k (x ^ (n + 1))) := fun n => by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ, ι_mul]; exact ih.mul' hx (by omega)
  refine S.ι_ne (k := k) (Dp.eq_zero fun N => ?_)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ ((N : ℤ) + c)) hc
  have h1 : sn p (x ^ (n + 1))⁻¹ ≤ (p : ℝ) ^ (-((N : ℤ) + c)) := by
    rw [sn_inv, sn_pow, _root_.zpow_neg]
    exact inv_anti₀ (zpow_pos p_pos _) (hn.le.trans (pow_le_pow_right₀ hc.le n.le_succ))
  have h2 := (hpow n).mul' (h.dp_ι' h1) (k := N) (by omega)
  rwa [← ι_mul, mul_inv_cancel₀ (pow_ne_zero _ hx0)] at h2

theorem Bd.sn_le' {S : KEmb K D} {k : Fin (kdec p K).n} (h : S.Bd (p := p) c) {x : (kdec p K).L k} {i : ℤ} (hx : Dp i (S.ι p k x)) :
    sn p x ≤ (p : ℝ) ^ (-i) := by
  have h1 : Dp 0 (S.ι p k ((p : ℚ_[p]) ^ (-i) • x)) := by
    rw [map_smul]; exact ((dp_sc (i := -i)).2 hx).mono (by omega)
  have h2 := h.sn_le h1
  rw [sn_zsmul, neg_neg] at h2
  rw [_root_.zpow_neg, ← one_div, le_div_iff₀' (zpow_pos p_pos _)]
  exact h2

theorem Bd.dp_inv {S : KEmb K D} {k : Fin (kdec p K).n} (h : S.Bd (p := p) c) {x : (kdec p K).L k} {i : ℤ}
    (hx : ¬ Dp (i + 1) (S.ι p k x)) : Dp (-i - 1 - c - c) (S.ι p k x⁻¹) := by
  have h1 : (p : ℝ) ^ (-(i + 1 + c)) < sn p x :=
    not_le.1 fun h' => hx ((h.dp_ι' h').mono (by omega))
  have h2 : sn p x⁻¹ ≤ (p : ℝ) ^ (-(-(i + 1 + c))) := by
    rw [sn_inv, neg_neg, ← inv_inv ((p : ℝ) ^ (i + 1 + c)), ← _root_.zpow_neg]
    exact inv_anti₀ (zpow_pos p_pos _) h1.le
  exact (h.dp_ι' h2).mono (by omega)

/-- Coordinates in the integral basis. -/
theorem Bd.coord {S : KEmb K D} (h : S.Bd (p := p) c) {i : ℤ} (x : KA p K) (hx : Dp i (S.φ p x)) :
    ∃ r : KI K → ℚ_[p], (∀ j, Ds (i - c - c) (r j)) ∧
      ∑ j, r j • S.sp p (ob K j) = S.φ p x :=
  ⟨_, fun j => (h.tr _ _ (hx.mul (h.db j))).mono (by omega), S.expand_φ _ _ sum_ob x⟩

theorem unif_bd : Unif fun c p _ => S.Bd (p := p) c := by
  have h1 := Unif.all fun j => unif_mat (S.s (db K j))
  have h2 : Unif fun c p _ => ∀ a b, Ds (-c) (S.tr (single a b 1) : ℚ_[p]) :=
    Unif.all fun a => Unif.all fun b => unif_rat _
  exact (h1.and h2).imp fun c p _ h => ⟨h.1, fun i y hy =>
    show Ds _ (∑ a, ∑ b, y a b * (S.tr (single a b 1) : ℚ_[p])) from
      Ds.sum fun a _ => Ds.sum fun b _ => Ds.mul (r := y a b) (hy a b) (h.2 a b)⟩

end KEmb
end

end

end Calculus.Ad
