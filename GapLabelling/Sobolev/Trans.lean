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

public import GapLabelling.Sobolev.Patch
public import GapLabelling.Sobolev.RealIso
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

section
/-!
# The model on `Fib`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace GapLabelling.Sobolev

open GapLabelling.Oper GapLabelling.Shared MeasureTheory Set Filter Topology ContinuousLinearMap Prof
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Conjugation -/

/-- Conjugation on `L2s`. -/
def cj : AntiInv L2s := vConj cConj

theorem cj_tp (a b : Bf) : cj.toFun (tp a b) = tp a b := by
  apply Lp.ext
  filter_upwards [coeFn_vConj cConj (tp a b), coeFn_tp a b] with z h1 h2
  change (vConj cConj).toFun _ z = _
  rw [h1, h2, cConj_apply, Complex.conj_ofReal]

theorem pr_cj (a b : Bf) (u : L2s) : pr a b (cj.toFun u) = conj (pr a b u) := by
  rw [pr_def, pr_def, ← cj.inner_map, cj_tp]

/-- Operators commuting with conjugation. -/
def Rl (T : L2s →L[ℂ] L2s) : Prop := ∀ u, T (cj.toFun u) = cj.toFun (T u)

theorem rl_mulT (a b : Bf) : Rl (mulT a b) := fun u => L2s_ext fun c d => by
  simp only [pr_cj, pr_mulT]
theorem rl_swp : Rl swp := fun u => L2s_ext fun c d => by simp only [pr_cj, pr_swp]
theorem rl_Ex : Rl Ex := fun u => L2s_ext fun c d => by simp [pr_cj, pr_Ex]

theorem dx_cj {u p : L2s} (h : Dx u p) : Dx (cj.toFun u) (cj.toFun p) := fun a ha b => by
  rw [pr_cj, pr_cj, ← map_add, h a ha b, map_zero]

theorem cj_mem {x : L3} (h : x ∈ H1s) : (cj.pi (Fin 3)).toFun x ∈ H1s :=
  ⟨dx_cj h.1, fun b hb a => by
    simp only [AntiInv.pi_apply, pr_cj, ← map_add, h.2 b hb a, map_zero]⟩

/-- Conjugation on `H1`. -/
def cjH : AntiInv H1 where
  toFun := LinearMap.mkContinuous
    { toFun := fun x => ⟨(cj.pi (Fin 3)).toFun x.1, cj_mem x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (cj.pi (Fin 3)).toFun x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smulₛₗ (cj.pi (Fin 3)).toFun r x.1) } 1
    fun x => by rw [one_mul]; exact ((cj.pi (Fin 3)).norm_map x.1).le
  invol x := Subtype.ext ((cj.pi (Fin 3)).invol x.1)
  norm_map x := (cj.pi (Fin 3)).norm_map x.1

@[simp] theorem u_cjH (f : H1) : H1.u (cjH.toFun f) = cj.toFun f.u := rfl
@[simp] theorem p_cjH (f : H1) : H1.p (cjH.toFun f) = cj.toFun f.p := rfl
@[simp] theorem q_cjH (f : H1) : H1.q (cjH.toFun f) = cj.toFun f.q := rfl

/-! ### Vector fields -/

/-- Vector fields. -/
abbrev L2v : Type := HSum (Fin 2) L2s

def mk2 (p q : L2s) : L2v := incl 0 p + incl 1 q

@[simp] theorem mk2_0 (p q : L2s) : mk2 p q 0 = p := by simp [mk2, incl_apply_ne]
@[simp] theorem mk2_1 (p q : L2s) : mk2 p q 1 = q := by simp [mk2, incl_apply_ne]

theorem L2v_ext {x y : L2v} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y :=
  hsum_ext fun i => by fin_cases i <;> assumption

theorem inner_L2v (x y : L2v) : ⟪x, y⟫_ℂ = ⟪x 0, y 0⟫_ℂ + ⟪x 1, y 1⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_fintype, Fin.sum_univ_two]

theorem norm_sq_L2v (x : L2v) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [(hasSum_sq x).unique (hasSum_fintype _), Fin.sum_univ_two]

/-- The gradient. -/
def gradH : H1 →L[ℂ] L2v := incl 0 ∘L H1.p + incl 1 ∘L H1.q

@[simp] theorem gradH_apply (f : H1) : gradH f = mk2 f.p f.q := rfl

/-- Rotation by a right angle. -/
def rotV : L2v →L[ℂ] L2v := slot 1 0 1 - slot 0 1 1

theorem rotV_apply (x : L2v) : rotV x = mk2 (-x 1) (x 0) :=
  L2v_ext (by simp [rotV, slot_apply, incl_apply_ne]) (by simp [rotV, slot_apply, incl_apply_ne])

theorem inner_rotV (g : H1) (x : L2v) : ⟪gradH g, rotV x⟫_ℂ = wdg (x 0) (x 1) g := by
  simp only [gradH_apply, rotV_apply, inner_L2v, mk2_0, mk2_1, inner_neg_right, wdg]; ring

/-! ### Instances for the isomorphisms -/

instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

instance sepHSum (n : ℕ) : TopologicalSpace.SeparableSpace (HSum (Fin n) L2s) := by
  have : Function.Surjective fun x : Fin n → L2s => ∑ i, incl i (x i) := fun y =>
    ⟨fun i => y i, sum_incl y⟩
  exact this.denseRange.separableSpace (by fun_prop)

/-- Disjoint intervals. -/
def ivl (n : ℕ) : Set ℝ := Ioo (1 / (n + 2)) (1 / (n + 1))

def ivB (n : ℕ) : Bf := Bf.ind (ivl n) measurableSet_Ioo

theorem ivl_sub (n : ℕ) : ivl n ⊆ Icc 0 1 := fun x hx =>
  ⟨le_trans (by positivity) hx.1.le, hx.2.le.trans (div_le_one_of_le₀ (by simp) (by positivity))⟩

theorem I_ivB_pos (n : ℕ) : 0 < (ivB n).I := by
  change 0 < ∫ x, (ivl n).indicator (fun _ => (1 : ℝ)) x ∂mu1
  rw [integral_indicator (show MeasurableSet (ivl n) from measurableSet_Ioo), mu1,
    Measure.restrict_restrict (show MeasurableSet (ivl n) from measurableSet_Ioo),
    inter_eq_left.2 (ivl_sub n)]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply_univ, ivl, Real.volume_Ioo]
  refine ENNReal.toReal_pos ?_ ENNReal.ofReal_ne_top
  rw [Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem ivB_apply (n : ℕ) (x : ℝ) : ivB n x = (ivl n).indicator (fun _ => (1 : ℝ)) x := rfl

theorem ivB_mul_ne {n m : ℕ} (h : n ≠ m) : ivB n * ivB m = Bf.const 0 := by
  have key : ∀ n m : ℕ, n < m → ∀ x, x ∈ ivl n → x ∈ ivl m → False := fun n m h x h1 h2 => by
    have : (1 : ℝ) / (m + 1) ≤ 1 / (n + 2) := one_div_le_one_div_of_le (by positivity) (by
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      linarith)
    linarith [h1.1, h2.2]
  ext x
  simp only [Bf.mul_apply, ivB_apply, Bf.const_apply]
  by_cases h1 : x ∈ ivl n
  · by_cases h2 : x ∈ ivl m
    · rcases lt_or_gt_of_ne h with h | h
      · exact (key _ _ h x h1 h2).elim
      · exact (key _ _ h x h2 h1).elim
    · simp [h2]
  · simp [h1]

theorem ivB_mul_self (n : ℕ) : ivB n * ivB n = ivB n := by
  ext x; by_cases h : x ∈ ivl n <;> simp [ivB_apply, h]

theorem not_fd_of_dual {E : Type} [AddCommGroup E] [Module ℂ E] (v : ℕ → E)
    (l : ℕ → E →ₗ[ℂ] ℂ) (h1 : ∀ n, l n (v n) ≠ 0) (h2 : ∀ n m, n ≠ m → l n (v m) = 0) :
    ¬ FiniteDimensional ℂ E := fun _ => by
  have : LinearIndependent ℂ v := linearIndependent_iff'.2 fun s g hg i hi => by
    have := congrArg (l i) hg
    rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hj => by
      rw [map_smul, h2 i j hj.symm, smul_zero]) (fun h => absurd hi h), map_smul] at this
    exact (smul_eq_zero.1 this).resolve_right (h1 i)
  have := this.finite
  exact not_finite ℕ

theorem not_fd_of (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] L2s)
    (v : ℕ → E) (hv : ∀ n, T (v n) = tp (ivB n) o1) : ¬ FiniteDimensional ℂ E :=
  not_fd_of_dual v (fun n => (pr (ivB n) o1 ∘L T).toLinearMap)
    (fun n => by
      simp only [coe_coe, comp_apply, hv, pr_tp, ivB_mul_self, o1_mul, Bf.I_const, mul_one]
      exact_mod_cast (I_ivB_pos n).ne')
    fun n m h => by simp [hv, pr_tp, ivB_mul_ne h]

theorem ex_isoH : ∃ e : H1 ≃ₗᵢ[ℂ] Fib, ∀ x, e (cjH.toFun x) = (kConj ℕ).toFun (e x) :=
  exists_real_iso cjH (not_fd_of H1 H1.p (fun n => H1.ten (mk' 0 (ivB n)) (const 1))
    fun n => H1.p_ten _ _)

theorem ex_isoV : ∃ e : L2v ≃ₗᵢ[ℂ] Fib,
    ∀ x, e ((cj.pi (Fin 2)).toFun x) = (kConj ℕ).toFun (e x) :=
  exists_real_iso _ (not_fd_of L2v (evl 0) (fun n => incl 0 (tp (ivB n) o1))
    fun n => incl_apply_self _ _)

def eH : H1 ≃ₗᵢ[ℂ] Fib := ex_isoH.choose
def eV : L2v ≃ₗᵢ[ℂ] Fib := ex_isoV.choose

theorem eH_cj (x : H1) : eH (cjH.toFun x) = (kConj ℕ).toFun (eH x) := ex_isoH.choose_spec x
theorem eV_cj (x : L2v) : eV ((cj.pi (Fin 2)).toFun x) = (kConj ℕ).toFun (eV x) :=
  ex_isoV.choose_spec x

/-! ### Transport of operators -/

section tr
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Transport of an operator to `Fib`. -/
def trp (e : E ≃ₗᵢ[ℂ] Fib) (e' : F ≃ₗᵢ[ℂ] Fib) (T : E →L[ℂ] F) : FOp :=
  (e'.toContinuousLinearEquiv : F →L[ℂ] Fib) ∘L T ∘L (e.symm.toContinuousLinearEquiv : Fib →L[ℂ] E)

@[simp] theorem trp_apply (e : E ≃ₗᵢ[ℂ] Fib) (e' : F ≃ₗᵢ[ℂ] Fib) (T : E →L[ℂ] F) (x : Fib) :
    trp e e' T x = e' (T (e.symm x)) := rfl

theorem isRe_trp {e : E ≃ₗᵢ[ℂ] Fib} {e' : F ≃ₗᵢ[ℂ] Fib} {c : AntiInv E} {c' : AntiInv F}
    (he : ∀ x, e (c.toFun x) = (kConj ℕ).toFun (e x))
    (he' : ∀ x, e' (c'.toFun x) = (kConj ℕ).toFun (e' x)) {T : E →L[ℂ] F}
    (hT : ∀ x, T (c.toFun x) = c'.toFun (T x)) : IsRe (trp e e' T) := by
  ext1 x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [AntiInv.op_apply, ← he, trp_apply, trp_apply, e.symm_apply_apply, e.symm_apply_apply, hT,
    he', (kConj ℕ).invol]

end tr

/-! ### Traces and hats as operators -/

/-- The trace operator in the first variable. -/
def txOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (e : Bool) (U P : E →L[ℂ] L2s) :
    E →L[ℂ] L2s :=
  if e then Ex ∘L (U + mulT lin.v o1 ∘L P) else Ex ∘L (U - mulT rlin.v o1 ∘L P)

theorem txOp_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (e : Bool)
    (U P : E →L[ℂ] L2s) (x : E) : txOp e U P x = txv e (U x) (P x) := by
  cases e <;> rfl

/-- The trace on side `s`. -/
def trH (s : Fin 4) : H1 →L[ℂ] L2s := txOp (high s) (H1.su s) (H1.sp s)

theorem pr_trH (s : Fin 4) (f : H1) (a b : Bf) : pr a b (trH s f) = a.I * f.tr s b := by
  rw [trH, txOp_apply, pr_txv]; rfl

theorem trH_eq_iff (s t : Fin 4) (f g : H1) : trH s f = trH t g ↔ ∀ b, f.tr s b = g.tr t b :=
  ⟨fun h b => by simpa [pr_trH] using congrArg (pr o1 b) h,
    fun h => L2s_ext fun a b => by rw [pr_trH, pr_trH, h]⟩

theorem trH_eq_zero_iff (s : Fin 4) (f : H1) : trH s f = 0 ↔ ∀ b, f.tr s b = 0 :=
  ⟨fun h b => by simpa [pr_trH] using congrArg (pr o1 b) h,
    fun h => L2s_ext fun a b => by simp [pr_trH, h]⟩

theorem trH_cj (s : Fin 4) (f : H1) : trH s (cjH.toFun f) = cj.toFun (trH s f) :=
  L2s_ext fun a b => by
    rw [pr_cj, pr_trH, pr_trH, map_mul, Complex.conj_ofReal]
    congr 1
    unfold H1.tr H1.su H1.sp
    split_ifs <;> simp only [comp_apply, u_cjH, p_cjH, q_cjH, rl_swp _] <;>
      (unfold tx t0 t1; split_ifs <;> simp [pr_cj])

/-- Embedding of traces into vector fields. -/
def trV (s : Fin 4) : H1 →L[ℂ] L2v := incl 0 ∘L trH s

theorem incl_inj {u v : L2s} : (incl 0 u : L2v) = incl 0 v ↔ u = v :=
  ⟨fun h => by simpa using congrArg (evl 0) h, fun h => h ▸ rfl⟩

/-- Multiplication on triples. -/
def mul3 (φ ψ : Prof) : L3 →L[ℂ] L3 :=
  slot 0 0 (mulT φ.v ψ.v) + slot 1 1 (mulT φ.v ψ.v) + slot 1 0 (mulT φ.d ψ.v) +
    slot 2 2 (mulT φ.v ψ.v) + slot 2 0 (mulT φ.v ψ.d)

theorem mul3_eq (φ ψ : Prof) (f : H1) : mul3 φ ψ f.1 = (H1.mul₀ φ ψ f).1 := by
  change _ = mk3 _ _ _
  refine L3_ext ?_ ?_ ?_ <;> simp [mul3, slot_apply, incl_apply_ne] <;> rfl

/-- Multiplication by `φ ⊗ ψ` on `H1`. -/
def mulH (φ ψ : Prof) : H1 →L[ℂ] H1 :=
  ((mul3 φ ψ ∘L H1s.subtypeL).codRestrict H1s fun f => by
    change mul3 φ ψ f.1 ∈ H1s
    rw [mul3_eq]; exact (H1.mul₀ φ ψ f).2)

theorem mulH_apply (φ ψ : Prof) (f : H1) : mulH φ ψ f = H1.mul₀ φ ψ f :=
  Subtype.ext (mul3_eq φ ψ f)

/-- Multiplication by the hat of corner `a`. -/
def hatH (a : Fin 4) : H1 →L[ℂ] H1 := mulH (ramp (bx a)) (ramp (by' a))

theorem hatH_apply (a : Fin 4) (f : H1) : hatH a f = H1.mul₀ (ramp (bx a)) (ramp (by' a)) f :=
  mulH_apply _ _ _

theorem hatH_cj (a : Fin 4) (f : H1) : hatH a (cjH.toFun f) = cjH.toFun (hatH a f) := by
  rw [hatH_apply, hatH_apply]
  refine H1.ext ?_ ?_ ?_ <;> simp [rl_mulT _ _ _]

theorem pr_mul_ramp (e : Bool) (c d : Bf) (u : L2s) :
    pr (c * (ramp e).d) d u = (if e then 1 else -1) * pr c d u := by
  rw [pr_congr_left (a' := c.smul (if e then 1 else -1)) d
    (fun x _ => by rw [Bf.mul_apply, ramp_d]; simp [mul_comm]), pr_smul_left]
  split_ifs <;> simp

theorem pr_mul_ramp' (e : Bool) (c d : Bf) (u : L2s) :
    pr c (d * (ramp e).d) u = (if e then 1 else -1) * pr c d u := by
  rw [pr_congr_right (b' := d.smul (if e then 1 else -1)) c
    (fun x _ => by rw [Bf.mul_apply, ramp_d]; simp [mul_comm]), pr_smul_right]
  split_ifs <;> simp

theorem pr_mul_rlin (c d : Bf) (u : L2s) :
    pr (c * (ramp false).v) d u = pr c d u - pr (c * (ramp true).v) d u := by
  rw [← pr_sub_left]
  exact pr_congr_left d (fun x _ => by simp [ramp, rlin_v]; ring) u

theorem pr_mul_rlin' (c d : Bf) (u : L2s) :
    pr c (d * (ramp false).v) u = pr c d u - pr c (d * (ramp true).v) u := by
  rw [← pr_sub_right]
  exact pr_congr_right c (fun x _ => by simp [ramp, rlin_v]; ring) u

theorem hatH_sum (f : H1) : ∑ a, hatH a f = f := by
  simp only [hatH_apply, Fin.sum_univ_four]
  have b0 : bx 0 = false ∧ by' 0 = false ∧ bx 1 = true ∧ by' 1 = false ∧ bx 2 = true ∧
    by' 2 = true ∧ bx 3 = false ∧ by' 3 = true := by decide
  simp only [b0]
  refine H1.ext ?_ ?_ ?_ <;> refine L2s_ext fun c d => ?_ <;>
    simp only [map_add, H1.u_mul₀, H1.p_mul₀, H1.q_mul₀, pr_mulT, pr_mul_ramp, pr_mul_ramp',
      pr_mul_rlin, pr_mul_rlin'] <;> simp <;> ring

/-- Action of a ramp on traces. -/
def tOp (e : Bool) : L2v →L[ℂ] L2v := slot 0 0 (mulT o1 (ramp e).v)

theorem trV_tOp (e : Bool) (s : Fin 4) (f g : H1)
    (h : ∀ b, f.tr s b = g.tr s (b * (ramp e).v)) : trV s f = tOp e (trV s g) := by
  simp only [trV, tOp, comp_apply, slot_apply, incl_apply_self, incl_inj]
  refine L2s_ext fun a b => ?_
  rw [pr_mulT, mul_o1, pr_trH, pr_trH, h]

theorem tr_hatH (s a : Fin 4) (f : H1) (b : Bf) : (hatH a f).tr s b =
    if a = sideLo s then f.tr s (b * rlin.v) else if a = sideHi s then f.tr s (b * lin.v)
    else 0 := by
  rw [hatH_apply, H1.tr_mul₀]
  rcases fin4 s with rfl | rfl | rfl | rfl <;> rcases fin4 a with rfl | rfl | rfl | rfl <;>
    simp [wt, along, across, vert, high, bx, by', corX, corY, sideLo, sideHi] <;> rfl

/-! ### The model -/

/-- The model of one square. -/
def sqM : Sq where
  grad := trp eH eV gradH
  J := trp eV eV rotV
  tr s := trp eH eV (trV s)
  one := eH H1.one
  hat a := trp eH eH (hatH a)
  hat1 _ := (1 / 4 : ℂ) • 1
  tlo := trp eV eV (tOp false)
  thi := trp eV eV (tOp true)

theorem cjV_incl (u : L2s) : (cj.pi (Fin 2)).toFun (incl 0 u) = incl 0 (cj.toFun u) :=
  (cj.pi_incl 0 u)

theorem re_grad : IsRe (trp eH eV gradH) :=
  isRe_trp (c := cjH) (c' := cj.pi (Fin 2)) eH_cj eV_cj fun f => L2v_ext (by simp) (by simp)
theorem re_rot : IsRe (trp eV eV rotV) :=
  isRe_trp (c := cj.pi (Fin 2)) (c' := cj.pi (Fin 2)) eV_cj eV_cj fun x => by
    rw [rotV_apply, rotV_apply]; exact L2v_ext (by simp) (by simp)
theorem re_tr (s : Fin 4) : IsRe (trp eH eV (trV s)) :=
  isRe_trp (c := cjH) (c' := cj.pi (Fin 2)) eH_cj eV_cj fun f => by
    simp only [trV, comp_apply, trH_cj, cjV_incl]
theorem re_hat (a : Fin 4) : IsRe (trp eH eH (hatH a)) :=
  isRe_trp (c := cjH) (c' := cjH) eH_cj eH_cj (hatH_cj a)

theorem trV_lo (s : Fin 4) (f : H1) : trV s (hatH (sideLo s) f) = tOp false (trV s f) :=
  trV_tOp false s _ f fun b => by rw [tr_hatH, ite_eq_left rfl]; rfl

theorem trV_hi (s : Fin 4) (f : H1) : trV s (hatH (sideHi s) f) = tOp true (trV s f) :=
  trV_tOp true s _ f fun b => by
    rw [tr_hatH, ite_eq_right (by fin_cases s <;> decide), ite_eq_left rfl]; rfl

theorem trV_off (s a : Fin 4) (f : H1) (h1 : a ≠ sideLo s) (h2 : a ≠ sideHi s) :
    trV s (hatH a f) = 0 := by
  rw [trV, comp_apply, (trH_eq_zero_iff s _).2 fun b => by
    rw [tr_hatH, ite_eq_right h1, ite_eq_right h2], map_zero]

theorem sqM_valid : sqM.Valid where
  real := ⟨re_grad, re_rot, re_tr, re_hat⟩
  J_sq := by
    ext1 x
    change eV (rotV (eV.symm (eV (rotV (eV.symm x))))) = -x
    have : rotV (rotV (eV.symm x)) = -eV.symm x := by
      rw [rotV_apply, rotV_apply]; exact L2v_ext (by simp) (by simp)
    rw [eV.symm_apply_apply, this, map_neg, eV.apply_symm_apply]
  J_star := star_eq_of_inner fun x y => by
    change ⟪-eV (rotV (eV.symm x)), y⟫_ℂ = ⟪x, eV (rotV (eV.symm y))⟫_ℂ
    obtain ⟨x, rfl⟩ := eV.surjective x
    obtain ⟨y, rfl⟩ := eV.surjective y
    simp only [eV.symm_apply_apply, ← map_neg, eV.inner_map_map, rotV_apply, inner_L2v,
      lp.coeFn_neg, Pi.neg_apply, mk2_0, mk2_1, neg_neg, inner_neg_left, inner_neg_right]
    ring
  one_ne := fun h => by
    have := congrArg (fun x => ‖H1.u (eH.symm x)‖) h
    simp [sqM, norm_tp_one] at this
  grad_one := by
    change eV (gradH (eH.symm (eH _))) = 0
    rw [eH.symm_apply_apply]; simp [mk2]
  tr_one s t := by
    change eV (incl 0 (trH s (eH.symm (eH _)))) = eV (incl 0 (trH t (eH.symm (eH _))))
    rw [eH.symm_apply_apply, (trH_eq_iff s t _ _).2 fun b => by rw [H1.tr_one, H1.tr_one]]
  hat_sum := by
    ext1 x
    rw [sum_apply]
    change ∑ a, eH (hatH a (eH.symm x)) = x
    rw [← map_sum, hatH_sum, eH.apply_symm_apply]
  hat1_sum := by
    simp only [sqM, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_num
  tr_lo s f := by
    change eV (trV s (eH.symm (eH (hatH (sideLo s) (eH.symm f))))) =
      eV (tOp false (eV.symm (eV (trV s (eH.symm f)))))
    rw [eH.symm_apply_apply, eV.symm_apply_apply, trV_lo]
  tr_hi s f := by
    change eV (trV s (eH.symm (eH (hatH (sideHi s) (eH.symm f))))) =
      eV (tOp true (eV.symm (eV (trV s (eH.symm f)))))
    rw [eH.symm_apply_apply, eV.symm_apply_apply, trV_hi]
  tr_off s a f h1 h2 := by
    change eV (trV s (eH.symm (eH (hatH a (eH.symm f))))) = 0
    rw [eH.symm_apply_apply, trV_off s a _ h1 h2, map_zero]

/-! ### Transport of exactness -/

section
variable {C : Type} {nb : Nbr C} {P : Finset C}

theorem conf_iff (f : C → Fib) : sqM.Conf nb P f ↔ Cf nb P fun c => eH.symm (f c) := by
  refine forall₂_congr fun c _ => forall_congr' fun s => imp_congr_right fun _ => ?_
  exact eV.injective.eq_iff.trans (incl_inj.trans (trH_eq_iff _ _ _ _))

theorem conf0_iff (f : C → Fib) : sqM.Conf0 nb P f ↔ Cf0 nb P fun c => eH.symm (f c) := by
  refine and_congr (conf_iff f) (forall₂_congr fun c _ => forall_congr' fun s =>
    imp_congr_right fun _ => ?_)
  rw [← trH_eq_zero_iff, ← incl_inj, map_zero, ← eV.injective.eq_iff, map_zero]; rfl

theorem wedge_eq (w g : C → Fib) :
    sqM.wedge P w g = W P (fun c => eV.symm (w c) 0) (fun c => eV.symm (w c) 1)
      fun c => eH.symm (g c) :=
  Finset.sum_congr rfl fun c _ => by
    change ⟪eV (gradH _), eV (rotV _)⟫_ℂ = _
    rw [eV.inner_map_map, inner_rotV]; rfl

theorem grad_eq (x : Fib) : sqM.grad x = eV (gradH (eH.symm x)) := rfl

theorem exact_of (hG : Good nb P)
    (green : ∀ f g, Cf nb P f → Cf0 nb P g → W P (fun c => (f c).p) (fun c => (f c).q) g = 0) :
    sqM.Exact nb P where
  green f g hf hg := by
    rw [wedge_eq]
    simpa [grad_eq] using green _ _ ((conf_iff f).1 hf) ((conf0_iff g).1 hg)
  const f hf h0 := by
    obtain ⟨z, hz⟩ := const_patch hG _ ((conf_iff f).1 hf) fun c hc => by
      have := congrArg eV.symm (h0 c hc)
      rw [grad_eq, eV.symm_apply_apply, map_zero] at this
      exact ⟨by simpa using congrArg (evl 0) this, by simpa using congrArg (evl 1) this⟩
    exact ⟨z, fun c hc => by rw [← eH.apply_symm_apply (f c), hz c hc, map_smul]; rfl⟩
  poinc w hw := by
    obtain ⟨f, hf, hfg⟩ := poinc_patch hG (fun c => eV.symm (w c) 0) (fun c => eV.symm (w c) 1)
      fun g hg => by
        have := hw (fun c => eH (g c)) ((conf0_iff _).2 (by simpa using hg))
        simpa [wedge_eq] using this
    refine ⟨fun c => eH (f c), (conf_iff _).2 (by simpa using hf), fun c hc => ?_⟩
    rw [grad_eq, eH.symm_apply_apply, gradH_apply, (hfg c hc).1, (hfg c hc).2,
      ← eV.symm.injective.eq_iff, eV.symm_apply_apply]
    exact L2v_ext (by simp) (by simp)
  dirich := by
    obtain ⟨K, hK⟩ := dirich_patch hG
    refine ⟨K, fun g hg => ?_⟩
    simpa [grad_eq, norm_sq_L2v] using hK _ ((conf0_iff g).1 hg)

end

end
end GapLabelling.Sobolev
end
