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

public import CubicKernel.Base
public import CubicKernel.Algebra.Level

@[expose] public section

/-! # Ramified places: the valuation ring and finiteness -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

theorem ram_div' (hv : Z.Ram v) {x : Z.Dv v} (hx : x ≠ 0) : IsUnit x :=
  (baseChange_dichotomy Z.rank (Kv v)).resolve_left (not_nonempty_iff.2 hv) x hx

theorem not_ram_of_nonunit {x : Z.Dv v} (hx : x ≠ 0) (h : ¬ IsUnit x) : ¬ Z.Ram v :=
  fun hv ↦ h (ram_div' hv hx)

theorem valued_eq_one_add {x y : Kv v} (hx : Valued.v x = 1) (hy : VDeep v 1 y) :
    Valued.v (x + y) = 1 := by
  rw [Valuation.map_add_eq_of_lt_left _ (hx ▸ vdeep_one_iff.1 hy), hx]

theorem vdeep0_of_one {x : Kv v} (h : VDeep v 1 x) : VDeep v 0 x := VDeep.mono h zero_le_one

theorem hensel_monic {a b c r : Kv v} (ha : VDeep v 0 a) (hb : VDeep v 0 b) (hc : VDeep v 0 c)
    (hr : VDeep v 0 r) (h1 : VDeep v 1 (r ^ 3 - a * r ^ 2 + b * r - c))
    (h2 : Valued.v (3 * r ^ 2 - 2 * a * r + b) = 1) :
    ∃ s : Kv v, s ^ 3 - a * s ^ 2 + b * s - c = 0 ∧ VDeep v 1 (s - r) := by
  obtain ⟨s, hs, hs'⟩ := hensel_cubic (a := 1) (b := -a) (c := b) (d := -c) (r := r) vdeep_one
    (VDeep.neg ha) hb (VDeep.neg hc) hr (by convert h1 using 1; ring)
    (by convert h2 using 2; ring)
  exact ⟨s, by linear_combination hs, hs'⟩

/-! ## The valuation ring -/

theorem vdeep_of_pow {x : Kv v} {n : ℕ} (hn : n ≠ 0) (h : VDeep v 0 (x ^ n)) : VDeep v 0 x := by
  rw [vdeep_zero_iff, map_pow] at h
  rw [vdeep_zero_iff]
  exact (pow_le_one_iff_of_nonneg zero_le hn).1 h

/-- A cubic without root in `ℚ_v` whose constant term is integral has integral coefficients. -/
theorem coeffs_of_no_root {a b c : Kv v} (hc : VDeep v 0 c)
    (hno : ∀ s : Kv v, s ^ 3 - a * s ^ 2 + b * s - c ≠ 0) : VDeep v 0 a ∧ VDeep v 0 b := by
  rw [vdeep_zero_iff] at hc ⊢
  rw [vdeep_zero_iff (x := b)]
  by_contra hcon
  by_cases hB : 1 < Valued.v b ∧ Valued.v a ^ 2 ≤ Valued.v b
  · obtain ⟨hb, hab⟩ := hB
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have hab' : Valued.v a < Valued.v b := by
      by_cases ha : Valued.v a ≤ 1
      · exact ha.trans_lt hb
      · exact lt_of_lt_of_le (lt_self_pow₀ (not_le.1 ha) one_lt_two) hab
    have k3 : VDeep v 1 (1 / b) := vdeep_one_div hb0 (by simpa using hb)
    have k2 : VDeep v 1 (a / b) := vdeep_one_div hb0 hab'
    have k0 : VDeep v 1 (c / b) := vdeep_one_div hb0 (hc.trans_lt hb)
    obtain ⟨s, hs, -⟩ := hensel_cubic (a := 1 / b) (b := -(a / b)) (c := 1) (d := -(c / b))
      (r := 0) (vdeep0_of_one k3) (VDeep.neg (vdeep0_of_one k2)) vdeep_one
      (VDeep.neg (vdeep0_of_one k0)) (vdeep_zero _) (by simpa using VDeep.neg k0) (by simp)
    apply hno s
    field_simp at hs
    linear_combination hs
  · have hA : 1 < Valued.v a ∧ Valued.v b < Valued.v a ^ 2 := by
      by_cases hb : 1 < Valued.v b
      · have : Valued.v b < Valued.v a ^ 2 := not_le.1 fun h ↦ hB ⟨hb, h⟩
        refine ⟨not_le.1 fun ha ↦ ?_, this⟩
        exact (hb.trans this).not_ge (pow_le_one₀ zero_le ha)
      · have hb' := not_lt.1 hb
        have ha : 1 < Valued.v a := not_le.1 fun ha ↦ hcon ⟨ha, hb'⟩
        exact ⟨ha, (hb'.trans_lt ha).trans (lt_self_pow₀ ha one_lt_two)⟩
    obtain ⟨ha, hba⟩ := hA
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have k1 : VDeep v 1 (b / a ^ 2) := vdeep_one_div (pow_ne_zero _ ha0) (by rwa [map_pow])
    have k0 : VDeep v 1 (c / a ^ 3) := vdeep_one_div (pow_ne_zero _ ha0) (by
      rw [map_pow]; exact (hc.trans_lt ha).trans (lt_self_pow₀ ha (by norm_num)))
    obtain ⟨s, hs, -⟩ := hensel_monic (a := 1) (b := b / a ^ 2) (c := c / a ^ 3) (r := 1)
      vdeep_one (vdeep0_of_one k1) (vdeep0_of_one k0) vdeep_one
      (by convert VDeep.sub k1 k0 using 1; ring)
      (by convert valued_eq_one_add (x := 1) (map_one _) k1 using 2; ring)
    apply hno (a * s)
    field_simp at hs
    linear_combination hs

theorem midB_algebraMap (r : Kv v) : midB (algebraMap (Kv v) (Z.Dv v) r) = 3 * r ^ 2 := by
  rw [Algebra.algebraMap_eq_smul_one, midB_smul, midB, one_pow, trdB_one]
  linear_combination 3 * r ^ 2 * inv_mul_ofNat (R := Kv v) 2

theorem coeffs_of_ram (hv : Z.Ram v) {x : Z.Dv v} (hx : VDeep v 0 (nrdB x)) :
    VDeep v 0 (trdB x) ∧ VDeep v 0 (midB x) := by
  by_cases hs : ∃ r, x = algebraMap (Kv v) _ r
  · obtain ⟨r, rfl⟩ := hs
    rw [nrdB_algebraMap] at hx
    have hr := vdeep_of_pow three_ne_zero hx
    rw [trdB_algebraMap, midB_algebraMap]
    exact ⟨VDeep.mul' (vdeep_ofNat 3) hr, VDeep.mul' (vdeep_ofNat 3) (VDeep.pow hr 2)⟩
  · refine coeffs_of_no_root hx fun s h ↦ ?_
    obtain ⟨y, hy, hy'⟩ := exists_nonunit (fun e ↦ hs ⟨s, e⟩) h
    exact hy' (ram_div' hv hy)

/-- The valuation ring of `D_v` at a ramified place. -/
def InR (v : Place) (x : Z.Dv v) : Prop := VDeep v 0 (nrdB x)

theorem inR_of_dp {x : Z.Dv v} (hx : Dp v 0 x) : InR v x := hx.coeffs.2

theorem InR.mul {x y : Z.Dv v} (hx : InR v x) (hy : InR v y) : InR v (x * y) := by
  rw [InR, map_mul]; exact VDeep.mul' hx hy

theorem InR.neg {x : Z.Dv v} (hx : InR v x) : InR v (-x) := by
  rw [InR, ← neg_one_smul (Kv v) x, nrdB_smul]
  exact VDeep.mul' (VDeep.pow (VDeep.neg vdeep_one) 3) hx

theorem InR.add (hv : Z.Ram v) {x y : Z.Dv v} (hx : InR v x) (hy : InR v y) : InR v (x + y) := by
  have key : ∀ {x y : Z.Dv v}, InR v y → Valued.v (nrdB x) ≤ Valued.v (nrdB y) →
      InR v (x + y) := by
    intro x y hy hle
    by_cases hy0 : y = 0
    · subst hy0
      rw [nrdB_zero, map_zero, le_zero_iff] at hle
      rw [add_zero, InR, vdeep_zero_iff, hle]; exact zero_le
    obtain ⟨u, rfl⟩ := ram_div' hv hy0
    have hn : nrdB (u : Z.Dv v) ≠ 0 := (u.isUnit.map nrdB).ne_zero
    have hz : InR v ((↑u⁻¹ : Z.Dv v) * x) := by
      rw [InR, map_mul, map_units_inv, ← div_eq_inv_mul]; exact vdeep_div hn hle
    obtain ⟨h1, h2⟩ := coeffs_of_ram hv hz
    have : InR v ((↑u⁻¹ : Z.Dv v) * x + 1) := by
      rw [InR, nrdB_add_one]
      exact VDeep.add (VDeep.add (VDeep.add vdeep_one h2) h1) hz
    have := hy.mul this
    rwa [mul_add, Units.mul_inv_cancel_left, mul_one] at this
  rcases le_total (Valued.v (nrdB x)) (Valued.v (nrdB y)) with h | h
  · exact key hy h
  · rw [add_comm]; exact key hx h

/-- The dual basis of `ob Z` for the trace form. -/
theorem exists_dual (i : Fin 9) : ∃ c : Z.D, ∀ x, trd (c * x) = (ob Z).repr x i := by
  obtain ⟨c, h⟩ := exists_eq_trd ((ob Z).coord i)
  exact ⟨c, fun x ↦ (h x).symm⟩

def dual (Z : Setup) (i : Fin 9) : Z.D := (exists_dual i).choose

theorem trd_dual (i : Fin 9) (x : Z.D) : trd (dual Z i * x) = (ob Z).repr x i :=
  (exists_dual i).choose_spec x

theorem trdB_dual (i : Fin 9) (x : Z.Dv v) : trdB (Z.loc v (dual Z i) * x) = co v x i := by
  rw [← sum_co x, Finset.mul_sum, map_sum, sum_co]
  rw [Finset.sum_eq_single i]
  · rw [mul_smul_comm, ← map_mul, map_smul, trdB_loc, trd_dual]; simp
  · intro j _ hj
    rw [mul_smul_comm, ← map_mul, map_smul, trdB_loc, trd_dual]; simp [hj]
  · simp

theorem dp_of_inR (hv : Z.Ram v) {x : Z.Dv v} (hx : InR v x) : Dp v 0 x := by
  choose m hm using fun i ↦ exists_dp (Z.loc v (dual Z i))
  refine dp_of_overorder (InR v) (Finset.univ.sup m) (fun _ _ ↦ InR.add hv) (fun _ ↦ InR.neg)
    (fun _ _ ↦ InR.mul) (fun _ ↦ inR_of_dp) (fun y hy i ↦ ?_) hx
  have h1 : Dp v 0 ((v.prime : Kv v) ^ (m i) • Z.loc v (dual Z i)) := by
    simpa using (dp_pow_smul (m := m i)).2 (hm i)
  have h2 := (coeffs_of_ram hv ((inR_of_dp h1).mul hy)).1
  rw [smul_mul_assoc, map_smul, trdB_dual, smul_eq_mul, ← zpow_natCast] at h2
  have h3 : VDeep v (-(m i)) (co v y i) := (vdeep_zpow_mul (m := m i)).1 (by simpa using h2)
  exact VDeep.mono h3 (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup (Finset.mem_univ i))))

/-- An element whose powers are bounded has integral norm. -/
theorem inR_of_pow_bd {x : Z.Dv v} {k : ℕ} (h : ∀ n : ℕ, Dp v (-k) (x ^ n)) : InR v x := by
  obtain ⟨l, hl⟩ := exists_coeffs_bd (Z := Z) (v := v)
  by_contra hx
  have hx0 : nrdB x ≠ 0 := fun e ↦ hx (by rw [InR, e]; exact vdeep_zero _)
  obtain ⟨j, hj⟩ := exists_valued_eq hx0
  have hj0 : j < 0 := by
    by_contra h'
    exact hx (VDeep.mono (vdeep_of_valued hj) (not_lt.1 h'))
  let n := 3 * k + l + 1
  have := (hl _ _ (h n)).2
  rw [map_pow, VDeep, map_pow, hj, ← exp_nsmul, exp_le_exp, nsmul_eq_mul] at this
  have hn : (n : ℤ) = 3 * k + l + 1 := by simp [n]
  nlinarith

theorem dp_of_isIntegral (hv : Z.Ram v) {x : Z.Dv v}
    (hx : IsIntegral (v.adicCompletionIntegers ℚ) x) : Dp v 0 x := by
  refine dp_of_inR hv ?_
  obtain ⟨f, hf, hfx⟩ := hx
  -- the powers of `x` are integral combinations of the first `f.natDegree` powers
  let d := f.natDegree
  choose m hm using fun i : Fin d ↦ exists_dp (x ^ (i : ℕ))
  let k := Finset.univ.sup m
  have hall : ∀ n : ℕ, Dp v (-k) (x ^ n) := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    by_cases hn : n < d
    · exact (hm ⟨n, hn⟩).mono (neg_le_neg (Int.ofNat_le.2
        (Finset.le_sup (Finset.mem_univ (⟨n, hn⟩ : Fin d)))))
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, map_one,
        one_mul, add_eq_zero_iff_neg_eq] at hfx
      have : x ^ (d + e) = -∑ i ∈ Finset.range d,
          ((f.coeff i : Zv v) : Kv v) • x ^ (i + e) := by
        rw [pow_add, ← hfx, neg_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add, Algebra.smul_def, mul_assoc]; rfl
      rw [this]
      exact (dp_sum _ fun i hi ↦ Dp.smul0 (vdeep_coe _)
        (ih _ (by have := Finset.mem_range.1 hi; omega))).neg
  exact inR_of_pow_bd hall

/-! ## Finiteness of the ramified places -/

theorem exists_zero_cubic {p : ℕ} [Fact p.Prime] (γ : Fin 9 → Fin 9 → Fin 9 → ZMod p) :
    ∃ c : Fin 9 → ZMod p, c ≠ 0 ∧ ∑ i, ∑ j, ∑ k, γ i j k * c i * c j * c k = 0 := by
  classical
  let f : MvPolynomial (Fin 9) (ZMod p) := ∑ i, ∑ j, ∑ k,
    MvPolynomial.C (γ i j k) * MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k
  have hf : ∀ c, MvPolynomial.eval c f = ∑ i, ∑ j, ∑ k, γ i j k * c i * c j * c k := by
    intro c; simp [f]
  have hdeg : f.totalDegree < Fintype.card (Fin 9) := by
    have hm : ∀ {a b : MvPolynomial (Fin 9) (ZMod p)} {m n : ℕ}, a.totalDegree ≤ m →
        b.totalDegree ≤ n → (a * b).totalDegree ≤ m + n := fun ha hb ↦
      (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ha hb)
    have hs : ∀ {g : Fin 9 → MvPolynomial (Fin 9) (ZMod p)}, (∀ i, (g i).totalDegree ≤ 3) →
        (∑ i, g i).totalDegree ≤ 3 := fun h ↦
      (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ h i)
    have hX : ∀ i : Fin 9, (MvPolynomial.X i : MvPolynomial (Fin 9) (ZMod p)).totalDegree ≤ 1 :=
      fun i ↦ (MvPolynomial.totalDegree_X i).le
    refine lt_of_le_of_lt (hs fun i ↦ hs fun j ↦ hs fun k ↦ ?_) (by simp)
    exact hm (hm (hm (MvPolynomial.totalDegree_C _).le (hX i)) (hX j)) (hX k)
  have hd := char_dvd_card_solutions p hdeg
  have h0 : MvPolynomial.eval (0 : Fin 9 → ZMod p) f = 0 := by rw [hf]; simp
  have : Nonempty {x : Fin 9 → ZMod p // MvPolynomial.eval x f = 0} := ⟨⟨0, h0⟩⟩
  have h2 := Nat.le_of_dvd Fintype.card_pos hd
  obtain ⟨⟨c, hc⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card
    ((Fact.out : p.Prime).one_lt.trans_le h2) ⟨0, h0⟩
  exact ⟨c, fun e ↦ hne (Subtype.ext e), (hf c) ▸ hc⟩

/-- A trilinear form whose diagonal is six times the reduced norm. -/
def tri (x y z : Z.D) : ℚ := trd x * trd y * trd z - 3 * trd x * trd (y * z) + 2 * trd (x * y * z)

theorem six_nrdQ_sum (c : Fin 9 → ℚ) : 6 * nrdQ (∑ i, c i • ob Z i) =
    ∑ i, ∑ j, ∑ k, tri (ob Z i) (ob Z j) (ob Z k) * c i * c j * c k := by
  set x := ∑ i, c i • ob Z i
  have : 6 * nrdQ x = tri x x x := by rw [nrdQ_apply, tri, pow_three' x, sq x]; ring
  rw [this]
  have e1 : ∀ y z, tri x y z = ∑ i, c i * tri (ob Z i) y z := fun y z ↦ by
    simp only [x, tri, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, smul_mul_assoc,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have e2 : ∀ w z, tri w x z = ∑ i, c i * tri w (ob Z i) z := fun w z ↦ by
    simp only [x, tri, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, smul_mul_assoc,
      mul_smul_comm, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have e3 : ∀ w y, tri w y x = ∑ i, c i * tri w y (ob Z i) := fun w y ↦ by
    simp only [x, tri, map_sum, map_smul, smul_eq_mul,
      mul_smul_comm, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [e1, e2, e3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

theorem exists_int_trd {x : Z.D} (hx : x ∈ Z.O) : ∃ a : ℤ, (a : ℚ) = trd x :=
  let ⟨a, _, _, h, _⟩ := coeffs_int hx; ⟨a, h⟩

/-- The reduced norm has a nontrivial zero modulo every prime `p > 3`. -/
theorem exists_nrd_zero_mod {p : ℕ} (hp : p.Prime) (h6 : ¬ p ∣ 6) :
    ∃ y ∈ Z.O, ¬ Z.InNO p y ∧ ∃ z : ℤ, (p : ℚ) * z = nrdQ y := by
  have := Fact.mk hp
  have hγ : ∀ i j k, ∃ g : ℤ, (g : ℚ) = tri (ob Z i) (ob Z j) (ob Z k) := fun i j k ↦ by
    obtain ⟨a, ha⟩ := exists_int_trd (ob_mem (Z := Z) i)
    obtain ⟨b, hb⟩ := exists_int_trd (ob_mem (Z := Z) j)
    obtain ⟨c, hc⟩ := exists_int_trd (ob_mem (Z := Z) k)
    obtain ⟨d, hd⟩ := exists_int_trd ((ord Z).mul_mem _ (ob_mem j) _ (ob_mem k))
    obtain ⟨e, he⟩ := exists_int_trd ((ord Z).mul_mem _
      ((ord Z).mul_mem _ (ob_mem i) _ (ob_mem j)) _ (ob_mem k))
    exact ⟨a * b * c - 3 * a * d + 2 * e, by push_cast; rw [ha, hb, hc, hd, he, tri]⟩
  choose γ hγ using hγ
  obtain ⟨c, hc0, hc⟩ := exists_zero_cubic fun i j k ↦ (γ i j k : ZMod p)
  let y := ∑ i, ((c i).val : ℚ) • ob Z i
  have hy : y ∈ Z.O := mem_O_iff.2 fun i ↦ ⟨(c i).val, by simp only [y, Basis.repr_sum_self]; simp⟩
  refine ⟨y, hy, fun h ↦ hc0 ?_, ?_⟩
  · funext i
    obtain ⟨z, hz⟩ := inNO_iff_repr.1 h i
    simp only [y, Basis.repr_sum_self] at hz
    have hz' : (p : ℤ) * z = (c i).val := by exact_mod_cast hz
    have := congrArg (Int.cast : ℤ → ZMod p) hz'
    simpa using this.symm
  · obtain ⟨-, -, n, -, -, hn⟩ := coeffs_int hy
    have h1 := six_nrdQ_sum (Z := Z) fun i ↦ ((c i).val : ℚ)
    simp only [← hγ] at h1
    change 6 * nrdQ y = _ at h1
    rw [← hn] at h1
    have h2 : 6 * n = ∑ i, ∑ j, ∑ k, γ i j k * (c i).val * (c j).val * (c k).val := by
      exact_mod_cast h1
    have h3 := congrArg (Int.cast : ℤ → ZMod p) h2
    push_cast at h3
    simp only [ZMod.natCast_zmod_val, hc, mul_eq_zero] at h3
    have h4 := h3.resolve_left fun h ↦ h6 (by exact_mod_cast (ZMod.natCast_eq_zero_iff 6 p).1 (by simpa using h))
    obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 h4
    exact ⟨z, by rw [← hn, hz]; push_cast; rfl⟩

theorem inNO_mul_left {n : ℕ} {x y : Z.D} (hx : x ∈ Z.O) (hy : Z.InNO n y) : Z.InNO n (x * y) := by
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨_, (ord Z).mul_mem _ hx _ hw, mul_smul_comm _ _ _⟩

theorem inNO_mul_right {n : ℕ} {x y : Z.D} (hx : Z.InNO n x) (hy : y ∈ Z.O) : Z.InNO n (x * y) := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨_, (ord Z).mul_mem _ hw _ hy, smul_mul_assoc _ _ _⟩

theorem trd_of_inNO {n : ℕ} {x : Z.D} (h : Z.InNO n x) : ∃ z : ℤ, (n : ℚ) * z = trd x := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨a, ha⟩ := exists_int_trd hw
  exact ⟨a, by rw [map_zsmul, ha]; simp⟩

theorem not_ram_of_good {N : ℕ} (hN : ∀ i, (N : ℤ) • dual Z i ∈ Z.O) (h6 : ¬ v.prime ∣ 6 * N) :
    ¬ Z.Ram v := by
  have hp := prime_prime v
  obtain ⟨y, hy, hy', z0, hz0⟩ := exists_nrd_zero_mod (Z := Z) hp fun h ↦ h6 (h.mul_right _)
  -- an element outside `p O` whose adjugate lies in `p O`
  obtain ⟨w, hw, hw', hadj⟩ : ∃ w ∈ Z.O, ¬ Z.InNO v.prime w ∧ Z.InNO v.prime (adj w) := by
    by_cases h : Z.InNO v.prime (adj y)
    · exact ⟨y, hy, hy', h⟩
    · refine ⟨adj y, adj_mem hy, h, z0 • y, Z.O.smul_mem _ hy, ?_⟩
      rw [adj_adj, ← hz0, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]; simp
  -- a direction with nonzero trace
  obtain ⟨i, hi⟩ : ∃ i, ¬ VDeep v 1 (trd ((N : ℤ) • dual Z i * w) : Kv v) := by
    by_contra hcon
    push Not at hcon
    apply hw'
    refine inNO_iff_repr.2 fun i ↦ ?_
    have := hcon i
    rw [smul_mul_assoc, map_zsmul, trd_dual, zsmul_eq_mul] at this
    obtain ⟨z, hz⟩ := mem_O_iff.1 hw i
    rw [← hz] at this ⊢
    have h1 : VDeep v (1 : ℕ) (((N : ℤ) * z : ℤ) : Kv v) := by simpa using this
    rw [vdeep_intCast_iff, pow_one] at h1
    have h2 : (v.prime : ℤ) ∣ z := ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h1).resolve_left
      fun h ↦ h6 ((Int.natCast_dvd_natCast.1 h).mul_left _)
    obtain ⟨t, rfl⟩ := h2
    exact ⟨t, by simp⟩
  set u := w * (N : ℤ) • dual Z i with hu
  rw [trd_comm] at hi
  have huO : u ∈ Z.O := (ord Z).mul_mem _ hw _ (hN i)
  obtain ⟨a, b, c, ha, hb, hc⟩ := coeffs_int huO
  have hau : Valued.v (a : Kv v) = 1 := valued_eq_one (vdeep_intCast a) (by
    rwa [← hu, ← ha, Rat.cast_intCast] at hi)
  have hsmall : ∀ {q : ℚ} {t : ℤ}, (t : ℚ) = q → (∃ z : ℤ, (v.prime : ℚ) * z = q) →
      VDeep v 1 (t : Kv v) := by
    rintro q t rfl ⟨z, hz⟩
    have : t = v.prime * z := by exact_mod_cast hz.symm
    exact (vdeep_intCast_iff t 1).2 ⟨z, by simpa using this⟩
  have hadju : Z.InNO v.prime (adj u) := by rw [hu, adj_mul]; exact inNO_mul_left (adj_mem (hN i)) hadj
  have hb1 := hsmall hb (trd_adj u ▸ trd_of_inNO hadju)
  have hc1 : VDeep v 1 (c : Kv v) := by
    obtain ⟨t, ht, he⟩ := hadju
    obtain ⟨-, -, n, -, -, hn⟩ := coeffs_int ht
    have : nrdQ (adj u) = nrdQ u ^ 2 := by
      apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      rw [map_pow, ← det_rep' (splitting Z.D), ← det_rep' (splitting Z.D), adj_rep,
        Matrix.det_adjugate]; simp
    have h3 : nrdQ (adj u) = (v.prime : ℚ) ^ 3 * n := by
      rw [he, ← Int.cast_smul_eq_zsmul ℚ, nrdQ_smul, hn]; simp
    rw [this, ← hc] at h3
    have h4 : (v.prime : ℤ) ^ 3 * n = c ^ 2 := by exact_mod_cast h3.symm
    obtain ⟨s, hs⟩ := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (n := 2)
      (show (v.prime : ℤ) ∣ c ^ 2 from h4 ▸ (dvd_pow_self _ three_ne_zero).mul_right _)
    exact hsmall hc ⟨s, by rw [← hc, hs]; push_cast; rfl⟩
  obtain ⟨r, hr, -⟩ := hensel_monic (r := (a : Kv v)) (vdeep_intCast a) (vdeep_intCast b)
    (vdeep_intCast c) (vdeep_intCast a)
    (by convert VDeep.sub (VDeep.mul0' hb1 (vdeep_intCast a)) hc1 using 1; ring)
    (by convert valued_eq_one_add (x := (a : Kv v) * (a : Kv v)) (by rw [map_mul, hau, one_mul]) hb1
          using 2; ring)
  have hnr : NonRat u := by
    rintro ⟨q, hq⟩
    obtain ⟨t, ht, he⟩ := hadju
    obtain ⟨-, -, n, -, -, hn⟩ := coeffs_int ht
    have h1 : adj u = (q ^ 2) • (1 : Z.D) := by
      rw [← hq, adj, ← map_pow (algebraMap ℚ Z.D), trd_algebraMap]
      have : mid (algebraMap ℚ Z.D q) = 3 * q ^ 2 := by
        rw [mid, ← map_pow (algebraMap ℚ Z.D), trd_algebraMap, trd_algebraMap]; ring
      rw [this, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; module
    have h2 : nrdQ (adj u) = q ^ 6 := by rw [h1, nrdQ_smul]; simp; ring
    rw [he, ← Int.cast_smul_eq_zsmul ℚ, nrdQ_smul, ← hn] at h2
    rw [← hq, trd_algebraMap] at ha
    have h5 : (a : ℚ) ^ 6 = v.prime * (729 * v.prime ^ 2 * n) := by
      rw [ha]; push_cast at h2; linear_combination -729 * h2
    have h6' : a ^ 6 = v.prime * (729 * v.prime ^ 2 * n) := by exact_mod_cast h5
    exact not_vdeep_one hau ((vdeep_intCast_iff a 1).2 (by
      simpa using (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow ⟨_, h6'⟩))
  obtain ⟨e, he0, he⟩ := exists_nonunit (x := Z.loc v u) (r := r) (fun h ↦ hnr ⟨trd u / 3, by
    have := congrArg trdB h
    rw [trdB_loc, trdB_algebraMap] at this
    have hr' : r = ((trd u / 3 : ℚ) : Kv v) := by push_cast; rw [this]; ring
    apply Algebra.TensorProduct.includeRight_injective (A := Kv v) (algebraMap ℚ (Kv v)).injective
    change Z.loc v _ = Z.loc v u
    rw [h, hr', AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ (Kv v) (Z.Dv v), eq_ratCast]⟩)
    (by rw [trdB_loc, midB_loc, nrdB_loc, ← ha, ← hb, ← hc]; simpa using hr)
  exact not_ram_of_nonunit he0 he

theorem finite_ram' : {v | Z.Ram v}.Finite := by
  obtain ⟨N, hN0, hN⟩ := exists_nsmul_mem_all (dual Z)
  exact (finite_dvd (mul_ne_zero (by norm_num : (6 : ℕ) ≠ 0) hN0)).subset fun v hv ↦
    by_contra fun h ↦ not_ram_of_good hN h hv

end

end CubicKernel.Arith
