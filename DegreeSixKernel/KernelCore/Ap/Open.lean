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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Ap.Filt
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Openness of the closure of the S-arithmetic group -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KernelCore.Ap

open KernelCore KernelCore.Ord TensorProduct DegreeSixKernel Module WithZero

noncomputable section
variable {Z : Setup} {v : Place}

/-! ## Exact depth, trace, conjugation -/

theorem exists_exact {r : ℕ} {x : Z.D} (hx : GD v r x) (h0 : x ≠ 0) :
    ∃ r' : ℕ, r ≤ r' ∧ GD v r' x ∧ ¬ GD v (r' + 1) x := by
  classical
  have hex : ∃ n : ℕ, ¬ GD v n x := by
    by_contra! h
    exact h0 (loc_inj (Z := Z) (v := v) (by rw [map_zero]; exact eq_zero_of_forall_dp h))
  have hn := Nat.find_spec hex
  have hlt : r < Nat.find hex := by
    by_contra h; exact hn (hx.mono (by omega))
  refine ⟨Nat.find hex - 1, by omega, not_not.1 (Nat.find_min hex (by omega)), ?_⟩
  rwa [show ((Nat.find hex - 1 : ℕ) : ℤ) + 1 = Nat.find hex by omega]

/-- Conjugation by `c` on `G(ℚ)`. -/
def cjG {c : Z.D} (hc : c ≠ 0) (g : Z.G) : Z.G :=
  mkG (cj c (val g)) (by
    rw [cj_apply, map_mul, map_mul, nrdQ_inv _, nrdQ_val, mul_one,
      mul_inv_cancel₀ (nrdQ_eq_zero.not.2 hc)])

theorem vec_cjG {c : Z.D} (hc : c ≠ 0) (g : Z.G) : vec (cjG hc g) = cj c (vec g) := by
  rw [vec, vec, map_sub, cj_apply c 1, mul_one, mul_inv_cancel₀ hc]; rfl

/-- An integer multiple of `c` approximates `q` when `q` is at least as deep as `c`. -/
theorem exists_int_approx_mul {c q : ℚ} {t : ℕ} (s : ℕ) (hc : ¬ GQ v (t + 1) c)
    (hq : GQ v t q) : ∃ a : ℤ, GQ v s (q - a * c) := by
  unfold GQ at *
  have hc0 : (c : Kv v) ≠ 0 := fun h ↦ hc (h ▸ vdeep_null _)
  obtain ⟨m, hm⟩ := exists_valued_eq hc0
  have hmt : m ≤ t := by
    by_contra h; exact hc (vd_mono (vdeep_of_valued hm) (by omega))
  have hdiv : VDeep v 0 ((q : Kv v) / c) := vdeep_div hc0 ((valued_le_of_vdeep hm).1
    (vd_mono hq hmt))
  obtain ⟨a, ha⟩ := exists_zint_near hdiv (s - m).toNat
  refine ⟨a, ?_⟩
  have := (vdeep_mul_of_eq (n := s - m) hm).2 (vd_mono ha (by omega))
  rw [mul_sub, mul_div_cancel₀ _ hc0, add_sub_cancel, mul_comm] at this
  push_cast
  exact this

theorem gq_mul_of_not {c q : ℚ} {m n : ℕ} (hc : ¬ GQ v (m + 1) c) (hq : ¬ GQ v (n + 1) q) :
    ¬ GQ v (m + n + 1) (c * q) := by
  unfold GQ at *
  intro h
  have key : ∀ {x : Kv v} {j : ℤ}, ¬ VDeep v (j + 1) x → ∃ i ≤ j, Valued.v x = exp (-i) :=
    fun {x j} hx ↦ by
      obtain ⟨i, hi⟩ := exists_valued_eq (v := v) (x := x) fun h ↦ hx (h ▸ vdeep_null _)
      exact ⟨i, by by_contra h'; exact hx (vd_mono (vdeep_of_valued hi) (by omega)), hi⟩
  obtain ⟨i, hi, ei⟩ := key hc
  obtain ⟨j, hj, ej⟩ := key hq
  rw [Rat.cast_mul, mul_comm, show (m + n + 1 : ℤ) = j + (m + n + 1 - j) by ring,
    vdeep_mul_of_eq ej, VDeep, ei, exp_le_exp] at h
  omega

theorem not_gq_nat {d : ℕ} (hd : d ≠ 0) : ¬ GQ v ((d.factorization v.prime : ℕ) + 1) d := by
  unfold GQ; rw [VDeep, Rat.cast_natCast, valued_natCast hd, exp_le_exp]; omega

/-! ## One step of approximation -/

/-- The data of a fixed family of conjugations. -/
structure CjFam (Z : Setup) where
  N : ℕ
  d : ℕ
  c : Fin N → Z.D
  z : Ix Z → Ix Z → Fin N → ℤ
  hd : d ≠ 0
  hc : ∀ i, c i ≠ 0
  hz : ∀ k l (x : Z.D), ∑ i, (z k l i : ℚ) • cj (c i) x = (d : ℚ) • rk k l x

theorem nonempty_cjFam : Nonempty (CjFam Z) :=
  let ⟨N, d, c, z, hd, hc, hz⟩ := exists_family (Z := Z); ⟨⟨N, d, c, z, hd, hc, hz⟩⟩

/-- Conjugation by the family loses boundedly much depth. -/
theorem CjFam.exists_bd (Φ : CjFam Z) (v : Place) : ∃ k : ℕ, ∀ (n : ℕ) (g : Z.G),
    g ∈ FG Z v (n + k) → ∀ i, cjG (Φ.hc i) g ∈ FG Z v n := by
  choose m hm using fun i ↦ exists_gd_linear (v := v) (cj (Φ.c i))
  refine ⟨Finset.univ.sup m, fun n g hg i ↦ ?_⟩
  rw [mem_FG, vec_cjG]
  have := Finset.le_sup (f := m) (Finset.mem_univ i)
  exact (hm i _ _ (mem_FG.1 hg)).mono (by push_cast; omega)

/-- If `det (1 + r B) = 1` with `B` integral, then `tr (r B)` is as deep as `r²`. -/
theorem vdeep_trace_of_det {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℤ} (hn : 0 ≤ n)
    {r : Kv v} (hr : Valued.v r = exp (-n)) {A : Matrix ι ι (Kv v)}
    (hA : ∀ i j, VDeep v n (A i j)) (hd : (1 + A).det = 1) : VDeep v (2 * n) A.trace := by
  let r' : Zv v := ⟨r, mem_Zv.2 (vd_mono (vdeep_of_valued hr) hn)⟩
  let B : Matrix ι ι (Zv v) := Matrix.of fun i j ↦ ⟨r⁻¹ * A i j, mem_Zv.2 ((vdeep_of_eq hr).1 (hA i j))⟩
  have e : (Ov v).subtype.mapMatrix (r' • B) = A :=
    Matrix.ext fun i j ↦ mul_inv_cancel_left₀ (ne_zero_of_valued hr) _
  obtain ⟨w, h⟩ : ∃ w : Zv v, (1 + r' • B).det = 1 + B.trace * r' + w * r' ^ 2 :=
    ⟨_, Matrix.det_one_add_smul r' B⟩
  replace h := congrArg (Ov v).subtype h
  rw [RingHom.map_det, map_add, map_one, e, hd] at h
  simp only [map_add, map_mul, map_pow, map_one] at h
  change 1 = 1 + (Ov v).subtype B.trace * r + (Ov v).subtype w * r ^ 2 at h
  have ht : A.trace = (Ov v).subtype B.trace * r := by
    have : (Ov v).subtype (r' • B).trace = A.trace := by
      rw [← e]; exact AddMonoidHom.map_trace _ _
    rw [← this, Matrix.trace_smul, smul_eq_mul, map_mul, mul_comm]; rfl
  rw [ht, show (Ov v).subtype B.trace * r = -(r * r) * (Ov v).subtype w by
    linear_combination -h, two_mul]
  exact vd_mul0' (vd_neg (vd_mul (vdeep_of_valued hr) (vdeep_of_valued hr))) (vdeep_coe _)

theorem gq_div_n {n : ℤ} {q : ℚ} (hq : GQ v n q) :
    GQ v (n - Z.n.factorization v.prime) (q / Z.n) := by
  unfold GQ at *
  rw [← vdeep_mul_of_eq (valued_natCast (v := v) (n_ne Z)), add_sub_cancel]
  convert hq using 1
  have := n_ne' Z
  rw [Rat.cast_div, Rat.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (n_ne Z))]

theorem sub_pr_third (x : Z.D) : x - pr ((Z.n⁻¹ : ℚ) • x) = (trd x / Z.n) • (1 : Z.D) := by
  rw [pr, smul_inv_smul₀ (n_ne' Z), sub_sub_cancel, map_smul, smul_eq_mul, div_eq_inv_mul]

/-- The trace of `g - 1` is about twice as deep as `g - 1`. -/
theorem gq_trd_vec {n : ℤ} (hn : 0 ≤ n) {g : Z.G} (h : GD v n (vec g)) :
    GQ v (2 * n - Z.n.factorization v.prime) (trd (vec g)) := by
  let A := Algebra.leftMulMatrix (zb Z) (vec g)
  have hc : Valued.v ((v.prime : Kv v) ^ n) = exp (-n) := valued_pow_prime n
  have h1 : VDeep v (2 * n) ((algebraMap ℚ (Kv v)).mapMatrix A).trace := by
    refine vdeep_trace_of_det hn hc (fun i j ↦ ?_) ?_
    · have := gd_iff.1 ((h.mul (gd_of_mem (zb_mem j))).mono (m := n) (by omega)) i
      change VDeep v n (kv v (Algebra.leftMulMatrix (zb Z) (vec g) i j))
      rw [Algebra.leftMulMatrix_eq_repr_mul, kv_eq]
      exact this
    · rw [← map_one (algebraMap ℚ (Kv v)).mapMatrix, ← map_add, ← RingHom.map_det]
      simp only [A]
      rw [← map_one (Algebra.leftMulMatrix (zb Z)), ← map_add, vec, add_sub_cancel,
        Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, det_lmul, nrdQ_val, one_pow, map_one]
  have h2 : A.trace = Z.n * trd (vec g) := by
    rw [← trace_lmul, LinearMap.trace_eq_matrix_trace ℚ (zb Z)]; rfl
  rw [RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, h2, eq_ratCast] at h1
  have := gq_div_n (Z := Z) (v := v) h1
  rwa [mul_div_cancel_left₀ _ (n_ne' Z)] at this

/-- `x - pr(x/n)` is about twice as deep as `x = g - 1`. -/
theorem exists_trd_bd : ∃ k : ℕ, ∀ (n : ℤ) (g : Z.G), 0 ≤ n → GD v n (vec g) →
    GD v (2 * n - k) (vec g - pr ((Z.n⁻¹ : ℚ) • vec g)) := by
  refine ⟨2 * Z.n.factorization v.prime, fun n g hn h ↦ ?_⟩
  rw [sub_pr_third]
  exact GQ.smul1 (vd_mono (gq_div_n (Z := Z) (gq_trd_vec hn h)) (by push_cast; omega))

/-- From one element of exact depth `r` and its conjugates, every element of depth `r + δ`
is approximated to depth `r + δ + 1`. -/
theorem CjFam.exists_step (Φ : CjFam Z) (v : Place) : ∃ r₀ δ : ℕ, ∀ (H : Subgroup Z.G) (r : ℕ)
    (g : Z.G), r₀ ≤ r → g ∈ FG Z v r → ¬ GD v (r + 1) (vec g) →
    (∀ i, cjG (Φ.hc i) g ∈ H) → ∀ h ∈ FG Z v (r + δ),
      ∃ x ∈ H, x⁻¹ * h ∈ FG Z v (r + δ + 1) := by
  obtain ⟨κ, hκ⟩ := Φ.exists_bd v
  obtain ⟨k₀, hk₀⟩ := exists_trd_bd (Z := Z) (v := v)
  set b := Z.n.factorization v.prime with hbdef
  set b' := Φ.d.factorization v.prime with hbdef'
  have hb : ¬ GQ v (b + 1) (Z.n : ℚ) :=
    not_gq_nat (n_ne Z)
  have hb' : ¬ GQ v (b' + 1) (Φ.d : ℚ) := not_gq_nat Φ.hd
  refine ⟨3 * κ + 2 * b + b' + k₀ + 2, 2 * b + b', fun H r g hr hg hg' hH h hh ↦ ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, r = q + κ := ⟨r - κ, by omega⟩
  set t := q + κ + (2 * b + b') with ht
  set t' := q + κ + b + b' with ht'
  have hs : t + 1 ≤ q + q := by omega
  obtain ⟨k, hk⟩ : ∃ k, ¬ GQ v ((q + κ + b : ℕ) + 1) ((zb Z).repr (pr (vec g)) k) := by
    by_contra! hall
    have h1 := (hk₀ _ g (Int.natCast_nonneg _) (mem_FG.1 hg)).mono
      (m := (q + κ : ℕ) + 1) (by push_cast; omega)
    refine hg' ?_
    have h2 : GD v ((q + κ : ℕ) + 1) (pr ((Z.n⁻¹ : ℚ) • vec g)) := gd_iff.2 fun i ↦ by
      have := gq_div_n (Z := Z) (hall i)
      rw [← hbdef, show ((q + κ + b : ℕ) : ℤ) + 1 - b = (q + κ : ℕ) + 1 by push_cast; ring] at this
      rwa [← prL_apply, map_smul, prL_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
        ← div_eq_inv_mul]
    simpa using h1.add h2
  set c : ℚ := (Φ.d : ℚ) * (zb Z).repr (pr (vec g)) k with hc
  have hc' : ¬ GQ v (t' + 1) c := by
    rw [show ((t' : ℕ) : ℤ) = ((b' + (q + κ + b) : ℕ) : ℤ) by congr 1; omega]
    exact gq_mul_of_not hb' hk
  have hR : ∀ l, Rz H v q (t + 1) ((Φ.d : ℚ) • rk k l (vec g)) := fun l ↦ by
    rw [← Φ.hz]
    refine Rz.sum hs _ fun i _ ↦ Rz.int hs ⟨_, hH i, hκ q g hg i, ?_⟩ _
    rw [vec_cjG, sub_self]; exact gd_zero _
  have hy : ∀ l, GQ v t' ((zb Z).repr (vec h) l / Z.n) := fun l ↦ by
    have := gq_div_n (Z := Z) (gd_iff.1 (mem_FG.1 hh) l)
    rwa [← hbdef, show ((t : ℕ) : ℤ) - b = t' by omega] at this
  choose a ha using fun l ↦ exists_int_approx_mul (s := t + 1) hc' (hy l)
  obtain ⟨x, hx, hxq, ex⟩ := (Rz.sum hs Finset.univ fun l _ ↦ (hR l).int hs (a l)).congr
    (y := vec h) (by
    have e1 : GD v ((t + 1 : ℕ)) (∑ l, ((zb Z).repr (vec h) l / Z.n - a l * c) • pr (zb Z l)) :=
      gd_sum _ fun l _ ↦ by
        simpa using GD.smul (ha l) (gd_of_mem (v := v) (zb_mem (Z := Z) l)).pr
    have e2 : GD v ((t + 1 : ℕ)) (vec h - pr ((Z.n⁻¹ : ℚ) • vec h)) :=
      (hk₀ _ h (Int.natCast_nonneg _) (mem_FG.1 hh)).mono (by push_cast; omega)
    have e3 : ∑ l, ((zb Z).repr (vec h) l / Z.n) • pr (zb Z l) = pr ((Z.n⁻¹ : ℚ) • vec h) := by
      rw [← sum_pr]; simp [div_eq_inv_mul]
    have e4 : ∀ l, (a l : ℚ) • (Φ.d : ℚ) • rk k l (vec g) = ((a l : ℚ) * c) • pr (zb Z l) :=
      fun l ↦ by rw [rk_apply, smul_smul, smul_smul, mul_assoc]
    simp only [e4]
    simp only [sub_smul, Finset.sum_sub_distrib, e3] at e1
    convert (e1.add e2).neg using 1; abel)
  refine ⟨x, hx, mem_FG.2 ?_⟩
  have hhq : h ∈ FG Z v q := FG_anti (by omega) hh
  have := ((gd_vec_mul (inv_mem hxq) hhq).add (gd_vec_inv hxq)).mono (m := (t + 1 : ℕ))
    (by omega)
  convert this.sub ex using 1; abel

/-- Successive approximation. -/
theorem CjFam.exists_fill (Φ : CjFam Z) (v : Place) : ∃ r₀ : ℕ, ∀ (r : ℕ), r₀ ≤ r → ∃ A : ℕ,
    ∀ (H : Subgroup Z.G) (g : Z.G), g ∈ FG Z v r → ¬ GD v (r + 1) (vec g) →
    (∀ (j : ℕ) i, cjG (Φ.hc i) (g ^ j) ∈ H) → ∀ h ∈ FG Z v A, ∀ e : ℕ,
      ∃ x ∈ H, x⁻¹ * h ∈ FG Z v e := by
  obtain ⟨r₀, δ, hst⟩ := Φ.exists_step v
  refine ⟨r₀ + 2, fun r hr ↦ ⟨r + δ, fun H g hg hg' hH h hh e ↦ ?_⟩⟩
  have key : ∀ j, ∃ x ∈ H, x⁻¹ * h ∈ FG Z v (r + j + δ) := by
    intro j
    induction j with
    | zero => exact ⟨1, one_mem _, by simpa using hh⟩
    | succ j ih =>
      obtain ⟨x, hx, hxh⟩ := ih
      obtain ⟨h1, h2⟩ := gd_vec_pow_pow (by omega) hg j
      have h3 : ¬ GD v ((r + j : ℕ) + 1) (vec (g ^ v.prime ^ j)) := fun h3 ↦ hg' (by
        rw [← gd_pow_smul (m := j)]
        have := h3.sub h2
        rw [sub_sub_cancel] at this
        exact this.mono (by push_cast; omega))
      obtain ⟨y, hy, hyh⟩ := hst H (r + j) _ (by omega) h1 h3 (hH _) _ hxh
      exact ⟨x * y, mul_mem hx hy, by rw [mul_inv_rev, mul_assoc]; exact FG_anti (by omega) hyh⟩
  obtain ⟨x, hx, hxh⟩ := key e
  exact ⟨x, hx, FG_anti (by omega) hxh⟩

end

end KernelCore.Ap
end
