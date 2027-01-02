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

public import ThinPart.GapTheory.QSplit
public import ThinPart.Quaternion.Approx.Core

@[expose] public section

set_option linter.all false

/-!
# Division algebras: short vectors, reduction and infinitude of the unit group
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField Module Finset Matrix GapTheory.QF
open GapTheory.QF.Algebra (Q sc coord ofCoord bas qinv mul_qinv Om)
open GapTheory.QF.Approx (Ctx vl vl_mul sqn nrd_sqn trd_sq_eq itg_of_isIntegral)
open GapTheory.QF.Approx.Ctx (InO inO_iff inO_lat gamInf_of trd_pow_two_pow val_mul_star
  nrd_star_mul)
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {X : Ctx K}

theorem oq_of_inO {x : X.D} (h : InO x) : OQ x := fun i => (inO_iff.1 h i).isIntegral

theorem inO_of_oq {x : X.D} (h : OQ x) : InO x := inO_iff.2 fun i => itg_of_isIntegral (h i)

theorem vl_eq (ν : K) : vl ν = nrm ν ^ 2 := by
  rw [vl, QF.Lattice.vol, ← sq_abs, mixedEmbedding.abs_algebraNorm, mixedEmbedding.norm_eq_norm,
    nrm]
  simp

/-- Comparison of the two sizes. -/
theorem exists_qs_le (C : ℝ) : ∃ C', 0 ≤ C' ∧ ∀ x : X.D, QF.Lattice.sz (X.inf x) ≤ C → qs x ≤ C' := by
  obtain ⟨B, hB⟩ := QF.Lattice.exists_bound_of_continuous (a := X.a) (b := X.b) coord
    (continuous_pi fun i => QF.Lattice.continuous_coord i) C
  refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
  have : em (coord x) = coord (X.inf x) := funext fun i => (QF.Algebra.coord_qmap _ _ _).symm
  rw [qs, sz, this]
  exact (hB _ hx).trans (le_max_left _ _)

/-- Uniformly short vectors. -/
theorem exists_shortQ : ∃ C : ℝ, 0 ≤ C ∧ ∀ e : X.D, nrd e ≠ 0 → nrm (nrd e) ≤ 1 →
    ∃ z : X.D, z ≠ 0 ∧ InO z ∧ qs (e * z) ≤ C := by
  obtain ⟨C, hC⟩ := X.exists_short
  obtain ⟨C', h0, hC'⟩ := exists_qs_le (X := X) C
  refine ⟨C', h0, fun e he hn => ?_⟩
  obtain ⟨z, -, hz, hzC⟩ := hC e ⊤ he (by simp) (by
    rw [vl_eq]; simpa using pow_le_one₀ (n := 2) (nrm_nonneg _) hn)
  exact ⟨_, fun e => hz (QF.Lattice.β_injective (e.trans (map_zero _).symm)), inO_lat z,
    hC' _ hzC⟩

/-! ### Reduction -/

theorem ar_red2 {G q C t κ : ℝ} (hG : 0 ≤ G) (hq : q ≤ C * t) (ht : 0 < t) (h : G * C ≤ κ * t) :
    G * q / t ^ 2 ≤ κ := by
  rw [div_le_iff₀ (by positivity)]
  calc G * q ≤ G * (C * t) := mul_le_mul_of_nonneg_left hq hG
    _ = G * C * t := by ring
    _ ≤ κ * t * t := mul_le_mul_of_nonneg_right h ht.le
    _ = _ := by ring

theorem ar_red3 {q l : ℝ} {N d : ℕ} {T : ℝ} (hN : 1 ≤ (N : ℝ)) (hd : d ≠ 0) (hT : 0 < T)
    (hq : q ≤ 2 ^ d * (T ^ 2) ^ d * l) (hp : 2 ^ d * l ≤ N) :
    (((N : ℝ) ^ d * T ^ d)⁻¹) ^ 2 * q ≤ 1 := by
  rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  have h1 : 2 ^ d * l ≤ ((N : ℝ) ^ d) ^ 2 :=
    hp.trans ((le_self_pow₀ hN hd).trans (le_self_pow₀ (one_le_pow₀ hN) two_ne_zero))
  calc q ≤ _ := hq
    _ = 2 ^ d * l * (T ^ 2) ^ d := by ring
    _ ≤ ((N : ℝ) ^ d) ^ 2 * (T ^ 2) ^ d := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

theorem ar_red4 {N T q C : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (h : q ≤ C) : N * T * q ≤ N * C * T :=
  (mul_le_mul_of_nonneg_left h (mul_nonneg hN hT)).trans_eq (by ring)

theorem det_mul_bas {a b : K} {z : Q K a b} (hz : nrd z ≠ 0) :
    (Matrix.of fun j => coord (z * bas j)).det ≠ 0 := by
  refine det_cols_ne (fun j => z * bas j) fun t ht => ?_
  simp only [← mul_smul_comm, ← mul_sum] at ht
  have e : ∑ j, t j • (bas j : Q K a b) = ofCoord t := by
    have := QF.Algebra.sum_bas (ofCoord t : Q K a b); simpa using this
  rw [e] at ht
  have h3 := congrArg (qinv z * ·) ht
  simp only [← mul_assoc, QF.Algebra.qinv_mul hz, one_mul, mul_zero] at h3
  funext i; simpa using congrFun (congrArg coord h3) i

theorem ar_red5 {q x C N T z W : ℝ} (hq : 0 ≤ q) (hz : 0 ≤ z) (hT : 0 ≤ T)
    (hx : x ≤ N * C * T) (hW : q * (N * C) * z ≤ W) : q * x * z ≤ W * T :=
  calc q * x * z ≤ q * (N * C * T) * z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hq) hz
    _ = q * (N * C) * z * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hW hT

theorem ar_red6 {g κ t t₀ : ℝ} (hκ : 0 < κ) (h : g / κ ≤ t₀) (ht : t₀ ≤ t) : g ≤ κ * t := by
  rw [div_le_iff₀ hκ, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht hκ.le)

theorem qs_unscale {a b : K} (x z : Q K a b) {N T : ℕ} (hN : (N : K) ≠ 0) (hT : (T : K) ≠ 0)
    {C : ℝ} (h : qs ((((N : K) * T)⁻¹ • x) * z) ≤ C) : qs (x * z) ≤ N * C * T := by
  have h1 := qs_smul_le ((N : K) * T) ((((N : K) * T)⁻¹ • x) * z)
  have e : ((N : K) * T) • ((((N : K) * T)⁻¹ • x) * z) = x * z := by
    rw [smul_mul_assoc, smul_inv_smul₀ (mul_ne_zero hN hT)]
  have e2 : hs ((N : K) * T) = (N : ℝ) * T := by rw [← Nat.cast_mul, hs_natCast, Nat.cast_mul]
  rw [congrArg qs e, e2] at h1
  exact h1.trans (ar_red4 (Nat.cast_nonneg N) (Nat.cast_nonneg T) h)

theorem nrm_scale {a b : K} {l : K} (hl : l ≠ 0) {x : Q K a b} {N T : ℕ} (hN : 1 ≤ (N : ℝ))
    (hp : 2 ^ finrank ℚ K * nrm l ^ 2 ≤ N) (hT : 0 < T) (hx : Shell l T (nrd x)) :
    nrm (nrd (((N : K) * T)⁻¹ • star x)) ≤ 1 := by
  rw [QF.Algebra.nrd_smul, nrd_star, nrm_mul, nrm_pow, nrm_inv, nrm_mul, nrm_natCast,
    nrm_natCast]
  exact ar_red3 hN finrank_pos.ne' (by exact_mod_cast hT) (hx.nrm_le' hl) hp

theorem red_of_short {a b l : K} (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) (hl : l ≠ 0)
    {x z : Q K a b} {T : ℕ} (hT : 0 < T) (hx : Shell l T (nrd x)) (hz : OQ z)
    (hz0 : nrd z ≠ 0) {N C G W : ℝ} (hw : qs (star x * z) ≤ N * C * T)
    (hG : G = 4 * msz (gm a b 1) * (2 * hs (l ^ 3)⁻¹)) (hG0 : 0 ≤ G)
    (hW : ∀ j, qm a b * (N * C) * qs (bas j : Q K a b) ≤ W) (h3 : G * W ≤ kap K * T) :
    Red (qlat l x) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine red_of (fun j => z * bas j) (fun j => hz.mul ia ib (oq_bas j)) (det_mul_bas hz0)
    fun j => ?_
  rw [← _root_.mul_assoc]
  have h1 : qs (star x * z * bas j) ≤ W * T :=
    (qs_mul_le _ _).trans (ar_red5 (qm_nonneg a b) (qs_nonneg _) hT'.le hw (hW j))
  have h2 := hx.sz_gv_le hl hT (star x * z * bas j)
  rw [← hG] at h2
  exact h2.trans (ar_red2 hG0 h1 hT' h3)

theorem exists_red_div {l : K} (hl : l ≠ 0) : ∃ T₀ : ℕ, ∀ (T : ℕ) (x : X.D), T₀ ≤ T → 0 < T →
    Shell l T (nrd x) → Red (qlat l x) := by
  obtain ⟨C, hC0, hC⟩ := exists_shortQ (X := X)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 ^ finrank ℚ K * nrm l ^ 2 + 1)
  have hP : 0 ≤ 2 ^ finrank ℚ K * nrm l ^ 2 := by positivity
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; simp at hN1; linarith)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ j : Fin 4, qm X.a X.b * (N * C) * qs (bas j : X.D) := ⟨_, rfl⟩
  have hq0 : 0 ≤ qm X.a X.b * (N * C) :=
    mul_nonneg (qm_nonneg X.a X.b) (mul_nonneg (Nat.cast_nonneg N) hC0)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 4 * msz (gm X.a X.b 1) * (2 * hs (l ^ 3)⁻¹) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    have := msz_nonneg (gm X.a X.b 1); have := hs_nonneg (l ^ 3)⁻¹; rw [hG]; positivity
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (G * W / kap K)
  refine ⟨T₀, fun T x hT hT0 hx => ?_⟩
  have hTK : (T : K) ≠ 0 := Nat.cast_ne_zero.2 hT0.ne'
  obtain ⟨z, hz, hzO, hzC⟩ := hC _ (by
    rw [QF.Algebra.nrd_smul, nrd_star]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (mul_ne_zero hN0 hTK))) (hx.ne hT0))
    (nrm_scale hl hN1 (by linarith) hT0 hx)
  refine red_of_short X.ia.isIntegral X.ib.isIntegral hl hT0 hx (oq_of_inO hzO) (X.div z hz)
    (qs_unscale _ z hN0 hTK hzC) hG hG0 (fun j => ?_) (ar_red6 kap_pos hT₀ (by exact_mod_cast hT))
  rw [hW]
  exact single_le_sum (f := fun j => qm X.a X.b * (N * C) * qs (bas j : X.D))
    (fun j _ => mul_nonneg hq0 (qs_nonneg _)) (mem_univ j)

/-! ### Infinitude -/

theorem trd_seed {F : Type} [Field F] {a b : F} (c : F) {e : Q F a b} (he : e.re = 0)
    (hn : nrd (sc c + e) ≠ 0) :
    nrd (sc c + e) = c ^ 2 + nrd e ∧ trd (sqn (sc c + e)) = 2 - 4 * nrd e / nrd (sc c + e) := by
  have h1 : nrd (sc c + e) = c ^ 2 + nrd e := by simp [nrd, he]; ring
  refine ⟨h1, ?_⟩
  rw [sqn, QF.Algebra.trd_smul, trd_sq_eq]
  have : trd (sc c + e) = 2 * c := by simp [trd, he]
  rw [this]
  field_simp
  rw [h1]; ring

theorem ar_seed {ρ δ c : ℂ} (hρ : ρ ^ 2 = δ) (h0 : δ ≠ 0) (hc : ‖c - ρ‖ ≤ ‖ρ‖ / 8)
    (hne : c ^ 2 - δ ≠ 0) : 3 ≤ ‖2 - 4 * -δ / (c ^ 2 - δ)‖ := by
  subst hρ
  have r0 : 0 < ‖ρ‖ := norm_pos_iff.2 fun h => h0 (by simp [h])
  have h1 : ‖c + ρ‖ ≤ 3 * ‖ρ‖ := by
    have := norm_add_le (c - ρ) (2 * ρ)
    rw [sub_add_eq_add_sub, show c + 2 * ρ - ρ = c + ρ by ring, norm_mul,
      Complex.norm_ofNat] at this
    linarith
  have h2 : ‖c ^ 2 - ρ ^ 2‖ ≤ ‖ρ ^ 2‖ / 2 := by
    rw [sq_sub_sq, norm_mul, norm_pow]
    have := mul_le_mul h1 hc (norm_nonneg _) (by positivity)
    nlinarith
  have p0 : 0 < ‖c ^ 2 - ρ ^ 2‖ := norm_pos_iff.2 hne
  have h3 : 8 ≤ ‖4 * -ρ ^ 2 / (c ^ 2 - ρ ^ 2)‖ := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, le_div_iff₀ p0]; linarith
  have := norm_sub_norm_le (4 * -ρ ^ 2 / (c ^ 2 - ρ ^ 2)) 2
  rw [norm_sub_rev, Complex.norm_ofNat] at this
  linarith

theorem exists_root_at {w : InfinitePlace K} (hw : ¬ Om X.a X.b w) :
    ∃ (e : X.D) (ρ : ℂ), e.re = 0 ∧ nrd e ≠ 0 ∧ ρ ^ 2 = w.embedding (-nrd e) ∧
      (w.IsReal → ρ.im = 0) := by
  have ea : -nrd (⟨0, 1, 0, 0⟩ : X.D) = X.a := by simp [nrd]
  have eb : -nrd (⟨0, 0, 1, 0⟩ : X.D) = X.b := by simp [nrd]
  by_cases hr : w.IsReal
  · set σ := InfinitePlace.embedding_of_isReal hr
    have key : ∀ e : X.D, e.re = 0 → 0 < σ (-nrd e) → ∃ (e : X.D) (ρ : ℂ), e.re = 0 ∧
        nrd e ≠ 0 ∧ ρ ^ 2 = w.embedding (-nrd e) ∧ (w.IsReal → ρ.im = 0) := fun e he h => by
      refine ⟨e, √(σ (-nrd e)), he, fun h' => by simp [h'] at h, ?_, fun _ => rfl⟩
      rw [← InfinitePlace.embedding_of_isReal_apply hr, ← Complex.ofReal_pow, Real.sq_sqrt h.le]
    by_cases ha : 0 < σ X.a
    · exact key ⟨0, 1, 0, 0⟩ rfl (by rwa [ea])
    · refine key ⟨0, 0, 1, 0⟩ rfl ?_
      rw [eb]
      by_contra hb
      exact hw ⟨hr, lt_of_le_of_ne (not_lt.1 ha) ((map_ne_zero σ).2 X.a_ne),
        lt_of_le_of_ne (not_lt.1 hb) ((map_ne_zero σ).2 X.b_ne)⟩
  · obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (w.embedding X.a) two_pos
    exact ⟨⟨0, 1, 0, 0⟩, ρ, rfl, neg_ne_zero.1 (by rw [ea]; exact X.a_ne), by rw [ea, hρ],
      fun h => (hr h).elim⟩

theorem exists_seed {w : InfinitePlace K} (hw : ¬ Om X.a X.b w) :
    ∃ h : X.G, 3 ≤ w (trd h.val) := by
  obtain ⟨e, ρ, he, he0, hρ, him⟩ := exists_root_at hw
  set σ := w.embedding
  have hδ : σ (-nrd e) ≠ 0 := (map_ne_zero σ).2 (neg_ne_zero.2 he0)
  have r0 : 0 < ‖ρ‖ := norm_pos_iff.2 fun h => hδ (by rw [← hρ, h]; simp)
  obtain ⟨c, hc⟩ := exists_approx (K := K) (fun _ => ρ) (ε := ‖ρ‖ / 8) (by positivity)
  have hc' : ‖σ c - ρ‖ ≤ ‖ρ‖ / 8 := by
    have := hc w
    split_ifs at this with hr
    · rwa [show ((ρ.re : ℝ) : ℂ) = ρ from Complex.ext rfl (by simp [him hr])] at this
    · exact this
  have hn : nrd (sc c + e) ≠ 0 := X.div _ fun h => he0 (by
    have : e = -sc c := eq_neg_of_add_eq_zero_right h
    have h1 : e.imI = 0 := by rw [this]; simp
    have h2 : e.imJ = 0 := by rw [this]; simp
    have h3 : e.imK = 0 := by rw [this]; simp
    simp [nrd, he, h1, h2, h3])
  obtain ⟨h1, h2⟩ := trd_seed c he hn
  refine ⟨⟨sqn _, nrd_sqn hn⟩, ?_⟩
  change 3 ≤ w (trd (sqn _))
  rw [← InfinitePlace.norm_embedding_eq, h2, h1]
  rw [h1] at hn
  have := ar_seed hρ hδ hc' (c := σ c) (by
    rw [show σ c ^ 2 - σ (-nrd e) = σ (c ^ 2 + nrd e) by simp]; exact (map_ne_zero σ).2 hn)
  simpa [map_ofNat] using this

theorem trd_growth {w : InfinitePlace K} {h : X.G} (ht : 3 ≤ w (trd h.val)) (n : ℕ) :
    3 + n ≤ w (trd (h ^ 2 ^ n).val) := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    rw [trd_pow_two_pow]
    have h1 := le_w_add w (trd (h ^ 2 ^ n).val ^ 2) 2
    have h2 : w (2 : K) = 2 := by exact_mod_cast w_nat w 2
    rw [h2, map_pow] at h1
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast
    nlinarith

theorem ar_mul3 {q x C : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (h : x ≤ C) : q * x * x ≤ q * C * C :=
  mul_le_mul (mul_le_mul_of_nonneg_left h hq) h hx (mul_nonneg hq (hx.trans h))

theorem ar_trd {q x y C r t : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) (hr : r ≤ t) (ht : t ≤ q * x * y)
    (hx : x ≤ C) : 2 * r ≤ 2 * (q * C * y) :=
  mul_le_mul_of_nonneg_left ((hr.trans ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hq) hy)) zero_le_two

theorem w_trd_le {a b : K} (w : InfinitePlace K) (g : Q K a b) {y : Q K a b} (hy : nrd y ≠ 0)
    {C : ℝ} (hC : qs (star g * y) ≤ C) :
    w (trd g) ≤ 2 * (qm a b * C * qs (qinv y)) := by
  have b1 := qs_mul_le (star g * y) (qinv y)
  have e : star g * y * qinv y = star g := by rw [_root_.mul_assoc, mul_qinv hy, mul_one]
  rw [congrArg qs e] at b1
  have b0 : hs g.re ≤ qs (star g) := by
    have := hs_le_qs (star g) 0
    simpa [coord] using this
  have b2 : w g.re ≤ qs (star g) := (le_hs w g.re).trans b0
  have b3 : w (trd g) = 2 * w g.re := by
    rw [trd, map_mul, show w (2 : K) = 2 by exact_mod_cast w_nat w 2]
  rw [b3]
  exact ar_trd (qm_nonneg a b) (qs_nonneg (qinv y)) b2 b1 hC

theorem gamInf_div {w : InfinitePlace K} (hw : ¬ Om X.a X.b w) : X.GamInf ∅ := by
  obtain ⟨h, ht⟩ := exists_seed hw
  obtain ⟨C, hC0, hC⟩ := exists_shortQ (X := X)
  have hsh : ∀ n : ℕ, ∃ y : X.D, y ≠ 0 ∧ InO y ∧ qs (star (h ^ 2 ^ n).val * y) ≤ C := fun n =>
    hC _ (by rw [nrd_star, (h ^ 2 ^ n).norm_eq]; exact one_ne_zero)
      (by rw [nrd_star, (h ^ 2 ^ n).norm_eq, nrm_one])
  choose y hy0 hyO hyC using hsh
  have hia := X.ia.isIntegral
  have hib := X.ib.isIntegral
  let N := (finite_hs (K := K) (qm X.a X.b * C * C)).toFinset.erase 0
  refine gamInf_of (N := N) (fun ν hν => ?_) y (fun n v _ => hyO n v) (fun n => ?_) fun F => ?_
  · obtain ⟨h0, hν⟩ := mem_erase.1 hν
    exact ⟨itg_of_isIntegral ((Set.Finite.mem_toFinset _).1 hν).1, h0⟩
  · refine mem_erase.2 ⟨X.div _ (hy0 n), (Set.Finite.mem_toFinset _).2
      ⟨(oq_of_inO (hyO n)).nrd hia hib, ?_⟩⟩
    rw [← nrd_star_mul (h ^ 2 ^ n)]
    exact (hs_nrd_le _).trans (ar_mul3 (qm_nonneg X.a X.b) (qs_nonneg _) (hyC n))
  · let B : X.D → ℝ := fun y => 2 * (qm X.a X.b * C * qs (qinv y))
    obtain ⟨n, hn⟩ := exists_nat_gt (∑ y ∈ F, B y)
    refine ⟨n, fun hF => hn.not_ge ?_⟩
    have q0 := qm_nonneg X.a X.b
    have s2 : B (y n) ≤ ∑ y ∈ F, B y := single_le_sum (f := B)
      (fun y _ => by have := qs_nonneg (qinv y); positivity) hF
    have b1 := w_trd_le w (h ^ 2 ^ n).val (X.div _ (hy0 n)) (hyC n)
    have g := (trd_growth ht n).trans (b1.trans s2)
    linarith

end

end GapTheory
