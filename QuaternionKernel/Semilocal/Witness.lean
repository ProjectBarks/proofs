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

public import QuaternionKernel.Semilocal.Env
public import QuaternionKernel.Semilocal.Binorm

/-!
# Witnesses: powers of commutators making `k(x n)` split at prescribed places
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Semilocal

open QuaternionKernel NumberField Filter Topology
open QuaternionKernel.Algebra (Q sc coord ofCoord qinv emb qemb Bd M2)
open QuaternionKernel.Approx (pure bil sqn cj Ctx nv)
open QuaternionKernel.Approx.Ctx (At)
open QuaternionKernel.Embed (IsNorm nrms lnmF lnmI mem_lnmF mem_lnmI)
open scoped commutatorElement

noncomputable section

/-! ### Local witnesses in a split algebra -/

section Mat
variable {F : Type} [Field F] [CharZero F]

/-- `diag(l, 1/l)` conjugated by `!![1, 0; γ, 1]`. -/
def tri (γ l : F) : M2 F := !![l, 0; γ * (l - l⁻¹), l⁻¹]

/-- `!![0, 1; -1, 0]` conjugated by `!![1, 0; γ, 1]`. -/
def rot (γ : F) : M2 F := !![-γ, 1; -1 - γ ^ 2, γ]

theorem tri_mul (γ l l' : F) : tri γ l * tri γ l' = tri γ (l * l') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tri, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem tri_pow (γ l : F) (n : ℕ) : tri γ l ^ n = tri γ (l ^ n) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [tri]
  | succ n ih => rw [pow_succ, ih, tri_mul, pow_succ]

theorem tri_rot (γ : F) {l : F} (hl : l ≠ 0) :
    tri γ l * rot γ * tri γ l⁻¹ * (-rot γ) = tri γ (l ^ 2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tri, rot, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem det_tri (γ : F) {l : F} (hl : l ≠ 0) : (tri γ l).det = 1 := by
  simp [tri, Matrix.det_fin_two, hl]

theorem det_rot (γ : F) : (rot γ).det = 1 := by simp [rot, Matrix.det_fin_two]; ring

theorem trace_tri (γ l : F) : (tri γ l).trace = l + l⁻¹ := by simp [tri, Matrix.trace_fin_two]

theorem trace_rot (γ : F) : (rot γ).trace = 0 := by simp [rot, Matrix.trace_fin_two]

theorem trace_mul_tri (X : M2 F) (γ l : F) :
    (X * tri γ l).trace = (X 0 0 + γ * X 0 1) * l + (X 1 1 - γ * X 0 1) * l⁻¹ := by
  simp [tri, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

variable {a b : F}

theorem star_symm (e : Q F a b ≃ₐ[F] M2 F) (M : M2 F) :
    star (e.symm M) = e.symm (M.trace • (1 : M2 F) - M) := by
  rw [QuaternionKernel.Algebra.star_eq_sub, ← QuaternionKernel.Algebra.equiv_trace e, e.apply_symm_apply, map_sub,
    map_smul, map_one, QuaternionKernel.Algebra.sc_eq, _root_.Algebra.algebraMap_eq_smul_one]

theorem nrd_symm (e : Q F a b ≃ₐ[F] M2 F) (M : M2 F) : nrd (e.symm M) = M.det := by
  rw [← QuaternionKernel.Algebra.equiv_det e, e.apply_symm_apply]

theorem trd_symm (e : Q F a b ≃ₐ[F] M2 F) (M : M2 F) : trd (e.symm M) = M.trace := by
  rw [← QuaternionKernel.Algebra.equiv_trace e, e.apply_symm_apply]

theorem nrd_one_add' {g : Q F a b} (hg : nrd g = 1) : nrd (1 + g) = 2 + trd g :=
  QuaternionKernel.Approx.nrd_one_add ⟨g, hg⟩

theorem sqn_one_add' {g : Q F a b} (hg : nrd g = 1) (h : nrd (1 + g) ≠ 0) : sqn (1 + g) = g :=
  QuaternionKernel.Approx.sqn_one_add ⟨g, hg⟩ h

end Mat

section Loc
variable {F : Type} [NormedField F] [CharZero F] {a b : F}

/-- In a split algebra some power of a commutator makes the trace of `x * n` large. -/
theorem exists_loc_wit (ha : a ≠ 0) (hb : b ≠ 0) (hs : QuaternionKernel.Algebra.Splits a b) {w : F} (hw : 1 < ‖w‖) {x : Q F a b}
    (hx : nrd x ≠ 0) {m : ℕ} (hm : 0 < m) (B : ℝ) :
    ∃ s t : Q F a b, nrd s = 1 ∧ nrd t = 1 ∧ nrd (1 + s) ≠ 0 ∧ nrd (1 + t) ≠ 0 ∧
      B < ‖trd (x * cm s t ^ m)‖ := by
  classical
  obtain ⟨e⟩ := (QuaternionKernel.Algebra.splits_iff_equiv ha hb).1 hs
  set X := e x
  have hX : X.det ≠ 0 := by rwa [QuaternionKernel.Algebra.equiv_det]
  obtain ⟨γ, hγ⟩ : ∃ γ : F, X 0 0 + γ * X 0 1 ≠ 0 := by
    by_cases h : X 0 0 = 0
    · refine ⟨1, fun h' => hX ?_⟩
      simp only [h, one_mul, zero_add] at h'
      simp [Matrix.det_fin_two, h, h']
    · exact ⟨0, by simpa using h⟩
  set A := X 0 0 + γ * X 0 1
  set C := X 1 1 - γ * X 0 1
  have hA : 0 < ‖A‖ := norm_pos_iff.2 hγ
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max 1 ((B + ‖C‖) / ‖A‖)) hw
  obtain ⟨l, hl⟩ : ∃ l : F, max 1 ((B + ‖C‖) / ‖A‖) < ‖l‖ := ⟨w ^ j, by rwa [norm_pow]⟩
  have hl1 : 1 < ‖l‖ := (le_max_left _ _).trans_lt hl
  have hl0 : l ≠ 0 := norm_pos_iff.1 (one_pos.trans hl1)
  have hsn : nrd (e.symm (tri γ l)) = 1 := by rw [nrd_symm, det_tri γ hl0]
  have htn : nrd (e.symm (rot γ)) = 1 := by rw [nrd_symm, det_rot]
  have hcm : cm (e.symm (tri γ l)) (e.symm (rot γ)) = e.symm (tri γ (l ^ 2)) := by
    have h1 : (tri γ l).trace • (1 : M2 F) - tri γ l = tri γ l⁻¹ := by
      rw [trace_tri]; ext i j; fin_cases i <;> fin_cases j <;> simp [tri] <;> ring
    have h2 : (rot γ).trace • (1 : M2 F) - rot γ = -rot γ := by rw [trace_rot]; simp
    rw [cm, star_symm, star_symm, h1, h2, ← tri_rot γ hl0]; simp
  refine ⟨_, _, hsn, htn, ?_, ?_, ?_⟩
  · rw [nrd_one_add' hsn, trd_symm, trace_tri]
    intro h
    have : (l + 1) ^ 2 = 0 := by field_simp at h; linear_combination h
    rw [add_eq_zero_iff_eq_neg.1 (pow_eq_zero_iff two_ne_zero |>.1 this)] at hl1
    simp at hl1
  · rw [nrd_one_add' htn, trd_symm, trace_rot]; norm_num
  · rw [hcm, ← map_pow, tri_pow, ← pow_mul, ← QuaternionKernel.Algebra.equiv_trace e, map_mul,
      e.apply_symm_apply, trace_mul_tri]
    set μ := l ^ (2 * m)
    have hμ : ‖l‖ ≤ ‖μ‖ := by rw [norm_pow]; exact le_self_pow₀ hl1.le (by omega)
    have h1 : (B + ‖C‖) < ‖A‖ * ‖μ‖ := by
      rw [mul_comm, ← div_lt_iff₀ hA]; exact ((le_max_right _ _).trans_lt hl).trans_le hμ
    have h2 : ‖C * μ⁻¹‖ ≤ ‖C‖ := by
      rw [norm_mul, norm_inv]
      exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (hl1.le.trans hμ))
    have h3 := norm_sub_le (A * μ + C * μ⁻¹) (C * μ⁻¹)
    rw [add_sub_cancel_right, norm_mul] at h3
    change B < ‖A * μ + C * μ⁻¹‖
    linarith

end Loc
/-! ### Approximation of quaternions -/

section App
variable {F : Type} [NormedField F] {a b : F}

@[fun_prop] theorem c_cm {Y : Type*} [TopologicalSpace Y] {f g : Y → Q F a b}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => cm (f y) (g y) := by
  unfold cm; fun_prop

@[fun_prop] theorem c_lin {Y : Type*} [TopologicalSpace Y] {f : Y → Q F a b} {p q : Y → F}
    (hf : Continuous f) (hp : Continuous p) (hq : Continuous q) :
    Continuous fun y => lin (f y) (p y) (q y) := by unfold lin; fun_prop

/-- `‖trd y‖` dominates `nrd y`. -/
def Big (y : Q F a b) : Prop := 4 * ‖nrd y‖ < ‖trd y‖ ^ 2

theorem isOpen_big : IsOpen {y : Q F a b | Big y} :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem big_of {y : Q F a b} {n : F} (hn : nrd y = n) (h : 4 * ‖n‖ + 4 < ‖trd y‖) : Big y := by
  unfold Big; rw [hn]; nlinarith [norm_nonneg n]

theorem eventually_bd [IsUltrametricDist F] {x : Q F a b} {t : ℝ} (ht : 0 < t) (h : Bd t x) :
    ∀ᶠ y in 𝓝 x, Bd t y := by
  have : ∀ i, ∀ᶠ y in 𝓝 x, ‖coord y i - coord x i‖ < t := fun i =>
    (((continuous_apply i).comp continuous_coord).sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using ht))
  filter_upwards [eventually_all.2 this] with y hy i
  rw [← add_sub_cancel (coord x i) (coord y i)]
  exact QuaternionKernel.Algebra.nadd_le_of (h i) (hy i).le

end App

theorem isSquare_of_big {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [CharZero F] {a b : F} {y : Q F a b} (h : Big y) : IsSquare (bil y y) := by
  obtain ⟨z, hz⟩ := QuaternionKernel.Algebra.exists_root_quadratic (t := trd y) (n := nrd y)
    (lt_of_le_of_lt (by linarith [norm_nonneg (nrd y)]) h)
  refine ⟨z - y.re, ?_⟩
  rw [nrd_eq, trd] at hz; linear_combination -hz

theorem pos_of_big {a b : ℝ} {y : Q ℝ a b} (h : Big y) : 0 < bil y y := by
  unfold Big at h
  rw [nrd_eq, trd, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  have := le_abs_self (y.re ^ 2 - bil y y)
  nlinarith

variable {k : Type} [Field k] [NumberField k] {a b : k}

/-- Mixed approximation in `D` for conditions holding near given points. -/
theorem mixedD (V : Finset (Place k)) (P : ∀ v, Q (Kv v) (emb v a) (emb v b) → Prop)
    (P' : ∀ w : RP k, Q ℝ (remb w a) (remb w b) → Prop)
    (h : ∀ v ∈ V, ∃ x, ∀ᶠ y in 𝓝 x, P v y) (h' : ∀ w, ∃ x, ∀ᶠ y in 𝓝 x, P' w y) :
    ∃ y : Q k a b, (∀ v ∈ V, P v (qmap (emb v) y)) ∧ ∀ w, P' w (qmap (remb w) y) := by
  choose x hx using h
  choose e he hx using fun v hv => exists_ball (hx v hv)
  choose x' hx' using h'
  choose e' he' hx' using fun w => exists_ball (hx' w)
  obtain ⟨ε, hε, hle⟩ := common_radius (ι := V ⊕ RP k)
    (fun i δ => δ ≤ Sum.elim (fun v : V => e v v.2) e' i) (fun _ _ _ h h' => h.trans h')
    (by rintro (v | w); exacts [⟨_, he v v.2, le_rfl⟩, ⟨_, he' w, le_rfl⟩])
  classical
  choose c hc hc' using fun i : Fin 4 =>
    mixed V (fun v => if hv : v ∈ V then coord (x v hv) i else 0) (fun w => coord (x' w) i) hε
  refine ⟨ofCoord c, fun v hv => hx v hv _ fun i => ?_, fun w => hx' w _ fun i => ?_⟩
  · have := hc i v hv; rw [dite_eq_left hv] at this
    rw [QuaternionKernel.Algebra.coord_qmap, QuaternionKernel.Algebra.coord_ofCoord]
    exact this.trans_le (hle (.inl ⟨v, hv⟩))
  · rw [QuaternionKernel.Algebra.coord_qmap, QuaternionKernel.Algebra.coord_ofCoord]
    exact (hc' i w).trans_le (hle (.inr w))

/-! ### Global witnesses -/

section W
variable {F : Type} [NormedField F] [CharZero F] {a b : F}

/-- The second approximant `z` completes a witness with first element `s`. -/
def W2 (x : Q F a b) (m : ℕ) (s z : Q F a b) : Prop := nrd z ≠ 0 ∧ Big (x * cm s (sqn z) ^ m)

/-- The first approximant `y` admits a completion. -/
def W1 (x : Q F a b) (m : ℕ) (y : Q F a b) : Prop :=
  nrd y ≠ 0 ∧ ∃ z, ∀ᶠ z' in 𝓝 z, W2 x m (sqn y) z'

theorem eventually_w2 {x s z : Q F a b} {m : ℕ} (h : W2 x m s z) : ∀ᶠ z' in 𝓝 z, W2 x m s z' := by
  have hc : Continuous fun t : Q F a b => x * cm s t ^ m := by fun_prop
  exact (eventually_nrd_ne h.1).and
    ((hc.continuousAt.comp (continuousAt_sqn h.1)).eventually (isOpen_big.mem_nhds h.2))

theorem exists_w1 (ha : a ≠ 0) (hb : b ≠ 0) (hs : QuaternionKernel.Algebra.Splits a b) {w : F}
    (hw : 1 < ‖w‖) {x : Q F a b} (hx : nrd x ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∃ y, ∀ᶠ y' in 𝓝 y, W1 x m y' := by
  obtain ⟨s, t, hs1, ht1, hs2, ht2, hB⟩ := exists_loc_wit ha hb hs hw hx hm (4 * ‖nrd x‖ + 4)
  have hbig : Big (x * cm s t ^ m) := big_of (by simp [cm, hs1, ht1]) hB
  have hc : Continuous fun p : Q F a b => x * cm p t ^ m := by fun_prop
  refine ⟨1 + s, ?_⟩
  filter_upwards [eventually_nrd_ne hs2, (hc.continuousAt.comp (continuousAt_sqn hs2)).eventually
    (isOpen_big.mem_nhds (show Big (x * cm (sqn (1 + s)) t ^ m) by rwa [sqn_one_add' hs1 hs2]))]
    with y hy hyb
  exact ⟨hy, 1 + t, eventually_w2 ⟨ht2, by rwa [sqn_one_add' ht1 ht2]⟩⟩

theorem eventually_near [IsUltrametricDist F] {t : ℝ} (ht : 0 < t) :
    ∃ y : Q F a b, ∀ᶠ y' in 𝓝 y, nrd y' ≠ 0 ∧ Bd t (sqn y' - 1) := by
  have h1 : nrd (1 : Q F a b) ≠ 0 := by simp
  have hc : Continuous fun p : Q F a b => p - 1 := by fun_prop
  refine ⟨1, (eventually_nrd_ne h1).and ((hc.continuousAt.comp (continuousAt_sqn h1)).eventually
    (eventually_bd ht ?_))⟩
  simpa [sqn] using QuaternionKernel.Algebra.bd_zero (a := a) (b := b) ht.le

end W

namespace Env
variable (E : Env k)

/-- The algebra at a real place. -/
abbrev Dr (w : RP k) := Q ℝ (remb w E.X.a) (remb w E.X.b)

variable {E}

theorem val_wit {s t : E.D} (hs : nrd s ≠ 0) (ht : nrd t ≠ 0) (m : ℕ) :
    ((⁅sqU s, sqU t⁆ ^ m : E.U) : E.D) = cm (sqn s) (sqn t) ^ m := by
  rw [Units.val_pow_eq_pow_val, val_cm (nrd_sqU s) (nrd_sqU t), val_sqU hs, val_sqU ht]

theorem sqU_mem {r : ℕ} {y : E.D} (hy : nrd y ≠ 0)
    (h : ∀ v ∈ E.V, Bd (E.rad r v) (sqn (qmap (emb v) y) - 1)) : sqU y ∈ E.F r :=
  ⟨fun v hv => by rw [val_sqU hy]; unfold At; rw [map_sub, map_one, QuaternionKernel.Approx.Ctx.loc_sqn]; exact h v hv,
    nrd_sqU y⟩

/-- A power of a commutator of deep elements making `x n` have large trace at the places
in `W` and at all real places where `D` splits. -/
theorem exists_wit {r m : ℕ} (hm : 0 < m) (x : E.U) (W : Finset (Place k))
    (hW : ∀ v ∈ W, v ∉ E.V) :
    ∃ s ∈ E.F r, ∃ t ∈ E.F r, (∀ v ∈ W, Big (qmap (emb v) ((x * ⁅s, t⁆ ^ m : E.U) : E.D))) ∧
      ∀ w : RP k, QuaternionKernel.Algebra.Splits (remb w E.X.a) (remb w E.X.b) →
        Big (qmap (remb w) ((x * ⁅s, t⁆ ^ m : E.U) : E.D)) := by
  classical
  obtain ⟨v0, -, hv0, -⟩ := QuaternionKernel.Approx.exists_place_out E.V
  set W' := insert v0 W
  have hW' : ∀ v ∈ W', v ∉ E.V := fun v hv => (Finset.mem_insert.1 hv).elim (· ▸ hv0) (hW v)
  have hx : ∀ {L : Type} [Field L] (f : k →+* L), nrd (qmap f (x : E.D)) ≠ 0 := fun f => by
    rw [nrd_qmap]; exact (map_ne_zero f).2 (nrd_unit x)
  obtain ⟨y, hy, hy'⟩ := mixedD (a := E.X.a) (b := E.X.b) (E.V ∪ W')
    (fun v y => if v ∈ E.V then nrd y ≠ 0 ∧ Bd (E.rad r v) (sqn y - 1)
      else W1 (qmap (emb v) x) m y)
    (fun w y => QuaternionKernel.Algebra.Splits (remb w E.X.a) (remb w E.X.b) → W1 (qmap (remb w) x) m y)
    (fun v hv => by
      by_cases hV : v ∈ E.V
      · simpa [hV] using eventually_near (rad_pos (E := E) r v)
      · simp only [hV, ite_false]
        have hpi : 1 < ‖(QuaternionKernel.Algebra.pi v)⁻¹‖ := by
          rw [norm_inv]
          exact (one_lt_inv₀ (QuaternionKernel.Algebra.norm_pi_pos v)).2 (QuaternionKernel.Algebra.norm_pi_lt v)
        exact exists_w1 ((map_ne_zero _).2 E.X.a_ne) ((map_ne_zero _).2 E.X.b_ne)
          (E.split v hV) hpi (hx _) hm)
    (fun w => by
      by_cases hs : QuaternionKernel.Algebra.Splits (remb w E.X.a) (remb w E.X.b)
      · obtain ⟨y, hy⟩ := exists_w1 ((map_ne_zero _).2 E.X.a_ne) ((map_ne_zero _).2 E.X.b_ne)
          hs (w := 2) (by norm_num) (hx _) hm
        exact ⟨y, hy.mono fun _ h _ => h⟩
      · exact ⟨0, Eventually.of_forall fun _ h => absurd h hs⟩)
  have hyV : ∀ v ∈ E.V, Bd (E.rad r v) (sqn (qmap (emb v) y) - 1) := fun v hv => by
    have := hy v (Finset.mem_union_left _ hv); rw [ite_eq_left hv] at this; exact this.2
  have hyW : ∀ v ∈ W', W1 (qmap (emb v) x) m (qmap (emb v) y) := fun v hv => by
    have := hy v (Finset.mem_union_right _ hv); rwa [ite_eq_right (hW' v hv)] at this
  have hy0 : nrd y ≠ 0 := fun h => (hyW v0 (Finset.mem_insert_self _ _)).1 (by simp [h])
  obtain ⟨z, hz, hz'⟩ := mixedD (a := E.X.a) (b := E.X.b) (E.V ∪ W')
    (fun v z => if v ∈ E.V then nrd z ≠ 0 ∧ Bd (E.rad r v) (sqn z - 1)
      else W2 (qmap (emb v) x) m (sqn (qmap (emb v) y)) z)
    (fun w z => QuaternionKernel.Algebra.Splits (remb w E.X.a) (remb w E.X.b) →
      W2 (qmap (remb w) x) m (sqn (qmap (remb w) y)) z)
    (fun v hv => by
      by_cases hV : v ∈ E.V
      · simpa [hV] using eventually_near (rad_pos (E := E) r v)
      · simp only [hV, ite_false]
        exact (hyW v ((Finset.mem_union.1 hv).resolve_left hV)).2)
    (fun w => by
      by_cases hs : QuaternionKernel.Algebra.Splits (remb w E.X.a) (remb w E.X.b)
      · obtain ⟨z, hz⟩ := (hy' w hs).2
        exact ⟨z, hz.mono fun _ h _ => h⟩
      · exact ⟨0, Eventually.of_forall fun _ h => absurd h hs⟩)
  have hzV : ∀ v ∈ E.V, Bd (E.rad r v) (sqn (qmap (emb v) z) - 1) := fun v hv => by
    have := hz v (Finset.mem_union_left _ hv); rw [ite_eq_left hv] at this; exact this.2
  have hzW : ∀ v ∈ W', W2 (qmap (emb v) x) m (sqn (qmap (emb v) y)) (qmap (emb v) z) :=
    fun v hv => by
      have := hz v (Finset.mem_union_right _ hv); rwa [ite_eq_right (hW' v hv)] at this
  have hz0 : nrd z ≠ 0 := fun h => (hzW v0 (Finset.mem_insert_self _ _)).1 (by simp [h])
  refine ⟨_, sqU_mem hy0 hyV, _, sqU_mem hz0 hzV, fun v hv => ?_, fun w hw => ?_⟩
  · rw [Units.val_mul, val_wit hy0 hz0]; simpa using (hzW v (Finset.mem_insert_of_mem hv)).2
  · rw [Units.val_mul, val_wit hy0 hz0]; simpa using (hz' w hw).2
/-- The discriminant of `k(y)`. -/
abbrev dsc (y : E.D) : k := bil y y

/-- `N` contains the `m`-th powers of commutators of elements of `F r`. -/
abbrev Wit (N : Subgroup E.U) (r m : ℕ) : Prop :=
  0 < m ∧ ∀ s ∈ E.F r, ∀ t ∈ E.F r, ⁅s, t⁆ ^ m ∈ N

theorem Wit.mono {N : Subgroup E.U} {r r' m : ℕ} (h : E.Wit N r m) (hr : r ≤ r') :
    E.Wit N r' m := ⟨h.1, fun s hs t ht => h.2 s (F_anti hr hs) t (F_anti hr ht)⟩

/-- The admissible norms: local squares on `V`, positive where `D` ramifies at infinity. -/
abbrev Adm (c : k) : Prop :=
  c ≠ 0 ∧ (∀ v ∈ E.V, IsSquare (emb v c)) ∧
    ∀ w : RP k, ¬ QuaternionKernel.Algebra.Splits (remb w E.X.a) (remb w E.X.b) → 0 < remb w c

theorem exists_sqrt_H {r : ℕ} {T : E.U} (hT : T ∈ E.H r) {v : Place k} (hv : v ∈ E.V) :
    ∃ z : Kv v, z ^ 2 = emb v (nrd (T : E.D)) ∧ ‖z - 1‖ * ‖(2 : Kv v)‖ ≤ E.rad r v := by
  have h := nrd_near (rad_le_one r v) (mem_H.1 hT v hv)
  simp only [nv, map_sub, map_one] at h
  have h4 : ‖(1 : Kv v) ^ 2 - emb v (nrd (T : E.D))‖ < ‖2 * (1 : Kv v)‖ ^ 2 := by
    rw [one_pow, norm_sub_rev, mul_one, ← norm_pow, show (2 : Kv v) ^ 2 = 4 by norm_num]
    exact h.trans_lt (rad_lt_four hv r)
  obtain ⟨z, hz, hz'⟩ := QuaternionKernel.Algebra.exists_sqrt_near h4
  rw [one_pow, norm_sub_rev (1 : Kv v), mul_one] at hz'
  exact ⟨z, hz, hz'.trans h⟩

theorem adm_nrd {r : ℕ} {T : E.U} (hT : T ∈ E.H r) : E.Adm (nrd (T : E.D)) := by
  refine ⟨nrd_unit T, fun v hv => ?_, fun w hw => ?_⟩
  · obtain ⟨z, hz, -⟩ := exists_sqrt_H hT hv; exact ⟨z, by rw [← hz, sq]⟩
  · rw [QuaternionKernel.Algebra.splits_real_iff ((map_ne_zero _).2 E.X.a_ne) ((map_ne_zero _).2 E.X.b_ne),
      not_or, not_lt, not_lt] at hw
    have h0 : remb w (nrd (T : E.D)) ≠ 0 := (map_ne_zero _).2 (nrd_unit T)
    refine lt_of_le_of_ne ?_ h0.symm
    rw [← nrd_qmap, nrd]
    set y := qmap (remb w) (T : E.D)
    have := mul_nonneg_of_nonpos_of_nonpos hw.1 hw.2
    nlinarith [sq_nonneg y.re, mul_nonneg (neg_nonneg.2 hw.1) (sq_nonneg y.imI),
      mul_nonneg (neg_nonneg.2 hw.2) (sq_nonneg y.imJ), mul_nonneg this (sq_nonneg y.imK)]

/-- One more field `k(x n)` whose norms, together with those of each earlier field,
cover `C`. -/
theorem exists_field {N : Subgroup E.U} {r m : ℕ} (hN : E.Wit N r m) (x : E.U)
    (C : Finset kˣ) (hC : ∀ c ∈ C, E.Adm c) (P : Finset k) (hP : ∀ d ∈ P, d ≠ 0) :
    ∃ n ∈ E.F r, n ∈ N ∧ dsc ((x * n : E.U) : E.D) ≠ 0 ∧
      ∀ d ∈ P, ∀ c ∈ C, c ∈ nrms d ⊔ nrms (dsc ((x * n : E.U) : E.D)) := by
  classical
  let bad : Set (Place k) := {v | nv v (2 : k) ≠ 1} ∪ (⋃ c ∈ C, {v | nv v c ≠ 1}) ∪
    ⋃ d ∈ P, {v | nv v d ≠ 1}
  have hbad : bad.Finite := by
    refine ((?_ : Set.Finite _).union (C.finite_toSet.biUnion fun c _ =>
      QuaternionKernel.Algebra.finite_norm_ne_one c.ne_zero)).union
      (P.finite_toSet.biUnion fun d hd => QuaternionKernel.Algebra.finite_norm_ne_one (hP d hd))
    exact QuaternionKernel.Algebra.finite_norm_ne_one two_ne_zero
  obtain ⟨v0, -, hv0, -⟩ := QuaternionKernel.Approx.exists_place_out E.V
  obtain ⟨s, hs, t, ht, hW, hR⟩ := exists_wit (r := r) hN.1 x (insert v0 (hbad.toFinset \ E.V))
    (fun v hv => (Finset.mem_insert.1 hv).elim (· ▸ hv0) fun h => (Finset.mem_sdiff.1 h).2)
  set y : E.D := ((x * ⁅s, t⁆ ^ m : E.U) : E.D)
  have hd : dsc y ≠ 0 := fun h => by
    have := hW v0 (Finset.mem_insert_self _ _)
    change Big (qmap (emb v0) y) at this
    unfold Big at this
    rw [nrd_eq, map_bil, show bil y y = 0 from h, map_zero, sub_zero, trd, norm_mul, mul_pow,
      norm_pow] at this
    have h2 : ‖(2 : Kv v0)‖ ^ 2 ≤ 4 := by
      nlinarith [QuaternionKernel.Algebra.norm_two_le (F := Kv v0), norm_nonneg (2 : Kv v0)]
    nlinarith [sq_nonneg ‖(qmap (emb v0) y).re‖]
  refine ⟨_, pow_mem (mul_mem (mul_mem (mul_mem hs ht) (inv_mem hs)) (inv_mem ht)) m,
    hN.2 s hs t ht, hd, fun d hdP c hc => mem_sup_nrms_of_forall (hP d hdP) hd (fun v => ?_)
      fun w => ?_⟩
  · by_cases hV : v ∈ E.V
    · exact Subgroup.mem_sup_left (QuaternionKernel.Embed.lsqF_le_lnmF _ v
        (QuaternionKernel.Embed.mem_lsqF.2 ((hC c hc).2.1 v hV)))
    by_cases hb : v ∈ bad
    · refine Subgroup.mem_sup_right (mem_lnmF.2 (QuaternionKernel.Embed.isNorm_of_isSquare ((map_ne_zero _).2 hd) ?_ _))
      have := isSquare_of_big (hW v (Finset.mem_insert_of_mem
        (Finset.mem_sdiff.2 ⟨hbad.mem_toFinset.2 hb, hV⟩)))
      rwa [map_bil] at this
    · simp only [bad, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists,
        not_not] at hb
      obtain ⟨p, q, h⟩ := QuaternionKernel.Algebra.splits_of_units (by rw [← map_ofNat (emb v) 2]; exact hb.1.1) (hb.2 d hdP)
        (hb.1.2 c hc)
      exact Subgroup.mem_sup_left (mem_lnmF.2 ⟨p, q, h.symm⟩)
  · by_cases hw : w.IsReal
    · by_cases hsp : QuaternionKernel.Algebra.Splits (remb ⟨w, hw⟩ E.X.a) (remb ⟨w, hw⟩ E.X.b)
      · refine Subgroup.mem_sup_right (mem_lnmI.2 (Or.inl ((QuaternionKernel.Embed.splitInf_iff hw _).2 ?_)))
        have := pos_of_big (hR ⟨w, hw⟩ hsp)
        rwa [map_bil] at this
      · exact Subgroup.mem_sup_left (mem_lnmI.2 (Or.inr ((QuaternionKernel.Embed.splitInf_iff hw _).2
          ((hC c hc).2.2 ⟨w, hw⟩ hsp))))
    · exact Subgroup.mem_sup_left (mem_lnmI.2 (Or.inr (Or.inl
        (InfinitePlace.not_isReal_iff_isComplex.1 hw))))

end Env

end

end Semilocal
