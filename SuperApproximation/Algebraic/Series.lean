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

public import SuperApproximation.Return.CoverLift
public import SuperApproximation.Product.Lie

/-!
# Calculus with the formal exponential of a matrix

Conjugation by `exp (t y)`, the first coefficient of a polynomial along a curve, maps with a
denominator, and the Lie algebra of a subgroup cut out by equations.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module ProductTheory

namespace ModelSetup

noncomputable section

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- A vector outside a subspace is detected by a linear form vanishing on it. -/
theorem mem_of_dual {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} {x : V} (h : ∀ l : V →ₗ[F] F, (∀ y ∈ W, l y = 0) → l x = 0) : x ∈ W := by
  by_contra hx
  obtain ⟨l, hl, hW⟩ := Submodule.exists_le_ker_of_notMem hx
  exact hl (h l fun y hy => hW hy)

/-! ### Coefficients -/

/-- A constant matrix of power series. -/
def cS (a : Mat ι K) : Mat ι (PowerSeries K) := a.map PowerSeries.C

/-- The derivative of a matrix of power series. -/
def dS (E : Mat ι (PowerSeries K)) : Mat ι (PowerSeries K) := E.map PowerSeries.derivative

theorem cf_ext {E F : Mat ι (PowerSeries K)} (h : ∀ m, cf m E = cf m F) : E = F := by
  ext i j m
  exact congrFun (congrFun (h m) i) j

theorem cf_add (m : ℕ) (E F : Mat ι (PowerSeries K)) : cf m (E + F) = cf m E + cf m F := by
  ext i j; simp [cf_apply]

theorem cf_sub (m : ℕ) (E F : Mat ι (PowerSeries K)) : cf m (E - F) = cf m E - cf m F := by
  ext i j; simp [cf_apply]

theorem cf_zero (m : ℕ) : cf m (0 : Mat ι (PowerSeries K)) = 0 := by
  ext i j; simp [cf_apply]

theorem cf_cS (m : ℕ) (a : Mat ι K) : cf m (cS a) = if m = 0 then a else 0 := by
  ext i j; simp only [cf_apply, cS, Matrix.map_apply, PowerSeries.coeff_C]; split_ifs <;> rfl

theorem cS_mul (a b : Mat ι K) : cS (a * b) = cS a * cS b := Matrix.map_mul
theorem cS_neg (a : Mat ι K) : cS (-a) = -cS a := by ext1 i j; simp [cS]
theorem cS_one : cS (1 : Mat ι K) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem cf_mul_cS (m : ℕ) (E : Mat ι (PowerSeries K)) (a : Mat ι K) :
    cf m (E * cS a) = cf m E * a := by
  ext i j; simp [cf_apply, cS, Matrix.mul_apply]

theorem cf_cS_mul (m : ℕ) (E : Mat ι (PowerSeries K)) (a : Mat ι K) :
    cf m (cS a * E) = a * cf m E := by
  ext i j; simp [cf_apply, cS, Matrix.mul_apply]

theorem cf_zero_mul (E F : Mat ι (PowerSeries K)) : cf 0 (E * F) = cf 0 E * cf 0 F := by
  ext i j; simp [cf_apply, Matrix.mul_apply, PowerSeries.coeff_mul]

theorem cf_one_mul (E F : Mat ι (PowerSeries K)) :
    cf 1 (E * F) = cf 0 E * cf 1 F + cf 1 E * cf 0 F := by
  ext i j
  simp [cf_apply, Matrix.mul_apply, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.sum_add_distrib]

theorem cf_dS (m : ℕ) (E : Mat ι (PowerSeries K)) : cf m (dS E) = ((m : K) + 1) • cf (m + 1) E := by
  ext i j; simp [cf_apply, dS, PowerSeries.coeff_derivative, mul_comm]

theorem dS_mul (E F : Mat ι (PowerSeries K)) : dS (E * F) = dS E * F + E * dS F := by
  ext1 i j
  simp only [dS, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem dS_cS (a : Mat ι K) : dS (cS a) = 0 := by ext1 i j; simp [dS, cS]

theorem coeff_zero_evS (E : Mat ι (PowerSeries K)) (P : MP ι K) :
    PowerSeries.coeff 0 (evS E P) = ev (cf 0 E) P := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, const_evS]

theorem coeff_one_evS (E : Mat ι (PowerSeries K)) (P : MP ι K) :
    PowerSeries.coeff 1 (evS E P) = mdir (cf 0 E) (cf 1 E) P := by
  have h := PowerSeries.coeff_derivative (evS E P) 0
  unfold evS at h
  rw [deriv_evS, PowerSeries.coeff_zero_eq_constantCoeff_apply, dd_map] at h
  have e : PowerSeries.constantCoeff.comp (eval₂Hom PowerSeries.C (co E)) = ev (cf 0 E) :=
    RingHom.ext (const_evS E)
  rw [e] at h
  simp only [zero_add, Nat.cast_zero, mul_one] at h
  rw [evS, ← h]
  unfold mdir dir
  congr 1
  funext ⟨i, j⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
  simp [co, cf_apply]

theorem mem_tan_of_evS {S : Set (Mat ι K)} {E : Mat ι (PowerSeries K)}
    (h : ∀ P, MVan S P → evS E P = 0) : cf 1 E ∈ tan S (cf 0 E) := fun P hP => by
  rw [← coeff_one_evS, h P hP, map_zero]

theorem evS_aeval (E : Mat ι (PowerSeries K)) (M : Mat ι (MP ι K)) (P : MP ι K) :
    evS E (aeval (co M) P) = evS (M.map (evS E)) P := by
  have : (evS E).comp (aeval (co M)).toRingHom = evS (M.map (evS E)) :=
    MvPolynomial.ringHom_ext (fun a => by simp [evS_C]) fun ⟨i, j⟩ => by simp [evS_X, co]
  exact RingHom.congr_fun this P

theorem ev_aeval (g : Mat ι K) (M : Mat ι (MP ι K)) (P : MP ι K) :
    ev g (aeval (co M) P) = ev (M.map (ev g)) P :=
  Shared.Dim.Geo'.ev_aeval (co g) (co M) P

theorem ev_det (g : Mat ι K) (M : Mat ι (MP ι K)) : ev g M.det = (M.map (ev g)).det :=
  RingHom.map_det _ _

theorem evS_det (E : Mat ι (PowerSeries K)) (M : Mat ι (MP ι K)) :
    evS E M.det = (M.map (evS E)).det := RingHom.map_det _ _

theorem map_adj {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Mat ι A) :
    M.adjugate.map f = (M.map f).adjugate := RingHom.map_adjugate f M

theorem evS_cst' (E : Mat ι (PowerSeries K)) (a : Mat ι K) : (cst a).map (evS E) = cS a :=
  evS_cst E a

/-! ### Maps with a denominator -/

/-- `δ ^ n * P (M / δ)` is a polynomial, over every ring. -/
theorem exists_clear (δ : MP ι K) (M : Mat ι (MP ι K)) (P : MP ι K) :
    ∃ (n : ℕ) (P' : MP ι K), ∀ (A : Type) [CommRing A] (c : K →+* A) (x : ι × ι → A)
      (N : Mat ι A), M.map (eval₂Hom c x) = eval₂Hom c x δ • N →
        eval₂Hom c x P' = eval₂Hom c x δ ^ n * eval₂Hom c (co N) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun A _ c x N _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n, p', hp⟩ := hp
    obtain ⟨m, q', hq⟩ := hq
    refine ⟨n + m, δ ^ m * p' + δ ^ n * q', fun A _ c x N h => ?_⟩
    simp only [map_add, map_mul, map_pow, hp A c x N h, hq A c x N h]; ring
  | mul_X p ij hp =>
    obtain ⟨n, p', hp⟩ := hp
    refine ⟨n + 1, p' * M ij.1 ij.2, fun A _ c x N h => ?_⟩
    have := congrFun (congrFun h ij.1) ij.2
    rw [Matrix.map_apply] at this
    simp only [map_mul, hp A c x N h, this, eval₂Hom_X', Matrix.smul_apply, smul_eq_mul, co]
    ring

/-- If the map `g ↦ M g / δ g` sends `S` into `T`, it sends curves in `S` to curves in `T`. -/
theorem evS_clear {S T : Set (Mat ι K)} (δ : MP ι K) (M : Mat ι (MP ι K))
    (hS : ∀ g ∈ S, ev g δ ≠ 0 ∧ ∃ N ∈ T, M.map (ev g) = ev g δ • N)
    {E N : Mat ι (PowerSeries K)} (hE : ∀ P, MVan S P → evS E P = 0)
    (hδ : evS E δ ≠ 0) (hN : M.map (evS E) = evS E δ • N) {P : MP ι K} (hP : MVan T P) :
    evS N P = 0 := by
  obtain ⟨n, P', h⟩ := exists_clear δ M P
  have h1 : MVan S P' := fun g hg => by
    obtain ⟨-, N, hN, e⟩ := hS g hg
    exact (h K (RingHom.id K) (co g) N e).trans (mul_eq_zero_of_right _ (hP N hN))
  have h2 := hE P' h1
  rw [show evS E P' = _ from h _ PowerSeries.C (co E) N hN] at h2
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hδ)

/-! ### The exponential -/

section Exp
variable [CharZero K]

theorem dS_expS (g y : Mat ι K) : dS (expS g y) = expS g y * cS y := by
  ext1 i j; exact deriv_expS g y i j

theorem expS_comm (y : Mat ι K) : expS 1 y * cS y = cS y * expS 1 y := cf_ext fun m => by
  rw [cf_mul_cS, cf_cS_mul, cf_expS, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← pow_succ, ← pow_succ']

theorem dS_expS' (y : Mat ι K) : dS (expS 1 y) = cS y * expS 1 y := by
  rw [dS_expS, expS_comm]

theorem eq_cS_of_dS {E : Mat ι (PowerSeries K)} (h : dS E = 0) : E = cS (cf 0 E) :=
  cf_ext fun m => by
    rw [cf_cS]
    cases m with
    | zero => simp
    | succ m =>
      have := congrArg (cf m) h
      rw [cf_dS, cf_zero] at this
      simpa using (smul_eq_zero.1 this).resolve_left (Nat.cast_add_one_ne_zero m)

theorem expS_mul_neg (y : Mat ι K) : expS 1 y * expS 1 (-y) = 1 := by
  rw [eq_cS_of_dS (E := expS 1 y * expS 1 (-y)), cf_zero_mul]
  · simp [cS_one]
  · rw [dS_mul, dS_expS, dS_expS', cS_neg]; simp [Matrix.mul_assoc]

theorem expS_neg_mul (y : Mat ι K) : expS 1 (-y) * expS 1 y = 1 := by
  simpa using expS_mul_neg (-y)

theorem det_expS_ne (y : Mat ι K) : (expS 1 y).det ≠ 0 := fun h => by
  have := congrArg Matrix.det (expS_mul_neg y)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem adj_expS (y : Mat ι K) : (expS 1 y).adjugate = (expS 1 y).det • expS 1 (-y) := by
  calc (expS 1 y).adjugate = (expS 1 y).adjugate * (expS 1 y * expS 1 (-y)) := by
        rw [expS_mul_neg, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

/-- `exp (t y) w exp (- t y)`. -/
def adS (y w : Mat ι K) : Mat ι (PowerSeries K) := expS 1 y * cS w * expS 1 (-y)

theorem cf_zero_adS (y w : Mat ι K) : cf 0 (adS y w) = w := by simp [adS, cf_zero_mul, cf_cS]

theorem cf_adS_succ (y w : Mat ι K) (m : ℕ) :
    ((m : K) + 1) • cf (m + 1) (adS y w) = y * cf m (adS y w) - cf m (adS y w) * y := by
  have : dS (adS y w) = cS y * adS y w - adS y w * cS y := by
    rw [adS, dS_mul, dS_mul, dS_cS, dS_expS', dS_expS, cS_neg]
    simp [Matrix.mul_assoc, sub_eq_add_neg]
  rw [← cf_dS, this, cf_sub, cf_cS_mul, cf_mul_cS]

theorem cf_one_adS (y w : Mat ι K) : cf 1 (adS y w) = y * w - w * y := by
  simpa [cf_zero_adS] using cf_adS_succ y w 0

theorem cf_adS_mem {y w : Mat ι K} {W W' : Submodule K (Mat ι K)} (hle : W' ≤ W) (hw : w ∈ W)
    (hy : ∀ v ∈ W, y * v - v * y ∈ W') (m : ℕ) : cf (m + 1) (adS y w) ∈ W' := by
  have key : ∀ m, cf m (adS y w) ∈ W → cf (m + 1) (adS y w) ∈ W' := fun m hm =>
    (W'.smul_mem_iff (Nat.cast_add_one_ne_zero m)).1 (by rw [cf_adS_succ]; exact hy _ hm)
  induction m with
  | zero => exact key 0 (by rwa [cf_zero_adS])
  | succ m ih => exact key _ (hle ih)

/-- The polynomial matrix `det g • g w g⁻¹`. -/
def adM (w : Mat ι K) : Mat ι (MP ι K) := gen ι K * cst w * (gen ι K).adjugate

theorem ev_adM (w : Mat ι K) {g g' : Mat ι K} (h : g * g' = 1) :
    (adM w).map (ev g) = g.det • (g * w * g') := by
  have : g.adjugate = g.det • g' := by
    calc g.adjugate = g.adjugate * (g * g') := by rw [h, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [adM, Matrix.map_mul, Matrix.map_mul, map_adj, ev_gen, ev_cst, this, Matrix.mul_smul]

theorem evS_adM (y w : Mat ι K) :
    (adM w).map (evS (expS 1 y)) = (expS 1 y).det • adS y w := by
  rw [adM, Matrix.map_mul, Matrix.map_mul, map_adj, evS_gen, evS_cst', adj_expS, Matrix.mul_smul]
  rfl

/-- The polynomial `det g * l (g w g⁻¹ - w)`. -/
def adP (w : Mat ι K) (l : Mat ι K →ₗ[K] K) : MP ι K :=
  aeval (co (adM w)) (linP l) - (gen ι K).det * C (l w)

theorem ev_adP (w : Mat ι K) (l : Mat ι K →ₗ[K] K) {g g' : Mat ι K} (h : g * g' = 1) :
    ev g (adP w l) = g.det * l (g * w * g' - w) := by
  rw [adP, map_sub, map_mul, ev_aeval, ev_adM w h, ev_linP, ev_det, ev_gen, ev_C, map_smul,
    map_sub, smul_eq_mul, mul_sub]

theorem coeff_adS (y w : Mat ι K) (l : Mat ι K →ₗ[K] K) (m : ℕ) :
    PowerSeries.coeff m (evS (adS y w) (linP l - C (l w))) = l (cf m (adS y w) - cf m (cS w)) := by
  rw [map_sub, map_sub, coeff_evS_linP, evS_C, PowerSeries.coeff_C, cf_cS, map_sub]
  split_ifs <;> simp

theorem evS_adP (y w : Mat ι K) (l : Mat ι K →ₗ[K] K) :
    evS (expS 1 y) (adP w l) = (expS 1 y).det * evS (adS y w) (linP l - C (l w)) := by
  have : evS (adS y w) (linP l - C (l w)) = evS (adS y w) (linP l) - PowerSeries.C (l w) := by
    rw [map_sub, evS_C]
  rw [adP, map_sub, map_mul, evS_aeval, evS_adM, evS_det, evS_gen, evS_C, this, mul_sub]
  congr 1
  simp only [linP, map_sum, map_mul, evS_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
  rw [evS_X, evS_X, Matrix.smul_apply, smul_eq_mul, mul_left_comm]

/-- Differentiating `g ↦ g w g⁻¹`. -/
theorem bracket_mem {H : Set (Mat ι K)} (hH : MGrp H) {W : Submodule K (Mat ι K)} {w y : Mat ι K}
    (h : ∀ g ∈ H, ∀ g', g * g' = 1 → g * w * g' - w ∈ W) (hy : y ∈ lie H) :
    y * w - w * y ∈ W := mem_of_dual fun l hl => by
  have h0 : evS (expS 1 y) (adP w l) = 0 := evS_expS_eq_zero hH hH.one hy fun g hg => by
    obtain ⟨g', -, e⟩ := hH.inv g hg
    rw [ev_adP w l e, hl _ (h g hg g' e), mul_zero]
  rw [evS_adP] at h0
  have := coeff_adS y w l 1
  rw [(mul_eq_zero.1 h0).resolve_left (det_expS_ne y), cf_one_adS, cf_cS] at this
  simpa using this.symm

theorem evS_adP_eq_zero {y w : Mat ι K} {W W' : Submodule K (Mat ι K)} (hle : W' ≤ W)
    (hw : w ∈ W) (hy : ∀ v ∈ W, y * v - v * y ∈ W') {l : Mat ι K →ₗ[K] K}
    (hl : ∀ v ∈ W', l v = 0) : evS (expS 1 y) (adP w l) = 0 := by
  rw [evS_adP]
  refine mul_eq_zero_of_right _ ?_
  ext m
  rw [coeff_adS, cf_cS, map_zero]
  cases m with
  | zero => simp [cf_zero_adS]
  | succ m => simpa using hl _ (cf_adS_mem hle hw hy m)

end Exp

/-! ### Subgroups cut out by equations -/

/-- If `T` contains the invertible common zeros of `S` and the ideal of `H`, a curve through
`1` in `H` on which `S` vanishes is tangent to `T`. -/
theorem mem_lie_of_cut [IsAlgClosed K] {H T : Set (Mat ι K)} (S : Set (MP ι K))
    (hT : ∀ g ∈ mcl H, g.det ≠ 0 → (∀ P ∈ S, ev g P = 0) → g ∈ T)
    {E : Mat ι (PowerSeries K)} (h1 : cf 0 E = 1) (hE : ∀ P, MVan H P → evS E P = 0)
    (hS : ∀ P ∈ S, evS E P = 0) : cf 1 E ∈ lie T := by
  unfold lie; rw [← h1]
  refine mem_tan_of_evS fun P hP => ?_
  let I : Ideal (MP ι K) := RingHom.ker (evS E)
  have hmem : (gen ι K).det * P ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    change ev (ofCo x) _ = 0
    rw [map_mul, ev_det, ev_gen]
    by_cases hd : (ofCo x).det = 0
    · rw [hd, zero_mul]
    · exact mul_eq_zero_of_right _ (hP _ (hT (ofCo x) (fun Q hQ => hx Q (hE Q hQ)) hd
        fun Q hQ => hx Q (hS Q hQ)))
  obtain ⟨n, hn⟩ := hmem
  rw [RingHom.mem_ker, map_pow, map_mul] at hn
  refine (mul_eq_zero.1 (eq_zero_of_pow_eq_zero hn)).resolve_left fun h => ?_
  have := coeff_zero_evS E (gen ι K).det
  rw [h, map_zero, ev_det, ev_gen, h1, Matrix.det_one] at this
  exact zero_ne_one this

end

end ModelSetup
