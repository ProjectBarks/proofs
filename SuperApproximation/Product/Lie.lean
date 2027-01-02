/-
Copyright 2026 Brandon Barker.
This file contains material derived from https://github.com/constantterm/gln,
Functoriality/SmallRank/GroupTheory/Adequacy/JordanSemisimpleEndomorphisms.lean, licensed under the Apache License, Version 2.0.
Modifications: the argument is restated in the setting and notation of this
development.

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

public import SuperApproximation.Multiscale.Gowers
public import SuperApproximation.Product.Tangent

/-!
# The Lie algebra of a group of matrices

The Lie algebra is the tangent space at the identity. Its dimension equals the dimension of
the group: the upper bound comes from tangent vectors, the lower bound from the formal
exponential. The formal exponential follows constantterm/gln,
Functoriality/SmallRank/GroupTheory/Adequacy/JordanSemisimpleEndomorphisms.lean
(Apache License 2.0).
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Shared.Dim Module

namespace ProductTheory

noncomputable section

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- Directional derivative at a matrix. -/
def mdir (g v : Mat ι K) (P : MP ι K) : K := dir (co g) (co v) P

theorem mdir_add (g v w : Mat ι K) (P : MP ι K) : mdir g (v + w) P = mdir g v P + mdir g w P := by
  simp [mdir, dir, dd, co, add_mul, Finset.sum_add_distrib]

theorem mdir_smul (g v : Mat ι K) (c : K) (P : MP ι K) : mdir g (c • v) P = c * mdir g v P :=
  dd_smul _ _ c P

theorem mdir_zero (g : Mat ι K) (P : MP ι K) : mdir g 0 P = 0 := by simp [mdir, dir, dd, co]

/-- The tangent space of `S` at `g`. -/
def tan (S : Set (Mat ι K)) (g : Mat ι K) : Submodule K (Mat ι K) where
  carrier := {v | ∀ P, MVan S P → mdir g v P = 0}
  add_mem' ha hb P hP := by rw [mdir_add, ha P hP, hb P hP, add_zero]
  zero_mem' P _ := mdir_zero g P
  smul_mem' c v hv P hP := by rw [mdir_smul, hv P hP, mul_zero]

theorem mem_tan {S : Set (Mat ι K)} {g v : Mat ι K} :
    v ∈ tan S g ↔ ∀ P, MVan S P → mdir g v P = 0 := Iff.rfl

theorem tan_mono {S T : Set (Mat ι K)} (h : S ⊆ T) (g : Mat ι K) : tan S g ≤ tan T g :=
  fun _ hv P hP => hv P fun x hx => hP x (h hx)

theorem tan_congr {S T : Set (Mat ι K)} (h : ∀ P, MVan S P ↔ MVan T P) (g : Mat ι K) :
    tan S g = tan T g :=
  Submodule.ext fun _ => ⟨fun H P hP => H P ((h P).2 hP), fun H P hP => H P ((h P).1 hP)⟩

theorem tan_mcl (S : Set (Mat ι K)) (g : Mat ι K) : tan (mcl S) g = tan S g :=
  tan_congr (fun _ => mvan_mcl) g

/-- Chain rule for a polynomial matrix. -/
theorem tan_map {S T : Set (Mat ι K)} (M : Mat ι (MP ι K))
    (hM : ∀ x ∈ S, M.map (ev x) ∈ mcl T) {g v : Mat ι K} (hv : v ∈ tan S g) :
    M.map (mdir g v) ∈ tan T (M.map (ev g)) := by
  have h1 : IsTan (cs S) (co g) (co v) := fun P hP => hv P (mvan_iff.1 hP)
  have h2 := h1.map (T := cs T) (co M) fun x hx => by
    rw [← cs_mcl]; exact hM (ofCo x) hx
  exact fun P hP => h2 P (mvan_iff.2 hP)

/-! ### Linear forms -/

/-- The polynomial of a linear form. -/
def linP (L : Mat ι K →ₗ[K] K) : MP ι K :=
  ∑ ij : ι × ι, C (L (Matrix.single ij.1 ij.2 1)) * X ij

theorem lin_eq_sum (L : Mat ι K →ₗ[K] K) (g : Mat ι K) :
    L g = ∑ ij : ι × ι, L (Matrix.single ij.1 ij.2 1) * g ij.1 ij.2 := by
  classical
  conv_lhs => rw [Matrix.matrix_eq_sum_single g]
  simp only [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

@[simp] theorem ev_linP (L : Mat ι K →ₗ[K] K) (g : Mat ι K) : ev g (linP L) = L g := by
  rw [lin_eq_sum L g]; simp [linP, ev, co]

theorem dd_sum {σ A κ : Type} [CommRing A] [Fintype σ] (φ : MvPolynomial σ K →+* A) (w : σ → A)
    (t : Finset κ) (f : κ → MvPolynomial σ K) : dd φ w (∑ k ∈ t, f k) = ∑ k ∈ t, dd φ w (f k) := by
  simp only [dd, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem dd_linP {A : Type} [CommRing A] (φ : MP ι K →+* A) (w : ι × ι → A)
    (L : Mat ι K →ₗ[K] K) :
    dd φ w (linP L) = ∑ ij : ι × ι, φ (C (L (Matrix.single ij.1 ij.2 1))) * w ij := by
  unfold linP
  rw [dd_sum]
  simp [dd_mul]

@[simp] theorem mdir_linP (L : Mat ι K →ₗ[K] K) (g v : Mat ι K) : mdir g v (linP L) = L v := by
  unfold mdir dir
  rw [dd_linP, lin_eq_sum L v]
  simp [co]

theorem mdir_sub (g v : Mat ι K) (P Q : MP ι K) : mdir g v (P - Q) = mdir g v P - mdir g v Q := by
  simp [mdir, dir, dd, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem mdir_C (g v : Mat ι K) (a : K) : mdir g v (C a) = 0 := dd_C _ _ a

/-- A linear form constant on `S` vanishes on tangent vectors. -/
theorem tan_lin {S : Set (Mat ι K)} {g v : Mat ι K} (hv : v ∈ tan S g) (L : Mat ι K →ₗ[K] K)
    (c : K) (h : ∀ x ∈ S, L x = c) : L v = 0 := by
  have := mem_tan.1 hv (linP L - C c) fun x hx => by rw [map_sub, ev_linP, ev_C, h x hx, sub_self]
  simpa [mdir_sub] using this

/-- A linear map constant on `S` vanishes on tangent vectors. -/
theorem tan_lin' {V : Type} [AddCommGroup V] [Module K V] {S : Set (Mat ι K)} {g v : Mat ι K}
    (hv : v ∈ tan S g) (L : Mat ι K →ₗ[K] V) (c : V) (h : ∀ x ∈ S, L x = c) : L v = 0 :=
  (Module.forall_dual_apply_eq_zero_iff K (L v)).1 fun φ =>
    tan_lin hv (φ ∘ₗ L) (φ c) fun x hx => by simp [h x hx]

/-- If `S` lies in an affine subspace `a + W`, tangent vectors lie in `W`. -/
theorem tan_le {S : Set (Mat ι K)} {g : Mat ι K} (W : Submodule K (Mat ι K)) (a : Mat ι K)
    (h : ∀ x ∈ S, x - a ∈ W) : tan S g ≤ W := fun v hv =>
  (Submodule.Quotient.mk_eq_zero W).1 (tan_lin' hv W.mkQ (W.mkQ a) fun x hx =>
    (Submodule.Quotient.eq W).2 (h x hx))

/-- The polynomial matrix of a linear map. -/
def linM (L : Mat ι K →ₗ[K] Mat ι K) : Mat ι (MP ι K) :=
  Matrix.of fun i j => linP (Matrix.entryLinearMap K K i j ∘ₗ L)

@[simp] theorem ev_linM (L : Mat ι K →ₗ[K] Mat ι K) (g : Mat ι K) : (linM L).map (ev g) = L g := by
  ext i j; simp [linM]

@[simp] theorem mdir_linM (L : Mat ι K →ₗ[K] Mat ι K) (g v : Mat ι K) :
    (linM L).map (mdir g v) = L v := by
  ext i j; simp [linM]

theorem tan_linM {S T : Set (Mat ι K)} (L : Mat ι K →ₗ[K] Mat ι K)
    (hL : ∀ x ∈ S, L x ∈ mcl T) {g v : Mat ι K} (hv : v ∈ tan S g) : L v ∈ tan T (L g) := by
  simpa using tan_map (linM L) (T := T) (S := S) (by simpa using hL) hv

/-! ### The Lie algebra -/


/-- The Lie algebra of a set of matrices. -/
def lie (H : Set (Mat ι K)) : Submodule K (Mat ι K) := tan H 1

theorem lie_mono {H H' : Set (Mat ι K)} (h : H ⊆ H') : lie H ≤ lie H' := tan_mono h 1

theorem lie_mcl (H : Set (Mat ι K)) : lie (mcl H) = lie H := tan_mcl H 1

theorem lie_mulL {H : Set (Mat ι K)} (hH : MGrp H) {g y : Mat ι K} (hg : g ∈ H)
    (hy : y ∈ lie H) : g * y ∈ tan H g := by
  simpa using tan_linM (T := H) (S := H) (LinearMap.mulLeft K g)
    (fun x hx => sub_mcl H (hH.mul g hg x hx)) hy

theorem lie_of_tan {H : Set (Mat ι K)} (hH : MGrp H) {g g' v : Mat ι K} (hg' : g' ∈ H)
    (e : g' * g = 1) (hv : v ∈ tan H g) : g' * v ∈ lie H := by
  have := tan_linM (T := H) (S := H) (LinearMap.mulLeft K g')
    (fun x hx => sub_mcl H (hH.mul g' hg' x hx)) hv
  simp only [LinearMap.mulLeft_apply, e] at this
  exact this

/-- Conjugation by a linear map. -/
def conjL (a b : Mat ι K) : Mat ι K →ₗ[K] Mat ι K :=
  LinearMap.mulRight K b ∘ₗ LinearMap.mulLeft K a

@[simp] theorem conjL_apply (a b x : Mat ι K) : conjL a b x = a * x * b := rfl

theorem lie_conj {H H' : Set (Mat ι K)} {a b y : Mat ι K} (e : a * b = 1)
    (h : ∀ x ∈ H, a * x * b ∈ mcl H') (hy : y ∈ lie H) : a * y * b ∈ lie H' := by
  have := tan_linM (conjL a b) h hy
  simp only [conjL_apply, Matrix.mul_one, e] at this
  exact this

/-- Upper bound: a group has dimension at most that of its Lie algebra. -/
theorem mdim_of_lie [CharZero K] {H : Set (Mat ι K)} (hH : MGrp H) {d : ℕ}
    (hd : finrank K (lie H) ≤ d) : MDim H (d + 1) := by
  refine dimLt_of_tan fun s hs v hv hli => ?_
  obtain ⟨b, hb, e⟩ := hH.inv (ofCo s) hs
  let w : Fin (d + 1) → lie H := fun k => ⟨b * ofCo (v k),
    lie_of_tan hH hb (mul_comm_one e) fun P hP => hv k P (mvan_iff.2 hP)⟩
  have hw : LinearIndependent K w := by
    refine LinearIndependent.of_comp (f := (LinearMap.mulLeft K (ofCo s)) ∘ₗ (lie H).subtype) ?_
    have : ⇑((LinearMap.mulLeft K (ofCo s)) ∘ₗ (lie H).subtype) ∘ w = fun k => ofCo (v k) :=
      funext fun k => by
        change ofCo s * (b * ofCo (v k)) = _
        rw [← Matrix.mul_assoc, e, Matrix.one_mul]
    rw [this]
    let E : (ι × ι → K) →ₗ[K] Mat ι K :=
      { toFun := ofCo, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact hli.map' E (LinearMap.ker_eq_bot.2 fun a b h => congrArg co h)
  have := hw.fintype_card_le_finrank
  simp at this
  omega

/-! ### The formal exponential -/

/-- The left-invariant derivation attached to `y`. -/
def rder (y : Mat ι K) (P : MP ι K) : MP ι K := dd (RingHom.id _) (co (gen ι K * cst y)) P

theorem ev_rder (g y : Mat ι K) (P : MP ι K) : ev g (rder y P) = mdir g (g * y) P := by
  unfold rder mdir dir
  rw [dd_map]
  congr 1
  funext ij
  have : (gen ι K * cst y).map (ev g) = g * y := by simp [Matrix.map_mul]
  exact congrFun (congrArg co this) ij

theorem rder_van {H : Set (Mat ι K)} (hH : MGrp H) {y : Mat ι K} (hy : y ∈ lie H) {P : MP ι K}
    (hP : MVan H P) : MVan H (rder y P) := fun g hg => by
  rw [ev_rder]; exact lie_mulL hH hg hy P hP

/-- `g * exp (X y)` as a matrix of power series. -/
def expS (g y : Mat ι K) : Mat ι (PowerSeries K) :=
  Matrix.of fun i j => PowerSeries.mk fun m => ((m.factorial : K)⁻¹) * (g * y ^ m) i j

/-- Evaluation at a matrix of power series. -/
def evS (E : Mat ι (PowerSeries K)) : MP ι K →+* PowerSeries K := eval₂Hom PowerSeries.C (co E)

/-- The `m`-th coefficient matrix. -/
def cf (m : ℕ) (E : Mat ι (PowerSeries K)) : Mat ι K := E.map (PowerSeries.coeff m)

@[simp] theorem cf_expS (m : ℕ) (g y : Mat ι K) :
    cf m (expS g y) = ((m.factorial : K)⁻¹) • (g * y ^ m) := by
  ext i j; simp [cf, expS]

theorem cf_zero_expS (g y : Mat ι K) : cf 0 (expS g y) = g := by simp
theorem cf_one_expS (g y : Mat ι K) : cf 1 (expS g y) = g * y := by simp

theorem evS_X (E : Mat ι (PowerSeries K)) (i j : ι) : evS E (X (i, j)) = E i j := by simp [evS, co]
theorem evS_C (E : Mat ι (PowerSeries K)) (a : K) : evS E (C a) = PowerSeries.C a := by simp [evS]

@[simp] theorem evS_gen (E : Mat ι (PowerSeries K)) : (gen ι K).map (evS E) = E := by
  ext1 i j; exact evS_X E i j

@[simp] theorem evS_cst (E : Mat ι (PowerSeries K)) (a : Mat ι K) :
    (cst a).map (evS E) = a.map PowerSeries.C := by
  ext1 i j; exact evS_C E _

theorem cf_apply (m : ℕ) (E : Mat ι (PowerSeries K)) (i j : ι) :
    cf m E i j = PowerSeries.coeff m (E i j) := rfl

theorem const_evS (E : Mat ι (PowerSeries K)) (P : MP ι K) :
    PowerSeries.constantCoeff (evS E P) = ev (cf 0 E) P := by
  have : PowerSeries.constantCoeff.comp (evS E) = ev (cf 0 E) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun ⟨i, j⟩ => ?_
    · simp [evS_C]
    · rw [RingHom.comp_apply, evS_X, ev_X, cf_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact RingHom.congr_fun this P

theorem coeff_evS_linP (E : Mat ι (PowerSeries K)) (L : Mat ι K →ₗ[K] K) (m : ℕ) :
    PowerSeries.coeff m (evS E (linP L)) = L (cf m E) := by
  rw [lin_eq_sum L]
  simp [linP, evS, co, cf_apply]

theorem cf_linM (E : Mat ι (PowerSeries K)) (L : Mat ι K →ₗ[K] Mat ι K) (m : ℕ) :
    cf m ((linM L).map (evS E)) = L (cf m E) := by
  ext i j; exact coeff_evS_linP E (Matrix.entryLinearMap K K i j ∘ₗ L) m

theorem deriv_expS [CharZero K] (g y : Mat ι K) (i j : ι) :
    PowerSeries.derivative (expS g y i j) = (expS g y * y.map PowerSeries.C) i j := by
  ext m
  rw [PowerSeries.coeff_derivative, Matrix.mul_apply, map_sum]
  simp only [Matrix.map_apply, PowerSeries.coeff_mul_C, expS, Matrix.of_apply,
    PowerSeries.coeff_mk]
  rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
  have h1 : ((m : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have h2 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem deriv_evS {σ : Type} [Fintype σ] (x : σ → PowerSeries K) (P : MvPolynomial σ K) :
    PowerSeries.derivative (eval₂Hom PowerSeries.C x P) =
      dd (eval₂Hom PowerSeries.C x) (fun i => PowerSeries.derivative (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, dd_add, hp, hq]
  | mul_X p n hp => rw [map_mul, Derivation.leibniz, dd_mul, hp, dd_X]; simp [add_comm]

theorem deriv_evS_expS [CharZero K] (g y : Mat ι K) (P : MP ι K) :
    PowerSeries.derivative (evS (expS g y) P) = evS (expS g y) (rder y P) := by
  unfold rder
  rw [dd_map, RingHom.comp_id]
  unfold evS
  rw [deriv_evS]
  congr 1
  funext ⟨i, j⟩
  have : (gen ι K * cst y).map (evS (expS g y)) = expS g y * y.map PowerSeries.C := by
    simp [Matrix.map_mul]
  exact (deriv_expS g y i j).trans (congrFun (congrFun this i) j).symm

/-- Polynomials vanishing on a group vanish on the exponential of its Lie algebra. -/
theorem evS_expS_eq_zero [CharZero K] {H : Set (Mat ι K)} (hH : MGrp H) {g y : Mat ι K}
    (hg : g ∈ H) (hy : y ∈ lie H) {P : MP ι K} (hP : MVan H P) : evS (expS g y) P = 0 := by
  have key : ∀ (m : ℕ) (P : MP ι K), MVan H P → PowerSeries.coeff m (evS (expS g y) P) = 0 := by
    intro m
    induction m with
    | zero =>
      intro P hP
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, const_evS, cf_zero_expS, hP g hg]
    | succ m ih =>
      intro P hP
      have h1 := PowerSeries.coeff_derivative (evS (expS g y) P) m
      rw [deriv_evS_expS, ih _ (rder_van hH hy hP)] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (Nat.cast_add_one_ne_zero m)
  ext m
  simpa using key m P hP

theorem exists_of_expS [CharZero K] {H : Set (Mat ι K)} (hH : MGrp H) {g y : Mat ι K}
    (hg : g ∈ H) (hy : y ∈ lie H) {P : MP ι K} (hP : evS (expS g y) P ≠ 0) :
    ∃ x ∈ H, ev x P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (evS_expS_eq_zero hH hg hy h)

/-- The series `F (n+1)`. -/
def shift (F : PowerSeries K) : PowerSeries K := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) F

theorem X_mul_shift {F : PowerSeries K} (h : PowerSeries.coeff 0 F = 0) :
    PowerSeries.X * shift F = F := by
  ext n
  cases n with
  | zero => simp [h]
  | succ n => simp [shift]

@[simp] theorem const_shift (F : PowerSeries K) :
    PowerSeries.constantCoeff (shift F) = PowerSeries.coeff 1 F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [shift]

theorem const_eval₂ {σ : Type} (G : σ → PowerSeries K) (Q : MvPolynomial σ K) :
    PowerSeries.constantCoeff (eval₂Hom PowerSeries.C G Q) =
      eval (fun i => PowerSeries.constantCoeff (G i)) Q := by
  have : PowerSeries.constantCoeff.comp (eval₂Hom PowerSeries.C G) =
      eval (fun i => PowerSeries.constantCoeff (G i)) :=
    MvPolynomial.ringHom_ext (fun a => by simp) fun i => by simp
  exact RingHom.congr_fun this Q

/-- The lowest coefficient of a polynomial evaluated at series without constant term. -/
theorem coeff_scaled {σ : Type} (G : σ → PowerSeries K) (Q : MvPolynomial σ K) (m : ℕ)
    (hm : ∀ e ∈ Q.support, m ≤ e.degree) :
    PowerSeries.coeff m (eval₂Hom PowerSeries.C (fun i => PowerSeries.X * G i) Q) =
      eval (fun i => PowerSeries.constantCoeff (G i)) (homogeneousComponent m Q) := by
  classical
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter, coe_eval₂Hom, eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 : (PowerSeries.C (Q.coeff e) * ∏ i ∈ e.support, (PowerSeries.X * G i) ^ e i :
      PowerSeries K) = PowerSeries.X ^ e.degree *
        (PowerSeries.C (Q.coeff e) * ∏ i ∈ e.support, G i ^ e i) := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    ring
  rw [h1, PowerSeries.coeff_X_pow_mul']
  have := hm e he
  split_ifs with h2 h3 h3
  · rw [h3, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_monomial]
    simp [Finsupp.prod]
  · omega
  · omega
  · rfl

/-- A polynomial scaling homogeneously. -/
theorem scaled_ne_zero {σ : Type} (G : σ → PowerSeries K) (Q : MvPolynomial σ K) (m : ℕ)
    (hQ : ∀ (A : Type) [CommRing A] (c : A) (x : σ → A) (f : K →+* A),
      eval₂Hom f (fun i => c * x i) Q = c ^ m * eval₂Hom f x Q)
    (h : eval (fun i => PowerSeries.constantCoeff (G i)) Q ≠ 0) :
    eval₂Hom PowerSeries.C (fun i => PowerSeries.X * G i) Q ≠ 0 := by
  rw [hQ, ← const_eval₂] at *
  intro h0
  have := congrArg (PowerSeries.coeff (0 + m)) h0
  rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_zero] at this
  exact h this

/-- Lower bound: a group has dimension at least that of any subspace of its Lie algebra. -/
theorem not_mdim_of_lie [CharZero K] {H : Set (Mat ι K)} (hH : MGrp H)
    (W : Submodule K (Mat ι K)) (hW : W ≤ lie H) {d : ℕ} (hd : d ≤ finrank K W) : ¬ MDim H d := by
  classical
  intro hdim
  let b := Module.finBasis K W
  let y : Fin d → W := fun k => b (Fin.castLE hd k)
  obtain ⟨R, hR⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  let L : Fin d → Mat ι K →ₗ[K] K := fun k => b.coord (Fin.castLE hd k) ∘ₗ R
  have hL : ∀ k l, L k (y l) = if k = l then 1 else 0 := fun k l => by
    have : R (y l) = y l := LinearMap.congr_fun hR (y l)
    simp only [L, LinearMap.comp_apply, this, y, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, Fin.castLE_inj]
    simp [eq_comm]
  let f : Fin d → MP ι K := fun k => linP (L k) - C (L k 1)
  obtain ⟨Q, hQ, HQ⟩ := hdim f
  have hQv : MVan H (aeval f Q) := fun x hx => (Geo'.ev_aeval (co x) f Q).trans (HQ (co x) hx)
  obtain ⟨e0, he0, hmin⟩ := Q.support.exists_min_image (fun e => e.degree)
    (Finset.nonempty_iff_ne_empty.2 (by simpa using hQ))
  have hne : homogeneousComponent e0.degree Q ≠ 0 := fun h => by
    have := congrArg (fun P => P.coeff e0) h
    simp only [coeff_homogeneousComponent, if_true] at this
    exact mem_support_iff.1 he0 (by simpa using this)
  obtain ⟨t, ht⟩ := Geo'.ex_ne hne
  let z : W := ∑ l, t l • y l
  have hz : ∀ k, L k z = t k := fun k => by simp [z, hL]
  let F : Fin d → PowerSeries K := fun k => evS (expS 1 z) (f k)
  have hF0 : ∀ k, PowerSeries.coeff 0 (F k) = 0 := fun k => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, const_evS, cf_zero_expS]; simp [f]
  have hF1 : ∀ k, PowerSeries.constantCoeff (shift (F k)) = t k := fun k => by
    simp [F, f, coeff_evS_linP, evS_C, hz]
  have h0 := evS_expS_eq_zero hH hH.one (hW z.2) hQv
  have hcomp : evS (expS 1 z) (aeval f Q) =
      eval₂Hom PowerSeries.C (fun k => PowerSeries.X * shift (F k)) Q := by
    simp only [X_mul_shift (hF0 _)]
    have : (evS (expS 1 z)).comp (aeval f).toRingHom = eval₂Hom PowerSeries.C F :=
      MvPolynomial.ringHom_ext (fun a => by simp [evS_C]) fun k => by simp [F]
    exact RingHom.congr_fun this Q
  rw [hcomp] at h0
  have := coeff_scaled (fun k => shift (F k)) Q e0.degree hmin
  rw [h0, map_zero] at this
  simp only [hF1] at this
  exact ht this.symm

end

end ProductTheory
