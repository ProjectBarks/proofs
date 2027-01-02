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

public import SuperApproximation.Nori.Count
public import SuperApproximation.Nori.Dim
public import SuperApproximation.Return.CoverLift
public import SuperApproximation.Nori.Exp

/-!
# First-order calculus for matrices

Derivatives of polynomial matrix expressions, products of exponentials over any algebra,
and the dimension of the image of such a product.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix
open ProductTheory (MP ev gen cst mdir dd linP ev_linP mdir_linP linM ev_linM mdir_linM tan mem_tan
  lie MVan dd_mul dd_sum)

noncomputable section

variable {D : ℕ} {K : Type} [Field K]

/-! ### Derivatives of polynomial matrices -/

/-- The directional derivative of a polynomial matrix. -/
def dm (g v : Mat D K) (M : Mat D (MP (Fin D) K)) : Mat D K := M.map (mdir g v)

theorem mdir_mul (g v : Mat D K) (P Q : MP (Fin D) K) :
    mdir g v (P * Q) = mdir g v P * ev g Q + ev g P * mdir g v Q := by
  unfold mdir ProductTheory.dir ev; rw [dd_mul]; ring

theorem mdir_add' (g v : Mat D K) (P Q : MP (Fin D) K) :
    mdir g v (P + Q) = mdir g v P + mdir g v Q := ProductTheory.dd_add _ _ _ _

theorem mdir_sum {κ : Type} (g v : Mat D K) (s : Finset κ) (f : κ → MP (Fin D) K) :
    mdir g v (∑ k ∈ s, f k) = ∑ k ∈ s, mdir g v (f k) := dd_sum _ _ _ _

theorem dm_mul (g v : Mat D K) (M N : Mat D (MP (Fin D) K)) :
    dm g v (M * N) = dm g v M * N.map (ev g) + M.map (ev g) * dm g v N := by
  ext i j
  simp only [dm, map_apply, Matrix.mul_apply, Matrix.add_apply, mdir_sum, mdir_mul, sum_add_distrib]

@[simp] theorem dm_gen (g v : Mat D K) : dm g v (gen (Fin D) K) = v := by
  ext i j; exact ProductTheory.dd_X _ _ _

@[simp] theorem dm_cst (g v a : Mat D K) : dm g v (cst a) = 0 := by
  ext i j; exact ProductTheory.mdir_C _ _ _

@[simp] theorem dm_linM (g v : Mat D K) (L : Mat D K →ₗ[K] Mat D K) : dm g v (linM L) = L v :=
  mdir_linM L g v

theorem dm_pow (v : Mat D K) {M : Mat D (MP (Fin D) K)} (h : M.map (ev 1) = 1) (n : ℕ) :
    dm 1 v (M ^ n) = (n : K) • dm 1 v M := by
  induction n with
  | zero =>
    have : (1 : Mat D (MP (Fin D) K)) = cst (1 : Mat D K) :=
      (map_one (MvPolynomial.C (σ := Fin D × Fin D) (R := K)).mapMatrix).symm
    rw [pow_zero, Nat.cast_zero, zero_smul, this, dm_cst]
  | succ n ih =>
    rw [pow_succ, dm_mul, ih, Matrix.map_pow, h, one_pow, mul_one, one_mul, Nat.cast_succ,
      add_smul, one_smul]

/-- A polynomial identity on `S` differentiates along tangent vectors. -/
theorem dm_eq {S : Set (Mat D K)} {g v : Mat D K} (hv : v ∈ tan S g)
    {M N : Mat D (MP (Fin D) K)} (h : ∀ x ∈ S, M.map (ev x) = N.map (ev x)) :
    dm g v M = dm g v N := by
  ext i j
  have := mem_tan.1 hv (M i j - N i j) fun x hx => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h x hx) i) j
  rwa [ProductTheory.mdir_sub, sub_eq_zero] at this

/-- Pulling back a polynomial matrix. -/
def subM (M N : Mat D (MP (Fin D) K)) : Mat D (MP (Fin D) K) :=
  M.map (MvPolynomial.aeval (ProductTheory.co N))

theorem ev_subM (M N : Mat D (MP (Fin D) K)) (g : Mat D K) :
    (subM M N).map (ev g) = M.map (ev (N.map (ev g))) := by
  ext i j; exact Shared.Dim.Geo'.ev_aeval (ProductTheory.co g) (ProductTheory.co N) (M i j)

theorem dm_subM (M N : Mat D (MP (Fin D) K)) (g v : Mat D K) :
    dm g v (subM M N) = dm (N.map (ev g)) (dm g v N) M := by
  ext i j
  change dd _ _ (MvPolynomial.aeval (ProductTheory.co N) (M i j)) = _
  rw [ProductTheory.dd_aeval]
  have e : (MvPolynomial.eval (ProductTheory.co g)).comp
      (MvPolynomial.aeval (ProductTheory.co N)).toRingHom =
      MvPolynomial.eval (ProductTheory.co (N.map (ev g))) :=
    RingHom.ext fun Q => Shared.Dim.Geo'.ev_aeval _ _ Q
  rw [e]; rfl

/-- If a linear form is constant on the image of `S` under a polynomial map, it kills the
derivative. -/
theorem lin_dm {S : Set (Mat D K)} {g v : Mat D K} (hv : v ∈ tan S g)
    (M : Mat D (MP (Fin D) K)) (L : Mat D K →ₗ[K] K) (c : K)
    (h : ∀ x ∈ S, L (M.map (ev x)) = c) : L (dm g v M) = 0 := by
  have := ProductTheory.tan_map (T := {y | L y = c}) M (fun x hx => ProductTheory.sub_mcl _ (h x hx)) hv
  exact ProductTheory.tan_lin this L c fun _ hx => hx

theorem lin_dm' {V : Type} [AddCommGroup V] [Module K V] {S : Set (Mat D K)} {g v : Mat D K}
    (hv : v ∈ tan S g) (M : Mat D (MP (Fin D) K)) (L : Mat D K →ₗ[K] V) (c : V)
    (h : ∀ x ∈ S, L (M.map (ev x)) = c) : L (dm g v M) = 0 :=
  (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ =>
    lin_dm hv M (φ ∘ₗ L) (φ c) fun x hx => by simp [h x hx]

/-! ### Exponentials over an arbitrary algebra -/

section Gen
variable {A B : Type} [CommRing A] [CommRing B]

/-- `ex (t y)` computed in an algebra. -/
def exG (ι : K →+* A) (y : Mat D K) (t : A) : Mat D A :=
  Matrix.of fun a b => ∑ i ∈ range D, ι ((i.factorial : K)⁻¹ * (y ^ i) a b) * t ^ i

theorem map_exG (ι : K →+* A) (φ : A →+* B) (y : Mat D K) (t : A) :
    (exG ι y t).map φ = exG (φ.comp ι) y (φ t) := by
  ext a b; simp [exG]

theorem exG_id (y : Mat D K) (t : K) : exG (RingHom.id K) y t = ex (t • y) := by
  ext a b
  simp only [exG, ex, smul_pow, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    RingHom.id_apply]
  exact sum_congr rfl fun i _ => by ring

end Gen

/-- The product of the exponentials `ex (t i • y i)`. -/
def exProd {R : Type} [Field R] {d : ℕ} (y : Fin d → Mat D R) (t : Fin d → R) : Mat D R :=
  (List.ofFn fun i => ex (t i • y i)).prod

def prG {A : Type} [CommRing A] {d : ℕ} (ι : K →+* A) (y : Fin d → Mat D K) (t : Fin d → A) :
    Mat D A := (List.ofFn fun i => exG ι (y i) (t i)).prod

theorem map_prG {A B : Type} [CommRing A] [CommRing B] {d : ℕ} (ι : K →+* A) (φ : A →+* B)
    (y : Fin d → Mat D K) (t : Fin d → A) :
    (prG ι y t).map φ = prG (φ.comp ι) y fun i => φ (t i) := by
  change φ.mapMatrix _ = _
  rw [prG, prG, map_list_prod, List.map_ofFn]
  congr 2; funext i; exact map_exG ι φ _ _

theorem prG_id {d : ℕ} (y : Fin d → Mat D K) (t : Fin d → K) :
    prG (RingHom.id K) y t = exProd y t := by simp only [prG, exProd, exG_id]

theorem exProd_mem {R : Type} [Field R] {d : ℕ} {y : Fin d → Mat D R} {t : Fin d → R}
    {H : Set (Mat D R)} (hH : ProductTheory.MGrp H) (h : ∀ i, ex (t i • y i) ∈ H) : exProd y t ∈ H := by
  unfold exProd
  have : ∀ a ∈ List.ofFn fun i => ex (t i • y i), a ∈ H := by
    intro a ha; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact h i
  generalize (List.ofFn fun i => ex (t i • y i)) = l at this
  induction l with
  | nil => exact hH.one
  | cons a l ih => exact hH.mul _ (this a (by simp)) _ (ih fun b hb => this b (by simp [hb]))

/-! ### Univariate curves -/

section Curve

/-- Evaluation of a univariate polynomial matrix. -/
def evC (t : K) : Mat D (Polynomial K) →+* Mat D K := (Polynomial.evalRingHom t).mapMatrix

/-- A coefficient of a univariate polynomial matrix. -/
def cfC (i : ℕ) (M : Mat D (Polynomial K)) : Mat D K := M.map (·.coeff i)

theorem cfC_one : cfC 1 (1 : Mat D (Polynomial K)) = 0 := by
  ext a b; simp only [cfC, map_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs <;> simp [Polynomial.coeff_one]

theorem cfC_zero (M : Mat D (Polynomial K)) : cfC 0 M = evC 0 M := by
  ext a b; simp [cfC, evC, Polynomial.coeff_zero_eq_eval_zero]

theorem cfC_mul (M N : Mat D (Polynomial K)) :
    cfC 1 (M * N) = cfC 1 M * evC 0 N + evC 0 M * cfC 1 N := by
  ext a b
  simp only [← cfC_zero, cfC, map_apply, Matrix.mul_apply, Matrix.add_apply, Polynomial.finsetSum_coeff,
    Polynomial.mul_coeff_one, sum_add_distrib, add_comm]

theorem cfC_exG (hD : 1 < D) (y : Mat D K) :
    cfC 1 (exG Polynomial.C y Polynomial.X) = y := by
  ext a b
  simp only [cfC, exG, map_apply, Matrix.of_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  simp [hD]

theorem evC_exG (y : Mat D K) (s : Polynomial K) (t : K) :
    evC t (exG Polynomial.C y s) = ex (s.eval t • y) := by
  rw [← exG_id]
  refine (map_exG _ (Polynomial.evalRingHom t) y s).trans ?_
  congr 1; ext; simp

/-- Evaluation of a polynomial along a curve. -/
def onC (M : Mat D (Polynomial K)) : MP (Fin D) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (ProductTheory.co M)

theorem eval_onC (M : Mat D (Polynomial K)) (t : K) (P : MP (Fin D) K) :
    (onC M P).eval t = ev (evC t M) P := by
  have : (Polynomial.evalRingHom t).comp (onC M) = ev (evC t M) :=
    MvPolynomial.ringHom_ext (fun a => by simp [onC]) fun ij => by
      simp [onC, ev, evC, ProductTheory.co]
  exact RingHom.congr_fun this P

theorem coeff_onC (M : Mat D (Polynomial K)) (P : MP (Fin D) K) :
    (onC M P).coeff 1 = mdir (evC 0 M) (cfC 1 M) P := by
  have h0 : ∀ P, (onC M P).coeff 0 = ev (evC 0 M) P := fun P => by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_onC]
  induction P using MvPolynomial.induction_on with
  | C a => simp [onC, Polynomial.coeff_C]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, mdir_add']
  | mul_X p n hp =>
    rw [map_mul, Polynomial.mul_coeff_one, hp, h0, h0, mdir_mul, add_comm]
    simp [onC, cfC, ProductTheory.co, mdir, ProductTheory.dir]

/-- The derivative of a curve through `S` at the integers is tangent to `S`. -/
theorem cfC_mem_tan [CharZero K] {S : Set (Mat D K)} (M : Mat D (Polynomial K))
    (h : ∀ t : ℕ, evC (t : K) M ∈ S) : cfC 1 M ∈ tan S (evC 0 M) := fun P hP => by
  have : onC M P = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    ((Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono (by
      rintro _ ⟨t, rfl⟩
      change (onC M P).eval _ = 0
      rw [eval_onC]; exact hP _ (h t)))
  rw [← coeff_onC, this, Polynomial.coeff_zero]

theorem mem_lie_of_ex [CharZero K] {S : Set (Mat D K)} {y : Mat D K} (hy : y ^ D = 0)
    (h : ∀ t : ℕ, ex y ^ t ∈ S) : y ∈ lie S := by
  rcases Nat.lt_or_ge 1 D with hD | hD
  · have := cfC_mem_tan (S := S) (exG Polynomial.C y Polynomial.X) fun t => by
      rw [evC_exG, Polynomial.eval_X, ex_nsmul hy]; exact h t
    rwa [cfC_exG hD, evC_exG, Polynomial.eval_X, zero_smul, ex_zero] at this
  · rw [← pow_one y, pow_eq_zero_of_le hD hy]; exact zero_mem _

end Curve

/-! ### The dimension of a product of exponentials -/

theorem exists_dual {V : Type} [AddCommGroup V] [Module K V] {d : ℕ} {y : Fin d → V}
    (hy : LinearIndependent K y) :
    ∃ l : Fin d → V →ₗ[K] K, ∀ i j, l i (y j) = if i = j then 1 else 0 := by
  let b := Module.Basis.span hy
  obtain ⟨R, hR⟩ := (Submodule.span K (Set.range y)).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨fun i => b.coord i ∘ₗ R, fun i j => ?_⟩
  have : R (y j) = b j := by
    have := LinearMap.congr_fun hR (b j)
    simpa [b] using this
  simp [this, Finsupp.single_apply, eq_comm]

theorem evC_prG {d : ℕ} (y : Fin d → Mat D K) (s : Fin d → Polynomial K) (t : K) :
    evC t (prG Polynomial.C y s) = exProd y fun i => (s i).eval t := by
  rw [← prG_id]
  refine (map_prG _ (Polynomial.evalRingHom t) y s).trans ?_
  congr 1; ext; simp

theorem exProd_zero [CharZero K] {d : ℕ} (y : Fin d → Mat D K) : exProd y 0 = 1 := by
  simp [exProd, ex_zero]

theorem cfC_prG [CharZero K] {d : ℕ} (hD : 1 < D) (y : Fin d → Mat D K) (j : Fin d) :
    cfC 1 (prG Polynomial.C y (Pi.single j Polynomial.X)) = y j := by
  have key : ∀ l : List (Fin d), evC 0 (l.map fun i => exG Polynomial.C (y i)
      ((Pi.single j Polynomial.X : Fin d → Polynomial K) i)).prod = 1 ∧
      cfC 1 (l.map fun i => exG Polynomial.C (y i)
      ((Pi.single j Polynomial.X : Fin d → Polynomial K) i)).prod =
        (l.map fun i => if i = j then y i else 0).sum := by
    intro l
    induction l with
    | nil =>
      refine ⟨by simp, ?_⟩
      exact cfC_one
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, map_mul, cfC_mul, ih.1,
        ih.2, evC_exG]
      by_cases e : i = j
      · subst e; simp [cfC_exG hD, ex_zero]
      · have : exG Polynomial.C (y i) (0 : Polynomial K) = 1 := by
          rw [← map_one (Polynomial.C (R := K)).mapMatrix]
          refine Matrix.ext fun a b => ?_
          simp only [exG, Matrix.of_apply]
          rw [sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp; omega)]
          simp
        simp [e, this, cfC_one, ex_zero]
  have := (key (List.finRange d)).2
  rw [prG, List.ofFn_eq_map, this, ← Fin.sum_univ_def]
  simp

/-- The image of a product of `d` independent one-parameter groups has dimension `d`. -/
theorem not_dimLt_exProd [CharZero K] {d : ℕ} {y : Fin d → Mat D K}
    (hy : LinearIndependent K y) (hn : ∀ i, y i ^ D = 0) :
    IsPoly (fun t => fl (exProd y t)) ∧
      ¬ Shared.Dim.DimLt (Set.range fun t => fl (exProd y t)) d := by
  let M := prG MvPolynomial.C y MvPolynomial.X
  have hM : Shared.Dim.pmap (fl M) = fun t => fl (exProd y t) := by
    funext t
    rw [← prG_id]
    have : M.map (MvPolynomial.eval t) = prG (RingHom.id K) y t := by
      rw [map_prG]; congr 1
      · ext; simp
      · funext i; simp
    rw [← this]; rfl
  refine ⟨⟨_, hM⟩, fun hdim => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (Set.range_nonempty _).ne_empty (Shared.Dim.Geo'.zero.1 hdim)
  have hD : 1 < D := by
    by_contra hD
    exact hy.ne_zero ⟨0, hd⟩ (by rw [← pow_one (y _)]; exact pow_eq_zero_of_le (not_lt.1 hD) (hn _))
  obtain ⟨l, hl⟩ := exists_dual hy
  let f : Fin d → MvPolynomial (Fin d) K := fun i => MvPolynomial.aeval (fl M) (linP (l i))
  refine not_dimLt_of_jac f 0 ?_ ?_
  · have : (Matrix.of fun i j => MvPolynomial.eval 0 (MvPolynomial.pderiv j (f i))) = 1 := by
      ext i j
      rw [Matrix.of_apply, pderiv_axis]
      have e : MvPolynomial.aeval (Pi.single j Polynomial.X : Fin d → Polynomial K) (f i) =
          onC (prG Polynomial.C y (Pi.single j Polynomial.X)) (linP (l i)) := by
        let φ : MvPolynomial (Fin d) K →+* Polynomial K :=
          (MvPolynomial.aeval (Pi.single j Polynomial.X : Fin d → Polynomial K)).toRingHom
        have h3 : φ.comp MvPolynomial.C = Polynomial.C := by ext; simp [φ]
        have h4 : (fun i => φ (MvPolynomial.X i)) =
            (Pi.single j Polynomial.X : Fin d → Polynomial K) := by funext i; simp [φ]
        have h2 : M.map φ = prG Polynomial.C y (Pi.single j Polynomial.X) := by
          rw [map_prG, h3, h4]
        have : φ.comp (MvPolynomial.aeval (R := K) (fl M)).toRingHom = onC (M.map φ) :=
          MvPolynomial.ringHom_ext (fun a => by simp [onC, φ]) fun ij => by
            simp [onC, fl, ProductTheory.co]
        rw [← h2]
        exact RingHom.congr_fun this _
      rw [e, coeff_onC, cfC_prG hD, mdir_linP, hl]; rfl
    rw [this]; simp
  · have := Shared.Dim.Geo'.image_dim (fun i => linP (l i)) hdim
    convert this using 1
    rw [← Set.range_comp, ← hM]
    congr 1; funext t i
    exact Shared.Dim.Geo'.ev_aeval _ _ _

end

end StrongApprox
