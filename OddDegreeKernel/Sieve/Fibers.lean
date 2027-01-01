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

public import OddDegreeKernel.Prelude

/-!
Let `f j ∈ ℤ[x_v]` be weighted homogeneous of positive weight `o j` for weights `w v`, and suppose
that the origin is their only common zero in `ℂ`. Then there are `C` and `q₀` such that over every
field of characteristic `0` or `> q₀` each fiber of `x ↦ (f j (x))_j` has at most `C` points.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv.Fibers

open MvPolynomial Finset

variable {σ : Type} [Fintype σ]

/-- Evaluation at the scaled point `(x v t^(w v))_v`. -/
noncomputable def sc {R : Type} [CommRing R] (w : σ → ℕ) (x : σ → R) :
    MvPolynomial σ ℤ →+* Polynomial R :=
  eval₂Hom (Int.castRingHom _) fun v => Polynomial.monomial (w v) (x v)

/-- Evaluation at `x`. -/
noncomputable def ev {R : Type} [CommRing R] (x : σ → R) : MvPolynomial σ ℤ →+* R :=
  eval₂Hom (Int.castRingHom _) x

/-- The weight of a monomial. -/
def wt (w : σ → ℕ) (m : σ → ℕ) : ℕ := ∑ v, m v * w v

/-- The value of a monomial. -/
def mono {R : Type} [CommRing R] (m : σ → ℕ) (x : σ → R) : R := ∏ v, x v ^ m v

theorem wt_add (w m m' : σ → ℕ) : wt w (m + m') = wt w m + wt w m' := by
  simp [wt, add_mul, sum_add_distrib]

theorem mono_add {R : Type} [CommRing R] (m m' : σ → ℕ) (x : σ → R) :
    mono (m + m') x = mono m x * mono m' x := by
  simp [mono, pow_add, prod_mul_distrib]

theorem sc_monomial {R : Type} [CommRing R] (w : σ → ℕ) (x : σ → R) (m : σ →₀ ℕ) (a : ℤ) :
    sc w x (monomial m a) = Polynomial.monomial (wt w m) (a * mono m x) := by
  rw [sc, eval₂Hom_monomial, Finsupp.prod_pow]
  simp only [Polynomial.monomial_pow]
  have : ∀ s : Finset σ, ∏ v ∈ s, Polynomial.monomial (w v * m v) (x v ^ m v) =
      Polynomial.monomial (∑ v ∈ s, m v * w v) (∏ v ∈ s, x v ^ m v) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons v s _ ih => rw [prod_cons, sum_cons, prod_cons, ih, Polynomial.monomial_mul_monomial,
        mul_comm (w v)]
  rw [this, ← Polynomial.C_mul_monomial, eq_intCast, Polynomial.C_eq_intCast]
  rfl

theorem ev_monomial {R : Type} [CommRing R] (x : σ → R) (m : σ →₀ ℕ) (a : ℤ) :
    ev x (monomial m a) = a * mono m x := by
  rw [ev, eval₂Hom_monomial, Finsupp.prod_pow]; rfl

/-- `f` is weighted homogeneous of weight `i`. -/
def Hom (w : σ → ℕ) (f : MvPolynomial σ ℤ) (i : ℕ) : Prop :=
  sc w X f = Polynomial.monomial i f

theorem Hom.sc_eq {w : σ → ℕ} {f : MvPolynomial σ ℤ} {i : ℕ} (h : Hom w f i)
    {R : Type} [CommRing R] (x : σ → R) : sc w x f = Polynomial.monomial i (ev x f) := by
  have : sc w x = (Polynomial.mapRingHom (ev x)).comp (sc w X) := by
    ext v <;> simp [sc, ev]
  rw [this, RingHom.comp_apply, h]; simp

theorem hom_X (w : σ → ℕ) (v : σ) : Hom w (X v) (w v) := by simp [Hom, sc]

theorem hom_one (w : σ → ℕ) : Hom w 1 0 := by simp [Hom]

theorem hom_zero (w : σ → ℕ) (i : ℕ) : Hom w 0 i := by simp [Hom]

theorem Hom.add {w : σ → ℕ} {f g : MvPolynomial σ ℤ} {i : ℕ} (hf : Hom w f i) (hg : Hom w g i) :
    Hom w (f + g) i := by
  unfold Hom at *; rw [map_add, map_add, hf, hg]

theorem Hom.mul {w : σ → ℕ} {f g : MvPolynomial σ ℤ} {i j : ℕ} (hf : Hom w f i)
    (hg : Hom w g j) : Hom w (f * g) (i + j) := by
  unfold Hom at *; rw [map_mul, hf, hg, Polynomial.monomial_mul_monomial]

theorem hom_sum {w : σ → ℕ} {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} {i : ℕ}
    (h : ∀ j ∈ s, Hom w (f j) i) : Hom w (∑ j ∈ s, f j) i := by
  unfold Hom at *; rw [map_sum, map_sum]; exact sum_congr rfl h

attribute [local instance] algebraMvPolynomial in
/-- Nullstellensatz with denominators cleared. -/
theorem exists_mul_pow_eq_sum {ι : Type} [Fintype ι] (f : ι → MvPolynomial σ ℤ)
    (h0 : ∀ x : σ → ℂ, (∀ j, ev x (f j) = 0) → x = 0) (v : σ) :
    ∃ (D : ℤ) (N : ℕ) (g : ι → MvPolynomial σ ℤ), D ≠ 0 ∧ C D * X v ^ N = ∑ j, g j * f j := by
  let I : Ideal (MvPolynomial σ ℤ) := Ideal.span (Set.range f)
  let φ : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := map (algebraMap ℤ ℚ)
  have hrad : φ (X v) ∈ (I.map φ).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro x hx
    have : x = 0 := h0 x fun j => by
      have := hx _ (Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨j, rfl⟩))
      have hc : (aeval x : MvPolynomial σ ℚ →ₐ[ℚ] ℂ).toRingHom.comp φ = ev x := by
        ext u <;> simp [φ, ev]
      rw [← hc]; exact this
    simp [this, φ]
  obtain ⟨N, hN⟩ := hrad
  rw [← map_pow] at hN
  obtain ⟨_, ⟨D, hD, rfl⟩, hmem⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      ((nonZeroDivisors ℤ).map (C (σ := σ))) (MvPolynomial σ ℚ) I _).1 hN
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  exact ⟨D, N, g, nonZeroDivisors.ne_zero hD, hg.symm⟩

section Bound

variable {k : Type} [Field k]

/-- Every function on a finite set of points is polynomial. -/
theorem exists_eval_eq (S : Finset (σ → k)) (F : S → k) :
    ∃ p : MvPolynomial σ k, ∀ x : S, eval x.1 p = F x := by
  classical
  have hsep : ∀ x y : S, ∃ p : MvPolynomial σ k, eval x.1 p = 1 ∧ (y ≠ x → eval y.1 p = 0) := by
    intro x y
    by_cases hxy : y = x
    · exact ⟨1, by simp, fun h => absurd hxy h⟩
    obtain ⟨v, hv⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 (Ne.symm hxy))
    refine ⟨C (x.1 v - y.1 v)⁻¹ * (X v - C (y.1 v)), ?_, fun _ => by simp⟩
    simp [inv_mul_cancel₀ (sub_ne_zero.2 hv)]
  choose p hp1 hp0 using hsep
  refine ⟨∑ x : S, C (F x) * ∏ y : S, p x y, fun z => ?_⟩
  rw [map_sum, sum_eq_single z]
  · simp [hp1]
  · intro x _ hx
    rw [map_mul, map_prod, prod_eq_zero (mem_univ z) (hp0 x z (Ne.symm hx)), mul_zero]
  · simp

/-- The monomials with exponents below `N`. -/
noncomputable def box (N : σ → ℕ) : Finset (σ → ℕ) := by
  classical exact Fintype.piFinset fun v => range (N v)

theorem mem_box {N m : σ → ℕ} : m ∈ box N ↔ ∀ v, m v < N v := by
  classical
  simp [box, Fintype.mem_piFinset]

/-- If each variable satisfies a relation `D v x_v^(N v) = ∑ g v j f j`, fibers of `f` have at
most `∏ N v` points wherever the `D v` are invertible. -/
theorem card_le_of_relations {ι : Type} [Fintype ι] {w : σ → ℕ} {f : ι → MvPolynomial σ ℤ}
    {o : ι → ℕ} (hf : ∀ j, Hom w (f j) (o j)) (ho : ∀ j, 0 < o j)
    {D : σ → ℤ} {N : σ → ℕ} {g : σ → ι → MvPolynomial σ ℤ}
    (hrel : ∀ v, C (D v) * X v ^ N v = ∑ j, g v j * f j) (hD : ∀ v, (D v : k) ≠ 0)
    (S : Finset (σ → k)) (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ j, ev x (f j) = ev y (f j)) :
    S.card ≤ (box N).card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  let M : (σ → ℕ) → S → k := fun m x => mono m x.1
  let V : Submodule k (S → k) := Submodule.span k (Set.range fun m : box N => M m)
  -- coefficients of scaled evaluations, shifted by a monomial
  have hshift : ∀ (m : σ → ℕ) (l : ℕ), (∀ m', wt w m' = l → M (m + m') ∈ V) →
      ∀ p : MvPolynomial σ ℤ, (fun x : S => M m x * (sc w x.1 p).coeff l) ∈ V := by
    intro m l hl p
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      convert V.add_mem hp hq using 1
      ext x; simp [mul_add]
    | monomial u a =>
      by_cases hu : wt w u = l
      · convert V.smul_mem (a : k) (hl u hu) using 1
        ext x; simp [sc_monomial, hu, M, mono_add]; ring
      · convert V.zero_mem using 1
        ext x; simp [sc_monomial, Polynomial.coeff_monomial, hu]
  have hall : ∀ n, ∀ m : σ → ℕ, wt w m = n → M m ∈ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro m hm
    by_cases hb : m ∈ box N
    · exact Submodule.subset_span ⟨⟨m, hb⟩, rfl⟩
    rw [mem_box] at hb
    push Not at hb
    obtain ⟨v, hv⟩ := hb
    let m' : σ → ℕ := m - Pi.single v (N v)
    have hm' : m = m' + Pi.single v (N v) := by
      ext u
      by_cases hu : u = v
      · subst hu; simp [m', hv]
      · simp [m', hu]
    have hwt : wt w (Pi.single v (N v)) = N v * w v := by
      simp [wt, Pi.single_apply]
    have hmono : ∀ x : σ → k, mono (Pi.single v (N v)) x = x v ^ N v := by
      intro x; simp [mono, Pi.single_apply]
    rw [hm', wt_add, hwt] at hm
    let T : ι → S → k := fun j =>
      if o j ≤ N v * w v then fun x : S => M m' x * (sc w x.1 (g v j)).coeff (N v * w v - o j)
      else 0
    have hT : ∀ j, T j ∈ V := by
      intro j
      simp only [T]
      split_ifs with hle
      · have := ho j
        exact hshift m' _ (fun m'' h'' => ih _ (by rw [wt_add]; omega) _ rfl) _
      · exact V.zero_mem
    have key : M m = (D v : k)⁻¹ • ∑ j, ev x0 (f j) • T j := by
      ext x
      have h := congrArg (fun p => (sc w x.1 p).coeff (N v * w v)) (hrel v)
      have hC : sc w x.1 (C (D v)) = Polynomial.C (D v : k) := by simp [sc]
      simp only [map_mul, map_pow, map_sum, hC, (hom_X w v).sc_eq, Polynomial.monomial_pow,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_comm (w v) (N v),
        Polynomial.coeff_monomial_same] at h
      have hev : ev x.1 (X v) = x.1 v := by simp [ev]
      rw [hev] at h
      rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (hD v), Finset.sum_apply]
      have : M m x = M m' x * x.1 v ^ N v := by simp only [M]; rw [hm', mono_add, hmono]
      rw [this, mul_left_comm, h, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [(hf j).sc_eq, ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc,
        Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, hS x x.2 x0 hx0 j]
      simp only [T]
      split_ifs <;> simp; ring
    rw [key]
    exact V.smul_mem _ (V.sum_mem fun j _ => V.smul_mem _ (hT j))
  have htop : V = ⊤ := by
    refine eq_top_iff.2 fun F _ => ?_
    obtain ⟨p, hp⟩ := exists_eval_eq S F
    rw [show F = fun x : S => eval x.1 p from (funext hp).symm]
    clear hp
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      convert V.add_mem hp hq using 1
      ext x; simp
    | monomial u a =>
      convert V.smul_mem a (hall _ u rfl) using 1
      ext x; simp [M, mono, eval_monomial, Finsupp.prod_pow]
  have := finrank_range_le_card (R := k) fun m : box N => M m
  change Module.finrank k V ≤ _ at this
  rwa [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Fintype.card_coe] at this

end Bound

/-- **Uniform fiber bound.** -/
theorem exists_card_fiber_le {ι : Type} [Fintype ι] {w : σ → ℕ} {f : ι → MvPolynomial σ ℤ}
    {o : ι → ℕ} (hf : ∀ j, Hom w (f j) (o j)) (ho : ∀ j, 0 < o j)
    (h0 : ∀ x : σ → ℂ, (∀ j, ev x (f j) = 0) → x = 0) :
    ∃ C q₀ : ℕ, ∀ (k : Type) [Field k], (ringChar k = 0 ∨ q₀ < ringChar k) →
      ∀ S : Finset (σ → k), (∀ x ∈ S, ∀ y ∈ S, ∀ j, ev x (f j) = ev y (f j)) → S.card ≤ C := by
  choose D N g hD hrel using exists_mul_pow_eq_sum f h0
  refine ⟨(box N).card, ∑ v, (D v).natAbs, fun k _ hk S hS =>
    card_le_of_relations hf ho hrel (fun v hv => ?_) S hS⟩
  have hdvd : ringChar k ∣ (D v).natAbs :=
    (ringChar.spec k _).1 (by
      rcases Int.natAbs_eq (D v) with h | h <;> rw [h] at hv <;> simpa using hv)
  have hpos : 0 < (D v).natAbs := Int.natAbs_pos.2 (hD v)
  have hle : (D v).natAbs ≤ ∑ v, (D v).natAbs :=
    single_le_sum (f := fun v => (D v).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ v)
  have := Nat.le_of_dvd hpos hdvd
  rcases hk with hk | hk
  · rw [hk, zero_dvd_iff] at hdvd; omega
  · omega

end CountPart.Sv.Fibers
