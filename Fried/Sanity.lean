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

public import Fried.Defs.Statements
public import Fried.Core.FriedCondition
public import Fried.Thurston.Preserve
public import Fried.Growth.Winding

/-! Sanity lemmas for the definitions used by the main statements. -/

@[expose] public section


set_option linter.all false

namespace Fried.Full.Sanity

/-! ### Witnesses for both branches of `mu` -/

section
open Fried.Core Polynomial IntermediateField

/-- A quadratic irrational `x > 1` with `x + y = s`, `x y = ±1` is conjugate to `y`. -/
theorem quad_conj {x y : ℝ} (hx : Irrational x) {s c : ℤ}
    (hs : x + y = s) (hc : x * y = c) : Fried.IsConj x y := by
  let p : ℤ[X] := X ^ 2 - C s * X + C c
  have hm : p.Monic := by unfold p; monicity!
  have hdeg : p.natDegree = 2 := by unfold p; compute_degree!
  have hroot : aeval x p = 0 := by
    simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, map_intCast, eq_intCast]
    rw [← hs, ← hc]; ring
  have hint : IsIntegral ℚ x := (show IsIntegral ℤ x from ⟨p, hm, hroot⟩).tower_top
  have hge : 2 ≤ (minpoly ℚ x).natDegree :=
    (minpoly.two_le_natDegree_iff hint).2 fun ⟨q, hq⟩ => hx ⟨q, hq⟩
  have hmq : (p.map (algebraMap ℤ ℚ)).Monic := hm.map _
  have heq : p.map (algebraMap ℤ ℚ) = minpoly ℚ x := by
    refine minpoly.unique_of_degree_le_degree_minpoly ℚ x hmq
      (by rwa [aeval_map_algebraMap]) ?_
    rw [degree_eq_natDegree hmq.ne_zero, degree_eq_natDegree (minpoly.ne_zero hint),
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hdeg]
    exact_mod_cast hge
  rw [isConj_ofReal_iff, ← heq, aeval_map_algebraMap]
  simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, map_intCast, eq_intCast]
  rw [← hs, ← hc]; ring

theorem quad_roots {x y : ℝ} {s c : ℤ} (hs : x + y = s) (hc : x * y = c) {z : ℂ}
    (hz : aeval z (X ^ 2 - C s * X + C c : ℤ[X]) = 0) : z = x ∨ z = y := by
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_intCast, eq_intCast] at hz
  have hs' : (x : ℂ) + y = s := by exact_mod_cast hs
  have hc' : (x : ℂ) * y = c := by exact_mod_cast hc
  have : (z - x) * (z - y) = 0 := by rw [← hs', ← hc'] at hz; linear_combination hz
  simpa [sub_eq_zero] using this

theorem quad_biPerron {x y : ℝ} (hx : 1 < x) {s c : ℤ} (hs : x + y = s) (hc : x * y = c)
    (hc1 : c = 1 ∨ c = -1) (hy : y = x⁻¹ ∨ y = -x⁻¹) : IsBiPerron x := by
  refine isBiPerron_of_aeval hx (p := X ^ 2 - C s * X + C c) (by monicity!) ?_ ?_ ?_
  · simpa using hc1
  · simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_intCast, eq_intCast]
    rw [← hs, ← hc]; ring
  · intro z hz hne
    rcases quad_roots hs hc hz with e | rfl
    · exact absurd e hne
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

open Real in
/-- The squaring branch of `mu`: the golden ratio is bi-Perron and conjugate to `-1/φ`
(Liechti–Pankau, Example 6). -/
theorem goldenRatio_witness : IsBiPerron goldenRatio ∧ Fried.IsConj goldenRatio ((-goldenRatio⁻¹ : ℝ) : ℂ) ∧
    mu goldenRatio = goldenRatio ^ 2 ∧ traceField (goldenRatio ^ 2) = ⊥ ∧
    traceField goldenRatio = ℚ⟮(√5 : ℝ)⟯ := by
  have hs : goldenRatio + goldenConj = (1 : ℤ) := by simpa using goldenRatio_add_goldenConj
  have hc : goldenRatio * goldenConj = (-1 : ℤ) := by simpa using goldenRatio_mul_goldenConj
  have hy : -goldenRatio⁻¹ = goldenConj := by rw [inv_goldenRatio, neg_neg]
  have hconj : Fried.IsConj goldenRatio ((-goldenRatio⁻¹ : ℝ) : ℂ) := by
    rw [hy]; exact quad_conj goldenRatio_irrational hs hc
  refine ⟨quad_biPerron one_lt_goldenRatio hs hc (Or.inr rfl) (Or.inr hy.symm), hconj,
    mu_of hconj, ?_, ?_⟩
  · have : goldenRatio ^ 2 + (goldenRatio ^ 2)⁻¹ = 3 := by
      rw [← inv_pow, inv_goldenRatio, neg_sq, goldenRatio_sq, goldenConj_sq]
      linarith [goldenRatio_add_goldenConj]
    rw [traceField, this, adjoin_simple_eq_bot_iff]
    exact ⟨3, by simp⟩
  · have : goldenRatio + goldenRatio⁻¹ = √5 := by
      rw [inv_goldenRatio, ← sub_eq_add_neg, goldenRatio_sub_goldenConj]
    rw [traceField, this]

open Real in
/-- The identity branch of `mu`: `3 + 2√2`, the root of Fried's `p_{0,1}(t) = 1 - 6t + t^2`
(Fried 1985, p. 544). -/
theorem fried_example_witness : IsBiPerron (3 + 2 * √2) ∧ mu (3 + 2 * √2) = 3 + 2 * √2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hs : (3 + 2 * √2) + (3 - 2 * √2) = (6 : ℤ) := by push_cast; ring
  have hc : (3 + 2 * √2) * (3 - 2 * √2) = (1 : ℤ) := by push_cast; linear_combination -4 * h2
  have hinv : (3 + 2 * √2)⁻¹ = 3 - 2 * √2 := inv_eq_of_mul_eq_one_right (by simpa using hc)
  have hb := quad_biPerron (by linarith) hs hc (Or.inl rfl) (Or.inl hinv.symm)
  refine ⟨hb, mu_of_not fun hn => ?_⟩
  have := isConj_aeval_eq_zero_int hn (p := X ^ 2 - C 6 * X + C 1) (by
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_intCast, eq_intCast]
    rw [← hs, ← hc]; ring)
  rw [hinv] at this
  rcases quad_roots hs hc this with e | e <;> have := Complex.ofReal_injective e <;>
    nlinarith

end

/-! ### `IsAffine` is not vacuous and determines the stretch factor -/

section
open Fried.Thurston Fried.Orientation Set Filter Topology

theorem exists_small {P : Plane → Prop} {p : Plane} (h : ∀ᶠ q in 𝓝 p, P q) (v : Plane) :
    ∃ t : ℝ, 0 < t ∧ P (p + t • v) := by
  have hc : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous fun t : ℝ => p + t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h1⟩

theorem affineNear_unique {g : Plane → Plane} {M N : Mat2} {p : Plane}
    (hM : AffineNear g M p) (hN : AffineNear g N p) : M = N := by
  obtain ⟨c, hc⟩ := hM
  obtain ⟨d, hd⟩ := hN
  have key : ∀ v, act M v = act N v := fun v => by
    obtain ⟨t, ht, h1, h2⟩ := exists_small (hc.and hd) v
    have e0 : act M p + c = act N p + d := hc.self_of_nhds.symm.trans hd.self_of_nhds
    have e1 : act M (p + t • v) + c = act N (p + t • v) + d := h1.symm.trans h2
    rw [act_add, act_add, act_smul, act_smul] at e1
    have : t • act M v = t • act N v := by
      have : act M p + c + t • act M v = act N p + d + t • act N v := by
        rw [add_right_comm, e1, add_right_comm]
      rw [e0] at this
      exact add_left_cancel this
    exact smul_right_injective _ ht.ne' this
  have a := key (1, 0); have b := key (0, 1)
  simp [act] at a b
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, b]

theorem stretch_ne {g : Plane → Plane} {p : Plane} {l m : ℝ} (hl : 1 < l) (hm : 1 < m) (h : AffPM g (stretch l) p)
    (h' : AffPM g (stretch m) p) : l = m := by
  have k : ∀ a b : ℝ, stretch a = stretch b → a = b := fun a b e => by
    simpa [stretch] using congrFun (congrFun e 0) 0
  have k' : ∀ a b : ℝ, 1 < a → 1 < b → stretch a ≠ -stretch b := fun a b ha hb e => by
    have := congrFun (congrFun e 0) 0
    simp [stretch] at this; linarith
  rcases h with h | h <;> rcases h' with h' | h'
  · exact k _ _ (affineNear_unique h h')
  · exact absurd (affineNear_unique h h') (k' _ _ hl hm)
  · exact absurd (affineNear_unique h' h) (k' _ _ hm hl)
  · exact k _ _ (neg_injective (affineNear_unique h h'))

theorem exists_outside (S : Surface) {E : Set S} (hE : E.Finite) : ∃ x, x ∉ E := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨e, hx⟩ := S.locallyEuclidean x
  have hinf : e.target.Infinite := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
    refine ((Ioo_infinite (show (0:ℝ) < ε from hε)).image
      (f := fun t => e x + ((t, 0) : Plane)) fun a _ b _ h => by simpa using h).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    apply hb
    simp [Metric.mem_ball, Prod.dist_eq, abs_of_pos ht.1, ht.2, hε]
  by_contra hc
  push Not at hc
  exact hinf ((hE.image e).subset fun q hq => ⟨e.symm q, hc _, e.right_inv hq⟩)

/-- For every flat structure and homeomorphism some point is regular and has regular image. -/
theorem exists_regular {S : Surface} (F : FlatStructure S) (f : S ≃ₜ S) :
    ∃ x, x ∉ F.sing ∧ f x ∉ F.sing := by
  obtain ⟨x, hx⟩ := exists_outside S (F.sing_finite.union (F.sing_finite.preimage f.injective.injOn))
  exact ⟨x, fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩

/-- `IsAffine` is never vacuous: some regular point with regular image carries the affine
condition. -/
theorem isAffine_nonvacuous {S : Surface} {F : FlatStructure S} {f : S ≃ₜ S} {M : Mat2}
    (h : F.IsAffine f M) : ∃ x, x ∉ F.sing ∧ f x ∉ F.sing ∧
      ∃ c ∈ F.atlas, ∃ c' ∈ F.atlas, x ∈ c.source ∧ f x ∈ c'.source ∧
        (AffineNear (fun p => c' (f (c.symm p))) M (c x) ∨
          AffineNear (fun p => c' (f (c.symm p))) (-M) (c x)) := by
  obtain ⟨x, h1, h2⟩ := exists_regular F f
  exact ⟨x, h1, h2, h x h1 h2⟩

/-- For a given flat structure and map the stretch factor is unique. (Uniqueness across
different flat structures is not proved here.) -/
theorem stretch_unique {S : Surface} {F : FlatStructure S} {f : S ≃ₜ S} {l m : ℝ}
    (hl : 1 < l) (hm : 1 < m) (h : F.IsAffine f (stretch l)) (h' : F.IsAffine f (stretch m)) :
    l = m := by
  obtain ⟨x, -, -, c, hc, c', hc', h1, h2, h⟩ := isAffine_nonvacuous h
  exact stretch_ne hl hm h (affine_all F h' hc hc' h1 h2)

/-- The identity is never pseudo-Anosov. -/
theorem not_pseudoAnosov_refl (S : Surface) (l : ℝ) : ¬ IsPseudoAnosov (Homeomorph.refl S) l := by
  rintro ⟨hl, F, hF⟩
  obtain ⟨x, hx, -⟩ := exists_regular F (Homeomorph.refl S)
  obtain ⟨c, hc, hxc⟩ := F.atlas_cover x hx
  have h := affine_all F hF hc hc hxc hxc
  have hid : AffineNear (fun p => c (Homeomorph.refl S (c.symm p))) 1 (c x) :=
    affNear_congr (affNear_id _) ((eventually_target c hxc).mono fun q hq => c.right_inv hq)
  have ne : stretch l ≠ 1 := fun e => by
    have := congrFun (congrFun e 0) 0; simp [stretch] at this; linarith
  have ne' : -stretch l ≠ 1 := fun e => by
    have := congrFun (congrFun e 0) 0; simp [stretch] at this; linarith
  rcases h with h | h
  · exact ne (affineNear_unique h hid)
  · exact ne' (affineNear_unique h hid)

end

/-! ### `GenusAtLeastTwo` excludes the torus -/

section
open Fried.Growth Set

/-- The winding number of a loop in `ℝ/ℤ` is unique. -/
theorem hasWinding_unique {γ : Loop UnitAddCircle} {n m : ℤ} (h : HasWinding γ n)
    (h' : HasWinding γ m) : n = m := by
  obtain ⟨ℓ, c1, c2, c3⟩ := h
  obtain ⟨ℓ', d1, d2, d3⟩ := h'
  have := Growth.int_const (f := fun t => ℓ t - ℓ' t) isPreconnected_univ (by fun_prop)
    (fun t _ => by simp [c2, d2]) (mem_univ 1) (mem_univ 0)
  exact_mod_cast (show (n : ℝ) = m by linarith)

theorem det_eq_zero_of_rank_two (W : Matrix (Fin 4) (Fin 4) ℤ) (a b m n : Fin 4 → ℤ)
    (hfac : ∀ i j, W i j = a i * m j + b i * n j) : W.det = 0 := by
  let P : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i => ![a i, b i, 0, 0]
  let Q : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![m, n, 0, 0]
  have e : W = P * Q := by
    ext i j
    rw [hfac, Matrix.mul_apply, Fin.sum_univ_four]
    simp [P, Q]
  rw [e, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero (A := P) 2 (fun i => rfl), zero_mul]

/-- The torus `(ℝ/ℤ)²`. -/
abbrev Torus := UnitAddCircle × UnitAddCircle

/-- `GenusAtLeastTwo` excludes the torus: no surface satisfying it is homeomorphic to the torus. -/
theorem not_torus_of_genusAtLeastTwo {S : Surface} (h : GenusAtLeastTwo S) (e : S ≃ₜ Torus) : False := by
  obtain ⟨φ, γ, W, hW, hdet⟩ := h
  let pr : C(ℝ × ℝ, Torus) := ⟨fun p => ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle)), by fun_prop⟩
  -- lift each class
  have cls : ∀ i, ∃ (L : ℝ × ℝ → ℝ) (a b : ℤ), Continuous L ∧
      (∀ p, (L p : UnitAddCircle) = φ i (e.symm (pr p))) ∧
      ∀ (m n : ℤ) (p : ℝ × ℝ), L (p.1 + m, p.2 + n) = L p + m * a + n * b := by
    intro i
    obtain ⟨L, hL, hLe⟩ := exists_lift_of ((φ i).comp (⟨e.symm, e.symm.continuous⟩ : C(Torus, S)) |>.comp pr) 0
    have hLe : ∀ p, (L p : UnitAddCircle) = φ i (e.symm (pr p)) := hLe
    have shift : ∀ v : ℝ × ℝ, (∀ p, pr (p + v) = pr p) → ∃ a : ℤ, ∀ p, L (p + v) = L p + a := by
      intro v hv
      obtain ⟨a, ha⟩ := coe_eq_coe.1 (show (L (0 + v) : UnitAddCircle) = L 0 by rw [hLe, hLe, hv])
      refine ⟨a, fun p => ?_⟩
      have := int_const (f := fun p => L (p + v) - L p) isPreconnected_univ (by fun_prop)
        (fun p _ => by rw [AddCircle.coe_sub, hLe, hLe, hv, sub_self]) (mem_univ p) (mem_univ 0)
      linarith
    obtain ⟨a, ha⟩ := shift (1, 0) fun p => by simp [pr]
    obtain ⟨b, hb⟩ := shift (0, 1) fun p => by simp [pr]
    have iter : ∀ (v : ℝ × ℝ) (a : ℤ), (∀ p, L (p + v) = L p + a) →
        ∀ (m : ℤ) p, L (p + (m : ℝ) • v) = L p + m * a := by
      intro v a ha m
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih =>
        intro p
        push_cast at ih ⊢
        rw [add_smul, one_smul, ← add_assoc, ha, ih]; ring
      | pred k ih =>
        intro p
        have := ha (p + ((-(k : ℤ) - 1 : ℤ) : ℝ) • v)
        rw [add_assoc, show ((-(k : ℤ) - 1 : ℤ) : ℝ) • v + v = ((-(k : ℤ) : ℤ) : ℝ) • v by
          push_cast; rw [sub_smul, one_smul, sub_add_cancel], ih] at this
        push_cast at this ⊢
        linarith
    refine ⟨L, a, b, hL, hLe, fun m n p => ?_⟩
    have := iter _ b hb n (p + (m : ℝ) • ((1, 0) : ℝ × ℝ))
    rw [iter _ a ha m p] at this
    rw [← this]; congr 1; ext <;> simp
  choose L a b hL hLe hLs using cls
  -- lift each loop
  have lp : ∀ j, ∃ (u v : ℝ → ℝ) (m n : ℤ), Continuous u ∧ Continuous v ∧
      (∀ t : ℝ, pr (u t, v t) = e (γ j t)) ∧ u 1 = u 0 + m ∧ v 1 = v 0 + n := by
    intro j
    let δ : Loop Torus := (⟨e, e.continuous⟩ : C(S, Torus)).comp (γ j)
    obtain ⟨u, m, hu⟩ := exists_isLift ((⟨Prod.fst, continuous_fst⟩ : C(Torus, UnitAddCircle)).comp δ)
    obtain ⟨v, n, hv⟩ := exists_isLift ((⟨Prod.snd, continuous_snd⟩ : C(Torus, UnitAddCircle)).comp δ)
    exact ⟨u, v, m, n, hu.cont, hv.cont, fun t => Prod.ext (hu.coe t) (hv.coe t),
      by simpa using hu.add 0, by simpa using hv.add 0⟩
  choose u v m n hu hv huv hm hn using lp
  refine hdet (det_eq_zero_of_rank_two W a b m n fun i j => ?_)
  refine hasWinding_unique (hW i j) ?_
  have := hL i; have := hu j; have := hv j
  refine ⟨fun t => L i (u j t, v j t), by fun_prop, fun t => ?_, ?_⟩
  · simp [hLe, huv]
  · simp only [hm, hn]
    have := hLs i (m j) (n j) (u j 0, v j 0)
    simp only at this
    rw [this]; simp; ring

end

end Fried.Full.Sanity
