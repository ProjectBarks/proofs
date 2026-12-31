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

public import Mathlib
public import Fried.Defs
public import Fried.Final.Powers
public import Fried.Fields.SAFFlat

/-!
# Sanity checks

Checks that the definitions of `Challenge.lean` mean what the sources mean. Nothing in the proof
depends on this module.
-/

set_option linter.all false

@[expose] public section

namespace Fried.Sanity

open Polynomial IntermediateField Matrix Set Filter Topology

/-! ### Helpers -/

lemma monic_add {k : ℕ} {q : ℤ[X]} (hq : q.degree < k) :
    (X ^ k + q).Monic ∧ (X ^ k + q).natDegree = k := by
  have hd : q.degree < (X ^ k : ℤ[X]).degree := by rwa [degree_X_pow]
  exact ⟨(monic_X_pow k).add_of_left hd, by rw [natDegree_add_eq_left_of_degree_lt hd,
    natDegree_X_pow]⟩

lemma minpoly_small {k : ℕ} {p : ℤ[X]} (hm : p.Monic ∧ p.natDegree = k) (h2 : 2 ≤ k) (h3 : k ≤ 3)
    (hint : ∀ m : ℤ, p.eval m ≠ 0) {x : ℝ} (hx : aeval x p = 0) :
    minpoly ℚ x = p.map (algebraMap ℤ ℚ) := by
  have hirr : Irreducible p := by
    rw [hm.1.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    exact Multiset.eq_zero_of_forall_notMem fun m hm' => hint m ((mem_roots hm.1.ne_zero).1 hm')
  refine (minpoly.eq_of_irreducible_of_monic
    ((hm.1.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr) ?_ (hm.1.map _)).symm
  rwa [aeval_map_algebraMap]

lemma conj_iff {x : ℝ} {p : ℤ[X]} (h : minpoly ℚ x = p.map (algebraMap ℤ ℚ)) (z : ℂ) :
    Fried.IsConj x z ↔ aeval z p = 0 := by rw [Fried.IsConj, h, aeval_map_algebraMap]

lemma degree_of {k : ℕ} {x : ℝ} {p : ℤ[X]} (hm : p.Monic ∧ p.natDegree = k)
    (h : minpoly ℚ x = p.map (algebraMap ℤ ℚ)) : Fried.degree x = k := by
  rw [Fried.degree, h, hm.1.natDegree_map, hm.2]

lemma integ {x : ℝ} {p : ℤ[X]} (hm : p.Monic) (hx : aeval x p = 0) : IsIntegral ℤ x := ⟨p, hm, hx⟩

lemma normR {x : ℝ} (h : 0 ≤ x) : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg h]
lemma normNR {x : ℝ} (h : 0 ≤ x) : ‖((-x : ℝ) : ℂ)‖ = x := by rw [Complex.ofReal_neg, norm_neg, normR h]

lemma no_int_root {p : ℤ[X]} (f : ∀ {R : Type}, [CommRing R] → R → R)
    (e : ∀ {R : Type} [CommRing R] (y : R), aeval y p = f y) (hg : ∀ t : ZMod 2, f t ≠ 0) (m : ℤ) :
    p.eval m ≠ 0 := fun h => hg m (by
  rw [← e, show (m : ZMod 2) = algebraMap ℤ (ZMod 2) m from rfl, aeval_algebraMap_apply,
    coe_aeval_eq_eval, h, map_zero])

lemma sqrt_bounds {a l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (h1 : l ^ 2 < a) (h2 : a < u ^ 2) :
    l < √a ∧ √a < u := ⟨(Real.lt_sqrt hl).2 h1, (Real.sqrt_lt' (by nlinarith)).2 h2⟩

/-! ### Bi-Perron numbers -/

/-- No rational number is bi-Perron, so the degree is always at least 2. -/
theorem not_biPerron_rat (q : ℚ) : ¬ IsBiPerron (q : ℝ) := by
  rintro ⟨hl, hi, hii, -⟩
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hl
  have h1 : IsIntegral ℤ q := (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ)).1 hi
  have h2 : IsIntegral ℤ q⁻¹ := (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ)).1
    (by push_cast; exact hii)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  have e1 : (n : ℚ) = q := by simpa using hn
  have e2 : (m : ℚ) = q⁻¹ := by simpa using hm
  have hnm : (n : ℚ) * m = 1 := by rw [e1, e2]; exact mul_inv_cancel₀ (by linarith)
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  have hn1 : (1 : ℤ) < n := by rw [← e1] at hq1; exact_mod_cast hq1
  have := Int.eq_one_of_mul_eq_one_right (by omega) hnm'
  omega

theorem two_le_degree {lam : ℝ} (h : IsBiPerron lam) : 2 ≤ Fried.degree lam := by
  have hq : IsIntegral ℚ lam := h.2.1.tower_top
  have hpos := minpoly.natDegree_pos hq
  unfold Fried.degree
  by_contra hlt
  obtain ⟨q, rfl⟩ := minpoly.natDegree_eq_one_iff.1 (show (minpoly ℚ lam).natDegree = 1 by omega)
  exact not_biPerron_rat q h

/-- For a bi-Perron number, `IsConj` means having the same minimal polynomial. -/
theorem isConj_iff_minpoly {x : ℝ} (h : IsBiPerron x) (z : ℂ) :
    Fried.IsConj x z ↔ minpoly ℚ x = minpoly ℚ z :=
  (minpoly.eq_iff_aeval_minpoly_eq_zero h.2.1.tower_top).symm

/-- The hypothesis of Corollary B excludes exactly the numbers with both a conjugate on the
unit circle and a conjugate outside `ℝ ∪ S¹`. -/
theorem corollaryB_hyp (lam : ℝ) :
    (OffCircle lam ∨ RealOrCircle lam) ↔
      ¬ ((∃ z, Fried.IsConj lam z ∧ ‖z‖ = 1) ∧ ∃ w, Fried.IsConj lam w ∧ w.im ≠ 0 ∧ ‖w‖ ≠ 1) := by
  unfold OffCircle RealOrCircle
  constructor
  · rintro (h | h) ⟨⟨z, hz, h1⟩, w, hw, h2, h3⟩
    · exact h z hz h1
    · exact (h w hw).elim h2 h3
  · intro h
    by_cases hc : ∃ z, Fried.IsConj lam z ∧ ‖z‖ = 1
    · refine Or.inr fun w hw => ?_
      by_contra hn
      push Not at hn
      exact h ⟨hc, w, hw, hn⟩
    · exact Or.inl fun z hz h1 => hc ⟨z, hz, h1⟩

/-! ### The golden ratio (Liechti–Pankau, arXiv:2009.03647, Example 6) -/

noncomputable def pG : ℤ[X] := X ^ 2 + (-X - 1)
lemma pG_m : pG.Monic ∧ pG.natDegree = 2 := monic_add (by compute_degree!)
lemma pG_ev {R : Type} [CommRing R] (y : R) : aeval y pG = y ^ 2 - y - 1 := by simp [pG]; ring

noncomputable def φ : ℝ := (1 + √5) / 2
lemma s5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma s5b : 2.2 < √5 ∧ √5 < 2.3 := sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma φ_root : φ ^ 2 - φ - 1 = 0 := by unfold φ; linear_combination s5 / 4
lemma φ_gt : 1.6 < φ := by unfold φ; linarith [s5b.1]
lemma φ_inv : φ⁻¹ = φ - 1 := inv_eq_of_mul_eq_one_right (by linear_combination φ_root)
lemma pG_int (m : ℤ) : pG.eval m ≠ 0 := no_int_root (fun y => y ^ 2 - y - 1) pG_ev (by decide) m
lemma φ_min : minpoly ℚ φ = pG.map (algebraMap ℤ ℚ) :=
  minpoly_small pG_m le_rfl (by norm_num) pG_int (by rw [pG_ev, φ_root])

lemma φ_conj (z : ℂ) : Fried.IsConj φ z ↔ z = φ ∨ z = ((-φ⁻¹ : ℝ) : ℂ) := by
  rw [conj_iff φ_min, pG_ev, φ_inv]
  have : (φ : ℂ) ^ 2 - φ - 1 = 0 := by exact_mod_cast φ_root
  push_cast
  constructor
  · intro h
    have : (z - φ) * (z - -(φ - 1)) = 0 := by linear_combination h - this
    simpa [sub_eq_zero] using this
  · rintro (rfl | rfl)
    · exact this
    · linear_combination this

/-- The golden ratio `φ` is a bi-Perron number of degree `2`. Since `-1/φ` is a conjugate,
`mu φ = φ ^ 2`. -/
theorem golden : IsBiPerron φ ∧ OffCircle φ ∧ RealOrCircle φ ∧ mu φ = φ ^ 2 ∧ Fried.degree φ = 2 := by
  have h1 : 1 < φ := by linarith [φ_gt]
  have h0 : 0 < φ⁻¹ := inv_pos.2 (by linarith)
  have h2 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hc : Fried.IsConj φ ((-φ⁻¹ : ℝ) : ℂ) := (φ_conj _).2 (Or.inr rfl)
  refine ⟨⟨h1, integ pG_m.1 (by rw [pG_ev, φ_root]), ?_, fun z hz hne => ?_⟩, fun z hz => ?_,
    fun z hz => ?_, ite_eq_left hc, degree_of pG_m φ_min⟩
  · refine integ (p := X ^ 2 + (X - 1)) (monic_add (k := 2) (by compute_degree!)).1 ?_
    rw [φ_inv]; simp; linear_combination φ_root
  · rcases (φ_conj z).1 hz with h | h
    · exact absurd h hne
    · exact Or.inr (Or.inl h)
  · rcases (φ_conj z).1 hz with rfl | rfl
    · rw [normR (by linarith)]; exact h1.ne'
    · rw [normNR h0.le]; exact h2.ne
  · rcases (φ_conj z).1 hz with rfl | rfl <;> simp

/-! ### Perron–Frobenius degree -/

/-- When some Perron-Frobenius matrix exists, `PFDegreeGt` says exactly that the least size
exceeds `N`. -/
theorem pfDegreeGt_iff {ρ : ℝ} {N : ℕ} (hex : ∃ n, HasPFMatrix ρ n) :
    PFDegreeGt ρ N ↔ N < sInf {n | HasPFMatrix ρ n} := by
  constructor
  · intro h
    by_contra hle
    exact h _ (not_lt.1 hle) (Nat.sInf_mem (s := {n | HasPFMatrix ρ n}) hex)
  · intro h n hn hM
    have := Nat.sInf_le (s := {n | HasPFMatrix ρ n}) hM
    omega

/-- `HasPFMatrix` is satisfiable. -/
theorem hasPFMatrix_two : HasPFMatrix 2 1 := by
  refine ⟨!![2], one_pos, ⟨1, one_pos, by intro i j; fin_cases i; fin_cases j; simp⟩, ⟨fun _ => 1, ?_, ?_⟩, ?_⟩
  · intro e; simpa using congrFun e 0
  · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
  · intro z y hy hz
    have h0 : y 0 ≠ 0 := fun e => hy (by ext i; fin_cases i; exact e)
    have := congrFun hz 0
    simp [Matrix.mulVec, dotProduct] at this
    rw [← this.resolve_right h0]; simp

theorem not_pfDegreeGt_two : ¬ PFDegreeGt 2 1 := fun h => h 1 le_rfl hasPFMatrix_two

/-! ### Plane maps and homeomorphisms -/

theorem act_check : act !![1, 2; 3, 4] (5, 6) = (17, 39) := by norm_num [act]

theorem stretch_check : act (stretch 2) (3, 4) = (6, 2) ∧ (stretch 2).det = 1 := by
  constructor
  · norm_num [act, stretch]
  · rw [det_mat2]; norm_num [stretch]

/-- `stretch` is only used for `1 < lam`, where `lam⁻¹` is a true inverse. -/
theorem stretch_det {l : ℝ} (h : 1 < l) : (stretch l).det = 1 := by
  rw [det_mat2]; simp [stretch]; field_simp

theorem unitLoop_check : unitLoop 0 = (1, 0) ∧ unitLoop (1 / 4) = (0, 1) := by
  constructor
  · simp [unitLoop]
  · simp only [unitLoop]; rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring]; simp

theorem windsOnce_unit : WindsOnce unitLoop :=
  ⟨fun st => unitLoop st.2, (continuous_unitLoop.comp continuous_snd).continuousOn,
    fun _ _ t _ => unitLoop_ne_zero t, fun _ _ => unitLoop_one.symm, fun _ _ => rfl, fun _ _ => rfl⟩

theorem windsOnce_const : ¬ WindsOnce fun _ => 0 := fun ⟨H, _, hne, _, _, h1⟩ =>
  hne 1 (by simp) 0 (by simp) (h1 0 (by simp))

/-- The third power applies the map three times. -/
theorem hpow_check : hpow (Homeomorph.addRight (1 : ℝ)) 3 0 = 3 := by
  norm_num [hpow]

/-- The first map of the list acts first. -/
theorem hcomp_check :
    hcomp [Homeomorph.addRight (1 : ℝ), Homeomorph.neg ℝ] 0 = -1 := by
  norm_num [hcomp]

/-! ### Surfaces and flat structures -/

/-- `IsAffine` is never vacuously true: some regular point has regular image. -/
theorem exists_regular {S : Surface} (F : FlatStructure S) (f : S ≃ₜ S) :
    ∃ x, x ∉ F.sing ∧ f x ∉ F.sing := by
  obtain ⟨c, hc, p, hp, -⟩ := F.oriented
  have hK : (F.sing ∪ f ⁻¹' F.sing).Finite :=
    F.sing_finite.union (F.sing_finite.preimage f.injective.injOn)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 c.open_target p hp
  have hinf : (Metric.ball p r).Infinite := infinite_of_mem_nhds p (Metric.ball_mem_nhds p hr)
  obtain ⟨q, hq, hqK⟩ := (hinf.sdiff ((hK.image c).subset (t := Metric.ball p r ∩ c.symm ⁻¹' (F.sing ∪ f ⁻¹' F.sing)) fun q hq => ⟨_, hq.2, c.right_inv (hb hq.1)⟩)).nonempty
  exact ⟨c.symm q, fun h => hqK ⟨hq, Or.inl h⟩, fun h => hqK ⟨hq, Or.inr h⟩⟩

/-- The identity is not pseudo-Anosov. -/
theorem not_pA_refl (S : Surface) (l : ℝ) : ¬ IsPseudoAnosov (Homeomorph.refl S) l := by
  rintro ⟨hl, F, hF⟩
  obtain ⟨x, hx, -⟩ := exists_regular F (Homeomorph.refl S)
  obtain ⟨c, hc, hxc⟩ := F.atlas_cover x hx
  have h1 : AffineNear (fun p => c ((Homeomorph.refl S) (c.symm p))) 1 (c x) :=
    ⟨0, by filter_upwards [c.open_target.mem_nhds (c.map_source hxc)] with q hq; simp [c.right_inv hq]⟩
  rcases hF.affineIn hc hc hxc hxc with h | h <;>
  · have := congrArg Prod.fst (h.unique h1 (1, 0))
    simp [act, stretch] at this; linarith

/-- In a fixed flat structure the stretch factor is unique. -/
theorem stretch_unique {S : Surface} {F : FlatStructure S} {f : S ≃ₜ S} {l l' : ℝ}
    (hl : 1 < l) (hl' : 1 < l') (h : F.IsAffine f (stretch l)) (h' : F.IsAffine f (stretch l')) :
    l = l' := by
  obtain ⟨x, hx, hfx⟩ := exists_regular F f
  obtain ⟨c, hc, c', hc', h1, h2, h⟩ := h x hx hfx
  rcases h with h | h <;> rcases h'.affineIn hc hc' h1 h2 with h' | h' <;>
  · have := congrArg Prod.fst (h.unique h' (1, 0))
    simp [act, stretch] at this; linarith

theorem surface_infinite (S : Surface) : Infinite S := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨e, he⟩ := S.locallyEuclidean x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source he)
  have hinf : (Metric.ball (e x) r).Infinite := infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hr)
  exact infinite_univ_iff.1 ((hinf.image (e.symm.injOn.mono hb)).mono (subset_univ _))

/-- A surface's atlas is nonempty. -/
theorem atlas_nonempty (S : Surface) : S.atlas.Nonempty := by
  have := surface_infinite S
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have := S.atlas_finite_compl
  rw [h] at this
  simp at this
  exact infinite_univ this

/-- The identity chart on the plane is a cone point with two prongs (a regular point). -/
theorem cone_two : IsConePoint {OpenPartialHomeomorph.refl Plane} 0 2 := by
  refine ⟨OpenPartialHomeomorph.refl Plane, 0, 1, trivial, rfl, by simp, fun _ _ => trivial,
    fun z _ => ⟨_, rfl, trivial, 1, 0, Or.inl rfl, Eventually.of_forall fun z' => ?_⟩⟩
  simp

/-- The exponent `k / 2` in `IsConePoint` is computed in `ℂ`: for three prongs one turn about
the point multiplies the model coordinate by `-1`. -/
theorem cone_exponent : Complex.exp (((3 : ℕ) : ℂ) / 2 * (2 * Real.pi * Complex.I)) = -1 := by
  rw [show ((3 : ℕ) : ℂ) / 2 * (2 * Real.pi * Complex.I) =
    2 * Real.pi * Complex.I + Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- `1 / 2` in `Realization` and `Annulus` is a real number. -/
theorem half_real : ((1 / 2, 1 / 2) : Plane).1 = 0.5 ∧ ((0, 1 / 2) : Plane) ∈ openStrip ∧
    ((0, 1) : Plane) ∈ strip ∧ ((0, 1) : Plane) ∉ openStrip ∧ ((0, 0) : Plane) ∈ unitSq ∧
    ((0, 0) : Plane) ∉ openSq := by
  norm_num [openStrip, strip, unitSq, openSq]

/-! ### Curves -/

theorem const_not_essential (x : ℝ) : ¬ IsEssential (ContinuousMap.const UnitAddCircle x) :=
  fun h => h.2 ⟨x, .refl _⟩

theorem rev_check (c : Loop ℝ) (t : UnitAddCircle) : Loop.rev c t = c (-t) := rfl

/-- A meridian of the torus `ℝ/ℤ × ℝ/ℤ`. -/
def merid : Loop (UnitAddCircle × UnitAddCircle) := ⟨fun t => (t, 0), by fun_prop⟩
def longi : Loop (UnitAddCircle × UnitAddCircle) := ⟨fun t => (0, t), by fun_prop⟩

/-- A meridian and a longitude of the torus cross once. -/
theorem crossings_torus : crossings merid longi = 1 := by
  rw [crossings, encard_eq_one]
  refine ⟨(0, 0), ?_⟩
  ext ⟨s, t⟩
  simp [merid, longi, eq_comm]

/-- The `iInf` in `intersectionNumber` is an attained minimum. -/
theorem inter_attained {X : Type} [TopologicalSpace X] (c d : Loop X) :
    IsLeast {n | ∃ c' : Loop X, c.Homotopic c' ∧ crossings c' d = n} (intersectionNumber c d) :=
  ⟨exists_crossings_eq c d, by rintro _ ⟨c', h, rfl⟩; exact intersectionNumber_le d h⟩

theorem winding_id : HasWinding (ContinuousMap.id _) 1 := ⟨id, continuous_id, fun _ => rfl, by simp⟩
theorem winding_rev : HasWinding (Loop.rev (ContinuousMap.id _)) (-1) :=
  ⟨Neg.neg, continuous_neg, fun t => by simp [Loop.rev], by simp⟩

/-- `ArisesFromPenner` covers multicurves indexed by any finite types. -/
example {S : Surface} {A B : Type} (P : PennerMap S A B) {f : S ≃ₜ S} (h : Homotopic f P.prod) :
    ArisesFromPenner f := arisesFromPenner_of P h

/-! ### Gluing and the Sah–Arnoux–Fathi invariant -/

/-- One square glued to itself: the torus. -/
def torus : Gluing Unit Unit Unit where
  finite := inferInstance
  row _ := ()
  col _ := ()
  right := 1
  up := 1
  sameCycle_right _ _ := by simp [Equiv.Perm.SameCycle.refl]
  sameCycle_up _ _ := by simp [Equiv.Perm.SameCycle.refl]
  row_surj _ := ⟨(), rfl⟩
  col_surj _ := ⟨(), rfl⟩
  nonempty := ⟨()⟩
  connected _ _ := .refl

theorem glue_check : torus.Glue ((), (1, 1 / 2)) ((), (0, 1 / 2)) ∧
    torus.Glue ((), (1 / 2, 1)) ((), (1 / 2, 0)) :=
  ⟨.right () _ (by norm_num), .up () _ (by norm_num)⟩

noncomputable def sh : Gluing.Shape Unit Unit := ⟨fun _ => (1, 0), fun _ => (√2, 1)⟩

theorem shape_check : Gluing.Shape.Valid torus sh ∧ torus.coord sh () (1, 1) = (1 + √2, 1) ∧
    ¬ Gluing.Shape.Valid torus ⟨fun _ => (0, 1), fun _ => (1, 0)⟩ := by
  refine ⟨fun _ => by simp [sh], by simp [Gluing.coord, sh], fun h => ?_⟩
  have := h (); norm_num at this

open Fields in
theorem wedge_ne : wedge 1 √2 ≠ 0 := by
  have hirr : √2 ∉ (ℚ ∙ (1 : ℝ)) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using hq⟩
  obtain ⟨g, hg, hg1⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hirr inferInstance
  have hg1' : g 1 = 0 := by
    have : g 1 ∈ (ℚ ∙ (1 : ℝ)).map g := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
    rwa [hg1, Submodule.mem_bot] at this
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ (one_ne_zero (α := ℝ))
  intro h
  have := congrArg (detW f g) h
  rw [detW_wedge, hg1', map_zero] at this
  simp [hf, hg] at this

open Fields in
/-- `shapeSAF` can be nonzero: on the torus with sides `(1,0)` and `(√2,1)` the vertical
foliation has invariant `2 (1 ∧ √2) ≠ 0`, the horizontal one has invariant `0`. -/
theorem saf_nonzero : shapeSAF torus sh dx = (2 : ℚ) • wedge 1 √2 ∧ shapeSAF torus sh dx ≠ 0 ∧
    shapeSAF torus sh dy = 0 := by
  have e : shapeSAF torus sh dx = (2 : ℚ) • wedge 1 √2 := by
    rw [shapeSAF, Fintype.sum_unique, paraJ_eq]; rfl
  refine ⟨e, ?_, ?_⟩
  · rw [e]; exact smul_ne_zero two_ne_zero wedge_ne
  · rw [shapeSAF, Fintype.sum_unique, paraJ_eq]; simp [sh, dy]

open Fields in
theorem polyJ_check : polyJ dx ![(0, 0), (1, 0), (√2, 1)] = wedge 1 √2 := by
  simp [polyJ, Fin.sum_univ_three, finRotate_apply, dx]

open Fields in
theorem actL_check : dx (actL !![1, 2; 3, 4] (5, 6)) = 17 ∧ dy (actL !![1, 2; 3, 4] (5, 6)) = 39 := by
  constructor <;> norm_num [dx, dy, actL, act]

/-- The projected J invariant of a parallelogram does not depend on its position. -/
theorem paraJ_translate (π : Plane →ₗ[ℝ] ℝ) (o a b : Plane) :
    Fields.paraJ π o a b = Fields.paraJ π 0 a b := by
  rw [Fields.paraJ_eq, Fields.paraJ_eq]

end Fried.Sanity
