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
public import DegreeSixKernel.LatticeDecay.Ei.Ad
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Conjugations span all endomorphisms of the traceless elements -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false
set_option linter.unnecessarySimpa false

namespace LatticeDecay.Ei

open TensorProduct Module KernelCore NumberField

noncomputable section
section Mat

variable {K : Type} [Field K] [CharZero K]

/-- The bracket. -/
def brk {A : Type} [Ring A] (y x : A) : A := y * x - x * y

/-- The matrix unit. -/
abbrev eu3 (i j : Fin 3) : M3 K := Matrix.single i j 1

/-- The traceless part, times three. -/
def prM3 (x : M3 K) : M3 K := (3 : K) • x - x.trace • 1

theorem br_eu_sq (x : M3 K) : brk (eu3 0 1) (brk (eu3 0 1) x) = (-2 * ((eu3 0 1 : M3 K) * x).trace) • eu3 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [brk, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, Matrix.trace_fin_three]; ring

theorem mem_of_ideal3 (S : Submodule K (M3 K)) (hS : ∀ y x, x ∈ S → brk y x ∈ S)
    (h : (eu3 0 1 : M3 K) ∈ S) (x : M3 K) : prM3 x ∈ S := by
  have step : ∀ (y x z : M3 K) (c : K), x ∈ S → brk y x = c • z → c ≠ 0 → z ∈ S := by
    intro y x z c hx e hc
    have := hS y x hx
    rw [e] at this
    exact (S.smul_mem_iff hc).1 this
  have h02 : (eu3 0 2 : M3 K) ∈ S := step (eu3 1 2) _ _ (-1) h (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [brk]) (by norm_num)
  have h21 : (eu3 2 1 : M3 K) ∈ S := step (eu3 2 0) _ _ 1 h (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [brk]) (by norm_num)
  have d1 : (eu3 0 0 - eu3 1 1 : M3 K) ∈ S := step (eu3 1 0) _ _ (-1) h (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [brk]) (by norm_num)
  have d2 : (eu3 0 0 - eu3 2 2 : M3 K) ∈ S := step (eu3 2 0) _ _ (-1) h02 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [brk]) (by norm_num)
  have h10 : (eu3 1 0 : M3 K) ∈ S := step (eu3 1 0) _ _ 2 d1 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [brk, Matrix.mul_apply, Fin.sum_univ_three]; norm_num) (by norm_num)
  have h20 : (eu3 2 0 : M3 K) ∈ S := step (eu3 2 1) _ _ 1 h10 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [brk]) (by norm_num)
  have h12 : (eu3 1 2 : M3 K) ∈ S := step (eu3 1 0) _ _ 1 h02 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [brk]) (by norm_num)
  have e : prM3 x = (3 * x 0 1) • eu3 0 1 + (3 * x 0 2) • eu3 0 2 + (3 * x 1 0) • eu3 1 0 +
      (3 * x 1 2) • eu3 1 2 + (3 * x 2 0) • eu3 2 0 + (3 * x 2 1) • eu3 2 1 +
      (x.trace - 3 * x 1 1) • (eu3 0 0 - eu3 1 1) + (x.trace - 3 * x 2 2) • (eu3 0 0 - eu3 2 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [prM3, Matrix.trace_fin_three]; ring
  rw [e]
  repeat' apply add_mem
  all_goals exact S.smul_mem _ (by assumption)

/-- `ad y` as an endomorphism. -/
def adA {R A : Type} [CommRing R] [Ring A] [Algebra R A] (y : A) : Module.End R A :=
  LinearMap.mulLeft R y - LinearMap.mulRight R y

theorem adA_apply {R A : Type} [CommRing R] [Ring A] [Algebra R A] (y x : A) :
    adA (R := R) y x = brk y x := rfl

/-- The rank one map `x ↦ tr(a x) b`. -/
def r1M3 (a b : M3 K) : Module.End K (M3 K) :=
  ((Matrix.traceLinearMap (Fin 3) K K) ∘ₗ LinearMap.mulLeft K a).smulRight b

theorem r1M3_apply (a b x : M3 K) : r1M3 a b x = (a * x).trace • b := rfl

/-- `a ↦ r1M3 a b`. -/
def r1L3 (b : M3 K) : M3 K →ₗ[K] Module.End K (M3 K) where
  toFun a := r1M3 a b
  map_add' a a' := LinearMap.ext fun x ↦ by simp [r1M3_apply, Matrix.add_mul, add_smul]
  map_smul' c a := LinearMap.ext fun x ↦ by simp [r1M3_apply, smul_smul]

theorem r1M3_mem (B : Submodule K (Module.End K (M3 K))) (h1 : ∀ y z, (adA y * adA z : Module.End K (M3 K)) ∈ B)
    (hl : ∀ y f, f ∈ B → adA y * f ∈ B) (hr : ∀ y f, f ∈ B → f * adA y ∈ B) (a b : M3 K) :
    r1M3 (prM3 a) (prM3 b) ∈ B := by
  have h0 : r1M3 (eu3 0 1 : M3 K) (eu3 0 1) ∈ B := by
    have := B.smul_mem (-2⁻¹ : K) (h1 (eu3 0 1) (eu3 0 1))
    convert this using 1
    refine LinearMap.ext fun x ↦ ?_
    change r1M3 _ _ x = (-2⁻¹ : K) • brk (eu3 0 1) (brk (eu3 0 1) x)
    rw [br_eu_sq, r1M3_apply, smul_smul]; congr 1; ring
  let T : M3 K → Submodule K (M3 K) := fun a ↦ B.comap (LinearMap.smulRightₗ
    ((Matrix.traceLinearMap (Fin 3) K K) ∘ₗ LinearMap.mulLeft K a))
  let U : M3 K → Submodule K (M3 K) := fun b ↦ B.comap (r1L3 b)
  have hT : ∀ y x, x ∈ T (eu3 0 1) → brk y x ∈ T (eu3 0 1) := fun y x hx ↦ by
    change r1M3 _ _ ∈ B
    convert hl y _ hx using 1
    exact LinearMap.ext fun z ↦ (map_smul (adA (R := K) y) _ _).symm
  have hU : ∀ y x, x ∈ U (prM3 b) → brk y x ∈ U (prM3 b) := fun y x hx ↦ by
    change r1M3 _ _ ∈ B
    convert neg_mem (hr y _ hx) using 1
    refine LinearMap.ext fun z ↦ ?_
    change ((y * x - x * y) * z).trace • prM3 b = -((x * (y * z - z * y)).trace • prM3 b)
    rw [← neg_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm y, ← Matrix.mul_assoc x z y,
      neg_sub]
  exact mem_of_ideal3 (U (prM3 b)) hU (mem_of_ideal3 (T (eu3 0 1)) hT h0 b) a

end Mat

/-! ## The span of the conjugations -/

variable {F A : Type} [Field F] [CharZero F] [DivisionRing A] [Algebra F A] [IsCub F A]

theorem adjA_rep {K : Type} [CommRing K] [Algebra F K] (φ : A →ₐ[F] M3 K) (x : A) :
    φ (adjA F x) = (φ x).adjugate := by
  rw [adjA, map_add, map_sub, map_smul, map_smul, map_pow, map_one,
    ← algebraMap_smul K (tr F x), ← algebraMap_smul K (mid F x), ← trace_rep φ,
    ← trace_adjugate_rep φ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three, Matrix.trace_fin_three, sq,
    Matrix.mul_apply, Fin.sum_univ_three] <;> ring

variable (F A) in
/-- A basis of `A`. -/
def ob : Basis (Fin 9) F A := finBasisOfFinrankEq F A IsCub.finrank_eq

variable (F A) in
/-- The dual basis. -/
def dl (i : Fin 9) : A := (exists_eq_tr ((ob F A).coord i)).choose

theorem tr_dl (i : Fin 9) (x : A) : tr F (dl F A i * x) = (ob F A).repr x i :=
  ((exists_eq_tr ((ob F A).coord i)).choose_spec x).symm

variable (F) in
def prA (x : A) : A := (3 : F) • x - tr F x • 1

variable (F) in
/-- The rank one map `x ↦ tr F(a x) b`. -/
def r1A (a b : A) : Module.End F A := (tr F ∘ₗ LinearMap.mulLeft F a).smulRight b

theorem r1A_apply (a b x : A) : r1A F a b x = tr F (a * x) • b := rfl

variable (F A) in
/-- The largest `F`-subspace of the rational span of the conjugations. -/
def cjSpan : Submodule F (Module.End F A) where
  carrier := {f | ∀ s : F, s • f ∈ cjQ F A}
  add_mem' ha hb s := by rw [smul_add]; exact add_mem (ha s) (hb s)
  zero_mem' s := by simp
  smul_mem' c f hf s := by rw [smul_smul]; exact hf _

theorem mem_cjQ_of_cjSpan {f : Module.End F A} (h : f ∈ cjSpan F A) : f ∈ cjQ F A := by
  simpa using h 1

theorem mul_mem_cjSpan {f g : Module.End F A} (hf : f ∈ cjSpan F A) (hg : g ∈ cjSpan F A) :
    f * g ∈ cjSpan F A := fun s ↦ by
  rw [← smul_mul_assoc]; exact mul_mem_cjQ (hf s) (mem_cjQ_of_cjSpan hg)

variable [NumberField F]

theorem adA_mem (y : A) : (adA y : Module.End F A) ∈ cjSpan F A := fun s ↦ by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap F A).injective
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  change s • adL y ∈ cjQ F A
  rw [← map_smul]; exact adL_mem _

/-! ## Descent from matrices -/

/-- Every functional on endomorphisms is a sum of traces. -/
theorem exists_dual_end (φ : Module.Dual F (Module.End F A)) :
    ∃ c : Fin 9 → A, ∀ f : Module.End F A, φ f = ∑ i, tr F (c i * f (ob F A i)) := by
  choose c hc using fun i ↦ exists_eq_tr (φ ∘ₗ LinearMap.smulRightₗ ((ob F A).coord i))
  refine ⟨c, fun f ↦ ?_⟩
  have e : f = ∑ i, ((ob F A).coord i).smulRight (f (ob F A i)) := by
    refine LinearMap.ext fun x ↦ ?_
    conv_lhs => rw [← (ob F A).sum_repr x, map_sum]
    simp
  conv_lhs => rw [e, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hc i _

theorem sum_ob_rep (x : M3 (AlgebraicClosure F)) :
    ∑ i, (spl F A (dl F A i) * x).trace • spl F A (ob F A i) = x := by
  obtain ⟨w, rfl⟩ := (Ord.extendHom_bijective (n := 3) (IsCub.finrank_eq (F := F) (A := A)) (spl F A)).2 x
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, Matrix.mul_add, Matrix.trace_add, add_smul,
      Finset.sum_add_distrib, ha, hb]
  | tmul r d =>
    conv_rhs => rw [Ord.extendHom_tmul, ← (ob F A).sum_repr d]
    simp only [Ord.extendHom_tmul, Matrix.mul_smul, Matrix.trace_smul, ← map_mul, trace_rep (spl F A),
      tr_dl, map_sum, map_smul, Finset.smul_sum, smul_eq_mul, mul_smul, algebraMap_smul]

theorem prA_rep (x : A) : spl F A (prA F x) = prM3 (spl F A x) := by
  rw [prA, prM3, map_sub, map_smul, map_smul, map_one, trace_rep (spl F A), algebraMap_smul,
    ← algebraMap_smul (AlgebraicClosure F) (3 : F), map_ofNat]

/-- `F` extends `f` along the splitting. -/
def ExtE (f : Module.End F A) (G : Module.End (AlgebraicClosure F) (M3 (AlgebraicClosure F))) :
    Prop := ∀ x, G (spl F A x) = spl F A (f x)

variable (F A) in
/-- The scalar extension of `cjSpan`. -/
def cjSpanK : Submodule (AlgebraicClosure F)
    (Module.End (AlgebraicClosure F) (M3 (AlgebraicClosure F))) :=
  Submodule.span _ {G | ∃ f ∈ cjSpan F A, ExtE f G}

theorem mul_mem_cjSpanK {G H : Module.End (AlgebraicClosure F) (M3 (AlgebraicClosure F))}
    (hF : G ∈ cjSpanK F A) (hG : H ∈ cjSpanK F A) : G * H ∈ cjSpanK F A := by
  have : cjSpanK F A * cjSpanK F A ≤ cjSpanK F A := by
    rw [cjSpanK, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨G, ⟨f, hf, hF⟩, H, ⟨g, hg, hG⟩, rfl⟩
    exact Submodule.subset_span ⟨f * g, mul_mem_cjSpan hf hg, fun x ↦ by
      change G (H _) = _; rw [hG, hF]; rfl⟩
  exact this (Submodule.mul_mem_mul hF hG)

/-- `ad` as a linear map. -/
def adLA {R A : Type} [CommRing R] [Ring A] [Algebra R A] : A →ₗ[R] Module.End R A where
  toFun := adA
  map_add' y z := LinearMap.ext fun x ↦ by simp only [adA_apply, brk, LinearMap.add_apply]; noncomm_ring
  map_smul' r y := LinearMap.ext fun x ↦ by
    simp [adA_apply, brk, smul_sub]

theorem adA_mem_cjSpanK (y : M3 (AlgebraicClosure F)) :
    (adA y : Module.End (AlgebraicClosure F) _) ∈ cjSpanK F A := by
  change adLA y ∈ cjSpanK F A
  rw [← sum_ob_rep (F := F) (A := A) y, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, adA_mem (ob F A i), fun x ↦ by
    change brk _ _ = spl F A (brk _ _)
    simp [brk]⟩)

/-- **Rank one maps are combinations of conjugations.** -/
theorem r1A_mem (a b : A) : r1A F (prA F a) (prA F b) ∈ cjSpan F A := by
  by_contra hn
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨c, hc⟩ := exists_dual_end φ
  let ρ := spl F A
  let Φ : Module.End (AlgebraicClosure F) (M3 (AlgebraicClosure F)) →ₗ[AlgebraicClosure F]
      AlgebraicClosure F :=
    ∑ i, Matrix.traceLinearMap (Fin 3) _ _ ∘ₗ LinearMap.mulLeft _ (ρ (c i)) ∘ₗ
      LinearMap.applyₗ (ρ (ob F A i))
  have hΦ : ∀ f G, ExtE f G → Φ G = algebraMap F _ (φ f) := fun f G h ↦ by
    simp only [Φ, hc, map_sum, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.applyₗ_apply_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h, ← map_mul, trace_rep (spl F A)]
  have hle : cjSpanK F A ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.2 ?_
    rintro G ⟨f, hf, h⟩
    have : φ f = 0 := by
      have := Submodule.mem_map_of_mem (f := φ) hf
      rwa [hφ0, Submodule.mem_bot] at this
    change Φ G = 0
    rw [hΦ f G h, this, map_zero]
  have h2 : Φ (r1M3 (prM3 (ρ a)) (prM3 (ρ b))) = 0 := hle (r1M3_mem (cjSpanK F A)
    (fun y z ↦ mul_mem_cjSpanK (adA_mem_cjSpanK y) (adA_mem_cjSpanK z))
    (fun y f hf ↦ mul_mem_cjSpanK (adA_mem_cjSpanK y) hf)
    (fun y f hf ↦ mul_mem_cjSpanK hf (adA_mem_cjSpanK y)) _ _)
  rw [hΦ (r1A F (prA F a) (prA F b)) _ fun x ↦ by
    rw [r1M3_apply, r1A_apply, ← prA_rep, ← prA_rep, ← map_mul, trace_rep (spl F A), map_smul,
      algebraMap_smul]] at h2
  exact hφ ((map_eq_zero _).1 h2)

/-! ## A fixed finite family -/

variable (F) in
/-- `prA` as a linear map. -/
def prLA : Module.End F A := (3 : F) • LinearMap.id - (tr F).smulRight 1

theorem prLA_apply (x : A) : prLA F x = prA F x := rfl

theorem tr_prA_mul (a x : A) : tr F (prA F a * x) = tr F (a * prA F x) := by
  simp only [prA, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub,
    map_smul, smul_eq_mul]; ring

theorem tr_prA (x : A) : tr F (prA F x) = 0 := by simp [prA]; ring

theorem prA_prA (x : A) : prA F (prA F x) = (3 : F) • prA F x := by
  conv_lhs => rw [prA, tr_prA, zero_smul, sub_zero]

/-- `x ↦ (prA x)_i • prA (ob j)`. -/
def rkA (F : Type) {A : Type} [Field F] [CharZero F] [DivisionRing A] [Algebra F A] [IsCub F A]
    (i j : Fin 9) : Module.End F A := ((ob F A).coord i ∘ₗ prLA F).smulRight (prA F (ob F A j))

theorem rkA_apply (i j : Fin 9) (x : A) :
    rkA F i j x = (ob F A).repr (prA F x) i • prA F (ob F A j) := rfl

theorem rkA_mem (i j : Fin 9) : rkA F i j ∈ cjSpan F A := by
  convert r1A_mem (F := F) (dl F A i) (ob F A j) using 1
  exact LinearMap.ext fun x ↦ by rw [rkA_apply, r1A_apply, tr_prA_mul, tr_dl]

variable (F A) in
/-- `x ↦ (∑ i, a i (pr x)_i) • pr (ob j)`. -/
theorem exists_family : ∃ (C : Finset A) (d : ℕ), d ≠ 0 ∧ (∀ c ∈ C, c ≠ 0) ∧
    ∀ (a : Fin 9 → 𝓞 F) (j : Fin 9), ∃ z : C → ℤ, ∀ x : A,
      ∑ c : C, z c • cj (k := F) c.1 x =
        (d : F) • (∑ i, (a i : F) * (ob F A).repr (prA F x) i) • prA F (ob F A j) := by
  classical
  let g : Fin 9 × Fin 9 × Module.Free.ChooseBasisIndex ℤ (𝓞 F) → Module.End F A := fun p ↦
    ((RingOfIntegers.basis F p.2.2 : 𝓞 F) : F) • rkA F p.1 p.2.1
  obtain ⟨d, hd, hg⟩ := exists_common_nsmul g fun p ↦ (rkA_mem p.1 p.2.1) _
  have hfin : ∀ p, ∃ C : Finset A, (∀ c ∈ C, c ≠ 0) ∧
      d • g p ∈ Submodule.span ℤ (cj (k := F) '' C) := fun p ↦ by
    obtain ⟨T, hT, h⟩ := Submodule.mem_span_finite_of_mem_span (hg p)
    choose! c hc hcf using fun f (hf : f ∈ T) ↦ hT hf
    refine ⟨T.image c, fun c' h' ↦ ?_, Submodule.span_mono (fun f hf ↦ ?_) h⟩
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h'; exact hc f hf
    · exact ⟨c f, by simpa using ⟨f, hf, rfl⟩, hcf f hf⟩
  choose C hC hCg using hfin
  refine ⟨Finset.univ.biUnion C, d, hd, fun c hc ↦ ?_, fun a j ↦ ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hc; exact hC p c hp
  set S := Submodule.span ℤ (cj (k := F) '' ((Finset.univ.biUnion C : Finset A) : Set A))
  have hgS : ∀ p, d • g p ∈ S := fun p ↦ Submodule.span_mono
    (Set.image_mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem C (Finset.mem_univ p))))
    (hCg p)
  have hω : ∀ i (ω : 𝓞 F), d • ((ω : F) • rkA F i j) ∈ S := fun i ω ↦ by
    rw [← (RingOfIntegers.basis F).sum_repr ω, RingOfIntegers.coe_eq_algebraMap, map_sum,
      Finset.sum_smul, Finset.smul_sum]
    refine sum_mem fun l _ ↦ ?_
    rw [map_zsmul, smul_assoc, smul_comm]
    exact zsmul_mem (hgS (i, j, l)) _
  have hF : ∑ i, d • ((a i : F) • rkA F i j) ∈ S := sum_mem fun i _ ↦ hω i (a i)
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ
    (v := fun c : Finset.univ.biUnion C ↦ (cj c.1 : Module.End F A))).1 (by
      refine Submodule.span_mono ?_ hF
      rintro f ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩)

  refine ⟨z, fun x ↦ ?_⟩
  have := LinearMap.congr_fun hz x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply] at this
  rw [this, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rkA_apply, smul_smul, Nat.cast_smul_eq_nsmul]

end

end LatticeDecay.Ei
end
