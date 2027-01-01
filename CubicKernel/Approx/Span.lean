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

public import CubicKernel.Base
public import CubicKernel.Approx.Fin

@[expose] public section

/-! # Conjugations span all endomorphisms of the traceless elements -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## Ideals of `gl₃` -/

section Mat

variable {K : Type} [Field K] [CharZero K]

/-- The bracket. -/
def br {A : Type} [Ring A] (y x : A) : A := y * x - x * y

/-- The matrix unit. -/
abbrev eu (i j : Fin 3) : M3 K := Matrix.single i j 1

/-- The traceless part, times three. -/
def prM (x : M3 K) : M3 K := (3 : K) • x - x.trace • 1

theorem br_eu_sq (x : M3 K) : br (eu 0 1) (br (eu 0 1) x) = (-2 * ((eu 0 1 : M3 K) * x).trace) • eu 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [br, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, Matrix.trace_fin_three]; ring

theorem mem_of_ideal (S : Submodule K (M3 K)) (hS : ∀ y x, x ∈ S → br y x ∈ S)
    (h : (eu 0 1 : M3 K) ∈ S) (x : M3 K) : prM x ∈ S := by
  have step : ∀ (y x z : M3 K) (c : K), x ∈ S → br y x = c • z → c ≠ 0 → z ∈ S := by
    intro y x z c hx e hc
    have := hS y x hx
    rw [e] at this
    exact (S.smul_mem_iff hc).1 this
  have h02 : (eu 0 2 : M3 K) ∈ S := step (eu 1 2) _ _ (-1) h (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [br]) (by norm_num)
  have h21 : (eu 2 1 : M3 K) ∈ S := step (eu 2 0) _ _ 1 h (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [br]) (by norm_num)
  have d1 : (eu 0 0 - eu 1 1 : M3 K) ∈ S := step (eu 1 0) _ _ (-1) h (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [br]) (by norm_num)
  have d2 : (eu 0 0 - eu 2 2 : M3 K) ∈ S := step (eu 2 0) _ _ (-1) h02 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [br]) (by norm_num)
  have h10 : (eu 1 0 : M3 K) ∈ S := step (eu 1 0) _ _ 2 d1 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [br, Matrix.mul_apply, Fin.sum_univ_three]; norm_num) (by norm_num)
  have h20 : (eu 2 0 : M3 K) ∈ S := step (eu 2 1) _ _ 1 h10 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [br]) (by norm_num)
  have h12 : (eu 1 2 : M3 K) ∈ S := step (eu 1 0) _ _ 1 h02 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [br]) (by norm_num)
  have e : prM x = (3 * x 0 1) • eu 0 1 + (3 * x 0 2) • eu 0 2 + (3 * x 1 0) • eu 1 0 +
      (3 * x 1 2) • eu 1 2 + (3 * x 2 0) • eu 2 0 + (3 * x 2 1) • eu 2 1 +
      (x.trace - 3 * x 1 1) • (eu 0 0 - eu 1 1) + (x.trace - 3 * x 2 2) • (eu 0 0 - eu 2 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [prM, Matrix.trace_fin_three]; ring
  rw [e]
  repeat' apply add_mem
  all_goals exact S.smul_mem _ (by assumption)

/-- `ad y` as an endomorphism. -/
def adE {R A : Type} [CommRing R] [Ring A] [Algebra R A] (y : A) : Module.End R A :=
  LinearMap.mulLeft R y - LinearMap.mulRight R y

theorem adE_apply {R A : Type} [CommRing R] [Ring A] [Algebra R A] (y x : A) :
    adE (R := R) y x = br y x := rfl

/-- The rank one map `x ↦ tr(a x) b`. -/
def r1M (a b : M3 K) : Module.End K (M3 K) :=
  ((Matrix.traceLinearMap (Fin 3) K K) ∘ₗ LinearMap.mulLeft K a).smulRight b

theorem r1M_apply (a b x : M3 K) : r1M a b x = (a * x).trace • b := rfl

/-- `a ↦ r1M a b`. -/
def r1L (b : M3 K) : M3 K →ₗ[K] Module.End K (M3 K) where
  toFun a := r1M a b
  map_add' a a' := LinearMap.ext fun x ↦ by simp [r1M_apply, Matrix.add_mul, add_smul]
  map_smul' c a := LinearMap.ext fun x ↦ by simp [r1M_apply, smul_smul]

theorem r1M_mem (B : Submodule K (Module.End K (M3 K))) (h1 : (1 : Module.End K (M3 K)) ∈ B)
    (hl : ∀ y f, f ∈ B → adE y * f ∈ B) (hr : ∀ y f, f ∈ B → f * adE y ∈ B) (a b : M3 K) :
    r1M (prM a) (prM b) ∈ B := by
  have h0 : r1M (eu 0 1 : M3 K) (eu 0 1) ∈ B := by
    have := B.smul_mem (-2⁻¹ : K) (hl (eu 0 1) _ (hl (eu 0 1) _ h1))
    convert this using 1
    refine LinearMap.ext fun x ↦ ?_
    change r1M _ _ x = (-2⁻¹ : K) • br (eu 0 1) (br (eu 0 1) x)
    rw [br_eu_sq, r1M_apply, smul_smul]; congr 1; ring
  let T : M3 K → Submodule K (M3 K) := fun a ↦ B.comap (LinearMap.smulRightₗ
    ((Matrix.traceLinearMap (Fin 3) K K) ∘ₗ LinearMap.mulLeft K a))
  let U : M3 K → Submodule K (M3 K) := fun b ↦ B.comap (r1L b)
  have hT : ∀ y x, x ∈ T (eu 0 1) → br y x ∈ T (eu 0 1) := fun y x hx ↦ by
    change r1M _ _ ∈ B
    convert hl y _ hx using 1
    exact LinearMap.ext fun z ↦ (map_smul (adE (R := K) y) _ _).symm
  have hU : ∀ y x, x ∈ U (prM b) → br y x ∈ U (prM b) := fun y x hx ↦ by
    change r1M _ _ ∈ B
    convert neg_mem (hr y _ hx) using 1
    refine LinearMap.ext fun z ↦ ?_
    change ((y * x - x * y) * z).trace • prM b = -((x * (y * z - z * y)).trace • prM b)
    rw [← neg_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm y, ← Matrix.mul_assoc x z y,
      neg_sub]
  exact mem_of_ideal (U (prM b)) hU (mem_of_ideal (T (eu 0 1)) hT h0 b) a

end Mat

/-! ## The span of the conjugations -/

/-- The traceless part, times three. -/
def pr (x : Z.D) : Z.D := (3 : ℚ) • x - trd x • 1

/-- `x ↦ c x c⁻¹`. -/
def cj (c : Z.D) : Module.End ℚ Z.D := LinearMap.mulLeftRight ℚ (c, c⁻¹)

theorem cj_apply (c x : Z.D) : cj c x = c * x * c⁻¹ := rfl

/-- The rank one map `x ↦ trd(a x) b`. -/
def r1 (a b : Z.D) : Module.End ℚ Z.D := (trd ∘ₗ LinearMap.mulLeft ℚ a).smulRight b

theorem r1_apply (a b x : Z.D) : r1 a b x = trd (a * x) • b := rfl

variable (Z) in
/-- The span of the conjugations. -/
def cjSpan : Submodule ℚ (Module.End ℚ Z.D) :=
  Submodule.span ℚ {f | ∃ c : Z.D, c ≠ 0 ∧ cj c = f}

theorem cj_mem {c : Z.D} (hc : c ≠ 0) : cj c ∈ cjSpan Z := Submodule.subset_span ⟨c, hc, rfl⟩

theorem one_mem_cjSpan : (1 : Module.End ℚ Z.D) ∈ cjSpan Z := by
  convert cj_mem (Z := Z) one_ne_zero using 1
  exact LinearMap.ext fun x ↦ by simp [cj_apply]

theorem mul_mem_cjSpan {f g : Module.End ℚ Z.D} (hf : f ∈ cjSpan Z) (hg : g ∈ cjSpan Z) :
    f * g ∈ cjSpan Z := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c, hc, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨d, hd, rfl⟩ := hg
      convert cj_mem (mul_ne_zero hc hd) using 1
      exact LinearMap.ext fun x ↦ by simp [cj_apply, mul_assoc]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul q _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ q a
  | zero => simp
  | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | smul q _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ q a

theorem ca_mem (c : Z.D) : (LinearMap.mulLeftRight ℚ (c, adj c) : Module.End ℚ Z.D) ∈ cjSpan Z := by
  by_cases hc : c = 0
  · subst hc
    convert zero_mem (cjSpan Z) using 1
    exact LinearMap.ext fun x ↦ by simp
  · convert Submodule.smul_mem _ (nrdQ c) (cj_mem hc) using 1
    refine LinearMap.ext fun x ↦ ?_
    change c * x * adj c = nrdQ c • (c * x * c⁻¹)
    rw [inv_eq_adj hc, mul_smul_comm, smul_inv_smul₀ (nrdQ_eq_zero.not.2 hc)]

theorem ca_diff_M {K : Type} [CommRing K] (y x : M3 K) :
    (1 + y) * x * (1 + y).adjugate - (1 - y) * x * (1 - y).adjugate =
      br y x + br y x + (y.trace + y.trace) • x + (y * x * y.adjugate + y * x * y.adjugate) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [br, Matrix.adjugate_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.trace_fin_three, Matrix.vecMul, dotProduct] <;> ring

theorem adE_mem (y : Z.D) : (adE y : Module.End ℚ Z.D) ∈ cjSpan Z := by
  let ca : Z.D → Module.End ℚ Z.D := fun c ↦ LinearMap.mulLeftRight ℚ (c, adj c)
  have e : (adE y : Module.End ℚ Z.D) =
      (2⁻¹ : ℚ) • (ca (1 + y) - ca (1 - y) - (ca y + ca y) -
        (trd y + trd y) • (1 : Module.End ℚ Z.D)) := by
    refine LinearMap.ext fun x ↦ ?_
    have h : (1 + y) * x * adj (1 + y) - (1 - y) * x * adj (1 - y) =
        br y x + br y x + (trd y + trd y) • x + (y * x * adj y + y * x * adj y) := by
      apply inj_split
      simp only [map_add, map_sub, map_mul, map_smul, map_one, adj_rep, br]
      rw [ca_diff_M, trace_rep, ← map_add, algebraMap_smul]; rfl
    change br y x = (2⁻¹ : ℚ) • ((1 + y) * x * adj (1 + y) - (1 - y) * x * adj (1 - y) -
      (y * x * adj y + y * x * adj y) - (trd y + trd y) • x)
    rw [h, add_sub_cancel_right, add_sub_cancel_right, ← two_smul ℚ,
      inv_smul_smul₀ two_ne_zero]
  rw [e]
  exact Submodule.smul_mem _ _ (sub_mem (sub_mem (sub_mem (ca_mem _) (ca_mem _))
    (add_mem (ca_mem _) (ca_mem _))) (Submodule.smul_mem _ _ one_mem_cjSpan))

/-! ## Descent from matrices -/

/-- Every functional on endomorphisms is a sum of traces. -/
theorem exists_dual_end (φ : Module.Dual ℚ (Module.End ℚ Z.D)) :
    ∃ c : Fin 9 → Z.D, ∀ f : Module.End ℚ Z.D, φ f = ∑ i, trd (c i * f (ob Z i)) := by
  choose c hc using fun i ↦ exists_eq_trd (φ ∘ₗ LinearMap.smulRightₗ ((ob Z).coord i))
  refine ⟨c, fun f ↦ ?_⟩
  have e : f = ∑ i, ((ob Z).coord i).smulRight (f (ob Z i)) := by
    refine LinearMap.ext fun x ↦ ?_
    conv_lhs => rw [← (ob Z).sum_repr x, map_sum]
    simp
  conv_lhs => rw [e, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hc i _

theorem sum_ob_rep (x : M3 (AlgebraicClosure ℚ)) :
    ∑ i, (splitting Z.D (dual Z i) * x).trace • splitting Z.D (ob Z i) = x := by
  obtain ⟨w, rfl⟩ := (extendHom_bijective Z.rank (splitting Z.D)).2 x
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, Matrix.mul_add, Matrix.trace_add, add_smul,
      Finset.sum_add_distrib, ha, hb]
  | tmul r d =>
    conv_rhs => rw [extendHom_tmul, ← (ob Z).sum_repr d]
    simp only [extendHom_tmul, Matrix.mul_smul, Matrix.trace_smul, ← map_mul, trace_rep,
      trd_dual, map_sum, map_smul, Finset.smul_sum, smul_eq_mul, mul_smul, algebraMap_smul]

theorem pr_rep (x : Z.D) : splitting Z.D (pr x) = prM (splitting Z.D x) := by
  rw [pr, prM, map_sub, map_smul, map_smul, map_one, trace_rep, algebraMap_smul,
    ← algebraMap_smul (AlgebraicClosure ℚ) (3 : ℚ), map_ofNat]

/-- `F` extends `f` along the splitting. -/
def ExtE (f : Module.End ℚ Z.D) (F : Module.End (AlgebraicClosure ℚ) (M3 (AlgebraicClosure ℚ))) :
    Prop := ∀ x, F (splitting Z.D x) = splitting Z.D (f x)

variable (Z) in
/-- The scalar extension of `cjSpan`. -/
def cjSpanK : Submodule (AlgebraicClosure ℚ)
    (Module.End (AlgebraicClosure ℚ) (M3 (AlgebraicClosure ℚ))) :=
  Submodule.span _ {F | ∃ f ∈ cjSpan Z, ExtE f F}

theorem mul_mem_cjSpanK {F G : Module.End (AlgebraicClosure ℚ) (M3 (AlgebraicClosure ℚ))}
    (hF : F ∈ cjSpanK Z) (hG : G ∈ cjSpanK Z) : F * G ∈ cjSpanK Z := by
  have : cjSpanK Z * cjSpanK Z ≤ cjSpanK Z := by
    rw [cjSpanK, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨F, ⟨f, hf, hF⟩, G, ⟨g, hg, hG⟩, rfl⟩
    exact Submodule.subset_span ⟨f * g, mul_mem_cjSpan hf hg, fun x ↦ by
      change F (G _) = _; rw [hG, hF]; rfl⟩
  exact this (Submodule.mul_mem_mul hF hG)

/-- `ad` as a linear map. -/
def adL {R A : Type} [CommRing R] [Ring A] [Algebra R A] : A →ₗ[R] Module.End R A where
  toFun := adE
  map_add' y z := LinearMap.ext fun x ↦ by simp only [adE_apply, br, LinearMap.add_apply]; noncomm_ring
  map_smul' r y := LinearMap.ext fun x ↦ by
    simp [adE_apply, br, smul_sub]

theorem adE_mem_cjSpanK (y : M3 (AlgebraicClosure ℚ)) :
    (adE y : Module.End (AlgebraicClosure ℚ) _) ∈ cjSpanK Z := by
  change adL y ∈ cjSpanK Z
  rw [← sum_ob_rep (Z := Z) y, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, adE_mem (ob Z i), fun x ↦ by
    change br _ _ = splitting Z.D (br _ _)
    simp [br]⟩)

/-- **Rank one maps are combinations of conjugations.** -/
theorem r1_mem (a b : Z.D) : r1 (pr a) (pr b) ∈ cjSpan Z := by
  by_contra hn
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨c, hc⟩ := exists_dual_end φ
  let ρ := splitting Z.D
  let Φ : Module.End (AlgebraicClosure ℚ) (M3 (AlgebraicClosure ℚ)) →ₗ[AlgebraicClosure ℚ]
      AlgebraicClosure ℚ :=
    ∑ i, Matrix.traceLinearMap (Fin 3) _ _ ∘ₗ LinearMap.mulLeft _ (ρ (c i)) ∘ₗ
      LinearMap.applyₗ (ρ (ob Z i))
  have hΦ : ∀ f F, ExtE f F → Φ F = algebraMap ℚ _ (φ f) := fun f F h ↦ by
    simp only [Φ, hc, map_sum, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.applyₗ_apply_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h, ← map_mul, trace_rep]
  have hle : cjSpanK Z ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.2 ?_
    rintro F ⟨f, hf, h⟩
    have : φ f = 0 := by
      have := Submodule.mem_map_of_mem (f := φ) hf
      rwa [hφ0, Submodule.mem_bot] at this
    change Φ F = 0
    rw [hΦ f F h, this, map_zero]
  have h1 : (1 : Module.End (AlgebraicClosure ℚ) (M3 (AlgebraicClosure ℚ))) ∈ cjSpanK Z :=
    Submodule.subset_span ⟨1, one_mem_cjSpan, fun _ ↦ rfl⟩
  have h2 : Φ (r1M (prM (ρ a)) (prM (ρ b))) = 0 := hle (r1M_mem (cjSpanK Z) h1
    (fun y f hf ↦ mul_mem_cjSpanK (adE_mem_cjSpanK y) hf)
    (fun y f hf ↦ mul_mem_cjSpanK hf (adE_mem_cjSpanK y)) _ _)
  rw [hΦ (r1 (pr a) (pr b)) _ fun x ↦ by
    rw [r1M_apply, r1_apply, ← pr_rep, ← pr_rep, ← map_mul, trace_rep, map_smul,
      algebraMap_smul]] at h2
  exact hφ ((map_eq_zero _).1 h2)

/-! ## A fixed finite family -/

/-- `pr` as a linear map. -/
def prL : Module.End ℚ Z.D := (3 : ℚ) • LinearMap.id - trd.smulRight 1

theorem prL_apply (x : Z.D) : prL x = pr x := rfl

theorem trd_pr_mul (a x : Z.D) : trd (pr a * x) = trd (a * pr x) := by
  simp only [pr, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub,
    map_smul, smul_eq_mul]; ring

theorem trd_pr (x : Z.D) : trd (pr x) = 0 := by simp [pr]; ring

theorem pr_pr (x : Z.D) : pr (pr x) = (3 : ℚ) • pr x := by
  conv_lhs => rw [pr, trd_pr, zero_smul, sub_zero]

theorem sum_pr (x : Z.D) : ∑ l, (ob Z).repr x l • pr (ob Z l) = pr x := by
  conv_rhs => rw [← (ob Z).sum_repr x, ← prL_apply, map_sum]
  simp [prL_apply]

/-- The rank one maps in the basis of the order. -/
def rk (k l : Fin 9) : Module.End ℚ Z.D := r1 (pr (dual Z k)) (pr (ob Z l))

theorem rk_apply (k l : Fin 9) (x : Z.D) :
    rk k l x = (ob Z).repr (pr x) k • pr (ob Z l) := by
  rw [rk, r1_apply, trd_pr_mul, trd_dual]

theorem exists_int_mult {ι : Type} [Fintype ι] (q : ι → ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ z : ι → ℤ, ∀ i, (z i : ℚ) = d * q i := by
  refine ⟨∏ i, (q i).den, Finset.prod_ne_zero_iff.2 fun i _ ↦ (q i).den_nz, ?_⟩
  choose m hm using fun i ↦ Finset.dvd_prod_of_mem (fun i ↦ (q i).den) (Finset.mem_univ i)
  refine ⟨fun i ↦ m i * (q i).num, fun i ↦ ?_⟩
  rw [hm i]; push_cast
  rw [← Rat.mul_den_eq_num]; ring

/-- A fixed finite family of conjugations whose integer combinations give multiples of all
rank one maps. -/
theorem exists_family : ∃ (N d : ℕ) (c : Fin N → Z.D) (z : Fin 9 → Fin 9 → Fin N → ℤ),
    d ≠ 0 ∧ (∀ i, c i ≠ 0) ∧
      ∀ k l (x : Z.D), ∑ i, (z k l i : ℚ) • cj (c i) x = (d : ℚ) • rk k l x := by
  obtain ⟨f, hf, hfe, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {f : Module.End ℚ Z.D | ∃ c : Z.D, c ≠ 0 ∧ cj c = f}
  choose c hc hcf using hf
  have : ∀ k l, ∃ q : Fin _ → ℚ, ∑ i, q i • f i = rk (Z := Z) k l := fun k l ↦
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (by rw [hfe]; exact r1_mem _ _)
  choose q hq using this
  obtain ⟨d, hd, z, hz⟩ := exists_int_mult fun p : Fin 9 × Fin 9 × Fin _ ↦ q p.1 p.2.1 p.2.2
  refine ⟨_, d, c, fun k l i ↦ z (k, l, i), hd, hc, fun k l x ↦ ?_⟩
  rw [← hq]
  simp only [hz, hcf, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, mul_smul]

end

end CubicKernel.Arith
