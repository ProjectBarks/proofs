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

-- The lemmas `eq_zero_of_trd`, `exists_eq_trd` and `trace_lmul` are adapted from
-- github.com/constantterm/gln (commit 9924a353, Apache-2.0),
-- file GaussianModel/SteinbergRankThree/ArithmeticGroup/ReducedNorm.lean.
-- Changes: algebras of any degree over `ℚ`, a different definition of the reduced trace, and
-- renamed lemmas.

public import OddDegreeKernel.Approx.Fin
import all OddDegreeKernel.Approx.Fin

/-! # Conjugations span all endomorphisms of the traceless elements -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Ap

open Inputs LayerPart.Ord TensorProduct OddDegreeKernel Module WithZero

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## Ideals of `gl_n` -/

section Mat

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

/-- The bracket. -/
def br {A : Type} [Ring A] (y x : A) : A := y * x - x * y

/-- The matrix unit. -/
abbrev eu (i j : Fin n) : Mat n K := Matrix.single i j 1

/-- The traceless part, times `n`. -/
def prM (x : Mat n K) : Mat n K := (n : K) • x - x.trace • 1

theorem br_eu_sq {i j : Fin n} (h : i ≠ j) (x : Mat n K) :
    br (eu i j) (br (eu i j) x) = (-2 * ((eu i j : Mat n K) * x).trace) • eu i j := by
  have h0 : (eu i j : Mat n K) * eu i j = 0 := Matrix.single_mul_single_of_ne _ _ _ _ h.symm _
  have e : br (eu i j) (br (eu i j) x) =
      (eu i j * eu i j) * x + x * (eu i j * eu i j) - (eu i j * x * eu i j + eu i j * x * eu i j) := by
    simp only [br, mul_assoc, mul_sub, sub_mul]; abel
  rw [e, h0, Matrix.trace_single_mul]
  simp only [eu, Matrix.single_mul_mul_single, one_mul, mul_one, zero_mul, mul_zero, add_zero,
    zero_sub, Matrix.smul_single, smul_eq_mul, ← Matrix.single_add, Matrix.single_neg]
  congr 1; ring

theorem eu_mul_same (i j k : Fin n) : (eu i j : Mat n K) * eu j k = eu i k := by simp

theorem eu_mul_ne (i l : Fin n) {j k : Fin n} (h : j ≠ k) : (eu i j : Mat n K) * eu k l = 0 :=
  Matrix.single_mul_single_of_ne _ _ _ _ h _

theorem sum_eu : ∑ i : Fin n, (eu i i : Mat n K) = 1 := Matrix.sum_single_one

theorem mem_of_ideal (S : Submodule K (Mat n K)) (hS : ∀ y x, x ∈ S → br y x ∈ S)
    {a b : Fin n} (hab : a ≠ b) (h : (eu a b : Mat n K) ∈ S) (x : Mat n K) : prM x ∈ S := by
  have step : ∀ (y x z : Mat n K) (c : K), x ∈ S → br y x = c • z → c ≠ 0 → z ∈ S := by
    intro y x z c hx e hc
    have := hS y x hx
    rw [e] at this
    exact (S.smul_mem_iff hc).1 this
  -- `e i k` from `e i j`
  have right : ∀ i j k : Fin n, i ≠ j → i ≠ k → (eu i j : Mat n K) ∈ S → (eu i k : Mat n K) ∈ S :=
    fun i j k hij hik h ↦ step (eu j k) _ _ (-1) h (by
      rw [br, eu_mul_same, eu_mul_ne _ _ hik.symm]; simp) (by norm_num)
  -- `e k j` from `e i j`
  have left : ∀ i j k : Fin n, i ≠ j → k ≠ j → (eu i j : Mat n K) ∈ S → (eu k j : Mat n K) ∈ S :=
    fun i j k hij hkj h ↦ step (eu k i) _ _ 1 h (by
      rw [br, eu_mul_same, eu_mul_ne _ _ hkj.symm]; simp) one_ne_zero
  have diag : ∀ i j : Fin n, (eu i j : Mat n K) ∈ S → (eu i i - eu j j : Mat n K) ∈ S :=
    fun i j h ↦ step (eu j i) _ _ (-1) h (by
      rw [br, eu_mul_same, eu_mul_same]; simp) (by norm_num)
  have swap : ∀ i j : Fin n, i ≠ j → (eu i j : Mat n K) ∈ S → (eu j i : Mat n K) ∈ S :=
    fun i j hij h ↦ step (eu j i) _ _ 2 (diag i j h) (by
      rw [br, mul_sub, sub_mul, eu_mul_same, eu_mul_same, eu_mul_ne _ _ hij,
        eu_mul_ne _ _ hij, sub_zero, zero_sub, sub_neg_eq_add, two_smul]) two_ne_zero
  have h1 : ∀ k, a ≠ k → (eu a k : Mat n K) ∈ S := fun k hk ↦ right a b k hab hk h
  have h2 : ∀ k, k ≠ a → (eu k a : Mat n K) ∈ S := fun k hk ↦ swap a k hk.symm (h1 k hk.symm)
  have h3 : ∀ i j, i ≠ j → (eu i j : Mat n K) ∈ S := fun i j hij ↦ by
    by_cases hi : i = a
    · subst hi; exact h1 j hij
    by_cases hj : j = a
    · subst hj; exact h2 i hi
    exact left a j i (Ne.symm hj) hij (h1 j (Ne.symm hj))
  have h4 : ∀ i j, (eu i i - eu j j : Mat n K) ∈ S := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    exact diag i j (h3 i j hij)
  have e : prM x = (∑ i, ∑ j, if i = j then 0 else ((n : K) * x i j) • (eu i j : Mat n K)) +
      ∑ i, x i i • ∑ k, (eu i i - eu k k : Mat n K) := by
    have ex : ∀ i, ∑ k, (eu i i - eu k k : Mat n K) = (n : K) • eu i i - 1 := fun i ↦ by
      rw [Finset.sum_sub_distrib, sum_eu, Finset.sum_const, Finset.card_fin,
        Nat.cast_smul_eq_nsmul]
    have hx : (n : K) • x = (∑ i, ∑ j, if i = j then 0 else ((n : K) * x i j) •
        (eu i j : Mat n K)) + ∑ i, ((n : K) * x i i) • (eu i i : Mat n K) := by
      have : ∀ i, (∑ j, if i = j then 0 else ((n : K) * x i j) • (eu i j : Mat n K)) +
          ((n : K) * x i i) • (eu i i : Mat n K) = ∑ j, ((n : K) * x i j) • (eu i j : Mat n K) :=
        fun i ↦ by
          have e1 : ((n : K) * x i i) • (eu i i : Mat n K) =
              ∑ j, if i = j then ((n : K) * x i j) • (eu i j : Mat n K) else 0 := by simp
          rw [e1, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      simp only [← Finset.sum_add_distrib, this]
      conv_lhs => rw [Matrix.matrix_eq_sum_single x]
      simp [Finset.smul_sum]
    simp only [ex, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, smul_smul,
      mul_comm _ (n : K)]
    rw [prM, hx, add_sub_assoc]; rfl
  rw [e]
  refine add_mem (S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ ?_)
    (S.sum_mem fun i _ ↦ S.smul_mem _ (S.sum_mem fun k _ ↦ h4 i k))
  split_ifs with hij
  · exact zero_mem _
  · exact S.smul_mem _ (h3 i j hij)

/-- `ad y` as an endomorphism. -/
def adE {R A : Type} [CommRing R] [Ring A] [Algebra R A] (y : A) : Module.End R A :=
  LinearMap.mulLeft R y - LinearMap.mulRight R y

theorem adE_apply {R A : Type} [CommRing R] [Ring A] [Algebra R A] (y x : A) :
    adE (R := R) y x = br y x := rfl

/-- The rank one map `x ↦ tr(a x) b`. -/
def r1M (a b : Mat n K) : Module.End K (Mat n K) :=
  ((Matrix.traceLinearMap (Fin n) K K) ∘ₗ LinearMap.mulLeft K a).smulRight b

theorem r1M_apply (a b x : Mat n K) : r1M a b x = (a * x).trace • b := rfl

/-- `a ↦ r1M a b`. -/
def r1L (b : Mat n K) : Mat n K →ₗ[K] Module.End K (Mat n K) where
  toFun a := r1M a b
  map_add' a a' := LinearMap.ext fun x ↦ by simp [r1M_apply, Matrix.add_mul, add_smul]
  map_smul' c a := LinearMap.ext fun x ↦ by simp [r1M_apply, smul_smul]

theorem r1M_mem {i j : Fin n} (hij : i ≠ j) (B : Submodule K (Module.End K (Mat n K)))
    (h1 : (1 : Module.End K (Mat n K)) ∈ B)
    (hl : ∀ y f, f ∈ B → adE y * f ∈ B) (hr : ∀ y f, f ∈ B → f * adE y ∈ B) (a b : Mat n K) :
    r1M (prM a) (prM b) ∈ B := by
  have h0 : r1M (eu i j : Mat n K) (eu i j) ∈ B := by
    have := B.smul_mem (-2⁻¹ : K) (hl (eu i j) _ (hl (eu i j) _ h1))
    convert this using 1
    refine LinearMap.ext fun x ↦ ?_
    change r1M _ _ x = (-2⁻¹ : K) • br (eu i j) (br (eu i j) x)
    rw [br_eu_sq hij, r1M_apply, smul_smul]; congr 1; ring
  let T : Mat n K → Submodule K (Mat n K) := fun a ↦ B.comap (LinearMap.smulRightₗ
    ((Matrix.traceLinearMap (Fin n) K K) ∘ₗ LinearMap.mulLeft K a))
  let U : Mat n K → Submodule K (Mat n K) := fun b ↦ B.comap (r1L b)
  have hU : ∀ y x, x ∈ U (eu i j) → br y x ∈ U (eu i j) := fun y x hx ↦ by
    change r1M _ _ ∈ B
    convert neg_mem (hr y _ hx) using 1
    refine LinearMap.ext fun z ↦ ?_
    change ((y * x - x * y) * z).trace • (eu i j : Mat n K) =
      -((x * (y * z - z * y)).trace • (eu i j : Mat n K))
    rw [← neg_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm y, ← Matrix.mul_assoc x z y,
      neg_sub]
  have hT : ∀ y x, x ∈ T (prM a) → br y x ∈ T (prM a) := fun y x hx ↦ by
    change r1M _ _ ∈ B
    convert hl y _ hx using 1
    exact LinearMap.ext fun z ↦ (map_smul (adE (R := K) y) _ _).symm
  exact mem_of_ideal (T (prM a)) hT hij (mem_of_ideal (U (eu i j)) hU hij h0 a) b

end Mat

/-! ## Polynomial curves -/

section PC

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

variable (V) in
/-- Polynomial curves in `V`. -/
def pc : Submodule ℚ (ℚ → V) := Submodule.span ℚ {f | ∃ (i : ℕ) (a : V), f = fun t ↦ t ^ i • a}

theorem pc_mono (i : ℕ) (a : V) : (fun t : ℚ ↦ t ^ i • a) ∈ pc V :=
  Submodule.subset_span ⟨i, a, rfl⟩

theorem pc_const (a : V) : (fun _ : ℚ ↦ a) ∈ pc V := by simpa using pc_mono 0 a

theorem pc_map (L : V →ₗ[ℚ] W) {f : ℚ → V} (hf : f ∈ pc V) : (fun t ↦ L (f t)) ∈ pc W := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, a, rfl⟩ := hf
    simpa only [map_smul] using pc_mono i (L a)
  | zero => convert zero_mem (pc W); simp
  | add f g _ _ hf hg => convert add_mem hf hg; simp
  | smul c f _ hf => convert Submodule.smul_mem _ c hf; simp

theorem pc_sum {ι : Type} (s : Finset ι) {f : ι → ℚ → V} (h : ∀ i ∈ s, f i ∈ pc V) :
    (fun t ↦ ∑ i ∈ s, f i t) ∈ pc V := by
  convert Submodule.sum_mem _ h
  simp

theorem exists_poly_of_pc (φ : V →ₗ[ℚ] ℚ) {f : ℚ → V} (hf : f ∈ pc V) :
    ∃ p : Polynomial ℚ, ∀ t, p.eval t = φ (f t) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, a, rfl⟩ := hf
    exact ⟨Polynomial.monomial i (φ a), fun t ↦ by simp [mul_comm]⟩
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, by simp [hp, hq]⟩
  | smul c f _ hf =>
    obtain ⟨p, hp⟩ := hf
    exact ⟨c • p, by simp [hp]⟩

/-- A polynomial curve that lies in `S` at cofinitely many points lies in `S` at `0`. -/
theorem zero_mem_of_pc (S : Submodule ℚ V) {f : ℚ → V} (hf : f ∈ pc V)
    (h : ∀ᶠ t in Filter.cofinite, f t ∈ S) : f 0 ∈ S := by
  by_contra hn
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨p, hp⟩ := exists_poly_of_pc φ hf
  have : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ((Filter.eventually_cofinite.1 h |>
      Set.Finite.infinite_compl).mono fun t ht ↦ ?_)
    have ht : f t ∈ S := not_not.1 ht
    have := Submodule.mem_map_of_mem (f := φ) ht
    rw [hφ0, Submodule.mem_bot] at this
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hp, this]
  exact hφ (by rw [← hp, this, Polynomial.eval_zero])

end PC

/-! ## The reduced trace -/

theorem trace_rep' (x : Z.D) :
    (Z.φ x).trace = algebraMap ℚ _ (-(chr x).coeff (Z.n - 1)) := by
  rw [Matrix.trace_eq_neg_charpoly_coeff, charpoly_rep, castQ, Polynomial.coeff_map,
    Fintype.card_fin, map_neg]

/-- The reduced trace. -/
def trd : Z.D →ₗ[ℚ] ℚ where
  toFun x := -(chr x).coeff (Z.n - 1)
  map_add' x y := inj_bar (by rw [map_add, ← trace_rep', ← trace_rep', ← trace_rep', map_add,
    Matrix.trace_add])
  map_smul' c x := inj_bar (by
    rw [RingHom.id_apply, smul_eq_mul, map_mul, ← trace_rep', ← trace_rep', map_smul,
      ← algebraMap_smul (AlgebraicClosure ℚ) c, Matrix.trace_smul, smul_eq_mul])

theorem trace_rep (x : Z.D) : (Z.φ x).trace = algebraMap ℚ _ (trd x) := trace_rep' x

theorem n_ne' (Z : Setup) : (Z.n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (n_ne Z)

@[simp] theorem trd_one : trd (1 : Z.D) = Z.n := inj_bar (by rw [← trace_rep]; simp)

theorem trd_comm (x y : Z.D) : trd (x * y) = trd (y * x) := inj_bar (by
  rw [← trace_rep, ← trace_rep, map_mul, map_mul, Matrix.trace_mul_comm])

theorem eq_zero_of_trd {x : Z.D} (h : ∀ y, trd (x * y) = 0) : x = 0 :=
  by_contra fun n ↦ by simpa [n, n_ne Z] using h x⁻¹

theorem exists_eq_trd (f : Z.D →ₗ[ℚ] ℚ) : ∃ c, ∀ x, f x = trd (c * x) := by
  have i : Function.Injective ((LinearMap.mul ℚ Z.D).compr₂ trd) :=
    (injective_iff_map_eq_zero _).2 fun x h ↦ eq_zero_of_trd fun y ↦ LinearMap.congr_fun h y
  obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℚ) (V := Z.D)).symm).1 i f
  exact ⟨c, fun _ ↦ rfl⟩

/-- The dual basis of `zb Z` for the trace form. -/
def dual (Z : Setup) (i : Ix Z) : Z.D := (exists_eq_trd ((zb Z).coord i)).choose

theorem trd_dual (i : Ix Z) (x : Z.D) : trd (dual Z i * x) = (zb Z).repr x i :=
  ((exists_eq_trd ((zb Z).coord i)).choose_spec x).symm

/-- The regular trace is `n` times the reduced trace. -/
theorem trace_lmul (x : Z.D) : LinearMap.trace ℚ Z.D (Algebra.lmul ℚ Z.D x) = Z.n * trd x := by
  obtain ⟨c, e⟩ := exists_eq_trd (LinearMap.trace ℚ Z.D ∘ₗ (Algebra.lmul ℚ Z.D).toLinearMap)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at e
  obtain ⟨a, rfl⟩ := (Algebra.IsCentral.mem_center_iff ℚ (x := c)).1 <|
    Subalgebra.mem_center_iff.2 fun x ↦ sub_eq_zero.1 <| eq_zero_of_trd fun y ↦ by
      rw [sub_mul, map_sub, mul_assoc, trd_comm, mul_assoc, mul_assoc, ← e, ← e, map_mul (Algebra.lmul ℚ Z.D),
        map_mul (Algebra.lmul ℚ Z.D), LinearMap.trace_mul_comm, sub_self]
  simp only [← Algebra.smul_def, map_smul, smul_eq_mul] at e
  have := e 1
  rw [map_one (Algebra.lmul ℚ Z.D), LinearMap.trace_one, Z.rank, trd_one] at this
  have ha : a = Z.n := mul_right_cancel₀ (n_ne' Z) (by rw [← this]; push_cast; ring)
  rw [e, ha]

/-! ## The span of the conjugations -/

/-- The traceless part, times `n`. -/
def pr (x : Z.D) : Z.D := (Z.n : ℚ) • x - trd x • 1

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

/-- `det (1 + t y)`. -/
def pv (y : Z.D) (t : ℚ) : ℚ := ∑ k ∈ Finset.range (Z.n + 1), (chr y).coeff k * (-t) ^ (Z.n - k)

/-- `pv y t • (1 + t y)⁻¹`. -/
def qv (y : Z.D) (t : ℚ) : Z.D := ∑ k ∈ Finset.range (Z.n + 1),
  (chr y).coeff k • (-t) ^ (Z.n - k) • ∑ j ∈ Finset.range k, ((-t) • y) ^ j

theorem mul_qv (y : Z.D) (t : ℚ) : (1 + t • y) * qv y t = pv y t • (1 : Z.D) := by
  have h0 : ∑ k ∈ Finset.range (Z.n + 1),
      (chr y).coeff k • (-t) ^ (Z.n - k) • ((-t) • y) ^ k = 0 := by
    have := aeval_chr y
    rw [Polynomial.aeval_eq_sum_range, chr_natDegree] at this
    rw [← smul_zero (A := Z.D) ((-t) ^ Z.n), ← this, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [smul_pow, smul_smul]
    rw [← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
    rw [mul_comm]
  rw [← sub_zero (pv y t • (1 : Z.D)), ← h0, qv, pv, Finset.mul_sum, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, mul_smul_comm, ← sub_neg_eq_add, ← neg_smul, mul_neg_geom_sum, smul_sub,
    smul_sub, mul_smul]

theorem coeff_chr_n (y : Z.D) : (chr y).coeff Z.n = 1 := by
  have := (chr_monic y).coeff_natDegree
  rwa [chr_natDegree] at this

theorem pv_zero (y : Z.D) : pv y 0 = 1 := by
  rw [pv, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
    simp [Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hk)]]
  simp [coeff_chr_n]

theorem qv_zero (y : Z.D) : qv y 0 = 1 := by
  have := mul_qv y 0
  rwa [zero_smul, add_zero, one_mul, pv_zero, one_smul] at this

theorem pc_qv (y : Z.D) : qv y ∈ pc Z.D := by
  refine pc_sum _ fun k _ ↦ ?_
  have : (fun t : ℚ ↦ (chr y).coeff k • (-t) ^ (Z.n - k) • ∑ j ∈ Finset.range k,
      ((-t) • y) ^ j) = fun t ↦ ∑ j ∈ Finset.range k,
        t ^ (Z.n - k + j) • ((chr y).coeff k * (-1) ^ (Z.n - k + j)) • y ^ j := by
    funext t
    simp only [Finset.smul_sum, smul_pow, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [neg_pow t, neg_pow t]; ring
  rw [this]
  exact pc_sum _ fun j _ ↦ pc_mono _ _

theorem pc_pv (y : Z.D) : pv y ∈ pc ℚ := by
  refine pc_sum _ fun k _ ↦ ?_
  convert pc_mono (Z.n - k) ((chr y).coeff k * (-1) ^ (Z.n - k)) using 2 with t
  rw [neg_pow, smul_eq_mul]; ring

theorem adE_mem (y : Z.D) : (adE y : Module.End ℚ Z.D) ∈ cjSpan Z := by
  obtain ⟨p, hp⟩ := exists_poly_of_pc LinearMap.id (pc_pv y)
  simp only [LinearMap.id_apply] at hp
  have hp0 : p ≠ 0 := by rintro rfl; simpa [pv_zero] using hp 0
  let L : Z.D →ₗ[ℚ] Module.End ℚ Z.D :=
    { toFun := fun q ↦ LinearMap.mulRight ℚ q ∘ₗ adE y
      map_add' := fun a b ↦ LinearMap.ext fun x ↦ by simp [mul_add]
      map_smul' := fun c a ↦ LinearMap.ext fun x ↦ by simp }
  have key : L (qv y 0) ∈ cjSpan Z := by
    refine zero_mem_of_pc (cjSpan Z) (pc_map L (pc_qv y)) ?_
    filter_upwards [(Polynomial.finite_setOfPred_isRoot hp0).eventually_cofinite_notMem,
      Filter.eventually_cofinite_ne 0] with t ht ht0
    have ht : pv y t ≠ 0 := by rwa [Polynomial.IsRoot, hp] at ht
    have hc : 1 + t • y ≠ 0 := fun h ↦ ht (by
      have := mul_qv y t
      rw [h, zero_mul] at this
      simpa using this.symm)
    have hq : qv y t = pv y t • (1 + t • y)⁻¹ := by
      rw [← inv_mul_cancel_left₀ hc (qv y t), mul_qv, mul_smul_comm, mul_one]
    have e : t • L (qv y t) = pv y t • (cj (1 + t • y) - 1) := by
      refine LinearMap.ext fun x ↦ ?_
      change t • ((y * x - x * y) * qv y t) = pv y t • ((1 + t • y) * x * (1 + t • y)⁻¹ - x)
      rw [smul_sub, ← mul_smul_comm _ _ (1 + t • y)⁻¹, ← hq]
      rw [show pv y t • x = x * (pv y t • 1) by rw [mul_smul_comm, mul_one], ← mul_qv y t]
      simp only [add_mul, mul_add, one_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
        smul_sub]
      abel
    refine ((cjSpan Z).smul_mem_iff ht0).1 ?_
    rw [e]
    exact Submodule.smul_mem _ _ (sub_mem (cj_mem hc) one_mem_cjSpan)
  rw [qv_zero] at key
  convert key
  exact LinearMap.ext fun x ↦ (mul_one _).symm

/-! ## Descent from matrices -/

/-- Every functional on endomorphisms is a sum of traces. -/
theorem exists_dual_end (φ : Module.Dual ℚ (Module.End ℚ Z.D)) :
    ∃ c : Ix Z → Z.D, ∀ f : Module.End ℚ Z.D, φ f = ∑ i, trd (c i * f (zb Z i)) := by
  choose c hc using fun i ↦ exists_eq_trd (φ ∘ₗ LinearMap.smulRightₗ ((zb Z).coord i))
  refine ⟨c, fun f ↦ ?_⟩
  have e : f = ∑ i, ((zb Z).coord i).smulRight (f (zb Z i)) := by
    refine LinearMap.ext fun x ↦ ?_
    conv_lhs => rw [← (zb Z).sum_repr x, map_sum]
    simp
  conv_lhs => rw [e, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hc i _

theorem sum_ob_rep (x : Mat Z.n (AlgebraicClosure ℚ)) :
    ∑ i, (Z.φ (dual Z i) * x).trace • Z.φ (zb Z i) = x := by
  obtain ⟨w, rfl⟩ := (extendHom_bijective Z.rank Z.φ).2 x
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, Matrix.mul_add, Matrix.trace_add, add_smul,
      Finset.sum_add_distrib, ha, hb]
  | tmul r d =>
    conv_rhs => rw [extendHom_tmul, ← (zb Z).sum_repr d]
    simp only [extendHom_tmul, Matrix.mul_smul, Matrix.trace_smul, ← map_mul, trace_rep,
      trd_dual, map_sum, map_smul, Finset.smul_sum, smul_eq_mul, mul_smul, algebraMap_smul]

theorem pr_rep (x : Z.D) : Z.φ (pr x) = prM (Z.φ x) := by
  rw [pr, prM, map_sub, map_smul, map_smul, map_one, trace_rep, algebraMap_smul,
    ← algebraMap_smul (AlgebraicClosure ℚ) (Z.n : ℚ), map_natCast]

/-- `F` extends `f` along the splitting. -/
def ExtE (f : Module.End ℚ Z.D) (F : Module.End (AlgebraicClosure ℚ) (Mat Z.n (AlgebraicClosure ℚ))) :
    Prop := ∀ x, F (Z.φ x) = Z.φ (f x)

variable (Z) in
/-- The scalar extension of `cjSpan`. -/
def cjSpanK : Submodule (AlgebraicClosure ℚ)
    (Module.End (AlgebraicClosure ℚ) (Mat Z.n (AlgebraicClosure ℚ))) :=
  Submodule.span _ {F | ∃ f ∈ cjSpan Z, ExtE f F}

theorem mul_mem_cjSpanK {F G : Module.End (AlgebraicClosure ℚ) (Mat Z.n (AlgebraicClosure ℚ))}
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

theorem adE_mem_cjSpanK (y : Mat Z.n (AlgebraicClosure ℚ)) :
    (adE y : Module.End (AlgebraicClosure ℚ) _) ∈ cjSpanK Z := by
  change adL y ∈ cjSpanK Z
  rw [← sum_ob_rep (Z := Z) y, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, adE_mem (zb Z i), fun x ↦ by
    change br _ _ = Z.φ (br _ _)
    simp [br]⟩)

/-- **Rank one maps are combinations of conjugations.** -/
theorem r1_mem (a b : Z.D) : r1 (pr a) (pr b) ∈ cjSpan Z := by
  by_contra hn
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨c, hc⟩ := exists_dual_end φ
  let ρ := Z.φ
  let Φ : Module.End (AlgebraicClosure ℚ) (Mat Z.n (AlgebraicClosure ℚ)) →ₗ[AlgebraicClosure ℚ]
      AlgebraicClosure ℚ :=
    ∑ i, Matrix.traceLinearMap (Fin Z.n) _ _ ∘ₗ LinearMap.mulLeft _ (ρ (c i)) ∘ₗ
      LinearMap.applyₗ (ρ (zb Z i))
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
  have h1 : (1 : Module.End (AlgebraicClosure ℚ) (Mat Z.n (AlgebraicClosure ℚ))) ∈ cjSpanK Z :=
    Submodule.subset_span ⟨1, one_mem_cjSpan, fun _ ↦ rfl⟩
  have h2 : Φ (r1M (prM (ρ a)) (prM (ρ b))) = 0 := hle (r1M_mem (i := ⟨0, by have := Z.five_le; omega⟩)
    (j := ⟨1, by have := Z.five_le; omega⟩) (by simp) (cjSpanK Z) h1
    (fun y f hf ↦ mul_mem_cjSpanK (adE_mem_cjSpanK y) hf)
    (fun y f hf ↦ mul_mem_cjSpanK hf (adE_mem_cjSpanK y)) _ _)
  rw [hΦ (r1 (pr a) (pr b)) _ fun x ↦ by
    rw [r1M_apply, r1_apply, ← pr_rep, ← pr_rep, ← map_mul, trace_rep, map_smul,
      algebraMap_smul]] at h2
  exact hφ ((map_eq_zero _).1 h2)

/-! ## A fixed finite family -/

/-- `pr` as a linear map. -/
def prL : Module.End ℚ Z.D := (Z.n : ℚ) • LinearMap.id - trd.smulRight 1

theorem prL_apply (x : Z.D) : prL x = pr x := rfl

theorem trd_pr_mul (a x : Z.D) : trd (pr a * x) = trd (a * pr x) := by
  simp only [pr, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub,
    map_smul, smul_eq_mul]; ring

theorem trd_pr (x : Z.D) : trd (pr x) = 0 := by simp [pr]; ring

theorem pr_pr (x : Z.D) : pr (pr x) = (Z.n : ℚ) • pr x := by
  conv_lhs => rw [pr, trd_pr, zero_smul, sub_zero]

theorem sum_pr (x : Z.D) : ∑ l, (zb Z).repr x l • pr (zb Z l) = pr x := by
  conv_rhs => rw [← (zb Z).sum_repr x, ← prL_apply, map_sum]
  simp [prL_apply]

/-- The rank one maps in the basis of the order. -/
def rk (k l : Ix Z) : Module.End ℚ Z.D := r1 (pr (dual Z k)) (pr (zb Z l))

theorem rk_apply (k l : Ix Z) (x : Z.D) :
    rk k l x = (zb Z).repr (pr x) k • pr (zb Z l) := by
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
theorem exists_family : ∃ (N d : ℕ) (c : Fin N → Z.D) (z : Ix Z → Ix Z → Fin N → ℤ),
    d ≠ 0 ∧ (∀ i, c i ≠ 0) ∧
      ∀ k l (x : Z.D), ∑ i, (z k l i : ℚ) • cj (c i) x = (d : ℚ) • rk k l x := by
  obtain ⟨f, hf, hfe, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {f : Module.End ℚ Z.D | ∃ c : Z.D, c ≠ 0 ∧ cj c = f}
  choose c hc hcf using hf
  have : ∀ k l, ∃ q : Fin _ → ℚ, ∑ i, q i • f i = rk (Z := Z) k l := fun k l ↦
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (by rw [hfe]; exact r1_mem _ _)
  choose q hq using this
  obtain ⟨d, hd, z, hz⟩ := exists_int_mult fun p : Ix Z × Ix Z × Fin _ ↦ q p.1 p.2.1 p.2.2
  refine ⟨_, d, c, fun k l i ↦ z (k, l, i), hd, hc, fun k l x ↦ ?_⟩
  rw [← hq]
  simp only [hz, hcf, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, mul_smul]

end

end LayerPart.Ap
