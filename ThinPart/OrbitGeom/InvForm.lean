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

public import ThinPart.OrbitGeom.LieBasic

@[expose] public section

set_option linter.all false

/-!
# Inner products invariant under a compact subgroup

A compact subgroup `K` of a group of real matrices preserves a positive definite symmetric
bilinear form. For `x` in the Lie algebra of `K`, `ad x` is skew for this form. Consequently,
for an invariant metric `Q`, the symmetric part of `ad x` is controlled by `√(Q(x, x))`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OrbitGeom

open Matrix Finset ThinPart MeasureTheory Filter Topology

variable {n : ℕ}

/-! ### Forms given by matrices -/

theorem form_add_left (M : Mat n ℝ) (x y z : Vec n ℝ) : form M (x + y) z = form M x z + form M y z :=
  add_dotProduct _ _ _

theorem form_add_right (M : Mat n ℝ) (x y z : Vec n ℝ) :
    form M x (y + z) = form M x y + form M x z := by
  simp [form, mulVec_add]

theorem form_smul_left (M : Mat n ℝ) (r : ℝ) (x y : Vec n ℝ) : form M (r • x) y = r * form M x y :=
  smul_dotProduct _ _ _

theorem form_smul_right (M : Mat n ℝ) (r : ℝ) (x y : Vec n ℝ) :
    form M x (r • y) = r * form M x y := by
  simp [form, mulVec_smul]

theorem form_neg_left (M : Mat n ℝ) (x y : Vec n ℝ) : form M (-x) y = -form M x y :=
  neg_dotProduct _ _

theorem form_neg_right (M : Mat n ℝ) (x y : Vec n ℝ) : form M x (-y) = -form M x y := by
  simp [form, mulVec_neg]

theorem form_zero_left (M : Mat n ℝ) (x : Vec n ℝ) : form M 0 x = 0 := zero_dotProduct _

theorem form_zero_right (M : Mat n ℝ) (x : Vec n ℝ) : form M x 0 = 0 := by simp [form]

theorem form_transpose (M : Mat n ℝ) (x y : Vec n ℝ) : form Mᵀ x y = form M y x := by
  rw [form, form, mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

theorem form_comm {M : Mat n ℝ} (hM : Mᵀ = M) (x y : Vec n ℝ) : form M x y = form M y x := by
  rw [← form_transpose, hM]

theorem form_mul (A B : Mat n ℝ) (x y : Vec n ℝ) : form (A * B) x y = form A x (B *ᵥ y) := by
  rw [form, form, mulVec_mulVec]

theorem form_transpose_mul (A B : Mat n ℝ) (x y : Vec n ℝ) :
    form (Aᵀ * B) x y = form B (A *ᵥ x) y := by
  rw [form_mul, form_transpose, form, form, dotProduct_comm]

theorem form_add (A B : Mat n ℝ) (x y : Vec n ℝ) : form (A + B) x y = form A x y + form B x y := by
  simp [form, add_mulVec]

theorem form_eq_sum (M : Mat n ℝ) (x y : Vec n ℝ) :
    form M x y = ∑ i, ∑ j, M i j * (x i * y j) := by
  simp only [form, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem form_single (M : Mat n ℝ) (i j : Fin n) : form M (Pi.single i 1) (Pi.single j 1) = M i j := by
  simp [form]

theorem abs_form_le (M : Mat n ℝ) (x y : Vec n ℝ) :
    |form M x y| ≤ (∑ i, ∑ j, |M i j|) * ‖x‖ * ‖y‖ := by
  rw [form_eq_sum, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y j)
    (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

theorem continuous_form (M : Mat n ℝ) : Continuous fun p : Vec n ℝ × Vec n ℝ => form M p.1 p.2 :=
  continuous_fst.dotProduct (continuous_const.matrix_mulVec continuous_snd)

theorem continuous_form_self (M : Mat n ℝ) : Continuous fun x : Vec n ℝ => form M x x :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

theorem form_smul_self (M : Mat n ℝ) (r : ℝ) (x : Vec n ℝ) :
    form M (r • x) (r • x) = r ^ 2 * form M x x := by
  rw [form_smul_left, form_smul_right]; ring

/-! ### Domination of homogeneous functions -/

/-- If `q` is continuous, nonnegative and homogeneous of degree two, and vanishes on a subspace
`W` only at `0`, then `‖x‖² ≤ C q x` on `W`. -/
theorem exists_sq_norm_le {W : Submodule ℝ (Vec n ℝ)} {q : Vec n ℝ → ℝ} (hq : Continuous q)
    (hhom : ∀ (r : ℝ) x, q (r • x) = r ^ 2 * q x) (hpos : ∀ x ∈ W, x ≠ 0 → 0 < q x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ W, ‖x‖ ^ 2 ≤ C * q x := by
  set S : Set (Vec n ℝ) := (W : Set (Vec n ℝ)) ∩ Metric.sphere 0 1
  have hS : IsCompact S := (isCompact_sphere _ _).inter_left W.isClosed_of_finiteDimensional
  have key : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ q x := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn h hq.continuousOn
    refine ⟨q x, hpos x hx.1 ?_, hmin⟩
    rintro rfl; simp [S] at hx
  obtain ⟨m, hm, hle⟩ := key
  refine ⟨1 / m, by positivity, fun x hx => ?_⟩
  by_cases h0 : x = 0
  · have := hhom 0 0; simp at this; simp [h0, this]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 h0
  have := hle (‖x‖⁻¹ • x) ⟨W.smul_mem _ hx, by simp [norm_smul, hn.ne']⟩
  rw [hhom] at this
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hm]
  have := mul_le_mul_of_nonneg_left this (sq_nonneg ‖x‖)
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul] at this

/-- For a positive semidefinite symmetric form, isotropic vectors lie in the kernel. -/
theorem form_eq_zero_of_self {Q : Mat n ℝ} (hs : Qᵀ = Q) (hnn : ∀ x, 0 ≤ form Q x x)
    {z : Vec n ℝ} (hz : form Q z z = 0) (x : Vec n ℝ) : form Q z x = 0 := by
  by_contra h
  set a := form Q z x
  set b := form Q x x
  have hb : 0 ≤ b := hnn x
  have ha : 0 < a ^ 2 := by positivity
  have := hnn (x + (-(b + 1) / a) • z)
  rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
    form_smul_right, form_smul_right, hz, form_comm hs x z] at this
  change 0 ≤ b + _ * a + (_ * a + _ * (_ * 0)) at this
  have e : -(b + 1) / a * a = -(b + 1) := div_mul_cancel₀ _ h
  nlinarith

/-- A linear map vanishing on the kernel of a positive semidefinite form `Q` is dominated by
`Q`. -/
theorem exists_domination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Vec n ℝ →ₗ[ℝ] E) {Q : Mat n ℝ} (hs : Qᵀ = Q) (hnn : ∀ x, 0 ≤ form Q x x)
    (hker : ∀ x, form Q x x = 0 → L x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖L x‖ ^ 2 ≤ C * form Q x x := by
  let Z : Submodule ℝ (Vec n ℝ) :=
    { carrier := {z | form Q z z = 0}
      add_mem' := fun {a b} ha hb => by
        change form Q (a + b) (a + b) = 0
        rw [form_add_left, form_eq_zero_of_self hs hnn ha, form_eq_zero_of_self hs hnn hb,
          add_zero]
      zero_mem' := form_zero_left _ _
      smul_mem' := fun r z hz => by
        change form Q (r • z) (r • z) = 0
        rw [form_smul_self, show form Q z z = 0 from hz, mul_zero] }
  obtain ⟨W, hW⟩ := Z.exists_isCompl
  obtain ⟨C, hC, hle⟩ := exists_sq_norm_le (W := W) (continuous_form_self Q) (form_smul_self Q)
    fun x hx h0 => (hnn x).lt_of_ne fun h => h0 ((Submodule.disjoint_def.1 hW.disjoint) x h.symm hx)
  obtain ⟨D, hD, hDL⟩ := (L.toContinuousLinearMap).bound
  refine ⟨D ^ 2 * C, by positivity, fun x => ?_⟩
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top (x := x))
  have hz' : form Q z z = 0 := hz
  have h1 := form_eq_zero_of_self hs hnn hz'
  rw [map_add, hker z hz', zero_add, form_add_left, h1, zero_add, form_add_right,
    form_comm hs w z, h1, zero_add, mul_assoc]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hDL w) 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hle w hw) (sq_nonneg _))

/-! ### Invariant inner products -/

/-- `M` is the Gram matrix of an inner product invariant under `K`. -/
structure IsInvInner {G : Subgroup (GL (Fin n) ℝ)} (K : Subgroup G) (M : Mat n ℝ) : Prop where
  symm : Mᵀ = M
  pos : ∀ x, x ≠ 0 → 0 < form M x x
  inv : ∀ g ∈ K, ∀ x y, form M (mat g *ᵥ x) (mat g *ᵥ y) = form M x y

theorem dot_self_nonneg (x : Vec n ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _

theorem dot_self_pos {x : Vec n ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  (dot_self_nonneg x).lt_of_ne fun h => hx (dotProduct_self_eq_zero.1 h.symm)

/-- A compact group of matrices preserves an inner product. -/
theorem exists_isInvInner {G : Subgroup (GL (Fin n) ℝ)} {K : Subgroup G}
    (hK : IsCompact (K : Set G)) : ∃ M, IsInvInner K M := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let ν : Measure K := Measure.haarMeasure ⊤
  let A : K → Mat n ℝ := fun k => mat ((k⁻¹ : K) : G)
  have hA : Continuous A :=
    Units.continuous_val.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_inv))
  let f : Vec n ℝ → Vec n ℝ → K → ℝ := fun x y k => (A k *ᵥ x) ⬝ᵥ (A k *ᵥ y)
  have hf : ∀ x y, Continuous (f x y) := fun x y =>
    (hA.matrix_mulVec continuous_const).dotProduct (hA.matrix_mulVec continuous_const)
  have hi : ∀ x y, Integrable (f x y) ν := fun x y =>
    (hf x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let M : Mat n ℝ := Matrix.of fun i j => ∫ k, f (Pi.single i 1) (Pi.single j 1) k ∂ν
  have hM : ∀ x y, form M x y = ∫ k, f x y k ∂ν := fun x y => by
    have e : ∀ k, f x y k = ∑ i, ∑ j, f (Pi.single i 1) (Pi.single j 1) k * (x i * y j) :=
      fun k => by
        have : ∀ a b, f a b k = form ((A k)ᵀ * A k) a b := fun a b => by
          rw [form_transpose_mul]; rfl
        simp only [this, form_single]
        exact form_eq_sum _ _ _
    simp only [e]
    rw [form_eq_sum, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hi _ _).mul_const _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hi _ _).mul_const _]
    exact sum_congr rfl fun j _ => (integral_mul_const _ _).symm
  refine ⟨M, ?_, fun x hx => ?_, fun g hg x y => ?_⟩
  · ext i j; simp only [M, transpose_apply, of_apply, f, dotProduct_comm (A _ *ᵥ Pi.single j 1)]
  · rw [hM]
    refine (hf x x).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun k => dot_self_nonneg _) (x := 1) ?_
    simpa [f, A, mat] using (dot_self_pos hx).ne'
  · rw [hM, hM, ← integral_mul_left_eq_self (f x y) (⟨g⁻¹, K.inv_mem hg⟩ : K)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have : A ((⟨g⁻¹, K.inv_mem hg⟩ : K) * k) = A k * mat g := by
      simp only [A, _root_.mul_inv_rev]; rfl
    simp only [f, this, mulVec_mulVec]

/-! ### Derivatives -/

theorem hasDerivWithinAt_dot {u v : ℝ → Vec n ℝ} {u' v' : Vec n ℝ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun t => u t ⬝ᵥ v t) (u' ⬝ᵥ v t + u t ⬝ᵥ v') s t := by
  rw [dotProduct, dotProduct, ← sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ =>
    (hasDerivWithinAt_pi.1 hu i).mul (hasDerivWithinAt_pi.1 hv i)

/-- A linear map on vectors, applied to a differentiable curve. -/
theorem hasDerivWithinAt_lin {m : ℕ} (L : Vec n ℝ →ₗ[ℝ] Vec m ℝ) {u : ℝ → Vec n ℝ}
    {u' : Vec n ℝ} {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun t => L (u t)) (L u') s t :=
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hu

theorem hasDerivWithinAt_form (M : Mat n ℝ) {u v : ℝ → Vec n ℝ} {u' v' : Vec n ℝ} {s : Set ℝ}
    {t : ℝ} (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun t => form M (u t) (v t)) (form M u' (v t) + form M (u t) v') s t :=
  hasDerivWithinAt_dot hu (hasDerivWithinAt_lin M.mulVecLin hv)

/-- The curve `t ↦ exp (t A) u`. -/
theorem hasDerivAt_exp_mulVec (A : Mat n ℝ) (u : Vec n ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ u)
      ((NormedSpace.exp (t • A) * A) *ᵥ u) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  let L : Mat n ℝ →ₗ[ℝ] ℝ := LinearMap.proj i ∘ₗ (mulVecBilin ℝ ℝ).flip u
  open scoped Matrix.Norms.Operator in
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)

variable {c : Bracket n ℝ} {K : Subgroup (AdjointGroup c)} {M Q : Mat n ℝ}

theorem IsInvInner.nonneg (hM : IsInvInner K M) (x : Vec n ℝ) : 0 ≤ form M x x := by
  by_cases hx : x = 0
  · simp [hx, form_zero_left]
  · exact (hM.pos x hx).le

/-- Elements of the Lie algebra of `K` are skew for an invariant inner product. -/
theorem IsInvInner.skew (hM : IsInvInner K M) {x : Vec n ℝ} (hx : x ∈ lieAlg c K)
    (u v : Vec n ℝ) : form M (ad c x *ᵥ u) v + form M u (ad c x *ᵥ v) = 0 := by
  have h := hasDerivWithinAt_form M (s := Set.univ) (hasDerivAt_exp_mulVec (ad c x) u 0).hasDerivWithinAt
    (hasDerivAt_exp_mulVec (ad c x) v 0).hasDerivWithinAt
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, one_mulVec] at h
  have e : (fun t : ℝ => form M (NormedSpace.exp (t • ad c x) *ᵥ u)
      (NormedSpace.exp (t • ad c x) *ᵥ v)) = fun _ => form M u v := funext fun t => by
    obtain ⟨g, hg, hgx⟩ := hx t
    rw [← ad_smul, ← hgx, hM.inv g hg]
  rw [e] at h
  exact (hasDerivWithinAt_univ.1 h).unique (hasDerivAt_const _ _)

/-- The symmetric part of `ad x` for the form `M`. -/
def symPart (c : Bracket n ℝ) (M : Mat n ℝ) : Vec n ℝ →ₗ[ℝ] Mat n ℝ where
  toFun x := (ad c x)ᵀ * M + M * ad c x
  map_add' x y := by
    simp only [ad_add, transpose_add, add_mul, mul_add]
    abel
  map_smul' r x := by
    simp only [ad_smul, transpose_smul, smul_mul_assoc, mul_smul_comm, RingHom.id_apply]
    exact (smul_add r _ _).symm

theorem form_symPart (c : Bracket n ℝ) (M : Mat n ℝ) (x u v : Vec n ℝ) :
    form M (ad c x *ᵥ u) v + form M u (ad c x *ᵥ v) = form (symPart c M x) u v := by
  change _ = form ((ad c x)ᵀ * M + M * ad c x) u v
  rw [form_add, form_transpose_mul, form_mul]

theorem IsInvInner.exists_le (hM : IsInvInner K M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ^ 2 ≤ C * form M x x :=
  (exists_sq_norm_le (W := ⊤) (continuous_form_self M) (form_smul_self M)
    fun x _ => hM.pos x).imp fun _ h => ⟨h.1, fun x => h.2 x trivial⟩

/-- The growth rate of an invariant inner product along `ad x` is controlled by an invariant
metric. -/
theorem IsInvInner.exists_rate_le (hM : IsInvInner K M) (hQ : IsInvMetric c K Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x u, |form M (ad c x *ᵥ u) u + form M u (ad c x *ᵥ u)| ≤
      C * Real.sqrt (form Q x x) * form M u u := by
  let L : Vec n ℝ →ₗ[ℝ] (Fin n × Fin n → ℝ) :=
    { toFun := fun x p => symPart c M x p.1 p.2
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => by rw [map_smul]; rfl }
  obtain ⟨C, hC, hle⟩ := exists_domination L hQ.symm hQ.nonneg fun x hx => by
    ext ⟨i, j⟩
    have := hM.skew ((hQ.ker x).1 hx) (Pi.single i 1) (Pi.single j 1)
    rwa [form_symPart, form_single] at this
  obtain ⟨D, hD, hDle⟩ := hM.exists_le
  refine ⟨(n * n + 1) * Real.sqrt C * D, by positivity, fun x u => ?_⟩
  rw [form_symPart]
  set S : Mat n ℝ := symPart c M x
  have hS : ∑ i, ∑ j, |S i j| ≤ (n * n + 1) * ‖L x‖ := by
    calc ∑ i, ∑ j, |S i j| ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖L x‖ :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => norm_le_pi_norm (L x) (i, j)
      _ ≤ _ := by simp; nlinarith [norm_nonneg (L x)]
  have h1 : ‖L x‖ ≤ Real.sqrt C * Real.sqrt (form Q x x) := by
    rw [← Real.sqrt_mul hC.le]; exact Real.le_sqrt_of_sq_le (hle x)
  have := hM.nonneg u
  calc |form S u u| ≤ (∑ i, ∑ j, |S i j|) * ‖u‖ * ‖u‖ := abs_form_le S u u
    _ = (∑ i, ∑ j, |S i j|) * ‖u‖ ^ 2 := by ring
    _ ≤ ((n * n + 1) * (Real.sqrt C * Real.sqrt (form Q x x))) * (D * form M u u) :=
        mul_le_mul (hS.trans (by gcongr)) (hDle u) (sq_nonneg _) (by positivity)
    _ = _ := by ring

end OrbitGeom
