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

public import ThinPart.Shared.Tor.Real

@[expose] public section

set_option linter.all false

/-!
# Finitely many components of the automorphism group

In coordinates minimizing the norm of the structure constants, the convexity of that norm
along one-parameter groups of positive diagonal matrices shows that every automorphism is an
orthogonal automorphism times an element of the identity component. Hence the adjoint group
has finite index in the automorphism group, and a fixed power of every automorphism over `k`
is realized in the adjoint group.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Cmp

open Matrix Finset ThinPart OrbitGeom

noncomputable section

variable {n : ℕ}

/-! ### Changes of basis -/

theorem chg_chg (g h g' h' : Mat n ℝ) (c : Bracket n ℝ) :
    chg g h (chg g' h' c) = chg (g * g') (h' * h) c :=
  br_ext fun x y => by simp only [br_chg, mulVec_mulVec]

theorem chg_one (c : Bracket n ℝ) : chg 1 1 c = c :=
  br_ext fun x y => by simp only [br_chg, one_mulVec]

theorem bdot_chg (g h : Mat n ℝ) (c d : Bracket n ℝ) :
    bdot (chg g h c) d = bdot c (chg gᵀ hᵀ d) := by
  have h0 : ∀ (A : Mat n ℝ) c d, bdot (sOut A c) d = bdot c (sOut Aᵀ d) := fun A c d =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_swap_adj A (c i j) (d i j)
  have h2 : ∀ (A : Mat n ℝ) c d, bdot (sIn2 A c) d = bdot c (sIn2 Aᵀ d) := fun A c d => by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_comm (f := fun j l => c i j l * sIn2 Aᵀ d i j l)]
    exact sum_congr rfl fun l _ => sum_swap_adj Aᵀ (fun j => c i j l) (fun j => d i j l)
  have h1 : ∀ (A : Mat n ℝ) c d, bdot (sIn1 A c) d = bdot c (sIn1 Aᵀ d) := fun A c d => by
    have e : ∀ f : Fin n → Fin n → Fin n → ℝ,
        ∑ i, ∑ j, ∑ l, f i j l = ∑ j, ∑ l, ∑ i, f i j l := fun f => by
      rw [sum_comm]; exact sum_congr rfl fun j _ => sum_comm
    rw [bdot, bdot, e fun i j l => sIn1 A c i j l * d i j l,
      e fun i j l => c i j l * sIn1 Aᵀ d i j l]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
      sum_swap_adj Aᵀ (fun i => c i j l) (fun i => d i j l)
  have e : sIn2 hᵀ (sIn1 hᵀ (sOut gᵀ d)) = chg gᵀ hᵀ d :=
    br_ext fun x y => by rw [br_chg, br_sIn2, br_sIn1, br_sOut]
  rw [← e, chg_eq, h0, h1, h2]

theorem bdot_orth {k : Mat n ℝ} (hk : kᵀ * k = 1) (c : Bracket n ℝ) :
    bdot (chg k kᵀ c) (chg k kᵀ c) = bdot c c := by
  rw [bdot_chg, transpose_transpose, chg_chg, hk, chg_one]

theorem chg_mem_borb {c d : Bracket n ℝ} (hd : d ∈ borb c) {g h : Mat n ℝ} (hg : g * h = 1)
    (hdet : g.det ^ 2 = 1) : chg g h d ∈ borb c := by
  obtain ⟨⟨g₀, hg₀, H⟩, hd⟩ := hd
  have hh := mul_eq_one_comm.1 hg
  have K := isHom_chg hh d
  refine ⟨⟨_, by rw [det_mul]; exact (IsUnit.of_mul_eq_one _ (by rw [← det_mul, hg, det_one])).mul hg₀,
    K.comp H⟩, ?_⟩
  rw [← hd, ← K.det_killingMat hg hh, hdet, mul_one]

theorem det_sq_orth {k : Mat n ℝ} (hk : kᵀ * k = 1) : k.det ^ 2 = 1 := by
  rw [sq]; nth_rw 1 [← det_transpose]; rw [← det_mul, hk, det_one]

/-! ### Diagonal flows -/

/-- The one-parameter group of diagonal matrices with weights `w`. -/
def fl (w : Fin n → ℝ) (t : ℝ) : Mat n ℝ := diagonal fun i => Real.exp (t * w i)

variable (w : Fin n → ℝ)

theorem fl_add (s t : ℝ) : fl w s * fl w t = fl w (s + t) := by
  rw [fl, fl, fl, diagonal_mul_diagonal]; congr 1; funext i; rw [← Real.exp_add]; ring_nf

theorem fl_zero : fl w 0 = 1 := by simp [fl]

theorem fl_tr (t : ℝ) : (fl w t)ᵀ = fl w t := diagonal_transpose _

theorem det_fl (t : ℝ) : (fl w t).det = Real.exp (t * ∑ i, w i) := by
  rw [fl, det_diagonal, ← Real.exp_sum, mul_sum]

theorem continuous_fl : Continuous (fl w) :=
  Continuous.matrix_diagonal (continuous_pi fun i => by fun_prop)

/-- The weight of an entry of a bracket. -/
def wt (p : Fin n × Fin n × Fin n) : ℝ := w p.2.2 - w p.1 - w p.2.1

theorem chg_fl (t : ℝ) (c : Bracket n ℝ) (i j l : Fin n) :
    chg (fl w t) (fl w (-t)) c i j l = Real.exp (t * wt w (i, j, l)) * c i j l := by
  simp only [chg_eq, sOut_apply, sIn1_apply, sIn2_apply, fl, diagonal_apply, ite_mul, zero_mul,
    sum_ite_eq, sum_ite_eq', mem_univ, if_true, wt]
  rw [show t * (w l - w i - w j) = t * w l + (-t * w i + -t * w j) by ring, Real.exp_add,
    Real.exp_add]; ring

/-- The squared norm along the flow. -/
def nf (c : Bracket n ℝ) (t : ℝ) : ℝ :=
  ∑ p : Fin n × Fin n × Fin n, (Real.exp (t * wt w p) * c p.1 p.2.1 p.2.2) ^ 2

theorem nf_eq (t : ℝ) (c : Bracket n ℝ) :
    nf w c t = bdot (chg (fl w t) (fl w (-t)) c) (chg (fl w t) (fl w (-t)) c) := by
  simp only [nf, bdot, chg_fl, Fintype.sum_prod_type, sq]

/-- Strict convexity: a flow returning to a minimum fixes the bracket. -/
theorem isHom_fl {c : Bracket n ℝ} (h1 : nf w c 0 ≤ nf w c 1) (h2 : nf w c 2 ≤ nf w c 0)
    (t : ℝ) : IsHom c c (fl w t) := by
  have hs : ∑ p : Fin n × Fin n × Fin n,
      ((Real.exp (wt w p) ^ 2 - 1) * c p.1 p.2.1 p.2.2) ^ 2 ≤ 0 := by
    have : ∑ p : Fin n × Fin n × Fin n, ((Real.exp (wt w p) ^ 2 - 1) * c p.1 p.2.1 p.2.2) ^ 2 =
        nf w c 0 + nf w c 2 - 2 * nf w c 1 := by
      rw [nf, nf, nf, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [zero_mul, Real.exp_zero, one_mul, two_mul, Real.exp_add]; ring
    linarith
  have hz := (sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _).1
    (le_antisymm hs (sum_nonneg fun p _ => sq_nonneg _))
  have e : chg (fl w t) (fl w (-t)) c = c := by
    funext i j l
    rw [chg_fl]
    rcases mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hz (i, j, l) (mem_univ _))) with h | h
    · have : wt w (i, j, l) = 0 := by
        rw [sub_eq_zero, sq, ← Real.exp_add, Real.exp_eq_one_iff] at h; linarith
      rw [this]; simp
    · rw [h, mul_zero]
  have := isHom_chg (g := fl w t) (h := fl w (-t)) (by rw [fl_add, neg_add_cancel, fl_zero]) c
  rwa [e] at this

/-! ### The polar decomposition -/

/-- Conjugation by `U`. -/
def cj (U V M : Mat n ℝ) : Mat n ℝ := U * M * V

theorem exists_fl {g h : Mat n ℝ} (hh : h * g = 1) (hdet : g.det ^ 2 = 1) :
    ∃ (U : Mat n ℝ) (w : Fin n → ℝ), Uᵀ * U = 1 ∧ ∑ i, w i = 0 ∧ gᵀ * g = cj U Uᵀ (fl w 4) := by
  have hinj : Function.Injective g.mulVec := fun x y e => by
    simpa [mulVec_mulVec, hh] using congrArg (h *ᵥ ·) e
  have hp := PosDef.conjTranspose_mul_self g hinj
  let U : Mat n ℝ := hp.1.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hp.1.eigenvectorUnitary
  let w : Fin n → ℝ := fun i => Real.log (hp.1.eigenvalues i) / 4
  have e : gᵀ * g = cj U Uᵀ (fl w 4) := by
    have := hp.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    have e2 : fl w 4 = diagonal hp.1.eigenvalues := by
      rw [fl]; congr 1; funext i
      simp only [w]; rw [mul_div_cancel₀ _ (by norm_num), Real.exp_log (hp.eigenvalues_pos i)]
    rw [e2]; exact this
  refine ⟨U, w, hU, ?_, e⟩
  have := congrArg det e
  rw [det_mul, det_transpose, ← sq, hdet, cj, det_mul, det_mul, det_transpose, det_fl,
    mul_right_comm, ← sq, det_sq_orth hU, one_mul, eq_comm, Real.exp_eq_one_iff] at this
  linarith

theorem cj_mul {U V : Mat n ℝ} (h : V * U = 1) (M N : Mat n ℝ) :
    cj U V M * cj U V N = cj U V (M * N) := by
  simp only [cj, Matrix.mul_assoc]; rw [← Matrix.mul_assoc V, h, Matrix.one_mul]

theorem cj_one {U V : Mat n ℝ} (h : U * V = 1) : cj U V 1 = 1 := by
  rw [cj, Matrix.mul_one, h]

theorem isHom_cj {c d : Bracket n ℝ} {U V M : Mat n ℝ} (H : IsHom c d U) (h1 : U * V = 1)
    (h2 : V * U = 1) (hM : IsHom c c M) : IsHom d d (cj U V M) :=
  H.comp hM |>.comp (H.inv h1 h2)

/-- **Polar decomposition** in minimal coordinates: every automorphism is an orthogonal
automorphism times the end of a path of automorphisms from `1`. -/
theorem exists_orth {c d : Bracket n ℝ} (hc : IsSemisimple c) (hd : d ∈ borb c)
    (hmin : ∀ e ∈ borb c, bdot d d ≤ bdot e e) {g h : Mat n ℝ} (hg : g * h = 1)
    (hh : h * g = 1) (H : IsHom d d g) :
    ∃ f : ℝ → Mat n ℝ, Continuous f ∧ f 0 = 1 ∧ (∀ t, f t * f (-t) = 1) ∧
      (∀ t, IsHom d d (f t)) ∧ (g * f 1)ᵀ * (g * f 1) = 1 := by
  have hdet : g.det ^ 2 = 1 := by
    have h0 : (killingMat d).det ≠ 0 := hd.2 ▸ hc.nondeg.ne_zero
    exact mul_left_cancel₀ h0 ((H.det_killingMat hg hh).trans (mul_one _).symm)
  obtain ⟨U, w, hU, hw, e⟩ := exists_fl hh hdet
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hfl : ∀ t, fl w t * fl w (-t) = 1 := fun t => by rw [fl_add, add_neg_cancel, fl_zero]
  have hR : ∀ s t, cj U Uᵀ (fl w s) * cj U Uᵀ (fl w t) = cj U Uᵀ (fl w (s + t)) := fun s t => by
    rw [cj_mul hU, fl_add]
  have htr : ∀ t, (cj U Uᵀ (fl w t))ᵀ = cj U Uᵀ (fl w t) := fun t => by
    simp only [cj, transpose_mul, transpose_transpose, fl_tr, Matrix.mul_assoc]
  have hk : (g * cj U Uᵀ (fl w (-2)))ᵀ * (g * cj U Uᵀ (fl w (-2))) = 1 := by
    rw [transpose_mul, htr, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, e, hR, hR, show (-2 + (4 + -2) : ℝ) = 0 by norm_num, fl_zero, cj_one hU']
  set E := chg Uᵀ U d with hE
  have hE0 : bdot E E = bdot d d := by
    have := bdot_orth (k := Uᵀ) (by rwa [transpose_transpose]) d
    rwa [transpose_transpose] at this
  have hEm : E ∈ borb c := chg_mem_borb hd hU (by rw [det_transpose, det_sq_orth hU])
  have hnf : ∀ t, nf w E t = bdot (chg (cj U Uᵀ (fl w t)) (cj U Uᵀ (fl w (-t))) d)
      (chg (cj U Uᵀ (fl w t)) (cj U Uᵀ (fl w (-t))) d) := fun t => by
    rw [nf_eq, ← bdot_orth hU, chg_chg, chg_chg]
    simp only [cj, Matrix.mul_assoc]
  have n0 : nf w E 0 = bdot d d := by rw [nf_eq, neg_zero, fl_zero, chg_one, hE0]
  have n1 : nf w E 0 ≤ nf w E 1 := by
    rw [n0, nf_eq]
    exact hmin _ (chg_mem_borb hEm (hfl 1) (by rw [det_fl, hw]; simp))
  have n2 : nf w E 2 ≤ nf w E 0 := by
    rw [n0, hnf]
    have a1 : (g * cj U Uᵀ (fl w (-2)))ᵀ * g = cj U Uᵀ (fl w 2) := by
      rw [transpose_mul, htr, Matrix.mul_assoc, e, hR]; norm_num
    have a2 : h * (g * cj U Uᵀ (fl w (-2))) = cj U Uᵀ (fl w (-2)) := by
      rw [← Matrix.mul_assoc, hh, Matrix.one_mul]
    have := bdot_orth (k := (g * cj U Uᵀ (fl w (-2)))ᵀ)
      (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hk) d
    rw [transpose_transpose] at this
    refine le_of_eq (Eq.trans ?_ this)
    have a3 : chg (cj U Uᵀ (fl w 2)) (cj U Uᵀ (fl w (-2))) d =
        chg (g * cj U Uᵀ (fl w (-2)))ᵀ (g * cj U Uᵀ (fl w (-2))) d := by
      rw [← a1, ← a2, ← chg_chg _ _ g h, ← H.eq_chg hg, a2]
    rw [a3]
  have hI : IsHom E d U := (isHom_chg hU' d).inv hU hU'
  refine ⟨fun t => cj U Uᵀ (fl w (-2 * t)), ?_, by simp only [mul_zero, fl_zero, cj_one hU'],
    fun t => by simp only [hR]; rw [show -2 * t + -2 * -t = 0 by ring, fl_zero, cj_one hU'],
    fun t => isHom_cj hI hU' hU (isHom_fl w n1 n2 _), by simpa only [mul_one] using hk⟩
  exact (continuous_const.matrix_mul ((continuous_fl w).comp
    (continuous_const.mul continuous_id))).matrix_mul continuous_const

/-! ### Finiteness -/

variable {c : Bracket n ℝ}

/-- The end of a path of automorphisms from `1` lies in the adjoint group. -/
theorem mem_of_path {f : ℝ → Mat n ℝ} (hf : Continuous f)
    (h0 : f 0 = 1) (hi : ∀ t, f t * f (-t) = 1) (hp : ∀ t, IsHom c c (f t)) :
    ∃ g : GL (Fin n) ℝ, (g : Mat n ℝ) = f 1 ∧ g ∈ AdjointGroup c := by
  let γ : ℝ → GL (Fin n) ℝ := fun t => ⟨f t, f (-t), hi t, mul_eq_one_comm.1 (hi t)⟩
  have hγ : Continuous γ := Units.continuous_iff.2 ⟨hf, hf.comp continuous_neg⟩
  exact ⟨γ 1, rfl, mem_adjointGroup.2 (subset_component (isPreconnected_range hγ)
    ⟨0, Units.ext h0⟩ (by rintro _ ⟨t, rfl⟩; exact hp t) ⟨1, rfl⟩)⟩

theorem entLe_orth {k : Mat n ℝ} (hk : kᵀ * k = 1) : EntLe k 1 := fun i j => by
  have e : ∑ l, k l j * k l j = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hk j) j
  have : k i j * k i j ≤ 1 := e ▸ single_le_sum (f := fun l => k l j * k l j)
    (fun _ _ => mul_self_nonneg _) (mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.2 this

theorem exists_entLe (A : Mat n ℝ) : ∃ b, 0 ≤ b ∧ EntLe A b :=
  ⟨∑ i, ∑ j, |A i j|, by positivity, fun i j =>
    (single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, |A i j|) (fun _ _ => by positivity) (mem_univ i))⟩

/-- Every coset of the adjoint group has a representative of bounded size. -/
theorem exists_bdd_rep (hc : IsSemisimple c) : ∃ b : ℝ, ∀ g ∈ OrbitGeom.autGroup c,
    ∃ k ∈ OrbitGeom.autGroup c, g⁻¹ * k ∈ AdjointGroup c ∧ EntLe (k : Mat n ℝ) b ∧
      EntLe ((k⁻¹ : GL (Fin n) ℝ) : Mat n ℝ) b := by
  obtain ⟨d, hd, hmin⟩ := exists_min_bdot (isClosed_borb hc) (self_mem_borb c)
  obtain ⟨P, hP, H⟩ := hd.1
  have h1 := mul_nonsing_inv _ hP
  have h2 := nonsing_inv_mul _ hP
  obtain ⟨b₁, -, hb₁⟩ := exists_entLe P⁻¹
  obtain ⟨b₂, -, hb₂⟩ := exists_entLe P
  refine ⟨n * (n * (b₁ * 1) * b₂), fun g hg => ?_⟩
  have hg' : IsHom c c (g : Mat n ℝ) := hg
  obtain ⟨f, hf, h0, hfi, hfp, hk⟩ := exists_orth hc hd hmin
    (h := cj P P⁻¹ ((g⁻¹ : GL (Fin n) ℝ) : Mat n ℝ))
    (by rw [cj_mul h2, Units.mul_inv, cj_one h1]) (by rw [cj_mul h2, Units.inv_mul, cj_one h1])
    (isHom_cj H h1 h2 hg')
  obtain ⟨u, hu, hu'⟩ := mem_of_path (f := fun t => cj P⁻¹ P (f t))
    ((continuous_const.matrix_mul hf).matrix_mul continuous_const)
    (by simp only [h0, cj_one h2]) (fun t => by simp only [cj_mul h1, hfi, cj_one h2])
    fun t => isHom_cj (H.inv h1 h2) h2 h1 (hfp t)
  set k := cj P P⁻¹ (g : Mat n ℝ) * f 1 with hkdef
  have ek : ((g * u : GL (Fin n) ℝ) : Mat n ℝ) = cj P⁻¹ P k := by
    rw [Units.val_mul, hu, hkdef, ← cj_mul h1]
    congr 1; simp only [cj, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have ek' : (((g * u)⁻¹ : GL (Fin n) ℝ) : Mat n ℝ) = cj P⁻¹ P kᵀ := by
    refine Units.inv_eq_of_mul_eq_one_left ?_
    rw [ek, cj_mul h1, hk, cj_one h2]
  refine ⟨g * u, mul_mem hg (adjointGroup_le hu'), by rwa [inv_mul_cancel_left], ?_, ?_⟩
  · rw [ek]; exact (hb₁.mul (entLe_orth hk)).mul hb₂
  · rw [ek']
    exact (hb₁.mul (entLe_orth (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hk))).mul hb₂

/-- **The adjoint group has finite index in the automorphism group.** -/
theorem finite_cosets (hc : IsSemisimple c) :
    Finite (OrbitGeom.autGroup c ⧸ (AdjointGroup c).subgroupOf (OrbitGeom.autGroup c)) := by
  classical
  obtain ⟨b, hb⟩ := exists_bdd_rep hc
  obtain ⟨C, -, hC⟩ := exists_card_cosets_le hc
  choose k hk hk' hkb hkb' using fun g : OrbitGeom.autGroup c => hb g g.2
  by_contra hinf
  have := not_finite_iff_infinite.1 hinf
  obtain ⟨S, -, hS⟩ := Set.infinite_univ.exists_subset_card_eq
    (s := (Set.univ : Set (OrbitGeom.autGroup c ⧸ (AdjointGroup c).subgroupOf
      (OrbitGeom.autGroup c)))) (⌈Real.exp (C * (max b 0 + 1))⌉₊ + 1)
  have hle : b ≤ Real.exp (max b 0) :=
    (le_max_left b 0).trans (by linarith [Real.add_one_le_exp (max b 0)])
  have := hC S (fun q => k q.out) (max b 0) 1 (le_max_right _ _) zero_le_one
    (fun q _ => ⟨hk _, (hkb _).mono hle, (hkb' _).mono hle⟩) fun T _ hT => by
      rw [Nat.cast_le_one, card_le_one]
      intro q hq q' hq'
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have := mul_mem (mul_mem (hk' q.out) (hT q hq q' hq')) (inv_mem (hk' q'.out))
      simpa [mul_assoc] using this
  rw [hS, one_mul] at this
  push_cast at this
  linarith [Nat.le_ceil (Real.exp (C * (max b 0 + 1)))]

/-- **A uniform exponent** for the components of the automorphism group. -/
theorem exists_pow_mem (hc : IsSemisimple c) : ∃ e : ℕ, 0 < e ∧
    ∀ g ∈ OrbitGeom.autGroup c, g ^ e ∈ AdjointGroup c := by
  have := finite_cosets hc
  set N := (AdjointGroup c).subgroupOf (OrbitGeom.autGroup c)
  have : N.Normal := ⟨fun x hx g => conj_mem_adjointGroup g.2 hx⟩
  exact ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun g hg =>
    N.pow_index_mem ⟨g, hg⟩⟩

end

end GapTheory.Cmp

/-- **Uniform exponent.** A fixed power of every automorphism over `k` is realized in `G`. -/
theorem GapTheory.exists_pow_mem_rlz (A : Shared.Amb) : ∃ e : ℕ, 0 < e ∧
    ∀ (P : Shared.Arith A), ∀ g ∈ LieArith.autGroup P.ck, g ^ e ∈ Shared.Tor.rlz P := by
  obtain ⟨e, he, h⟩ := GapTheory.Cmp.exists_pow_mem A.adm.2.1
  refine ⟨e, he, fun P g hg => ⟨pow_mem hg e, ?_⟩⟩
  change Units.map _ (g ^ e) ∈ ThinPart.AdjointGroup A.c
  rw [map_pow]
  exact h _ (OrbitGeom.preserves_real P.pr hg)
