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

public import TernaryKernel.Bridge.Lat

/-!
# The adelic algebra `A_S ⊗ K` in coordinates
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.Br

open TernaryKernel NumberField TensorProduct Filter Topology
open CoreLib (QA cjQ mapQ gram SUq Setup OrderApi map_gram mapSU)
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K} {J : Mat K} {p : Place}
  {S : Finset Place} {δ : ℕ}

/-- A ring map out of a field of characteristic zero as a `ℚ`-algebra map. -/
def algOf {R : Type} [CommRing R] [Algebra ℚ R] (f : K →+* R) : K →ₐ[ℚ] R :=
  { f with commutes' := fun q => RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ K))
      (algebraMap ℚ R)) q }

/-- `A_S ⊗ K → A_S[√-δ]`. -/
def toQ (φ : K ≃+* QA ℚ δ) (S : Finset Place) : KA K S →ₐ[Adeles S] QA (Adeles S) δ :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (algOf ((mapQ (algebraMap ℚ (Adeles S))).comp φ.toRingHom)) fun _ _ => .all _ _

theorem toQ_tmul (φ : K ≃+* QA ℚ δ) (a : Adeles S) (x : K) :
    toQ φ S (a ⊗ₜ x) = algebraMap (Adeles S) _ a * mapQ (algebraMap ℚ (Adeles S)) (φ x) := rfl

theorem toQ_incl (φ : K ≃+* QA ℚ δ) (x : K) :
    toQ φ S (incl S x) = mapQ (algebraMap ℚ (Adeles S)) (φ x) := by
  change toQ φ S (1 ⊗ₜ x) = _
  rw [toQ_tmul, map_one, one_mul]

/-- The inverse map. -/
def ofQ (φ : K ≃+* QA ℚ δ) (y : QA (Adeles S) δ) : KA K S :=
  y.re • (1 : KA K S) + y.im • incl S (φ.symm ⟨0, 1⟩)

theorem toQ_ofQ (φ : K ≃+* QA ℚ δ) (y : QA (Adeles S) δ) : toQ φ S (ofQ φ y) = y := by
  rw [ofQ, map_add, map_smul, map_smul, map_one, toQ_incl, RingEquiv.apply_symm_apply]
  refine QuadraticAlgebra.ext ?_ ?_
  · change y.re * 1 + (y.im * algebraMap ℚ (Adeles S) 0) = _
    simp
  · change y.re * 0 + (y.im * algebraMap ℚ (Adeles S) 1) = _
    simp

theorem qa_decomp (y : QA ℚ δ) : y = y.re • (1 : QA ℚ δ) + y.im • (⟨0, 1⟩ : QA ℚ δ) := by
  refine QuadraticAlgebra.ext ?_ ?_
  · change _ = y.re * 1 + y.im * 0; ring
  · change _ = y.re * 0 + y.im * 1; ring

theorem smul_tmul_eq (a : Adeles S) (q : ℚ) (x : K) :
    (a * algebraMap ℚ (Adeles S) q) • ((1 : Adeles S) ⊗ₜ[ℚ] x : KA K S) = a ⊗ₜ (q • x) := by
  rw [smul_tmul', smul_eq_mul, mul_one, mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]

theorem ofQ_toQ (φ : K ≃+* QA ℚ δ) (x : KA K S) : ofQ φ (toQ φ S x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨y, rfl⟩ := φ.symm.surjective x
    rw [toQ_tmul, RingEquiv.apply_symm_apply]
    have e1 : (algebraMap (Adeles S) (QA (Adeles S) δ) a *
        mapQ (algebraMap ℚ (Adeles S)) y).re = a * algebraMap ℚ _ y.re := by
      rw [re_mul']; change a * _ - _ * (0 * _) = _; rw [mq_re]; ring
    have e2 : (algebraMap (Adeles S) (QA (Adeles S) δ) a *
        mapQ (algebraMap ℚ (Adeles S)) y).im = a * algebraMap ℚ _ y.im := by
      rw [im_mul']; change a * _ + 0 * _ = _; rw [mq_im]; ring
    rw [ofQ, e1, e2]
    conv_rhs => rw [qa_decomp y, map_add, map_rat_smul, map_rat_smul, map_one, tmul_add]
    congr 1
    · exact smul_tmul_eq a _ _
    · exact smul_tmul_eq a _ _
  | add x y hx hy =>
    rw [map_add]
    conv_rhs => rw [← hx, ← hy]
    simp only [ofQ, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, add_smul]
    abel

/-- `A_S ⊗ K ≅ A_S[√-δ]`. -/
def qA (φ : K ≃+* QA ℚ δ) (S : Finset Place) : KA K S ≃+* QA (Adeles S) δ where
  toFun := toQ φ S
  invFun := ofQ φ
  left_inv := ofQ_toQ φ
  right_inv := toQ_ofQ φ
  map_mul' := map_mul _
  map_add' := map_add _

theorem continuous_re (φ : K ≃+* QA ℚ δ) : Continuous fun x : KA K S => (toQ φ S x).re :=
  IsModuleTopology.continuous_of_linearMap
    (QuadraticAlgebra.reₗ _ _ ∘ₗ (toQ φ S).toLinearMap)

theorem continuous_im (φ : K ≃+* QA ℚ δ) : Continuous fun x : KA K S => (toQ φ S x).im :=
  IsModuleTopology.continuous_of_linearMap
    (QuadraticAlgebra.imₗ _ _ ∘ₗ (toQ φ S).toLinearMap)

theorem continuous_ofQ (φ : K ≃+* QA ℚ δ) {X : Type} [TopologicalSpace X] {f g : X → Adeles S}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => ofQ φ ⟨f x, g x⟩ :=
  (hf.smul (continuous_const (y := (1 : KA K S)))).add
    (hg.smul (continuous_const (y := incl S (φ.symm ⟨0, 1⟩))))

theorem toQ_conjA (φ : K ≃+* QA ℚ δ) (h : ∀ x, φ ((σ : K →+* K) x) = cjQ (φ x))
    (x : KA K S) : toQ φ S (conjA σ S x) = cjQ (toQ φ S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    change toQ φ S (a ⊗ₜ (σ : K →+* K) x) = _
    rw [toQ_tmul, toQ_tmul, h, map_mul, mq_cj]
    congr 1
    exact QuadraticAlgebra.ext rfl (neg_zero).symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable (S) in
/-- Change of coefficients `ℚ(√-δ) → A_S[√-δ]`. -/
abbrev upQ (δ : ℕ) : QA ℚ δ →+* QA (Adeles S) δ := mapQ (algebraMap ℚ (Adeles S))

theorem map_map_up (φ : K ≃+* QA ℚ δ) (A : Mat K) :
    (A.map (incl S)).map (qA φ S) = (A.map φ).map (upQ S δ) :=
  Matrix.ext fun _ _ => toQ_incl φ _

theorem map_map_cj (A : Mat (QA ℚ δ)) :
    (A.map (upQ S δ)).map cjQ = (A.map cjQ).map (upQ S δ) :=
  Matrix.ext fun _ _ => (mq_cj _ _).symm

variable (S) in
/-- The change of basis over the adeles. -/
def chgA (M : Model σ J p) :
    Chg (conjA σ S) (J.map (incl S)) (Adeles S) M.Z.δ M.Z.b₁ M.Z.b₂ where
  φ := qA M.c.φ S
  φ_cj := toQ_conjA _ M.c.φ_cj
  B := M.c.B.map (upQ S _)
  Bi := M.c.Bi.map (upQ S _)
  B_Bi := by rw [← Matrix.map_mul, M.c.B_Bi, Matrix.map_one _ (map_zero _) (map_one _)]
  Bi_B := by rw [← Matrix.map_mul, M.c.Bi_B, Matrix.map_one _ (map_zero _) (map_one _)]
  r := upQ S _ M.c.r
  r_unit := M.c.r_unit.map _
  form := by
    rw [map_map_up, map_map_cj, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      M.c.form, ← map_gram (upQ S _)]
    exact Matrix.ext fun i j => map_mul (upQ S _) _ _

/-- The matrix of an adelic element in the new coordinates. -/
def am (M : Model σ J p) (a : GA σ J S) : Mat (QA (Adeles S) M.Z.δ) := mm ((chgA S M).e a)

theorem am_toGA (M : Model σ J p) (g : G σ J) :
    am M (toGA σ J S g) = (mm (M.c.e g)).map (upQ S _) := by
  change M.c.Bi.map _ * ((mm g).map (incl S)).map (qA M.c.φ S) * M.c.B.map _ = _
  rw [map_map_up, Chg.mm_e, Matrix.map_mul, Matrix.map_mul]

/-! ## Coordinates and topology -/

/-- Coordinates of a matrix. -/
abbrev CoA (S : Finset Place) : Type := Fin 3 × Fin 3 × Bool → Adeles S

/-- Encoding. -/
def encA (A : Mat (QA (Adeles S) δ)) : CoA S := fun i =>
  if i.2.2 then (A i.1 i.2.1).im else (A i.1 i.2.1).re

/-- Decoding. -/
def decA (w : CoA S) : Mat (QA (Adeles S) δ) :=
  Matrix.of fun i j => ⟨w (i, j, false), w (i, j, true)⟩

theorem decA_encA (A : Mat (QA (Adeles S) δ)) : decA (encA A) = A := rfl

theorem encA_sub (A B : Mat (QA (Adeles S) δ)) : encA (A - B) = encA A - encA B := by
  funext ⟨i, j, b⟩; cases b <;> rfl

theorem decA_add (w w' : CoA S) : (decA (w + w') : Mat (QA (Adeles S) δ)) = decA w + decA w' := rfl

/-- `w` is continuous. -/
def Cts {X : Type} [TopologicalSpace X] (f : X → Mat (QA (Adeles S) δ)) : Prop :=
  Continuous fun x => encA (f x)

section Cts

variable {X : Type} [TopologicalSpace X] {f g : X → Mat (QA (Adeles S) δ)}

theorem Cts.re (hf : Cts f) (i j : Fin 3) : Continuous fun x => (f x i j).re :=
  (continuous_apply (i, j, false)).comp hf

theorem Cts.im (hf : Cts f) (i j : Fin 3) : Continuous fun x => (f x i j).im :=
  (continuous_apply (i, j, true)).comp hf

theorem cts_of (h1 : ∀ i j, Continuous fun x => (f x i j).re)
    (h2 : ∀ i j, Continuous fun x => (f x i j).im) : Cts f :=
  continuous_pi fun ⟨i, j, b⟩ => by cases b; exacts [h1 i j, h2 i j]

theorem cts_const (A : Mat (QA (Adeles S) δ)) : Cts fun _ : X => A := continuous_const

theorem Cts.mul (hf : Cts f) (hg : Cts g) : Cts fun x => f x * g x := by
  refine cts_of (fun i j => ?_) fun i j => ?_
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, QuadraticAlgebra.re_add, re_mul']
    have := hf.re i; have := hf.im i; have := fun k => hg.re k j; have := fun k => hg.im k j
    fun_prop
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, QuadraticAlgebra.im_add, im_mul']
    have := hf.re i; have := hf.im i; have := fun k => hg.re k j; have := fun k => hg.im k j
    fun_prop

end Cts

theorem continuous_mm : Continuous fun a : GA σ J S => mm a :=
  continuous_subtype_val.comp continuous_subtype_val

theorem isInducing_mm : IsInducing fun a : GA σ J S => mm a :=
  have h1 : IsInducing fun g : Matrix.SpecialLinearGroup (Fin 3) (KA K S) => (g : Mat (KA K S)) :=
    ⟨rfl⟩
  have h2 : IsInducing fun g : GA σ J S => (g : Matrix.SpecialLinearGroup (Fin 3) (KA K S)) :=
    ⟨rfl⟩
  h1.comp h2

theorem cts_am (M : Model σ J p) : Cts (am (S := S) M) :=
  ((cts_const _).mul (cts_of (fun i j => (continuous_re M.c.φ).comp
    (continuous_mm.matrix_elem i j)) fun i j => (continuous_im M.c.φ).comp
    (continuous_mm.matrix_elem i j))).mul (cts_const _)

/-- The inverse of `encA ∘ am`. -/
def back (M : Model σ J p) (w : CoA S) : Mat (KA K S) :=
  ((chgA S M).B * decA w * (chgA S M).Bi).map (ofQ M.c.φ)

theorem back_am (M : Model σ J p) (a : GA σ J S) : back M (encA (am M a)) = mm a := by
  rw [back, decA_encA, am, Chg.mm_e, Chg.conj_conj']
  exact Matrix.ext fun i j => ofQ_toQ _ _

theorem continuous_back (M : Model σ J p) : Continuous (back (S := S) M) := by
  have h : Cts fun w : CoA S => (chgA S M).B * decA w * (chgA S M).Bi :=
    ((cts_const _).mul (cts_of (f := decA) (fun i j => continuous_apply (i, j, false))
      fun i j => continuous_apply (i, j, true))).mul (cts_const _)
  exact continuous_matrix fun i j => continuous_ofQ _ (h.re i j) (h.im i j)

/-! ## Depth of adelic matrices -/

/-- Every coordinate lies in `n Ẑ`. -/
def Deep (n : ℕ) (A : Mat (QA (Adeles S) δ)) : Prop := ∀ i, encA A i ∈ nZhat S n

theorem deep_iff (n : ℕ) (A : Mat (QA (Adeles S) δ)) :
    Deep n A ↔ ∀ i j, (A i j).re ∈ nZhat S n ∧ (A i j).im ∈ nZhat S n :=
  ⟨fun h i j => ⟨h (i, j, false), h (i, j, true)⟩, fun h ⟨i, j, b⟩ => by
    cases b; exacts [(h i j).1, (h i j).2]⟩

theorem mem_nZhat_iff {n : ℕ} (hn : n ≠ 0) (a : Adeles S) :
    a ∈ nZhat S n ↔ ∀ v : Out S, Dp v.1 (n.factorization v.1.prime) (ev v a) := by
  simp only [dp_fac_iff hn, nZhat_eq_preimage hn, Set.mem_preimage, SetLike.mem_coe, mem_Zhat,
    map_mul, ev_algebraMap, map_inv₀, map_natCast]

theorem isOpen_deep {n : ℕ} (hn : n ≠ 0) : IsOpen {w : CoA S | ∀ i, w i ∈ nZhat S n} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (isOpen_nZhat hn).preimage (continuous_apply i)

theorem exists_deep_subset {U : Set (CoA S)} (hU : U ∈ 𝓝 (0 : CoA S)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ w : CoA S, (∀ i, w i ∈ nZhat S n) → w ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨_, t, ht, hsub⟩ := hU
  choose n hn hnt using fun i => exists_nZhat_subset (ht i)
  exact ⟨∏ i, n i, Finset.prod_ne_zero_iff.2 fun i _ => hn i, fun w hw =>
    hsub fun i _ => hnt i (nZhat_subset_of_dvd (Finset.dvd_prod_of_mem n (Finset.mem_univ i))
      (hw i))⟩

theorem am_one (M : Model σ J p) : am M (1 : GA σ J S) = 1 := by rw [am, map_one]; rfl

theorem deep_mem_nhds (M : Model σ J p) {n : ℕ} (hn : n ≠ 0) :
    {a : GA σ J S | Deep n (am M a - 1)} ∈ 𝓝 (1 : GA σ J S) := by
  have hc : Continuous fun a : GA σ J S => encA (am M a - 1) := by
    simp only [encA_sub]; exact (cts_am M).sub continuous_const
  refine ((isOpen_deep hn).preimage hc).mem_nhds fun i => ?_
  change encA (am M 1 - 1) i ∈ _
  rw [am_one, sub_self]
  obtain ⟨i, j, b⟩ := i
  cases b <;> exact zero_mem_nZhat n

theorem exists_deep (M : Model σ J p) {U : Set (GA σ J S)} (hU : U ∈ 𝓝 (1 : GA σ J S)) :
    ∃ n : ℕ, n ≠ 0 ∧ {a : GA σ J S | Deep n (am M a - 1)} ⊆ U := by
  rw [isInducing_mm.nhds_eq_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  let o : CoA S := encA (1 : Mat (QA (Adeles S) M.Z.δ))
  have hc : Continuous fun w : CoA S => back M (w + o) :=
    (continuous_back M).comp (continuous_add_const o)
  have h0 : back M (0 + o) = mm (1 : GA σ J S) := by
    rw [zero_add, ← back_am M 1, am_one]
  obtain ⟨n, hn, hsub⟩ := exists_deep_subset (hc.continuousAt.preimage_mem_nhds (h0 ▸ hW))
  refine ⟨n, hn, fun a ha => hWU ?_⟩
  have := hsub _ ha
  simp only [Set.mem_preimage, encA_sub, o, sub_add_cancel, back_am] at this
  exact this

end

end LayerLib.Br
