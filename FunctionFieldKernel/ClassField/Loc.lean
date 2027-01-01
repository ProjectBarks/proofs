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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Main
public import FunctionFieldKernel.ClassField.Newton
public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalDegree
public import TauCeti.RingTheory.NormTrace.BaseChange
public import TauCeti.RingTheory.Norm.CharpolyRev
public import TauCeti.RingTheory.Norm.NonZeroDivisors
public import TauCeti.RingTheory.Norm.RationalPoint

/-! Completions and local norms. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

open TensorProduct Polynomial

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra K L]

/-- The algebra structure of a completion. -/
abbrev algC (v : Pl F K) : Algebra K v.Completion :=
  ((UniformSpace.Completion.coeRingHom : WithVal v.valuation →+* v.Completion).comp
    (WithVal.equiv v.valuation).symm.toRingHom).toAlgebra

attribute [local instance] algC

theorem algC_apply (v : Pl F K) (x : K) :
    algebraMap K v.Completion x = v.completionEmbedding x := by exact rfl

/-- The place of the completion. -/
abbrev cp (v : Pl F K) : Pl F v.Completion := v.completionPlace

/-- `Kˣ → K_vˣ`. -/
def toC (v : Pl F K) : Kˣ →* v.Completionˣ := inc K v.Completion

@[simp] theorem coe_toC (v : Pl F K) (x : Kˣ) : (toC v x : v.Completion) = algebraMap K _ x := rfl

theorem deep_C {v : Pl F K} {a : ℤ} {x : K} :
    Deep (cp v) a (algebraMap K v.Completion x) ↔ Deep v a x :=
  v.completionEmbedding_mem_filtration_iff.trans deep_iff_mem.symm

theorem ord_C (v : Pl F K) (x : K) : (cp v).ord (algebraMap K v.Completion x) = v.ord x :=
  v.ord_completionEmbedding x

/-- Congruence to `1` in the completion. -/
abbrev cC (v : Pl F K) (e : ℕ) : Subgroup v.Completionˣ := cong {cp v} e

theorem mem_cC {v : Pl F K} {e : ℕ} {x : v.Completionˣ} :
    x ∈ cC v e ↔ Deep (cp v) (max e 1 : ℕ) ((x : v.Completion) - 1) := by
  simp [mem_cong]

theorem toC_mem_cC {v : Pl F K} {e : ℕ} {x : Kˣ} : toC v x ∈ cC v e ↔ x ∈ cong {v} e := by
  rw [mem_cC, coe_toC, ← map_one (algebraMap K v.Completion), ← map_sub, deep_C]
  simp [mem_cong]

theorem ord_toC (v : Pl F K) (x : Kˣ) : (cp v).ord (toC v x) = v.ord x := ord_C v x

theorem exists_near (v : Pl F K) (x : v.Completion) (a : ℤ) :
    ∃ y : K, Deep (cp v) a (x - algebraMap K v.Completion y) :=
  (v.exists_sub_completionEmbedding_mem_filtration x a).imp fun _ h => deep_iff_mem.2 h

theorem exists_near_mul (v : Pl F K) (x : v.Completionˣ) (e : ℕ) :
    ∃ y : Kˣ, x / toC v y ∈ cC v e := by
  obtain ⟨y, hy⟩ := exists_near v x ((cp v).ord x + (max e 1 : ℕ))
  have h1 : (1 : ℤ) ≤ (max e 1 : ℕ) := by exact_mod_cast le_max_right e 1
  have hy' : Deep (cp v) ((cp v).ord x + (max e 1 : ℕ)) (algebraMap K v.Completion y - x) := by
    simpa using hy.neg
  obtain ⟨h0, ho⟩ := ord_eq_of_deep_sub x.ne_zero (hy'.mono (by omega))
  refine ⟨Units.mk0 y (by rintro rfl; simp at h0), div_mem_cong fun w hw => ?_⟩
  rw [Finset.mem_singleton.1 hw, coe_toC, Units.val_mk0, ho]
  exact hy

theorem exists_ord_C (v : Pl F K) (r : ℤ) : ∃ y : Kˣ, v.ord y = r :=
  (exists_ord_eq {v} fun _ => r).imp fun _ h => h v (Finset.mem_singleton_self v)

/-- Newton's method in the completion. -/
theorem newtonC (v : Pl F K) {f : v.Completion[X]} (hf : ∀ i, Deep (cp v) 0 (f.coeff i))
    {x₀ : v.Completion} (hx₀ : Deep (cp v) 0 x₀) {d e : ℤ} (hd0 : 0 ≤ d)
    (hde : d < e) (hd : (cp v).valuation (f.derivative.eval x₀) = WithZero.exp (-d))
    (he : Deep (cp v) (d + e) (f.eval x₀)) :
    ∃ x : v.Completion, f.eval x = 0 ∧ Deep (cp v) e (x - x₀) :=
  ClassField.Nw.newton (v := (cp v).valuation) (fun g hg =>
    (v.exists_forall_sub_mem_completionPlace_filtration (g := g) fun m n h =>
      deep_iff_mem.1 (hg m n h)).imp fun _ h n => deep_iff_mem.2 (h n)) hf hx₀ hd0 hde hd he

/-! ### Continuity of polynomial expressions -/

/-- `g` is continuous at every point. -/
def Cont (v : Pl F K) {ι : Type} (g : (ι → v.Completion) → v.Completion) : Prop :=
  ∀ x (a : ℤ), ∃ b : ℤ, ∀ y, (∀ i, Deep (cp v) b (y i - x i)) → Deep (cp v) a (g y - g x)

section Cont
variable {v : Pl F K} {ι : Type} {g h : (ι → v.Completion) → v.Completion}

theorem Cont.const (c : v.Completion) : Cont v (ι := ι) fun _ => c :=
  fun _ _ => ⟨0, fun _ _ => by simpa using deep_zero⟩

theorem Cont.proj (i : ι) : Cont v fun x : ι → v.Completion => x i := fun _ a => ⟨a, fun _ h => h i⟩

theorem Cont.add (hg : Cont v g) (hh : Cont v h) : Cont v fun x => g x + h x := fun x a => by
  obtain ⟨b, hb⟩ := hg x a
  obtain ⟨c, hc⟩ := hh x a
  refine ⟨max b c, fun y hy => ?_⟩
  convert (hb y fun i => (hy i).mono (le_max_left _ _)).add
    (hc y fun i => (hy i).mono (le_max_right _ _)) using 1
  ring

theorem Cont.neg (hg : Cont v g) : Cont v fun x => -g x := fun x a => by
  obtain ⟨b, hb⟩ := hg x a
  exact ⟨b, fun y hy => by convert (hb y hy).neg using 1; ring⟩

theorem Cont.mul (hg : Cont v g) (hh : Cont v h) : Cont v fun x => g x * h x := fun x a => by
  obtain ⟨b, hb⟩ := hg x (max (a - (cp v).ord (h x)) ((cp v).ord (g x)))
  obtain ⟨c, hc⟩ := hh x (a - (cp v).ord (g x))
  refine ⟨max b c, fun y hy => ?_⟩
  have h1 := hb y fun i => (hy i).mono (le_max_left _ _)
  have h2 := hc y fun i => (hy i).mono (le_max_right _ _)
  have h3 : Deep (cp v) ((cp v).ord (g x)) (g y) := by
    simpa using (h1.mono (le_max_right _ _)).add (deep_ord (v := cp v) (g x))
  convert ((h3.mul h2).mono (b := a) (by omega)).add
    ((h1.mul (deep_ord (v := cp v) (h x))).mono (b := a) (by omega)) using 1
  ring

theorem Cont.finset {κ : Type} (s : Finset κ) (g : κ → (ι → v.Completion) → v.Completion)
    (hg : ∀ k, Cont v (g k)) (x : ι → v.Completion) (a : κ → ℤ) :
    ∃ b : ℤ, ∀ y, (∀ i, Deep (cp v) b (y i - x i)) → ∀ k ∈ s, Deep (cp v) (a k) (g k y - g k x) := by
  choose b hb using fun k => hg k x (a k)
  obtain ⟨c, hc⟩ := (s.image b).exists_le
  exact ⟨c, fun y hy k hk => hb k y fun i => (hy i).mono (hc _ (Finset.mem_image_of_mem _ hk))⟩

theorem Cont.sum {κ : Type} (s : Finset κ) {g : κ → (ι → v.Completion) → v.Completion}
    (hg : ∀ k, Cont v (g k)) : Cont v fun x => ∑ k ∈ s, g k x := fun x a => by
  obtain ⟨b, hb⟩ := Cont.finset s g hg x fun _ => a
  exact ⟨b, fun y hy => by rw [← Finset.sum_sub_distrib]; exact deep_sum _ (hb y hy)⟩

theorem Cont.prod {κ : Type} (s : Finset κ) {g : κ → (ι → v.Completion) → v.Completion}
    (hg : ∀ k, Cont v (g k)) : Cont v fun x => ∏ k ∈ s, g k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cont.const (v := v) (ι := ι) 1
  | insert k s hk ih => simpa [Finset.prod_insert hk] using (hg k).mul ih

theorem Cont.det {κ : Type} [Fintype κ] [DecidableEq κ]
    {A : (ι → v.Completion) → Matrix κ κ v.Completion} (hA : ∀ i j, Cont v fun x => A x i j) :
    Cont v fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact Cont.sum _ fun σ => (Cont.const _).mul (Cont.prod _ fun i => hA _ _)

end Cont

/-! ### Local norms -/

section Norm
variable [FiniteDimensional K L]

variable (L) in
/-- The local norms at `v`. -/
def lnrm (v : Pl F K) : Subgroup v.Completionˣ :=
  (Units.map (Algebra.norm v.Completion (S := v.Completion ⊗[K] L))).range

theorem mem_lnrm {v : Pl F K} {x : v.Completionˣ} :
    x ∈ lnrm L v ↔ ∃ y : v.Completion ⊗[K] L, Algebra.norm v.Completion y = x := by
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨u, rfl⟩ := Algebra.isUnit_norm_iff.1 (hy ▸ x.isUnit)
    exact ⟨u, Units.ext hy⟩

theorem nrm_mem_lnrm (v : Pl F K) (y : Lˣ) : toC v (nrm K L y) ∈ lnrm L v :=
  mem_lnrm.2 ⟨1 ⊗ₜ y, TauCeti.Algebra.norm_baseChange_tmul _⟩

variable (K L) in
/-- A fixed basis. -/
abbrev bas : Module.Basis (Fin (Module.finrank K L)) K L := Module.finBasis K L

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L)

theorem lmm_tmul {A : Type} [CommRing A] [Algebra K A] (x : L) :
    Algebra.leftMulMatrix (Algebra.TensorProduct.basis A b) ((1 : A) ⊗ₜ[K] x) =
      (Algebra.leftMulMatrix b x).map (algebraMap K A) := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul]

theorem lmm_sum {A : Type} [CommRing A] [Algebra K A] (c : ι → A) :
    Algebra.leftMulMatrix (Algebra.TensorProduct.basis A b) (∑ k, c k • (1 : A) ⊗ₜ[K] b k) =
      ∑ k, c k • (Algebra.leftMulMatrix b (b k)).map (algebraMap K A) := by
  simp [map_sum, lmm_tmul]

/-- Local norms are limits of global norms. -/
theorem exists_nrm_near {v : Pl F K} {x : v.Completionˣ} (hx : x ∈ lnrm L v) (e : ℕ) :
    ∃ y : Lˣ, x / toC v (nrm K L y) ∈ cC v e := by
  obtain ⟨z, hz⟩ := mem_lnrm.1 hx
  let b := bas K L
  let B := Algebra.TensorProduct.basis v.Completion b
  let g : (Fin (Module.finrank K L) → v.Completion) → v.Completion := fun c =>
    (∑ k, c k • (Algebra.leftMulMatrix b (b k)).map (algebraMap K v.Completion)).det
  have hg : Cont v g := Cont.det fun i j => by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Cont.sum _ fun k => (Cont.proj k).mul (Cont.const _)
  have hgz : g (B.repr z) = x := by
    have e1 : ∑ k, B.repr z k • (1 : v.Completion) ⊗ₜ[K] b k = z := by
      simpa [B] using B.sum_repr z
    rw [← hz, Algebra.norm_eq_matrix_det B]
    conv_rhs => rw [← e1, lmm_sum]
  obtain ⟨c, hc⟩ := hg (B.repr z) ((cp v).ord x + (max e 1 : ℕ))
  choose y hy using fun k => exists_near v (B.repr z k) c
  have hgy : g (fun k => algebraMap K _ (y k)) =
      algebraMap K v.Completion (Algebra.norm K (∑ k, y k • b k)) := by
    rw [Algebra.norm_eq_matrix_det b, RingHom.map_det]
    change Matrix.det _ = _
    congr 1
    ext i j
    simp [Matrix.sum_apply, ← Algebra.smul_def]
  have h := hc (fun k => algebraMap K _ (y k)) fun k => by simpa using (hy k).neg
  rw [hgy, hgz] at h
  have h1 : (1 : ℤ) ≤ (max e 1 : ℕ) := by exact_mod_cast le_max_right e 1
  obtain ⟨h0, ho⟩ := ord_eq_of_deep_sub x.ne_zero (h.mono (by omega))
  refine ⟨Units.mk0 (∑ k, y k • b k) fun h' => h0 (by rw [h']; simp), ?_⟩
  refine div_mem_cong fun w hw => ?_
  rw [Finset.mem_singleton.1 hw, coe_toC, coe_nrm, Units.val_mk0, ho]
  simpa using h.neg

theorem charpolyRev_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix ι ι R) : (A.map f).charpolyRev = A.charpolyRev.map f := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j : 2
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- The polynomial `t ↦ N(1 - tθ)`. -/
def npoly (θ : L) : K[X] := (Algebra.leftMulMatrix (bas K L) θ).charpolyRev

theorem npoly_eval (v : Pl F K) (θ : L) (t : v.Completion) :
    ((npoly (K := K) θ).map (algebraMap K v.Completion)).eval t =
      Algebra.norm v.Completion (1 - t • (1 : v.Completion) ⊗ₜ[K] θ) := by
  rw [npoly, ← charpolyRev_map, ← lmm_tmul, TauCeti.Algebra.eval_charpolyRev_leftMulMatrix]

theorem npoly_coeff_one (θ : L) : (npoly (K := K) θ).coeff 1 = -Algebra.trace K L θ := by
  rw [npoly, Matrix.coeff_charpolyRev_eq_neg_trace, Algebra.trace_eq_matrix_trace (bas K L)]

theorem npoly_eval_zero (θ : L) : (npoly (K := K) θ).eval 0 = 1 := Matrix.eval_charpolyRev

theorem npoly_int {v : Pl F K} {θ : L}
    (h : ∀ i j, Deep v 0 (Algebra.leftMulMatrix (bas K L) θ i j)) (i : ℕ) :
    Deep v 0 ((npoly (K := K) θ).coeff i) := by
  let A : Matrix _ _ v.integers := Matrix.of fun i j => ⟨_, deep_int.1 (h i j)⟩
  have hA : Algebra.leftMulMatrix (bas K L) θ = A.map (algebraMap v.integers K) := by
    ext i j; rfl
  have : npoly (K := K) θ = A.charpolyRev.map (algebraMap v.integers K) := by
    rw [npoly, hA, charpolyRev_map]
  rw [this, coeff_map]
  exact deep_int.2 (A.charpolyRev.coeff i).2

/-- Elements close to `1` are local norms, with an explicit depth. -/
theorem cC_le_lnrm {v : Pl F K} {θ : L} (hθ : ∀ i, Deep v 0 ((npoly (K := K) θ).coeff i))
    (h0 : Algebra.trace K L θ ≠ 0) {d : ℕ} (hd : v.ord (Algebra.trace K L θ) = d) :
    cC v (2 * d + 1) ≤ lnrm L v := by
  intro x hx
  set f := (npoly (K := K) θ).map (algebraMap K v.Completion) with hf
  have hev : (f - C (x : v.Completion)).eval 0 = -((x : v.Completion) - 1) := by
    rw [eval_sub, eval_C, hf, ← coeff_zero_eq_eval_zero, coeff_map,
      coeff_zero_eq_eval_zero, npoly_eval_zero, map_one, neg_sub]
  have hx1 : Deep (cp v) 0 (x : v.Completion) :=
    deep_of_le_ord (ord_of_mem_cong hx (Finset.mem_singleton_self _)).ge
  have hder : (f - C (x : v.Completion)).derivative.eval 0 =
      algebraMap K v.Completion (-Algebra.trace K L θ) := by
    rw [derivative_sub, derivative_C, sub_zero, ← coeff_zero_eq_eval_zero, coeff_derivative, hf,
      coeff_map, npoly_coeff_one]
    simp
  have hint : ∀ i, Deep (cp v) 0 ((f - C (x : v.Completion)).coeff i) := fun i => by
    rw [coeff_sub, hf, coeff_map]
    exact (deep_C.2 (hθ i)).sub (ClassField.Nw.DeepP.C (v := (cp v).valuation) hx1 i)
  obtain ⟨t, ht, -⟩ := newtonC v (f := f - C (x : v.Completion)) hint
    deep_zero (d := d) (e := d + 1) (Int.natCast_nonneg _) (by omega)
    (by rw [hder]; change Valued.v (v.completionEmbedding _) = _
        rw [v.valuation_completionEmbedding, Valuation.map_neg, v.valuation_eq_exp_neg_ord h0, hd])
    (by rw [hev]; exact (mem_cC.1 hx).neg.mono (by rw [max_eq_left (by omega)]; push_cast; omega))
  rw [eval_sub, eval_C, sub_eq_zero, hf, npoly_eval] at ht
  exact mem_lnrm.2 ⟨_, ht⟩

variable [Algebra.IsSeparable K L]

variable (K L) in
theorem exists_trace_one : ∃ θ : L, Algebra.trace K L θ = 1 := Algebra.trace_surjective K L 1

variable (L) in
/-- The local norm group is open. -/
theorem exists_cC_le_lnrm (v : Pl F K) : ∃ e : ℕ, cC v e ≤ lnrm L v := by
  obtain ⟨θ, hθ⟩ := exists_trace_one K L
  let A := Algebra.leftMulMatrix (bas K L) θ
  obtain ⟨c, hc⟩ := Finset.exists_le (Finset.univ.image fun p : Fin _ × Fin _ => -v.ord (A p.1 p.2))
  obtain ⟨s, hs⟩ := exists_ord_C v (max c 0)
  have hint := npoly_int (v := v) (θ := (s : K) • θ) fun i j => by
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]
    have h1 := hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
    have := (deep_ord (v := v) (s : K)).mul (deep_ord (v := v) (A i j))
    exact this.mono (by simp only [A] at *; omega)
  have htr : Algebra.trace K L ((s : K) • θ) = s := by simp [hθ]
  refine ⟨_, cC_le_lnrm hint (d := (max c 0).toNat) (by rw [htr]; exact s.ne_zero) ?_⟩
  rw [htr, hs]; omega

theorem lnrm_eq_top {v : Pl F K} (f : L →ₐ[K] v.Completion) : lnrm L v = ⊤ :=
  MonoidHom.range_eq_top.2 (AlgHom.normUnits_tensorProduct_surjective f)

end Norm

end

end ClassField
