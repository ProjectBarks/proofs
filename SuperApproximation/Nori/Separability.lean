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

public import SuperApproximation.Adjoint.Algebra
public import SuperApproximation.Multiscale.Gowers

/-!
# Separability elements for the enveloping algebra

Fixed finite families of rational matrices in `E`: `rey` projects onto `E` and `avg` projects
onto the center of `E`.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix
open Shared (QMat QVec LieModel IntM)
open Calculus.Ad (frame Frame idem sc_mem_E sc_comm sc_mul_sc idem_mul_sc sc_mul_idem mat_ext)
open scoped NumberField
open NumberField (integralBasis)

noncomputable section

section Dual
variable (K : Type) [Field K] [NumberField K]

abbrev KI : Type := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

def ob (j : KI K) : 𝓞 K := NumberField.RingOfIntegers.basis K j

open Classical in
def db (j : KI K) : K := (integralBasis K).traceDual j

variable {K}

theorem sum_db (a : K) : ∑ j, Algebra.trace ℚ K (a * ob K j) • db K j = a := by
  classical
  conv_rhs => rw [← (integralBasis K).traceDual.sum_repr a]
  simp [ob, db]

theorem sum_ob (a : K) : ∑ j, Algebra.trace ℚ K (a * db K j) • (ob K j : K) = a := by
  classical
  conv_rhs => rw [← (integralBasis K).sum_repr a]
  refine sum_congr rfl fun j _ => ?_
  have := Module.Basis.traceDual_repr_apply (integralBasis K).traceDual a j
  rw [Module.Basis.traceDual_traceDual] at this
  simp [ob, db, this]

theorem exists_int_ob (a : 𝓞 K) : ∃ z : KI K → ℤ, ∑ j, (z j : K) * ob K j = a := by
  refine ⟨fun j => (NumberField.RingOfIntegers.basis K).repr a j, ?_⟩
  have := congrArg (algebraMap (𝓞 K) K) ((NumberField.RingOfIntegers.basis K).sum_repr a)
  rw [map_sum] at this
  simpa [ob] using this

theorem sum_ob_db : ∑ j, (ob K j : K) * db K j = 1 := by
  classical
  refine sub_eq_zero.1 (traceForm_nondegenerate ℚ K |>.1 _ fun c => ?_)
  rw [Algebra.traceForm_apply, sub_mul, one_mul, map_sub, sub_eq_zero, sum_mul, map_sum]
  rw [Algebra.trace_eq_matrix_trace (integralBasis K) c, Matrix.trace]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  have := Module.Basis.traceDual_repr_apply (integralBasis K).traceDual (c * integralBasis K j) j
  rw [Module.Basis.traceDual_traceDual, Algebra.traceForm_apply] at this
  rw [this, ob, db, NumberField.integralBasis_apply]
  congr 1; ring

end Dual

variable (𝔤 : LieModel)

/-- Index of a fixed integral basis of the center. -/
abbrev ZI : Type := Σ i : Fin 𝔤.r, KI (𝔤.K i)

/-- A fixed integral basis of the center. -/
def zf (k : ZI 𝔤) : QMat 𝔤.D := 𝔤.sc k.1 (ob _ k.2)

/-- Its dual. -/
def zd (k : ZI 𝔤) : QMat 𝔤.D := 𝔤.sc k.1 (db _ k.2)

/-- The center as a subspace. -/
def ZQ : Submodule ℚ (QMat 𝔤.D) := Submodule.span ℚ (Set.range (zf 𝔤))

variable {𝔤}

theorem zf_int (k : ZI 𝔤) : IntM (zf 𝔤 k) := 𝔤.sc_int _ _

theorem sc_mem_ZQ (i : Fin 𝔤.r) (a : 𝔤.K i) : 𝔤.sc i a ∈ ZQ 𝔤 := by
  rw [← sum_ob a, map_sum]
  exact Submodule.sum_mem _ fun j _ => by
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩)

theorem ZQ_le_E : ZQ 𝔤 ≤ 𝔤.Ealg.toSubmodule :=
  Submodule.span_le.2 (by rintro _ ⟨k, -, rfl⟩; exact 𝔤.mem_Ealg.2 (sc_mem_E _))

theorem mem_E_of_zf {y : QMat 𝔤.D} (h : ∀ k, y * zf 𝔤 k = zf 𝔤 k * y) : y ∈ 𝔤.E := fun i a => by
  rw [← sum_ob a, map_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc]
  exact congrArg _ (h ⟨i, j⟩)

theorem exists_int_zf (i : Fin 𝔤.r) (a : 𝓞 (𝔤.K i)) :
    ∃ z : KI (𝔤.K i) → ℤ, ∑ j, z j • zf 𝔤 ⟨i, j⟩ = 𝔤.sc i a := by
  obtain ⟨z, hz⟩ := exists_int_ob a
  refine ⟨z, ?_⟩
  rw [← hz, map_sum]
  exact sum_congr rfl fun j _ => by rw [← zsmul_eq_mul, map_zsmul]; rfl

/-! ### The projection onto `E` -/

/-- Averaging over the `i`-th centroid. -/
def reyI (i : Fin 𝔤.r) (P : QMat 𝔤.D) : QMat 𝔤.D := ∑ j, zf 𝔤 ⟨i, j⟩ * P * zd 𝔤 ⟨i, j⟩

theorem reyI_comm (i : Fin 𝔤.r) (P : QMat 𝔤.D) (s : 𝔤.K i) :
    𝔤.sc i s * reyI i P = reyI i P * 𝔤.sc i s := by
  let c : KI (𝔤.K i) → KI (𝔤.K i) → ℚ := fun j l => Algebra.trace ℚ _ (s * ob _ j * db _ l)
  have key : ∀ (t : KI (𝔤.K i) → ℚ) (f : KI (𝔤.K i) → 𝔤.K i),
      ∑ l, t l • 𝔤.sc i (f l) = 𝔤.sc i (∑ l, t l • f l) := fun t f => by
    rw [map_sum]; simp only [map_smul]
  have h1 : ∀ j, 𝔤.sc i s * zf 𝔤 ⟨i, j⟩ = ∑ l, c j l • zf 𝔤 ⟨i, l⟩ := fun j => by
    simp only [zf, ← 𝔤.sc_mul, c]
    rw [key _ fun l => (ob _ l : 𝔤.K i), sum_ob (s * ob _ j)]
  have h2 : ∀ l, zd 𝔤 ⟨i, l⟩ * 𝔤.sc i s = ∑ j, c j l • zd 𝔤 ⟨i, j⟩ := fun l => by
    simp only [zd, ← 𝔤.sc_mul, c]
    rw [key, ← sum_db (db _ l * s)]
    exact congrArg _ (sum_congr rfl fun j _ => by congr 2; ring)
  simp only [reyI, mul_sum, sum_mul]
  simp only [← mul_assoc, h1, sum_mul, smul_mul_assoc]
  simp only [mul_assoc, h2, mul_sum, mul_smul_comm]
  exact sum_comm

theorem idem_mul_reyI (i : Fin 𝔤.r) (P : QMat 𝔤.D) : idem 𝔤 i * reyI i P = reyI i P := by
  simp only [reyI, zf, mul_sum, ← mul_assoc, idem_mul_sc]

theorem reyI_mul_idem (i : Fin 𝔤.r) (P : QMat 𝔤.D) : reyI i P * idem 𝔤 i = reyI i P := by
  simp only [reyI, zd, sum_mul, mul_assoc, sc_mul_idem]

theorem reyI_mem (i : Fin 𝔤.r) (P : QMat 𝔤.D) : reyI i P ∈ 𝔤.E := fun j s => by
  by_cases h : i = j
  · subst h; exact (reyI_comm i P s).symm
  · rw [← reyI_mul_idem i P, mul_assoc, sc_mul_sc h, mul_zero, reyI_mul_idem,
      ← idem_mul_reyI i P, ← mul_assoc, sc_mul_sc (Ne.symm h), zero_mul]

theorem sum_zf_zd (i : Fin 𝔤.r) : ∑ j, zf 𝔤 ⟨i, j⟩ * zd 𝔤 ⟨i, j⟩ = idem 𝔤 i := by
  simp only [zf, zd, ← 𝔤.sc_mul, ← map_sum, sum_ob_db]

theorem rey_mem (P : QMat 𝔤.D) : ∑ k, zf 𝔤 k * P * zd 𝔤 k ∈ 𝔤.E := by
  rw [Fintype.sum_sigma]
  exact 𝔤.mem_Ealg.1 (sum_mem fun i _ => 𝔤.mem_Ealg.2 (reyI_mem i P))

theorem sum_zf_mul_zd : ∑ k, zf 𝔤 k * zd 𝔤 k = 1 := by
  rw [Fintype.sum_sigma]; simp only [sum_zf_zd]; exact 𝔤.sc_sum

/-! ### The projection onto the center -/

variable (𝔤) in
/-- Index of the separability element. -/
abbrev AI : Type := Σ i : Fin 𝔤.r, Fin (frame (𝔤 := 𝔤) i).n × KI (𝔤.K i)

/-- The left factors. -/
def aa (k : AI 𝔤) : QMat 𝔤.D := (frame k.1).u k.2.1 ⟨0, (frame k.1).n_pos⟩ * zf 𝔤 ⟨k.1, k.2.2⟩
/-- The right factors. -/
def ab (k : AI 𝔤) : QMat 𝔤.D := zd 𝔤 ⟨k.1, k.2.2⟩ * (frame k.1).u ⟨0, (frame k.1).n_pos⟩ k.2.1

theorem aa_mem (k : AI 𝔤) : aa k ∈ 𝔤.E := 𝔤.mul_mem_E ((frame k.1).u_mem _ _) (sc_mem_E _)
theorem ab_mem (k : AI 𝔤) : ab k ∈ 𝔤.E := 𝔤.mul_mem_E (sc_mem_E _) ((frame k.1).u_mem _ _)

theorem avgI {i : Fin 𝔤.r} (F : Frame (𝔤 := 𝔤) i) (o : Fin F.n) {Q : QMat 𝔤.D} (hQ : Q ∈ 𝔤.E) :
    ∑ a, F.u a o * Q * F.u o a = F.cf o (Q *ᵥ F.b o) := by
  have h : ∀ a, F.u a o * Q * F.u o a = F.cf o (Q *ᵥ F.b o) * F.u a a := fun a =>
    mat_ext fun x => by
      simp only [← mulVec_mulVec, F.u_mulVec]
      rw [mulVec_mulVec, show Q * F.cf a x = F.cf a x * Q from hQ i _, ← mulVec_mulVec, F.cf_cf,
        F.cf_comm, ← mulVec_mulVec]
  simp only [h, ← mul_sum, F.sum_u, F.cf_idem']

theorem avg_eq (P : QMat 𝔤.D) : ∑ k : AI 𝔤, aa k * P * ab k =
    ∑ i, (frame i).cf ⟨0, (frame i).n_pos⟩ (reyI i P *ᵥ (frame i).b ⟨0, (frame i).n_pos⟩) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← avgI _ _ (reyI_mem i P), Fintype.sum_prod_type]
  simp only [reyI, aa, ab, mul_sum, sum_mul, mul_assoc]

theorem avg_mem (P : QMat 𝔤.D) : ∑ k : AI 𝔤, aa k * P * ab k ∈ ZQ 𝔤 := by
  rw [avg_eq]; exact Submodule.sum_mem _ fun i _ => sc_mem_ZQ i _

theorem sum_aa_mul_ab : ∑ k : AI 𝔤, aa k * ab k = 1 := by
  have := avg_eq (𝔤 := 𝔤) 1
  simp only [reyI, mul_one, sum_zf_zd] at this
  rw [this, ← 𝔤.sc_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Frame.b_mem, Frame.cf_b, ite_true]

/-! ### Words in adjoint operators -/

theorem mem_of_E {S : Submodule ℚ (QMat 𝔤.D)} (h1 : (1 : QMat 𝔤.D) ∈ S)
    (h : ∀ x, ∀ y ∈ S, 𝔤.ad x * y ∈ S) {y : QMat 𝔤.D} (hy : y ∈ 𝔤.E) : y ∈ S := by
  obtain ⟨R, -, hR⟩ := 𝔤.gen_ad
  have key : ∀ l : List (QVec 𝔤.D), (l.map 𝔤.ad).prod ∈ S := fun l => by
    induction l with
    | nil => exact h1
    | cons x l ih => rw [List.map_cons, List.prod_cons]; exact h _ _ ih
  refine (Submodule.span_le.2 ?_ : _ ≤ S) (hR y hy)
  rintro _ ⟨x, rfl⟩
  simpa [List.map_ofFn, Function.comp_def] using key (List.ofFn x)

end

end StrongApprox
