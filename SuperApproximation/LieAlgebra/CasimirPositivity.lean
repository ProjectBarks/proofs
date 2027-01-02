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

public import SuperApproximation.Bounded.Layer
public import SuperApproximation.Product.Cartan

/-!
# Positivity of the Casimir trace

For a representation `f` of a semisimple Lie algebra `𝔤`, the trace of the Casimir operator
built from the Killing form is nonnegative, and vanishes only if `f` does. Over `ℂ`, on each
simple factor the trace form of `f` is a multiple of the Killing form, and the factor is a
ratio of sums of squares of integral weights of an `sl₂` triple.
-/

@[expose] public section

namespace Expansion.Alg

open Finset Matrix Module
open Shared (QMat QVec LieModel killing eb yb kinv casB casB_inv casB_eq lin_expand kill_apply)
open StrongApprox (rm rv ad mem_ZK exists_idem Idem extV extV_apply extV_eq extV_eq₂ rm_trace rm_mulVec
  rm_inj)
open ProductTheory (Fac exists_fac)
open Calculus.Ad (mat_ext)

set_option linter.all false

noncomputable section

/-! ### Representations and the Casimir operator -/

/-- `f` is a representation of `𝔤`. -/
def IsRep (𝔤 : LieModel) {A : Type*} [Ring A] [Module ℚ A] (f : QVec 𝔤.D →ₗ[ℚ] A) : Prop :=
  ∀ x y, f (𝔤.ad x *ᵥ y) = f x * f y - f y * f x

variable {𝔤 : LieModel}

section Gen
variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The Casimir operator of `f`. -/
def casE (f : QVec 𝔤.D →ₗ[ℚ] A) : A := ∑ i, f (_root_.Shared.eb i) * f (yb 𝔤 i)

theorem casE_comm {f : QVec 𝔤.D →ₗ[ℚ] A} (hf : IsRep 𝔤 f) (z : QVec 𝔤.D) :
    f z * casE f = casE f * f z := by
  have h := casB_inv ((LinearMap.mul ℚ A).compl₁₂ f f) z
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', hf z, sub_mul, mul_sub,
    sum_sub_distrib, mul_assoc] at h
  rw [casE, mul_sum, sum_mul]
  simp only [mul_assoc]
  rw [← sub_eq_zero, ← h]; abel

/-- The trace form of a representation, given through a trace functional. -/
def tform (tr : A →ₗ[ℚ] ℚ) (f : QVec 𝔤.D →ₗ[ℚ] A) : QMat 𝔤.D :=
  Matrix.of fun i j => tr (f (_root_.Shared.eb i) * f (_root_.Shared.eb j))

theorem tform_apply (tr : A →ₗ[ℚ] ℚ) (f : QVec 𝔤.D →ₗ[ℚ] A) (x y : QVec 𝔤.D) :
    x ⬝ᵥ tform tr f *ᵥ y = tr (f x * f y) := by
  rw [lin_expand f x, lin_expand f y]
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, dotProduct,
    mulVec, tform, of_apply, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Gen

/-! ### Integral weights of `sl₂` triples -/

section Sl2
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The relations of an `sl₂` triple of operators. -/
structure Sl2 (H E F : Module.End ℂ V) : Prop where
  ef : E * F - F * E = H
  he : H * E - E * H = (2 : ℂ) • E
  hf : H * F - F * H = -((2 : ℂ) • F)

theorem comm_apply {A B C : Module.End ℂ V} (h : A * B - B * A = C) (v : V) :
    A (B v) = C v + B (A v) := by
  rw [← h]; simp

theorem hasEig {H : Module.End ℂ V} {μ : ℂ} {v : V} (hv : v ≠ 0) (h : H v = μ • v) :
    H.HasEigenvalue μ :=
  Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨Module.End.mem_eigenspace_iff.2 h, hv⟩

theorem exists_eig {H : Module.End ℂ V} {μ : ℂ} (h : H.HasEigenvalue μ) :
    ∃ v, v ≠ 0 ∧ H v = μ • v :=
  let ⟨v, hv⟩ := h.exists_hasEigenvector; ⟨v, hv.2, hv.apply_eq_smul⟩

/-- A string of eigenvectors with distinct weights ends. -/
theorem exists_last {H : Module.End ℂ V} (w : ℕ → V) (μ : ℕ → ℂ) (hμ : Function.Injective μ)
    (hw : ∀ k, H (w k) = μ k • w k) (h0 : w 0 ≠ 0) : ∃ k, w k ≠ 0 ∧ w (k + 1) = 0 := by
  refine Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => w k = 0) h0 ?_
  by_contra! h
  exact Set.infinite_range_of_injective hμ
    (H.finite_hasEigenvalue.subset (by rintro _ ⟨k, rfl⟩; exact hasEig (h k) (hw k)))

variable {H E F : Module.End ℂ V}

theorem Sl2.prim (t : Sl2 H E F) {w : V} {μ : ℂ} (hw : w ≠ 0) (hH : H w = μ • w)
    (hE : E w = 0) : ∃ n : ℕ, μ = n := by
  let u : ℕ → V := fun k => (F ^ k) w
  have hu : ∀ k, u (k + 1) = F (u k) := fun k => by simp [u, pow_succ']
  have h1 : ∀ k : ℕ, H (u k) = (μ - 2 * k) • u k := fun k => by
    induction k with
    | zero => simpa [u] using hH
    | succ k ih =>
      rw [hu, comm_apply t.hf, ih, map_smul]
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, ← neg_smul, ← add_smul]
      congr 1; push_cast; ring
  have h2 : ∀ k : ℕ, E (u (k + 1)) = (((k : ℂ) + 1) * (μ - k)) • u k := fun k => by
    induction k with
    | zero => rw [hu, comm_apply t.ef]; simp [u, hH, hE]
    | succ k ih =>
      rw [hu, comm_apply t.ef, ih, h1, map_smul, ← hu, ← add_smul]
      congr 1; push_cast; ring
  obtain ⟨n, hn, hn'⟩ := exists_last u (fun k => μ - 2 * k)
    (fun a b h => by simpa using h) h1 (by simpa [u] using hw)
  have := h2 n
  rw [hn', map_zero, eq_comm, smul_eq_zero_iff_left hn, mul_eq_zero, sub_eq_zero] at this
  exact ⟨n, this.resolve_left (Nat.cast_add_one_ne_zero n)⟩

theorem Sl2.int (t : Sl2 H E F) {v : V} {μ : ℂ} (hv : v ≠ 0) (hH : H v = μ • v) :
    ∃ z : ℤ, μ = z := by
  let u : ℕ → V := fun k => (E ^ k) v
  have hu : ∀ k, u (k + 1) = E (u k) := fun k => by simp [u, pow_succ']
  have h1 : ∀ k : ℕ, H (u k) = (μ + 2 * k) • u k := fun k => by
    induction k with
    | zero => simpa [u] using hH
    | succ k ih =>
      rw [hu, comm_apply t.he, ih, map_smul, LinearMap.smul_apply, ← add_smul]
      congr 1; push_cast; ring
  obtain ⟨k, hk, hk'⟩ := exists_last u (fun k => μ + 2 * k)
    (fun a b h => by simpa using h) h1 (by simpa [u] using hv)
  obtain ⟨n, hn⟩ := t.prim hk (h1 k) (by rwa [← hu])
  exact ⟨n - 2 * k, by push_cast; linear_combination hn⟩

/-- Eigenvalues of `H ^ 2` are squares of eigenvalues of `H`. -/
theorem eig_sq {ν : ℂ} (h : (H * H).HasEigenvalue ν) : ∃ μ, H.HasEigenvalue μ ∧ ν = μ ^ 2 := by
  obtain ⟨v, hv, h⟩ := exists_eig h
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ν two_pos
  rw [mul_apply_eq_comp] at h
  by_cases h1 : H v + s • v = 0
  · refine ⟨-s, hasEig hv ?_, by ring⟩
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1
  · refine ⟨s, hasEig h1 ?_, rfl⟩
    rw [map_add, map_smul, h, smul_add, smul_smul, sq, add_comm]

theorem Sl2.nat (t : Sl2 H E F) {ν : ℂ} (h : (H * H).HasEigenvalue ν) : ∃ n : ℕ, ν = n := by
  obtain ⟨μ, hμ, rfl⟩ := eig_sq h
  obtain ⟨v, hv, h⟩ := exists_eig hμ
  obtain ⟨z, rfl⟩ := t.int hv h
  exact ⟨z.natAbs ^ 2, by rw [← Int.cast_natCast (R := ℂ), Nat.cast_pow]; simp⟩

theorem exists_nat_sum {s : Multiset ℂ} (h : ∀ x ∈ s, ∃ n : ℕ, x = n) :
    ∃ n : ℕ, s.sum = n ∧ (n = 0 → ∀ x ∈ s, x = 0) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨n, rfl⟩ := h a (Multiset.mem_cons_self _ _)
    obtain ⟨m, hm, hm'⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    refine ⟨n + m, by simp [hm], fun h0 x hx => ?_⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · simp [show n = 0 by omega]
    · exact hm' (by omega) x hx

theorem mem_roots_iff {A : Module.End ℂ V} {ν : ℂ} : ν ∈ A.charpoly.roots ↔ A.HasEigenvalue ν := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Module.End.hasEigenvalue_iff_isRoot_charpoly]

theorem Sl2.trace (t : Sl2 H E F) :
    ∃ n : ℕ, LinearMap.trace ℂ V (H * H) = n ∧
      (n = 0 → ∀ ν, (H * H).HasEigenvalue ν → ν = 0) := by
  obtain ⟨n, hn, h⟩ := exists_nat_sum (s := (H * H).charpoly.roots) fun x hx =>
    t.nat (mem_roots_iff.1 hx)
  exact ⟨n, (Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)).trans hn,
    fun h0 ν hν => h h0 ν (mem_roots_iff.2 hν)⟩

theorem Sl2.zero (t : Sl2 H E F) (h : LinearMap.trace ℂ V (H * H) = 0) : H = 0 := by
  obtain ⟨n, hn, h0⟩ := t.trace
  have hn0 : n = 0 := by exact_mod_cast hn.symm.trans h
  have hz : ∀ μ, H.HasEigenvalue μ → μ = 0 := fun μ hμ => by
    obtain ⟨v, hv, hv'⟩ := exists_eig hμ
    have := h0 hn0 (μ ^ 2) (hasEig hv (by rw [mul_apply_eq_comp, hv', map_smul, hv', smul_smul, sq]))
    simpa using this
  let G : Module.End ℂ V := H - (2 : ℂ) • 1
  have hG : ∀ k v, (G ^ k) v = 0 → v = 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro v hv
      rw [pow_succ, mul_apply_eq_comp] at hv
      by_contra hne
      have : H v = (2 : ℂ) • v := sub_eq_zero.1 (by simpa [G] using ih _ hv)
      exact two_ne_zero (hz 2 (hasEig hne this))
  have hGE : ∀ k v, (G ^ k) (E v) = E ((H ^ k) v) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro v
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      congr 1
      simp [G, comm_apply t.he]
  have hE : E = 0 := by
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← H.iSup_maxGenEigenspace_eq_top, iSup_le_iff]
    intro μ v hv
    by_cases hμ : μ = 0
    · subst hμ
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
      rw [zero_smul, sub_zero] at hk
      exact hG k _ (by rw [hGE, hk, map_zero])
    · have : H.maxGenEigenspace μ = ⊥ := by
        by_contra hne
        exact hμ (hz μ ((Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)).1 hne))
      rw [this, Submodule.mem_bot] at hv
      rw [hv]; exact zero_mem _
  rw [← t.ef, hE]; simp

end Sl2

/-! ### Existence of `sl₂` triples -/

theorem exists_sl2 (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsKilling ℂ L] [Nontrivial L] : ∃ h e f : L, IsSl2Triple h e f := by
  obtain ⟨x, hx'⟩ := LieAlgebra.exists_isRegular ℂ L
  have hx := ProductTheory.isCartan_engel hx'
  set H := LieSubalgebra.engel ℂ x
  obtain ⟨α, hα⟩ : ∃ α : LieModule.Weight ℂ H L, α.IsNonZero := by
    by_contra! hno
    have h1 : H.toLieSubmodule = ⊤ := by
      have := LieAlgebra.cartan_sup_iSup_rootSpace_eq_top H
      rwa [iSup_eq_bot.2 fun α => iSup_eq_bot.2 fun hα => absurd (hno α) hα, sup_bot_eq] at this
    have h2 : ∀ y : H, y = 0 := fun y => by
      have : y ∈ ⨅ α : LieModule.Weight ℂ H L, α.ker := (Submodule.mem_iInf _).2 fun α => by
        rw [LinearMap.mem_ker]
        exact congrFun (hno α) y
      rwa [LieAlgebra.IsKilling.iInf_ker_weight_eq_bot, Submodule.mem_bot] at this
    obtain ⟨y, hy⟩ := exists_ne (0 : L)
    have hyH : y ∈ H.toLieSubmodule := h1 ▸ trivial
    exact hy (congrArg Subtype.val (h2 ⟨y, hyH⟩))
  obtain ⟨h, e, f, t, -⟩ := LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  exact ⟨h, e, f, t⟩

/-! ### Simple factors over `ℂ` -/

theorem fac_nontrivial (F : Fac 𝔤 ℂ) : Nontrivial F.L := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact F.ne (F.idem.eq_zero fun x => congrArg Fac.L.val (Subsingleton.elim (Fac.L.proj x : F.L) 0))

/-- A central operator acts on a simple factor by a scalar. -/
theorem fac_scalar (F : Fac 𝔤 ℂ) {T : Matrix (Fin 𝔤.D) (Fin 𝔤.D) ℂ} (hT : T ∈ StrongApprox.ZK 𝔤 ℂ) :
    ∃ c : ℂ, T * F.e = c • F.e := by
  have := fac_nontrivial F
  have hc : T * F.e = F.e * T := StrongApprox.comm_ZK hT F.idem.mem
  let S : Module.End ℂ F.L := Fac.L.proj ∘ₗ T.mulVecLin ∘ₗ Fac.L.val
  have hS : ∀ x, Fac.L.val (S x) = T *ᵥ Fac.L.val x := fun x => by
    change F.e *ᵥ (T *ᵥ Fac.L.val x) = _
    rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, Fac.mem_sp.1 (Fac.L.mem x)]
  obtain ⟨c, hc'⟩ := S.exists_eigenvalue
  obtain ⟨v, hv, h⟩ := exists_eig hc'
  let I : Submodule ℂ (Fin 𝔤.D → ℂ) := F.sp ⊓ LinearMap.ker (T - c • 1).mulVecLin
  have hI : ∀ x, x ∈ I ↔ x ∈ F.sp ∧ T *ᵥ x = c • x := fun x => by
    simp [I, sub_mulVec, smul_mulVec, sub_eq_zero]
  have hmem : Fac.L.val v ∈ I := (hI _).2 ⟨Fac.L.mem v, by rw [← hS, h, map_smul]⟩
  have hst : ∀ x ∈ F.sp, ∀ y ∈ I, ad 𝔤 ℂ x *ᵥ y ∈ I := fun x _ y hy => by
    obtain ⟨h1, h2⟩ := (hI y).1 hy
    exact (hI _).2 ⟨Fac.br_mem x h1, by rw [StrongApprox.ZK_mulVec_br hT, h2, mulVec_smul]⟩
  have htop := (Fac.eq_sp (I := I) inf_le_left hst).resolve_left fun h0 => hv (Fac.L.val_inj (by
    rw [h0] at hmem; exact hmem))
  refine ⟨c, mat_ext fun x => ?_⟩
  rw [← mulVec_mulVec, smul_mulVec]
  exact ((hI _).1 (htop.ge (Fac.sp_mem x))).2

/-- The trace of an idempotent matrix is a natural number. -/
theorem trace_idem {n : ℕ} {e : Matrix (Fin n) (Fin n) ℂ} (he : e * e = e) :
    ∃ m : ℕ, e.trace = m ∧ (m = 0 → e = 0) := by
  have hi : IsIdempotentElem (Matrix.toLin' e) := by
    change Matrix.toLin' e * Matrix.toLin' e = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, he]
  let r := (Matrix.toLin' e).rangeRestrict
  have h1 : (LinearMap.range (Matrix.toLin' e)).subtype ∘ₗ r = Matrix.toLin' e := rfl
  have h2 : r ∘ₗ (LinearMap.range (Matrix.toLin' e)).subtype = 1 := by
    refine LinearMap.ext ?_
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (LinearMap.congr_fun hi x)
  have ht : e.trace = finrank ℂ (LinearMap.range (Matrix.toLin' e)) := by
    rw [← Matrix.trace_toLin'_eq, ← LinearMap.trace_one, ← h2, LinearMap.trace_comp_comm', h1]
  refine ⟨_, ht, fun h => Matrix.toLin'.injective ?_⟩
  rw [map_zero, ← LinearMap.range_eq_bot]
  exact Submodule.finrank_eq_zero.1 h

/-! ### The comparison operator -/

section Cmp
variable {n : ℕ} (f : QVec 𝔤.D →ₗ[ℚ] QMat n)

/-- The representation over `ℂ`. -/
def fC : (Fin 𝔤.D → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ := extV ℂ fun y => rm ℂ (f y)

theorem fC_rv (x : QVec 𝔤.D) : fC f (_root_.StrongApprox.rv ℂ x) = rm ℂ (f x) := by
  conv_rhs => rw [lin_expand f x]
  simp [fC, extV_apply, map_sum, StrongApprox.rm_smul]

/-- The matrix of the trace form. -/
def tfm : QMat 𝔤.D := tform (Matrix.traceLinearMap (Fin n) ℚ ℚ) f

/-- The operator comparing the trace form with the Killing form. -/
def cmpT : QMat 𝔤.D := kinv 𝔤 * tfm f

variable {f}

theorem fC_lie (hf : IsRep 𝔤 f) (x y : Fin 𝔤.D → ℂ) :
    fC f (ad 𝔤 ℂ x *ᵥ y) = fC f x * fC f y - fC f y * fC f x :=
  extV_eq₂ (f := (StrongApprox.br 𝔤 ℂ).compr₂ (fC f))
    (g := ((LinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ) -
      (LinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ)).flip).compl₂ (fC f)) ∘ₗ fC f)
    (fun x y => by simp [rm_mulVec, fC_rv, hf x y]) x y

theorem cmpT_Q (x y : QVec 𝔤.D) :
    (𝔤.ad x * 𝔤.ad (cmpT f *ᵥ y)).trace = (f x * f y).trace := by
  rw [← kill_apply, cmpT, mulVec_mulVec, ← Matrix.mul_assoc, kinv,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 𝔤.kill), Matrix.one_mul, tfm, tform_apply]; rfl

theorem cmpT_C (x y : Fin 𝔤.D → ℂ) :
    (ad 𝔤 ℂ x * ad 𝔤 ℂ (rm ℂ (cmpT f) *ᵥ y)).trace = (fC f x * fC f y).trace := by
  let B : ∀ {m : ℕ}, ((Fin 𝔤.D → ℂ) →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) →
      (Fin 𝔤.D → ℂ) →ₗ[ℂ] (Fin 𝔤.D → ℂ) →ₗ[ℂ] ℂ := fun g =>
    ((LinearMap.mul ℂ _).compl₁₂ g g).compr₂ (Matrix.traceLinearMap _ ℂ ℂ)
  exact extV_eq₂ (f := (B (ad 𝔤 ℂ)).compl₂ (rm ℂ (cmpT f)).mulVecLin) (g := B (fC f))
    (fun x y => by
      change (ad 𝔤 ℂ _ * ad 𝔤 ℂ (rm ℂ (cmpT f) *ᵥ _)).trace = (fC f _ * fC f _).trace
      rw [rm_mulVec, StrongApprox.ad_rv, StrongApprox.ad_rv, fC_rv, fC_rv, ← (rm ℂ).map_mul, ← (rm ℂ).map_mul, rm_trace,
        rm_trace, cmpT_Q]) x y

theorem trace_comm_assoc {K : Type} [Field K] {m : ℕ} (a b c : Matrix (Fin m) (Fin m) K) :
    ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  simp only [sub_mul, mul_sub, trace_sub, Matrix.mul_assoc]
  congr 1
  calc (b * (a * c)).trace = (a * c * b).trace := trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc]

theorem cmpT_mem (hf : IsRep 𝔤 f) : rm ℂ (cmpT f) ∈ StrongApprox.ZK 𝔤 ℂ := mem_ZK fun z =>
  mat_ext fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine StrongApprox.ext_trace fun x => ?_
    rw [cmpT_C, StrongApprox.jacobi, ← trace_comm_assoc, ← StrongApprox.jacobi, cmpT_C, fC_lie hf,
      fC_lie hf, trace_comm_assoc]

theorem fC_ker (hf : IsRep 𝔤 f) (x : Fin 𝔤.D → ℂ) {y : Fin 𝔤.D → ℂ}
    (hy : y ∈ LinearMap.ker (fC f)) : ad 𝔤 ℂ x *ᵥ y ∈ LinearMap.ker (fC f) := by
  rw [LinearMap.mem_ker] at *; rw [fC_lie hf, hy]; simp

theorem sl2_of {L : Type} [LieRing L] [LieAlgebra ℂ L] {h e g : L} (t : IsSl2Triple h e g)
    {m : ℕ} (φ : L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) :
    Sl2 (Matrix.toLin' (φ h)) (Matrix.toLin' (φ e)) (Matrix.toLin' (φ g)) := by
  have k : ∀ x y : L, Matrix.toLin' (φ x) * Matrix.toLin' (φ y) -
      Matrix.toLin' (φ y) * Matrix.toLin' (φ x) = Matrix.toLin' (φ ⁅x, y⁆) := fun x y => by
    rw [hφ, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]; rfl
  exact ⟨by rw [k, t.lie_e_f], by rw [k, t.lie_h_e_smul ℂ, map_smul, map_smul],
    by rw [k, t.lie_lie_smul_f ℂ, map_neg, map_smul, map_neg, map_smul]⟩

theorem tr_sq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    LinearMap.trace ℂ _ (Matrix.toLin' A * Matrix.toLin' A) = (A * A).trace := by
  rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]

/-- The comparison on one simple factor. -/
theorem fac_pos (hf : IsRep 𝔤 f) (F : Fac 𝔤 ℂ) :
    ∃ r : ℚ, 0 ≤ r ∧ (rm ℂ (cmpT f) * F.e).trace = r ∧
      (r = 0 → ∀ x, fC f (F.e *ᵥ x) = 0) := by
  have := fac_nontrivial F
  obtain ⟨c, hc⟩ := fac_scalar F (cmpT_mem hf)
  obtain ⟨h, e, g, t⟩ := exists_sl2 F.L
  have t1 := sl2_of t (ad 𝔤 ℂ ∘ₗ Fac.L.val) fun x y => by
    simp only [LinearMap.comp_apply, Fac.L.val_lie, StrongApprox.jacobi]
  have t2 := sl2_of t (fC f ∘ₗ Fac.L.val) fun x y => by
    simp only [LinearMap.comp_apply, Fac.L.val_lie, fC_lie hf]
  simp only [LinearMap.comp_apply] at t1 t2
  obtain ⟨a, ha, ha0⟩ := t1.trace
  obtain ⟨b, hb, -⟩ := t2.trace
  rw [tr_sq] at ha
  have hapos : 0 < a := Nat.pos_of_ne_zero fun h0 => by
    have h2 : ad 𝔤 ℂ (Fac.L.val h) *ᵥ Fac.L.val e = (2 : ℂ) • Fac.L.val e := by
      rw [← Fac.L.val_lie, t.lie_h_e_smul ℂ, map_smul]
    have := ha0 h0 4 (hasEig (v := Fac.L.val e) (fun h' => t.e_ne_zero (Fac.L.val_inj h')) (by
      rw [mul_apply_eq_comp, toLin'_apply, toLin'_apply, h2, mulVec_smul, h2, smul_smul]
      norm_num))
    norm_num at this
  have hh := Fac.mem_sp.1 (Fac.L.mem h)
  have hrel : (b : ℂ) = c * a := by
    rw [← ha, ← hb, tr_sq, ← cmpT_C, ← hh, mulVec_mulVec, hc, smul_mulVec, hh, map_smul,
      mul_smul_comm, trace_smul, smul_eq_mul]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
  obtain ⟨m, hm, hm0⟩ := trace_idem F.idem.idem
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => F.ne (hm0 h0)
  refine ⟨b / a * m, by positivity, ?_, fun h0 => ?_⟩
  · rw [hc, trace_smul, hm, smul_eq_mul]
    push_cast
    rw [hrel]; field_simp
  · have hb0 : b = 0 := by
      by_contra hb0
      have : (0 : ℚ) < b / a * m := by positivity
      exact this.ne' h0
    have hz : fC f (Fac.L.val h) = 0 :=
      Matrix.toLin'.injective (by rw [t2.zero (by rw [hb, hb0, Nat.cast_zero]), map_zero])
    have htop := (Fac.eq_sp (F := F) (I := F.sp ⊓ LinearMap.ker (fC f)) inf_le_left
      fun x _ y hy => ⟨Fac.br_mem x hy.1, fC_ker hf x hy.2⟩).resolve_left fun h1 => by
        have : Fac.L.val h ∈ F.sp ⊓ LinearMap.ker (fC f) := ⟨Fac.L.mem h, hz⟩
        rw [h1] at this
        exact t.h_ne_zero (Fac.L.val_inj this)
    exact fun x => (htop.ge (Fac.sp_mem x)).2

/-- The comparison on any ideal. -/
theorem idem_pos (hf : IsRep 𝔤 f) (m : ℕ) : ∀ e : Matrix (Fin 𝔤.D) (Fin 𝔤.D) ℂ, _root_.StrongApprox.Idem e →
    e.trace = m → ∃ r : ℚ, 0 ≤ r ∧ (rm ℂ (cmpT f) * e).trace = r ∧
      (r = 0 → ∀ x, fC f (e *ᵥ x) = 0) := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro e he hm
  by_cases h0 : e = 0
  · exact ⟨0, le_rfl, by simp [h0], by simp [h0]⟩
  obtain ⟨F, hF⟩ := exists_fac he h0
  have hF' : F.e * e = F.e := by rw [StrongApprox.comm_ZK F.idem.mem he.mem, hF]
  have he' : _root_.StrongApprox.Idem (e - F.e) := ⟨sub_mem he.mem F.idem.mem, by
    simp only [mul_sub, sub_mul, he.idem, F.idem.idem, hF, hF']; abel⟩
  obtain ⟨k, hk, hk0⟩ := trace_idem F.idem.idem
  obtain ⟨l, hl, -⟩ := trace_idem he'.idem
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 => F.ne (hk0 h0)
  have hsum : m = l + k := by
    have : (m : ℂ) = l + k := by rw [← hm, ← hk, ← hl, ← trace_add, sub_add_cancel]
    exact_mod_cast this
  obtain ⟨r, hr, hr1, hr2⟩ := fac_pos hf F
  obtain ⟨s, hs, hs1, hs2⟩ := ih l (by omega) _ he' hl
  refine ⟨r + s, add_nonneg hr hs, ?_, fun h x => ?_⟩
  · push_cast
    rw [← hr1, ← hs1, ← trace_add, ← Matrix.mul_add, add_sub_cancel]
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hr hs).1 h
    rw [← add_sub_cancel F.e e, add_mulVec, map_add, hr2 rfl, hs2 rfl, add_zero]

/-- The trace of the Casimir operator of a matrix representation is nonnegative and vanishes
only for the zero representation. -/
theorem casE_pos_mat (hf : IsRep 𝔤 f) :
    0 ≤ (casE f).trace ∧ ((casE f).trace = 0 → ∀ x, f x = 0) := by
  have htr : (casE f).trace = (cmpT f).trace := by
    rw [casE, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [yb, map_sum, Finset.mul_sum, trace_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, mul_smul_comm, trace_smul, trace_mul_comm]; rfl
  obtain ⟨m, hm, -⟩ := trace_idem (e := (1 : Matrix (Fin 𝔤.D) (Fin 𝔤.D) ℂ)) (mul_one _)
  obtain ⟨r, hr, hr1, hr2⟩ := idem_pos hf m 1 _root_.StrongApprox.Idem.one hm
  rw [Matrix.mul_one, rm_trace] at hr1
  rw [htr, Rat.cast_injective hr1]
  refine ⟨hr, fun h x => rm_inj (K := ℂ) ?_⟩
  have := hr2 h (_root_.StrongApprox.rv ℂ x)
  rwa [one_mulVec, fC_rv, ← map_zero (rm ℂ)] at this

end Cmp

/-- The trace of the Casimir operator of a representation is nonnegative and vanishes only for
the zero representation. -/
theorem casE_pos {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    {f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M} (hf : IsRep 𝔤 f) :
    0 ≤ LinearMap.trace ℚ M (casE f) ∧
      (LinearMap.trace ℚ M (casE f) = 0 → ∀ x, f x = 0) := by
  let φ := LinearMap.toMatrixAlgEquiv (Module.finBasis ℚ M)
  let g : QVec 𝔤.D →ₗ[ℚ] QMat (finrank ℚ M) := φ.toLinearMap ∘ₗ f
  have hg : IsRep 𝔤 g := fun x y => by simp [g, hf x y]
  have hc : (casE g).trace = LinearMap.trace ℚ M (casE f) := by
    rw [LinearMap.trace_eq_matrix_trace ℚ (Module.finBasis ℚ M)]
    congr 1
    change _ = φ _
    simp [casE, g, map_sum]
  obtain ⟨h1, h2⟩ := casE_pos_mat hg
  rw [hc] at h1 h2
  exact ⟨h1, fun h x => φ.injective (by rw [map_zero]; exact h2 h x)⟩

end

end Expansion.Alg
