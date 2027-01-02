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

public import SuperApproximation.Nori.Dense
public import SuperApproximation.Product.LarsenPink
public import TauCeti.LinearAlgebra.Trace.Nilpotent
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# The representation of the affine model over a field of characteristic zero

The enveloping algebra of `f`, the identification of unipotent elements of the Levi factor
with exponentials of `f`, and Whitehead's lemma modulo an invariant subspace.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Coc

open Finset Matrix
open Shared (QMat QVec LieModel killing AffModel envF casimir yb eb casB casB_inv
  mul_mem_envF mem_envF inv_mem_envF casimir_mem casB_fmul fmul exists_common_den)
open Calculus.Ad (vec_eq_sum mat_eq_sum mat_ext)
open Expansion (ZMat zq exists_zq)
open StrongApprox hiding Mat

noncomputable section

abbrev Mx (D : ℕ) (R : Type) := Matrix (Fin D) (Fin D) R

/-! ### Generic facts -/

section Gen
variable {D : ℕ} {K : Type} [Field K] [CharZero K]

theorem trace_nil {x : Mx D K} (hx : IsNilpotent x) : x.trace = 0 :=
  (Matrix.isNilpotent_trace_of_isNilpotent hx).eq_zero

theorem nil_of_toE {x : Mx D K} (hx : IsNilpotent (toE x)) : IsNilpotent x := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, Matrix.toLinAlgEquiv'.injective ?_⟩
  change toE (x ^ k) = toE 0
  rw [map_pow, map_zero, hk]

/-- If `x = [x, t]` then `x` is nilpotent. -/
theorem nil_of_comm {x t : Mx D K} (h : x = x * t - t * x) : IsNilpotent x := by
  have e : @Bracket.bracket _ _ LieRing.ofAssociativeRing.toBracket (toE x) (toE t) = toE x := by
    change toE x * toE t - toE t * toE x = _
    rw [← map_mul, ← map_mul, ← map_sub, ← h]
  have := LinearMap.isNilpotent_lie_of_lie_lie_eq_zero (A := toE x) (B := toE t) (by
    rw [e]
    change toE x * toE x - toE x * toE x = 0
    exact sub_self _)
  rw [e] at this
  exact nil_of_toE this

/-- An ad-nilpotent element lies in the image of its adjoint operator. -/
theorem exists_br_self {𝔤 : LieModel} {x : Vec 𝔤.D K} (hx : Nil x) :
    ∃ y, ad 𝔤 K x *ᵥ y = x := by
  by_contra hn
  obtain ⟨φ, hφ, hR⟩ := Submodule.exists_le_ker_of_notMem
    (p := LinearMap.range (ad 𝔤 K x).mulVecLin) (v := x) hn
  let c : Vec 𝔤.D K := fun i => φ (Pi.single i 1)
  let w : Vec 𝔤.D K := rm K (killing 𝔤.ad)⁻¹ *ᵥ c
  have hw : ∀ z, (ad 𝔤 K z * ad 𝔤 K w).trace = φ z := fun z => by
    rw [← kill_pair, mulVec_mulVec, kill_mul_inv, one_mulVec]
    conv_rhs => rw [vec_eq_sum z]
    simp [dotProduct, c, map_sum]
  have h0 : ad 𝔤 K x *ᵥ w = 0 := by
    rw [← pr_ad w, ← pr_mul_ad]
    refine pr_eq fun z => ?_
    have : (ad 𝔤 K z * (ad 𝔤 K x * ad 𝔤 K w - ad 𝔤 K w * ad 𝔤 K x)).trace =
        (ad 𝔤 K (ad 𝔤 K z *ᵥ x) * ad 𝔤 K w).trace := by
      rw [jacobi, mul_sub, sub_mul, trace_sub, trace_sub, mul_assoc, ← mul_assoc _ (ad 𝔤 K w),
        trace_mul_comm _ (ad 𝔤 K x), mul_assoc]
    rw [this, hw, map_zero, mul_zero, trace_zero, ad_skew, map_neg, eq_comm, neg_eq_zero]
    exact hR ⟨z, rfl⟩
  have hc : Commute (ad 𝔤 K w) (ad 𝔤 K x) := by
    have := jacobi x w
    rw [h0, map_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  exact hφ (by rw [← hw]; exact trace_nil (hc.symm.isNilpotent_mul_right ⟨_, hx⟩))

end Gen

/-! ### Integral dual bases for the trace form -/

/-- `Σ k, tr (y b_k) a_k` over any ring. -/
def pjG {R : Type} [CommRing R] {D r : ℕ} (a b : Fin r → ZMat D) (y : Matrix (Fin D) (Fin D) R) :
    Matrix (Fin D) (Fin D) R :=
  ∑ k, (y * (Int.castRingHom R).mapMatrix (b k)).trace • (Int.castRingHom R).mapMatrix (a k)

theorem map_pjG {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {D r : ℕ}
    (a b : Fin r → ZMat D) (y : Matrix (Fin D) (Fin D) R) :
    φ.mapMatrix (pjG a b y) = pjG a b (φ.mapMatrix y) := by
  have e : ∀ z : ZMat D, φ.mapMatrix ((Int.castRingHom R).mapMatrix z) =
      (Int.castRingHom S).mapMatrix z := fun z => Matrix.ext fun i j => by simp
  simp only [pjG, map_sum]
  refine sum_congr rfl fun k _ => ?_
  have e2 : φ (y * (Int.castRingHom R).mapMatrix (b k)).trace =
      (φ.mapMatrix y * (Int.castRingHom S).mapMatrix (b k)).trace := by
    rw [← e, ← map_mul]; exact AddMonoidHom.map_trace φ _
  rw [← e2, ← e]
  exact Matrix.ext fun i j => by simp

theorem pjG_add {R : Type} [CommRing R] {D r : ℕ} (a b : Fin r → ZMat D)
    (y z : Matrix (Fin D) (Fin D) R) : pjG a b (y + z) = pjG a b y + pjG a b z := by
  simp [pjG, add_mul, add_smul, sum_add_distrib]

theorem pjG_smul {R : Type} [CommRing R] {D r : ℕ} (a b : Fin r → ZMat D) (c : R)
    (y : Matrix (Fin D) (Fin D) R) : pjG a b (c • y) = c • pjG a b y := by
  simp [pjG, smul_sum, mul_smul]

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-- Integral dual bases for the trace form on `envF f`, up to the factor `m`. -/
structure Dual where
  r : ℕ
  m : ℕ
  m_pos : 0 < m
  a : Fin r → ZMat M.n
  b : Fin r → ZMat M.n
  a_mem : ∀ k, zq _ (a k) ∈ envF M.f
  b_mem : ∀ k, zq _ (b k) ∈ envF M.f
  fix : ∀ y ∈ envF M.f, pjG a b y = m • y

theorem nonempty_dual : Nonempty (Dual M) := by
  let T : LinearMap.BilinForm ℚ (envF M.f) :=
    LinearMap.mk₂ ℚ (fun a b => ((a : QMat M.n) * b).trace)
      (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [mul_add])
      (fun _ _ _ => by simp)
  have hnd : T.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun a ha =>
    Subtype.ext (M.trace a a.2 fun z hz => ha ⟨z, hz⟩)
  let b := Module.finBasis ℚ (envF M.f)
  let a := T.dualBasis hnd b
  let r := Module.finrank ℚ (envF M.f)
  obtain ⟨N, hN, hden⟩ := exists_common_den fun t : Bool × Fin r × Fin M.n × Fin M.n =>
    ((if t.1 then a t.2.1 else b t.2.1 : envF M.f) : QMat M.n) t.2.2.1 t.2.2.2
  choose A hA using fun k => exists_zq (x := (N : ℚ) • (a k : QMat M.n))
    fun i j => hden (true, k, i, j)
  choose B hB using fun k => exists_zq (x := (N : ℚ) • (b k : QMat M.n))
    fun i j => hden (false, k, i, j)
  refine ⟨⟨r, N * N, Nat.mul_pos hN hN, A, B, fun k => ?_, fun k => ?_, fun y hy => ?_⟩⟩
  · rw [hA]; exact Submodule.smul_mem _ _ (a k).2
  · rw [hB]; exact Submodule.smul_mem _ _ (b k).2
  · have e : y = ∑ k, (y * b k).trace • (a k : QMat M.n) := by
      have := congrArg Subtype.val (a.sum_repr ⟨y, hy⟩).symm
      simpa [a, T] using this
    conv_rhs => rw [e]
    rw [smul_sum]
    refine sum_congr rfl fun k _ => ?_
    change (y * zq _ (B k)).trace • zq _ (A k) = _
    rw [hA, hB, mul_smul_comm, trace_smul, smul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    push_cast; simp only [smul_eq_mul]; ring

/-- Chosen dual bases. -/
def dual : Dual M := (nonempty_dual M).some

/-! ### Over `K` -/

variable (K : Type) [Field K] [CharZero K]

/-- The representation `f` over `K`. -/
def fk : Vec M.𝔤.D K →ₗ[K] Mx M.n K := extV K fun y => rm K (M.f y)

/-- `envF f` over `K`. -/
def envK : Submodule K (Mx M.n K) := spanK K (envF M.f)

/-- The Casimir operator over `K`. -/
def casK : Mx M.n K := rm K (casimir M.𝔤 M.f)

/-- Its inverse. -/
def casI : Mx M.n K := rm K (casimir M.𝔤 M.f)⁻¹

/-- The dual basis over `K`. -/
def yk (i : Fin M.𝔤.D) : Vec M.𝔤.D K := rv K (yb M.𝔤 i)

variable {M K}

@[simp] theorem fk_rv (x : QVec M.𝔤.D) : fk M K (rv K x) = rm K (M.f x) := by
  conv_rhs => rw [vec_eq_sum x]
  simp [fk, extV_apply, map_sum, rm_smul]

theorem fk_br (x y : Vec M.𝔤.D K) :
    fk M K (ad M.𝔤 K x *ᵥ y) = fk M K x * fk M K y - fk M K y * fk M K x :=
  extV_eq₂ (f := (br M.𝔤 K).compr₂ (fk M K))
    (g := ((LinearMap.mul K (Mx M.n K) - (LinearMap.mul K (Mx M.n K)).flip).compl₂ (fk M K)) ∘ₗ
        fk M K)
    (fun x y => by simp [M.f_lie, rm_mulVec]) x y

theorem rm_mem_envK {y : QMat M.n} (hy : y ∈ envF M.f) : rm K y ∈ envK M K := rm_mem_spanK hy

theorem envK_le {T : Submodule K (Mx M.n K)} (h : ∀ y ∈ envF M.f, rm K y ∈ T) : envK M K ≤ T :=
  spanK_le h

theorem fk_mem (x : Vec M.𝔤.D K) : fk M K x ∈ envK M K := by
  rw [fk, extV_apply]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (rm_mem_envK (mem_envF _))

theorem one_mem_envK : (1 : Mx M.n K) ∈ envK M K := map_one (rm K) ▸ rm_mem_envK M.one_mem

theorem mul_mem_envK {x y : Mx M.n K} (hx : x ∈ envK M K) (hy : y ∈ envK M K) :
    x * y ∈ envK M K :=
  bilin_mem_span (LinearMap.mul K _) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [LinearMap.mul_apply', ← map_mul]; exact rm_mem_envK (mul_mem_envF hx hy)) hx hy

theorem pow_mem_envK {x : Mx M.n K} (hx : x ∈ envK M K) (k : ℕ) : x ^ k ∈ envK M K := by
  induction k with
  | zero => exact one_mem_envK
  | succ k ih => rw [pow_succ]; exact mul_mem_envK ih hx

theorem lg_mem_envK {x : Mx M.n K} (hx : x ∈ envK M K) : lg x ∈ envK M K :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (pow_mem_envK (sub_mem hx one_mem_envK) k)

/-- Commuting with the image of `f` gives commuting with `envK`. -/
theorem comm_envK {c : Mx M.n K} (hc : ∀ x, c * fk M K x = fk M K x * c) {z : Mx M.n K}
    (hz : z ∈ envK M K) : c * z = z * c := by
  refine (envK_le (T := cent {c}) (fun y hy => ?_) hz c rfl).symm
  intro c' (e : c' = c)
  subst e
  symm
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨R, -, x, rfl⟩ := hy
    rw [map_list_prod, List.map_ofFn]
    refine (Commute.list_prod_right _ _ fun w hw => ?_).eq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
    have := hc (rv K (x i))
    rwa [fk_rv] at this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | smul r x _ hx => rw [rm_smul, smul_mul_assoc, mul_smul_comm, hx]

theorem zc_eq {D : ℕ} (z : ZMat D) : (Int.castRingHom K).mapMatrix z = rm K (zq D z) :=
  Matrix.ext fun i j => by simp

theorem pj_fix {y : Mx M.n K} (hy : y ∈ envK M K) :
    pjG (dual M).a (dual M).b y = (dual M).m • y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    have := congrArg (rm K) ((dual M).fix y hy)
    rw [map_nsmul] at this
    exact (map_pjG (Rat.castHom K) _ _ y).symm.trans this
  | zero => simp [pjG]
  | add x y _ _ hx hy => rw [pjG_add, hx, hy, smul_add]
  | smul r x _ hx => rw [pjG_smul, hx, smul_comm]

theorem mem_envK_of_pj {y : Mx M.n K} (h : pjG (dual M).a (dual M).b y = (dual M).m • y) :
    y ∈ envK M K := by
  have h1 : pjG (dual M).a (dual M).b y ∈ envK M K := Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (by rw [zc_eq]; exact rm_mem_envK ((dual M).a_mem k))
  rw [h, ← Nat.cast_smul_eq_nsmul K] at h1
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 (dual M).m_pos.ne')).1 h1

/-- Central nilpotent elements of `envK` vanish. -/
theorem eq_zero_of_central {c : Mx M.n K} (hc : c ∈ envK M K) (hn : IsNilpotent c)
    (hcen : ∀ x, c * fk M K x = fk M K x * c) : c = 0 := by
  have h := pj_fix hc
  have h0 : pjG (dual M).a (dual M).b c = 0 := sum_eq_zero fun k _ => by
    have hk : Commute c ((Int.castRingHom K).mapMatrix ((dual M).b k)) :=
      comm_envK hcen (by rw [zc_eq]; exact rm_mem_envK ((dual M).b_mem k))
    rw [trace_nil (hk.isNilpotent_mul_right hn), zero_smul]
  rw [h0, ← Nat.cast_smul_eq_nsmul K] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (Nat.cast_ne_zero.2 (dual M).m_pos.ne')

theorem fk_nil {x : Vec M.𝔤.D K} (hx : Nil x) : fk M K x ^ M.n = 0 := by
  obtain ⟨y, hy⟩ := exists_br_self hx
  exact pow_D (nil_of_comm (t := fk M K y) (by rw [← fk_br, hy]))

/-- A unipotent element of `envK` acting on `f` as `E x` is `ex (f x)`. -/
theorem eq_ex_fk {x : Vec M.𝔤.D K} (hx : Nil x) {s : Mx M.n K} (hs : s ∈ envK M K)
    (hn : (s - 1) ^ M.n = 0) (h : ∀ y, s * fk M K y = fk M K (E x *ᵥ y) * s) :
    s = ex (fk M K x) := by
  have hy := lg_pow hn
  have e1 : ex (lg s) = s := ex_lg hn
  have h2 : s * ex (-lg s) = 1 := by
    have := ex_mul_neg hy
    rwa [e1] at this
  have hd : ∀ y, fk M K (ad M.𝔤 K x *ᵥ y) = lg s * fk M K y - fk M K y * lg s := fun y => by
    have := log_intertwine (nil_toE' (ex_sub_pow hx))
      (IsNilpotent.isNilpotent_exp_sub_one (nil_cm hy)) (fk M K)
      (fun v => by
        rw [exp_cm hy, e1, toE_apply, h, mul_assoc, h2, mul_one]; rfl) y
    rwa [IsNilpotent.log_exp (nil_cm hy), cm_apply, ← lg_toE (ex_sub_pow hx), lg_ex hx] at this
  have hcen : ∀ y, (lg s - fk M K x) * fk M K y = fk M K y * (lg s - fk M K x) := fun y => by
    have := (hd y).symm.trans (fk_br x y)
    rw [sub_mul, mul_sub]
    rw [sub_eq_sub_iff_add_eq_add] at this ⊢
    rw [this, add_comm]
  have hmem := sub_mem (lg_mem_envK hs) (fk_mem x)
  have hcomm : Commute (lg s - fk M K x) (fk M K x) := hcen x
  have hnil : IsNilpotent (lg s - fk M K x) := by
    have h3 : Commute (lg s) (-fk M K x) := by
      have := (hcomm.add_left (Commute.refl _)).neg_right
      rwa [sub_add_cancel] at this
    rw [sub_eq_add_neg]
    exact h3.isNilpotent_add ⟨_, hy⟩ (IsNilpotent.neg ⟨_, fk_nil hx⟩)
  rw [← e1, sub_eq_zero.1 (eq_zero_of_central hmem hnil hcen)]

/-! ### Whitehead's lemma -/

theorem cas_inv {W : Type} [AddCommGroup W] [Module K W]
    (B : Vec M.𝔤.D K →ₗ[K] Vec M.𝔤.D K →ₗ[K] W) (z : Vec M.𝔤.D K) :
    ∑ i, B (ad M.𝔤 K z *ᵥ Pi.single i 1) (yk M K i) +
      ∑ i, B (Pi.single i 1) (ad M.𝔤 K z *ᵥ yk M K i) = 0 := by
  let F : Vec M.𝔤.D K →ₗ[K] W := ∑ i,
    ((B.flip (yk M K i) ∘ₗ (br M.𝔤 K).flip (Pi.single i 1)) +
      (B (Pi.single i 1) ∘ₗ (br M.𝔤 K).flip (yk M K i)))
  have hF : ∀ z, F z = ∑ i, B (ad M.𝔤 K z *ᵥ Pi.single i 1) (yk M K i) +
      ∑ i, B (Pi.single i 1) (ad M.𝔤 K z *ᵥ yk M K i) := fun z => by
    simp [F, sum_add_distrib]
  rw [← hF]
  refine extV_eq (f := F) (g := 0) (fun z => ?_) z
  rw [hF]
  let _ : Module ℚ W := Module.compHom W (Rat.castHom K)
  have hs : ∀ (r : ℚ) (w : W), r • w = (r : K) • w := fun _ _ => rfl
  let B' : QVec M.𝔤.D →ₗ[ℚ] QVec M.𝔤.D →ₗ[ℚ] W :=
    LinearMap.mk₂ ℚ (fun x y => B (rv K x) (rv K y)) (fun _ _ _ => by simp)
      (fun r _ _ => by rw [rv_smul, map_smul, hs]; rfl) (fun _ _ _ => by simp)
      (fun r _ _ => by rw [rv_smul, map_smul, hs])
  have := casB_inv B' z
  change ∑ i, B (rv K (M.𝔤.ad z *ᵥ eb i)) (rv K (yb M.𝔤 i)) +
    ∑ i, B (rv K (eb i)) (rv K (M.𝔤.ad z *ᵥ yb M.𝔤 i)) = 0 at this
  simp only [← rm_mulVec, rv_single] at this
  simpa only [yk, ad_rv, LinearMap.zero_apply] using this

theorem casK_eq : casK M K = ∑ i, fk M K (Pi.single i 1) * fk M K (yk M K i) := by
  rw [casK, ← casB_fmul, casB, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← rv_single, yk, fk_rv, fk_rv, ← map_mul]; rfl

theorem casI_mul : casI M K * casK M K = 1 := by
  rw [casI, casK, ← map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 M.cas), map_one]

theorem casK_mul : casK M K * casI M K = 1 := mul_eq_one_comm.1 casI_mul

/-- The contraction of a map `Δ` with the Casimir tensor. -/
def contr (Δ : Vec M.𝔤.D K →ₗ[K] Vec M.n K) : Vec M.n K := ∑ i, fk M K (Pi.single i 1) *ᵥ Δ (yk M K i)

theorem contract (Δ : Vec M.𝔤.D K →ₗ[K] Vec M.n K) (z : Vec M.𝔤.D K) :
    casK M K *ᵥ Δ z - fk M K z *ᵥ contr Δ =
      ∑ i, fk M K (Pi.single i 1) *ᵥ (Δ (ad M.𝔤 K z *ᵥ yk M K i) -
        fk M K z *ᵥ Δ (yk M K i) + fk M K (yk M K i) *ᵥ Δ z) := by
  let B : Vec M.𝔤.D K →ₗ[K] Vec M.𝔤.D K →ₗ[K] Vec M.n K :=
    LinearMap.mk₂ K (fun x y => fk M K x *ᵥ Δ y) (fun _ _ _ => by simp [add_mulVec])
      (fun _ _ _ => by simp [smul_mulVec]) (fun _ _ _ => by simp [mulVec_add])
      (fun _ _ _ => by simp [mulVec_smul])
  have h := cas_inv B z
  change ∑ i, fk M K (ad M.𝔤 K z *ᵥ Pi.single i 1) *ᵥ Δ (yk M K i) +
    ∑ i, fk M K (Pi.single i 1) *ᵥ Δ (ad M.𝔤 K z *ᵥ yk M K i) = 0 at h
  have hc : casK M K *ᵥ Δ z =
      ∑ i, fk M K (Pi.single i 1) *ᵥ fk M K (yk M K i) *ᵥ Δ z := by
    rw [casK_eq, sum_mulVec]; simp
  simp only [fk_br, sub_mulVec, ← mulVec_mulVec, sum_sub_distrib] at h
  simp only [hc, contr, mulVec_add, mulVec_sub, mulVec_sum, sum_add_distrib, sum_sub_distrib]
  rw [eq_neg_of_add_eq_zero_right h]; abel

theorem casI_comm (z : Vec M.𝔤.D K) : casI M K * fk M K z = fk M K z * casI M K := by
  have h : casK M K * fk M K z = fk M K z * casK M K := mat_ext fun v => by
    let Δ : Vec M.𝔤.D K →ₗ[K] Vec M.n K := LinearMap.applyₗ v ∘ₗ mulVecBilin K K ∘ₗ fk M K
    have hΔ : ∀ y, Δ y = fk M K y *ᵥ v := fun _ => rfl
    have := contract Δ z
    have hu : contr Δ = casK M K *ᵥ v := by
      rw [casK_eq, sum_mulVec]; simp [contr, hΔ]
    simp only [hΔ, hu, fk_br, sub_mulVec, ← mulVec_mulVec] at this
    have hz : ∀ a b : Vec M.n K, a - b - a + b = 0 := fun a b => by abel
    simp only [hz, mulVec_zero, sum_const_zero] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_eq_zero.1 this
  calc casI M K * fk M K z = casI M K * (fk M K z * casK M K) * casI M K := by
        rw [mul_assoc _ _ (casI M K), mul_assoc _ _ (casI M K), casK_mul, mul_one]
    _ = _ := by rw [← h, ← mul_assoc, casI_mul, one_mul]

variable {N : Submodule K (Vec M.n K)}

/-- `N` is stable under `envK`. -/
def Stab (N : Submodule K (Vec M.n K)) : Prop := ∀ y ∈ envK M K, ∀ v ∈ N, y *ᵥ v ∈ N

theorem stab_of (h : ∀ g, ∀ v ∈ N, repK K M.σ g *ᵥ v ∈ N) : Stab N := fun y hy v hv => by
  refine envK_le (T := N.comap (LinearMap.applyₗ v ∘ₗ mulVecBilin K K)) (fun y hy => ?_) hy
  have h1 : y ∈ Submodule.span ℚ (Set.range fun g => M.S g - 1) := by
    have := Submodule.mem_map_of_mem (f := LinearMap.fst ℚ (QMat M.n) (QVec M.n)) (M.dense y hy 0)
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  refine spanK_le ?_ (rm_mem_spanK' h1)
  rintro _ ⟨g, rfl⟩
  change rm K (M.S g - 1) *ᵥ v ∈ N
  rw [map_sub, map_one, sub_mulVec, one_mulVec]
  exact sub_mem (h g v hv) hv

theorem Stab.f (hN : Stab N) (x : Vec M.𝔤.D K) {v : Vec M.n K} (hv : v ∈ N) :
    fk M K x *ᵥ v ∈ N := hN _ (fk_mem x) v hv

theorem Stab.casI (hN : Stab N) {v : Vec M.n K} (hv : v ∈ N) : casI M K *ᵥ v ∈ N :=
  hN _ (rm_mem_envK (inv_mem_envF M.one_mem (casimir_mem _ _) M.cas)) v hv

theorem Stab.mem (hN : Stab N) {v : Vec M.n K} (h : ∀ x, fk M K x *ᵥ v ∈ N) : v ∈ N := by
  have : casK M K *ᵥ v ∈ N := by
    rw [casK_eq, sum_mulVec]
    exact N.sum_mem fun i _ => by rw [← mulVec_mulVec]; exact hN.f _ (h _)
  have := hN.casI this
  rwa [mulVec_mulVec, casI_mul, one_mulVec] at this

/-- The bracket of the semidirect product. -/
def sbr (a b : Vec M.𝔤.D K × Vec M.n K) : Vec M.𝔤.D K × Vec M.n K :=
  (ad M.𝔤 K a.1 *ᵥ b.1, fk M K a.1 *ᵥ b.2 - fk M K b.1 *ᵥ a.2)

/-- Whitehead's lemma modulo `N`. -/
theorem whitehead (hN : Stab N) (L : Submodule K (Vec M.𝔤.D K × Vec M.n K))
    (hsurj : ∀ x, ∃ u, (x, u) ∈ L) (hker : ∀ u, (0, u) ∈ L → u ∈ N)
    (hbr : ∀ a ∈ L, ∀ b ∈ L, sbr a b ∈ L) :
    ∃ w, ∀ a ∈ L, a.2 - fk M K a.1 *ᵥ w ∈ N := by
  let π : L →ₗ[K] Vec M.𝔤.D K := LinearMap.fst K _ _ ∘ₗ L.subtype
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun x =>
    let ⟨u, hu⟩ := hsurj x; ⟨⟨(x, u), hu⟩, rfl⟩)
  let Δ : Vec M.𝔤.D K →ₗ[K] Vec M.n K := LinearMap.snd K _ _ ∘ₗ L.subtype ∘ₗ σ
  have hΔ : ∀ x, (x, Δ x) ∈ L := fun x => by
    have e : ((σ x : L) : Vec M.𝔤.D K × Vec M.n K).1 = x := LinearMap.congr_fun hσ x
    have := (σ x).2
    rwa [← Prod.mk.eta (p := ((σ x : L) : Vec M.𝔤.D K × Vec M.n K)), e] at this
  have hdiff : ∀ x u, (x, u) ∈ L → u - Δ x ∈ N := fun x u hu => hker _ (by
    simpa using sub_mem hu (hΔ x))
  refine ⟨casI M K *ᵥ contr Δ, fun a ha => ?_⟩
  have h1 : casK M K *ᵥ Δ a.1 - fk M K a.1 *ᵥ contr Δ ∈ N := by
    rw [contract]
    refine N.sum_mem fun i _ => hN.f _ ?_
    have := neg_mem (hdiff _ _ (hbr _ (hΔ a.1) _ (hΔ (yk M K i))))
    convert this using 1
    simp only [sbr]; abel
  have h2 := hN.casI h1
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, casI_mul, one_mulVec, casI_comm,
    ← mulVec_mulVec] at h2
  simpa using add_mem (hdiff a.1 a.2 ha) h2

/-- The adjoint action of `(g, s, c)` on the semidirect product. -/
def sadj (g : Mx M.𝔤.D K) (s : Mx M.n K) (c : Vec M.n K) (a : Vec M.𝔤.D K × Vec M.n K) :
    Vec M.𝔤.D K × Vec M.n K := (g *ᵥ a.1, s *ᵥ a.2 - fk M K (g *ᵥ a.1) *ᵥ c)

theorem mem_of_sadj (hN : Stab N) {L : Submodule K (Vec M.𝔤.D K × Vec M.n K)}
    (hsurj : ∀ x, ∃ u, (x, u) ∈ L) {w : Vec M.n K}
    (hw : ∀ a ∈ L, a.2 - fk M K a.1 *ᵥ w ∈ N) {g g' : Mx M.𝔤.D K} {s : Mx M.n K}
    {c : Vec M.n K} (hg : g * g' = 1) (hs : s ∈ envK M K)
    (hsf : ∀ y, s * fk M K y = fk M K (g *ᵥ y) * s) (hL : ∀ a ∈ L, sadj g s c a ∈ L) :
    c - (s - 1) *ᵥ w ∈ N := by
  refine hN.mem fun x => ?_
  obtain ⟨u, hu⟩ := hsurj (g' *ᵥ x)
  have h1 := sub_mem (hN s hs _ (hw _ hu)) (hw _ (hL _ hu))
  have e : g *ᵥ (g' *ᵥ x) = x := by rw [mulVec_mulVec, hg, one_mulVec]
  simp only [sadj, e] at h1
  convert h1 using 1
  have e2 : s *ᵥ fk M K (g' *ᵥ x) *ᵥ w = fk M K x *ᵥ s *ᵥ w := by
    rw [mulVec_mulVec, hsf, e, ← mulVec_mulVec]
  rw [mulVec_sub, mulVec_sub, e2, sub_mulVec, one_mulVec, mulVec_sub]
  abel

end

end ProductTheory.Coc
