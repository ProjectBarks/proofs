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

public import SuperApproximation.Nori.Ideal
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Truncated exponentials and logarithms

`ex` and `lg` are the truncated series, defined over every field. In characteristic zero
they relate nilpotent elements of `𝔤 ⊗ K` to unipotent automorphisms.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix
open Shared (QMat QVec LieModel)
open Calculus.Ad (vec_eq_sum mat_eq_sum mat_ext)

noncomputable section

section Trunc
variable {D : ℕ} {R : Type} [Field R]

/-- The truncated exponential. -/
def ex (x : Mat D R) : Mat D R := ∑ i ∈ range D, ((i.factorial : R)⁻¹) • x ^ i

/-- The truncated logarithm. -/
def lg (u : Mat D R) : Mat D R := ∑ i ∈ range D, ((-1 : R) ^ (i + 1) / i) • (u - 1) ^ i

theorem pow_D {x : Mat D R} (hx : IsNilpotent x) : x ^ D = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hx
  have h2 : x.charpoly = Polynomial.X ^ Fintype.card (Fin D) := sub_eq_zero.mp h.eq_zero
  have h3 := Matrix.aeval_self_charpoly x
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3

/-- `F` intertwines the actions of `A` and `B`. -/
theorem sum_pow_intertwine {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] {A : Module.End R V} {B : Module.End R W} (F : V →ₗ[R] W)
    (h : ∀ v, F (A v) = B (F v)) (s : Finset ℕ) (c : ℕ → R) (v : V) :
    F ((∑ i ∈ s, c i • A ^ i) v) = (∑ i ∈ s, c i • B ^ i) (F v) := by
  have hp : ∀ i, F ((A ^ i) v) = (B ^ i) (F v) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  simp [LinearMap.sum_apply, map_sum, hp]

end Trunc

section Char0
variable {D : ℕ} {K : Type} [Field K] [CharZero K]

theorem rat_smul' {V : Type} [AddCommGroup V] [Module K V] [Module ℚ V] (q : ℚ) (y : V) :
    q • y = (q : K) • y := (Rat.cast_smul_eq_qsmul K q y).symm

theorem ex_eq {x : Mat D K} (hx : x ^ D = 0) : ex x = IsNilpotent.exp x := by
  rw [IsNilpotent.exp_eq_sum hx]
  exact sum_congr rfl fun i _ => by rw [rat_smul' (K := K)]; simp

theorem lg_eq {u : Mat D K} (hu : (u - 1) ^ D = 0) : lg u = IsNilpotent.log u := by
  rw [IsNilpotent.log_eq_sum hu]
  exact sum_congr rfl fun i _ => by rw [rat_smul' (K := K)]; simp

theorem lg_pow {u : Mat D K} (hu : (u - 1) ^ D = 0) : lg u ^ D = 0 := by
  rw [lg_eq hu]; exact IsNilpotent.pow_log_eq_zero hu

theorem ex_sub_pow {x : Mat D K} (hx : x ^ D = 0) : (ex x - 1) ^ D = 0 := by
  rw [ex_eq hx]; exact IsNilpotent.pow_exp_sub_one_eq_zero hx

theorem ex_lg {u : Mat D K} (hu : (u - 1) ^ D = 0) : ex (lg u) = u := by
  rw [ex_eq (lg_pow hu), lg_eq hu, IsNilpotent.exp_log ⟨_, hu⟩]

theorem lg_ex {x : Mat D K} (hx : x ^ D = 0) : lg (ex x) = x := by
  rw [lg_eq (ex_sub_pow hx), ex_eq hx, IsNilpotent.log_exp ⟨_, hx⟩]

theorem neg_pow_D {x : Mat D K} (hx : x ^ D = 0) : (-x) ^ D = 0 := by
  rw [neg_pow, hx, mul_zero]

theorem smul_pow_D {x : Mat D K} (hx : x ^ D = 0) (t : K) : (t • x) ^ D = 0 := by
  rw [smul_pow, hx, smul_zero]

theorem ex_mul_neg {x : Mat D K} (hx : x ^ D = 0) : ex x * ex (-x) = 1 := by
  rw [ex_eq hx, ex_eq (neg_pow_D hx), IsNilpotent.exp_mul_exp_neg_self ⟨_, hx⟩]

theorem ex_add {x y : Mat D K} (hc : Commute x y) (hx : x ^ D = 0) (hy : y ^ D = 0) :
    ex (x + y) = ex x * ex y := by
  rw [ex_eq hx, ex_eq hy, ex_eq (pow_D (hc.isNilpotent_add ⟨_, hx⟩ ⟨_, hy⟩)),
    IsNilpotent.exp_add_of_commute hc ⟨_, hx⟩ ⟨_, hy⟩]

theorem ex_zero : ex (0 : Mat D K) = 1 := by
  rw [ex_eq (pow_D IsNilpotent.zero), IsNilpotent.exp_zero]

theorem ex_nsmul {x : Mat D K} (hx : x ^ D = 0) (t : ℕ) : ex ((t : K) • x) = ex x ^ t := by
  induction t with
  | zero => simp [ex_zero]
  | succ t ih =>
    rw [Nat.cast_succ, add_smul, one_smul,
      ex_add ((Commute.refl x).smul_left _) (smul_pow_D hx _) hx, ih, pow_succ]

theorem ex_smul (x : Mat D K) (t : K) :
    ex (t • x) = ∑ i ∈ range D, t ^ i • ((i.factorial : K)⁻¹ • x ^ i) :=
  sum_congr rfl fun i _ => by rw [smul_pow, smul_comm]

theorem comm_ex {x z : Mat D K} (h : Commute z x) : Commute z (ex x) :=
  Commute.sum_right _ _ _ fun _ _ => (h.pow_right _).smul_right _

theorem comm_lg {u z : Mat D K} (h : Commute z u) : Commute z (lg u) :=
  Commute.sum_right _ _ _ fun _ _ => ((h.sub_right (Commute.one_right z)).pow_right _).smul_right _

theorem conj_pow' {g g' : Mat D K} (h1 : g * g' = 1) (x : Mat D K) (n : ℕ) :
    (g * x * g') ^ n = g * x ^ n * g' := by
  have h2 : g' * g = 1 := mul_eq_one_comm.1 h1
  exact Units.conj_pow ⟨g, g', h1, h2⟩ x n

theorem ex_conj {g g' : Mat D K} (h1 : g * g' = 1) (x : Mat D K) :
    ex (g * x * g') = g * ex x * g' := by
  simp only [ex, conj_pow' h1, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]

/-! ### Intertwining -/

/-- Matrices as endomorphisms. -/
def toE : Mat D K →ₐ[K] Module.End K (Vec D K) := Matrix.toLinAlgEquiv'.toAlgHom

@[simp] theorem toE_apply (x : Mat D K) (v : Vec D K) : toE x v = x *ᵥ v := rfl

/-- The commutator operator. -/
def cm (x : Mat D K) : Module.End K (Mat D K) :=
  LinearMap.mulLeft K x + LinearMap.mulRight K (-x)

@[simp] theorem cm_apply (x y : Mat D K) : cm x y = x * y - y * x := by
  simp [cm, sub_eq_add_neg]

theorem exp_end {V : Type} [AddCommGroup V] [Module K V] [Module ℚ V] {A : Module.End K V}
    {n : ℕ} (h : A ^ n = 0) : IsNilpotent.exp A = ∑ i ∈ range n, ((i.factorial : K)⁻¹) • A ^ i := by
  rw [IsNilpotent.exp_eq_sum h]
  exact sum_congr rfl fun i _ => by rw [rat_smul' (K := K)]; simp

theorem log_end {V : Type} [AddCommGroup V] [Module K V] [Module ℚ V] {A : Module.End K V}
    {n : ℕ} (h : (A - 1) ^ n = 0) :
    IsNilpotent.log A = ∑ i ∈ range n, ((-1 : K) ^ (i + 1) / i) • (A - 1) ^ i := by
  rw [IsNilpotent.log_eq_sum h]
  exact sum_congr rfl fun i _ => by rw [rat_smul' (K := K)]; simp

theorem exp_intertwine {V W : Type} [AddCommGroup V] [Module K V] [Module ℚ V] [AddCommGroup W]
    [Module K W] [Module ℚ W] {A : Module.End K V} {B : Module.End K W} (hA : IsNilpotent A)
    (hB : IsNilpotent B) (F : V →ₗ[K] W) (h : ∀ v, F (A v) = B (F v)) (v : V) :
    F (IsNilpotent.exp A v) = IsNilpotent.exp B (F v) := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  rw [exp_end (pow_eq_zero_of_le (Nat.le_add_right a b) ha),
    exp_end (pow_eq_zero_of_le (Nat.le_add_left b a) hb)]
  exact sum_pow_intertwine F h _ _ v

theorem log_intertwine {V W : Type} [AddCommGroup V] [Module K V] [Module ℚ V] [AddCommGroup W]
    [Module K W] [Module ℚ W] {A : Module.End K V} {B : Module.End K W} (hA : IsNilpotent (A - 1))
    (hB : IsNilpotent (B - 1)) (F : V →ₗ[K] W) (h : ∀ v, F (A v) = B (F v)) (v : V) :
    F (IsNilpotent.log A v) = IsNilpotent.log B (F v) := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  rw [log_end (pow_eq_zero_of_le (Nat.le_add_right a b) ha),
    log_end (pow_eq_zero_of_le (Nat.le_add_left b a) hb)]
  exact sum_pow_intertwine F (fun v => by simp [h]) _ _ v

theorem nil_toE {x : Mat D K} (hx : x ^ D = 0) : IsNilpotent (toE x) := IsNilpotent.map ⟨_, hx⟩ _

theorem ex_toE {x : Mat D K} (hx : x ^ D = 0) (v : Vec D K) :
    ex x *ᵥ v = IsNilpotent.exp (toE x) v := by
  rw [ex_eq hx, ← IsNilpotent.map_exp ⟨_, hx⟩, toE_apply]

theorem lg_toE {u : Mat D K} (hu : (u - 1) ^ D = 0) (v : Vec D K) :
    lg u *ᵥ v = IsNilpotent.log (toE u) v := by
  rw [lg_eq hu, ← IsNilpotent.map_log ⟨_, hu⟩, toE_apply]

theorem nil_toE' {u : Mat D K} (hu : (u - 1) ^ D = 0) : IsNilpotent (toE u - 1) := by
  rw [← map_one toE, ← map_sub]; exact nil_toE hu

theorem nil_L {x : Mat D K} (hx : x ^ D = 0) : IsNilpotent (LinearMap.mulLeft K x) :=
  ⟨D, by rw [LinearMap.pow_mulLeft, hx]; simp⟩
theorem nil_R {x : Mat D K} (hx : x ^ D = 0) : IsNilpotent (LinearMap.mulRight K x) :=
  ⟨D, by rw [LinearMap.pow_mulRight, hx]; simp⟩
theorem comm_LR (x y : Mat D K) : Commute (LinearMap.mulLeft K x) (LinearMap.mulRight K y) :=
  LinearMap.ext fun z => (mul_assoc x z y).symm
theorem nil_cm {x : Mat D K} (hx : x ^ D = 0) : IsNilpotent (cm x) :=
  (comm_LR x (-x)).isNilpotent_add (nil_L hx) (nil_R (neg_pow_D hx))

theorem exp_cm {x : Mat D K} (hx : x ^ D = 0) (y : Mat D K) :
    IsNilpotent.exp (cm x) y = ex x * y * ex (-x) := by
  rw [cm, IsNilpotent.exp_add_of_commute (comm_LR _ _) (nil_L hx) (nil_R (neg_pow_D hx)),
    Module.End.mul_apply, IsNilpotent.exp_mulRight_apply ⟨_, neg_pow_D hx⟩,
    IsNilpotent.exp_mulLeft_apply ⟨_, hx⟩, ex_eq hx, ex_eq (neg_pow_D hx), mul_assoc]

/-! ### Coefficients of polynomial curves -/

/-- The coefficients of a polynomial curve with values in a subspace at the integers lie in
the subspace. -/
theorem coeff_mem {V : Type} [AddCommGroup V] [Module K V] (S : Submodule K V) (n : ℕ)
    (c : ℕ → V) (h : ∀ t : ℕ, ∑ i ∈ range n, (t : K) ^ i • c i ∈ S) {k : ℕ} (hk : k < n) :
    c k ∈ S := by
  by_contra hn
  obtain ⟨f, hf, hS⟩ := Submodule.exists_le_ker_of_notMem hn
  let p : Polynomial K := ∑ i ∈ range n, Polynomial.C (f (c i)) * Polynomial.X ^ i
  have hz : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_)
    rintro _ ⟨t, rfl⟩
    have h1 : f (∑ i ∈ range n, (t : K) ^ i • c i) = 0 := hS (h t)
    change p.eval _ = 0
    rw [← h1]
    simp only [p, Polynomial.eval_finsetSum, map_sum, map_smul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, mul_comm]
  have : p.coeff k = f (c k) := by simp [p, Polynomial.finsetSum_coeff, hk]
  rw [hz, Polynomial.coeff_zero] at this
  exact hf this.symm

/-- A subspace stable under the powers of `ex x` is stable under `x`. -/
theorem mem_of_ex_pow {x : Mat D K} (hx : x ^ D = 0) (S : Submodule K (Vec D K)) {v : Vec D K}
    (h : ∀ t : ℕ, (ex x ^ t) *ᵥ v ∈ S) : x *ᵥ v ∈ S := by
  rcases Nat.lt_or_ge 1 D with hD | hD
  · have := coeff_mem S D (fun i => (i.factorial : K)⁻¹ • (x ^ i *ᵥ v)) (k := 1) (fun t => by
      have := h t
      rw [← ex_nsmul hx, ex_smul, sum_mulVec] at this
      simpa only [smul_mulVec] using this) hD
    simpa using this
  · rw [← pow_one x, pow_eq_zero_of_le hD hx]; simp

end Char0

/-! ### In the Lie algebra -/

variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K]

/-- `x` is ad-nilpotent. -/
def Nil (x : Vec 𝔤.D K) : Prop := ad 𝔤 K x ^ 𝔤.D = 0

/-- The exponential of `ad x`. -/
def E (x : Vec 𝔤.D K) : Mat 𝔤.D K := ex (ad 𝔤 K x)

/-- The logarithm of a unipotent automorphism. -/
def Lg (u : Mat 𝔤.D K) : Vec 𝔤.D K := pr 𝔤 K (lg u)

namespace Nil
variable {x : Vec 𝔤.D K} (hx : Nil x)
include hx

theorem smul (t : K) : Nil (t • x) := by rw [Nil, map_smul]; exact smul_pow_D hx t
theorem neg : Nil (-x) := by rw [Nil, map_neg]; exact neg_pow_D hx

theorem inv : E x * E (-x) = 1 := by rw [E, E, map_neg]; exact ex_mul_neg hx

theorem aut : Aut (E x) := by
  refine ⟨⟨⟨⟨_, _, hx.inv, mul_eq_one_comm.1 hx.inv⟩, rfl⟩, fun y => ?_⟩,
    mem_EK.2 fun k => (comm_ex (z := rm K (zf 𝔤 k)) (comm_EK_ZK (ad_mem_EK x) (zf_mem k)).symm).eq.symm⟩
  have := exp_intertwine (nil_toE hx) (nil_cm hx) (ad 𝔤 K) (fun v => by rw [cm_apply]; exact jacobi x v) y
  rw [exp_cm hx, ← ex_toE hx] at this
  rw [E, this, mul_assoc, mul_eq_one_comm.1 (ex_mul_neg hx), mul_one]

theorem lg : Lg (E x) = x := by rw [Lg, E, lg_ex hx, pr_ad]

theorem nsmul (t : ℕ) : E ((t : K) • x) = E x ^ t := by rw [E, E, map_smul, ex_nsmul hx]

theorem conj {g g' : Mat 𝔤.D K} (hg : IsHom g) (h1 : g * g' = 1) :
    Nil (g *ᵥ x) ∧ E (g *ᵥ x) = g * E x * g' := by
  rw [Nil, E, E, ← hg.conj h1, conj_pow' h1, hx, ex_conj h1]; simp

theorem cut {e : Mat 𝔤.D K} (he : Idem e) : Nil (e *ᵥ x) ∧ e * E (e *ᵥ x) = e * E x := by
  rw [Nil, E, E, ← ZK_mul_ad he.mem]
  have hc : Commute e (ad 𝔤 K x) := (comm_EK_ZK (ad_mem_EK x) he.mem).symm
  refine ⟨by rw [hc.mul_pow, hx, mul_zero], ?_⟩
  simp only [ex, mul_sum, mul_smul_comm, hc.mul_pow]
  have : ∀ i, e * e ^ i = e := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, he.idem]
  simp only [← mul_assoc, this]

theorem stable {S : Submodule K (Vec 𝔤.D K)} {v : Vec 𝔤.D K} (h : ∀ t : ℕ, (E x ^ t) *ᵥ v ∈ S) :
    ad 𝔤 K x *ᵥ v ∈ S := mem_of_ex_pow hx S h

end Nil

theorem E_zero : E (0 : Vec 𝔤.D K) = 1 := by rw [E, map_zero, ex_zero]

/-- Unipotent automorphisms are exponentials. -/
theorem Aut.unip {u u' : Mat 𝔤.D K} (hu : Aut u) (h1 : u * u' = 1) (hn : (u - 1) ^ 𝔤.D = 0) :
    Nil (Lg u) ∧ E (Lg u) = u := by
  have hx := lg_pow hn
  have e1 : ex (lg u) = u := ex_lg hn
  have e2 : ex (-lg u) = u' := by
    have := ex_mul_neg hx
    rw [e1] at this
    calc ex (-lg u) = u' * (u * ex (-lg u)) := by
          rw [← mul_assoc, mul_eq_one_comm.1 h1, one_mul]
      _ = u' := by rw [this, mul_one]
  have hd : IsDer (lg u) := fun y => by
    have := log_intertwine (nil_toE' hn) (IsNilpotent.isNilpotent_exp_sub_one (nil_cm hx))
      (ad 𝔤 K) (fun v => by rw [exp_cm hx, e1, e2, hu.conj h1, toE_apply]) y
    rwa [IsNilpotent.log_exp (nil_cm hx), cm_apply, ← lg_toE hn] at this
  rw [Lg, Nil, E, hd.eq]; exact ⟨hx, e1⟩

end

end StrongApprox
