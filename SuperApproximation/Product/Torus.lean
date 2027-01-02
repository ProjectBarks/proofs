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

public import SuperApproximation.Product.Hierarchy
public import SuperApproximation.Product.Escape
public import SuperApproximation.Product.Cartan

/-!
# Tori, walls, conjugacy classes and normalizers

For a root frame `C`, the torus `C.T` consists of the automorphisms fixing the Cartan
subalgebra pointwise. Elements of the torus with pairwise distinct eigenvalues are `Good`.
The remaining elements lie on walls of smaller dimension, and the conjugacy class of a good
element has dimension at most the number of roots, because the power sums are constant on it.
-/

@[expose] public section

set_option linter.all false

open Matrix Module Shared.Dim
open StrongApprox hiding Mat Vec
open Shared (LieModel)
open Calculus.Ad (mat_ext)

namespace ProductTheory

noncomputable section

section Gen
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem mdir_trace (g v : Mat ι K) (A : Mat ι (MP ι K)) :
    mdir g v A.trace = (A.map (mdir g v)).trace := by
  unfold mdir dir Matrix.trace
  rw [dd_sum]; rfl

theorem ev_pow (g : Mat ι K) (k : ℕ) : (gen ι K ^ k).map (ev g) = g ^ k := by
  rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, ev_gen]

theorem ev_trace_pow (g : Mat ι K) (k : ℕ) : ev g (gen ι K ^ k).trace = (g ^ k).trace := by
  rw [AddMonoidHom.map_trace, ev_pow]

theorem trace_mdir_pow (g v : Mat ι K) (k j : ℕ) :
    (g ^ j * (gen ι K ^ k).map (mdir g v)).trace = k * (g ^ (j + k - 1) * v).trace := by
  induction k generalizing j with
  | zero =>
    have : (gen ι K ^ 0).map (mdir g v) = 0 := by
      rw [pow_zero, ← show (cst 1 : Mat ι (MP ι K)) = 1 from Matrix.map_one _ (map_zero _)
        (map_one _), mdir_cst]
    rw [this]; simp
  | succ k ih =>
    rw [pow_succ, mdir_mul, ev_pow, ev_gen, mdir_gen, Matrix.mul_add, trace_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_add, trace_mul_comm _ g,
      ← Matrix.mul_assoc, ← pow_succ', ih]
    rcases k with _ | k
    · simp
    · rw [show j + 1 + (k + 1) - 1 = j + (k + 1) by omega,
        show j + (k + 1 + 1) - 1 = j + (k + 1) by omega]
      push_cast; ring

/-- If the power sums are constant on `S`, their derivatives vanish on tangent vectors. -/
theorem tan_trace [CharZero K] {S : Set (Mat ι K)} {g v : Mat ι K} (hv : v ∈ tan S g) (k : ℕ)
    (h : ∀ x ∈ S, (x ^ (k + 1)).trace = (g ^ (k + 1)).trace) : (g ^ k * v).trace = 0 := by
  have := mem_tan.1 hv ((gen ι K ^ (k + 1)).trace - MvPolynomial.C (g ^ (k + 1)).trace)
    fun x hx => by rw [map_sub, ev_trace_pow, ev_C, h x hx, sub_self]
  rw [mdir_sub, mdir_C, sub_zero, mdir_trace] at this
  have h2 := trace_mdir_pow g v (k + 1) 0
  rw [pow_zero, Matrix.one_mul, zero_add, Nat.add_sub_cancel] at h2
  rw [h2] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)

/-- Upper bound on the dimension from tangent spaces. -/
theorem mdim_of_tan [CharZero K] {S : Set (Mat ι K)} {d : ℕ}
    (h : ∀ g ∈ S, finrank K (tan S g) ≤ d) : MDim S (d + 1) := by
  refine dimLt_of_tan fun s hs v hv hli => ?_
  let w : Fin (d + 1) → tan S (ofCo s) := fun k =>
    ⟨ofCo (v k), fun P hP => hv k P (mvan_iff.2 hP)⟩
  let E : (ι × ι → K) →ₗ[K] Mat ι K :=
    { toFun := ofCo, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hw : LinearIndependent K w := LinearIndependent.of_comp (tan S (ofCo s)).subtype
    (hli.map' E (LinearMap.ker_eq_bot.2 fun a b h => congrArg co h))
  have := hw.fintype_card_le_finrank.trans (h _ hs)
  simp at this

theorem conj_pow {g g' : Mat ι K} (e : g * g' = 1) (x : Mat ι K) (k : ℕ) :
    (g * x * g') ^ k = g * x ^ k * g' := by
  induction k with
  | zero => simp [e]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g' g, mul_comm_one e, Matrix.one_mul]

theorem trace_conj {g g' : Mat ι K} (e : g * g' = 1) (x : Mat ι K) :
    (g * x * g').trace = x.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, mul_comm_one e, Matrix.one_mul]

theorem gram_conj {g g' : Mat ι K} (e : g * g' = 1) (m : ℕ) (x : Mat ι K) :
    gram m (g * x * g') = gram m x := by
  simp only [gram, conj_pow e, trace_conj e]

theorem gram_conj_sub {g g' : Mat ι K} (e : g * g' = 1) (m : ℕ) (x : Mat ι K) :
    gram m (g * x * g' - 1) = gram m (x - 1) := by
  rw [← gram_conj e m (x - 1), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e]

/-- The polynomial `g ↦ gram m (L (g - 1))`. -/
def gramP (m : ℕ) (L : Mat ι K →ₗ[K] Mat ι K) : MP ι K := gram m (linM L - cst (L 1))

theorem map_sub' {A : Type} [CommRing A] (f : MP ι K →+* A) (M N : Mat ι (MP ι K)) :
    (M - N).map f = M.map f - N.map f := Matrix.map_sub _ (map_sub f) M N

theorem ev_gramP (m : ℕ) (L : Mat ι K →ₗ[K] Mat ι K) (g : Mat ι K) :
    ev g (gramP m L) = gram m (L (g - 1)) := by
  rw [gramP, map_gram, map_sub', ev_linM, ev_cst, map_sub]

theorem evS_gramP (m : ℕ) (L : Mat ι K →ₗ[K] Mat ι K) (y : Mat ι K)
    (h : gram m (L y) ≠ 0) : evS (expS 1 y) (gramP m L) ≠ 0 := by
  rw [gramP, map_gram, map_sub', evS_cst]
  set A := (linM L).map (evS (expS 1 y)) - (L 1).map PowerSeries.C with hA
  have h0 : ∀ i j, PowerSeries.coeff 0 (A i j) = 0 := fun i j => by
    have := congrFun (congrFun (cf_linM (expS 1 y) L 0) i) j
    rw [cf_zero_expS, cf_apply] at this
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, Matrix.map_apply] at this
    simp [hA, this]
  have h1 : (Matrix.of fun i j => shift (A i j)).map PowerSeries.constantCoeff = L y := by
    ext i j
    have := congrFun (congrFun (cf_linM (expS 1 y) L 1) i) j
    rw [cf_one_expS, cf_apply, Matrix.one_mul] at this
    rw [Matrix.map_apply] at this
    simp [hA, this, PowerSeries.coeff_C]
  have h2 : A = (PowerSeries.X : PowerSeries K) • Matrix.of fun i j => shift (A i j) := by
    ext1 i j; exact (X_mul_shift (h0 i j)).symm
  rw [h2, gram_smul]
  refine mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) fun h3 => h ?_
  rw [← h1, ← map_gram, h3, map_zero]

end Gen

variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K]

namespace Fac
variable (F : Fac 𝔤 K)

/-- `g` has at least `n + 1` distinct eigenvalues. -/
def Good (g : Mat (Fin 𝔤.D) K) : Prop := gram (F.n + 1) (g - 1) ≠ 0

/-- The projection of `g` to the factor is regular. -/
def Seed (g : Mat (Fin 𝔤.D) K) : Prop := gram (F.n + 1) (ad 𝔤 K (F.ell (g - 1))) ≠ 0

/-- The conjugacy class. -/
def cls (t : Mat (Fin 𝔤.D) K) : Set (Mat (Fin 𝔤.D) K) := {y | ∃ g ∈ F.G, g * t * invL g = y}

variable {F}

theorem good_conj {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (x : Mat (Fin 𝔤.D) K) :
    F.Good (g * x * invL g) ↔ F.Good x := by rw [Good, Good, gram_conj_sub (mul_inv hg)]

theorem comm_ad_iff {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (x : Fin 𝔤.D → K) :
    g * ad 𝔤 K x = ad 𝔤 K x * g ↔ g *ᵥ x = x := by
  rw [hg.1.hom]
  refine ⟨fun h => ad_inj (𝔤 := 𝔤) ?_, fun h => by rw [h]⟩
  have := congrArg (· * invL g) h
  simpa only [Matrix.mul_assoc, mul_inv hg, Matrix.mul_one] using this

theorem cls_sub {t : Mat (Fin 𝔤.D) K} (ht : t ∈ F.G) : F.cls t ⊆ F.G := by
  rintro _ ⟨g, hg, rfl⟩; exact conj_mem hg ht

theorem conj_back {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (x : Mat (Fin 𝔤.D) K) :
    invL g * (g * x * invL g) * g = x := by
  simp only [← Matrix.mul_assoc, inv_mul hg, Matrix.one_mul]
  rw [Matrix.mul_assoc, inv_mul hg, Matrix.mul_one]

theorem conj_back' {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (x : Mat (Fin 𝔤.D) K) :
    g * (invL g * x * g) * invL g = x := by
  have := conj_back (inv_mem hg) x
  rwa [inv_inv hg] at this

theorem comm_conj {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (x y : Mat (Fin 𝔤.D) K) :
    (g * x * invL g) * (g * y * invL g) = (g * y * invL g) * (g * x * invL g) ↔ x * y = y * x := by
  have key : ∀ a b : Mat (Fin 𝔤.D) K, (g * a * invL g) * (g * b * invL g) = g * (a * b) * invL g :=
    fun a b => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (invL g) g, inv_mul hg, Matrix.one_mul]
  rw [key, key]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (fun z => invL g * z * g) h
  simpa only [conj_back hg] using this

/-- Conjugation does not increase dimension. -/
theorem mdim_conj {g : Mat (Fin 𝔤.D) K} {S T : Set (Mat (Fin 𝔤.D) K)} {d : ℕ}
    (h : ∀ x ∈ S, invL g * x * g ∈ T) (hT : MDim T d) (hg : g ∈ F.G) : MDim S d := by
  have h1 : MDim ((fun x => g * x * invL g) '' T) d := (isMMap_mul g (invL g)).dim hT
  refine MDim.mono (fun x hx => ?_) le_rfl h1
  exact ⟨_, h x hx, conj_back' hg x⟩

end Fac

namespace Frame
variable {F : Fac 𝔤 K} (C : Frame F)

theorem n_pos : 0 < C.n := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have := C.pos
  rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at this
  push Not at this
  obtain ⟨x, hx, hne⟩ := this
  exact hne (C.sep x hx fun i => absurd i.2 (by omega))

variable {C}

theorem Diag.mul {a0 b0 : K} {a b : Fin C.n → K} {M N : Mat (Fin 𝔤.D) K} (hM : C.Diag a0 a M)
    (hN : C.Diag b0 b N) : C.Diag (a0 * b0) (fun i => a i * b i) (M * N) :=
  ⟨fun i => by rw [← mulVec_mulVec, hN.root, mulVec_smul, hM.root, smul_smul, mul_comm],
    fun w hw => by rw [← mulVec_mulVec, hN.base w hw, mulVec_smul, hM.base w hw, smul_smul,
      mul_comm]⟩

theorem Diag.ext {c0 : K} {c : Fin C.n → K} {M N : Mat (Fin 𝔤.D) K} (hM : C.Diag c0 c M)
    (hN : C.Diag c0 c N) : M = N := mat_ext fun w => by rw [hM.apply, hN.apply]

theorem Diag.comm {a0 b0 : K} {a b : Fin C.n → K} {M N : Mat (Fin 𝔤.D) K} (hM : C.Diag a0 a M)
    (hN : C.Diag b0 b N) : M * N = N * M := by
  have := hN.mul hM
  rw [mul_comm b0, show (fun i => b i * a i) = fun i => a i * b i from funext fun _ => mul_comm _ _]
    at this
  exact (hM.mul hN).ext this

theorem Diag.sub_one {c0 : K} {c : Fin C.n → K} {M : Mat (Fin 𝔤.D) K} (hM : C.Diag c0 c M) :
    C.Diag (c0 - 1) (fun i => c i - 1) (M - 1) :=
  ⟨fun i => by rw [sub_mulVec, one_mulVec, hM.root, sub_smul, one_smul],
    fun w hw => by rw [sub_mulVec, one_mulVec, hM.base w hw, sub_smul, one_smul]⟩

theorem Diag.good_iff {c : Fin C.n → K} {M : Mat (Fin 𝔤.D) K} (hM : C.Diag 1 c M)
    (hn : C.n = F.n) : F.Good M ↔ Dist 1 c := by
  rw [Fac.Good, ← hn, hM.sub_one.gram_iff]
  simp [Dist, Function.Injective, sub_eq_zero]

/-! ### The torus -/

variable (C)

/-- The torus of the frame. -/
def T : Set (Mat (Fin 𝔤.D) K) := {g ∈ F.G | ∀ x ∈ C.h, g *ᵥ x = x}

/-- The eigenvalue on the `i`-th root line. -/
def eig (i : Fin C.n) : Mat (Fin 𝔤.D) K →ₗ[K] K := C.φ i ∘ₗ appL (C.v i)

theorem eig_apply (i : Fin C.n) (g : Mat (Fin 𝔤.D) K) : C.eig i g = C.φ i (g *ᵥ C.v i) := rfl

variable {C}

theorem T_grp : MGrp C.T :=
  Fac.G_grp.sep (fun g => ∀ x ∈ C.h, g *ᵥ x = x) (fun x _ => one_mulVec x)
    (fun a _ b _ ha hb x hx => by rw [← mulVec_mulVec, hb x hx, ha x hx])
    fun a _ b _ e ha x hx => by
      conv_lhs => rw [← ha x hx]
      rw [mulVec_mulVec, mul_comm_one e, one_mulVec]

theorem T_sub : C.T ⊆ F.G := fun _ h => h.1

theorem T_diag {g : Mat (Fin 𝔤.D) K} (hg : g ∈ C.T) : C.Diag 1 (fun i => C.eig i g) g :=
  C.diag_of_fix hg.1 hg.2

theorem T_comm {g h : Mat (Fin 𝔤.D) K} (hg : g ∈ C.T) (hh : h ∈ C.T) : g * h = h * g :=
  (T_diag hg).comm (T_diag hh)

theorem mem_T_of_comm {c0 : K} {c : Fin C.n → K} {M g : Mat (Fin 𝔤.D) K} (hM : C.Diag c0 c M)
    (hd : Dist c0 c) (hg : g ∈ F.G) (hc : g * M = M * g) : g ∈ C.T :=
  ⟨hg, fun _ hx => hM.fix hd hg hc hx⟩

theorem comm_iff (hn : C.n = F.n) {t g : Mat (Fin 𝔤.D) K} (ht : t ∈ C.T) (hG : F.Good t)
    (hg : g ∈ F.G) : g * t = t * g ↔ g ∈ C.T :=
  ⟨mem_T_of_comm (T_diag ht) (((T_diag ht).good_iff hn).1 hG) hg, fun h => T_comm h ht⟩

/-- Elements of the factor killing a generic element of the Cartan lie in it. -/
theorem mem_h_of_comm {x y : Fin 𝔤.D → K} (hx : x ∈ C.h) (hd : Dist 0 fun i => C.α i x)
    (hy : y ∈ F.sp) (h : ad 𝔤 K y *ᵥ x = 0) : y ∈ C.h :=
  (diag_ad hx).eig_base hd (by rw [ad_skew, h, neg_zero, zero_smul]) hy

theorem lie_T {H : Set (Mat (Fin 𝔤.D) K)} (hH : H ⊆ C.T) {y : Fin 𝔤.D → K} (hy : y ∈ F.sp)
    (h : ad 𝔤 K y ∈ lie H) : y ∈ C.h := by
  obtain ⟨x, hx, hd⟩ := C.exists_dist
  exact mem_h_of_comm hx hd hy (lie_fix h fun g hg => (hH hg).2 x hx)

theorem mdim_T : MDim C.T (finrank K C.h + 1) :=
  Fac.mdim_of_ad T_grp T_sub C.h (fun _ hy h => lie_T subset_rfl hy h) le_rfl

/-! ### Walls -/

variable (C) in
/-- The eigenvalue on a root line, or on the line of `x0`. -/
def val (ψ : (Fin 𝔤.D → K) →ₗ[K] K) (x0 : Fin 𝔤.D → K) : Option (Fin C.n) → Mat (Fin 𝔤.D) K →ₗ[K] K
  | none => ψ ∘ₗ appL x0
  | some i => C.eig i

theorem eig_mul {g h : Mat (Fin 𝔤.D) K} (hh : h ∈ C.T) (i : Fin C.n) :
    C.eig i (g * h) = C.eig i g * C.eig i h := by
  rw [eig_apply, ← mulVec_mulVec, (T_diag hh).root, mulVec_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem eig_one (i : Fin C.n) : C.eig i 1 = 1 := by simp [eig_apply, C.φ_v]

theorem eig_ad {y : Fin 𝔤.D → K} (hy : y ∈ C.h) (i : Fin C.n) : C.eig i (ad 𝔤 K y) = C.α i y := by
  simp [eig_apply, C.act y hy, C.φ_v]

theorem exists_dual {x : Fin 𝔤.D → K} (hx : x ≠ 0) : ∃ ψ : (Fin 𝔤.D → K) →ₗ[K] K, ψ x = 1 := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual K (Fin 𝔤.D → K), f x ≠ 0 := by
    by_contra h; push Not at h
    exact hx ((Module.forall_dual_apply_eq_zero_iff K x).1 h)
  exact ⟨(f x)⁻¹ • f, inv_mul_cancel₀ hf⟩

/-- The elements of the torus that are not good have smaller dimension. -/
theorem mdim_walls (hn : C.n = F.n) : MDim {g ∈ C.T | ¬ F.Good g} (finrank K C.h) := by
  classical
  obtain ⟨x0, hx0, hd0⟩ := C.exists_dist
  have hx00 : x0 ≠ 0 := fun e => hd0.1 ⟨0, C.n_pos⟩ (by simp [e])
  obtain ⟨ψ, hψ⟩ := exists_dual hx00
  let V := C.val ψ x0
  have hV : ∀ g ∈ C.T, ∀ a, V a g = a.elim 1 fun i => C.eig i g := fun g hg a => by
    cases a with
    | none => change ψ (g *ᵥ x0) = 1; rw [hg.2 x0 hx0, hψ]
    | some i => rfl
  have hVy : ∀ y ∈ C.h, ∀ a, V a (ad 𝔤 K y) = a.elim 0 fun i => C.α i y := fun y hy a => by
    cases a with
    | none => change ψ (ad 𝔤 K y *ᵥ x0) = 0; rw [C.comm y hy x0 hx0, map_zero]
    | some i => exact eig_ad hy i
  have hVm : ∀ g ∈ C.T, ∀ h ∈ C.T, ∀ a, V a (g * h) = V a g * V a h := fun g hg h hh a => by
    rw [hV _ (T_grp.mul g hg h hh), hV g hg, hV h hh]
    cases a with
    | none => simp
    | some i => exact eig_mul hh i
  have hV1 : ∀ a, V a 1 = 1 := fun a => by
    rw [hV 1 T_grp.one]; cases a with
    | none => rfl
    | some i => exact eig_one i
  let Wl : Option (Fin C.n) × Option (Fin C.n) → Set (Mat (Fin 𝔤.D) K) :=
    fun p => {g ∈ C.T | V p.1 g = V p.2 g}
  let I := Finset.univ.filter fun p : Option (Fin C.n) × Option (Fin C.n) => p.1 ≠ p.2
  refine MDim.mono (S := _) ?_ le_rfl (mdim_biUnion I Wl fun p hp => ?_)
  · rintro g ⟨hg, hG⟩
    rw [(T_diag hg).good_iff hn, Dist] at hG
    simp only [Set.mem_iUnion]
    by_cases h0 : ∀ i, C.eig i g ≠ 1
    · have : ¬ Function.Injective fun i => C.eig i g := fun hi => hG ⟨h0, hi⟩
      simp only [Function.Injective, not_forall] at this
      obtain ⟨i, j, e, hij⟩ := this
      exact ⟨(some i, some j), by simp [I, hij], hg, e⟩
    · push Not at h0
      obtain ⟨i, e⟩ := h0
      refine ⟨(some i, none), by simp [I], hg, ?_⟩
      rw [hV g hg, hV g hg]; exact e
  · have hp' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    have hgrp : MGrp (Wl p) := T_grp.sep (fun g => V p.1 g = V p.2 g) (by rw [hV1, hV1])
      (fun a ha b hb e1 e2 => by rw [hVm a ha b hb, hVm a ha b hb, e1, e2])
      fun a ha b hb e e1 => by
        have f1 := hVm a ha b hb p.1
        have f2 := hVm a ha b hb p.2
        rw [e, hV1] at f1 f2
        rw [e1] at f1
        exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one f1.symm) (f1.symm.trans f2)
    let U : Submodule K (Fin 𝔤.D → K) := C.h ⊓ LinearMap.ker ((V p.1 - V p.2) ∘ₗ ad 𝔤 K)
    have hlt : U < C.h := by
      refine lt_of_le_of_ne inf_le_left fun e => ?_
      have : x0 ∈ U := e ▸ hx0
      have h2 : V p.1 (ad 𝔤 K x0) - V p.2 (ad 𝔤 K x0) = 0 := this.2
      rw [sub_eq_zero, hVy x0 hx0, hVy x0 hx0] at h2
      obtain ⟨_ | i, _ | j⟩ := p
      · exact hp' rfl
      · exact hd0.1 j h2.symm
      · exact hd0.1 i h2
      · exact hp' (congrArg some (hd0.2 h2))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have hsub : Wl p ⊆ C.T := fun g hg => hg.1
    refine MDim.mono subset_rfl this (Fac.mdim_of_ad hgrp (hsub.trans T_sub) U (fun y hy h =>
      ⟨lie_T hsub hy h, ?_⟩) le_rfl)
    exact tan_lin h ((V p.1 - V p.2)) 0 fun g hg => sub_eq_zero.2 hg.2

/-! ### Conjugacy classes -/

theorem trace_diag_v {c0 : K} {c : Fin C.n → K} {M : Mat (Fin 𝔤.D) K} (hM : C.Diag c0 c M)
    (i : Fin C.n) : (M * ad 𝔤 K (C.v i)).trace = 0 := by
  obtain ⟨x, hx, h0⟩ := C.ne i
  have h1 := jacobi x (C.v i)
  rw [C.act x hx, map_smul] at h1
  have h2 : C.α i x * (M * ad 𝔤 K (C.v i)).trace = 0 := by
    rw [← smul_eq_mul, ← trace_smul, ← Matrix.mul_smul, h1, Matrix.mul_sub, trace_sub,
      ← Matrix.mul_assoc, hM.comm (diag_ad hx), Matrix.mul_assoc (ad 𝔤 K x), trace_mul_comm (ad 𝔤 K x),
      Matrix.mul_assoc, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left h0

theorem trace_diag_ad {c0 : K} {c : Fin C.n → K} {M : Mat (Fin 𝔤.D) K} (hM : C.Diag c0 c M)
    {z : Fin 𝔤.D → K} (hz : z ∈ F.sp) :
    (M * ad 𝔤 K z).trace = ∑ i, C.α i (C.r0 z) * c i := by
  conv_lhs => rw [C.decomp z]
  rw [map_add, Matrix.mul_add, trace_add, (hM.mul (diag_ad (C.r0_mem hz))).trace]
  simp [map_sum, Finset.mul_sum, trace_sum, trace_diag_v hM, mul_comm]

/-- The tangent space to the class of a good element. -/
theorem tan_cls (hn : C.n = F.n) {t : Mat (Fin 𝔤.D) K} (ht : t ∈ C.T) (hG : F.Good t) :
    finrank K (tan (F.cls t) t) ≤ C.n := by
  have hD := T_diag ht
  have hd := (hD.good_iff hn).1 hG
  have htG := T_sub ht
  have hc : ∀ i, C.eig i t ≠ 0 := fun i e => by
    have := eig_mul (g := invL t) ht i
    rw [Fac.inv_mul htG, eig_one, e, mul_zero] at this
    exact one_ne_zero this
  let U := Submodule.span K (Set.range fun i => t * ad 𝔤 K (C.v i))
  have hle : tan (F.cls t) t ≤ U := fun w hw => by
    obtain ⟨z, hz, e⟩ := Fac.ad_mem_lie subset_rfl
      (lie_of_tan Fac.G_grp (Fac.inv_mem htG) (Fac.inv_mul htG) (tan_mono (Fac.cls_sub htG) t hw))
    have hw' : w = t * ad 𝔤 K z := by rw [e, ← Matrix.mul_assoc, Fac.mul_inv htG, Matrix.one_mul]
    have h0 : (fun i => C.α i (C.r0 z) * C.eig i t) = 0 := by
      refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hd.2 fun k => ?_
      have := tan_trace hw k (by
        rintro _ ⟨g, hg, rfl⟩
        rw [conj_pow (Fac.mul_inv hg), trace_conj (Fac.mul_inv hg)])
      rw [hw', ← Matrix.mul_assoc, ← pow_succ, trace_diag_ad (hD.pow _) hz] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hr : C.r0 z = 0 := C.sep _ (C.r0_mem hz) fun i =>
      (mul_eq_zero.1 (congrFun h0 i)).resolve_right (hc i)
    rw [hw', C.decomp z, hr, zero_add, map_sum, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, Matrix.mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans (by simp))

theorem cls_stable {t g x : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (hx : x ∈ F.cls t) :
    g * x * invL g ∈ F.cls t := by
  obtain ⟨h, hh, rfl⟩ := hx
  exact ⟨g * h, Fac.G_grp.mul _ hg _ hh, by rw [Fac.inv_mul_eq hg hh]; simp only [Matrix.mul_assoc]⟩

/-- The conjugacy class of a good element has dimension at most the number of roots. -/
theorem mdim_cls (hn : C.n = F.n) {t : Mat (Fin 𝔤.D) K} (ht : t ∈ C.T) (hG : F.Good t) :
    MDim (F.cls t) (C.n + 1) := by
  refine mdim_of_tan ?_
  rintro _ ⟨g, hg, rfl⟩
  have hmap : ∀ w ∈ tan (F.cls t) (g * t * invL g), conjL (invL g) g w ∈ tan (F.cls t) t :=
    fun w hw => by
      have := tan_linM (T := F.cls t) (conjL (invL g) g) (fun x hx => sub_mcl _ (by
        have := cls_stable (Fac.inv_mem hg) hx
        rwa [Fac.inv_inv hg] at this)) hw
      rwa [conjL_apply, Fac.conj_back hg] at this
  refine (LinearMap.finrank_le_finrank_of_injective
    (f := (conjL (invL g) g).restrict hmap) fun a b e => Subtype.ext ?_).trans (tan_cls hn ht hG)
  have := congrArg (fun z : tan (F.cls t) t => g * (z : Mat (Fin 𝔤.D) K) * invL g) e
  simpa only [LinearMap.restrict_apply, conjL_apply, Fac.conj_back' hg] using this

/-! ### The normalizer -/

variable (C) in
/-- The normalizer of the Cartan subalgebra. -/
def Nrm : Set (Mat (Fin 𝔤.D) K) := {g ∈ F.G | ∀ x ∈ C.h, g *ᵥ x ∈ C.h}

theorem Nrm_grp : MGrp C.Nrm :=
  Fac.G_grp.sep (fun g => ∀ x ∈ C.h, g *ᵥ x ∈ C.h) (fun x hx => by rwa [one_mulVec])
    (fun a _ b _ ha hb x hx => by rw [← mulVec_mulVec]; exact ha _ (hb x hx))
    fun a _ b _ e ha x hx => by
      let f : C.h →ₗ[K] C.h := a.mulVecLin.restrict ha
      have hinj : Function.Injective f := fun u v h => Subtype.ext (by
        have h' : a *ᵥ (u : Fin 𝔤.D → K) = a *ᵥ v := congrArg Subtype.val h
        have := congrArg (b *ᵥ ·) h'
        simpa [mulVec_mulVec, mul_comm_one e] using this)
      obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨x, hx⟩
      have : a *ᵥ (u : Fin 𝔤.D → K) = x := congrArg Subtype.val hu
      rw [← this, mulVec_mulVec, mul_comm_one e, one_mulVec]
      exact u.2

theorem mdim_Nrm : MDim C.Nrm (finrank K C.h + 1) := by
  obtain ⟨x, hx, hd⟩ := C.exists_dist
  refine Fac.mdim_of_ad Nrm_grp (fun g hg => hg.1) C.h (fun y hy h => ?_) le_rfl
  have h1 : ad 𝔤 K x *ᵥ y ∈ C.h := by
    rw [ad_skew]; exact neg_mem (lie_stab h C.h fun g hg => hg.2 x hx)
  refine C.mem_h hy fun i => ?_
  have := C.φ_h i _ h1
  rw [(diag_ad hx).φ_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (hd.1 i)

/-- An automorphism carrying a good element of the torus into the torus normalizes the
Cartan subalgebra. -/
theorem mem_Nrm (hn : C.n = F.n) {t g : Mat (Fin 𝔤.D) K} (ht : t ∈ C.T) (hG : F.Good t)
    (hg : g ∈ F.G) (h : g * t * invL g ∈ C.T) : g ∈ C.Nrm := by
  refine ⟨hg, fun x hx => ?_⟩
  have hD := T_diag h
  have hd := (hD.good_iff hn).1 ((Fac.good_conj hg t).2 hG)
  refine hD.eig_base hd ?_ (Fac.G_mem hg (C.le hx))
  rw [mulVec_mulVec, Matrix.mul_assoc, Fac.inv_mul hg, Matrix.mul_one, ← mulVec_mulVec,
    ht.2 x hx, one_smul]

/-- The automorphisms carrying `z` into the centralizer of a good element `t` of the torus
have dimension at most the rank. -/
theorem mdim_carry (hn : C.n = F.n) {t : Mat (Fin 𝔤.D) K} (ht : t ∈ C.T) (hG : F.Good t)
    (z : Mat (Fin 𝔤.D) K) (hz : z ∈ F.G) (hzG : F.Good z) :
    MDim {g ∈ F.G | (invL g * z * g) * t = t * (invL g * z * g)} (finrank K C.h + 1) := by
  set S := {g ∈ F.G | (invL g * z * g) * t = t * (invL g * z * g)}
  have hT : ∀ g ∈ S, invL g * z * g ∈ C.T := fun g hg => by
    have := Fac.conj_mem (Fac.inv_mem hg.1) hz
    rw [Fac.inv_inv hg.1] at this
    exact (comm_iff hn ht hG this).1 hg.2
  rcases S.eq_empty_or_nonempty with h0 | ⟨g0, hg0⟩
  · rw [h0]; exact mdim_empty _
  have hG0 : F.Good (invL g0 * z * g0) := by
    have := Fac.good_conj (Fac.inv_mem hg0.1) z
    rw [Fac.inv_inv hg0.1] at this
    exact this.2 hzG
  refine ((isMMap_mulL g0).dim (mdim_Nrm (C := C))).mono (fun g hg => ?_) le_rfl
  refine ⟨invL g0 * g, ?_, by
    change g0 * (invL g0 * g) = g
    rw [← Matrix.mul_assoc, Fac.mul_inv hg0.1, Matrix.one_mul]⟩
  have hu := Fac.G_grp.mul _ (Fac.inv_mem hg.1) _ hg0.1
  have hN : invL g * g0 ∈ C.Nrm := by
    refine mem_Nrm hn (hT g0 hg0) hG0 hu ?_
    rw [Fac.inv_mul_eq (Fac.inv_mem hg.1) hg0.1, Fac.inv_inv hg.1]
    convert hT g hg using 1
    calc invL g * g0 * (invL g0 * z * g0) * (invL g0 * g)
        = invL g * (g0 * (invL g0 * z * g0) * invL g0) * g := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Fac.conj_back' hg0.1]
  obtain ⟨b, hb, e⟩ := Nrm_grp.inv _ hN
  have := inv_unique (Fac.mul_inv hu) e
  rw [Fac.inv_mul_eq (Fac.inv_mem hg.1) hg0.1, Fac.inv_inv hg.1] at this
  rwa [this]

end Frame

/-! ### Existence of a good element in a torus -/

namespace Fac
variable {F : Fac 𝔤 K} [IsAlgClosed K]

theorem exists_T {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (hs : F.Seed g) :
    ∃ C : Frame F, finrank K C.h = F.r ∧ g ∈ C.T := by
  obtain ⟨C, hx, hr⟩ := exists_frame_of_gram (ell_mem _) hs
  have hD := Frame.diag_ad hx
  have hd : Frame.Dist 0 fun i => C.α i (F.ell (g - 1)) := by
    rw [← hD.gram_iff, Frame.n_eq hr]; exact hs
  refine ⟨C, hr, Frame.mem_T_of_comm hD hd hg ((comm_ad_iff hg _).2 ?_)⟩
  rw [← ell_conj hg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_inv hg,
    Matrix.mul_assoc, mul_inv hg, Matrix.mul_one]

/-- A set dense in a group with full Lie algebra contains a good element of some torus. -/
theorem exists_good {H S : Set (Mat (Fin 𝔤.D) K)} (hH : MGrp H)
    (hlie : ∀ x ∈ F.sp, ad 𝔤 K x ∈ lie H) (hS : H ⊆ mcl S) :
    ∃ g ∈ S, F.Seed g ∧ F.Good g := by
  obtain ⟨C, hr⟩ := exists_frame (F := F)
  obtain ⟨x, hx, hd⟩ := C.exists_dist
  have h0 : gram (F.n + 1) (ad 𝔤 K x) ≠ 0 := by
    rw [← Frame.n_eq hr]; exact (Frame.diag_ad hx).gram_iff.2 hd
  let L : Mat (Fin 𝔤.D) K →ₗ[K] Mat (Fin 𝔤.D) K := ad 𝔤 K ∘ₗ F.ell
  have hL : L (ad 𝔤 K x) = ad 𝔤 K x := by
    change ad 𝔤 K (F.ell _) = _; rw [ell_ad (C.le hx)]
  obtain ⟨g, hg, hne⟩ := exists_of_expS hH hH.one (hlie x (C.le hx))
    (P := gramP (F.n + 1) L * gramP (F.n + 1) LinearMap.id) (by
      rw [map_mul]
      exact mul_ne_zero (evS_gramP _ L _ (by rwa [hL])) (evS_gramP _ _ _ h0))
  by_contra hc
  refine hne (hS hg _ fun y hy => ?_)
  rw [map_mul, ev_gramP, ev_gramP]
  by_contra hy'
  exact hc ⟨y, hy, left_ne_zero_of_mul hy', right_ne_zero_of_mul hy'⟩

end Fac

end

end ProductTheory
