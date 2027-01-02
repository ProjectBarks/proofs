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

public import SuperApproximation.Multiscale.Setup
public import SuperApproximation.Multiscale.Entropy
public import SuperApproximation.Bounded.Places
public import SuperApproximation.Local.Setup

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open SuperApproximation (gen InSInt)
open Shared (QMat QVec PMat toP IntM IntV LieModel Model pexp plog DvdS moduli ball gens)
open Calculus.LieLat (Gen GenMod brSum adSum Spreads Fam)
open scoped NumberField
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Shared (flatV mform)
open Expansion (bit bit_pos bit_neg)
open Shared (den_one_iff num_cast)

/-! # Selection of group elements by `p`-adic forms -/

section Aux
variable {p D : ℕ} [hp : Fact p.Prime]

theorem ds_trans {i : ℤ} {r s w : ℚ_[p]} (h : Ds i (r - s)) (h' : Ds i (s - w)) : Ds i (r - w) := by
  simpa using h.add h'
theorem ds_symm {i : ℤ} {r s : ℚ_[p]} (h : Ds i (r - s)) : Ds i (s - r) := by simpa using h.neg
theorem ds_of_sub {i : ℤ} {r s : ℚ_[p]} (h : Ds i (r - s)) (h' : Ds i s) : Ds i r := by
  simpa using h.add h'
theorem ds_mul' {i j k : ℤ} {r s : ℚ_[p]} (h : Ds i r) (h' : Ds j s) (hk : k ≤ i + j) :
    Ds k (r * s) := (h.mul h').mono hk
theorem ds_smul_dp' {i j k : ℤ} {r : ℚ_[p]} {A : PMat p D} (hr : Ds i r) (h : Dp j A)
    (hk : k ≤ i + j) : Dp k (r • A) := (ds_smul_dp hr h).mono hk
theorem ds_int_of_dvd {n : ℕ} {z : ℤ} (h : ((p ^ n : ℕ) : ℤ) ∣ z) : Ds n (z : ℚ_[p]) :=
  (Ds.int_iff n z).2 (by exact_mod_cast h)

/-- An entry of a matrix as a linear form. -/
def ent (a b : Fin D) : PMat p D →ₗ[ℚ_[p]] ℚ_[p] where
  toFun x := x a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem ent_apply (a b : Fin D) (x : PMat p D) : ent a b x = x a b := rfl

theorem exists_ent {i : ℤ} {x : PMat p D} (h : ¬ Dp i x) : ∃ a b, ¬ Ds i (x a b) := by
  rw [dp_iff] at h; push Not at h; exact h

/-- The shallowest member of a finite family. -/
theorem exists_min_ds {ι : Type*} [Fintype ι] (f : ι → ℚ_[p]) {v : ℤ} (h : ∃ j, ¬ Ds v (f j)) :
    ∃ (j : ι) (w : ℤ), w < v ∧ (∀ l, Ds w (f l)) ∧ ¬ Ds (w + 1) (f j) := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨j₀, -, hmax⟩ := exists_max_image univ (fun j => ‖f j‖) ⟨j, mem_univ _⟩
  have h0 : f j₀ ≠ 0 := fun e => hj (by
    have := hmax j (mem_univ _); rw [e, norm_zero] at this
    exact this.trans (zpow_pos p_pos _).le)
  obtain ⟨w, hw, hw'⟩ := Ds.exists_val h0
  have hall : ∀ l, Ds w (f l) := fun l => (hmax l (mem_univ _)).trans hw
  exact ⟨j₀, w, not_le.1 fun h' => hj ((hall j).mono h'), hall, hw'⟩

end Aux

/-! ### Integral coordinates on `E` -/

section Coord
variable (𝔤 : LieModel)

/-- The index of an integral basis of `O`. -/
abbrev OI : Type := Fin 𝔤.coordO.n

/-- An integral basis of `O`. -/
def bas (j : OI 𝔤) : QMat 𝔤.D := (flatV _).symm (𝔤.coordO.emb (Pi.single j 1))

/-- Coordinates on `E`. -/
def coO : QMat 𝔤.D →ₗ[ℚ] QVec 𝔤.coordO.n := 𝔤.coordO.co ∘ₗ (flatV _).toLinearMap

/-- The inverse of `coO`. -/
def embO : QVec 𝔤.coordO.n →ₗ[ℚ] QMat 𝔤.D := (flatV _).symm.toLinearMap ∘ₗ 𝔤.coordO.emb

variable {𝔤}

theorem bas_mem (j : OI 𝔤) : bas 𝔤 j ∈ 𝔤.E := 𝔤.mem_EV.1 (𝔤.coordO.emb_mem _)
theorem bas_int (j : OI 𝔤) : IntM (bas 𝔤 j) := fun a b => 𝔤.coordO.int_single j (a, b)
theorem embO_eq (x : QVec 𝔤.coordO.n) : embO 𝔤 x = ∑ j, x j • bas 𝔤 j := by
  change (flatV _).symm (𝔤.coordO.emb x) = _
  rw [𝔤.coordO.emb_eq_sum x, map_sum]; rfl
theorem embO_coO {x : QMat 𝔤.D} (hx : x ∈ 𝔤.E) : embO 𝔤 (coO 𝔤 x) = x := by
  simp [embO, coO, 𝔤.coordO.emb_co _ (show flatV _ x ∈ 𝔤.EV from 𝔤.mem_EV.2 hx)]
theorem coO_embO (x : QVec 𝔤.coordO.n) : coO 𝔤 (embO 𝔤 x) = x := by
  simp [embO, coO, 𝔤.coordO.co_emb]

variable {p : ℕ} [hp : Fact p.Prime]

variable (𝔤) in
/-- Coordinates over `ℚ_p`. -/
def coP : PMat p 𝔤.D →ₗ[ℚ_[p]] PVec p 𝔤.coordO.n := extM fun y => vp p (coO 𝔤 y)

variable (𝔤) in
/-- The inverse of `coP`. -/
def embP : PVec p 𝔤.coordO.n →ₗ[ℚ_[p]] PMat p 𝔤.D := extV fun y => tp p (embO 𝔤 y)

theorem embP_eq (x : PVec p 𝔤.coordO.n) : embP 𝔤 x = ∑ j, x j • tp p (bas 𝔤 j) := rfl

@[simp] theorem coP_tp (x : QMat 𝔤.D) : coP 𝔤 (tp p x) = vp p (coO 𝔤 x) :=
  extM_tp (vpH p _) vp_smul (coO 𝔤) x
@[simp] theorem embP_vp (x : QVec 𝔤.coordO.n) : embP 𝔤 (vp p x) = tp p (embO 𝔤 x) :=
  extV_vp (tp p).toAddMonoidHom tp_smul (embO 𝔤) x

theorem embP_coP {x : PMat p 𝔤.D} (hx : x ∈ Env p 𝔤) : embP 𝔤 (coP 𝔤 x) = x :=
  spanP_le (T := LinearMap.eqLocus (embP 𝔤 ∘ₗ coP 𝔤) LinearMap.id)
    (fun y hy => by simp [embO_coO hy]) hx

theorem coP_embP (x : PVec p 𝔤.coordO.n) : coP 𝔤 (embP 𝔤 x) = x :=
  vec_ind (coP 𝔤 ∘ₗ embP 𝔤) LinearMap.id (fun y => by simp [coO_embO]) x

theorem dp_embP {i : ℤ} {x : PVec p 𝔤.coordO.n} (h : Dv i x) : Dp i (embP 𝔤 x) := by
  rw [embP_eq]
  exact Dp.sum fun j _ => ds_smul_dp' (h j) (dp_tp_int (bas_int j)) (by omega)

/-- Integral matrices in `E_p` have integral coordinates. -/
theorem dv_coP {x : PMat p 𝔤.D} (hx : x ∈ Env p 𝔤) (hd : Dp 0 x) : Dv 0 (coP 𝔤 x) := by
  obtain ⟨a, ha⟩ := (evB_dv (coP 𝔤 x)).get
  set r := coP 𝔤 x
  have hr : Dv 0 ((p : ℚ_[p]) ^ a • r) := ((dv_pow_iff a (i := -a) (x := r)).2 ha).mono (by omega)
  obtain ⟨z, hz⟩ := exists_nat_dv hr a
  let zq : QVec 𝔤.coordO.n := fun j => z j
  have hzq : vp p zq = fun j => (z j : ℚ_[p]) := by ext; simp [zq]
  have h1 : Dp a (tp p (embO 𝔤 zq)) := by
    rw [← embP_vp, hzq]
    have h2 := dp_embP hz
    have h3 := dp_pow_smul a hd
    rw [← embP_coP hx, ← map_smul] at h3
    rw [map_sub] at h2
    exact h2.symm.of_sub (h3.mono (by omega))
  have hp0 : ((p : ℚ) ^ a) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have h4 : IntV (((p : ℚ) ^ a)⁻¹ • zq) := (𝔤.coordO.int _).2 fun ij => by
    have h5 : IntM (embO 𝔤 zq) := fun i j => (den_one_iff _).2
      ⟨∑ l, (z l : ℤ) * (bas 𝔤 l i j).num, by
        rw [embO_eq, Matrix.sum_apply]; push_cast
        exact sum_congr rfl fun l _ => by rw [num_cast (bas_int l i j)]; rfl⟩
    obtain ⟨w, hw⟩ := (den_one_iff _).1 (h5 ij.1 ij.2)
    have h6 : Ds a (w : ℚ_[p]) := by
      have := dp_iff.1 h1 ij.1 ij.2
      rwa [tp_apply, ← hw, Rat.cast_intCast] at this
    obtain ⟨w', rfl⟩ := (Ds.int_iff a w).1 h6
    refine (den_one_iff _).2 ⟨w', ?_⟩
    change _ = embO 𝔤 _ ij.1 ij.2
    rw [map_smul, Matrix.smul_apply, ← hw, smul_eq_mul]
    push_cast; field_simp
  refine (dv_pow_iff a).1 fun j => ?_
  obtain ⟨w, hw⟩ := (den_one_iff _).1 (h4 j)
  have h7 : ((z j : ℤ) : ℚ_[p]) = (p : ℚ_[p]) ^ a * w := by
    have : ((z j : ℤ) : ℚ) = (p : ℚ) ^ a * w := by
      rw [hw]; simp [zq, hp0]
    exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) this
  refine (ds_of_sub (hz j) ?_).mono (by omega)
  rw [Int.cast_natCast] at h7
  change Ds a (z j : ℚ_[p])
  rw [h7]; exact ds_mul' (ds_pow a) (Ds.int w) (by omega)

theorem form_eq_sum (f : PMat p 𝔤.D →ₗ[ℚ_[p]] ℚ_[p]) {x : PMat p 𝔤.D} (hx : x ∈ Env p 𝔤) :
    f x = ∑ j, coP 𝔤 x j * f (tp p (bas 𝔤 j)) := by
  conv_lhs => rw [← embP_coP hx, embP_eq]
  simp

/-- A `p`-adic affine form on `E`, normalized to a primitive integral form. -/
theorem exists_norm_form (f : PMat p 𝔤.D →ₗ[ℚ_[p]] ℚ_[p]) (b : ℚ_[p]) {v : ℤ}
    (hv : ∃ x ∈ Env p 𝔤, Dp 0 x ∧ ¬ Ds v (f x)) (k : ℕ) :
    ∃ (l : OI 𝔤 → ℤ) (b' : ℤ), (∃ j, ¬ (p : ℤ) ∣ l j) ∧ ∀ x ∈ Env p 𝔤, Dp 0 x →
      Ds (v + k) (f x - b) → Ds k (∑ j, (l j : ℚ_[p]) * coP 𝔤 x j - (b' : ℚ_[p])) := by
  obtain ⟨x₀, hx₀, hd₀, hf₀⟩ := hv
  obtain ⟨j₀, w, hwv, hw, hw'⟩ := exists_min_ds (fun j => f (tp p (bas 𝔤 j))) (v := v) (by
    by_contra hc; push Not at hc
    exact hf₀ (form_eq_sum f hx₀ ▸ Ds.sum fun j _ => ds_mul' (dv_coP hx₀ hd₀ j) (hc j) (by omega)))
  have hn : ∀ {r : ℚ_[p]}, Ds w r → Ds 0 ((p : ℚ_[p]) ^ (-w) * r) := fun h =>
    ds_mul' (Ds.zpow _) h (by omega)
  choose l hl using fun j => exists_nat_ds (hn (hw j)) (k + 1)
  obtain ⟨b', hb'⟩ : ∃ b' : ℤ, Ds w b → Ds k ((p : ℚ_[p]) ^ (-w) * b - (b' : ℚ_[p])) := by
    by_cases hb : Ds w b
    · obtain ⟨n, hn'⟩ := exists_nat_ds (hn hb) k
      exact ⟨n, fun _ => by exact_mod_cast hn'⟩
    · exact ⟨0, fun h => absurd h hb⟩
  refine ⟨fun j => l j, b', ⟨j₀, fun h => hw' ?_⟩, fun x hx hd hfx => ?_⟩
  · have h1 : Ds 1 (l j₀ : ℚ_[p]) := by
      have h' : (p : ℤ) ∣ (l j₀ : ℤ) := h
      simpa using (Ds.int_iff (p := p) 1 (l j₀)).2 (by simpa using h')
    have h2 := ds_of_sub ((hl j₀).mono (by omega)) h1
    have := (Ds.zpow w).mul h2
    rwa [← mul_assoc, ← zpow_add₀ p_ne, add_neg_cancel, zpow_zero, one_mul] at this
  · have hfx' : Ds (w + k) (f x - b) := hfx.mono (by omega)
    have hr := dv_coP hx hd
    have hb : Ds w b := ds_of_sub (ds_symm (hfx'.mono (by omega)))
      (form_eq_sum f hx ▸ Ds.sum fun j _ => ds_mul' (hr j) (hw j) (by omega))
    have h1 : Ds k ((p : ℚ_[p]) ^ (-w) * (f x - b)) := ds_mul' (Ds.zpow _) hfx' (by omega)
    have h2 : Ds k (∑ j, ((p : ℚ_[p]) ^ (-w) * f (tp p (bas 𝔤 j)) - (l j : ℚ_[p])) * coP 𝔤 x j) :=
      Ds.sum fun j _ => ds_mul' (hl j) (hr j) (by omega)
    convert (h1.sub h2).add (hb' hb) using 1
    rw [form_eq_sum f hx]
    simp only [sub_mul, sum_sub_distrib, mul_sub, mul_sum, Int.cast_natCast]
    have : ∑ j, (p : ℚ_[p]) ^ (-w) * (coP 𝔤 x j * f (tp p (bas 𝔤 j))) =
        ∑ j, (p : ℚ_[p]) ^ (-w) * f (tp p (bas 𝔤 j)) * coP 𝔤 x j :=
      sum_congr rfl fun j _ => by ring
    rw [this]; ring

end Coord

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

/-- The value of an integral affine form. -/
def fval (M : Model q₀ d Ω) (l : OI M.𝔤 → ℤ) (b : ℤ) (g : gen Ω) : ℚ :=
  mform (Expansion.oform M.𝔤 l) (M.A g) - b

theorem fval_eq (M : Model q₀ d Ω) (l : OI M.𝔤 → ℤ) (b : ℤ) (g : gen Ω) :
    fval M l b g = ∑ j, (l j : ℚ) * coO M.𝔤 (M.A g) j - b := by
  rw [fval, Expansion.mform_oform]; rfl

theorem coO_sint (M : Model q₀ d Ω) (g : gen Ω) (j : OI M.𝔤) : InSInt q₀ (coO M.𝔤 (M.A g) j) :=
  M.𝔤.coordO.co_sint M.valid.1 (Expansion.A_mem_EV M g) (fun ij => M.A_sint g _ _) j

theorem fval_sint (M : Model q₀ d Ω) (l : OI M.𝔤 → ℤ) (b : ℤ) (g : gen Ω) :
    InSInt q₀ (fval M l b g) := by
  rw [fval_eq]
  exact (Expansion.sint q₀).sub_mem (Expansion.inSInt_dot (coO_sint M g) l) (intCast_mem _ b)

theorem fval_cast (M : Model q₀ d Ω) {p : ℕ} [Fact p.Prime] (l : OI M.𝔤 → ℤ) (b : ℤ)
    (g : gen Ω) : (fval M l b g : ℚ_[p]) =
      ∑ j, (l j : ℚ_[p]) * coP M.𝔤 (gP p M g) j - b := by
  rw [fval_eq, gP_apply, coP_tp]; simp

namespace Cfg
variable {M : Model q₀ d Ω} {X : Cfg M}

theorem prime (i : X.I) : (pr i).Prime := Nat.prime_of_mem_primeFactors i.1.2

/-! ### The Chinese remainder theorem on thin sets -/

theorem coprime_thin {C : Finset X.I} (hC : Thin C) (k : X.I → ℕ) :
    (C : Set X.I).Pairwise fun i j => (pr i ^ k i).Coprime (pr j ^ k j) :=
  fun i hi j hj hne => Nat.coprime_pow_primes _ _ (prime i) (prime j) fun h => hne (hC i hi j hj h)

theorem crt_thin {C : Finset X.I} (hC : Thin C) (k : X.I → ℕ) (a : X.I → ℤ) :
    ∃ z : ℤ, ∀ i ∈ C, ((pr i ^ k i : ℕ) : ℤ) ∣ z - a i := by
  obtain ⟨z, hz⟩ := Nat.chineseRemainderOfFinset (fun i => (a i % (pr i ^ k i : ℕ)).toNat)
    (fun i => pr i ^ k i) C (fun i _ => pow_ne_zero _ (prime i).ne_zero) (coprime_thin hC k)
  refine ⟨z, fun i hi => ?_⟩
  have h0 : (0 : ℤ) < (pr i ^ k i : ℕ) := by exact_mod_cast pow_pos (prime i).pos _
  have h1 : (z : ℤ) ≡ ((a i % (pr i ^ k i : ℕ)).toNat : ℤ) [ZMOD (pr i ^ k i : ℕ)] :=
    Int.natCast_modEq_iff.2 (hz i hi)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')] at h1
  exact (h1.trans (Int.mod_modEq _ _)).symm.dvd

/-- Simultaneous approximation of `p`-adic integers on a thin set. -/
theorem approx_thin {C : Finset X.I} (hC : Thin C) (k : X.I → ℕ) (r : ∀ i : X.I, ℚ_[pr i])
    (hr : ∀ i ∈ C, Ds 0 (r i)) : ∃ z : ℤ, ∀ i ∈ C, Ds (k i) (r i - (z : ℚ_[pr i])) := by
  classical
  have : ∀ i : X.I, ∃ n : ℕ, i ∈ C → Ds (k i) (r i - (n : ℚ_[pr i])) := fun i => by
    by_cases hi : i ∈ C
    · obtain ⟨n, hn⟩ := exists_nat_ds (hr i hi) (k i); exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose n hn using this
  obtain ⟨z, hz⟩ := crt_thin hC k fun i => n i
  refine ⟨z, fun i hi => ds_trans (hn i hi) (ds_symm ?_)⟩
  simpa using ds_int_of_dvd (hz i hi)

theorem prod_thin_mem (C : Finset X.I) (k : X.I → ℕ) : ∏ i ∈ C, pr i ^ k i ∈ moduli q₀ :=
  ⟨prod_pos fun i _ => pow_pos (prime i).pos _,
    Nat.Coprime.prod_left fun i _ => (coprime_p (ndvd i)).pow_left _⟩

theorem dvdS_thin {C : Finset X.I} (hC : Thin C) (k : X.I → ℕ) {x : ℚ} (hx : InSInt q₀ x)
    (h : ∀ i ∈ C, Ds (k i) (x : ℚ_[pr i])) : DvdS q₀ (∏ i ∈ C, pr i ^ k i) x := by
  induction C using Finset.induction_on with
  | empty => exact ⟨x, hx, by simp⟩
  | insert i C hi ih =>
    rw [prod_insert hi]
    have hC' : Thin C := hC.mono (subset_insert _ _)
    exact Expansion.dvdS_mul (pow_pos (prime i).pos _) (prod_thin_mem C k).1
      (Nat.Coprime.prod_right fun j hj => coprime_thin hC k (mem_insert_self _ _)
        (mem_insert_of_mem hj) fun e => hi (e ▸ hj))
      ((dvdS_iff_ds (ndvd i) hx _).2 (h i (mem_insert_self _ _)))
      (ih hC' fun j hj => h j (mem_insert_of_mem hj))

/-! ### Tests -/

/-- A matrix-valued affine test at a component. -/
structure Test (i : X.I) where
  Φ : PMat (pr i) M.𝔤.D →ₗ[ℚ_[pr i]] PMat (pr i) M.𝔤.D
  b : PMat (pr i) M.𝔤.D
  v : ℤ
  wit : ∃ x ∈ Env (pr i) M.𝔤, Dp 0 x ∧ ¬ Dp v (Φ x)
  /-- A test that is switched off is always passed. -/
  off : Bool := false

/-- `g` passes the test with tolerance `k` units. -/
def Test.Ok {i : X.I} (τ : Test i) (k : ℕ) (g : gen Ω) : Prop :=
  τ.off = true ∨ ¬ Dp (τ.v + dp k i) (τ.Φ (gP (pr i) M g) - τ.b)

theorem Test.ok_of {i : X.I} {τ : Test i} {k : ℕ} {g : gen Ω} (hoff : τ.off = false)
    (h : τ.Ok k g) : ¬ Dp (τ.v + dp k i) (τ.Φ (gP (pr i) M g) - τ.b) :=
  h.resolve_left (by simp [hoff])

/-- The carrier test: `g` is not too deep on the component. -/
def Test.car (i : X.I) : Test i where
  Φ := LinearMap.mulLeft _ (sc X.c (cp i).e)
  b := sc X.c (cp i).e
  v := X.c + 1
  wit := ⟨1, Env_one, Dp.one, fun h => Comp.not_dp_e (κ := cp i) (dp_of_sc (i := X.c)
    (by simpa using h) le_rfl)⟩

/-- A test that is always passed. -/
def Test.skip (i : X.I) : Test i := { Test.car i with off := true }

theorem Test.skip_ok (i : X.I) (k : ℕ) (g : gen Ω) : (Test.skip i).Ok k g := Or.inl rfl

theorem Test.not_mem_of_car {i : X.I} {k : ℕ} {g : gen Ω} (hg : g ∈ X.S.H)
    (h : (Test.car i).Ok k g) : lg i g ∉ (cp i).lat.F (dp (k + 1) i) := fun hl => by
  refine Test.ok_of rfl h ?_
  change Dp (X.c + 1 + dp k i) (sc X.c (cp i).e * gP (pr i) M g - sc X.c (cp i).e)
  have h1 := sixteen_le i
  have h2 := c_le_dp (le_refl 1) i
  have h0 := dp_nonneg k i
  rw [dp_add] at hl
  have h3 := (Comp.F_dp (lg_mem' hg i)).mono (show 2 ≤ dp X.na i by omega)
  have h4 := pexp_cut (cp i).e_mul_e (dp_lgP le_rfl (dpG16 hg i).two) h3
    ((cp i).commV (lgP_mem (ndvd i) (dpG16 hg i)))
  rw [pexp_lgP (dpG16 hg i).two] at h4
  have h5 := dp_pexp (show 2 ≤ dp k i + dp 1 i by omega) (Comp.F_dp hl)
  rw [lg, h4, cut, add_sub_cancel_left] at h5
  rw [← mul_sub_one, sc_mul]
  exact dp_sc' h5 (by omega)

theorem Test.exists_form {i : X.I} (τ : Test i) (k : ℕ) :
    ∃ (l : OI M.𝔤 → ℤ) (b : ℤ), (∃ j, ¬ (pr i : ℤ) ∣ l j) ∧
      ∀ g, ¬ τ.Ok k g → Ds (k * t i : ℕ) (fval M l b g : ℚ_[pr i]) := by
  obtain ⟨x, hx, hd, hv⟩ := τ.wit
  obtain ⟨a, a', ha⟩ := exists_ent hv
  obtain ⟨l, b, hl, h⟩ := exists_norm_form (ent a a' ∘ₗ τ.Φ) (τ.b a a') ⟨x, hx, hd, ha⟩ (k * t i)
  refine ⟨l, b, hl, fun g hg => ?_⟩
  rw [fval_cast]
  exact h _ (gP_mem_Env g) (dp_gP (ndvd i) g) (dp_iff.1 (not_not.1 fun h' => hg (Or.inr h')) a a')

/-- Some element of `B` passes the tests with tolerance `k` on all but weight `θ`. -/
def Picks (B : Set (gen Ω)) (k : ℕ) (θ : ℝ) : Prop :=
  ∀ (C : Finset X.I) (τ : ∀ i : X.I, Test i), ∃ g ∈ B, ∃ C' ⊆ C, wt C ≤ wt C' + θ ∧
    ∀ i ∈ C', (τ i).Ok k g

theorem Picks.mono {B B' : Set (gen Ω)} {k : ℕ} {θ θ' : ℝ} (h : Picks (X := X) B k θ)
    (hB : B ⊆ B') (hθ : θ ≤ θ') : Picks (X := X) B' k θ' := fun C τ =>
  let ⟨g, hg, C', hC, hw, h'⟩ := h C τ; ⟨g, hB hg, C', hC, by linarith, h'⟩

/-- A heaviest class. -/
theorem exists_heavy_cls {C : Finset X.I} (hC : C.Nonempty) :
    ∃ r : Cls M.𝔤, wt C ≤ r₀ M.𝔤 * wt (C.filter fun i => cls (cp i) = r) := by
  obtain ⟨i, -⟩ := hC
  have : Nonempty (Cls M.𝔤) := ⟨cls (cp i)⟩
  obtain ⟨r, -, hr⟩ := exists_max_image univ (fun r => wt (C.filter fun i => cls (cp i) = r))
    univ_nonempty
  refine ⟨r, ?_⟩
  rw [← wt_cls C, ← card_cls]
  simpa using sum_le_card_nsmul _ _ _ hr

end Cfg

/-! ### Non-concentration -/

/-- Non-concentration for tests on thin sets of components. -/
structure NC (M : Model q₀ d Ω) where
  C : ℝ
  c : ℝ
  hC : 1 ≤ C
  hc : 0 < c
  joint : ∀ {X : Cfg M} {J : Finset X.I}, Cfg.Thin J → ∀ (τ : ∀ i : X.I, Cfg.Test i) (k : ℕ),
    1 ≤ k → ∀ n : ℕ, C * (1 + k * Cfg.wt J) ≤ n →
      Expansion.pr (gens Ω) n (fun g => ∀ i ∈ J, ¬ (τ i).Ok k g) ≤ C * exp (-c * (k * Cfg.wt J))

theorem nonempty_NC (H : Shared.AffNonConcC) (M : Model q₀ d Ω) : Nonempty (NC M) := by
  obtain ⟨C, c, hC, hc, hnc⟩ := H q₀ d Ω M
  refine ⟨⟨C, c, hC, hc, fun {X J} hJ τ k hk n hn => ?_⟩⟩
  choose l b hl hb using fun i => (τ i).exists_form k
  let e : X.I → ℕ := fun i => k * Cfg.t i
  have he : ∀ i, e i ≠ 0 := fun i => Nat.mul_ne_zero (by omega) (by have := Cfg.t_ge i; omega)
  choose z hz using fun j => Cfg.crt_thin hJ e fun i => l i j
  obtain ⟨b', hb'⟩ := Cfg.crt_thin hJ e b
  have hmod := Cfg.prod_thin_mem J e
  have hlog : log (∏ i ∈ J, Cfg.pr i ^ e i : ℕ) = k * Cfg.wt J := by
    rw [Cfg.log_prod_thin hJ, Cfg.wt, mul_sum]
    exact sum_congr rfl fun i _ => by simp [e, Cfg.u, mul_assoc]
  have hprim : Shared.Primitive (∏ i ∈ J, Cfg.pr i ^ e i) z := by
    intro p hp hpd
    obtain ⟨i, hi, hpi⟩ := (Nat.prime_iff.1 hp).exists_mem_finset_dvd hpd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (Cfg.prime i)).1 (hp.dvd_of_dvd_pow hpi)
    obtain ⟨j, hj⟩ := hl i
    refine ⟨j, fun h => hj ?_⟩
    have h1 : (Cfg.pr i : ℤ) ∣ (Cfg.pr i ^ e i : ℕ) :=
      Int.natCast_dvd_natCast.2 (dvd_pow_self _ (he i))
    simpa using dvd_sub h (h1.trans (hz j i hi))
  have hn' : C * log (2 * (∏ i ∈ J, Cfg.pr i ^ e i : ℕ)) ≤ n := by
    rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 hmod.1.ne'), hlog]
    have : log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hn
  have := hnc _ hmod _ b' (Expansion.oform_prim _ hprim) n hn'
  rw [Expansion.walk_eq_pr, Shared.rpow_exp hmod.1, hlog] at this
  refine (Expansion.pr_mono fun g _ hg => ?_).trans this
  refine Cfg.dvdS_thin hJ e (fval_sint M z b' g) fun i hi => ?_
  have h1 := hb i g (hg i hi)
  change Ds _ (fval M z b' g : ℚ_[Cfg.pr i])
  rw [fval_cast] at h1 ⊢
  have hr := dv_coP (gP_mem_Env (p := Cfg.pr i) (M := M) g) (dp_gP (Cfg.ndvd i) g)
  have h2 := Ds.sum (t := univ) fun j _ => ds_mul' (ds_int_of_dvd (hz j i hi)) (hr j) (add_zero _).ge
  have h3 := ds_int_of_dvd (hb' i hi)
  push_cast at h2 h3
  convert (h1.add h2).sub h3 using 1
  simp only [sub_mul, sum_sub_distrib]; ring

namespace NC
variable {M : Model q₀ d Ω} (N : NC M) {X : Cfg M}

/-- The rate of decay over arbitrary sets of components. -/
def s : ℝ := N.c / (2 * (r₀ M.𝔤 + 1))

theorem s_pos : 0 < N.s := div_pos N.hc (by positivity)

/-- The tail bound of the selection lemma. -/
theorem tail (C : Finset X.I) (τ : ∀ i : X.I, Cfg.Test i) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) {n : ℕ}
    (hn : N.C * (1 + k * Cfg.wt C) ≤ n) :
    Expansion.pr (gens Ω) n (fun g => θ < ∑ i ∈ C, Cfg.u i * bit (¬ (τ i).Ok k g)) ≤
      N.C * exp (-N.s * (k * θ) + #C) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : ∀ J : Finset X.I, ∑ i ∈ J, (k : ℝ) * Cfg.u i = k * Cfg.wt J := fun J => by
    rw [Cfg.wt, mul_sum]
  have hmain := Expansion.pr_sum_gt_le (Ω := gens Ω) (n := n) (C := N.C) C
    (fun i => k * Cfg.u i) (fun i g => ¬ (τ i).Ok k g)
    (fun i _ => mul_nonneg hk0.le (Cfg.u_nonneg i)) N.s_pos (k * θ) fun J hJ => by
    rw [hsum]
    have hC0 : 0 ≤ N.C := by linarith [N.hC]
    rcases J.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simpa using (Expansion.pr_le_one _).trans N.hC
    obtain ⟨r, hw⟩ := Cfg.exists_heavy_cls ⟨i₀, hi₀⟩
    set J' := J.filter fun i => cls (Cfg.cp i) = r
    have hJ' : J' ⊆ J := filter_subset _ _
    have hn' : N.C * (1 + k * Cfg.wt J') ≤ n := le_trans (by
      have := Cfg.wt_mono (hJ'.trans hJ); gcongr) hn
    refine (Expansion.pr_mono fun g _ hg i hi => hg i (hJ' hi)).trans
      ((N.joint (Cfg.thin_cls J r) τ k hk n hn').trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
    have h1 : 2 * N.s * (r₀ M.𝔤 + 1) = N.c := by rw [s]; field_simp
    have h2 : 2 * N.s * Cfg.wt J ≤ N.c * Cfg.wt J' := by
      rw [← h1, mul_assoc (2 * N.s)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [N.s_pos])
      linarith [Cfg.wt_nonneg J']
    have h3 := mul_le_mul_of_nonneg_left h2 hk0.le
    linarith
  refine le_trans (Expansion.pr_mono fun g _ hg => ?_) (hmain.trans ?_)
  · simp only [mul_assoc, ← mul_sum]
    exact mul_lt_mul_of_pos_left hg hk0
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add_right ?_ _))
      (by linarith [N.hC])
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => Real.exp_le_one_iff.2 ?_).trans
      (by simp)
    have := mul_nonneg N.s_pos.le (mul_nonneg hk0.le (Cfg.u_nonneg i))
    linarith

/-- Selection from a set of sufficient mass. -/
theorem picks {B : Set (gen Ω)} {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} {n : ℕ}
    (hn : N.C * (1 + k * Cfg.wt (univ : Finset X.I)) ≤ n)
    (hB : N.C * exp (-N.s * (k * θ) + Fintype.card X.I) < Expansion.pr (gens Ω) n (· ∈ B)) :
    Cfg.Picks (X := X) B k θ := fun C τ => by
  classical
  have hC0 : 0 ≤ N.C := by linarith [N.hC]
  have h1 := N.tail C τ hk θ (n := n) (le_trans (by
    have := Cfg.wt_mono (subset_univ C); gcongr) hn)
  have h2 : Expansion.pr (gens Ω) n (fun g => θ < ∑ i ∈ C, Cfg.u i * bit (¬ (τ i).Ok k g)) <
      Expansion.pr (gens Ω) n (· ∈ B) := by
    refine (h1.trans ?_).trans_lt hB
    gcongr
    exact_mod_cast card_le_univ C
  obtain ⟨g, hg, hg'⟩ : ∃ g ∈ B, ∑ i ∈ C, Cfg.u i * bit (¬ (τ i).Ok k g) ≤ θ := by
    by_contra hc
    push Not at hc
    exact h2.not_ge (Expansion.pr_mono fun g _ => hc g)
  refine ⟨g, hg, C.filter fun i => (τ i).Ok k g, filter_subset _ _, ?_,
    fun i hi => (mem_filter.1 hi).2⟩
  rw [← Cfg.wt_filter_add C fun i => (τ i).Ok k g]
  refine add_le_add_right (le_trans (le_of_eq ?_) hg') _
  rw [Cfg.wt, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (τ i).Ok k g
  · rw [ite_eq_right (not_not.2 h), bit_neg (not_not.2 h), mul_zero]
  · rw [ite_eq_left h, bit_pos h, mul_one]

end NC
end
end Calculus.Ad
