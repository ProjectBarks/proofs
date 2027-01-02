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

public import ThinPart.GapTheory.CoreLat
public import ThinPart.LieArith.Height
public import ThinPart.LevelTheory.RegHt

@[expose] public section

set_option linter.all false

/-!
# A seed vector in the canonical Lie lattice

For a strongly regular element `γ` of `Γ` we find a nonzero vector `x₀` of `lieLat r`, a
multiple of the projection of a power of `γ` to the Lie algebra, whose adjoint operator is an
integral combination of the powers of `γ` with coefficients of controlled size.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Lat

open Matrix Finset ThinPart Shared NumberField Real
open LieArith (hgram map_hgram lproj RSys RFr GTor SF TorOf)
open LevelTheory.Loc (Unif zc zc_mul zc_smul_one)
open OrbitGeom (displ trProf)

noncomputable section

/-! ### Integral numbers of bounded size -/

/-- `s` is an algebraic integer of size at most `exp (e u σ)` at every embedding `τ σ`. -/
def Bd {ι K : Type} [Field K] (τ : ι → K →+* ℂ) (u : ι → ℝ) (e : ℕ) (s : K) : Prop :=
  IsIntegral ℤ s ∧ ∀ σ, ‖τ σ s‖ ≤ exp (e * u σ)

namespace Bd

variable {ι K : Type} [Field K] {τ : ι → K →+* ℂ} {u : ι → ℝ} {e f : ℕ} {s t : K}

theorem mono (hu : ∀ σ, 1 ≤ u σ) (h : Bd τ u e s) (hef : e ≤ f) : Bd τ u f s :=
  ⟨h.1, fun σ => (h.2 σ).trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 hef) (zero_le_one.trans (hu σ))))⟩

theorem zero : Bd τ u e 0 := ⟨isIntegral_zero, fun σ => by simpa using (exp_pos _).le⟩

theorem one (hu : ∀ σ, 1 ≤ u σ) : Bd τ u e (1 : K) := ⟨isIntegral_one, fun σ => by
  have := zero_le_one.trans (hu σ)
  simpa using one_le_exp (by positivity : 0 ≤ (e : ℝ) * u σ)⟩

theorem mul (hs : Bd τ u e s) (ht : Bd τ u f t) : Bd τ u (e + f) (s * t) :=
  ⟨hs.1.mul ht.1, fun σ => by
    rw [map_mul, norm_mul, Nat.cast_add, add_mul, exp_add]
    exact mul_le_mul (hs.2 σ) (ht.2 σ) (norm_nonneg _) (exp_pos _).le⟩

theorem pow (hs : Bd τ u e s) (j : ℕ) : Bd τ u (j * e) (s ^ j) :=
  ⟨hs.1.pow j, fun σ => by
    rw [map_pow, norm_pow, Nat.cast_mul, mul_assoc, exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs.2 σ) _⟩

theorem nat_le (hu : ∀ σ, 1 ≤ u σ) {j : ℕ} (hj : j ≤ e) (σ : ι) : (j : ℝ) ≤ exp (e * u σ) :=
  (LieArith.natCast_le_exp j).trans (exp_le_exp.2 ((Nat.cast_le.2 hj).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (hu σ))))

theorem natCast (hu : ∀ σ, 1 ≤ u σ) {j : ℕ} (hj : j ≤ e) : Bd τ u e (j : K) :=
  ⟨isIntegral_natCast j, fun σ => by rw [map_natCast, Complex.norm_natCast]; exact nat_le hu hj σ⟩

theorem intCast (hu : ∀ σ, 1 ≤ u σ) {j : ℤ} (hj : |j| ≤ e) : Bd τ u e (j : K) :=
  ⟨isIntegral_algebraMap (x := j), fun σ => by
    rw [map_intCast, Complex.norm_intCast]
    have : j.natAbs ≤ e := by rw [Int.abs_eq_natAbs] at hj; exact_mod_cast hj
    have h := nat_le hu this σ
    rwa [Nat.cast_natAbs, Int.cast_abs] at h⟩

theorem sum {κ : Type} [Fintype κ] (hu : ∀ σ, 1 ≤ u σ) (hκ : Fintype.card κ ≤ f) {s : κ → K}
    (h : ∀ i, Bd τ u e (s i)) : Bd τ u (e + f) (∑ i, s i) :=
  ⟨IsIntegral.sum _ fun i _ => (h i).1, fun σ => by
    rw [map_sum, Nat.cast_add, add_mul, exp_add, mul_comm]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => (h i).2 σ).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (nat_le hu hκ σ) (exp_pos _).le⟩

theorem det [NumberField K] {κ : Type} [Fintype κ] [DecidableEq κ] (hu : ∀ σ, 1 ≤ u σ)
    (hκ : Fintype.card κ ≤ f) {M : Matrix κ κ K} (h : ∀ i j, Bd τ u e (M i j)) :
    Bd τ u (f * (e + f)) M.det := by
  refine ⟨IsIntegral.det fun i j => (h i j).1, fun σ => ?_⟩
  have h1 := Matrix.det_le (A := M) (abv := OrbitGeom.embAbs (τ σ)) (x := exp (e * u σ))
    fun i j => (h i j).2 σ
  rw [nsmul_eq_mul] at h1
  refine h1.trans ?_
  have hu0 := zero_le_one.trans (hu σ)
  rw [Nat.cast_mul f, mul_assoc (f : ℝ), exp_nat_mul _ f, Nat.cast_add, add_mul, exp_add,
    mul_pow, mul_comm]
  have h2 : (1 : ℝ) ≤ exp (e * u σ) := one_le_exp (by positivity)
  have h3 : (1 : ℝ) ≤ exp (f * u σ) := one_le_exp (by positivity)
  refine mul_le_mul (pow_le_pow_right₀ h2 hκ) ?_ (Nat.cast_nonneg _) (by positivity)
  calc ((Fintype.card κ).factorial : ℝ) ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ := by
        exact_mod_cast Nat.factorial_le_pow _
    _ ≤ exp (f * u σ) ^ Fintype.card κ :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_le hu hκ σ) _
    _ ≤ _ := pow_le_pow_right₀ h3 hκ

theorem cf {κ V : Type} [NumberField K] [AddCommGroup V] [Module K V] [Fintype κ]
    [DecidableEq κ] (hu : ∀ σ, 1 ≤ u σ) (hκ : Fintype.card κ ≤ f) {v : κ → V}
    {φ : κ → V →ₗ[K] K} (hG : ∀ i j, Bd τ u e (φ i (v j))) {x : V}
    (hx : ∀ j, Bd τ u e (φ j x)) (i : κ) : Bd τ u (f * (e + f)) (Lat.cf v φ x i) := by
  rw [Lat.cf, cramer_apply]
  refine det hu hκ fun a b => ?_
  rw [updateCol_apply]; split_ifs
  exacts [hx a, hG a b]

end Bd

/-! ### Interpolation on a root frame -/

section Frame

variable {S : RSys} {D : ℕ} {L : Type} [Field L] [CharZero L] {c : Bracket D L} (R : RFr S c)

/-- Spread values on the classes over the basis. -/
def spread (d : Fin (S.m + 1) → L) : S.Ix → L := Sum.elim (fun _ => d 0) fun i => d i.succ

/-- The multiplicities of the classes. -/
def mult (S : RSys) (L : Type) [Field L] : Fin (S.m + 1) → L := Fin.cons (S.r : L) 1

/-- The eigenvalues of a torus point on the classes. -/
def node (z : Fin S.r → Lˣ) : Fin (S.m + 1) → L :=
  Fin.cons 1 fun i => ((LieArith.mono z (S.A i) : Lˣ) : L)

theorem node_inj {z : Fin S.r → Lˣ} (hz : RFr.SReg (S := S) z) :
    Function.Injective (node z) := by
  intro i j h
  induction i using Fin.cases <;> induction j using Fin.cases
  · rfl
  · exact absurd (Units.ext h.symm) (hz.2 _)
  · exact absurd (Units.ext h) (hz.2 _)
  · exact congrArg Fin.succ (hz.1 (Units.ext h))

theorem sum_spread (d : Fin (S.m + 1) → L) : ∑ a, spread d a = ∑ l, mult S L l * d l := by
  simp [spread, mult, Fintype.sum_sum_type, Fin.sum_univ_succ]

/-- Diagonal matrices constant on the classes. -/
def dgc : (Fin (S.m + 1) → L) →ₗ[L] Mat D L where
  toFun d := R.dg (spread d)
  map_add' d d' := by
    rw [R.dg_add]; congr 1; funext a; rcases a with a | a <;> rfl
  map_smul' s d := by
    rw [R.dg_smul]; congr 1; funext a; rcases a with a | a <;> rfl

theorem dgc_mul (d d' : Fin (S.m + 1) → L) : dgc R d * dgc R d' = dgc R (d * d') := by
  change R.dg _ * R.dg _ = R.dg _
  rw [R.dg_mul]; congr 1; funext a; rcases a with a | a <;> rfl

theorem dgc_pow (d : Fin (S.m + 1) → L) (j : ℕ) : dgc R d ^ j = dgc R (d ^ j) := by
  change R.dg _ ^ j = R.dg _
  rw [R.dg_pow]; congr 1; funext a; rcases a with a | a <;> rfl

theorem trace_dgc (d : Fin (S.m + 1) → L) : (dgc R d).trace = ∑ l, mult S L l * d l :=
  (R.trace_dg _).trans (sum_spread d)

theorem T_eq_dgc (z : Fin S.r → Lˣ) : (R.T z : Mat D L) = dgc R (node z) := by
  rw [RFr.coe_T]; change _ = R.dg _; congr 1; funext a
  rcases a with a | a <;> simp [spread, node]

theorem ad_cart_eq_dgc (t : Fin S.r → L) :
    ad c (R.cart t) = dgc R (Fin.cons 0 (S.ev t)) := by
  rw [R.ad_cart]; change _ = R.dg _; congr 1; funext a
  rcases a with a | a <;> rfl

theorem kil_cart (t t' : Fin S.r → L) :
    killing c (R.cart t) (R.cart t') = ∑ i, S.ev t i * S.ev t' i := by
  rw [killing, ad_cart_eq_dgc, ad_cart_eq_dgc, dgc_mul, trace_dgc]
  simp [mult, Fin.sum_univ_succ]

theorem trace_node (z : Fin S.r → Lˣ) (j : ℕ) (t : Fin S.r → L) :
    ((R.T z : Mat D L) ^ j * ad c (R.cart t)).trace =
      ∑ i, ((LieArith.mono z (S.A i) : Lˣ) : L) ^ j * S.ev t i := by
  rw [T_eq_dgc, ad_cart_eq_dgc, dgc_pow, dgc_mul, trace_dgc]
  simp [mult, node, Fin.sum_univ_succ]

/-- The trace pairings with the powers of a strongly regular point separate. -/
theorem eq_zero_of_dgc (hr : 0 < S.r) {z : Fin S.r → Lˣ} (hz : RFr.SReg (S := S) z)
    {d : Fin (S.m + 1) → L}
    (h : ∀ i : Fin (S.m + 1), ((R.T z : Mat D L) ^ (i : ℕ) * dgc R d).trace = 0) : d = 0 := by
  have h1 : (fun l => mult S L l * d l) = 0 :=
    eq_zero_of_forall_pow_sum_mul_pow_eq_zero (node_inj hz) fun i => by
      rw [← h i, T_eq_dgc, dgc_pow, dgc_mul, trace_dgc]
      exact sum_congr rfl fun l _ => by simp only [Pi.mul_apply, Pi.pow_apply]; ring
  funext l
  refine (mul_eq_zero.1 (congrFun h1 l)).resolve_left ?_
  induction l using Fin.cases
  · simpa [mult] using hr.ne'
  · simp [mult]

/-- Some power of a strongly regular point has nonzero projection. -/
theorem exists_lproj_ne (hc : IsSemisimple c) (hr : 0 < S.r) {z : Fin S.r → Lˣ}
    (hz : RFr.SReg (S := S) z) :
    ∃ j : Fin (S.m + 1), lproj c ((R.T z : Mat D L) ^ (j : ℕ)) ≠ 0 := by
  by_contra! h
  let i := S.s ⟨0, hr⟩
  let t : Fin S.r → L := fun l => (S.cor i l : L)
  have h1 : (Fin.cons 0 (S.ev t) : Fin (S.m + 1) → L) = 0 := eq_zero_of_dgc R hr hz fun j => by
    rw [← ad_cart_eq_dgc, ← LevelTheory.Ad.kil_proj hc]
    change killing c (lproj c _) _ = 0
    rw [h j]; simp [killing]
  have h2 : S.ev t i = 0 := congrFun h1 i.succ
  have h3 : S.ev t i = 2 := by
    have := congrArg (Int.cast : ℤ → L) (S.ev_cor i)
    simpa [t, RSys.ev_apply] using this
  rw [h3] at h2; norm_num at h2

theorem ad_mulVec_cju' {g : (Mat D L)ˣ} (hg : PreservesBracket c (g : Mat D L)) (y : Vec D L) :
    ad c ((g : Mat D L) *ᵥ y) = g * ad c y * ((g⁻¹ : (Mat D L)ˣ) : Mat D L) :=
  LieArith.ad_mulVec_cju hg y

theorem exists_cart_lproj (hc : IsSemisimple c) {z : Fin S.r → Lˣ}
    (hz : RFr.SReg (S := S) z) (j : ℕ) :
    ∃ t, lproj c ((R.T z : Mat D L) ^ j) = R.cart t := by
  refine ⟨_, R.eq_cart_of_fix hz (LevelTheory.Ad.kil_ext hc fun y => ?_)⟩
  have hg : PreservesBracket c (R.T z : Mat D L) := R.T_mem hc z
  obtain ⟨y, rfl⟩ : ∃ y', (R.T z : Mat D L) *ᵥ y' = y :=
    ⟨(((R.T z)⁻¹ : (Mat D L)ˣ) : Mat D L) *ᵥ y, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  change killing c (_ *ᵥ lproj c _) _ = killing c (lproj c _) _
  rw [LieArith.killing_mulVec hg, LevelTheory.Ad.kil_proj hc, LevelTheory.Ad.kil_proj hc]
  rw [ad_mulVec_cju' hg, ← mul_assoc, ← mul_assoc, ← (Commute.self_pow _ j).eq, mul_assoc,
    mul_assoc,
    trace_mul_comm (R.T z : Mat D L), mul_assoc, mul_assoc, Units.inv_mul, mul_one]

/-- `solve_frame` for frames of dimension at most `n`. -/
theorem solve_le {n N B : ℕ} (hU : Unif n N B) (hcard : S.r + S.m ≤ n)
    (hbd : ∀ i j, |(S.A * S.C) i j| ≤ 4) (t : Fin S.r → L) (lam : Fin S.m → L)
    (hrel : ∀ j, ∑ i, (((S.A * S.C) i j : ℤ) : L) * S.ev t i =
      ∑ i, (((S.A * S.C) i j : ℤ) : L) * lam i) :
    ∃ Q : Matrix (Fin S.m) (Fin S.m) ℤ, (∀ i j, |Q i j| ≤ B) ∧
      ∀ i, (N : L) * S.ev t i = ∑ j, (Q i j : L) * lam j := by
  obtain ⟨Q, hQ, hQs⟩ := hU (by omega) (by omega) _ hbd (LevelTheory.Loc.det_gram_ne S)
  refine ⟨Q, hQ, fun i => ?_⟩
  let u : Fin S.r → L := zc L S.C.adjugate *ᵥ t
  have hu : zc L (S.A * S.C) *ᵥ u = (S.C.det : L) • S.ev t := by
    simp only [u]
    rw [zc_mul, ← mulVec_mulVec, mulVec_mulVec t, ← zc_mul, mul_adjugate, zc_smul_one,
      smul_mulVec, one_mulVec, mulVec_smul]; rfl
  have := hQs L u ((S.C.det : L) • lam) (by
    rw [hu, mulVec_smul, mulVec_smul]; congr 1; exact funext hrel)
  rw [hu, mulVec_smul, smul_comm] at this
  exact congrFun (smul_right_injective _ (Int.cast_ne_zero.2 S.det) this) i

end Frame

/-! ### The seed -/

/-- The powers of `g`. -/
def pw {D : ℕ} {K : Type} [Field K] (m : ℕ) (g : Mat D K) (i : Fin m) : Mat D K := g ^ (i : ℕ)

/-- The trace pairings with the powers of `g`. -/
def pφ {D : ℕ} {K : Type} [Field K] (m : ℕ) (g : Mat D K) (i : Fin m) : Mat D K →ₗ[K] K :=
  traceLinearMap (Fin D) K K ∘ₗ LinearMap.mulLeft K (g ^ (i : ℕ))

theorem det_gm_pw {D : ℕ} {K : Type} [Field K] (m : ℕ) (g : Mat D K) :
    (gm (pw m g) (pφ m g)).det = hgram m g := by
  unfold hgram LieArith.hank; congr 1; ext i j
  change (g ^ (i : ℕ) * g ^ (j : ℕ)).trace = (g ^ ((i : ℕ) + j)).trace
  rw [pow_add]

theorem map_tr {D : ℕ} {K L : Type} [Field K] [Field L] (f : K →+* L) (M : Mat D K) :
    f M.trace = (M.map f).trace := AddMonoidHom.map_trace f M

theorem map_smul' {D : ℕ} {K L : Type} [Field K] [Field L] (f : K →+* L) (s : K)
    (M : Mat D K) : (s • M).map f = f s • M.map f := by ext; simp

theorem map_sum' {D : ℕ} {K L κ : Type} [Field K] [Field L] (f : K →+* L) (s : Finset κ)
    (M : κ → Mat D K) : (∑ i ∈ s, M i).map f = ∑ i ∈ s, (M i).map f :=
  map_sum f.mapMatrix M s

/-- The exponent bounding the coefficients of the seed. -/
def seedE (n B : ℕ) : ℕ := (n + 1) * (B + 4 * n + 2 + (n + 1))

section Gen

variable {D n N B : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [CharZero L]
  [Algebra k L] {c : Bracket D k} {hc : IsSemisimple c} {g : Mat D k} (G : GTor hc L g)

theorem pow_map (j : ℕ) : (g ^ j).map (algebraMap k L) = (G.R.T G.z : Mat D L) ^ j := by
  rw [Matrix.map_pow, G.eq]

/-- Cramer's rule expresses a multiple of `Y` through the powers of `g`. -/
theorem sum_cf_pw (hr : 0 < G.S.r) {Y : Mat D k} {mu : Fin (G.S.m + 1) → L}
    (hY : Y.map (algebraMap k L) = dgc G.R mu) :
    ∑ i, cf (pw (G.S.m + 1) g) (pφ _ g) Y i • g ^ (i : ℕ) = hgram (G.S.m + 1) g • Y := by
  rw [← det_gm_pw, ← sub_eq_zero]
  set d := cf (pw (G.S.m + 1) g) (pφ _ g) Y with hd
  set h := (gm (pw (G.S.m + 1) g) (pφ _ g)).det with hh
  let ι := algebraMap k L
  have h0 : ∀ a : Fin (G.S.m + 1), (g ^ (a : ℕ) * (∑ i, d i • g ^ (i : ℕ) - h • Y)).trace = 0 := fun a => by
    change pφ _ g a (∑ i, d i • pw _ g i - h • Y) = 0
    rw [map_sub, congrFun (gm_comb (pw _ g) (pφ _ g) d) a, hd, cf, mulVec_cramer, map_smul]
    simp [hh]
  have h1 : (∑ i, d i • g ^ (i : ℕ) - h • Y).map ι =
      dgc G.R (∑ i, ι (d i) • node G.z ^ (i : ℕ) - ι h • mu) := by
    rw [Matrix.map_sub _ (map_sub ι), map_sum', map_smul', map_sub, map_sum, map_smul, ← hY]
    congr 1
    exact sum_congr rfl fun i _ => by
      rw [map_smul', pow_map G, T_eq_dgc, dgc_pow, map_smul]
  have h2 := eq_zero_of_dgc G.R hr G.reg fun a => by
    rw [← h1, ← pow_map G, ← Matrix.map_mul, ← map_tr, h0, map_zero]
  rw [h2, map_zero] at h1
  exact LieArith.map_mat_inj ι (h1.trans (Matrix.map_zero _ (map_zero ι)).symm)

/-- The eigenvalues of `g` are bounded by the growth of the traces of its powers. -/
theorem bd_lam {κ : Type} {τ : κ → L →+* ℂ} {u : κ → ℝ} (hg : IsIntegral ℤ g) {M : ℝ}
    (h : ∀ σ j, ‖τ σ (algebraMap k L (g ^ j).trace)‖ ≤ M * exp (u σ) ^ j) (i : Fin G.S.m) :
    Bd τ u 1 (G.lam i) := by
  refine ⟨LieArith.isIntegral_of_eig hg (G.R.e_ne_zero i) (G.g_e i), fun σ => ?_⟩
  rw [Nat.cast_one, one_mul]
  refine LevelTheory.Loc.norm_le_of_psum (fun a => τ σ (spread (node G.z) a)) (M := M) (exp_pos _)
    (fun j => ?_) (.inr i)
  have h2 : ∑ a, τ σ (spread (node G.z) a) ^ j = τ σ (algebraMap k L (g ^ j).trace) := by
    rw [map_tr, pow_map G, T_eq_dgc]
    change _ = τ σ ((G.R.dg _ ^ j).trace)
    rw [G.R.dg_pow, G.R.trace_dg, map_sum]; simp
  rw [h2]; exact h σ j

/-- The seed over an abstract splitting field. -/
theorem exists_seed_gen (hN : 0 < N) (hU : Unif n N B) (hD0 : 0 < D) (hD : D ≤ n) {κ : Type}
    {τ : κ → L →+* ℂ} {u : κ → ℝ} (hu : ∀ σ, 1 ≤ u σ) (hlam : ∀ i, Bd τ u 1 (G.lam i))
    {τ' : κ → k →+* ℂ} (hτ : ∀ σ s, τ σ (algebraMap k L s) = τ' σ s)
    (hG : ∀ a b, Bd τ' u (B + 4 * n + 2) (pφ (G.S.m + 1) g a (pw (G.S.m + 1) g b))) :
    ∃ (x₀ : Vec D k) (d : Fin (G.S.m + 1) → k), x₀ ≠ 0 ∧
      (∀ i, Bd τ' u (seedE n B) (d i)) ∧
      ad c x₀ = ∑ i : Fin (G.S.m + 1), d i • g ^ (i : ℕ) := by
  have hr := G.R.r_pos hD0
  have hcard := G.R.card_eq
  have hmn : Fintype.card (Fin G.S.m) ≤ n := by simp; omega
  obtain ⟨j, hj⟩ := exists_lproj_ne G.R G.ss hr G.reg
  obtain ⟨t, ht⟩ := exists_cart_lproj G.R G.ss G.reg j
  have hmap : algebraMap k L ∘ lproj c (g ^ (j : ℕ)) = G.R.cart t := by
    rw [← LieArith.lproj_map hc, pow_map G, ht]
  obtain ⟨Qm, hQ, hfin⟩ := solve_le (S := G.S) hU (by omega) (LevelTheory.Loc.pairing_bound G.C.b) t
    (fun i => G.lam i ^ (j : ℕ)) fun l => by
      have := LevelTheory.Ad.kil_proj G.ss ((G.R.T G.z : Mat D L) ^ (j : ℕ))
        (G.R.cart fun l' => (G.S.cor (G.S.s l) l' : L))
      change killing _ (lproj _ _) _ = _ at this
      rw [ht, kil_cart, trace_node] at this
      simp only [LevelTheory.Loc.ev_cor_s] at this
      rw [sum_congr rfl fun i _ => mul_comm _ _, this]
      exact sum_congr rfl fun i _ => mul_comm _ _
  let Y : Mat D k := (N : k) • ad c (lproj c (g ^ (j : ℕ)))
  have hY : Y.map (algebraMap k L) = dgc G.R ((N : L) • Fin.cons 0 (G.S.ev t)) := by
    rw [map_smul, ← ad_cart_eq_dgc, ← hmap, LieArith.ad_map, map_smul', map_natCast]
  have hlp : ∀ i (a : Fin (G.S.m + 1)), Bd τ u n (G.lam i ^ (a : ℕ)) := fun i a =>
    ((hlam i).pow a).mono hu (by have := a.2; omega)
  have hmu : ∀ i, Bd τ u (B + n + n) ((N : L) * G.S.ev t i) := fun i => by
    rw [hfin i]
    exact Bd.sum hu hmn fun l => (Bd.intCast hu (hQ i l)).mul (hlp l j)
  have hX : ∀ a, Bd τ' u (B + 4 * n + 2) (pφ (G.S.m + 1) g a Y) := fun a => by
    have : Bd τ u (B + n + n + n + n) (algebraMap k L (g ^ (a : ℕ) * Y).trace) := by
      rw [map_tr, Matrix.map_mul, pow_map G, hY, map_smul, ← ad_cart_eq_dgc, mul_smul_comm,
        trace_smul, trace_node, smul_eq_mul, mul_sum]
      refine Bd.sum hu hmn fun i => ?_
      rw [mul_left_comm, mul_comm]
      exact (hmu i).mul (hlp i a)
    refine Bd.mono hu (e := B + n + n + n + n)
      ⟨(isIntegral_algebraMap_iff (B := L)).1 this.1, fun σ => ?_⟩ (by omega)
    rw [← hτ]; exact this.2 σ
  have hm : Fintype.card (Fin (G.S.m + 1)) ≤ n + 1 := by simp; omega
  have hh : hgram (G.S.m + 1) g ≠ 0 := fun h0 => (G.R.hgram_T_iff hr G.z).2 G.reg (by
    rw [← G.eq, ← map_hgram, h0, map_zero])
  refine ⟨(hgram (G.S.m + 1) g * N) • lproj c (g ^ (j : ℕ)), cf (pw _ g) (pφ _ g) Y, ?_,
    Bd.cf hu hm hG hX, ?_⟩
  · refine smul_ne_zero (mul_ne_zero hh (Nat.cast_ne_zero.2 hN.ne')) fun h0 => hj ?_
    rw [← pow_map G, LieArith.lproj_map hc, h0, LieArith.comp_zero']
  rw [sum_cf_pw G hr hY, LieArith.ad_smul, mul_smul]

end Gen

/-! ### The seed of a short element -/

variable {A : Amb} {P : Arith A}

/-- The unit of size at each embedding. -/
def un (P : Arith A) (R : ℝ) (σ : P.k →+* ℂ) : ℝ := trProf P.pr R σ + 1

theorem one_le_un {R : ℝ} (hR : 0 ≤ R) (σ : P.k →+* ℂ) : 1 ≤ un P R σ :=
  le_add_of_nonneg_left (OrbitGeom.trProf_nonneg _ hR σ)

theorem trProf_mul_le (R : ℝ) (j : ℕ) (σ : P.k →+* ℂ) :
    trProf P.pr (j * R) σ ≤ A.n + j * trProf P.pr R σ := by
  unfold trProf
  have : (0 : ℝ) ≤ j * A.n := by positivity
  split_ifs <;> linarith

theorem bd_tr (Q : OrbitGeom.Compl P.pr) (r : Rat P) {R : ℝ} (hR : 0 ≤ R) {x : A.G} {g : P.Γ}
    {j e : ℕ} (hj : j + 1 ≤ e) (h : displ (g : A.G) x ≤ j * R) :
    Bd id (un P R) e (r.σ g).trace := by
  refine Bd.mono (one_le_un hR) ⟨r.integral g, fun σ => (OrbitGeom.tr_le_of Q r h σ).trans
    (exp_le_exp.2 ((trProf_mul_le R j σ).trans ?_))⟩ hj
  have h0 := OrbitGeom.trProf_nonneg P.pr hR σ
  have h1 : (A.n : ℝ) ≤ trProf P.pr R σ := by unfold trProf; split_ifs <;> linarith
  unfold un; push_cast
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  linarith

/-- **The seed.** -/
theorem exists_seed {N B : ℕ} (hN : 0 < N) (hU : Unif A.n N B) (Q : OrbitGeom.Compl P.pr)
    {r : Rat P} {γ : P.Γ} (G : TorOf r γ) {R : ℝ} (hR : 0 ≤ R) {x : A.G}
    (hx : displ (γ : A.G) x ≤ R) :
    ∃ (x₀ : Vec P.D P.k) (m : ℕ) (d : Fin m → P.k), x₀ ≠ 0 ∧ m ≤ A.n ∧
      (∀ i, Bd id (un P R) (seedE A.n B) (d i)) ∧
      ad P.ck x₀ = ∑ i : Fin m, d i • r.σ (γ ^ (i : ℕ)) := by
  have := G.R.r_pos P.simple.1
  have := G.R.card_eq
  have hD := GapTheory.dim_le_n P
  choose τ hτ using LieArith.exists_ext_SF (r.σ γ)
  have hτ' : ∀ σ s, τ σ (algebraMap P.k (SF (r.σ γ)) s) = σ s := fun σ s =>
    DFunLike.congr_fun (hτ σ) s
  have hlam := bd_lam G (τ := τ) (u := un P R) (M := exp A.n) (isIntegral_trans _
    (LieArith.isIntegral_of_preserves r.isLattice.1 r.isLattice.2 (r.stable γ))) fun σ j => by
    have h1 := OrbitGeom.tr_le_of Q r (g := γ ^ j) (LieArith.displ_pow_le hx j) σ
    rw [map_pow] at h1
    rw [hτ', ← exp_nat_mul, ← exp_add]
    refine h1.trans (exp_le_exp.2 ((trProf_mul_le R j σ).trans ?_))
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    unfold un; linarith
  obtain ⟨x₀, d, h0, hd, e⟩ := exists_seed_gen G hN hU P.simple.1 hD (one_le_un hR) hlam
    (τ' := id) hτ' fun a b => by
      change Bd _ _ _ (r.σ γ ^ (a : ℕ) * r.σ γ ^ (b : ℕ)).trace
      rw [← pow_add, ← map_pow]
      exact bd_tr Q r hR (j := a + b) (by have := a.2; have := b.2; omega)
        (LieArith.displ_pow_le hx _)
  exact ⟨x₀, _, d, h0, by omega, hd, by simpa only [map_pow] using e⟩

end

end GapTheory.Lat
