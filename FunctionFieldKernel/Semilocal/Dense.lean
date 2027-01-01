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

public import FunctionFieldKernel.Semilocal.Inv

/-!
# Density of finite-index normal subgroups near `1`

Commutators `[g, n]` with a fixed noncentral `n ∈ N` and with one conjugate of `n` realize
every small pure quaternion up to a quadratic error.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Semilocal.Dn

open KernelCore
open KernelCore.Algebra (Q sc coord ofCoord qinv emb Bd mul_star_self sc_mul mul_sc)
open KernelCore.Approx (pure bil sqn Ctx nv pure_re pure_add pure_sub pure_smul pure_star pure_of_re
  bil_smul_left bil_smul_right bil_sub_left)
open KernelCore.Approx.Ctx (At)
open Semilocal Semilocal.Env
open scoped commutatorElement

noncomputable section

section Alg
variable {F : Type} [Field F] {a b : F}

/-- The bracket `u n - n u`. -/
def br (n u : Q F a b) : Q F a b := u * n - n * u

/-- The linearization of `g ↦ [g, n]`. -/
def ad (n u : Q F a b) : Q F a b := br n u * star n

theorem mul_star_one {n : Q F a b} (hn : nrd n = 1) : n * star n = 1 := by
  rw [mul_star_self, hn, KernelCore.Algebra.sc_one]

theorem star_mul_one {n : Q F a b} (hn : nrd n = 1) : star n * n = 1 := by
  rw [KernelCore.Algebra.star_mul_self', hn, KernelCore.Algebra.sc_one]

theorem br_re (n u : Q F a b) : (br n u).re = 0 := KernelCore.Approx.re_bracket u n

theorem ad_re (n u : Q F a b) : (ad n u).re = 0 := by simp [ad, br]; ring

theorem ad_add (n u v : Q F a b) : ad n (u + v) = ad n u + ad n v := by
  simp only [ad, br]; noncomm_ring

theorem ad_sub (n u v : Q F a b) : ad n (u - v) = ad n u - ad n v := by
  simp only [ad, br]; noncomm_ring

theorem br_smul (n u : Q F a b) (r : F) : br n (r • u) = r • br n u := by
  simp only [br, smul_mul_assoc, mul_smul_comm, ← smul_sub]

theorem ad_smul (n u : Q F a b) (r : F) : ad n (r • u) = r • ad n u := by
  rw [ad, ad, br_smul, smul_mul_assoc]

theorem br_sub (n u v : Q F a b) : br n (u - v) = br n u - br n v := by
  simp only [br]; noncomm_ring

theorem pre_re (n y : Q F a b) : (br n y * n).re = 0 := by simp [br]; ring

theorem br_br (n y : Q F a b) (hy : y.re = 0) :
    br n (br n y) = (4 : F) • (bil n n • y - bil y n • pure n) := by
  ext <;> simp [br, bil, hy] <;> ring

theorem ad_pre {n y : Q F a b} (hn : nrd n = 1) (hy : y.re = 0) (ho : bil y n = 0) :
    ad n (br n y * n) = (4 * bil n n) • y := by
  have e : br n (br n y * n) = br n (br n y) * n := by
    generalize br n y = z; simp only [br]; noncomm_ring
  rw [ad, e, mul_assoc, mul_star_one hn, mul_one, br_br n y hy, ho, zero_smul, sub_zero,
    smul_smul]

theorem cm_err {g n : Q F a b} (hg : nrd g = 1) (hn : nrd n = 1) :
    cm g n - 1 - ad n (g - 1) = br n (g - 1) * (star g - 1) * star n := by
  have e : br n (g - 1) = g * n - n * g := by simp only [br]; noncomm_ring
  have e2 : (g * n - n * g) * star g * star n = cm g n - n * (g * star g) * star n := by
    simp only [cm]; noncomm_ring
  rw [mul_star_one hg, mul_one, mul_star_one hn] at e2
  rw [ad, e, ← e2]; noncomm_ring

theorem sqn_err {w : Q F a b} (hw : w.re = 0) (h0 : nrd (1 + w) ≠ 0) :
    sqn (1 + w) - 1 - (w + w) = (sqn (1 + w) - 1) * w := by
  have e : (1 + w) * (1 + w) - nrd (1 + w) • (1 : Q F a b) - nrd (1 + w) • (w + w) =
      ((1 + w) * (1 + w) - nrd (1 + w) • (1 : Q F a b)) * w := by
    ext <;> simp [nrd, hw] <;> ring
  have e2 : sqn (1 + w) - 1 = (nrd (1 + w))⁻¹ • ((1 + w) * (1 + w) - nrd (1 + w) • (1 : Q F a b)) := by
    rw [smul_sub, inv_smul_smul₀ h0, sqn]
  rw [e2, smul_mul_assoc, ← e, smul_sub _ _ (nrd (1 + w) • (w + w)), inv_smul_smul₀ h0]

theorem pure_mul_err' (x y : Q F a b) :
    pure (x * y) - pure x - pure y = pure ((x - 1) * (y - 1)) := by
  ext <;> simp <;> ring

theorem re_mul_pure (y n : Q F a b) : (y * pure n).re = bil y n := by simp [bil]

theorem bil_ad {e : Q F a b} (he : e.re = 0) (m : Q F a b) :
    2 * bil (ad m e) e = bil (br m e) (br m e) := by
  simp [ad, br, bil, he]; ring

theorem bil_br_conj (u n : Q F a b) :
    bil (br (u * n * star u) (pure n)) (br u n * pure n) =
      -2 * u.re * bil n n * bil (br u n) (br u n) := by
  simp [br, bil]; ring

theorem br_sqn (n : Q F a b) {w : Q F a b} (hw : w.re = 0) : br (sqn (1 + w)) n = (2 * (nrd (1 + w))⁻¹) • br w n := by
  have : br ((1 + w) * (1 + w)) n = (2 : F) • br w n := by ext <;> simp [br, hw] <;> ring
  rw [mul_comm, mul_smul, ← this, sqn]
  generalize (1 + w) * (1 + w) = u
  simp only [br, smul_mul_assoc, mul_smul_comm, ← smul_sub]

theorem br_orth {n w : Q F a b} (hw : w.re = 0) (ho : bil w n = 0) :
    bil (br w n) (br w n) = -4 * bil n n * bil w w := by
  have : ∀ x y : Q F a b, y.re = 0 →
      bil (br y x) (br y x) = 4 * (bil y x ^ 2 - bil x x * bil y y) := fun x y hy => by
    simp [br, bil, hy]; ring
  rw [this n w hw, ho]; ring

theorem kap_ne [NeZero (2 : F)] (hd : ∀ x : Q F a b, x ≠ 0 → nrd x ≠ 0) {u n : Q F a b}
    (hu : u.re ≠ 0) (hn : bil n n ≠ 0) (hb : br u n ≠ 0) :
    bil (ad (u * n * star u) (pure n)) n ≠ 0 := by
  intro h
  have h1 := bil_ad (pure_re n) (u * n * star u)
  rw [bil_pure_right, h, mul_zero] at h1
  have h2 : br (u * n * star u) (pure n) = 0 :=
    by_contra fun h0 => KernelCore.Approx.bil_self_ne hd (br_re _ _) h0 h1.symm
  have h3 := bil_br_conj u n
  rw [h2, show bil (0 : Q F a b) (br u n * pure n) = 0 by simp [bil]] at h3
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne') hu) hn)
    (KernelCore.Approx.bil_self_ne hd (br_re _ _) hb) h3.symm

end Alg

variable {k : Type} [Field k] [FFld k] [RatF k] {E : Env k}

/-! ### Bounds -/

theorem sm_add {r : ℕ} {x y : E.D} (hx : E.Sm r x) (hy : E.Sm r y) : E.Sm r (x + y) :=
  fun v hv => (hx v hv).add (hy v hv)
theorem sm_sub {r : ℕ} {x y : E.D} (hx : E.Sm r x) (hy : E.Sm r y) : E.Sm r (x - y) :=
  fun v hv => (hx v hv).sub (hy v hv)
theorem sm_neg {r : ℕ} {x : E.D} (hx : E.Sm r x) : E.Sm r (-x) := fun v hv => (hx v hv).neg
theorem sm_pure {r : ℕ} {x : E.D} (hx : E.Sm r x) : E.Sm r (pure x) := fun v hv => (hx v hv).pure
theorem sm_star {r : ℕ} {x : E.D} (hx : E.Sm r x) : E.Sm r (star x) := fun v hv => (hx v hv).star

theorem sm_mul {r : ℕ} {x y : E.D} (hx : E.Sm r x) (hy : E.Sm r y) : E.Sm (r + r) (x * y) :=
  fun v hv => ((hx v hv).mul (hy v hv)).mono (by
    simp only [rad, ← KernelCore.Approx.Mod.t_add]; exact E.μ.t_anti v (by omega))

/-- Integrality on `V`. -/
abbrev Ig (x : E.D) : Prop := ∀ v ∈ E.V, At v 1 x

theorem ig_of {r : ℕ} {u : E.U} (hu : u ∈ E.F r) : Ig (u : E.D) :=
  fun v hv => at_one_of (rad_le_one r v) (hu.1 v hv)

theorem sm_mul_ig {r : ℕ} {x y : E.D} (hx : E.Sm r x) (hy : Ig y) : E.Sm r (x * y) :=
  fun v hv => ((hx v hv).mul (hy v hv)).mono (mul_one _).le
theorem ig_mul_sm {r : ℕ} {x y : E.D} (hx : Ig x) (hy : E.Sm r y) : E.Sm r (x * y) :=
  fun v hv => ((hx v hv).mul (hy v hv)).mono (one_mul _).le
theorem ig_star {x : E.D} (hx : Ig x) : Ig (star x) := fun v hv => (hx v hv).star
theorem sm_br {r : ℕ} {n x : E.D} (hn : Ig n) (hx : E.Sm r x) : E.Sm r (br n x) :=
  sm_sub (sm_mul_ig hx hn) (ig_mul_sm hn hx)

theorem sm_pure_sub {r : ℕ} {x : E.D} (hx : E.Sm r (x - 1)) : E.Sm r (pure x) := by
  have := sm_pure hx
  rwa [pure_sub, KernelCore.Approx.pure_one, sub_zero] at this

theorem sm_star_sub {r : ℕ} {x : E.D} (hx : E.Sm r (x - 1)) : E.Sm r (star x - 1) := by
  simpa using sm_star hx

/-- `L` loses at most `δ` levels. -/
def Lo (δ : ℕ) (L : E.D → E.D) : Prop := ∀ r y, E.Sm (r + δ) y → E.Sm r (L y)

theorem exists_ig (x : E.D) : ∃ δ : ℕ, Ig (E.μ.M ^ δ • x) := by
  obtain ⟨l, hl, -, hx⟩ := Ctx.exists_den_D x
  obtain ⟨δ, hδ⟩ := E.μ.exists_t_le (fun v => nv v l) fun v _ => KernelCore.Approx.nv_pos v hl
  refine ⟨δ, fun v hv => ?_⟩
  rw [show E.μ.M ^ δ • x = (E.μ.M ^ δ / l) • (l • x) by rw [smul_smul, div_mul_cancel₀ _ hl]]
  refine ((hx v).smul _).mono ?_
  rw [mul_one, show nv v (E.μ.M ^ δ / l) = E.μ.t δ v / nv v l by
    rw [← E.μ.nv_pow]; simp [nv], div_le_one (KernelCore.Approx.nv_pos v hl)]
  exact hδ v hv

theorem sm_of_shift {r δ : ℕ} {x : E.D} (h : E.Sm (r + δ) (E.μ.M ^ δ • x)) : E.Sm r x :=
  fun v hv => by
    have := h v hv
    rwa [show E.rad (r + δ) v = nv v (E.μ.M ^ δ) * E.rad r v by
      rw [E.μ.nv_pow]; simp only [rad, KernelCore.Approx.Mod.t]; ring,
      Ctx.at_smul_iff (pow_ne_zero _ E.μ.ne)] at this

theorem lo_mul (q : E.D) : ∃ δ, Lo δ fun y => y * q :=
  (exists_ig q).imp fun δ h r y hy => sm_of_shift (by rw [← mul_smul_comm]; exact sm_mul_ig hy h)

theorem lo_bil {n : E.D} (hn : Ig n) (q : E.D) : ∃ δ, Lo δ fun y => bil y n • q :=
  (exists_ig q).imp fun δ h r y hy => sm_of_shift fun v hv => by
    rw [smul_comm, ← re_mul_pure]
    exact ((h v hv).smul _).mono ((mul_one _).trans_le
      (sm_mul_ig hy (fun v hv => (hn v hv).pure) v hv).re)

theorem Lo.mono {δ δ' : ℕ} {L : E.D → E.D} (h : Lo δ L) (hle : δ ≤ δ') : Lo δ' L :=
  fun r y hy => h r y (Sm.mono hy (by omega))

theorem Lo.comp {δ δ' : ℕ} {L L' : E.D → E.D} (h : Lo δ L) (h' : Lo δ' L') :
    Lo (δ + δ') fun y => L (L' y) := fun r y hy => h r _ (h' (r + δ) y (add_assoc r δ δ' ▸ hy))

/-! ### Realizing vectors by commutators -/

/-- Some element of `N` is `1 + y` up to a quadratic error. -/
def Rl (N : Subgroup E.U) (r : ℕ) (y : E.D) : Prop :=
  ∃ c ∈ N, c ∈ E.F r ∧ E.Sm (r + r) (pure (c : E.D) - y)

theorem Rl.mul {N : Subgroup E.U} {r : ℕ} {y y' : E.D} (h : Rl N r y) (h' : Rl N r y') :
    Rl N r (y + y') := by
  obtain ⟨c, hc, hcF, hcy⟩ := h
  obtain ⟨c', hc', hcF', hcy'⟩ := h'
  refine ⟨c * c', mul_mem hc hc', mul_mem hcF hcF', ?_⟩
  have := sm_add (sm_add (sm_pure (sm_mul hcF.1 hcF'.1)) hcy) hcy'
  rw [← pure_mul_err'] at this
  rw [Units.val_mul]
  convert this using 1
  abel

variable {v0 : Place k} (hv0 : v0 ∈ E.V)
include hv0

theorem sqU_one_add {r : ℕ} {w : E.D} (hw : E.Sm r w) :
    nrd (1 + w) ≠ 0 ∧ sqU (1 + w) ∈ E.F r ∧ (sqU (1 + w) : E.D) = sqn (1 + w) := by
  have h : E.Sm r (1 + w - 1) := by rwa [add_sub_cancel_left]
  have h0 := Sm.nrd_ne' hv0 h
  exact ⟨h0, by simpa only [val_toU h0] using sqU_mem_F (toU_mem_H h0 h), val_sqU h0⟩

theorem rl_ad {N : Subgroup E.U} (hN : Nrm E.S N) {n : E.U} (hnF : n ∈ E.F 0) (hn : n ∈ N)
    {r : ℕ} {w : E.D} (hw : w.re = 0) (hs : E.Sm r w) : Rl N r (ad n (w + w)) := by
  obtain ⟨h0, hg, hgv⟩ := sqU_one_add hv0 hs
  set g := sqU (1 + w)
  have hcF : ⁅g, n⁆ ∈ E.F r := by
    rw [commutatorElement_def, mul_assoc g, mul_assoc g]
    exact mul_mem hg (conj_mem_F hnF.1 (inv_mem hg))
  refine ⟨_, comm_mem_right hN hn hg.2, hcF, ?_⟩
  have hgs : E.Sm r ((g : E.D) - 1) := hg.1
  have hi := ig_of hnF
  have e1 := sqn_err hw h0
  rw [← hgv] at e1
  have e : pure ((⁅g, n⁆ : E.U) : E.D) - ad n (w + w) =
      pure (br n ((g : E.D) - 1) * (star (g : E.D) - 1) * star (n : E.D) +
        ad n (((g : E.D) - 1) * w)) := by
    rw [← cm_err hg.2 hnF.2, ← e1, ad_sub _ (_ - 1), sub_add_sub_cancel, pure_sub, pure_sub,
      KernelCore.Approx.pure_one, sub_zero, pure_of_re (ad_re _ _), val_cm hg.2 hnF.2]
  rw [e]
  exact sm_pure (sm_add (sm_mul_ig (sm_mul (sm_br hi hgs) (sm_star_sub hgs)) (ig_star hi))
    (sm_mul_ig (sm_br hi (sm_mul hgs hs)) (ig_star hi)))

/-- A conjugate of `n` whose commutators move along the axis of `n`. -/
theorem exists_conj {N : Subgroup E.U} (hN : Nrm E.S N) {n : E.U} (hnF : n ∈ E.F 0)
    (hn : n ∈ N) (hd : bil (n : E.D) n ≠ 0) :
    ∃ m ∈ E.F 0, m ∈ N ∧ bil (ad (m : E.D) (pure (n : E.D))) n ≠ 0 := by
  obtain ⟨z, hz, hz0, ho⟩ := KernelCore.Approx.exists_orth E.X.div E.X.a_ne (n : E.D)
  obtain ⟨δ, hδ⟩ := exists_ig z
  set l := E.μ.M ^ (δ + 3)
  have hl : l ≠ 0 := pow_ne_zero _ E.μ.ne
  have hs : E.Sm 0 (l • z) := fun v hv => by
    rw [show l • z = E.μ.M ^ 3 • E.μ.M ^ δ • z by rw [smul_smul, ← pow_add, add_comm]]
    exact ((hδ v hv).smul _).mono (by rw [mul_one, E.μ.nv_pow]; rfl)
  obtain ⟨h0, hg, hgv⟩ := sqU_one_add hv0 hs
  set g := sqU (1 + l • z)
  have hre : (g : E.D).re ≠ 0 := fun h => by
    have := ((hg.1 v0 hv0).re).trans_lt (rad_lt_one hv0 0)
    simp [h, nv] at this
  have h4 : (4 : k) ≠ 0 := four_ne_zero'
  have hw : (l • z).re = 0 := by simp [hz]
  have hb : br (g : E.D) n ≠ 0 := fun h => by
    have h1 := br_orth (n := (n : E.D)) hw (by rw [bil_smul_left, ho, mul_zero])
    rw [hgv, br_sqn _ hw, smul_eq_zero] at h
    rw [h.resolve_left (mul_ne_zero two_ne' (inv_ne_zero h0)), bil_smul_left, bil_smul_right,
      show bil (0 : E.D) 0 = 0 by simp [bil]] at h1
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 h4) hd)
      (mul_ne_zero hl (mul_ne_zero hl (KernelCore.Approx.bil_self_ne E.X.div hz hz0))) h1.symm
  refine ⟨g * n * g⁻¹, conj_mem_F hg.1 hnF, hN g hg.2 n hn, ?_⟩
  rw [Units.val_mul, Units.val_mul, star_eq_inv hg.2]
  exact kap_ne E.X.div hre hd hb

/-- Every small pure quaternion is realized, with a bounded loss. -/
theorem exists_rl {N : Subgroup E.U} (hN : Nrm E.S N) {n : E.U} (hnF : n ∈ E.F 0)
    (hn : n ∈ N) (hd : bil (n : E.D) n ≠ 0) :
    ∃ δ, ∀ r y, y.re = 0 → E.Sm (r + δ) y → Rl N r y := by
  obtain ⟨m, hmF, hm, hκ⟩ := exists_conj hv0 hN hnF hn hd
  set P := ad (m : E.D) (pure (n : E.D))
  set κ := bil P n
  have h8 : 2 * (4 * bil (n : E.D) n) ≠ 0 := mul_ne_zero two_ne' (mul_ne_zero four_ne_zero' hd)
  let c : k := (2 * (4 * bil (n : E.D) n))⁻¹
  let L1 : E.D → E.D := fun y => br n y * (c • (n : E.D))
  let L2 : E.D → E.D := fun y => bil y n • ((2 * κ)⁻¹ • pure (n : E.D))
  let L3 : E.D → E.D := fun y => y - bil y n • (κ⁻¹ • P)
  have hi := ig_of hnF
  obtain ⟨δ1, h1⟩ := lo_mul (c • (n : E.D))
  obtain ⟨δ2, h2⟩ := lo_bil hi ((2 * κ)⁻¹ • pure (n : E.D))
  obtain ⟨δ3, h3⟩ := lo_bil hi (κ⁻¹ • P)
  have h1' : Lo (δ1 + δ3) fun y => L1 (L3 y) :=
    Lo.comp (L := L1) (L' := L3) (fun r y hy => h1 r _ (sm_br hi hy)) fun r y hy =>
      sm_sub (Sm.mono hy (Nat.le_add_right _ _)) (h3 r y hy)
  refine ⟨δ1 + δ3 + δ2, fun r y hy hs => ?_⟩
  have hy3 : (L3 y).re = 0 := by simp [L3, P, hy, ad_re]
  have ho3 : bil (L3 y) n = 0 := by
    simp only [L3, bil_sub_left, bil_smul_left]
    rw [inv_mul_cancel₀ hκ, mul_one, sub_self]
  have r1 := rl_ad hv0 hN hnF hn (w := L1 (L3 y)) (by
    change (br (n : E.D) (L3 y) * (c • (n : E.D))).re = 0
    rw [mul_smul_comm, QuaternionAlgebra.re_smul, pre_re, smul_zero]) (h1'.mono (Nat.le_add_right _ _) r y hs)
  have r2 := rl_ad hv0 hN hmF hm (w := L2 y) (by simp [L2])
    (h2.mono (Nat.le_add_left _ _) r y hs)
  convert r1.mul r2 using 1
  rw [ad_add, ad_add, ← two_smul k, ← two_smul k]
  simp only [L1, L2, mul_smul_comm, ad_smul, ad_pre hnF.2 hy3 ho3, smul_smul]
  rw [show 2 * (c * (4 * bil (n : E.D) n)) = 1 by
      rw [mul_left_comm]; exact inv_mul_cancel₀ h8, one_smul,
    show 2 * (bil y n * (2 * κ)⁻¹) = bil y n * κ⁻¹ by field_simp]
  simp only [L3, smul_smul]
  exact (sub_add_cancel y _).symm

theorem exists_dense_of {N : Subgroup E.U} (hN : Nrm E.S N) {n : E.U} (hnF : n ∈ E.F 0)
    (hn : n ∈ N) (hd : bil (n : E.D) n ≠ 0) :
    ∃ r, ∀ g ∈ E.F r, ∀ e : ℕ, ∃ x ∈ N, x⁻¹ * g ∈ E.F e := by
  obtain ⟨δ, hδ⟩ := exists_rl hv0 hN hnF hn hd
  have step : ∀ r, δ + 1 ≤ r → ∀ g ∈ E.F (r + δ), ∃ c ∈ N, c⁻¹ * g ∈ E.F (r + 1 + δ) := by
    intro r hr g hg
    obtain ⟨c, hc, hcF, hcy⟩ := hδ r _ (pure_re _) (sm_pure_sub hg.1)
    have hg' : g ∈ E.F r := F_anti (Nat.le_add_right _ _) hg
    have hF : c⁻¹ * g ∈ E.F r := mul_mem (inv_mem hcF) hg'
    refine ⟨c, hc, fun v hv => ?_, hF.2⟩
    have hp : E.Sm (r + r) (pure ((c⁻¹ * g : E.U) : E.D)) := by
      have := sm_sub (sm_pure (sm_mul (sm_star_sub hcF.1) hg'.1)) hcy
      rw [← pure_mul_err', pure_star] at this
      rw [Units.val_mul, star_eq_inv hcF.2]
      convert this using 1
      abel
    exact Ctx.re_near E.μ hv (g := ⟨_, hF.2⟩) (r := r + 1 + δ + 3) (by omega)
      ((hF.1 v hv).mono (E.μ.t_anti v (by omega))) ((hp v hv).mono (E.μ.t_anti v (by omega)))
  refine ⟨δ + 1 + δ, fun g hg e => ?_⟩
  have key : ∀ j, ∃ x ∈ N, x⁻¹ * g ∈ E.F (δ + 1 + j + δ) := fun j => by
    induction j with
    | zero => exact ⟨1, one_mem _, by simpa using hg⟩
    | succ j ih =>
      obtain ⟨x, hx, hxg⟩ := ih
      obtain ⟨c, hc, hcg⟩ := step _ (Nat.le_add_right _ _) _ hxg
      exact ⟨x * c, mul_mem hx hc, by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  obtain ⟨x, hx, hxg⟩ := key e
  exact ⟨x, hx, F_anti (by omega) hxg⟩

omit hv0 in
/-- A normal subgroup of finite index in `E.S` is dense in some `E.F r`. -/
theorem exists_dense {N : Subgroup E.U} (hN : Nrm E.S N) (hfin : N.relIndex E.S ≠ 0) :
    ∃ r, ∀ g ∈ E.F r, ∀ e : ℕ, ∃ x ∈ N, x⁻¹ * g ∈ E.F e := by
  rcases E.V.eq_empty_or_nonempty with hV | ⟨v0, hv0⟩
  · exact ⟨0, fun g hg e => ⟨1, one_mem _, fun v hv => by simp [hV] at hv, by simpa using hg.2⟩⟩
  have : (N.subgroupOf E.S).Normal := ⟨fun n hn g => hN g g.2 n hn⟩
  have hw : E.Wit N 0 (N.relIndex E.S) := ⟨Nat.pos_of_ne_zero hfin, fun s hs t ht =>
    (N.subgroupOf E.S).pow_index_mem ⟨⁅s, t⁆, mul_mem (mul_mem (mul_mem hs.2 ht.2)
      (inv_mem hs.2)) (inv_mem ht.2)⟩⟩
  obtain ⟨n, hnF, hn, hd, -⟩ := exists_field hw 1 ∅ (by simp) ∅ (by simp)
  rw [one_mul] at hd
  exact exists_dense_of hv0 hN hnF hn hd

end

end Semilocal.Dn
