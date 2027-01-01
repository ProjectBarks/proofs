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

public import QuaternionKernel.Semilocal.Core

/-!
# Inversion: the derived group of a congruence level contains a deeper level
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Semilocal

open QuaternionKernel NumberField Filter Topology
open QuaternionKernel.Algebra (Q sc coord ofCoord qinv emb qemb Bd)
open QuaternionKernel.Approx (pure bil sqn cj Ctx nv)
open QuaternionKernel.Approx.Ctx (At)
open scoped commutatorElement

noncomputable section

/-! ### Group identities -/

section Grp
variable {G : Type} [Group G]

theorem comm_inv_id {u c w w' : G} (hc : c * w = w' * c) :
    ⁅u⁻¹ * c, w⁆ * (w * w'⁻¹) = ⁅u⁻¹, w'⁆ := by
  have : c * w * c⁻¹ = w' := by rw [hc, mul_inv_cancel_right]
  simp only [commutatorElement_def]
  rw [← this]; group

theorem mem_of_comm_inv {N : Subgroup G} {u c w w' : G} (hc : c * w = w' * c)
    (h : ⁅u⁻¹ * c, w⁆ ∈ N) (hu : ⁅u⁻¹, w'⁆ ∈ N) : w * w'⁻¹ ∈ N :=
  (Subgroup.mul_mem_cancel_left N h).1 (comm_inv_id hc ▸ hu)

theorem comm_of_commute_mul {u w' n : G} (h : Commute u (n⁻¹ * w')) :
    ⁅u⁻¹, w'⁆ = ⁅u⁻¹, n⁆ := by
  have := comm_mul_right u⁻¹ n (n⁻¹ * w')
  rwa [mul_inv_cancel_left, commutatorElement_eq_one_iff_commute.2 h.inv_left, mul_one,
    mul_inv_cancel, mul_one] at this

theorem comm_mul_of_commute {e d n : G} (h : Commute e n) : ⁅(e * d)⁻¹, n⁆ = ⁅d⁻¹, n⁆ := by
  rw [_root_.mul_inv_rev, comm_mul_left, commutatorElement_eq_one_iff_commute.2 h.inv_left,
    mul_one, mul_inv_cancel, one_mul]

end Grp

/-! ### Formulas -/

section Alg
variable {F : Type} [Field F] [CharZero F] {a b : F}

/-- `(1 + g) / 2`. -/
def hf (g : Q F a b) : Q F a b := (1 + 1 : F)⁻¹ • (1 + g)

/-- The axis of `w n`. -/
def ax (n w : Q F a b) : Q F a b := pure (w * n)

/-- `ax n w`, up to a scalar, is `pure n * dd n w`. -/
def dd (n w : Q F a b) : Q F a b := (bil n (w * n))⁻¹ • (pure n * ax n w)

/-- The correction carrying `ax n w` to an element orthogonal to `f`. -/
def tt (n w f : Q F a b) : Q F a b :=
  1 - (bil (w * n) f * (bil f f)⁻¹) • (qinv (ax n w) * pure f)

theorem pure_comm (y : Q F a b) : pure y * y = y * pure y := by ext <;> simp <;> ring

theorem pure_comm_star (y : Q F a b) : pure y * star y = star y * pure y := by
  ext <;> simp <;> ring

theorem mul_eq_star_mul {c x : Q F a b} (hc : c.re = 0) (h : bil c x = 0) :
    c * x = star x * c := by
  have h' := QuaternionKernel.Approx.mul_add_mul_of_re hc (QuaternionKernel.Approx.pure_re x)
  rw [bil_pure_right, h, mul_zero, QuaternionKernel.Algebra.sc_zero, add_eq_zero_iff_eq_neg] at h'
  have e : c * x - star x * c = c * pure x + pure x * c := by ext <;> simp [hc] <;> ring
  rw [← sub_eq_zero, e, h', neg_add_cancel]

theorem hf_one : hf (1 : Q F a b) = 1 := by
  rw [hf, inv_smul_eq_iff₀ (by norm_num), add_smul, one_smul]

theorem sqn_smul {l : F} (hl : l ≠ 0) (x : Q F a b) : sqn (l • x) = sqn x := by
  simp only [sqn, QuaternionKernel.Algebra.nrd_smul, smul_mul_smul_comm, smul_smul]
  congr 1; field_simp

theorem sqn_hf {g : Q F a b} (hg : nrd g = 1) (h : nrd (hf g) ≠ 0) : sqn (hf g) = g := by
  rw [hf, sqn_smul (by norm_num)]
  exact sqn_one_add' hg fun h0 => h (by rw [hf, QuaternionKernel.Algebra.nrd_smul, h0, mul_zero])

theorem pure_mul_dd (n w : Q F a b) :
    pure n * dd n w = ((bil n (w * n))⁻¹ * bil n n) • ax n w := by
  rw [dd, mul_smul_comm, ← mul_assoc, QuaternionKernel.Approx.mul_self_of_re (QuaternionKernel.Approx.pure_re n),
    QuaternionKernel.Algebra.sc_mul, smul_smul, bil_pure_left, bil_pure_right]

theorem ax_mul_tt {n w f : Q F a b} (h : nrd (ax n w) ≠ 0) :
    ax n w * tt n w f = ax n w - (bil (w * n) f * (bil f f)⁻¹) • pure f := by
  rw [tt, mul_sub, mul_one, mul_smul_comm, ← mul_assoc, QuaternionKernel.Algebra.mul_qinv h, one_mul]

theorem tt_mul_star {n w : Q F a b} (h : nrd (ax n w) ≠ 0) (hf : bil w w ≠ 0) :
    ax n w * tt n w w * w = star w * (ax n w * tt n w w) := by
  rw [ax_mul_tt h]
  refine mul_eq_star_mul (by simp [ax]) ?_
  rw [QuaternionKernel.Approx.bil_sub_left, QuaternionKernel.Approx.bil_smul_left, bil_pure_left, ax, bil_pure_left,
    inv_mul_cancel_right₀ hf, sub_self]

theorem tt_smul (n w f : Q F a b) {l : F} (hl : l ≠ 0) : tt n w (l • f) = tt n w f := by
  simp only [tt, QuaternionKernel.Approx.bil_smul_left, QuaternionKernel.Approx.bil_smul_right, QuaternionKernel.Approx.pure_smul,
    mul_smul_comm, smul_smul]
  congr 2; field_simp

theorem tt_congr (n w : Q F a b) {f g : Q F a b} {l : F} (hl : l ≠ 0)
    (h : pure g = l • pure f) : tt n w g = tt n w f ∧ bil g g = l * (l * bil f f) := by
  have e : ∀ f, tt n w f = tt n w (pure f) := fun f => rfl
  refine ⟨by rw [e g, h, tt_smul _ _ _ hl]; rfl, ?_⟩
  rw [← bil_pure_left, ← bil_pure_right, h, QuaternionKernel.Approx.bil_smul_left,
    QuaternionKernel.Approx.bil_smul_right, bil_pure_left, bil_pure_right]

theorem pure_hf_sqn (f : Q F a b) (l : F) :
    pure (hf (sqn (lin f 1 l))) = (l * (nrd (lin f 1 l))⁻¹) • pure f := by
  have : (1 + 1 : F) ≠ 0 := by norm_num
  ext <;> simp [hf, sqn, lin] <;> field_simp <;> ring

theorem dd_one {n : Q F a b} (h : bil n n ≠ 0) : dd n 1 = 1 := by
  rw [dd, ax, one_mul, QuaternionKernel.Approx.mul_self_of_re (QuaternionKernel.Approx.pure_re n), bil_pure_left,
    bil_pure_right, QuaternionKernel.Algebra.sc_smul, inv_mul_cancel₀ h, QuaternionKernel.Algebra.sc_one]

theorem tt_one {n f : Q F a b} (h : bil f n = 0) : tt n 1 f = 1 := by
  rw [tt, one_mul, QuaternionKernel.Approx.bil_comm, h]; simp

variable {E : Type} [Field E] [CharZero E] (φ : F →+* E)

@[simp] theorem map_hf (g : Q F a b) : qmap φ (hf g) = hf (qmap φ g) := by simp [hf]
@[simp] theorem map_dd (n w : Q F a b) : qmap φ (dd n w) = dd (qmap φ n) (qmap φ w) := by
  simp only [dd, ax, QuaternionKernel.Algebra.qmap_smul, map_inv₀, map_mul, map_pure, ← map_bil]
@[simp] theorem map_tt (n w f : Q F a b) :
    qmap φ (tt n w f) = tt (qmap φ n) (qmap φ w) (qmap φ f) := by
  simp only [tt, ax, QuaternionKernel.Algebra.qmap_smul, map_inv₀, map_mul, map_sub, map_one, map_pure,
    map_qinv, ← map_bil]

end Alg

/-! ### Openness -/

section Loc
variable {F : Type} [NormedField F] [IsUltrametricDist F] [CharZero F] {a b : F}

/-- The data attached to `g` are nondegenerate and near `1`. -/
def Ok (n f : Q F a b) (t : ℝ) (g : Q F a b) : Prop :=
  bil n (hf g * n) ≠ 0 ∧ nrd (ax n (hf g)) ≠ 0 ∧ bil f f ≠ 0 ∧
    Bd t (hf g - 1) ∧ Bd t (dd n (hf g) - 1) ∧ Bd t (tt n (hf g) f - 1)

theorem ev_near {Y : Type*} [TopologicalSpace Y] {p : Y → Q F a b} {y : Y} {t : ℝ}
    (ht : 0 < t) (hp : ContinuousAt p y) (h : Bd t (p y - 1)) : ∀ᶠ z in 𝓝 y, Bd t (p z - 1) :=
  Tendsto.eventually (p := Bd t) (f := fun z => p z - 1) (hp.sub continuousAt_const)
    (eventually_bd ht h)

theorem ca_pure {Y : Type*} [TopologicalSpace Y] {p : Y → Q F a b} {y : Y}
    (hp : ContinuousAt p y) : ContinuousAt (fun z => pure (p z)) y :=
  (c_pure (continuous_id (X := Q F a b))).continuousAt.comp hp

theorem ca_bil {Y : Type*} [TopologicalSpace Y] {p q : Y → Q F a b} {y : Y}
    (hp : ContinuousAt p y) (hq : ContinuousAt q y) :
    ContinuousAt (fun z => bil (p z) (q z)) y :=
  (c_bil (continuous_fst (X := Q F a b) (Y := Q F a b)) continuous_snd).continuousAt.comp
    (f := fun z => (p z, q z)) (hp.prodMk hq)

theorem eventually_ok {Y : Type*} [TopologicalSpace Y] {n : Q F a b} {f g : Y → Q F a b} {y : Y}
    {t : ℝ} (ht : 0 < t) (hg : ContinuousAt g y) (hf' : ContinuousAt f y)
    (h : Ok n (f y) t (g y)) : ∀ᶠ z in 𝓝 y, Ok n (f z) t (g z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hw : ContinuousAt (fun z => hf (g z)) y :=
    ContinuousAt.smul (f := fun _ => (1 + 1 : F)⁻¹) (g := fun z => 1 + g z) continuousAt_const
      (continuousAt_const.add hg)
  have hy : ContinuousAt (fun z => hf (g z) * n) y := hw.mul continuousAt_const
  have hu : ContinuousAt (fun z => ax n (hf (g z))) y := ca_pure hy
  have b1 := ca_bil (continuousAt_const (y := n)) hy
  have b3 := ca_bil hf' hf'
  have hd : ContinuousAt (fun z => dd n (hf (g z))) y :=
    (b1.inv₀ h1).smul ((continuousAt_const (y := pure n)).mul hu)
  have hi : ContinuousAt (fun z => qinv (ax n (hf (g z)))) y :=
    (continuousAt_qinv h2).comp (f := fun z => ax n (hf (g z))) hu
  have htt : ContinuousAt (fun z => tt n (hf (g z)) (f z)) y :=
    (continuousAt_const (y := (1 : Q F a b))).sub
      (((ca_bil hy hf').mul (b3.inv₀ h3)).smul (hi.mul (ca_pure hf')))
  have hn : ∀ᶠ z in 𝓝 y, nrd (ax n (hf (g z))) ≠ 0 :=
    Tendsto.eventually (p := fun x => nrd x ≠ 0) hu (eventually_nrd_ne h2)
  exact (b1.eventually_ne h1).and (hn.and ((b3.eventually_ne h3).and
    ((ev_near ht hw h4).and ((ev_near ht hd h5).and (ev_near ht htt h6)))))

theorem eventually_ok_line {n f : Q F a b} {t : ℝ} (ht : 0 < t) (hn : bil n n ≠ 0)
    (hf0 : bil f f ≠ 0) (ho : bil f n = 0) :
    ∀ᶠ l in 𝓝 (0 : F), nrd (lin f 1 l) ≠ 0 ∧ Ok n f t (sqn (lin f 1 l)) := by
  have h0 : lin f 1 (0 : F) = 1 := by simp [lin]
  have hl : ContinuousAt (fun l : F => lin f 1 l) 0 :=
    (c_lin continuous_const continuous_const continuous_id).continuousAt
  have h1 : nrd (lin f 1 (0 : F)) ≠ 0 := by simp [h0]
  have hs : ContinuousAt (fun l : F => sqn (lin f 1 l)) 0 :=
    ContinuousAt.comp (g := sqn) (f := fun l : F => lin f 1 l) (continuousAt_sqn h1) hl
  refine (Tendsto.eventually (p := fun x => nrd x ≠ 0) hl (eventually_nrd_ne h1)).and
    (eventually_ok (f := fun _ => f) (g := fun l : F => sqn (lin f 1 l)) ht hs
      continuousAt_const ?_)
  have z : Bd t (0 : Q F a b) := QuaternionKernel.Algebra.bd_zero ht.le
  rw [h0, show sqn (1 : Q F a b) = 1 by simp [sqn]]
  simp only [Ok, hf_one, dd_one hn, tt_one ho, sub_self, one_mul, ax, QuaternionKernel.Approx.nrd_of_re
    (QuaternionKernel.Approx.pure_re n), bil_pure_left, bil_pure_right]
  exact ⟨hn, neg_ne_zero.2 hn, hf0, z, z, z⟩

theorem Ok.line {n f : Q F a b} {t : ℝ} {l : F} (h : Ok n f t (sqn (lin f 1 l))) (hl : l ≠ 0)
    (hn : nrd (lin f 1 l) ≠ 0) : Ok n (hf (sqn (lin f 1 l))) t (sqn (lin f 1 l)) := by
  have hμ := mul_ne_zero hl (inv_ne_zero hn)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨e1, e2⟩ := tt_congr n (hf (sqn (lin f 1 l))) hμ (pure_hf_sqn f l)
  simp only [Ok, e1, e2]
  exact ⟨h1, h2, mul_ne_zero hμ (mul_ne_zero hμ h3), h4, h5, h6⟩

end Loc

/-! ### The global argument -/

variable {k : Type} [Field k] [NumberField k]

namespace Env
variable {E : Env k}

/-- The conjugate of a unit. -/
def st (w : E.U) : E.U := toU (star (w : E.D))

theorem val_st (w : E.U) : (st w : E.D) = star (w : E.D) := val_toU (by simpa using nrd_unit w)

theorem sqU_eq_st (w : E.U) : sqU (w : E.D) = w * (st w)⁻¹ := sqU_eq w

/-- Hypotheses on `N`. -/
structure Ab (N : Subgroup E.U) (r m : ℕ) : Prop where
  wit : E.Wit N r m
  nrm : Nrm (E.H r) N
  comm : ∀ g ∈ E.F r, ∀ h ∈ E.F r, ⁅g, h⁆ ∈ N

variable {N : Subgroup E.U} {r m : ℕ}

theorem Ab.comm_left (hN : E.Ab N r m) {T x : E.U} (hT : T ∈ E.H (r + 1)) (hx : x ∈ E.F r) :
    ⁅T, x⁆ ∈ N := by
  obtain ⟨h, hh, hc⟩ := core_comm hN.wit hN.nrm hx.1 hT
  exact (Subgroup.mul_mem_cancel_left N (inv_mem (hN.comm h hh x hx))).1 hc

theorem Ab.comm' (hN : E.Ab N r m) {T x : E.U} (hT : T ∈ E.H (r + 1)) (hx : x ∈ E.H (r + 1)) :
    ⁅T, x⁆ ∈ N := by
  obtain ⟨h, hh, hc⟩ := core_comm hN.wit hN.nrm (H_anti r.le_succ hx) hT
  have : ⁅h, x⁆ ∈ N := by rw [← commutatorElement_inv]; exact inv_mem (hN.comm_left hx hh)
  exact (Subgroup.mul_mem_cancel_left N (inv_mem this)).1 hc

/-- **Inversion.** -/
theorem Ab.mem_of_inv (hN : E.Ab N r m) {u c w : E.U} (hw : w ∈ E.H (r + 1))
    (hT : u⁻¹ * c ∈ E.H (r + 1)) (hc : c * w = st w * c) (hu : ⁅u⁻¹, st w⁆ ∈ N) :
    sqU (w : E.D) ∈ N := by
  rw [sqU_eq_st]
  exact mem_of_comm_inv hc (hN.comm' hT hw) hu

theorem sqU_hf {g : E.U} (hg : g ∈ E.S) (h : nrd (hf (g : E.D)) ≠ 0) :
    sqU (toU (hf (g : E.D)) : E.D) = g := by
  ext1; rw [val_toU h, val_sqU h, sqn_hf hg h]

/-! #### Empty `V` -/

theorem Ab.mem_of_empty (hN : E.Ab N r m) (hV : E.V = ∅) {g : E.U} (hg : g ∈ E.S)
    (h : nrd (1 + (g : E.D)) ≠ 0) : g ∈ N := by
  have hH : ∀ u, u ∈ E.H (r + 1) := fun u v hv => by simp [hV] at hv
  obtain ⟨c, hc, hcw⟩ := QuaternionKernel.Approx.exists_mul_eq_star_mul E.X.div E.X.a_ne (1 + (g : E.D))
  have e : sqU (toU (1 + (g : E.D)) : E.D) = g := by
    ext1; rw [val_toU h, val_sqU h, sqn_one_add' hg h]
  rw [← e]
  refine hN.mem_of_inv (u := 1) (c := toU c) (hH _) (hH _) (Units.ext ?_) (by simp)
  rw [Units.val_mul, Units.val_mul, val_st, val_toU h, val_toU (nrd_ne hc), hcw]

theorem nrd_one_add_ne {g : E.D} (h : pure g ≠ 0) : nrd (1 + g) ≠ 0 := nrd_ne fun e => h (by
  have := congrArg (fun y : E.D => pure y) e
  simpa [QuaternionKernel.Approx.pure_add, QuaternionKernel.Approx.pure_one, show pure (0 : E.D) = 0 by ext <;> simp]
    using this)

theorem Ab.le_of_empty (hN : E.Ab N r m) (hV : E.V = ∅) : E.S ≤ N := by
  intro x hx
  by_cases h : 1 + (x : E.D) = 0
  · let f : E.D := ⟨0, 1, 0, 0⟩
    have hf0 : f ≠ 0 := fun e => one_ne_zero (congrArg (·.imI) e)
    have hl : nrd (lin f 1 1) ≠ 0 := nrd_ne fun e => one_ne_zero (α := k) (by
      simpa using congrArg QuaternionAlgebra.re e)
    have hp : pure (sqn (lin f 1 1)) ≠ 0 := fun e => by
      have := pure_hf_sqn f 1
      rw [hf, QuaternionKernel.Approx.pure_smul, QuaternionKernel.Approx.pure_add, e, QuaternionKernel.Approx.pure_one, add_zero,
        smul_zero, QuaternionKernel.Approx.pure_of_re (x := f) rfl] at this
      exact smul_ne_zero (by simpa using hl) hf0 this.symm
    have hg : sqU (lin f 1 1) ∈ E.S := nrd_sqU _
    have h1 := hN.mem_of_empty hV hg (by rw [val_sqU hl]; exact nrd_one_add_ne hp)
    have h2 := hN.mem_of_empty hV (mul_mem hg hx) (nrd_one_add_ne (by
      rw [Units.val_mul, val_sqU hl, eq_neg_of_add_eq_zero_right h, mul_neg_one,
        show ∀ y : E.D, pure (-y) = -pure y from fun y => by ext <;> simp]
      exact neg_ne_zero.2 hp))
    exact (Subgroup.mul_mem_cancel_left N h1).1 h2
  · exact hN.mem_of_empty hV hx (nrd_ne h)

/-! #### Nonempty `V` -/

theorem Sm.nrd_ne' {v : Place k} (hv : v ∈ E.V) {x : E.D} (h : E.Sm r (x - 1)) : nrd x ≠ 0 :=
  fun h0 => by simpa [h0, nv] using nrd_norm_one (rad_lt_one hv r) (h v hv)

theorem sm_of {x : E.D} (h : ∀ v ∈ E.V, Bd (E.rad r v) (qmap (emb v) x - 1)) :
    E.Sm r (x - 1) := fun v hv => by
  change Bd _ (qmap (emb v) _); rw [map_sub, map_one]; exact h v hv

theorem Ab.mem_of_ok (hN : E.Ab N r m) {v0 : Place k} (hv0 : v0 ∈ E.V) {n g : E.U}
    (hn : n ∈ N) (hnS : n ∈ E.S) (hd : bil (n : E.D) n ≠ 0) (hg : g ∈ E.S)
    (h : ∀ v ∈ E.V, Ok (qmap (emb v) (n : E.D)) (hf (qmap (emb v) (g : E.D))) (E.rad (r + 1) v)
      (qmap (emb v) (g : E.D))) : g ∈ N := by
  simp only [Ok, ax, ← map_hf, ← map_dd, ← map_tt, ← map_mul, ← map_pure, map_bil, nrd_qmap,
    ne_eq, map_eq_zero] at h
  obtain ⟨h1, h2, h3, -⟩ := h v0 hv0
  set w := hf (g : E.D)
  have s4 : E.Sm (r + 1) (w - 1) := sm_of fun v hv => (h v hv).2.2.2.1
  have s5 : E.Sm (r + 1) (dd (n : E.D) w - 1) := sm_of fun v hv => (h v hv).2.2.2.2.1
  have s6 : E.Sm (r + 1) (tt (n : E.D) w w - 1) := sm_of fun v hv => (h v hv).2.2.2.2.2
  have nw := Sm.nrd_ne' hv0 s4
  have n5 := Sm.nrd_ne' hv0 s5
  have n6 := Sm.nrd_ne' hv0 s6
  have ne : nrd (pure (n : E.D)) ≠ 0 := by
    rw [QuaternionKernel.Approx.nrd_of_re (QuaternionKernel.Approx.pure_re _)]; exact neg_ne_zero.2 hd
  have h2' : nrd (ax (n : E.D) w) ≠ 0 := h2
  set W := toU w
  set e := toU (pure (n : E.D))
  set d := toU (dd (n : E.D) w)
  set T := toU (tt (n : E.D) w w)
  have vu : ((e * d : E.U) : E.D) = ((bil (n : E.D) (w * n))⁻¹ * bil (n : E.D) n) • ax n w := by
    rw [Units.val_mul, val_toU ne, val_toU n5, pure_mul_dd]
  rw [← sqU_hf hg nw]
  refine hN.mem_of_inv (u := e * d) (c := e * d * T) (toU_mem_H nw s4)
    (by rw [inv_mul_cancel_left]; exact toU_mem_H n6 s6) (Units.ext ?_) ?_
  · rw [Units.val_mul _ W, Units.val_mul (st W), Units.val_mul _ T, vu, val_st, val_toU nw,
      val_toU n6, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, tt_mul_star h2' h3]
  · have c1 : Commute (e * d) (n⁻¹ * st W) := Units.ext (by
      rw [Units.val_mul _ (n⁻¹ * st W), Units.val_mul (n⁻¹ * st W), vu, Units.val_mul n⁻¹,
        star_eq_inv hnS, val_st, val_toU nw, ← star_mul, smul_mul_assoc, mul_smul_comm, ax,
        pure_comm_star])
    rw [comm_of_commute_mul c1, comm_mul_of_commute (Units.ext (by
      rw [Units.val_mul, Units.val_mul, val_toU ne, pure_comm]))]
    exact comm_mem_right hN.nrm hn (inv_mem (H_anti r.le_succ (toU_mem_H n5 s5)))

/-- A nonzero scalar satisfying given conditions near `0` on `V`. -/
theorem exists_small (P : ∀ v, Kv v → Prop) (h : ∀ v ∈ E.V, ∀ᶠ l in 𝓝 (0 : Kv v), P v l) :
    ∃ l : k, l ≠ 0 ∧ ∀ v ∈ E.V, P v (emb v l) := by
  have hM : (E.μ.M : k) ≠ 0 := Nat.cast_ne_zero.2 E.μ.pos.ne'
  have : ∀ᶠ j : ℕ in atTop, ∀ v ∈ E.V, P v (emb v ((E.μ.M : k) ^ j)) :=
    (eventually_all_finset _).2 fun v hv => by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (E.μ.lt v hv)).eventually (h v hv)
  obtain ⟨j, hj⟩ := this.exists
  exact ⟨_, pow_ne_zero j hM, hj⟩

/-- Conditions near `g` on `V` hold on a coset `g F s`. -/
theorem exists_coset (g : E.U) (P : ∀ v, E.X.Dv v → Prop)
    (h : ∀ v ∈ E.V, ∀ᶠ y in 𝓝 (qmap (emb v) (g : E.D)), P v y) :
    ∃ s, ∀ x ∈ E.F s, ∀ v ∈ E.V, P v (qmap (emb v) ((g * x : E.U) : E.D)) := by
  have h' : ∀ v ∈ E.V, ∃ ε > 0, ∀ y : E.X.Dv v, Bd ε (y - 1) → P v (qmap (emb v) (g : E.D) * y) :=
    fun v hv => by
      have hc : Tendsto (fun y : E.X.Dv v => qmap (emb v) (g : E.D) * y) (𝓝 1)
          (𝓝 (qmap (emb v) (g : E.D))) :=
        (continuous_const.mul continuous_id).tendsto' _ _ (mul_one _)
      obtain ⟨ε, hε, hb⟩ := exists_ball (hc.eventually (h v hv))
      exact ⟨ε / 2, half_pos hε, fun y hy => hb y fun i =>
        (hy i).trans_lt (half_lt_self hε) |> fun h => by rwa [QuaternionKernel.Algebra.coord_sub] at h⟩
  choose! ε hε hP using h'
  obtain ⟨s, hs⟩ := exists_rad_le ε hε
  refine ⟨s, fun x hx v hv => ?_⟩
  rw [Units.val_mul, map_mul]
  refine hP v hv _ ?_
  have := (mem_H.1 hx.1 v hv).mono (hs v hv)
  change Bd _ (qmap (emb v) _) at this
  rwa [map_sub, map_one] at this

/-- **The derived group of a level contains a deeper level.** -/
theorem Ab.exists_le (hN : E.Ab N r m) : ∃ s, E.F s ≤ N := by
  rcases E.V.eq_empty_or_nonempty with hV | ⟨v0, hv0⟩
  · exact ⟨0, fun x hx => hN.le_of_empty hV hx.2⟩
  obtain ⟨n, hnF, hn, hd, -⟩ := exists_field hN.wit 1 ∅ (by simp) ∅ (by simp)
  rw [one_mul] at hd
  obtain ⟨f, hf1, hf0, ho⟩ := QuaternionKernel.Approx.exists_orth E.X.div E.X.a_ne (n : E.D)
  have hff := QuaternionKernel.Approx.bil_self_ne E.X.div hf1 hf0
  obtain ⟨l, hl, hL⟩ := exists_small (E := E)
    (fun v l => nrd (lin (qmap (emb v) f) 1 l) ≠ 0 ∧
      Ok (qmap (emb v) (n : E.D)) (qmap (emb v) f) (E.rad (r + 1) v)
        (sqn (lin (qmap (emb v) f) 1 l)))
    fun v _ => eventually_ok_line (rad_pos _ v) (by rw [map_bil]; exact (map_ne_zero _).2 hd)
      (by rw [map_bil]; exact (map_ne_zero _).2 hff) (by rw [map_bil, ho, map_zero])
  simp only [← map_one (emb _), ← map_lin, ← map_sqn, nrd_qmap, ne_eq, map_eq_zero] at hL
  have hnl := (hL v0 hv0).1
  have hok : ∀ v ∈ E.V, Ok (qmap (emb v) (n : E.D)) (hf (qmap (emb v) (sqU (lin f 1 l) : E.D)))
      (E.rad (r + 1) v) (qmap (emb v) (sqU (lin f 1 l) : E.D)) := fun v hv => by
    rw [val_sqU hnl, map_sqn, map_lin, map_one]
    have := (hL v hv).2
    rw [map_sqn, map_lin, map_one] at this
    exact this.line ((map_ne_zero _).2 hl) (by
      rw [← map_one (emb v), ← map_lin, nrd_qmap]; exact (map_ne_zero _).2 hnl)
  obtain ⟨s, hs⟩ := exists_coset (sqU (lin f 1 l))
    (fun v y => Ok (qmap (emb v) (n : E.D)) (hf y) (E.rad (r + 1) v) y)
    fun v hv => eventually_ok (g := id) (f := hf) (rad_pos _ v) continuousAt_id
      (ContinuousAt.smul (f := fun _ => (1 + 1 : Kv v)⁻¹) (g := fun z : E.X.Dv v => 1 + z)
        continuousAt_const (continuousAt_const.add continuousAt_id)) (hok v hv)
  have hg : sqU (lin f 1 l) ∈ E.S := nrd_sqU _
  refine ⟨s, fun x hx => (Subgroup.mul_mem_cancel_left N
    (hN.mem_of_ok hv0 hn hnF.2 hd hg hok)).1 (hN.mem_of_ok hv0 hn hnF.2 hd (mul_mem hg hx.2)
      (hs x hx))⟩

end Env

end

end Semilocal
