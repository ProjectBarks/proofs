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

public import FunctionFieldKernel.Inputs.Defs
public import FunctionFieldKernel.Group.Local
public import FunctionFieldKernel.Approx.Base
public import FunctionFieldKernel.Defs.Two

/-! Quadratic subalgebras in coordinates and continuity of `x ↦ x / x̄`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace Tori

open KernelCore Filter
open scoped Topology
open KernelCore.Group (co smul_mem_cpl one_mem_cpl uv uv_pow_ne locOrd mem_pow_smul)

noncomputable section

/-- The quadratic algebra `F[√d]`. -/
abbrev QA {F : Type} [CommRing F] (d : F) : Type := QuadraticAlgebra F d 0

section Alg

variable {F : Type} [Field F] {d a b : F} {r : Quat a b}

/-- `z / z̄`. -/
def qq (z : QA d) : QA d := z.norm⁻¹ • (z * z)

theorem norm_qq {z : QA d} (h : z.norm ≠ 0) : (qq z).norm = 1 := by
  rw [qq, QuadraticAlgebra.norm_smul, map_mul, smul_eq_mul]; field_simp

theorem qq_of_norm {z : QA d} (h : z.norm = 1) : qq z = z * z := by
  rw [qq, h, inv_one, one_smul]

theorem star_mul' {z : QA d} (h : z.norm = 1) : star z * z = 1 := by
  rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, map_one]

/-- The embedding sending `√d` to `r`. -/
def hom (hr : r * r = algebraMap F _ d) : QA d →ₐ[F] Quat a b :=
  QuadraticAlgebra.lift ⟨r, by rw [hr, zero_smul, add_zero, _root_.Algebra.algebraMap_eq_smul_one]⟩

theorem hom_apply (hr : r * r = algebraMap F _ d) (z : QA d) :
    hom hr z = z.re • (1 : Quat a b) + z.im • r := rfl

theorem nrd_root (h0 : r.re = 0) (hr : r * r = algebraMap F _ d) : nrd r = -d := by
  have := congrArg QuaternionAlgebra.re hr
  rw [QuaternionAlgebra.algebraMap_eq] at this
  simp [h0] at this
  simp only [nrd, h0]; linear_combination -this

theorem star_hom (h0 : r.re = 0) (hr : r * r = algebraMap F _ d) (z : QA d) :
    star (hom hr z) = hom hr (star z) := by
  rw [hom_apply, hom_apply]; ext <;> simp [h0]

theorem nrd_hom (h0 : r.re = 0) (hr : r * r = algebraMap F _ d) (z : QA d) :
    nrd (hom hr z) = z.norm := by
  have e := nrd_root h0 hr
  simp only [nrd, h0] at e
  rw [hom_apply, QuadraticAlgebra.norm_def]
  simp only [nrd, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_one,
    QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, h0,
    smul_eq_mul]
  linear_combination z.im ^ 2 * e

theorem re_root [NeZero (2 : F)] (hd : ¬ IsSquare d) (hr : r * r = algebraMap F _ d) : r.re = 0 := by
  rw [QuaternionAlgebra.algebraMap_eq] at hr
  have h0 := congrArg QuaternionAlgebra.re hr
  have h1 := congrArg QuaternionAlgebra.imI hr
  have h2 := congrArg QuaternionAlgebra.imJ hr
  have h3 := congrArg QuaternionAlgebra.imK hr
  simp at h0 h1 h2 h3
  by_contra h
  have h' : 2 * r.re ≠ 0 := mul_ne_zero KernelCore.two_ne' h
  have e1 : r.imI = 0 := (mul_eq_zero.1 (show 2 * r.re * r.imI = 0 by linear_combination h1)).resolve_left h'
  have e2 : r.imJ = 0 := (mul_eq_zero.1 (show 2 * r.re * r.imJ = 0 by linear_combination h2)).resolve_left h'
  have e3 : r.imK = 0 := (mul_eq_zero.1 (show 2 * r.re * r.imK = 0 by linear_combination h3)).resolve_left h'
  rw [e1, e2, e3] at h0
  exact hd ⟨r.re, by linear_combination -h0⟩

/-- The centralizer of `r` is the image of `hom`. -/
theorem exists_hom [NeZero (2 : F)] (hd : d ≠ 0) (h0 : r.re = 0) (hr : r * r = algebraMap F _ d)
    {y : Quat a b} (hy : y * r = r * y) : ∃ z : QA d, hom hr z = y := by
  set w : Quat a b := ⟨0, y.imI, y.imJ, y.imK⟩
  have hw : y = y.re • (1 : Quat a b) + w := by ext <;> simp [w]
  have hc : w * r = r * w := by
    rw [hw, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at hy
    exact add_left_cancel hy
  have e1 : (2 : F) • (w * r) = trd (w * r) • (1 : Quat a b) := by
    rw [two_smul]
    nth_rw 2 [hc]
    ext <;> simp [trd, w, h0] <;> ring
  have e2 := congrArg (· * r) e1
  simp only [smul_mul_assoc, mul_assoc, hr, ← _root_.Algebra.commutes d w,
    ← _root_.Algebra.smul_def, smul_smul, one_mul] at e2
  have h2 : 2 * d ≠ 0 := mul_ne_zero KernelCore.two_ne' hd
  refine ⟨⟨y.re, (2 * d)⁻¹ * trd (w * r)⟩, ?_⟩
  rw [hom_apply, mul_smul, ← e2, inv_smul_smul₀ h2, ← hw]

/-- `hom` on norm-one elements. -/
def homG (h0 : r.re = 0) (hr : r * r = algebraMap F _ d) (z : QA d) (hz : z.norm = 1) :
    SL1 a b := ⟨hom hr z, (nrd_hom h0 hr z).trans hz⟩

/-- Base change. -/
def bc {F' : Type} [Field F'] (f : F →+* F') (d : F) : QA d →+* QA (f d) where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp] theorem bc_re {F' : Type} [Field F'] (f : F →+* F') (z : QA d) : (bc f d z).re = f z.re := rfl
@[simp] theorem bc_im {F' : Type} [Field F'] (f : F →+* F') (z : QA d) : (bc f d z).im = f z.im := rfl

theorem norm_bc {F' : Type} [Field F'] (f : F →+* F') (z : QA d) : (bc f d z).norm = f z.norm := by
  simp [QuadraticAlgebra.norm_def]

theorem bc_qq {F' : Type} [Field F'] (f : F →+* F') (z : QA d) : bc f d (qq z) = qq (bc f d z) := by
  rw [qq, qq, norm_bc, ← map_mul]
  ext <;> simp

theorem root_qmap {F' : Type} [Field F'] (f : F →+* F') (hr : r * r = algebraMap F _ d) :
    qmap f r * qmap f r = algebraMap F' _ (f d) := by
  rw [← map_mul, hr, QuaternionAlgebra.algebraMap_eq, QuaternionAlgebra.algebraMap_eq]
  ext <;> simp

theorem qmap_hom {F' : Type} [Field F'] (f : F →+* F') (hr : r * r = algebraMap F _ d) (z : QA d) :
    qmap f (hom hr z) = hom (root_qmap f hr) (bc f d z) := by
  rw [hom_apply, hom_apply]; ext <;> simp

/-- The error term `(τ^{2M})⁻¹ (x^M u) / (x^M u)̄`. -/
def err (τ : QA d) (M : ℕ) (x u : QA d) : QA d := star (τ ^ (2 * M)) * qq (x ^ M * u)

theorem err_self {τ : QA d} (hτ : τ.norm = 1) (M : ℕ) : err τ M τ 1 = 1 := by
  have h : (τ ^ M).norm = 1 := by rw [map_pow, hτ, one_pow]
  rw [err, mul_one, qq_of_norm h, ← pow_add, ← two_mul]
  exact star_mul' (by rw [map_pow, hτ, one_pow])

theorem norm_of_hom {F : Type} [Field F] {d a b : F} {r : Quat a b} (h0 : r.re = 0)
    (hr : r * r = algebraMap F _ d) {z : QA d} {g : SL1 a b} (h : hom hr z = g.val) :
    z.norm = 1 := by rw [← nrd_hom h0 hr, h, g.norm_eq]

theorem hom_comm {F : Type} [Field F] {d a b : F} {r : Quat a b}
    (hr : r * r = algebraMap F _ d) (z : QA d) : hom hr z * r = r * hom hr z := by
  have : hom hr ⟨0, 1⟩ = r := by rw [hom_apply]; simp
  have h := congrArg (hom hr) (mul_comm z ⟨0, 1⟩)
  rwa [map_mul, map_mul, this] at h

end Alg

/-! ## Continuity -/

section Cont

variable {F X : Type} [NormedField F] {d : F} [TopologicalSpace X] {x : X}

/-- Continuity in coordinates. -/
def CT (f : X → QA d) (x : X) : Prop :=
  ContinuousAt (fun y => (f y).re) x ∧ ContinuousAt (fun y => (f y).im) x

theorem CT.const (z : QA d) : CT (fun _ : X => z) x := ⟨continuousAt_const, continuousAt_const⟩

theorem CT.mul {f g : X → QA d} (hf : CT f x) (hg : CT g x) : CT (fun y => f y * g y) x := by
  obtain ⟨f1, f2⟩ := hf; obtain ⟨g1, g2⟩ := hg
  constructor <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> fun_prop

theorem CT.pow {f : X → QA d} (hf : CT f x) (n : ℕ) : CT (fun y => f y ^ n) x := by
  induction n with
  | zero => simpa using CT.const (x := x) (1 : QA d)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem CT.norm {f : X → QA d} (hf : CT f x) : ContinuousAt (fun y => (f y).norm) x := by
  obtain ⟨f1, f2⟩ := hf
  simp only [QuadraticAlgebra.norm_def]; fun_prop

theorem CT.qq {f : X → QA d} (hf : CT f x) (h : (f x).norm ≠ 0) : CT (fun y => qq (f y)) x := by
  have hn := hf.norm.inv₀ h
  obtain ⟨f1, f2⟩ := hf.mul hf
  exact ⟨hn.mul f1, hn.mul f2⟩

/-- Coordinates as a pair. -/
def pr (z : QA d) : F × F := (z.re, z.im)

/-- The element with given coordinates. -/
def ofPr (p : F × F) : QA d := ⟨p.1, p.2⟩

theorem CT.pr {f : X → QA d} (hf : CT f x) : ContinuousAt (fun y => pr (f y)) x :=
  hf.1.prodMk hf.2

theorem CT.ofPr {f : X → F × F} (hf : ContinuousAt f x) : CT (fun y => (ofPr (f y) : QA d)) x :=
  ⟨hf.fst, hf.snd⟩

theorem exists_err_near {τ : QA d} (hτ : τ.norm = 1) (M : ℕ) {U : Set (F × F)}
    (hU : U ∈ 𝓝 (1, 0)) : ∃ ε > 0, ∀ x u : QA d, dist (pr x) (pr τ) < ε → dist (pr u) (1, 0) < ε →
      x.norm ≠ 0 ∧ pr (err τ M x u) ∈ U := by
  let p : (F × F) × (F × F) := (pr τ, (1, 0))
  have h1 : CT (fun q : (F × F) × (F × F) => (ofPr q.1 : QA d)) p := CT.ofPr continuousAt_fst
  have h2 : CT (fun q : (F × F) × (F × F) => (ofPr q.2 : QA d)) p := CT.ofPr continuousAt_snd
  have h3 : ((ofPr p.1 : QA d) ^ M * ofPr p.2).norm ≠ 0 := by
    change (τ ^ M * 1).norm ≠ 0
    rw [mul_one, map_pow, hτ, one_pow]; exact one_ne_zero
  have h4 : CT (fun q : (F × F) × (F × F) => err τ M (ofPr q.1) (ofPr q.2)) p :=
    (CT.const _).mul (((h1.pow M).mul h2).qq h3)
  have h5 : pr (err τ M (ofPr p.1) (ofPr p.2)) = (1, 0) := by
    change pr (err τ M τ 1) = _; rw [err_self hτ]; rfl
  have h6 := h4.pr.eventually_mem (h5 ▸ hU)
  have h7 : ∀ᶠ q in 𝓝 p, (ofPr q.1 : QA d).norm ≠ 0 :=
    h1.norm.eventually_ne (show τ.norm ≠ 0 by rw [hτ]; exact one_ne_zero)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (h7.and h6)
  exact ⟨ε, hε, fun x u hx hu => h (y := (pr x, pr u)) (max_lt hx hu)⟩

end Cont

/-! ## Congruence subgroups -/

variable {Z : Setup} {v : Place Z.k} {d : Kv v} {r : Z.Dv v}

theorem exists_inK_near (hr : r * r = algebraMap (Kv v) _ d) (n : ℕ) :
    ∀ᶠ p in 𝓝 ((1 : Kv v), (0 : Kv v)), ∀ g : Z.Gv v, g.val = hom hr (ofPr p) → Z.InK v n g := by
  obtain ⟨c, hc, h⟩ := (locOrd Z.isOrder v).nbhd
  have hpos : 0 < ‖uv v ^ n‖ * c := mul_pos (norm_pos_iff.2 (uv_pow_ne v n)) hc
  have hcont : Continuous fun p : Kv v × Kv v =>
      (p.1 - 1) • co (1 : Z.Dv v) + p.2 • co r := by fun_prop
  have hev : ∀ᶠ p in 𝓝 ((1 : Kv v), (0 : Kv v)),
      ‖(p.1 - 1) • co (1 : Z.Dv v) + p.2 • co r‖ < ‖uv v ^ n‖ * c :=
    hcont.norm.continuousAt.eventually_lt continuousAt_const (by simpa using hpos)
  refine hev.mono fun p hp g hg => (mem_pow_smul Z.isOrder n).2
    (KernelCore.Group.LocOrd.in_of_norm_le h (uv_pow_ne v n) ?_)
  have : co (g.val - 1) = (p.1 - 1) • co (1 : Z.Dv v) + p.2 • co r := by
    have e : g.val - 1 = (p.1 - 1) • (1 : Z.Dv v) + p.2 • r := by
      rw [hg, hom_apply, sub_smul, one_smul]; simp only [ofPr]; abel
    rw [e]; simp only [co, map_add, map_smul]
  change ‖co (g.val - 1)‖ ≤ _
  rw [this]; exact hp.le

theorem inK_of_int (hr : r * r = algebraMap (Kv v) _ d) (hm : r ∈ Z.Ocomp v)
    {z : QA d} (h1 : ‖z.re‖ ≤ 1) (h2 : ‖z.im‖ ≤ 1) {g : Z.Gv v} (hg : g.val = hom hr z) :
    Z.InK v 0 g := by
  rw [KernelCore.Group.inK_zero, hg, hom_apply]
  exact add_mem (smul_mem_cpl h1 (one_mem_cpl Z.isOrder)) (smul_mem_cpl h2 hm)

end

end Tori
