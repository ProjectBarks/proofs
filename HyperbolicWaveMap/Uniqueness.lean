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

public import HyperbolicWaveMap.Interface

/-!
# Uniqueness of smooth wave maps

Two smooth wave maps with the same Cauchy data agree.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## Uniqueness of smooth wave maps with given Cauchy data

Two smooth wave maps with the same Cauchy data at `t = -1` agree wherever both are defined.
The difference `u = Z - W` solves `∂_t² u - Δu = F`, where `F`, the difference of the
nonlinearities, is bounded by a multiple of `|u| + |∂u|` on each compact set. The energy
`E(t) = ∫ ψ((A - t)² - |x - c|²) (|u|² + |∂_t u|² + |∇u|²) dx` with the `C¹` weight
`ψ(s) = (max s 0)²` satisfies `E' ≤ (2 + L) E`, so it stays zero. -/

open Set Filter Topology Complex MeasureTheory
open scoped ContDiff
open HyperbolicWaveMap (E3 Field)

noncomputable section
namespace WaveMapProof.WaveUniq

/-! ### Partial derivatives within the slab -/

/-- Spacetime directions. -/
def dir : Fin 4 → ℝ × E3 :=
  Fin.cons (1, 0) fun i => (0, EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- The Minkowski metric. -/
def eta : Fin 4 → ℝ := Fin.cons (-1) fun _ => 1

/-- The slab `[-1, T) × ℝ³`. -/
def slab (T : ℝ) : Set (ℝ × E3) := Ico (-1) T ×ˢ univ

/-- Partial derivative within the slab. -/
def D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (μ : Fin 4)
    (u : ℝ × E3 → F) (p : ℝ × E3) : F := fderivWithin ℝ u (slab T) p (dir μ)

lemma uniqueDiffOn_slab (T : ℝ) : UniqueDiffOn ℝ (slab T) :=
  (uniqueDiffOn_Ico _ _).prod uniqueDiffOn_univ

lemma Ico_mem {T t : ℝ} (ht : t < T) : Ico (-1) T ∈ 𝓝[Ici (-1)] t := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s h1 h2
  exact ⟨h1, h2⟩

lemma hasDeriv_t {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    {u : ℝ × E3 → F} {p : ℝ × E3} (hp : p ∈ slab T) (hu : DifferentiableWithinAt ℝ u (slab T) p) :
    HasDerivWithinAt (fun s => u (s, p.2)) (D T 0 u p) (Ici (-1)) p.1 :=
  (hu.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s => (s, p.2)) p.1
    ((hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const _ _ _))
    fun _ hs => ⟨hs, trivial⟩).mono_of_mem_nhdsWithin (Ico_mem hp.1.2)

lemma hasDeriv_x {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    {u : ℝ × E3 → F} {p : ℝ × E3} (hp : p ∈ slab T) (hu : DifferentiableWithinAt ℝ u (slab T) p)
    (i : Fin 3) :
    HasDerivAt (fun r : ℝ => u (p.1, p.2 + r • EuclideanSpace.single i (1 : ℝ)))
      (D T i.succ u p) 0 := by
  have hl : HasDerivAt (fun r : ℝ => ((p.1, p.2 + r • EuclideanSpace.single i (1 : ℝ)) : ℝ × E3))
      (dir i.succ) 0 := by
    simpa [dir] using (hasDerivAt_const (0 : ℝ) p.1).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p.2)
  exact hasDerivWithinAt_univ.1 (hu.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0
    hl.hasDerivWithinAt (fun _ _ => ⟨hp.1, trivial⟩) (by simp))

lemma D_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    {u : ℝ × E3 → F} (hu : ContDiffOn ℝ ∞ u (slab T)) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (D T μ u) (slab T) :=
  (hu.fderivWithin (uniqueDiffOn_slab T) (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    {u : ℝ × E3 → F} (hu : ContDiffOn ℝ ∞ u (slab T)) {p : ℝ × E3} (hp : p ∈ slab T) :
    DifferentiableWithinAt ℝ u (slab T) p := (hu p hp).differentiableWithinAt (by simp)

lemma dt_eq {T : ℝ} {Z : Field} {p : ℝ × E3} (hp : p ∈ slab T)
    (hZ : DifferentiableWithinAt ℝ Z (slab T) p) : HyperbolicWaveMap.dt Z p = D T 0 Z p :=
  (hasDeriv_t hp hZ).derivWithin (uniqueDiffOn_Ici _ _ hp.1.1)

lemma dx_eq {T : ℝ} {Z : Field} {p : ℝ × E3} (hp : p ∈ slab T)
    (hZ : DifferentiableWithinAt ℝ Z (slab T) p) (i : Fin 3) :
    HyperbolicWaveMap.dx i Z p = D T i.succ Z p := (hasDeriv_x hp hZ i).deriv

lemma dtt_eq {T : ℝ} {Z : Field} (hZ : ContDiffOn ℝ ∞ Z (slab T)) {p : ℝ × E3}
    (hp : p ∈ slab T) : HyperbolicWaveMap.dt (HyperbolicWaveMap.dt Z) p = D T 0 (D T 0 Z) p := by
  refine ((hasDeriv_t hp (diff (D_smooth hZ 0) hp)).congr_of_eventuallyEq ?_
    (dt_eq hp (diff hZ hp))).derivWithin (uniqueDiffOn_Ici _ _ hp.1.1)
  filter_upwards [Ico_mem hp.1.2] with s hs
  exact dt_eq (p := (s, p.2)) ⟨hs, trivial⟩ (diff hZ ⟨hs, trivial⟩)

lemma dxx_eq {T : ℝ} {Z : Field} (hZ : ContDiffOn ℝ ∞ Z (slab T)) {p : ℝ × E3}
    (hp : p ∈ slab T) (i : Fin 3) :
    HyperbolicWaveMap.dx i (HyperbolicWaveMap.dx i Z) p = D T i.succ (D T i.succ Z) p := by
  have : (fun r : ℝ => HyperbolicWaveMap.dx i Z (p.1, p.2 + r • EuclideanSpace.single i (1 : ℝ))) =
      fun r : ℝ => D T i.succ Z (p.1, p.2 + r • EuclideanSpace.single i (1 : ℝ)) :=
    funext fun r => dx_eq (p := (p.1, p.2 + r • EuclideanSpace.single i (1 : ℝ))) ⟨hp.1, trivial⟩
      (diff hZ ⟨hp.1, trivial⟩) i
  change deriv _ 0 = _
  rw [this]; exact (hasDeriv_x hp (diff (D_smooth hZ _) hp) i).deriv

lemma sum_eta (a : Fin 4 → ℂ) : ∑ μ, (eta μ : ℂ) * a μ = -a 0 + ∑ i : Fin 3, a i.succ := by
  rw [Fin.sum_univ_succ]; simp [eta]

/-! ### Real inner product on `ℂ` -/

def ip (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

lemma ip_self (a : ℂ) : ip a a = ‖a‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply, ip]

lemma ip_nonneg (a : ℂ) : 0 ≤ ip a a := by rw [ip_self]; positivity

lemma ip_comm (a b : ℂ) : ip a b = ip b a := by unfold ip; ring

lemma ip_add (a b c : ℂ) : ip a (b + c) = ip a b + ip a c := by simp [ip]; ring

lemma ip_sum (a : ℂ) (b : Fin 3 → ℂ) : ip a (∑ i, b i) = ∑ i, ip a (b i) := by
  simp [ip, Fin.sum_univ_three]; ring

lemma two_ip_le (a b : ℂ) : 2 * ip a b ≤ ip a a + ip b b := by
  unfold ip; nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]

lemma two_mul_ip_le (a b : ℂ) {y r : ℝ} (hr : 0 < r) :
    2 * y * ip a b ≤ y ^ 2 / r * ip a a + r * ip b b := by
  have : 0 ≤ (y * a.re - r * b.re) ^ 2 + (y * a.im - r * b.im) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, ← sub_nonneg]
  have h : y ^ 2 * ip a a / r + r * ip b b - 2 * y * ip a b =
      ((y * a.re - r * b.re) ^ 2 + (y * a.im - r * b.im) ^ 2) / r := by
    unfold ip; field_simp; ring
  rw [h]; positivity

@[fun_prop] lemma continuous_ip {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => ip (f x) (g x) := by
  unfold ip; fun_prop

lemma hasDeriv_ip {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s => ip (f s) (g s)) (ip f' (g t) + ip (f t) g') t := by
  have re := fun {f : ℝ → ℂ} {f' : ℂ} (h : HasDerivAt f f' t) => reCLM.hasFDerivAt.comp_hasDerivAt t h
  have im := fun {f : ℝ → ℂ} {f' : ℂ} (h : HasDerivAt f f' t) => imCLM.hasFDerivAt.comp_hasDerivAt t h
  exact (((re hf).mul (re hg)).add ((im hf).mul (im hg))).congr_deriv (by simp [ip]; ring)

lemma hasDeriv_sq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => ip (f s) (f s)) (2 * ip (f t) f') t :=
  (hasDeriv_ip hf hf).congr_deriv (by rw [ip_comm f']; ring)

/-! ### A `C¹` weight on shrinking balls -/

def psi (s : ℝ) : ℝ := max s 0 ^ 2
def dpsi (s : ℝ) : ℝ := 2 * max s 0

@[fun_prop] lemma continuous_psi : Continuous psi := by unfold psi; fun_prop
@[fun_prop] lemma continuous_dpsi : Continuous dpsi := by unfold dpsi; fun_prop

lemma psi_nonneg (s : ℝ) : 0 ≤ psi s := sq_nonneg _
lemma dpsi_nonneg (s : ℝ) : 0 ≤ dpsi s := by unfold dpsi; positivity
lemma psi_of_nonpos {s : ℝ} (h : s ≤ 0) : psi s = 0 := by simp [psi, max_eq_right h]
lemma dpsi_of_nonpos {s : ℝ} (h : s ≤ 0) : dpsi s = 0 := by simp [dpsi, max_eq_right h]

lemma hasDeriv_psi (s : ℝ) : HasDerivAt psi (dpsi s) s := by
  have hp : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := fun s => by
    simpa using hasDerivAt_pow 2 s
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [dpsi_of_nonpos h.le]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h) fun r hr => psi_of_nonpos (le_of_lt hr))
  · rw [dpsi_of_nonpos le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun r hr => psi_of_nonpos hr) (psi_of_nonpos le_rfl)
    · have := (hp 0).hasDerivWithinAt (s := Ici 0)
      rw [mul_zero] at this
      exact this.congr (fun r hr => by simp [psi, max_eq_left (show 0 ≤ r from hr)])
        (by simp [psi])
  · rw [dpsi, max_eq_left h.le]
    exact (hp s).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds h) fun r (hr : 0 < r) => by simp [psi, max_eq_left hr.le])

def ax (i : Fin 3) : E3 := EuclideanSpace.single i 1

lemma sum_sq (x : E3) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm

lemma hasDeriv_normsq (x : E3) (i : Fin 3) :
    HasDerivAt (fun r : ℝ => ‖x + r • ax i‖ ^ 2) (2 * x i) 0 := by
  have : (fun r : ℝ => ‖x + r • ax i‖ ^ 2) = fun r => ‖x‖ ^ 2 + 2 * x i * r + r ^ 2 := by
    funext r
    rw [← sum_sq, ← sum_sq]
    fin_cases i <;> simp [ax, Fin.sum_univ_three] <;> ring
  rw [this]
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2 * x i)).const_add (‖x‖ ^ 2)).fun_add
    ((hasDerivAt_id' (0:ℝ)).fun_pow 2)

/-! ### Functions supported in a fixed ball -/

structure Loc (c : E3) (R : ℝ) (f : E3 → ℝ) : Prop where
  cont : Continuous f
  supp : ∀ x, R < ‖x - c‖ → f x = 0

namespace Loc
variable {c : E3} {R : ℝ} {f g : E3 → ℝ}

lemma int (h : Loc c R f) : Integrable f :=
  h.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall c R) fun x hx =>
      h.supp x (by simpa [dist_eq_norm] using hx))
lemma mul_right (h : Loc c R f) (hg : Continuous g) : Loc c R fun x => f x * g x :=
  ⟨h.cont.mul hg, fun x hx => by simp [h.supp x hx]⟩
lemma add (h : Loc c R f) (h' : Loc c R g) : Loc c R fun x => f x + g x :=
  ⟨h.cont.add h'.cont, fun x hx => by simp [h.supp x hx, h'.supp x hx]⟩
lemma const_mul (h : Loc c R f) (k : ℝ) : Loc c R fun x => k * f x :=
  ⟨continuous_const.mul h.cont, fun x hx => by simp [h.supp x hx]⟩
lemma sum {f : Fin 3 → E3 → ℝ} (h : ∀ i, Loc c R (f i)) : Loc c R fun x => ∑ i, f i x :=
  ⟨continuous_finsetSum _ fun i _ => (h i).cont, fun x hx => by simp [(h _).supp x hx]⟩
end Loc

/-! ### The energy estimate -/

/-- A field with its derivatives, all globally continuous. -/
structure Jet where
  u : Field
  ut : Field
  utt : Field
  ux : Fin 3 → Field
  uxt : Fin 3 → Field
  uxx : Fin 3 → Field

namespace Jet
variable (J : Jet)

def e (p : ℝ × E3) : ℝ := ip (J.u p) (J.u p) + ip (J.ut p) (J.ut p) + ∑ i, ip (J.ux i p) (J.ux i p)
def F (p : ℝ × E3) : ℂ := J.utt p - ∑ i, J.uxx i p
def src (p : ℝ × E3) : ℝ := 2 * ip (J.u p) (J.ut p) + 2 * ip (J.ut p) (J.F p)
def flux (i : Fin 3) (p : ℝ × E3) : ℝ := ip (J.ut p) (J.ux i p)
def dflux (i : Fin 3) (p : ℝ × E3) : ℝ := ip (J.uxt i p) (J.ux i p) + ip (J.ut p) (J.uxx i p)
def de (p : ℝ × E3) : ℝ := J.src p + 2 * ∑ i, J.dflux i p

lemma e_nonneg (p : ℝ × E3) : 0 ≤ J.e p := by
  unfold e; have := ip_nonneg (J.u p); have := ip_nonneg (J.ut p)
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ip_nonneg (J.ux i p)
  linarith

structure Good (a b : ℝ) : Prop where
  cu : Continuous J.u
  cut : Continuous J.ut
  cutt : Continuous J.utt
  cux : ∀ i, Continuous (J.ux i)
  cuxt : ∀ i, Continuous (J.uxt i)
  cuxx : ∀ i, Continuous (J.uxx i)
  du : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => J.u (s, x)) (J.ut (t, x)) t
  dut : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => J.ut (s, x)) (J.utt (t, x)) t
  dux : ∀ t ∈ Ioo a b, ∀ x i, HasDerivAt (fun s => J.ux i (s, x)) (J.uxt i (t, x)) t
  xut : ∀ t ∈ Ioo a b, ∀ x i, HasLineDerivAt ℝ (fun y => J.ut (t, y)) (J.uxt i (t, x)) x (ax i)
  xux : ∀ t ∈ Ioo a b, ∀ x i, HasLineDerivAt ℝ (fun y => J.ux i (t, y)) (J.uxx i (t, x)) x (ax i)

variable {J} {a b : ℝ}

lemma Good.ce (G : J.Good a b) : Continuous J.e :=
  ((continuous_ip G.cu G.cu).add (continuous_ip G.cut G.cut)).add
    (continuous_finsetSum _ fun i _ => continuous_ip (G.cux i) (G.cux i))
lemma Good.csrc (G : J.Good a b) : Continuous J.src :=
  (continuous_const.mul (continuous_ip G.cu G.cut)).add (continuous_const.mul
    (continuous_ip G.cut (G.cutt.sub (continuous_finsetSum _ fun i _ => G.cuxx i))))
lemma Good.cflux (G : J.Good a b) (i : Fin 3) : Continuous (J.flux i) :=
  continuous_ip G.cut (G.cux i)
lemma Good.cdflux (G : J.Good a b) (i : Fin 3) : Continuous (J.dflux i) :=
  (continuous_ip (G.cuxt i) (G.cux i)).add (continuous_ip G.cut (G.cuxx i))
lemma Good.cde (G : J.Good a b) : Continuous J.de :=
  G.csrc.add (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => G.cdflux i))

lemma Good.deriv_e (G : J.Good a b) {t : ℝ} (ht : t ∈ Ioo a b) (x : E3) :
    HasDerivAt (fun s => J.e (s, x)) (J.de (t, x)) t := by
  have h := ((hasDeriv_sq (G.du t ht x)).fun_add (hasDeriv_sq (G.dut t ht x))).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hasDeriv_sq (G.dux t ht x i))
  refine h.congr_deriv ?_
  have : J.utt (t, x) = J.F (t, x) + ∑ i, J.uxx i (t, x) := by simp [F]
  rw [this, ip_add, ip_sum]
  simp only [de, src, dflux, ip, Fin.sum_univ_three]
  ring

lemma src_le {L : ℝ} {p : ℝ × E3} (hF : ip (J.F p) (J.F p) ≤ L * J.e p) :
    J.src p ≤ (2 + L) * J.e p := by
  have h1 := two_ip_le (J.u p) (J.ut p)
  have h2 := two_ip_le (J.ut p) (J.F p)
  have h3 := ip_nonneg (J.u p)
  have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ip_nonneg (J.ux i p)
  unfold src; unfold e at *; linarith

end Jet

/-- The weight `ψ((A - t)² - |x - c|²)`. -/
structure Wt where
  c : E3
  A : ℝ
  R : ℝ

namespace Wt
variable (W : Wt)

def s (p : ℝ × E3) : ℝ := (W.A - p.1) ^ 2 - ‖p.2 - W.c‖ ^ 2
def w (p : ℝ × E3) : ℝ := psi (W.s p)
def wt (p : ℝ × E3) : ℝ := dpsi (W.s p) * (-2 * (W.A - p.1))
def wx (i : Fin 3) (p : ℝ × E3) : ℝ := dpsi (W.s p) * (-2 * (p.2 - W.c) i)

@[fun_prop] lemma cs : Continuous W.s := by unfold s; fun_prop
@[fun_prop] lemma cw : Continuous W.w := by unfold w; fun_prop
@[fun_prop] lemma cwt : Continuous W.wt := by unfold wt; fun_prop
@[fun_prop] lemma cwx (i : Fin 3) : Continuous (W.wx i) := by unfold wx; fun_prop

lemma s_nonpos {t : ℝ} {x : E3} (h1 : t < W.A) (h2 : W.A - t ≤ W.R) (hx : W.R < ‖x - W.c‖) :
    W.s (t, x) ≤ 0 := by
  unfold s; dsimp only; nlinarith

lemma lw {t : ℝ} (h1 : t < W.A) (h2 : W.A - t ≤ W.R) : Loc W.c W.R fun x => W.w (t, x) :=
  ⟨by fun_prop, fun x hx => psi_of_nonpos (W.s_nonpos h1 h2 hx)⟩
lemma lwt {t : ℝ} (h1 : t < W.A) (h2 : W.A - t ≤ W.R) : Loc W.c W.R fun x => W.wt (t, x) :=
  ⟨by fun_prop, fun x hx => by simp [wt, dpsi_of_nonpos (W.s_nonpos h1 h2 hx)]⟩
lemma lwx {t : ℝ} (h1 : t < W.A) (h2 : W.A - t ≤ W.R) (i : Fin 3) :
    Loc W.c W.R fun x => W.wx i (t, x) :=
  ⟨by fun_prop, fun x hx => by simp [wx, dpsi_of_nonpos (W.s_nonpos h1 h2 hx)]⟩

lemma deriv_w (t : ℝ) (x : E3) : HasDerivAt (fun r => W.w (r, x)) (W.wt (t, x)) t := by
  have h : HasDerivAt (fun r => (W.A - r) ^ 2 - ‖x - W.c‖ ^ 2) (-2 * (W.A - t)) t :=
    ((((hasDerivAt_id' t).const_sub W.A).fun_pow 2).sub_const (‖x - W.c‖ ^ 2)).congr_deriv
      (by simp)
  exact (hasDeriv_psi _).comp t h

lemma line_w (t : ℝ) (x : E3) (i : Fin 3) :
    HasLineDerivAt ℝ (fun y => W.w (t, y)) (W.wx i (t, x)) x (ax i) := by
  have h : HasDerivAt (fun r : ℝ => (W.A - t) ^ 2 - ‖x + r • ax i - W.c‖ ^ 2)
      (-2 * (x - W.c) i) 0 := by
    simp only [add_sub_right_comm x]
    exact ((hasDeriv_normsq (x - W.c) i).const_sub ((W.A - t) ^ 2)).congr_deriv (by ring)
  have := (hasDeriv_psi _).comp 0 h
  simp only [zero_smul, add_zero] at this
  exact this

/-- The flux through the shrinking boundary has a sign. -/
lemma bdry_nonpos (J : Jet) {t : ℝ} (h1 : t < W.A) (x : E3) :
    W.wt (t, x) * J.e (t, x) - 2 * ∑ i, W.wx i (t, x) * J.flux i (t, x) ≤ 0 := by
  rcases le_or_gt (W.s (t, x)) 0 with h | h
  · simp [wt, wx, dpsi_of_nonpos h]
  set r := W.A - t with hr
  have hr0 : 0 < r := sub_pos.2 h1
  set y := x - W.c
  set d := dpsi (W.s (t, x))
  have hd : 0 ≤ d := dpsi_nonneg _
  have hy : ∑ i, y i ^ 2 ≤ r ^ 2 := by rw [sum_sq]; unfold s at h; dsimp only at h; linarith
  have k := fun i => two_mul_ip_le (J.ut (t, x)) (J.ux i (t, x)) (y := y i) hr0
  have hsum : ∑ i, 2 * y i * J.flux i (t, x) ≤
      (∑ i, y i ^ 2) / r * ip (J.ut (t, x)) (J.ut (t, x)) +
        r * ∑ i, ip (J.ux i (t, x)) (J.ux i (t, x)) := by
    rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => k i
  have h2 : (∑ i, y i ^ 2) / r ≤ r := by rw [div_le_iff₀ hr0]; nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (ip_nonneg (J.ut (t, x)))
  have h4 := mul_nonneg hr0.le (ip_nonneg (J.u (t, x)))
  have h5 : ∑ i, 2 * y i * J.flux i (t, x) ≤ r * J.e (t, x) := by unfold Jet.e; linarith
  have h6 : W.wt (t, x) * J.e (t, x) - 2 * ∑ i, W.wx i (t, x) * J.flux i (t, x) =
      2 * d * (∑ i, 2 * y i * J.flux i (t, x) - r * J.e (t, x)) := by
    simp only [wt, wx, Fin.sum_univ_three]; change d * (-2 * r) * _ - 2 * (d * (-2 * y 0) * _ +
      d * (-2 * y 1) * _ + d * (-2 * y 2) * _) = _; ring
  rw [h6]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

end Wt

/-! ### Energy and Gronwall -/

lemma slice {f : ℝ × E3 → ℝ} (hf : Continuous f) (t : ℝ) : Continuous fun x => f (t, x) :=
  hf.comp (continuous_const.prodMk continuous_id)

section Energy
variable (W : Wt) (J : Jet)

def E (t : ℝ) : ℝ := ∫ x, W.w (t, x) * J.e (t, x)
def dE (p : ℝ × E3) : ℝ := W.wt p * J.e p + W.w p * J.de p
def div (i : Fin 3) (p : ℝ × E3) : ℝ := W.wx i p * J.flux i p + W.w p * J.dflux i p

variable {W J} {a b L : ℝ}

structure Setup (W : Wt) (J : Jet) (a b L : ℝ) : Prop where
  good : J.Good a b
  lt : b < W.A
  le : W.A - a ≤ W.R
  bound : ∀ t ∈ Ioo a b, ∀ x, ‖x - W.c‖ ≤ W.R → ip (J.F (t, x)) (J.F (t, x)) ≤ L * J.e (t, x)

lemma Setup.lw (S : Setup W J a b L) {t : ℝ} (ht : t ∈ Icc a b) :
    Loc W.c W.R fun x => W.w (t, x) := W.lw (ht.2.trans_lt S.lt) (by linarith [S.le, ht.1])
lemma Setup.lwt (S : Setup W J a b L) {t : ℝ} (ht : t ∈ Icc a b) :
    Loc W.c W.R fun x => W.wt (t, x) := W.lwt (ht.2.trans_lt S.lt) (by linarith [S.le, ht.1])
lemma Setup.lwx (S : Setup W J a b L) {t : ℝ} (ht : t ∈ Icc a b) (i : Fin 3) :
    Loc W.c W.R fun x => W.wx i (t, x) := W.lwx (ht.2.trans_lt S.lt) (by linarith [S.le, ht.1]) i

lemma Setup.lE (S : Setup W J a b L) {t : ℝ} (ht : t ∈ Icc a b) :
    Loc W.c W.R fun x => W.w (t, x) * J.e (t, x) := (S.lw ht).mul_right (slice S.good.ce t)

lemma Setup.ldE (S : Setup W J a b L) {t : ℝ} (ht : t ∈ Icc a b) :
    Loc W.c W.R fun x => dE W J (t, x) :=
  ((S.lwt ht).mul_right (slice S.good.ce t)).add ((S.lw ht).mul_right (slice S.good.cde t))

lemma Setup.deriv_E (S : Setup W J a b L) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (E W J) (∫ x, dE W J (t, x)) t := by
  have hc : Continuous (dE W J) :=
    (W.cwt.mul S.good.ce).add (W.cw.mul S.good.cde)
  have hK : IsCompact (Metric.closedBall W.c W.R) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a) (b := b)).prod hK).exists_bound_of_continuousOn
    hc.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x => W.w (s, x) * J.e (s, x))
    (F' := fun s x => dE W J (s, x)) (bound := (Metric.closedBall W.c W.R).indicator fun _ => M)
    (Ioo_mem_nhds ht.1 ht.2) ?_ (S.lE (Ioo_subset_Icc_self ht)).int
    (S.ldE (Ioo_subset_Icc_self ht)).int.1 ?_ ?_ ?_).2
  · exact eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs =>
      (S.lE (Ioo_subset_Icc_self hs)).int.1
  · refine Eventually.of_forall fun x s hs => ?_
    by_cases hx : x ∈ Metric.closedBall W.c W.R
    · rw [indicator_of_mem hx]; exact hM (s, x) ⟨Ioo_subset_Icc_self hs, hx⟩
    · rw [indicator_of_notMem hx, (S.ldE (Ioo_subset_Icc_self hs)).supp x
        (by simpa [dist_eq_norm] using hx)]; simp
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const hK.measure_ne_top)
  · exact Eventually.of_forall fun x s hs => (W.deriv_w s x).mul (S.good.deriv_e hs x)

lemma Setup.div_zero (S : Setup W J a b L) {t : ℝ} (ht : t ∈ Ioo a b) (i : Fin 3) :
    (Loc W.c W.R fun x => div W J i (t, x)) ∧ ∫ x, div W J i (t, x) = 0 := by
  have ht' := Ioo_subset_Icc_self ht
  have h1 := (S.lwx ht' i).mul_right (slice (S.good.cflux i) t)
  have h2 := (S.lw ht').mul_right (slice (S.good.cdflux i) t)
  have h3 := (S.lw ht').mul_right (slice (S.good.cflux i) t)
  refine ⟨h1.add h2, ?_⟩
  have hl : ∀ x, HasLineDerivAt ℝ (fun y => J.flux i (t, y)) (J.dflux i (t, x)) x (ax i) :=
    fun x => (hasDeriv_ip (S.good.xut t ht x i) (S.good.xux t ht x i)).congr_deriv
      (by simp [Jet.dflux])
  have key : ∫ x, W.w (t, x) * J.dflux i (t, x) = -∫ x, W.wx i (t, x) * J.flux i (t, x) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := ax i) h1.int h2.int h3.int
      (fun x _ => W.line_w t x i) (fun x _ => hl x)
  unfold div
  rw [integral_add h1.int h2.int, key, add_neg_cancel]

lemma Setup.dE_le (S : Setup W J a b L) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∫ x, dE W J (t, x) ≤ (2 + L) * E W J t := by
  have ht' := Ioo_subset_Icc_self ht
  have h1 := S.ldE ht'
  have h2 := (Loc.sum fun i => (S.div_zero ht i).1).const_mul 2
  have h3 := (S.lE ht').const_mul (2 + L)
  have h4 : ∫ x, 2 * ∑ i, div W J i (t, x) = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (S.div_zero ht i).1.int]
    simp [fun i => (S.div_zero ht i).2]
  rw [E, ← integral_const_mul, ← sub_zero (∫ x, dE W J (t, x)), ← h4, ← integral_sub h1.int h2.int]
  refine integral_mono (h1.int.sub h2.int) h3.int fun x => ?_
  have hb := W.bdry_nonpos J (ht.2.trans S.lt) x
  have hs : W.w (t, x) * J.src (t, x) ≤ (2 + L) * (W.w (t, x) * J.e (t, x)) := by
    rcases le_or_gt ‖x - W.c‖ W.R with hx | hx
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (Jet.src_le (S.bound t ht x hx)) (psi_nonneg _)
    · simp [(S.lw ht').supp x hx]
  simp only [dE, div, Jet.de, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

lemma E_nonneg (t : ℝ) : 0 ≤ E W J t :=
  integral_nonneg fun _ => mul_nonneg (psi_nonneg _) (J.e_nonneg _)

/-- If the energy vanishes at `a`, the field vanishes at the center at time `b`. -/
lemma Setup.vanish (S : Setup W J a b L) (hab : a ≤ b) (h0 : ∀ x, J.e (a, x) = 0) :
    J.u (b, W.c) = 0 := by
  have hA : (a : ℝ) ∈ Icc a b := left_mem_Icc.2 hab
  have hB : b ∈ Icc a b := right_mem_Icc.2 hab
  have hc : ContinuousOn (E W J) (Icc a b) :=
    continuousOn_integral_of_compact_support (f := fun t x => W.w (t, x) * J.e (t, x))
      (isCompact_closedBall W.c W.R) (W.cw.mul S.good.ce).continuousOn
      fun t x ht hx => (S.lE ht).supp x (by simpa [dist_eq_norm] using hx)
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s => Real.exp (-(2 + L) * s) * E W J s)
      (Real.exp (-(2 + L) * t) * ((∫ x, dE W J (t, x)) - (2 + L) * E W J t)) t := fun t ht =>
    ((((hasDerivAt_id' t).const_mul (-(2 + L))).exp).mul (S.deriv_E ht)).congr_deriv (by ring)
  have hanti := antitoneOn_of_deriv_nonpos (f := fun s => Real.exp (-(2 + L) * s) * E W J s)
    (convex_Icc a b) ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(2 + L) * s)).continuousOn.mul hc)
    (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht; rw [(hd t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 (S.dE_le ht)))
  have hEa : E W J a = 0 := by simp [E, h0]
  have hle := hanti hA hB hab
  simp only [hEa, mul_zero] at hle
  have hEb : E W J b = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (E_nonneg b)
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (psi_nonneg _) (J.e_nonneg _)) (S.lE hB).int).1 hEb
  have hz' := congrFun (((S.lE hB).cont.ae_eq_iff_eq volume continuous_const).1 hz) W.c
  have hw : 0 < W.w (b, W.c) := by
    have : 0 < (W.A - b) ^ 2 := pow_pos (sub_pos.2 S.lt) 2
    simp only [Wt.w, Wt.s, psi, sub_self, norm_zero]
    rw [max_eq_left (by linarith)]; nlinarith
  have he : J.e (b, W.c) = 0 := (mul_eq_zero.1 hz').resolve_left hw.ne'
  have := ip_nonneg (J.ut (b, W.c))
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ip_nonneg (J.ux i (b, W.c))
  have hu : ip (J.u (b, W.c)) (J.u (b, W.c)) ≤ 0 := by unfold Jet.e at he; linarith
  rw [ip_self] at hu
  exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hu (sq_nonneg _)))

end Energy

/-! ### Bound for the nonlinearity -/

def Q (v : Fin 4 → ℂ) : ℂ := ∑ μ, (eta μ : ℂ) * v μ ^ 2

/-- The right side of `∂_t² Z - ΔZ = i (∂Z·∂Z)/Y`. -/
def N (z : ℂ) (v : Fin 4 → ℂ) : ℂ := I * ((z.im⁻¹ : ℝ) : ℂ) * Q v

lemma norm_eta (μ : Fin 4) : ‖(eta μ : ℂ)‖ = 1 := by
  refine Fin.cases ?_ (fun i => ?_) μ <;> simp [eta]

lemma norm_Q_le {v : Fin 4 → ℂ} {M : ℝ} (hv : ∀ μ, ‖v μ‖ ≤ M) : ‖Q v‖ ≤ 4 * M ^ 2 := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => M ^ 2) fun μ _ => ?_).trans
    (by simp))
  rw [norm_mul, norm_eta, one_mul, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hv μ) 2

lemma norm_Q_sub_le {v v' : Fin 4 → ℂ} {M : ℝ} (hv : ∀ μ, ‖v μ‖ ≤ M) (hv' : ∀ μ, ‖v' μ‖ ≤ M) :
    ‖Q v - Q v'‖ ≤ 2 * M * ∑ μ, ‖v μ - v' μ‖ := by
  rw [Q, Q, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [← mul_sub, norm_mul, norm_eta, one_mul, sq_sub_sq, norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith [hv μ, hv' μ]))
    (norm_nonneg _)

lemma norm_N_sub_le {z z' : ℂ} {v v' : Fin 4 → ℂ} {m M : ℝ} (hm : 0 < m) (hz : m ≤ z.im)
    (hz' : m ≤ z'.im) (hv : ∀ μ, ‖v μ‖ ≤ M) (hv' : ∀ μ, ‖v' μ‖ ≤ M) :
    ‖N z v - N z' v'‖ ≤ (2 * M / m + 4 * M ^ 2 / m ^ 2) * (‖z - z'‖ + ∑ μ, ‖v μ - v' μ‖) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hv 0)
  have h1 : 0 < z.im := hm.trans_le hz
  have h2 : 0 < z'.im := hm.trans_le hz'
  have hq : |z.im⁻¹| ≤ 1 / m := by
    rw [abs_of_pos (inv_pos.2 h1), one_div]; exact inv_anti₀ hm hz
  have hdq : |z.im⁻¹ - z'.im⁻¹| ≤ ‖z - z'‖ / m ^ 2 := by
    rw [inv_sub_inv h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2), abs_sub_comm]
    refine div_le_div₀ (norm_nonneg _) (by simpa using abs_im_le_norm (z - z')) (by positivity) ?_
    rw [sq]; gcongr
  have e : N z v - N z' v' =
      I * (((z.im⁻¹ : ℝ) : ℂ) * (Q v - Q v') + ((z.im⁻¹ - z'.im⁻¹ : ℝ) : ℂ) * Q v') := by
    unfold N; push_cast; ring
  have hS : 0 ≤ ∑ μ, ‖v μ - v' μ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [e, norm_mul, norm_I, one_mul]
  calc _ ≤ ‖((z.im⁻¹ : ℝ) : ℂ) * (Q v - Q v')‖ + ‖((z.im⁻¹ - z'.im⁻¹ : ℝ) : ℂ) * Q v'‖ :=
        norm_add_le _ _
    _ ≤ 1 / m * (2 * M * ∑ μ, ‖v μ - v' μ‖) + ‖z - z'‖ / m ^ 2 * (4 * M ^ 2) := by
        simp only [norm_mul, norm_real, Real.norm_eq_abs]
        gcongr
        · exact norm_Q_sub_le hv hv'
        · exact norm_Q_le hv'
    _ ≤ _ := by
        have k1 : 0 ≤ 2 * M / m := by positivity
        have k2 : 0 ≤ 4 * M ^ 2 / m ^ 2 := by positivity
        have := mul_nonneg k1 (norm_nonneg (z - z'))
        have := mul_nonneg k2 hS
        have e1 : 1 / m * (2 * M * ∑ μ, ‖v μ - v' μ‖) = 2 * M / m * ∑ μ, ‖v μ - v' μ‖ := by ring
        have e2 : ‖z - z'‖ / m ^ 2 * (4 * M ^ 2) = 4 * M ^ 2 / m ^ 2 * ‖z - z'‖ := by ring
        rw [e1, e2]; linarith

lemma sq_le_of_le {F K d : ℝ} {v : Fin 4 → ℂ} (hF : 0 ≤ F)
    (h : F ≤ K * (d + ∑ μ, ‖v μ‖)) : F ^ 2 ≤ 5 * K ^ 2 * (d ^ 2 + ∑ μ, ‖v μ‖ ^ 2) := by
  refine (pow_le_pow_left₀ hF h 2).trans ?_
  rw [mul_pow, mul_comm 5, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
  simp only [Fin.sum_univ_four]
  set a := ‖v 0‖; set b := ‖v 1‖; set c := ‖v 2‖; set e := ‖v 3‖
  nlinarith [sq_nonneg (d - a), sq_nonneg (d - b), sq_nonneg (d - c), sq_nonneg (d - e),
    sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - e), sq_nonneg (b - c), sq_nonneg (b - e),
    sq_nonneg (c - e)]

/-! ### The difference of two wave maps -/

lemma mem_slab {T b t : ℝ} (hb : b < T) (ht : t ∈ Icc (-1 : ℝ) b) (x : E3) : (t, x) ∈ slab T :=
  ⟨⟨ht.1, ht.2.trans_lt hb⟩, trivial⟩

lemma slab_nhds {T : ℝ} {p : ℝ × E3} (h1 : -1 < p.1) (h2 : p.1 < T) : slab T ∈ 𝓝 p :=
  prod_mem_nhds (Ico_mem_nhds h1 h2) univ_mem

lemma D_comm {T : ℝ} {Z : Field} (hZ : ContDiffOn ℝ ∞ Z (slab T)) {p : ℝ × E3} (h1 : -1 < p.1)
    (h2 : p.1 < T) (μ ν : Fin 4) : D T μ (D T ν Z) p = D T ν (D T μ Z) p := by
  have hn := slab_nhds h1 h2
  have hc : ContDiffAt ℝ ∞ Z p := hZ.contDiffAt hn
  have hd : DifferentiableAt ℝ (fderiv ℝ Z) p :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ μ ν, D T μ (D T ν Z) p = fderiv ℝ (fderiv ℝ Z) p (dir μ) (dir ν) := fun μ ν => by
    have : D T ν Z =ᶠ[𝓝 p] fun q => fderiv ℝ Z q (dir ν) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show p ∈ Ioo (-1) T ×ˢ univ from ⟨⟨h1, h2⟩, trivial⟩)] with q hq
      rw [D, fderivWithin_of_mem_nhds (slab_nhds hq.1.1 hq.1.2)]
    change fderivWithin ℝ _ _ _ _ = _
    rw [fderivWithin_of_mem_nhds hn, this.fderiv_eq, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hc.isSymmSndFDerivAt (by simp) _ _

lemma eqn {T : ℝ} {Z : Field} (hZ : HyperbolicWaveMap.IsWaveMap T Z) {p : ℝ × E3} (hp : p ∈ slab T) :
    D T 0 (D T 0 Z) p - ∑ i : Fin 3, D T i.succ (D T i.succ Z) p = N (Z p) fun μ => D T μ Z p := by
  have h := (hZ.2 p hp.1.1 hp.1.2).2
  simp only [HyperbolicWaveMap.box, HyperbolicWaveMap.dot, dtt_eq hZ.1 hp, dxx_eq hZ.1 hp,
    dt_eq hp (diff hZ.1 hp), dx_eq hp (diff hZ.1 hp)] at h
  rw [N, Q, sum_eta, ← neg_inj, neg_sub, sub_eq_add_neg, add_comm, h]
  push_cast; ring

lemma restrict {T T' : ℝ} {Z : Field} (h : T ≤ T') (hZ : HyperbolicWaveMap.IsWaveMap T' Z) :
    HyperbolicWaveMap.IsWaveMap T Z :=
  ⟨hZ.1.mono (prod_mono (Ico_subset_Ico_right h) le_rfl),
    fun p h1 h2 => hZ.2 p h1 (h2.trans_le h)⟩

/-- Extend a field from the slab `[-1, b] × ℝ³` by clamping time. -/
def ext' {b : ℝ} (hb : -1 ≤ b) (f : Field) : Field := fun p => f ((projIcc (-1) b hb p.1 : ℝ), p.2)

lemma ext'_eq {b : ℝ} (hb : -1 ≤ b) (f : Field) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) b) (x : E3) :
    ext' hb f (t, x) = f (t, x) := by simp [ext', projIcc_of_mem hb ht]

lemma continuous_ext' {T b : ℝ} (hb : -1 ≤ b) (hbT : b < T) {f : Field}
    (hf : ContinuousOn f (slab T)) : Continuous (ext' hb f) :=
  hf.comp_continuous (f := fun p : ℝ × E3 => ((projIcc (-1) b hb p.1 : ℝ), p.2)) (by fun_prop)
    fun p => mem_slab hbT (projIcc (-1) b hb p.1).2 p.2

section Diff
variable {T b : ℝ} {Z W : Field}

/-- Difference of two fields, clamped. -/
def dl (hb : -1 ≤ b) (f g : Field) : Field := ext' hb fun p => f p - g p

def jet (T : ℝ) (hb : -1 ≤ b) (Z W : Field) : Jet where
  u := dl hb Z W
  ut := dl hb (D T 0 Z) (D T 0 W)
  utt := dl hb (D T 0 (D T 0 Z)) (D T 0 (D T 0 W))
  ux i := dl hb (D T i.succ Z) (D T i.succ W)
  uxt i := dl hb (D T 0 (D T i.succ Z)) (D T 0 (D T i.succ W))
  uxx i := dl hb (D T i.succ (D T i.succ Z)) (D T i.succ (D T i.succ W))

lemma cdl (hb : -1 ≤ b) (hbT : b < T) {f g : Field} (hf : ContDiffOn ℝ ∞ f (slab T))
    (hg : ContDiffOn ℝ ∞ g (slab T)) : Continuous (dl hb f g) :=
  continuous_ext' hb hbT (hf.continuousOn.sub hg.continuousOn)

lemma ddl (hb : -1 ≤ b) (hbT : b < T) {f g : Field} (hf : ContDiffOn ℝ ∞ f (slab T))
    (hg : ContDiffOn ℝ ∞ g (slab T)) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) b) (x : E3) :
    HasDerivAt (fun s => dl hb f g (s, x)) (dl hb (D T 0 f) (D T 0 g) (t, x)) t := by
  have ht' := Ioo_subset_Icc_self ht
  have hp := mem_slab hbT ht' x
  simp only [dl, ext'_eq hb _ ht']
  refine (((hasDeriv_t hp (diff hf hp)).fun_sub (hasDeriv_t hp (diff hg hp))).hasDerivAt
    (Ici_mem_nhds ht.1)).congr_of_eventuallyEq ?_
  exact eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs => ext'_eq hb _ hs x

lemma xdl (hb : -1 ≤ b) (hbT : b < T) {f g : Field} (hf : ContDiffOn ℝ ∞ f (slab T))
    (hg : ContDiffOn ℝ ∞ g (slab T)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) b) (x : E3) (i : Fin 3) :
    HasLineDerivAt ℝ (fun y => dl hb f g (t, y)) (dl hb (D T i.succ f) (D T i.succ g) (t, x)) x
      (ax i) := by
  have hp := mem_slab hbT ht x
  simp only [dl, ext'_eq hb _ ht]
  exact (hasDeriv_x hp (diff hf hp) i).fun_sub (hasDeriv_x hp (diff hg hp) i)

lemma good (hb : -1 ≤ b) (hbT : b < T) (hZ : ContDiffOn ℝ ∞ Z (slab T))
    (hW : ContDiffOn ℝ ∞ W (slab T)) : (jet T hb Z W).Good (-1) b := by
  have z1 := D_smooth hZ
  have w1 := D_smooth hW
  have z2 := fun μ ν => D_smooth (z1 ν) μ
  have w2 := fun μ ν => D_smooth (w1 ν) μ
  refine ⟨cdl hb hbT hZ hW, cdl hb hbT (z1 0) (w1 0), cdl hb hbT (z2 0 0) (w2 0 0),
    fun i => cdl hb hbT (z1 _) (w1 _), fun i => cdl hb hbT (z2 _ _) (w2 _ _),
    fun i => cdl hb hbT (z2 _ _) (w2 _ _), fun t ht x => ddl hb hbT hZ hW ht x,
    fun t ht x => ddl hb hbT (z1 0) (w1 0) ht x,
    fun t ht x i => ddl hb hbT (z1 _) (w1 _) ht x, fun t ht x i => ?_,
    fun t ht x i => xdl hb hbT (z1 _) (w1 _) (Ioo_subset_Icc_self ht) x i⟩
  have ht' := Ioo_subset_Icc_self ht
  have := xdl hb hbT (z1 0) (w1 0) ht' x i
  have h2 : t < T := ht.2.trans hbT
  simp only [jet, dl, ext'_eq hb _ ht', D_comm hZ (p := (t, x)) ht.1 h2 0 i.succ,
    D_comm hW (p := (t, x)) ht.1 h2 0 i.succ] at this ⊢
  exact this

lemma e_eq (hb : -1 ≤ b) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) b) (x : E3) :
    (jet T hb Z W).e (t, x) = ‖Z (t, x) - W (t, x)‖ ^ 2 +
      ∑ μ, ‖D T μ Z (t, x) - D T μ W (t, x)‖ ^ 2 := by
  simp only [Jet.e, jet, dl, ext'_eq hb _ ht, ip_self]
  rw [Fin.sum_univ_succ (fun μ => ‖D T μ Z (t, x) - D T μ W (t, x)‖ ^ 2), add_assoc]

lemma F_eq (hb : -1 ≤ b) (hbT : b < T) (hZ : HyperbolicWaveMap.IsWaveMap T Z)
    (hW : HyperbolicWaveMap.IsWaveMap T W) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) b) (x : E3) :
    (jet T hb Z W).F (t, x) = N (Z (t, x)) (fun μ => D T μ Z (t, x)) -
      N (W (t, x)) fun μ => D T μ W (t, x) := by
  have hp := mem_slab hbT ht x
  rw [← eqn hZ hp, ← eqn hW hp]
  simp only [Jet.F, jet, dl, ext'_eq hb _ ht, Finset.sum_sub_distrib]
  ring

/-- Bounds for one wave map on a compact cylinder. -/
lemma bounds (hb : -1 ≤ b) (hbT : b < T) (hZ : HyperbolicWaveMap.IsWaveMap T Z) (c : E3) {R : ℝ}
    (hR : 0 ≤ R) : ∃ m M : ℝ, 0 < m ∧ ∀ p ∈ Icc (-1 : ℝ) b ×ˢ Metric.closedBall c R,
      m ≤ (Z p).im ∧ ∀ μ, ‖D T μ Z p‖ ≤ M := by
  set K := Icc (-1 : ℝ) b ×ˢ Metric.closedBall c R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : K ⊆ slab T := fun p hp => mem_slab hbT hp.1 p.2
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn (f := fun p => (Z p).im)
    ⟨(-1, c), left_mem_Icc.2 hb, Metric.mem_closedBall_self hR⟩
    (continuous_im.comp_continuousOn (hZ.1.continuousOn.mono hsub))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun p μ => D T μ Z p)
    (continuousOn_pi.2 fun μ => (D_smooth hZ.1 μ).continuousOn.mono hsub)
  have hm : 0 < (Z p₀).im := (hZ.2 p₀ (hsub hp₀).1.1 (hsub hp₀).1.2).1
  exact ⟨_, M, hm, fun p hp => ⟨hmin hp, fun μ => (norm_le_pi_norm (fun μ => D T μ Z p) μ).trans
    (hM p hp)⟩⟩

/-- Two smooth wave maps with the same Cauchy data at `t = -1` agree. -/
theorem unique (hZ : HyperbolicWaveMap.IsWaveMap T Z) (hW : HyperbolicWaveMap.IsWaveMap T W)
    (h0 : ∀ x, Z (-1, x) = W (-1, x)) (h1 : ∀ x, HyperbolicWaveMap.dt Z (-1, x) = HyperbolicWaveMap.dt W (-1, x))
    (hb : -1 ≤ b) (hbT : b < T) (c : E3) : Z (b, c) = W (b, c) := by
  let V : Wt := ⟨c, b + 1, b + 2⟩
  have hR : 0 ≤ V.R := by change 0 ≤ b + 2; linarith
  obtain ⟨m, M, hm, hB⟩ := bounds hb hbT hZ c hR
  obtain ⟨m', M', hm', hB'⟩ := bounds hb hbT hW c hR
  set k := 2 * max M M' / min m m' + 4 * max M M' ^ 2 / min m m' ^ 2
  have S : Setup V (jet T hb Z W) (-1) b (5 * k ^ 2) := by
    refine ⟨good hb hbT hZ.1 hW.1, by change b < b + 1; linarith,
      by change b + 1 - -1 ≤ b + 2; linarith, fun t ht x hx => ?_⟩
    have ht' := Ioo_subset_Icc_self ht
    have hK : (t, x) ∈ Icc (-1 : ℝ) b ×ˢ Metric.closedBall c V.R := ⟨ht', by
      simpa [dist_eq_norm] using hx⟩
    rw [e_eq hb ht', F_eq hb hbT hZ hW ht', ip_self]
    exact sq_le_of_le (norm_nonneg _) (norm_N_sub_le (lt_min hm hm')
      ((min_le_left _ _).trans (hB _ hK).1) ((min_le_right _ _).trans (hB' _ hK).1)
      (fun μ => ((hB _ hK).2 μ).trans (le_max_left _ _))
      (fun μ => ((hB' _ hK).2 μ).trans (le_max_right _ _)))
  have hA : (-1 : ℝ) ∈ Icc (-1 : ℝ) b := left_mem_Icc.2 hb
  have := S.vanish hb fun x => by
    have hp := mem_slab hbT hA x
    have hd : ∀ μ, D T μ Z (-1, x) = D T μ W (-1, x) := fun μ => by
      refine Fin.cases ?_ (fun i => ?_) μ
      · rw [← dt_eq hp (diff hZ.1 hp), ← dt_eq hp (diff hW.1 hp), h1]
      · refine (hasDeriv_x hp (diff hZ.1 hp) i).unique ?_
        simpa only [h0] using hasDeriv_x hp (diff hW.1 hp) i
    rw [e_eq hb hA]; simp [h0, hd]
  change dl hb Z W (b, c) = 0 at this
  rwa [dl, ext'_eq hb _ (right_mem_Icc.2 hb), sub_eq_zero] at this

end Diff

/-- A smooth wave map with the Cauchy data of `Z` agrees with `Z` on their common interval. -/
theorem agree {Z₀ Z₁ : E3 → ℂ} {Z : Field} (hZ : HyperbolicWaveMap.IsWaveMap 0 Z)
    (hinit : ∀ x, Z (-1, x) = Z₀ x ∧ HyperbolicWaveMap.dt Z (-1, x) = Z₁ x) (T : ℝ) (W : Field)
    (hW : HyperbolicWaveMap.IsWaveMap T W)
    (hW0 : ∀ x, W (-1, x) = Z₀ x ∧ HyperbolicWaveMap.dt W (-1, x) = Z₁ x) (p : ℝ × E3)
    (h1 : -1 ≤ p.1) (h2 : p.1 < T) (h3 : p.1 < 0) : W p = Z p :=
  unique (restrict (min_le_left T 0) hW) (restrict (min_le_right T 0) hZ)
    (fun y => (hW0 y).1.trans (hinit y).1.symm) (fun y => (hW0 y).2.trans (hinit y).2.symm)
    h1 (lt_min h2 h3) p.2

/-- If `Z` has no smooth extension beyond `t = 0`, then no smooth wave map with the Cauchy
data of `Z` exists on `[-1, T) × ℝ³` for `T > 0`. -/
theorem no_wave_map_beyond {Z₀ Z₁ : E3 → ℂ} {Z : Field} (hZ : HyperbolicWaveMap.IsWaveMap 0 Z)
    (hinit : ∀ x, Z (-1, x) = Z₀ x ∧ HyperbolicWaveMap.dt Z (-1, x) = Z₁ x) {T : ℝ} (hT : 0 < T)
    (hno : ¬ ∃ W : Field, HyperbolicWaveMap.IsWaveMap T W ∧
      ∀ p : ℝ × E3, -1 ≤ p.1 → p.1 < 0 → W p = Z p) :
    ¬ ∃ W : Field, HyperbolicWaveMap.IsWaveMap T W ∧
      ∀ x, W (-1, x) = Z₀ x ∧ HyperbolicWaveMap.dt W (-1, x) = Z₁ x := by
  rintro ⟨W, hW, hW0⟩
  exact hno ⟨W, hW, fun p h1 h2 => agree hZ hinit T W hW hW0 p h1 (h2.trans hT) h2⟩

end WaveMapProof.WaveUniq

end
end

end
