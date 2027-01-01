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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Planes.Gen
public import TernaryKernel.Quaternion.Local.Structure
public import TernaryKernel.Quaternion.Algebra.Split

/-!
# A Witt basis for `SU₃` over a field where `F[√-δ]` is a field

For `(a, b)` with `b₁ N(a) + b₂ N(b) = -1` put `p = (1, a, b)`, `q = (1, -a, -b)/2` and
`r = (0, -b₂ b̄, b₁ ā)`. Then `h(p, q) = 1`, `h(r, r) = c = -b₁b₂`, and the stabilizer of `r`
is a copy of `SL₂(F)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LSm

open CoreLib (M3 QA SUq cjQ)
open OrbitLib (Form cjQ_cjQ det_of_conj eq_of_mul_eq mat_inj)
open PlaneLib (act act_mul act_one cj_sc exists_bin fm fm_b₁ fm_b₂ fm_τ hf hf_mulVec iq mul_cj mul_iq nP nP_eq nq nq_mul nq_ne_zero nq_zero ofSU sc sc_add sc_eq_zero sc_inv_mul sc_mul sc_nat sc_neg sc_one sc_zero vec3)
open scoped Matrix

noncomputable section

/-! ### Generic change of basis -/

section Gen

variable {R : Type} [CommRing R]

/-- Columns `p`, `q`, `r`. -/
def wM (hv c₁ c₂ a b a' b' : R) : M3 R :=
  !![1, hv, 0; a, -(hv * a), -(c₂ * b'); b, -(hv * b), c₁ * a']

/-- The inverse of `wM`. -/
def wK (hv c₁ c₂ a b a' b' : R) : M3 R :=
  !![hv, -(hv * (c₁ * a')), -(hv * (c₂ * b')); 1, c₁ * a', c₂ * b'; 0, b, -a]

variable {hv c₁ c₂ a b a' b' : R}

theorem wK_mul_wM (hh : 2 * hv = 1) (hn : c₁ * (a * a') + c₂ * (b * b') = -1) :
    wK hv c₁ c₂ a b a' b' * wM hv c₁ c₂ a b a' b' = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [wK, wM, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination hh - hv * hn
  · linear_combination (hv * hv) * hn
  · ring1
  · linear_combination hn
  · linear_combination hh - hv * hn
  · ring1
  · ring1
  · ring1
  · linear_combination -hn

theorem wM_mulVec (x y z : R) : wM hv c₁ c₂ a b a' b' *ᵥ ![x, y, z] =
    ![x + hv * y, (x - hv * y) * a - z * (c₂ * b'), (x - hv * y) * b + z * (c₁ * a')] := by
  refine funext fun i => ?_
  fin_cases i <;> simp [wM, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end Gen

/-- Coordinates in the Witt basis. -/
@[ext] structure V3 (R : Type) where
  x : R
  y : R
  z : R

namespace V3

variable {R : Type} [CommRing R]

def toF (v : V3 R) : Fin 3 → R := ![v.x, v.y, v.z]
def ofF (v : Fin 3 → R) : V3 R := ⟨v 0, v 1, v 2⟩

@[simp] theorem ofF_toF (v : V3 R) : ofF v.toF = v := rfl
@[simp] theorem toF_ofF (v : Fin 3 → R) : (ofF v).toF = v := (vec3 v).symm

/-- Scaling. -/
def sm (t : R) (v : V3 R) : V3 R := ⟨t * v.x, t * v.y, t * v.z⟩
/-- Sum. -/
def ad (v w : V3 R) : V3 R := ⟨v.x + w.x, v.y + w.y, v.z + w.z⟩

theorem toF_sm (t : R) (v : V3 R) : (sm t v).toF = t • v.toF := by
  refine funext fun i => ?_; fin_cases i <;> rfl
theorem toF_ad (v w : V3 R) : (ad v w).toF = v.toF + w.toF := by
  refine funext fun i => ?_; fin_cases i <;> rfl

/-- The Eichler transformation fixing `p`. -/
def upF (τ : R →+* R) (c s l : R) (v : V3 R) : V3 R :=
  ⟨v.x + l * v.y - c * (τ s * v.z), v.y, v.z + s * v.y⟩

/-- The Eichler transformation fixing `q`. -/
def dnF (τ : R →+* R) (c s l : R) (v : V3 R) : V3 R :=
  ⟨v.x, v.y + l * v.x - c * (τ s * v.z), v.z + s * v.x⟩

def dgF (t u : R) (v : V3 R) : V3 R := ⟨t * v.x, u * v.y, v.z⟩

end V3

open V3

variable {F : Type} [Field F] [CharZero F] {δ b₁ b₂ : ℕ}

/-! ### Scalars -/

/-- `√-δ`. -/
def th : QA F δ := ⟨0, 1⟩

/-- `1/√-δ`. -/
def thi : QA F δ := ⟨0, -(δ : F)⁻¹⟩

/-- `1/2`. -/
def hv : QA F δ := sc (1 / 2)

@[simp] theorem cj_th : cjQ (th : QA F δ) = -th := by ext <;> simp [th]
@[simp] theorem cj_thi : cjQ (thi : QA F δ) = -thi := by ext <;> simp [thi]
@[simp] theorem cj_hv : cjQ (hv : QA F δ) = hv := cj_sc _

theorem sc_two : (sc 2 : QA F δ) = 2 := by
  ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

theorem two_hv : 2 * (hv : QA F δ) = 1 := by
  rw [hv, ← sc_two, ← sc_mul, ← sc_one]; norm_num

theorem th_mul_thi (hδ : (δ : F) ≠ 0) : (th : QA F δ) * thi = 1 := by
  ext <;> simp [th, thi, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, hδ]

theorem th_ne : (th : QA F δ) ≠ 0 := fun h => one_ne_zero (congrArg QuadraticAlgebra.im h)

theorem add_cj (x : QA F δ) : x + cjQ x = sc (2 * x.re) := by ext <;> simp <;> ring

variable (F b₁ b₂) in
/-- `h(r, r)`. -/
def cf : F := -((b₁ : F) * b₂)

variable (F δ b₁ b₂) in
/-- `h(r, r)` in `F[√-δ]`. -/
def cc : QA F δ := sc (cf F b₁ b₂)

@[simp] theorem cj_cc : cjQ (cc F δ b₁ b₂) = cc F δ b₁ b₂ := cj_sc _

variable (b₁ b₂) in
/-- The form in Witt coordinates. -/
def hw (v w : V3 (QA F δ)) : QA F δ :=
  v.x * cjQ w.y + v.y * cjQ w.x + cc F δ b₁ b₂ * (v.z * cjQ w.z)

variable (b₁ b₂) in
/-- `(s, l)` is admissible. -/
abbrev Adm (s l : QA F δ) : Prop := l + cjQ l + cc F δ b₁ b₂ * (s * cjQ s) = 0

theorem hw_swap (v w : V3 (QA F δ)) : hw b₁ b₂ w v = cjQ (hw b₁ b₂ v w) := by
  simp only [hw, map_add, map_mul, cjQ_cjQ, cj_cc]; ring

theorem hw_sm_left (t : QA F δ) (v w : V3 (QA F δ)) : hw b₁ b₂ (sm t v) w = t * hw b₁ b₂ v w := by
  simp only [hw, sm]; ring

theorem hw_sm_right (t : QA F δ) (v w : V3 (QA F δ)) :
    hw b₁ b₂ v (sm t w) = cjQ t * hw b₁ b₂ v w := by
  simp only [hw, sm, map_mul]; ring

theorem hw_upF {s l : QA F δ} (h : Adm b₁ b₂ s l) (v w : V3 (QA F δ)) :
    hw b₁ b₂ (upF cjQ (cc F δ b₁ b₂) s l v) (upF cjQ (cc F δ b₁ b₂) s l w) = hw b₁ b₂ v w := by
  simp only [hw, upF, map_add, map_sub, map_mul, cjQ_cjQ, cj_cc]
  linear_combination (v.y * cjQ w.y) * h

theorem hw_dnF {s l : QA F δ} (h : Adm b₁ b₂ s l) (v w : V3 (QA F δ)) :
    hw b₁ b₂ (dnF cjQ (cc F δ b₁ b₂) s l v) (dnF cjQ (cc F δ b₁ b₂) s l w) = hw b₁ b₂ v w := by
  simp only [hw, dnF, map_add, map_sub, map_mul, cjQ_cjQ, cj_cc]
  linear_combination (v.x * cjQ w.x) * h

theorem adm_zero {l : QA F δ} (h : cjQ l = -l) : Adm b₁ b₂ 0 l := by
  simp [Adm, h]

theorem adm_of {s l : QA F δ} (h : 2 * l.re + cf F b₁ b₂ * nq s = 0) : Adm b₁ b₂ s l := by
  rw [Adm, add_cj, mul_cj, cc, ← sc_mul, ← sc_add, h, sc_zero]

/-! ### The frame -/

variable (F δ b₁ b₂) in
/-- A Witt frame. -/
structure Wf where
  a : QA F δ
  b : QA F δ
  hn : nP b₁ b₂ a b = -1
  inert : ¬ ∃ r : F, r * r = -(δ : F)
  hδ : (δ : F) ≠ 0
  h₁ : (b₁ : F) ≠ 0
  h₂ : (b₂ : F) ≠ 0

theorem nonempty_wf [Full.Local.LField F] (hi : ¬ ∃ r : F, r * r = -(δ : F))
    (hδ : (δ : F) ≠ 0) (h₁ : (b₁ : F) ≠ 0) (h₂ : (b₂ : F) ≠ 0) : Nonempty (Wf F δ b₁ b₂) := by
  obtain ⟨a, b, h⟩ := exists_bin (δ := δ) hδ h₁ h₂ (-1)
  exact ⟨⟨a, b, h, hi, hδ, h₁, h₂⟩⟩

namespace Wf

variable (W : Wf F δ b₁ b₂)

include W in
theorem cf_ne : cf F b₁ b₂ ≠ 0 := neg_ne_zero.2 (mul_ne_zero W.h₁ W.h₂)

include W in
theorem nq_ne {x : QA F δ} (hx : x ≠ 0) : nq x ≠ 0 := nq_ne_zero W.inert hx

include W in
theorem exists_inv {x : QA F δ} (hx : x ≠ 0) : ∃ y, x * y = 1 := ⟨iq x, mul_iq (W.nq_ne hx)⟩

include W in
theorem eq_zero_of_mul {x y : QA F δ} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_contra hc
  push Not at hc
  exact mul_ne_zero (W.nq_ne hc.1) (W.nq_ne hc.2) (by rw [← nq_mul, h, nq_zero])

include W in
theorem cc_cancel {x : QA F δ} (h : cc F δ b₁ b₂ * (x * cjQ x) = 0) : x = 0 := by
  rw [mul_cj, cc, ← sc_mul, sc_eq_zero] at h
  by_contra hx
  exact W.nq_ne hx ((mul_eq_zero.1 h).resolve_left W.cf_ne)

theorem hn' : (b₁ : QA F δ) * (W.a * cjQ W.a) + b₂ * (W.b * cjQ W.b) = -1 := by
  have := congrArg (sc (δ := δ)) W.hn
  rwa [← nP_eq, sc_neg, sc_one] at this

theorem hn0 : nP b₁ b₂ W.a W.b ≠ 0 := by rw [W.hn]; exact neg_ne_zero.2 one_ne_zero

def M : M3 (QA F δ) := wM hv b₁ b₂ W.a W.b (cjQ W.a) (cjQ W.b)
def K : M3 (QA F δ) := wK hv b₁ b₂ W.a W.b (cjQ W.a) (cjQ W.b)

theorem K_M : W.K * W.M = 1 := wK_mul_wM two_hv W.hn'
theorem M_K : W.M * W.K = 1 := mul_eq_one_comm.1 W.K_M

theorem isUnit_M : IsUnit W.M.det := Matrix.isUnit_det_of_left_inverse W.K_M

/-- The vector with Witt coordinates `v`. -/
def co (v : V3 (QA F δ)) : Fin 3 → QA F δ := W.M *ᵥ v.toF

/-- Witt coordinates. -/
def dec (u : Fin 3 → QA F δ) : V3 (QA F δ) := ofF (W.K *ᵥ u)

@[simp] theorem dec_co (v : V3 (QA F δ)) : W.dec (W.co v) = v := by
  rw [dec, co, Matrix.mulVec_mulVec, K_M, Matrix.one_mulVec, ofF_toF]

@[simp] theorem co_dec (u : Fin 3 → QA F δ) : W.co (W.dec u) = u := by
  rw [dec, co, toF_ofF, Matrix.mulVec_mulVec, M_K, Matrix.one_mulVec]

theorem co_inj {v w : V3 (QA F δ)} (h : W.co v = W.co w) : v = w := by
  rw [← W.dec_co v, h, dec_co]

theorem co_eq (v : V3 (QA F δ)) : W.co v = ![v.x + hv * v.y,
    (v.x - hv * v.y) * W.a - v.z * ((b₂ : QA F δ) * cjQ W.b),
    (v.x - hv * v.y) * W.b + v.z * ((b₁ : QA F δ) * cjQ W.a)] := wM_mulVec _ _ _

theorem hf_co (v w : V3 (QA F δ)) : hf b₁ b₂ (W.co v) (W.co w) = hw b₁ b₂ v w := by
  have hn := W.hn'
  have hh := two_hv (F := F) (δ := δ)
  have hc : cc F δ b₁ b₂ = -((b₁ : QA F δ) * b₂) := by rw [cc, cf, sc_neg, sc_mul, sc_nat, sc_nat]
  rw [co_eq, co_eq]
  simp only [hf, OrbitLib.Form.h, fm_τ, fm_b₁, fm_b₂, hw, hc, map_add, map_sub, map_mul, map_natCast,
    cjQ_cjQ, cj_hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((v.x - hv * v.y) * (cjQ w.x - hv * cjQ w.y) +
      (b₁ * b₂ : QA F δ) * (v.z * cjQ w.z)) * hn + (v.x * cjQ w.y + v.y * cjQ w.x) * hh

/-! ### The action -/

/-- The action in Witt coordinates. -/
def ap (g : SUq F δ b₁ b₂) (v : V3 (QA F δ)) : V3 (QA F δ) := W.dec (act g (W.co v))

theorem co_ap (g : SUq F δ b₁ b₂) (v : V3 (QA F δ)) : W.co (W.ap g v) = act g (W.co v) :=
  W.co_dec _

theorem ap_mul (g k : SUq F δ b₁ b₂) (v : V3 (QA F δ)) : W.ap (g * k) v = W.ap g (W.ap k v) := by
  rw [ap, ap, co_ap, act_mul]

@[simp] theorem ap_one (v : V3 (QA F δ)) : W.ap 1 v = v := by rw [ap, act_one, dec_co]

@[simp] theorem ap_inv_ap (g : SUq F δ b₁ b₂) (v : V3 (QA F δ)) : W.ap g⁻¹ (W.ap g v) = v := by
  rw [← ap_mul, inv_mul_cancel, ap_one]

@[simp] theorem ap_ap_inv (g : SUq F δ b₁ b₂) (v : V3 (QA F δ)) : W.ap g (W.ap g⁻¹ v) = v := by
  rw [← ap_mul, mul_inv_cancel, ap_one]

theorem ap_inv_eq {g : SUq F δ b₁ b₂} {v w : V3 (QA F δ)} (h : W.ap g v = w) : W.ap g⁻¹ w = v := by
  rw [← h, ap_inv_ap]

theorem hw_ap (g : SUq F δ b₁ b₂) (v w : V3 (QA F δ)) :
    hw b₁ b₂ (W.ap g v) (W.ap g w) = hw b₁ b₂ v w := by
  rw [← hf_co W, ← hf_co W, co_ap, co_ap]; exact hf_mulVec g _ _

theorem ap_sm (g : SUq F δ b₁ b₂) (t : QA F δ) (v : V3 (QA F δ)) :
    W.ap g (sm t v) = sm t (W.ap g v) := by
  have e : ∀ v, W.co (sm t v) = t • W.co v := fun v => by rw [co, co, toF_sm, Matrix.mulVec_smul]
  apply W.co_inj
  rw [e, co_ap, co_ap, e, act, act, Matrix.mulVec_smul]

theorem ap_ad (g : SUq F δ b₁ b₂) (v w : V3 (QA F δ)) :
    W.ap g (ad v w) = ad (W.ap g v) (W.ap g w) := by
  have e : ∀ v w, W.co (ad v w) = W.co v + W.co w := fun v w => by
    rw [co, co, co, toF_ad, Matrix.mulVec_add]
  apply W.co_inj
  rw [e, co_ap, co_ap, co_ap, e, act, act, act, Matrix.mulVec_add]

theorem decomp (v : V3 (QA F δ)) :
    v = ad (ad (sm v.x ⟨1, 0, 0⟩) (sm v.y ⟨0, 1, 0⟩)) (sm v.z ⟨0, 0, 1⟩) := by
  ext <;> simp [ad, sm]

theorem ap_decomp (g : SUq F δ b₁ b₂) (v : V3 (QA F δ)) :
    W.ap g v = ad (ad (sm v.x (W.ap g ⟨1, 0, 0⟩)) (sm v.y (W.ap g ⟨0, 1, 0⟩)))
      (sm v.z (W.ap g ⟨0, 0, 1⟩)) := by
  conv_lhs => rw [decomp v]
  rw [ap_ad, ap_ad, ap_sm, ap_sm, ap_sm]

theorem ext_ap {g k : SUq F δ b₁ b₂} (h : ∀ v, W.ap g v = W.ap k v) : g = k := by
  apply mat_inj
  apply eq_of_mul_eq W.isUnit_M
  refine Matrix.ext fun i j => ?_
  have := congrArg W.co (h (ofF (Pi.single j 1)))
  rw [co_ap, co_ap, co, toF_ofF, Matrix.mulVec_single_one] at this
  exact congrFun this i

/-! ### Building elements -/

/-- The element acting by `C` in Witt coordinates. -/
def elt (C : M3 (QA F δ)) (f : V3 (QA F δ) → V3 (QA F δ)) (hf' : ∀ v, C *ᵥ v.toF = (f v).toF)
    (hd : C.det = 1) (hi : ∀ v w, hw b₁ b₂ (f v) (f w) = hw b₁ b₂ v w) : SUq F δ b₁ b₂ :=
  ofSU (W.M * C * W.K) ⟨by
    rw [det_of_conj W.isUnit_M (Y := C) (by rw [mul_assoc, K_M, mul_one]), hd], by
    have key : ∀ u u', hf b₁ b₂ ((W.M * C * W.K) *ᵥ u) ((W.M * C * W.K) *ᵥ u') = hf b₁ b₂ u u' := by
      intro u u'
      have e : ∀ u, (W.M * C * W.K) *ᵥ u = W.co (f (W.dec u)) := fun u => by
        rw [co, ← hf', dec, toF_ofF, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [e, e, hf_co, hi, ← hf_co W, co_dec, co_dec]
    refine OrbitLib.Form.iso_of_entry fun i j => ?_
    have e : ∀ i, (fun k => (W.M * C * W.K) k i) = (W.M * C * W.K) *ᵥ Pi.single i 1 := fun i => by
      rw [Matrix.mulVec_single_one]; rfl
    change hf b₁ b₂ _ _ = _
    rw [e, e, key]
    have := (show (fm F δ b₁ b₂).Iso 1 by simp [OrbitLib.Form.Iso]).entry i j
    rw [← this]
    have e1 : ∀ i : Fin 3, (fun k => (1 : M3 (QA F δ)) k i) = Pi.single i 1 := fun i => by
      funext k; simp [Matrix.one_apply, Pi.single_apply]
    rw [e1, e1]; rfl⟩

theorem ap_elt (C : M3 (QA F δ)) (f : V3 (QA F δ) → V3 (QA F δ)) (hf' hd hi) (v : V3 (QA F δ)) :
    W.ap (W.elt C f hf' hd hi) v = f v := by
  apply W.co_inj
  rw [co_ap]
  change (W.M * C * W.K) *ᵥ (W.M *ᵥ v.toF) = W.M *ᵥ (f v).toF
  rw [← hf', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, K_M, mul_one]

theorem exists_up {s l : QA F δ} (h : Adm b₁ b₂ s l) :
    ∃ g, ∀ v, W.ap g v = upF cjQ (cc F δ b₁ b₂) s l v :=
  ⟨_, W.ap_elt !![1, l, -(cc F δ b₁ b₂ * cjQ s); 0, 1, 0; 0, s, 1] _
    (fun v => funext fun i => by
      fin_cases i <;> simp [upF, toF, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring)
    (by simp [Matrix.det_fin_three]) (hw_upF h)⟩

theorem exists_dn {s l : QA F δ} (h : Adm b₁ b₂ s l) :
    ∃ g, ∀ v, W.ap g v = dnF cjQ (cc F δ b₁ b₂) s l v :=
  ⟨_, W.ap_elt !![1, 0, 0; l, 1, -(cc F δ b₁ b₂ * cjQ s); s, 0, 1] _
    (fun v => funext fun i => by
      fin_cases i <;> simp [dnF, toF, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring)
    (by simp [Matrix.det_fin_three]) (hw_dnF h)⟩

theorem exists_dg {t : F} (ht : t ≠ 0) :
    ∃ g, ∀ v, W.ap g v = dgF (sc t) (sc t⁻¹) v := by
  have h := sc_inv_mul (δ := δ) ht
  refine ⟨_, W.ap_elt !![sc t, 0, 0; 0, sc t⁻¹, 0; 0, 0, 1] (dgF (sc t) (sc t⁻¹))
    (fun v => funext fun i => by
      fin_cases i <;> simp [dgF, toF, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three]; linear_combination h) fun v w => ?_⟩
  simp only [hw, dgF, map_mul, cj_sc]
  linear_combination (v.x * cjQ w.y + v.y * cjQ w.x) * h

end Wf

end

end LSm
