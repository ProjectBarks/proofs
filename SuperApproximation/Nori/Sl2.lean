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

public import SuperApproximation.Nori.Nori
public import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
public import TauCeti.Algebra.Lie.Sl2.RangeKer

/-!
# Unipotent elements conjugate to their square powers

By the Jacobson–Morozov theorem every nonzero nilpotent element `x` lies in an `sl₂`
triple, and products of exponentials from the triple conjugate `x` to `t² x`. For large `p`
this gives, on every factor, an element `u` of order `p` conjugate to `u ^ t²`.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix Filter
open Shared (QMat QVec LieModel killing)
open Calculus.Ad (mat_ext)
open ProductTheory (MGrp)

noncomputable section

/-! ### The Lie algebra in the sense of Mathlib -/

/-- `𝔤 ⊗ K` as a Lie algebra. -/
def LA (𝔤 : LieModel) (K : Type) : Type := Vec 𝔤.D K

namespace LA
variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K]

instance : AddCommGroup (LA 𝔤 K) := inferInstanceAs (AddCommGroup (Vec 𝔤.D K))
instance : Module K (LA 𝔤 K) := inferInstanceAs (Module K (Vec 𝔤.D K))
instance : FiniteDimensional K (LA 𝔤 K) := inferInstanceAs (FiniteDimensional K (Vec 𝔤.D K))

/-- Forgetting the structure. -/
def val : LA 𝔤 K ≃ₗ[K] Vec 𝔤.D K := LinearEquiv.refl K _

@[ext] theorem ext {x y : LA 𝔤 K} (h : val x = val y) : x = y := h

instance : LieRing (LA 𝔤 K) where
  bracket x y := val.symm (ad 𝔤 K (val x) *ᵥ val y)
  add_lie x y z := ext (show ad 𝔤 K (val (x + y)) *ᵥ val z = ad 𝔤 K (val x) *ᵥ val z +
    ad 𝔤 K (val y) *ᵥ val z by rw [map_add, map_add, add_mulVec])
  lie_add x y z := ext (show ad 𝔤 K (val x) *ᵥ val (y + z) = ad 𝔤 K (val x) *ᵥ val y +
    ad 𝔤 K (val x) *ᵥ val (z) by rw [map_add, mulVec_add])
  lie_self x := ext (ad_self _)
  leibniz_lie x y z := ext (show ad 𝔤 K (val x) *ᵥ (ad 𝔤 K (val y) *ᵥ val z) =
    ad 𝔤 K (ad 𝔤 K (val x) *ᵥ val y) *ᵥ val z + ad 𝔤 K (val y) *ᵥ (ad 𝔤 K (val x) *ᵥ val z) by
      rw [jacobi, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel])

instance : LieAlgebra K (LA 𝔤 K) where
  lie_smul c x y := ext (show ad 𝔤 K (val x) *ᵥ val (c • y) = c • (ad 𝔤 K (val x) *ᵥ val y) by
    rw [map_smul, mulVec_smul])

theorem val_lie (x y : LA 𝔤 K) : val ⁅x, y⁆ = ad 𝔤 K (val x) *ᵥ val y := rfl

theorem toEnd_eq (x : LA 𝔤 K) : LieModule.toEnd K (LA 𝔤 K) (LA 𝔤 K) x = toE (ad 𝔤 K (val x)) :=
  rfl

instance : LieAlgebra.IsKilling K (LA 𝔤 K) := ⟨(LieSubmodule.eq_bot_iff _).2 fun x hx => ext <| by
  rw [map_zero]
  refine ext_trace fun z => ?_
  have := (LieIdeal.mem_killingCompl K (LA 𝔤 K) ⊤).1 hx (val.symm z) trivial
  rw [LieModule.traceForm_apply_apply, toEnd_eq, toEnd_eq, LinearEquiv.apply_symm_apply] at this
  rw [map_zero, Matrix.mul_zero, trace_zero, ← Matrix.trace_toLin'_eq, ← this]
  exact congrArg (LinearMap.trace K (Vec 𝔤.D K)) (map_mul toE _ _)⟩

theorem nil_iff (x : LA 𝔤 K) : IsNilpotent (LieModule.toEnd K (LA 𝔤 K) (LA 𝔤 K) x) ↔ Nil (val x) := by
  rw [toEnd_eq]
  refine ⟨fun h => pow_D ?_, nil_toE⟩
  obtain ⟨n, hn⟩ := h
  exact ⟨n, (Matrix.toLinAlgEquiv' (R := K) (n := Fin 𝔤.D)).injective (by
    rw [map_pow, map_zero]; exact hn)⟩

end LA

variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K]

/-- The Jacobson–Morozov theorem on a factor. -/
theorem exists_triple {e : Mat 𝔤.D K} (he : Idem e) {x : Vec 𝔤.D K} (hx : Nil x) (hx0 : x ≠ 0)
    (hxe : e *ᵥ x = x) : ∃ h f : Vec 𝔤.D K, ad 𝔤 K x *ᵥ f = h ∧ ad 𝔤 K h *ᵥ x = (2 : K) • x ∧
      ad 𝔤 K h *ᵥ f = -((2 : K) • f) ∧ Nil f ∧ e *ᵥ f = f := by
  obtain ⟨h, f, t⟩ := TauCeti.exists_isSl2Triple_of_isNilpotent_ad (K := K)
    (e := (LA.val.symm x : LA 𝔤 K)) ((LA.nil_iff _).2 hx) hx0
  have h1 : ad 𝔤 K x *ᵥ LA.val f = LA.val h := t.lie_e_f
  have h2 : ad 𝔤 K (LA.val h) *ᵥ x = (2 : K) • x := t.lie_h_e_smul K
  have h3 : ad 𝔤 K (LA.val h) *ᵥ LA.val f = -((2 : K) • LA.val f) := t.lie_lie_smul_f K
  have h4 : Nil (LA.val f) := (LA.nil_iff f).1 (t.isNilpotent_toEnd_f (K := K) (M := LA 𝔤 K))
  have h5 : e *ᵥ LA.val h = LA.val h := by
    rw [← h1, mulVec_mulVec, ZK_mul_ad he.mem, hxe]
  refine ⟨LA.val h, e *ᵥ LA.val f, ?_, h2, ?_, (h4.cut he).1, he.fix _⟩
  · rw [← ZK_mulVec_br he.mem, h1, h5]
  · rw [← ZK_mulVec_br he.mem, h3, mulVec_neg, mulVec_smul]

/-! ### The Weyl element -/

theorem ex_mulVec_three {D : ℕ} {x : Mat D K} (hx : x ^ D = 0) {v : Vec D K}
    (h : x *ᵥ (x *ᵥ (x *ᵥ v)) = 0) : ex x *ᵥ v = v + x *ᵥ v + (1 / 2 : K) • (x *ᵥ (x *ᵥ v)) := by
  have h3 : (x ^ 3) *ᵥ v = 0 := by
    rwa [pow_succ, pow_succ, pow_one, ← mulVec_mulVec, ← mulVec_mulVec]
  have hD : toE x ^ (D + 3) = 0 := by
    rw [← map_pow, pow_eq_zero_of_le (Nat.le_add_right D 3) hx, map_zero]
  rw [ex_toE hx, exp_end hD, LinearMap.sum_apply, ← sum_range_add_sum_Ico _ (Nat.le_add_left 3 D),
    sum_eq_zero (s := Ico 3 (D + 3)), add_zero]
  · simp [sum_range_succ, pow_two, mulVec_mulVec]
  · intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Ico.1 hi).1
    rw [LinearMap.smul_apply, ← map_pow, toE_apply, pow_add, ← mulVec_mulVec, h3, mulVec_zero,
      smul_zero]

section Triple
variable {x h f : Vec 𝔤.D K}

/-- Coordinates in the span of a triple. -/
def tri (x h f : Vec 𝔤.D K) (a b c : K) : Vec 𝔤.D K := a • x + b • h + c • f

variable (hx : Nil x) (hf : Nil f) (hxf : ad 𝔤 K x *ᵥ f = h)
  (hhx : ad 𝔤 K h *ᵥ x = (2 : K) • x) (hhf : ad 𝔤 K h *ᵥ f = -((2 : K) • f))

include hxf in
theorem ad_x_tri (hhx : ad 𝔤 K h *ᵥ x = (2 : K) • x) (a b c : K) :
    ad 𝔤 K x *ᵥ tri x h f a b c = tri x h f (-2 * b) c 0 := by
  simp only [tri, mulVec_add, mulVec_smul, ad_self, hxf, ad_skew x h, hhx]
  module

include hxf in
theorem ad_f_tri (hhf : ad 𝔤 K h *ᵥ f = -((2 : K) • f)) (a b c : K) :
    ad 𝔤 K f *ᵥ tri x h f a b c = tri x h f 0 (-a) (2 * b) := by
  simp only [tri, mulVec_add, mulVec_smul, ad_self, ad_skew f x, hxf, ad_skew f h, hhf]
  module

theorem tri_add (a b c a' b' c' : K) :
    tri x h f a b c + tri x h f a' b' c' = tri x h f (a + a') (b + b') (c + c') := by
  simp only [tri]; module

theorem tri_smul (t a b c : K) : t • tri x h f a b c = tri x h f (t * a) (t * b) (t * c) := by
  simp only [tri]; module

theorem tri_zero : tri x h f 0 0 0 = 0 := by simp [tri]

include hx hxf hhx in
theorem E_x_tri (t a b c : K) :
    E (t • x) *ᵥ tri x h f a b c = tri x h f (a - 2 * t * b - t ^ 2 * c) (b + t * c) c := by
  have key : ∀ a b c, ad 𝔤 K (t • x) *ᵥ tri x h f a b c = tri x h f (t * (-2 * b)) (t * c) (t * 0) :=
    fun a b c => by rw [map_smul, smul_mulVec, ad_x_tri hxf hhx, tri_smul]
  rw [E, ex_mulVec_three (hx.smul t)]
  · simp only [key, tri_smul, tri_add]
    congr 1 <;> ring
  · simp only [key]; rw [← tri_zero (x := x) (h := h) (f := f)]; congr 1 <;> ring

include hf hxf hhf in
theorem E_f_tri (s a b c : K) :
    E (s • f) *ᵥ tri x h f a b c = tri x h f a (b - s * a) (c + 2 * s * b - s ^ 2 * a) := by
  have key : ∀ a b c, ad 𝔤 K (s • f) *ᵥ tri x h f a b c = tri x h f (s * 0) (s * -a) (s * (2 * b)) :=
    fun a b c => by rw [map_smul, smul_mulVec, ad_f_tri hxf hhf, tri_smul]
  rw [E, ex_mulVec_three (hf.smul s)]
  · simp only [key, tri_smul, tri_add]
    congr 1 <;> ring
  · simp only [key]; rw [← tri_zero (x := x) (h := h) (f := f)]; congr 1 <;> ring

/-- The Weyl element at scale `t`. -/
def weyl (x f : Vec 𝔤.D K) (t : K) : Mat 𝔤.D K := E (t • x) * E ((-t⁻¹) • f) * E (t • x)

theorem tri_x : tri x h f 1 0 0 = x := by simp [tri]
theorem tri_f (c : K) : tri x h f 0 0 c = c • f := by simp [tri]
theorem tri_x' (a : K) : tri x h f a 0 0 = a • x := by simp [tri]

include hx hf hxf hhx hhf in
theorem weyl_x {t : K} (ht : t ≠ 0) : weyl x f t *ᵥ x = (-(t ^ 2)⁻¹) • f := by
  conv_lhs => arg 2; rw [← tri_x (h := h) (f := f) (x := x)]
  rw [weyl, ← mulVec_mulVec, ← mulVec_mulVec, E_x_tri hx hxf hhx, E_f_tri hf hxf hhf,
    E_x_tri hx hxf hhx, ← tri_f (x := x) (h := h)]
  congr 1 <;> field_simp <;> ring

include hx hf hxf hhx hhf in
theorem weyl_f {t : K} (ht : t ≠ 0) : weyl x f t *ᵥ f = (-(t ^ 2)) • x := by
  conv_lhs => arg 2; rw [← one_smul K f, ← tri_f (x := x) (h := h)]
  rw [weyl, ← mulVec_mulVec, ← mulVec_mulVec, E_x_tri hx hxf hhx, E_f_tri hf hxf hhf,
    E_x_tri hx hxf hhx, ← tri_x' (h := h) (f := f)]
  congr 1 <;> field_simp <;> ring

end Triple

/-- On every nonzero factor containing a nonzero nilpotent element, that element is
conjugate to its square multiples inside every group containing the unipotent elements. -/
theorem exists_scale {e : Mat 𝔤.D K} (he : Idem e) {G : Set (Mat 𝔤.D K)} (hG : MGrp G)
    (hfull : ∀ y, Nil y → e *ᵥ y = y → E y ∈ G) {x : Vec 𝔤.D K} (hx : Nil x) (hx0 : x ≠ 0)
    (hxe : e *ᵥ x = x) {t : K} (ht : t ≠ 0) : ∃ g ∈ G, g * E x = E (t ^ 2 • x) * g := by
  obtain ⟨h, f, hxf, hhx, hhf, hf, hfe⟩ := exists_triple he hx hx0 hxe
  have hw : ∀ s : K, weyl x f s ∈ G ∧ Aut (weyl x f s) := fun s => by
    have h1 := hfull _ (hx.smul s) (by rw [mulVec_smul, hxe])
    have h2 := hfull _ (hf.smul (-s⁻¹)) (by rw [mulVec_smul, hfe])
    exact ⟨hG.mul _ (hG.mul _ h1 _ h2) _ h1,
      (((hx.smul s).aut.mul (hf.smul _).aut).mul (hx.smul s).aut)⟩
  refine ⟨weyl x f t * weyl x f 1, hG.mul _ (hw t).1 _ (hw 1).1, ?_⟩
  have hA := ((hw t).2.mul (hw 1).2).toIsHom
  obtain ⟨g', h1, -, -⟩ := ((hw t).2.mul (hw 1).2).exists_inv
  have := (hx.conj hA h1).2
  rw [← mulVec_mulVec, weyl_x hx hf hxf hhx hhf one_ne_zero,
    mulVec_smul, weyl_f hx hf hxf hhx hhf ht, smul_smul] at this
  simp only [one_pow, inv_one, neg_mul_neg, one_mul] at this
  rw [this, mul_assoc _ g', mul_eq_one_comm.1 h1, mul_one]

/-! ### Modulo `p` -/

/-- `u` is an element of order `p` of `G` conjugate in `G` to its square powers. -/
def RichM {D p : ℕ} (G : Set (Mat D (ZMod p))) (u : Mat D (ZMod p)) : Prop :=
  u ∈ unipM G ∧ u ≠ 1 ∧ ∀ t : ZMod p, t ≠ 0 → ∃ g ∈ G, g * u = u ^ (t ^ 2).val * g

namespace UP
variable {W : UP} {𝔤 : LieModel}

theorem ev_rich {e : ∀ n, Mat 𝔤.D (W.F n)} {G : ∀ n, Set (Mat 𝔤.D (W.F n))}
    (h : W.Ev fun n => PairM 𝔤 (e n) (G n) (G n)) (hne : W.m _ e ≠ 0)
    (hC : Crit (W.m _ e) (W.SM G)) : W.Ev fun n => ∃ u, RichM (G n) u := by
  obtain ⟨he, hGG, hG, -, hn, hsp⟩ := pair_up h
  have hS := core_up he (h.mono fun _ h => h.grpG) hG hG hn hsp hC
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ logs G, x ≠ 0 := by
    by_contra hc; push Not at hc
    exact hne (he.eq_zero fun x => (Submodule.span_le.2 (fun y hy => hc y hy) :
      _ ≤ (⊥ : Submodule W.K _)) (hS x))
  obtain ⟨hxn, hE, hxe⟩ := logs_spec he hG hx
  have hfull : ∀ y, Nil y → W.m _ e *ᵥ y = y → E y ∈ W.SM G := fun y hy hye =>
    SM_mono (full_pair h hC) (mem_unip.2 ⟨by rw [SM_autE]; exact hy.mem_autE he hye,
      ex_sub_pow hy⟩)
  obtain ⟨a, ha⟩ := m_surj (E x)
  have hau : W.m _ a ∈ W.SM fun n => unipM (G n) := mem_unip.2 ⟨ha ▸ hE, ha ▸ ex_sub_pow hxn⟩
  have ha1 : W.m _ a ≠ 1 := fun h1 => hx0 (by
    rw [← hxn.lg, ← ha, h1, ← E_zero, Nil.lg (by rw [Nil, map_zero]; exact pow_D IsNilpotent.zero)])
  rw [Ne, m_one, ← Ultrafilter.eventually_not] at ha1
  have hall : W.Ev fun n => ∀ t : W.F n, t ≠ 0 → ∃ g ∈ G n, g * a n = a n ^ (t ^ 2).val * g :=
    ev_all fun t => ev_imp.1 fun ht => by
    obtain ⟨g, hg, hga⟩ := exists_scale he hGG hfull hxn hx0 hxe (t := W.π t)
      fun h0 => ht.and (zero_iff.1 h0) |>.exists.elim fun _ h => h.1 h.2
    obtain ⟨g, hg, rfl⟩ := hg
    have hpow := ev_ex_pow (a := a) (ha ▸ ex_sub_pow hxn)
    have : W.Ev fun n => g n * a n = ex ((t n ^ 2) • lg (a n)) * g n := by
      rw [← m_eq, m_mul, m_mul, m_ex, m_smul, m_lg, ha, E, lg_ex hxn, ← map_smul,
        show W.π (fun n => t n ^ 2) = W.π t ^ 2 from map_pow _ _ _]
      exact hga
    filter_upwards [hg, hpow, this] with n hg hpow this
    exact ⟨g n, hg, by rw [← hpow, ZMod.natCast_zmod_val, this]⟩
  filter_upwards [mem_SM.1 hau, ha1, hall] with n h1 h2 h3 using ⟨a n, h1, h2, h3⟩

end UP

open UP in
theorem large_rich (𝔤 : LieModel) : Large fun p => ∀ [Fact p.Prime],
    ∀ (e : Mat 𝔤.D (ZMod p)) G, PairM 𝔤 e G G → e ≠ 0 → CritM 𝔤 e G → ∃ u, RichM G u :=
  large_of_up fun W => by
  have h1 : W.Ev fun n => ∀ e G, PairM 𝔤 e G G → e ≠ 0 → CritM 𝔤 e G → ∃ u, RichM G u :=
    ev_all fun e => ev_all fun G => ev_imp.1 fun h => ev_imp.1 fun hne =>
      ev_imp.1 fun hC => ev_rich h (m_ne_zero.2 hne) (crit_iff.2 hC)
  exact h1.mono fun _ h {_} => h

end

end StrongApprox
