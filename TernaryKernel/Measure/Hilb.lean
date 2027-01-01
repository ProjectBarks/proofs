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

public import TernaryKernel.Measure.Amb
public import TernaryKernel.Measure.Gap

/-! # Smooth sections as an inner product space -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Sh

open ShellLib.Dc TernaryKernel MeasureTheory Finset Filter Topology ShellLib.Sh.Lat
open scoped RealInnerProductSpace

noncomputable section

theorem Lat.eq_zero_of_sip {G Γ Q : Type} [Amb G] [Group Γ] {Λ : Lat G Γ} [Fintype Q]
    {F : Fib Γ Q} (f : Λ.sec F) (h : sip f f = 0) : f = 0 := by
  ext x q
  obtain ⟨γ, hγ⟩ := Λ.cov x
  have hc : 0 < Λ.chi (Λ.ι γ * x) := div_pos (tent_pos (lt_of_le_of_lt hγ (by linarith))) (Λ.per_pos _)
  have h0 : dot (f.1 x) (f.1 x) = 0 := by
    by_contra hne
    have := (Λ.cc_chi.mul_right (cont_prod f f)).cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (μ := haar) (Λ.cc_chi.mul_right (cont_prod f f)).hasSupp
      (fun y ↦ mul_nonneg (Λ.chi_nonneg y) (dot_self_nonneg _)) (x := Λ.ι γ * x)
      (mul_ne_zero hc.ne' (by rwa [sec_equiv, F.inv]))
    exact this.ne' h
  have := (sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg (f.1 x q)).1 h0 q (mem_univ q)
  exact mul_self_eq_zero.1 this

variable {v : Place} {Γ Q : Type} [Group Γ] [Fintype Q] {Λ : Lat (Gv v) Γ} {F : Fib Γ Q}

/-- A section fixed by some congruence subgroup. -/
def Sm (f : Λ.sec F) : Prop := ∃ n, ∀ u ∈ cong (loc v) n, shift u f = f

theorem Sm.shift {f : Λ.sec F} (h : Sm f) (g : Gv v) : Sm (shift g f) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, hk⟩ := exists_bd (K := loc v) g⁻¹
  refine ⟨n + k + k, fun u hu ↦ Subtype.ext (funext fun x ↦ ?_)⟩
  have := congrArg (fun f : Λ.sec F ↦ f.1 (x * g)) (hn _ (conj_mem_cong hk hu))
  simpa [shift_apply, mul_assoc] using this

/-- An invariant subspace of sections. -/
structure Sub (Λ : Lat (Gv v) Γ) (F : Fib Γ Q) where
  W : Submodule ℝ (Λ.sec F)
  inv : ∀ g, ∀ f ∈ W, shift g f ∈ W

namespace Sub
variable (S : Sub Λ F)

/-- The smooth vectors of `S`. -/
def sm : Submodule ℝ (Λ.sec F) where
  carrier := {f | f ∈ S.W ∧ Sm f}
  add_mem' := fun ⟨a, n, hn⟩ ⟨b, m, hm⟩ ↦ ⟨add_mem a b, max n m, fun u hu ↦ by
    rw [map_add, hn u (cong_anti (le_max_left _ _) hu), hm u (cong_anti (le_max_right _ _) hu)]⟩
  zero_mem' := ⟨zero_mem _, 0, fun u _ ↦ map_zero _⟩
  smul_mem' c _ := fun ⟨a, n, hn⟩ ↦ ⟨S.W.smul_mem c a, n, fun u hu ↦ by rw [map_smul, hn u hu]⟩

/-- The inner product space of smooth vectors of `S`. -/
def H : Type := S.sm

instance : AddCommGroup S.H := inferInstanceAs (AddCommGroup S.sm)
instance : Module ℝ S.H := inferInstanceAs (Module ℝ S.sm)

variable {S} in
/-- The underlying section. -/
def val (x : S.H) : Λ.sec F := (show S.sm from x).1

theorem val_mem (x : S.H) : val x ∈ S.W := (show S.sm from x).2.1
theorem val_sm (x : S.H) : Sm (val x) := (show S.sm from x).2.2

/-- Packing a smooth section. -/
def pack (f : Λ.sec F) (h : f ∈ S.W) (h' : Sm f) : S.H := (⟨f, h, h'⟩ : S.sm)

theorem val_inj {x y : S.H} (h : val x = val y) : x = y := Subtype.ext h

@[instance_reducible] def core : InnerProductSpace.Core ℝ S.H where
  inner x y := sip (val x) (val y)
  conj_inner_symm x y := sip_comm _ _
  re_inner_nonneg x := (rep Λ F).nonneg _
  add_left x y z := LinearMap.map_add₂ sipL _ _ _
  smul_left x y r := LinearMap.map_smul₂ sipL _ _ _
  definite x h := S.val_inj (eq_zero_of_sip _ h)

instance : NormedAddCommGroup S.H := S.core.toNormedAddCommGroup
instance : InnerProductSpace ℝ S.H := InnerProductSpace.ofCore S.core.toCore

theorem inner_H (x y : S.H) : ⟪x, y⟫ = sip (val x) (val y) := rfl

theorem norm_sq_H (x : S.H) : ‖x‖ ^ 2 = sip (val x) (val x) :=
  (real_inner_self_eq_norm_sq x).symm

/-- The representation on smooth vectors. -/
def rho : Dc.Rep (Gv v) S.H where
  act g := (shift g).restrict (p := S.sm) (q := S.sm) fun f hf ↦ ⟨S.inv g f hf.1, Sm.shift hf.2 g⟩
  act_one x := S.val_inj ((rep Λ F).act_one _)
  act_mul g h x := S.val_inj ((rep Λ F).act_mul g h _)
  inner_act g x y := (rep Λ F).inv g _ _

theorem val_rho (g : Gv v) (x : S.H) : val (S.rho.act g x) = shift g (val x) := rfl

theorem smooth (x : S.H) : Smooth S.rho (cong (loc v)) x :=
  let ⟨n, hn⟩ := S.val_sm x
  ⟨n, fun u hu ↦ S.val_inj (hn u hu)⟩

theorem gapOn {P : Λ.sec F → Prop} (hP : ∀ f ∈ S.W, P f)
    (h : ∃ (K : Set (Gv v)) (C : ℝ), IsCompact K ∧
      ∀ (f : Λ.sec F) (ε : ℝ), P f → (∀ g ∈ K, (rep Λ F).dsp g f ≤ ε) → (rep Λ F).n2 f ≤ C * ε) :
    GapOn S.rho (loc v) := by
  obtain ⟨K, C, hK, hC⟩ := h
  refine ⟨K, √|C|, exists_cover hK, fun y ε hε hy ↦ ?_⟩
  have h1 : sip (val y) (val y) ≤ C * ε ^ 2 := hC _ _ (hP _ (S.val_mem y)) fun g hg ↦ by
    have := pow_le_pow_left₀ (norm_nonneg _) (hy g hg) 2
    rwa [S.norm_sq_H] at this
  rw [← S.norm_sq_H] at h1
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))

theorem decay (hG : GapOn S.rho (loc v)) (J : ℕ) (x y : S.H)
    (hx : ∀ u ∈ cong (loc v) 0, shift u (val x) = val x)
    (hy : ∀ u ∈ cong (loc v) 0, shift u (val y) = val y) :
    |sip (val y) (shift (dil (loc v) J) (val x))| ≤
      (sip (val x) (val x) + sip (val y) (val y)) / √((v.prime : ℝ) ^ J) := by
  have := decayOn S.smooth hG J x y (fun u hu ↦ S.val_inj (hx u hu))
    fun u hu ↦ S.val_inj (hy u hu)
  rwa [inner_H, norm_sq_H, norm_sq_H, sip_comm (val _)] at this

end Sub

end

end ShellLib.Sh
