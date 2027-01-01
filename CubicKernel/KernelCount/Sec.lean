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

public import CubicKernel.Base
public import CubicKernel.KernelCount.Lat

@[expose] public section

/-! # Bounded continuous sections over the quotient -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.BB

noncomputable section

open MeasureTheory Filter Topology Finset CubicKernel.Core.Sh

namespace Lat

variable (Λ : Lat) {Q : Type} [Group Q] (pr : GZ →* Q)

/-- Bounded continuous sections of the bundle induced by `pr`. -/
def sec : Submodule ℝ (GR → Q → ℝ) where
  carrier := {f | ((∀ q, Continuous fun x ↦ f x q) ∧ ∃ M, ∀ x q, |f x q| ≤ M) ∧
    ∀ γ x q, f (Λ.ι γ * x) q = f x (q * pr γ)}
  add_mem' {f g} hf hg := ⟨⟨fun q ↦ (hf.1.1 q).add (hg.1.1 q),
    hf.1.2.elim fun M hM ↦ hg.1.2.elim fun N hN ↦ ⟨M + N, fun x q ↦
      (abs_add_le _ _).trans (add_le_add (hM x q) (hN x q))⟩⟩,
    fun γ x q ↦ by simp [hf.2, hg.2]⟩
  zero_mem' := ⟨⟨fun _ ↦ continuous_const, 0, fun _ _ ↦ by simp⟩, fun _ _ _ ↦ rfl⟩
  smul_mem' c f hf := ⟨⟨fun q ↦ continuous_const.mul (hf.1.1 q),
    hf.1.2.elim fun M hM ↦ ⟨|c| * M, fun x q ↦ abs_mul_le' le_rfl (hM x q)⟩⟩,
    fun γ x q ↦ by simp [hf.2]⟩

variable {Λ pr}

theorem sec_cont (f : Λ.sec pr) (q : Q) : Continuous fun x ↦ f.1 x q := f.2.1.1 q

theorem sec_bdd (f : Λ.sec pr) : ∃ M, 0 ≤ M ∧ ∀ x q, |f.1 x q| ≤ M :=
  f.2.1.2.elim fun M hM ↦ ⟨max M 0, le_max_right _ _, fun x q ↦ (hM x q).trans (le_max_left _ _)⟩

theorem sec_gd (f : Λ.sec pr) (q : Q) : Gd fun x ↦ f.1 x q :=
  ⟨sec_cont f q, f.2.1.2.imp fun M hM x ↦ hM x q⟩

theorem sec_equiv (f : Λ.sec pr) (γ : GZ) (x : GR) (q : Q) :
    f.1 (Λ.ι γ * x) q = f.1 x (q * pr γ) := f.2.2 γ x q

/-- Right translation. -/
def shift (g : GR) : Λ.sec pr →ₗ[ℝ] Λ.sec pr where
  toFun f := ⟨fun x ↦ f.1 (x * g), ⟨fun q ↦ (sec_cont f q).comp (continuous_mul_const g),
    f.2.1.2.imp fun M hM x ↦ hM _⟩, fun γ x q ↦ by simp only [mul_assoc, sec_equiv]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A constant section. -/
def cst (c : ℝ) : Λ.sec pr :=
  ⟨fun _ _ ↦ c, ⟨fun _ ↦ continuous_const, |c|, fun _ _ ↦ le_rfl⟩, fun _ _ _ ↦ rfl⟩

/-- Pointwise product. -/
def prod (f g : Λ.sec pr) : Λ.sec pr :=
  ⟨fun x q ↦ f.1 x q * g.1 x q, ⟨fun q ↦ (sec_cont f q).mul (sec_cont g q),
    f.2.1.2.elim fun M hM ↦ g.2.1.2.elim fun N hN ↦ ⟨M * N, fun x q ↦
      abs_mul_le' (hM x q) (hN x q)⟩⟩, fun γ x q ↦ by simp only [sec_equiv]⟩

variable [Fintype Q]

/-- Fibrewise sum. -/
def fsum (f : GR → Q → ℝ) (x : GR) : ℝ := ∑ q, f x q

theorem gd_fsum (f : Λ.sec pr) : Gd (fsum f.1) := gd_sum _ (sec_gd f)

theorem inv_fsum (f : Λ.sec pr) : Λ.Inv (fsum f.1) := fun γ x ↦ by
  simp only [fsum, sec_equiv]
  exact Fintype.sum_equiv (Equiv.mulRight (pr γ)) _ _ fun _ ↦ rfl

/-- The mean (total integral) of a section. -/
def mean (f : Λ.sec pr) : ℝ := Λ.I (fsum f.1)

theorem mean_add (f g : Λ.sec pr) : mean (f + g) = mean f + mean g := by
  rw [mean, mean, mean, ← Λ.I_add (gd_fsum f) (gd_fsum g)]
  congr 1; funext x; simp [fsum, sum_add_distrib]

theorem mean_smul (c : ℝ) (f : Λ.sec pr) : mean (c • f) = c * mean f := by
  rw [mean, mean, ← I_cmul]
  congr 1; funext x; simp [fsum, mul_sum]

theorem mean_shift (g : GR) (f : Λ.sec pr) : mean (shift g f) = mean f :=
  Λ.I_right (inv_fsum f) g

/-- The mean as a linear map. -/
def meanL : Λ.sec pr →ₗ[ℝ] ℝ := ⟨⟨mean, mean_add⟩, mean_smul⟩

theorem mean_sub (f g : Λ.sec pr) : mean (f - g) = mean f - mean g := map_sub meanL f g

theorem mean_mono {f g : Λ.sec pr} (h : ∀ x q, f.1 x q ≤ g.1 x q) : mean f ≤ mean g :=
  Λ.I_mono (gd_fsum f) (gd_fsum g) fun x ↦ sum_le_sum fun q _ ↦ h x q

/-- The inner product of sections. -/
def sip (f g : Λ.sec pr) : ℝ := mean (prod f g)

/-- The inner product as a bilinear map. -/
def sipL : Λ.sec pr →ₗ[ℝ] Λ.sec pr →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sip
    (fun f f' g ↦ by
      rw [sip, sip, sip, ← mean_add]
      congr 1; ext x q; exact add_mul _ _ _)
    (fun c f g ↦ by
      rw [sip, sip, smul_eq_mul, ← mean_smul]
      congr 1; ext x q; exact mul_assoc _ _ _)
    (fun f g g' ↦ by
      rw [sip, sip, sip, ← mean_add]
      congr 1; ext x q; exact mul_add _ _ _)
    (fun c f g ↦ by
      rw [sip, sip, smul_eq_mul, ← mean_smul]
      congr 1; ext x q; exact mul_left_comm _ _ _)

variable (Λ pr) in
/-- The induced representation. -/
def rep : Rep GR (Λ.sec pr) where
  ip := sipL
  symm f g := by
    change sip f g = sip g f
    simp only [sip, prod, mul_comm]
  nonneg f := Λ.I_nonneg fun x ↦ sum_nonneg fun q _ ↦ mul_self_nonneg _
  act := ⟨⟨shift, LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ congrArg f.1 (mul_one x))⟩,
    fun g h ↦ LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by
      change f.1 (x * (g * h)) = f.1 (x * g * h); rw [mul_assoc])⟩
  inv g f h := mean_shift g (prod f h)

theorem rep_ip (f g : Λ.sec pr) : (rep Λ pr).ip f g = sip f g := rfl

theorem cont_rep (f h : Λ.sec pr) : Continuous fun g ↦ (rep Λ pr).ip ((rep Λ pr).act g f) h := by
  obtain ⟨M, -, hM⟩ := sec_bdd f
  obtain ⟨N, -, hN⟩ := sec_bdd h
  change Continuous fun g ↦ ∫ x, ∑ q, f.1 (x * g) q * h.1 x q ∂mu0
  refine continuous_of_dominated (bound := fun _ ↦ ∑ _q : Q, M * N)
    (fun g ↦ (gd_fsum (prod (shift g f) h)).cont.aestronglyMeasurable)
    (fun g ↦ ae_of_all _ fun x ↦ (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun q _ ↦ abs_mul_le' (hM _ q) (hN _ q))) (integrable_const _)
    (ae_of_all _ fun x ↦ continuous_finsetSum _ fun q _ ↦
      ((sec_cont f q).comp (continuous_const_mul x)).mul continuous_const)

/-- Total volume. -/
def vol (Λ : Lat) (Q : Type) [Fintype Q] : ℝ := Fintype.card Q * Λ.I fun _ ↦ 1

theorem vol_pos' : 0 < vol Λ Q := mul_pos (by exact_mod_cast Fintype.card_pos) Λ.vol_pos

theorem mean_cst (c : ℝ) : mean (cst c : Λ.sec pr) = c * vol Λ Q := by
  have : fsum (cst c : Λ.sec pr).1 = fun _ ↦ c * Fintype.card Q := by
    funext x; simp [fsum, cst, mul_comm]
  rw [mean, this, I_const, vol]; ring

theorem sip_cst (c : ℝ) (f : Λ.sec pr) : sip (cst c) f = c * mean f := by
  rw [← mean_smul]; rfl

end Lat

end

end CubicKernel.Core.BB
