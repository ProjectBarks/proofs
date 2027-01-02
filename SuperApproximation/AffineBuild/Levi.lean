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

public import SuperApproximation.AffineBuild.Representation

@[expose] public section

set_option linter.all false

open Shared Finset Matrix
open Calculus.Ad (mat_ext)
open Expansion.Alg
open ModelSetup (wsp envE algE wpr)
open ModelSetup.PO
open ModelSetup.AB (VecIn)

namespace SumProduct.AA

noncomputable section

/-!
# A Levi section modulo `[R, R]`
-/

open ModelSetup (AdQ AdQ_mem AdQ_mul AdQ_one AdQ_bracket lieQ brQ_mem brSpan mem_brSpan brSpan_le)
open ModelSetup.PO.RadSys (mem_rad sub_mem_rad)

variable {d n : ℕ} {Γ : Subgroup (GL (Fin d) ℚ)} {𝔤 : LieModel} {π : QMat d →ₗ[ℚ] QVec 𝔤.D}
  {φ : QMat d →ₗ[ℚ] QVec n} {f : QVec 𝔤.D →ₗ[ℚ] QMat n}

/-- The bracket, kept folded. -/
def B (x y : QMat d) : QMat d := x * y - y * x

theorem B_eq (x y : QMat d) : B x y = bq x y := rfl

 

theorem bk_add_r (x y z : QVec 𝔤.D) : bk x (y + z) = bk x y + bk x z := mulVec_add _ _ _
theorem bk_smul_r (c : ℚ) (x y : QVec 𝔤.D) : bk x (c • y) = c • bk x y := mulVec_smul _ _ _
theorem bk_zero_r (x : QVec 𝔤.D) : bk x 0 = 0 := mulVec_zero _

section In
variable (H : VecIn Γ 𝔤 π φ f)
include H

theorem φ_bq_rad {x y : QMat d} (hx : x ∈ rad Γ π) (hy : y ∈ rad Γ π) : φ (bq x y) = 0 :=
  (H.ker _ (H.sys.bq_mem_rad hx.1 hy)).2 (mem_brSpan hx hy)

theorem φ_bq_rad' {x y : QMat d} (hx : x ∈ rad Γ π) (hy : y ∈ lieQ Γ) :
    φ (bq x y) = -(f (π y) *ᵥ φ x) := by rw [bq_skew, map_neg, H.lie y hy x hx]

theorem f_lie : IsRep 𝔤 f := fun x y => mat_ext fun w => by
  obtain ⟨r, hr, rfl⟩ := H.surj w
  have hx := H.sys.σ_mem x
  have hy := H.sys.σ_mem y
  have := H.lie _ (brQ_mem hx hy) r hr
  rw [H.sys.lie _ hx _ hy, H.sys.π_σ, H.sys.π_σ] at this
  rw [← this, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have e : bq (bq (H.sys.σ x) (H.sys.σ y)) r =
      bq (H.sys.σ x) (bq (H.sys.σ y) r) - bq (H.sys.σ y) (bq (H.sys.σ x) r) := by
    rw [bq_jac (H.sys.σ x), add_sub_cancel_right]
  change φ (bq (bq _ _) r) = _
  rw [e, map_sub, H.lie _ hx _ (H.sys.bq_mem_rad hy hr), H.lie _ hy _ (H.sys.bq_mem_rad hx hr),
    H.lie _ hx _ hr, H.lie _ hy _ hr, H.sys.π_σ, H.sys.π_σ]

theorem gen : Gen f := fun W hW => eq_top_iff.2 fun w _ => by
  obtain ⟨r, hr, rfl⟩ := H.surj w
  refine (bS_le (C := W.comap φ) fun x hx y hy => ?_) (H.sys.rad_le_bS hr)
  rw [Submodule.mem_comap, H.lie x hx y hy]; exact hW _ _

theorem noInv : NoInv f := noInv_of_gen (f_lie H) (gen H)

theorem adQ_rad (g : Γ) {x : QMat d} (hx : x ∈ rad Γ π) : AdQ g x ∈ rad Γ π :=
  mem_rad.2 ⟨AdQ_mem g.2 hx.1, by
    rw [H.sys.ad g g.2 x hx.1 0 (zero_mem _) (by rw [(mem_rad.1 hx).2, map_zero])]
    simp [AdQ]⟩

/-! ### The Levi section -/

/-- The defect of the section `RadSys.σ`. -/
def ω : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] QVec n :=
  LinearMap.mk₂ ℚ (fun x y => φ (H.sys.coc LinearMap.id x y))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

theorem ω_apply (x y : QVec 𝔤.D) :
    ω H x y = φ (bq (H.sys.σ x) (H.sys.σ y) - H.sys.σ (bk x y)) := rfl

theorem f_ω (x y z : QVec 𝔤.D) : f x *ᵥ ω H y z =
    φ (bq (H.sys.σ x) (bq (H.sys.σ y) (H.sys.σ z))) - φ (bq (H.sys.σ x) (H.sys.σ (bk y z))) := by
  have := H.lie _ (H.sys.σ_mem x) _ (H.sys.def_mem y z)
  rw [H.sys.π_σ, bq_sub_r, map_sub] at this
  exact this.symm

 

theorem ω_bk (x y z : QVec 𝔤.D) : ω H (bk x y) z =
    f z *ᵥ ω H x y - φ (bq (H.sys.σ z) (bq (H.sys.σ x) (H.sys.σ y))) -
      φ (H.sys.σ (bk (bk x y) z)) := by
  rw [f_ω, ω_apply, map_sub, bq_skew (H.sys.σ (bk x y)), map_neg]
  abel

omit H in
theorem cyc_zero (x y z : QVec 𝔤.D) : bk (bk x y) z + bk (bk y z) x + bk (bk z x) y = 0 := by
  rw [bk_skew (bk y z) x, bk_jacobi x y z, bk_skew z x, bk_neg_l, bk_skew (bk x z) y]
  exact RadSys.cyc_aux' _ _

omit H in
theorem coc_aux {V : Type*} [AddCommGroup V] {a b c a' b' c' p q r p' q' r' : V}
    (h : a + b + c = 0) (h' : a' + b' + c' = 0) :
    a - p + (b - q) + (c - r) = c - r' - c - a' + (a - p' - a - b') + (b - q' - b - c') +
      (r' - r + (p' - p) + (q' - q)) := by
  have : a - p + (b - q) + (c - r) = c - r' - c - a' + (a - p' - a - b') + (b - q' - b - c') +
      (r' - r + (p' - p) + (q' - q)) + ((a + b + c) + (a' + b' + c')) := by abel
  rw [this, h, h', add_zero, add_zero]

theorem coc2_ω : Coc2 (fE f) (ω H) where
  skew x y := by
    rw [ω_apply, ω_apply, ← map_neg, bq_skew, bk_skew x y, map_neg]; congr 1; abel
  coc x y z := by
    simp only [fE_apply, ω_bk]
    rw [f_ω, f_ω, f_ω]
    have j1 : bq (H.sys.σ x) (bq (H.sys.σ y) (H.sys.σ z)) +
        bq (H.sys.σ y) (bq (H.sys.σ z) (H.sys.σ x)) +
        bq (H.sys.σ z) (bq (H.sys.σ x) (H.sys.σ y)) = 0 := by simp only [bq]; noncomm_ring
    have k1 := congrArg φ j1
    have k2 := congrArg (fun v => φ (H.sys.σ v)) (cyc_zero x y z)
    simp only [map_add, map_zero] at k1 k2
    rw [coc_aux (r' := φ (bq (H.sys.σ z) (H.sys.σ (bk x y))))
      (p' := φ (bq (H.sys.σ x) (H.sys.σ (bk y z))))
      (q' := φ (bq (H.sys.σ y) (H.sys.σ (bk z x)))) k1 k2]
    simp

/-- A section of `φ` with values in the radical. -/
theorem exists_e : ∃ e : QVec n →ₗ[ℚ] QMat d, (∀ w, e w ∈ rad Γ π) ∧ ∀ w, φ (e w) = w :=
  exists_sec H.surj

omit H in
theorem lev_aux {V : Type*} [AddCommGroup V] {a b c p q r : V}
    (h : a - b = p - -q - r) : a - p - (q - c) - (b - r) = - -c := by
  have : a - p - (q - c) - (b - r) = (a - b) - (p - -q - r) + c := by abel
  rw [this, h, sub_self, zero_add, neg_neg]

/-- A Levi section modulo `[R, R]`. -/
theorem exists_levi : ∃ s : QVec 𝔤.D →ₗ[ℚ] QMat d, (∀ x, s x ∈ lieQ Γ) ∧ (∀ x, π (s x) = x) ∧
    ∀ x y, φ (bq (s x) (s y) - s (bk x y)) = 0 := by
  obtain ⟨e, he, hφ⟩ := exists_e H
  obtain ⟨ψ, hψ⟩ := whitehead2 (isRep_fE (f_lie H)) (coc2_ω H)
  refine ⟨H.sys.σ - e ∘ₗ ψ, fun x => sub_mem (H.sys.σ_mem x) (he _).1, fun x => ?_,
    fun x y => ?_⟩
  · change π (H.sys.σ x - e (ψ x)) = x
    rw [map_sub, H.sys.π_σ, (mem_rad.1 (he _)).2, sub_zero]
  · have h := hψ x y
    rw [ω_apply, map_sub, fE_apply, fE_apply, ← neg_neg (f y *ᵥ ψ x)] at h
    change φ (bq (H.sys.σ x - e (ψ x)) (H.sys.σ y - e (ψ y)) -
      (H.sys.σ (bk x y) - e (ψ (bk x y)))) = 0
    rw [bq_sub_l, bq_sub_r, bq_sub_r, ← B_eq, ← B_eq, ← B_eq, ← B_eq, map_sub, map_sub, map_sub,
      map_sub, map_sub, B_eq, B_eq, B_eq, B_eq,
      H.lie _ (H.sys.σ_mem x) _ (he _), φ_bq_rad' H (he _) (H.sys.σ_mem y),
      φ_bq_rad H (he _) (he _), hφ, hφ, hφ, H.sys.π_σ, H.sys.π_σ, lev_aux h, neg_zero, neg_zero]

end In

end

end SumProduct.AA
