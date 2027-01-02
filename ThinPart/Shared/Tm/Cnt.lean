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

public import ThinPart.Shared.Tm.Pt
public import ThinPart.Shared.Tm.Sep

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open OrbitGeom.Tor (pure)
open scoped Classical

noncomputable section

open NumberField AddSubgroup Shared.Torus

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L] {T : Datum k L}

/-- Separated vectors of logarithms. -/
theorem exists_sep_log {n : ℕ} (hT : T.Valid n) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (N : ℕ) (u : Fin N → LogVec L T.m), (∀ a, u a ∈ T.logSpace) ∧
      (∀ a b, a ≠ b → ∀ x ∈ pts T, (∀ i, x i ∈ ofU.range) →
        ¬ ∀ τ i, |u a τ i - u b τ i - logOf (mul x) τ i| ≤ s) ∧
      reg (urz k L) (lat T) ≤ N * (4 * (1 + s)) ^ (n * n) := by
  obtain ⟨E, hE, hE'⟩ := hT.few
  let W := E.image InfinitePlace.mk
  have hsp := (urz k L).spn_eq (stb_lat hT)
  have H := (urz k L).cmp (stb_lat hT)
  have h0 : ∀ v ∈ rsp (L ≃ₐ[k] L) (InfinitePlace L) (lat T), ∀ (i : Fin T.m) w, w ∉ W → v (ix T i) w = 0 := by
    intro v hv i w hw
    have : T.logSpace ≤ LinearMap.ker ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin T.m => ℝ) i) ∘ₗ
        LinearMap.proj (R := ℝ) (φ := fun _ : L →+* ℂ => Fin T.m → ℝ) w.embedding) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      change log ‖w.embedding (x i)‖ = 0
      rw [hE' x hx _ (fun h => hw (mem_image.2 ⟨_, h, InfinitePlace.mk_embedding w⟩)), log_one]
    rw [app_eq_toLog v i w, show toLog T v w.embedding i = 0 from
      this (rsp_le hT hv), mul_zero]
  let ρ : (Ix T → InfinitePlace L → ℝ) →ₗ[ℝ] (Ix T × W → ℝ) :=
    LinearMap.pi fun j => LinearMap.proj j.2.1 ∘ₗ LinearMap.proj j.1
  obtain ⟨N, u, hu, hsep, hN⟩ := exists_sep_rv H ρ (fun v hv h => by
      ext i w
      by_cases hw : w ∈ W
      · exact congrFun h (i, ⟨w, hw⟩)
      · exact h0 v (hsp.le (H.eq.ge hv)) i w hw)
    (fun x _ j => ⟨x j.1 j.2, rfl⟩) (t := 2 * s) (by positivity)
  refine ⟨N, fun a => toLog T (u a), fun a => rsp_le hT (hsp.le (H.eq.ge (hu a))),
    fun a b hab x hx hx' h => ?_, hN.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  · obtain ⟨f, hf, e⟩ := exists_tinv_of_pts hx hx'
    refine hsep a b hab f hf fun ⟨i, w, _⟩ => ?_
    change |((u a - u b - tmap (urz k L).e f) (ix T i) w)| ≤ _
    rw [e, app_eq_toLog (u a - u b - tmap wlH x) i w, map_sub, map_sub, toLog_wlH, abs_mul, Nat.abs_cast]
    exact mul_le_mul (mult_le_two w) (h _ i) (abs_nonneg _) zero_le_two
  · have hc : Fintype.card (Ix T × W) ≤ n * n := by
      rw [Fintype.card_prod, Fintype.card_coe, show Fintype.card (Ix T) = T.m from
        Fintype.card_fin _]
      exact Nat.mul_le_mul hT.m_le (card_image_le.trans hE)
    calc (2 * (2 * s + 1)) ^ Fintype.card (Ix T × W) ≤ (4 * (1 + s)) ^ Fintype.card (Ix T × W) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hc

/-- **The count of separated pairs.** -/
theorem countC : CountC := fun n => by
  refine ⟨4 * (n * n : ℕ), n * n, by positivity, ?_⟩
  intro k L _ _ _ _ _ _ T hT B ι _ F hF hB s hs
  obtain ⟨r, hr, hrs⟩ := exists_reps_sep ((F.dev hF).emb.h₁_ne_zero (lat₁_le (T := T)))
  obtain ⟨N, u, hu, hsep, hN⟩ := exists_sep_log hT hs
  refine ⟨(F.dev hF).emb.h₁ (lat T) (lat₁ T) * N, fun a => toDiv F (r (finProdFinEquiv.symm a).1),
    fun a => u (finProdFinEquiv.symm a).2,
    fun a => ⟨divOK_toDiv hF hT hB (hr _), hu _⟩, fun a b hab ⟨x, hx, hd, hl⟩ => ?_, ?_⟩
  · obtain ⟨hS, e⟩ := of_divOf_eq F (f := fun i => .ofMul (x i)) (hd.trans (map_sub _ _ _).symm)
    have hx' : (fun i => Additive.ofMul (x i)) ∈ pts T := (isPt_iff _).1 hx
    have h1 := hrs _ _ (e ▸ mem_lo_of_pts hF hx' hS)
    refine hsep _ _ (fun h2 => hab (finProdFinEquiv.symm.injective (Prod.ext h1 h2))) _ hx'
      (fun i => F.mem_ofU_of_dv (hS i) ?_) hl
    have := congrFun e i
    rwa [h1, sub_self] at this
  · have hd : (1 : ℝ) ≤ finrank ℚ k := by exact_mod_cast finrank_pos
    have h4 : (4 : ℝ) ^ (n * n) ≤ exp (4 * (n * n : ℕ) * finrank ℚ k) := by
      rw [mul_comm 4, mul_assoc, exp_nat_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      linarith [add_one_le_exp (4 * finrank ℚ k)]
    rw [mul_pow] at hN
    rw [Nat.cast_mul]
    calc _ ≤ ((F.dev hF).emb.h₁ (lat T) (lat₁ T) : ℝ) * (N * (4 ^ (n * n) * (1 + s) ^ (n * n))) :=
          mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)
      _ = 4 ^ (n * n) * ((F.dev hF).emb.h₁ (lat T) (lat₁ T) * N * (1 + s) ^ (n * n)) := by ring
      _ ≤ _ := by
        push_cast at h4 ⊢
        exact mul_le_mul_of_nonneg_right h4 (by positivity)

end

end Shared.Tm
