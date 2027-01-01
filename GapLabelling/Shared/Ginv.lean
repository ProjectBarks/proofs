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

public import GapLabelling.Shared.Model

@[expose] public section

section
/-!
# Generalized inverses and the contraction of an abstract three-term complex
-/

noncomputable section

namespace GapLabelling.Shared

open GapLabelling.Oper ContinuousLinearMap
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `v` is the least squares solution in `K` of `T v = w`. -/
def Lsq (K : E → Prop) (T : E → E) (w v : E) : Prop :=
  K v ∧ ∀ x, K x → ⟪w - T v, T x⟫_ℂ = 0

/-- Orthogonal projection onto a closed subspace. -/
theorem exists_oproj (K : Submodule ℂ E) (hK : IsClosed (K : Set E)) :
    ∃ p : E →L[ℂ] E, (∀ w, Lsq (· ∈ K) id w (p w)) ∧ star p = p := by
  have : CompleteSpace K := hK.completeSpace_coe
  exact ⟨K.starProjection, fun w => ⟨K.starProjection_apply_mem w, fun x hx =>
    Submodule.starProjection_inner_eq_zero w x hx⟩,
    star_eq_of_inner fun x y => Submodule.inner_starProjection_left_eq_right K x y⟩

/-- Least squares inverse of an operator injective with closed range on a closed subspace. -/
theorem exists_ginv (K : Submodule ℂ E) (hK : IsClosed (K : Set E)) (T : E →L[ℂ] E)
    (hinj : ∀ x ∈ K, T x = 0 → x = 0) (hcl : IsClosed (T '' K)) :
    ∃ L : E →L[ℂ] E, ∀ w, Lsq (· ∈ K) T w (L w) := by
  have : CompleteSpace K := hK.completeSpace_coe
  let S : K →L[ℂ] E := T ∘L K.subtypeL
  have hS : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    exact fun x hx => Subtype.ext (hinj x x.2 hx)
  have hr : Set.range S = T '' K := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hc : IsClosed (Set.range S) := hr ▸ hcl
  have : CompleteSpace S.range := hc.completeSpace_coe
  let e := S.equivRange hS hc
  refine ⟨K.subtypeL ∘L (e.symm : S.range →L[ℂ] K) ∘L S.range.orthogonalProjectionOnto,
    fun w => ⟨Subtype.coe_prop _, fun x hx => ?_⟩⟩
  have h1 : T (e.symm (S.range.orthogonalProjectionOnto w)) = S.range.starProjection w :=
    congrArg Subtype.val (e.apply_symm_apply (S.range.orthogonalProjectionOnto w))
  change ⟪w - T (e.symm (S.range.orthogonalProjectionOnto w)), T x⟫_ℂ = 0
  rw [h1]
  exact Submodule.starProjection_inner_eq_zero w _ ⟨⟨x, hx⟩, rfl⟩

/-- The image of a closed subspace under an operator bounded below is closed. -/
theorem isClosed_image_of_lower (K : Submodule ℂ E) (hK : IsClosed (K : Set E))
    (T : E →L[ℂ] E) (C : ℝ) (hC : ∀ x ∈ K, ‖x‖ ^ 2 ≤ C * ‖T x‖ ^ 2) :
    IsClosed (T '' K) ∧ ∀ x ∈ K, T x = 0 → x = 0 := by
  have : CompleteSpace K := hK.completeSpace_coe
  let S : K →L[ℂ] E := T ∘L K.subtypeL
  have hb : ∀ x ∈ K, ‖x‖ ≤ (max C 1 : ℝ) * ‖T x‖ := fun x hx => by
    have h1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    have h2 : ‖x‖ ^ 2 ≤ (max C 1 * ‖T x‖) ^ 2 := by
      refine (hC x hx).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right ((le_max_left C 1).trans (by nlinarith)) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
  have ha : AntilipschitzWith (Real.toNNReal (max C 1)) S :=
    AddMonoidHomClass.antilipschitz_of_bound S fun x => by
      rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_right _ _))]
      exact hb x x.2
  have hr : Set.range S = T '' K := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨hr ▸ ha.isClosed_range S.uniformContinuous, fun x hx h0 => ?_⟩
  have := hb x hx
  rw [h0, norm_zero, mul_zero] at this
  exact norm_le_zero_iff.1 this

/-- Abstract data of a three-term complex `V → E → V₀*` with `d₀ = G`, `d₁ = r G* J`. -/
structure Abs (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  V : Submodule ℂ E
  V0 : Submodule ℂ E
  G : E →L[ℂ] E
  J : E →L[ℂ] E
  o : E
  cV : IsClosed (V : Set E)
  cV0 : IsClosed (V0 : Set E)
  oV : o ∈ V
  o0 : o ≠ 0
  Go : G o = 0
  nJ : ∀ x, ‖(star J) x‖ = ‖x‖
  green : ∀ f ∈ V, ∀ g ∈ V0, ⟪G g, J (G f)⟫_ℂ = 0
  const : ∀ f ∈ V, G f = 0 → ∃ z : ℂ, f = z • o
  poinc : ∀ w, (∀ g ∈ V0, ⟪G g, J w⟫_ℂ = 0) → ∃ f ∈ V, G f = w
  dirich : ∃ C : ℝ, ∀ g ∈ V0, ‖g‖ ^ 2 ≤ C * ‖G g‖ ^ 2

namespace Abs

variable (A : Abs E)

/-- The coefficient of `o`. -/
def co (f : E) : ℂ := ⟪A.o, f⟫_ℂ / ⟪A.o, A.o⟫_ℂ

theorem oo : ⟪A.o, A.o⟫_ℂ ≠ 0 := inner_self_ne_zero.2 A.o0

theorem co_o : A.co A.o = 1 := div_self A.oo

/-- Elements of `V` orthogonal to `o`. -/
def K : Submodule ℂ E := A.V ⊓ LinearMap.ker (innerSL ℂ A.o : E →ₗ[ℂ] ℂ)

theorem mem_K {f : E} : f ∈ A.K ↔ f ∈ A.V ∧ ⟪A.o, f⟫_ℂ = 0 := Iff.rfl

theorem sub_mem_K {f : E} (hf : f ∈ A.V) : f - A.co f • A.o ∈ A.K := by
  refine ⟨A.V.sub_mem hf (A.V.smul_mem _ A.oV), ?_⟩
  change ⟪A.o, f - A.co f • A.o⟫_ℂ = 0
  rw [inner_sub_right, inner_smul_right, co, div_mul_cancel₀ _ A.oo, sub_self]

/-- The adjoint differential before projection. -/
def B : E →L[ℂ] E := star A.J * A.G

theorem inner_B (g w : E) : ⟪A.B g, w⟫_ℂ = ⟪A.G g, A.J w⟫_ℂ := inner_star_left _ _ _

theorem exists_ops : ∃ p r h0 h1 : E →L[ℂ] E,
    (∀ w, Lsq (· ∈ A.V) id w (p w)) ∧ star p = p ∧
    (∀ w, Lsq (· ∈ A.V0) id w (r w)) ∧ star r = r ∧
    (∀ w, Lsq (· ∈ A.K) A.G w (h0 w)) ∧
    ∀ g, (∃ v ∈ A.V0, h1 g = A.B v) ∧ ∀ x ∈ A.V0, ⟪A.B x, h1 g⟫_ℂ = ⟪x, g⟫_ℂ := by
  obtain ⟨p, hp, hp'⟩ := exists_oproj A.V A.cV
  obtain ⟨r, hr, hr'⟩ := exists_oproj A.V0 A.cV0
  obtain ⟨C, hC⟩ := A.dirich
  obtain ⟨hcl, hinj⟩ := isClosed_image_of_lower A.V0 A.cV0 A.B C fun g hg => by
    rw [B, mul_ap, A.nJ]; exact hC g hg
  obtain ⟨L, hL⟩ := exists_ginv A.V0 A.cV0 A.B hinj hcl
  have hK : IsClosed (A.K : Set E) :=
    A.cV.inter (isClosed_eq (innerSL ℂ A.o).continuous continuous_const)
  have hGK : ∀ f ∈ A.V, A.G (f - A.co f • A.o) = A.G f := fun f _ => by
    rw [map_sub, map_smul, A.Go, smul_zero, sub_zero]
  have hrange : ∀ w, (∀ g ∈ A.V0, ⟪A.B g, w⟫_ℂ = 0) ↔ w ∈ A.G '' A.K := fun w => by
    simp only [inner_B]
    constructor
    · intro h
      obtain ⟨f, hf, rfl⟩ := A.poinc w h
      exact ⟨_, A.sub_mem_K hf, hGK f hf⟩
    · rintro ⟨f, hf, rfl⟩ g hg
      exact A.green f hf.1 g hg
  have hclK : IsClosed (A.G '' A.K) := by
    have : A.G '' A.K = ⋂ g ∈ A.V0, {w | ⟪A.B g, w⟫_ℂ = 0} := by
      ext w; simp [← hrange]
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (by fun_prop) continuous_const
  have hinjK : ∀ x ∈ A.K, A.G x = 0 → x = 0 := fun x hx h0 => by
    obtain ⟨z, rfl⟩ := A.const x hx.1 h0
    have h2 : ⟪A.o, z • A.o⟫_ℂ = 0 := hx.2
    rw [inner_smul_right] at h2
    rw [(mul_eq_zero.1 h2).resolve_right A.oo, zero_smul]
  obtain ⟨h0, hh0⟩ := exists_ginv A.K hK A.G hinjK hclK
  have hLB : ∀ x ∈ A.V0, L (A.B x) = x := fun x hx => by
    have := (hL (A.B x)).2 _ (A.V0.sub_mem hx (hL (A.B x)).1)
    rw [map_sub, inner_self_eq_zero] at this
    exact (sub_eq_zero.1 (hinj _ (A.V0.sub_mem hx (hL (A.B x)).1) (by rwa [map_sub]))).symm
  refine ⟨p, r, h0, star L, hp, hp', hr, hr', hh0, fun g => ⟨?_, fun x hx => ?_⟩⟩
  · refine ⟨L ((star L) g), (hL _).1, ?_⟩
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    set u := (star L) g - A.B (L ((star L) g)) with hu
    have hperp : ∀ x ∈ A.V0, ⟪A.B x, u⟫_ℂ = 0 := fun x hx =>
      inner_eq_zero_symm.1 ((hL _).2 x hx)
    have hLu : L u = 0 := by
      have h3 := (hL u).2 _ (hL u).1
      have h4 : ⟪u, A.B (L u)⟫_ℂ = 0 := inner_eq_zero_symm.1 (hperp _ (hL u).1)
      rw [inner_sub_left, h4, zero_sub, neg_eq_zero, inner_self_eq_zero] at h3
      exact hinj _ (hL u).1 h3
    have h5 : ⟪u, (star L) g⟫_ℂ = 0 := by rw [inner_star_right, hLu, inner_zero_left]
    have h6 : ⟪u, A.B (L ((star L) g))⟫_ℂ = 0 := inner_eq_zero_symm.1 (hperp _ (hL _).1)
    nth_rw 2 [hu]
    rw [inner_sub_right, h5, h6, sub_zero]
  · rw [inner_star_right, hLB x hx]

end Abs

end GapLabelling.Shared
end
end
