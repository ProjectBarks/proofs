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

public import HomologyGrowth.CheapRebuilding.Cheap2

@[expose] public section

/-!
# Cheapness of induced complexes
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
variable {B C I J Ω : Type} {G : Type} [Group G]

/-- Changing the degree function by a constant offset. -/
theorem Dom.regrade {deg deg' : B → ℕ} {d : Mp B B} {K K' : ℕ} {R : ℝ} {M : ℕ}
    (h : ∀ b, deg' b + K = deg b + K') (H : Dom deg d K R M) : Dom deg' d K' R M := by
  obtain ⟨E, _, r, hR, b1, b2, b3, b4⟩ := H
  have e : ∀ c, Low deg' K' c ↔ Low deg K c := fun c =>
    ⟨fun hc b hb => by have : deg' b < K' := hc b hb; have := h b; change deg b < K; omega,
     fun hc b hb => by have : deg b < K := hc b hb; have := h b; change deg' b < K'; omega⟩
  exact Dom.intro { r with
    hu := fun c hc => r.hu c ((e c).1 hc)
    low := fun c => (e _).2 (r.low c)
    hh := fun c hc => r.hh c ((e c).1 hc)
    hl := fun b c hc => by
      have := r.hl b c hc; have := h b; have := h c; change deg' c + 0 ≤ deg' b + 1; omega } hR b1
    (fun b hb => b2 b (by have := h b; omega)) b3 fun b hb => b4 b (by have := h b; omega)

theorem finOrd_map {H : Type} [Group H] (φ : H →* G) (hφ : Function.Injective φ) {a : H} :
    IsOfFinOrder (φ a) ↔ IsOfFinOrder a := by
  simp only [isOfFinOrder_iff_pow_eq_one, ← map_pow, map_eq_one_iff φ hφ]

namespace Cx
variable {X Y : Cx G}

/-! ### Cheapness of induced complexes -/

section ind
variable {L : Type} {x : L → X.B} {R : ∀ j, Cx (X.A.stab (x j))} {s : ℕ}

theorem fc_ind {n : ℕ} (hR : ∀ j, (R j).Res n) :
    FC G (IndI X x R) (fun i => i.2.deg + s - 1) (indC X x R s).d :=
  ⟨(ind_good hR).eqv, (ind_good hR).cx⟩

/-- The evaluated induced complex splits over `L`. -/
def evDec (Ω : Type) (E : L → Type) : Dec (Ω × Σ j, E j) L (fun j => Ω × E j) where
  emb j y := (y.1, ⟨j, y.2⟩)
  key b := b.2.1
  key_emb _ _ := rfl
  inj j a b e := by
    simp only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
    exact Prod.ext e.1 e.2
  surj b := ⟨(b.1, b.2.2), rfl⟩

theorem evDec_d (A : Act G Ω) (j : L) (c : Ch (Ω × (R j).Pos)) :
    evM A (indC X x R s).d ((evDec Ω fun j => (R j).Pos).ι j c) =
      (evDec Ω fun j => (R j).Pos).ι j (evM (A.res (X.A.stab (x j)).subtype) (R j).dF c) := by
  let e : Ω × (R j).Pos → Ω × IndI X x R := fun y => (y.1, ⟨j, y.2⟩)
  change evM A (indC X x R s).d (push e c) = push e _
  refine mp_apply_ext (f := evM A (indC X x R s).d ∘ₗ push e) (g := push e ∘ₗ _)
    (fun ⟨ω, o⟩ => ?_) c
  simp only [LinearMap.comp_apply, push_single, evM_bs, e, dF, fext_one]
  unfold ev; rw [push_push, push_push]; rfl

theorem cheap_ind [Finite L] {n K : ℕ} (hR : ∀ j, (R j).Res n) (hs : s ≤ K)
    (H : ∀ j, (R j).Cheap (K + 1 - s)) :
    CheapF (G := G) (I := IndI X x R) (fun i => i.2.deg + s - 1) (indC X x R s).d K := by
  have := Fintype.ofFinite L
  unfold Cheap CheapF at H
  choose W hW κ hκ e H using H
  let W' : L → Finset G := fun j => (W j).image Subtype.val
  refine CheapF.intro (Finset.univ.biUnion W') (fun γ hγ => ?_) (∑ j, κ j)
    (Finset.sum_nonneg fun j _ => hκ j) _ (PolyB.sum Finset.univ fun j => PolyB.pow (e j))
    fun T hT Ω _ A => ?_
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hγ
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hj
    exact fun h => hW j δ hδ
      ((finOrd_map (X.A.stab (x j)).subtype (X.A.stab (x j)).subtype_injective).1 h)
  have hM := fun j => H j T hT
  refine (Dom.dec (evDec Ω fun j => (R j).Pos) (dg' := fun j y => y.2.deg + s - 1)
    (R := fun j => κ j * beta (Finset.univ.biUnion W') A T)
    (fun _ _ => rfl) (evDec_d A) (fun j y => ?_) fun j => ?_).mono ?_ le_rfl
  · exact ((fc (hR j).good (hR j).free).ev _ |>.sh y).mono fun z h => by
      have := y.2.deg_pos; have := z.2.deg_pos
      change z.2.deg + 1 = y.2.deg + 0 at h
      change z.2.deg + s - 1 + 0 ≤ y.2.deg + s - 1 + 0; omega
  · have h1 := hM j Ω (A.res (X.A.stab (x j)).subtype)
    rw [beta_res _ (X.A.stab (x j)).subtype_injective] at h1
    refine (h1.regrade fun y => ?_).mono (mul_le_mul_of_nonneg_left
      (beta_mono (Finset.subset_biUnion_of_mem W' (Finset.mem_univ j)) A T) (hκ j)) le_rfl
    have := y.2.deg_pos; change y.2.deg + s - 1 + _ = y.2.deg + K; omega
  · rw [Finset.sum_mul]

end ind
end Cx

end
end CheapRebuilding
