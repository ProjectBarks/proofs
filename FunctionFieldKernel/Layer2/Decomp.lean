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

public import Mathlib

/-!
# Decomposition of a group along finitely many factors

`Decomp A V G` presents `A` as the product of the groups `G v` and a complementary factor,
seen through the projection `cut`. `Comps.decomp` builds it from the components of a
restricted product.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerWindow

noncomputable section

/-- A decomposition of `A` into the factors `G v` and a complement. -/
structure Decomp (A V : Type) (G : V → Type) [Group A] [∀ v, Group (G v)] where
  pr : ∀ v, A →* G v
  incl : ∀ v, G v →* A
  /-- The part outside the factors `G v`. -/
  cut : A →* A
  /-- The element with components `f` and the outside part of `x`. -/
  glue : (∀ v, G v) → A → A
  pr_glue : ∀ f x v, pr v (glue f x) = f v
  cut_glue : ∀ f x, cut (glue f x) = cut x
  pr_cut : ∀ v x, pr v (cut x) = 1
  cut_cut : ∀ x, cut (cut x) = cut x
  pr_incl : ∀ v g, pr v (incl v g) = g
  pr_incl_ne : ∀ v w, w ≠ v → ∀ g, pr w (incl v g) = 1
  cut_incl : ∀ v g, cut (incl v g) = 1
  ext : ∀ x y, (∀ v, pr v x = pr v y) → cut x = cut y → x = y
  mem_of_parts : ∀ (H : Subgroup A) (x : A), (∀ v, incl v (pr v x) ∈ H) → cut x ∈ H → x ∈ H

namespace Decomp

variable {A V : Type} {G : V → Type} [Group A] [∀ v, Group (G v)] (D : Decomp A V G)

/-- Conjugating an outside element depends only on the outside part. -/
theorem conj_cut (r x : A) :
    r * ((D.cut r)⁻¹ * D.cut x * D.cut r) * r⁻¹ = D.cut x :=
  D.ext _ _ (fun v => by simp [D.pr_cut]) (by simp [D.cut_cut, mul_assoc])

/-- Build a decomposition from the projections, given that the factors generate the
complement of `cut`. -/
def mk' [Fintype V] (pr : ∀ v, A →* G v) (incl : ∀ v, G v →* A) (cut : A →* A)
    (glue : (∀ v, G v) → A → A)
    (pr_glue : ∀ f x v, pr v (glue f x) = f v) (cut_glue : ∀ f x, cut (glue f x) = cut x)
    (pr_cut : ∀ v x, pr v (cut x) = 1) (cut_cut : ∀ x, cut (cut x) = cut x) (pr_incl : ∀ v g, pr v (incl v g) = g)
    (pr_incl_ne : ∀ v w, w ≠ v → ∀ g, pr w (incl v g) = 1)
    (cut_incl : ∀ v g, cut (incl v g) = 1)
    (ext : ∀ x y, (∀ v, pr v x = pr v y) → cut x = cut y → x = y) : Decomp A V G where
  pr := pr
  incl := incl
  cut := cut
  glue := glue
  pr_glue := pr_glue
  cut_glue := cut_glue
  pr_cut := pr_cut
  cut_cut := cut_cut
  pr_incl := pr_incl
  pr_incl_ne := pr_incl_ne
  cut_incl := cut_incl
  ext := ext
  mem_of_parts H x hin hout := by
    classical
    suffices ∀ T : Finset V, glue (fun v => if v ∈ T then pr v x else 1) x ∈ H by
      have := this Finset.univ
      rwa [ext (glue _ x) x (fun v => by simp [pr_glue]) (cut_glue _ _)] at this
    intro T
    induction T using Finset.induction_on with
    | empty => rwa [ext (glue _ x) (cut x) (fun v => by simp [pr_glue, pr_cut])
        (by rw [cut_glue, cut_cut])]
    | insert v T hv ih =>
      convert mul_mem (hin v) ih using 1
      refine ext _ _ (fun w => ?_) (by simp [cut_glue, cut_incl])
      rw [map_mul, pr_glue, pr_glue]
      by_cases hw : w = v
      · subst hw; simp [pr_incl, hv]
      · simp [pr_incl_ne v w hw, hw]

end Decomp

/-! ### From the components of a restricted product -/

/-- The components of a group `A` inside a product `∏ w, C w`. -/
structure Comps (A W : Type) (C : W → Type) [Group A] [∀ w, Group (C w)] where
  comp : ∀ w, A →* C w
  incl : ∀ w, C w →* A
  comp_incl : ∀ w g, comp w (incl w g) = g
  comp_incl_ne : ∀ w w', w' ≠ w → ∀ g, comp w' (incl w g) = 1
  ext : ∀ x y, (∀ w, comp w x = comp w y) → x = y

namespace Comps

variable {A W : Type} {C : W → Type} [Group A] [∀ w, Group (C w)] (P : Comps A W C)
  [DecidableEq W]

theorem comp_noncommProd (T : Finset W) (f : ∀ w, C w)
    (hc : (T : Set W).Pairwise (Function.onFun Commute fun w => P.incl w (f w))) (u : W) :
    P.comp u (T.noncommProd (fun w => P.incl w (f w)) hc) = if u ∈ T then f u else 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert w T hw ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hw, map_mul, ih]
    by_cases hu : u = w
    · subst hu; simp [P.comp_incl, hw]
    · simp [P.comp_incl_ne w u hu, hu]

theorem commute_incl {w w' : W} (h : w ≠ w') (g : C w) (g' : C w') :
    Commute (P.incl w g) (P.incl w' g') := by
  refine P.ext _ _ fun u => ?_
  simp only [map_mul]
  by_cases hu : u = w
  · subst hu; simp [P.comp_incl_ne w' u h]
  · simp [P.comp_incl_ne w u hu]

/-- The product of the components `f w` for `w ∈ T`. -/
def prod (T : Finset W) (f : ∀ w, C w) : A :=
  T.noncommProd (fun w => P.incl w (f w)) fun _ _ _ _ h => P.commute_incl h _ _

theorem comp_prod (T : Finset W) (f : ∀ w, C w) (u : W) :
    P.comp u (P.prod T f) = if u ∈ T then f u else 1 := P.comp_noncommProd T f _ u

/-- The part of `x` outside `T`. -/
def cut (T : Finset W) : A →* A where
  toFun x := P.prod T (fun w => (P.comp w x)⁻¹) * x
  map_one' := P.ext _ _ fun u => by
    rw [map_mul, comp_prod]; split_ifs <;> simp
  map_mul' x y := P.ext _ _ fun u => by
    simp only [map_mul, comp_prod]; split_ifs <;> simp

theorem comp_cut (T : Finset W) (x : A) (u : W) :
    P.comp u (P.cut T x) = if u ∈ T then 1 else P.comp u x := by
  change P.comp u (P.prod T _ * x) = _
  rw [map_mul, comp_prod]; split_ifs <;> simp

theorem comp_cut_mem {T : Finset W} {u : W} (h : u ∈ T) (x : A) : P.comp u (P.cut T x) = 1 := by
  rw [comp_cut, ite_eq_left h]

theorem comp_cut_not_mem {T : Finset W} {u : W} (h : u ∉ T) (x : A) :
    P.comp u (P.cut T x) = P.comp u x := by
  rw [comp_cut, ite_eq_right h]

/-- A componentwise condition passes to the outside part. -/
theorem forall_cut {T : Finset W} (Q : ∀ w, C w → Prop) {x : A}
    (h₁ : ∀ w ∈ T, Q w 1) (h₂ : ∀ w ∉ T, Q w (P.comp w x)) (u : W) :
    Q u (P.comp u (P.cut T x)) := by
  by_cases hu : u ∈ T
  · rw [P.comp_cut_mem hu]; exact h₁ u hu
  · rw [P.comp_cut_not_mem hu]; exact h₂ u hu

theorem ext_cut {T : Finset W} {x y : A}
    (h : ∀ u ∉ T, P.comp u x = P.comp u y) : P.cut T x = P.cut T y :=
  P.ext _ _ fun u => by
    by_cases hu : u ∈ T
    · rw [P.comp_cut_mem hu, P.comp_cut_mem hu]
    · rw [P.comp_cut_not_mem hu, P.comp_cut_not_mem hu, h u hu]

/-- The decomposition along `T`, with the factors read through `e`. -/
def decomp (T : Finset W) {G : T → Type} [∀ v, Group (G v)] (e : ∀ v : T, C v ≃* G v) :
    Decomp A T G :=
  Decomp.mk' (fun v => (e v).toMonoidHom.comp (P.comp v))
    (fun v => (P.incl v).comp (e v).symm.toMonoidHom) (P.cut T)
    (fun f x => P.prod T (fun w => if h : w ∈ T then (e ⟨w, h⟩).symm (f ⟨w, h⟩) else 1) *
      P.cut T x)
    (fun f x v => by simp [comp_prod, v.2, P.comp_cut_mem v.2])
    (fun f x => P.ext_cut fun u hu => by simp [comp_prod, hu, P.comp_cut_not_mem hu])
    (fun v x => by simp [P.comp_cut_mem v.2])
    (fun x => P.ext_cut fun u hu => P.comp_cut_not_mem hu x)
    (fun v g => by simp [P.comp_incl])
    (fun v w h g => by simp [P.comp_incl_ne v w (fun e => h (Subtype.ext e))])
    (fun v g => P.ext _ _ fun u => by
      by_cases hu : u ∈ T
      · rw [P.comp_cut_mem hu, map_one]
      · rw [P.comp_cut_not_mem hu, map_one]
        exact P.comp_incl_ne v u (fun e => hu (e ▸ v.2)) _)
    (fun x y h₁ h₂ => P.ext _ _ fun u => by
      by_cases hu : u ∈ T
      · exact (e ⟨u, hu⟩).injective (h₁ ⟨u, hu⟩)
      · rw [← P.comp_cut_not_mem hu x, h₂, P.comp_cut_not_mem hu])

/-- Splitting of a subgroup along each place of `T` gives splitting along `T`. -/
theorem mem_iff_split (T : Finset W) (H : Subgroup A) (K : ∀ w, C w → Prop)
    (hs : ∀ w ∈ T, ∀ x, x ∈ H ↔ K w (P.comp w x) ∧ x * (P.incl w (P.comp w x))⁻¹ ∈ H)
    (x : A) : x ∈ H ↔ (∀ w ∈ T, K w (P.comp w x)) ∧ P.cut T x ∈ H := by
  induction T using Finset.induction_on with
  | empty =>
    have : P.cut ∅ x = x := P.ext _ _ fun u => P.comp_cut_not_mem (Finset.notMem_empty u) x
    simp [this]
  | insert w T hw ih =>
    have hstep : P.cut (insert w T) x =
        P.cut T x * (P.incl w (P.comp w (P.cut T x)))⁻¹ := P.ext _ _ fun u => by
      rw [map_mul, map_inv]
      by_cases hu : u = w
      · subst hu; rw [P.comp_cut_mem (Finset.mem_insert_self _ _), P.comp_incl, mul_inv_cancel]
      · rw [P.comp_incl_ne w u hu, inv_one, mul_one]
        simp [comp_cut, hu]
    rw [ih fun u hu => hs u (Finset.mem_insert_of_mem hu), hstep,
      hs w (Finset.mem_insert_self _ _) (P.cut T x), P.comp_cut_not_mem hw,
      Finset.forall_mem_insert]
    tauto

end Comps

end

end LayerWindow
