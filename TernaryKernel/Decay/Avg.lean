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

/-! # Orthogonal representations and averages over abelian subgroups -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Dc

open scoped RealInnerProductSpace
open Finset

noncomputable section

/-- An orthogonal representation of `G` on a real inner product space. -/
structure Rep (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  act : G → E →ₗ[ℝ] E
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  inner_act : ∀ g x y, ⟪act g x, act g y⟫ = ⟪x, y⟫

namespace Rep

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Rep G E)

theorem act_inv_act (g : G) (x : E) : ρ.act g⁻¹ (ρ.act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : G) (x : E) : ρ.act g (ρ.act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem inner_act_left (g : G) (x y : E) : ⟪ρ.act g x, y⟫ = ⟪x, ρ.act g⁻¹ y⟫ := by
  rw [← ρ.inner_act g x, act_act_inv]

theorem norm_act (g : G) (x : E) : ‖ρ.act g x‖ = ‖x‖ := by
  have h := ρ.inner_act g x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

end Rep

/-- An orthogonal action of an additive commutative group, together with a class of
subgroups over which averages exist. -/
structure Avg (V E : Type*) [AddCommGroup V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  act : V → E →ₗ[ℝ] E
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ s t x, act (s + t) x = act s (act t x)
  inner_act : ∀ t x y, ⟪act t x, act t y⟫ = ⟪x, y⟫
  /-- Subgroups over which one may average. -/
  Ok : AddSubgroup V → Prop
  ok_sup : ∀ L M, Ok L → Ok M → Ok (L ⊔ M)
  fin : ∀ L, Ok L → ∀ x, ∃ T : Finset V, T.Nonempty ∧ (∀ t ∈ T, t ∈ L) ∧
    ∀ s ∈ L, act s (∑ t ∈ T, act t x) = ∑ t ∈ T, act t x

namespace Avg

variable {V E : Type*} [AddCommGroup V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Avg V E)

theorem act_comm (s t : V) (x : E) : A.act s (A.act t x) = A.act t (A.act s x) := by
  rw [← act_add, ← act_add, add_comm]

theorem inner_act_left (t : V) (x y : E) : ⟪A.act t x, y⟫ = ⟪x, A.act (-t) y⟫ := by
  rw [← A.inner_act t x, ← act_add, add_neg_cancel, act_zero]

/-- `x` is fixed by `L`. -/
def Fix (L : AddSubgroup V) (x : E) : Prop := ∀ t ∈ L, A.act t x = x

/-- The span of the differences `t x - x`, `t ∈ L`. -/
def aug (L : AddSubgroup V) : Submodule ℝ E :=
  Submodule.span ℝ {e | ∃ t ∈ L, ∃ x, e = A.act t x - x}

variable {A}

theorem Fix.mono {L M : AddSubgroup V} {x : E} (h : L ≤ M) (hx : A.Fix M x) : A.Fix L x :=
  fun t ht ↦ hx t (h ht)

theorem Fix.sup {L M : AddSubgroup V} {x : E} (hL : A.Fix L x) (hM : A.Fix M x) :
    A.Fix (L ⊔ M) x := by
  intro t ht
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 ht
  rw [act_add, hM b hb, hL a ha]

theorem Fix.act {L : AddSubgroup V} {x : E} (hx : A.Fix L x) (s : V) : A.Fix L (A.act s x) :=
  fun t ht ↦ by rw [act_comm, hx t ht]

theorem Fix.add {L : AddSubgroup V} {x y : E} (hx : A.Fix L x) (hy : A.Fix L y) :
    A.Fix L (x + y) := fun t ht ↦ by rw [map_add, hx t ht, hy t ht]

theorem Fix.sub {L : AddSubgroup V} {x y : E} (hx : A.Fix L x) (hy : A.Fix L y) :
    A.Fix L (x - y) := fun t ht ↦ by rw [map_sub, hx t ht, hy t ht]

theorem aug_mono {L M : AddSubgroup V} (h : L ≤ M) : A.aug L ≤ A.aug M :=
  Submodule.span_mono fun _ ⟨t, ht, x, e⟩ ↦ ⟨t, h ht, x, e⟩

theorem sub_mem_aug {L : AddSubgroup V} {t : V} (ht : t ∈ L) (x : E) : A.act t x - x ∈ A.aug L :=
  Submodule.subset_span ⟨t, ht, x, rfl⟩

theorem inner_aug {L : AddSubgroup V} {e y : E} (he : e ∈ A.aug L) (hy : A.Fix L y) :
    ⟪e, y⟫ = 0 := by
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨t, ht, x, rfl⟩ := he
    rw [inner_sub_left, inner_act_left, hy _ (L.neg_mem ht), sub_self]
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_left, ha]; simp

theorem map_aug {L M : AddSubgroup V} (f : E → E) (f0 : f 0 = 0)
    (fadd : ∀ a b, f (a + b) = f a + f b) (fsmul : ∀ (c : ℝ) a, f (c • a) = c • f a)
    (h : ∀ t ∈ L, ∀ x, f (A.act t x - x) ∈ A.aug M) {e : E} (he : e ∈ A.aug L) :
    f e ∈ A.aug M := by
  induction he using Submodule.span_induction with
  | mem e he => obtain ⟨t, ht, x, rfl⟩ := he; exact h t ht x
  | zero => rw [f0]; exact zero_mem _
  | add a b _ _ ha hb => rw [fadd]; exact add_mem ha hb
  | smul c a _ ha => rw [fsmul]; exact Submodule.smul_mem _ c ha

/-- `a` is the average of `x` over `L`. -/
def IsPr (A : Avg V E) (L : AddSubgroup V) (x a : E) : Prop := A.Fix L a ∧ x - a ∈ A.aug L

theorem IsPr.unique {L : AddSubgroup V} {x a b : E} (ha : A.IsPr L x a) (hb : A.IsPr L x b) :
    a = b := by
  have h : a - b ∈ A.aug L := by
    have := sub_mem hb.2 ha.2; rwa [sub_sub_sub_cancel_left] at this
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (inner_aug h (ha.1.sub hb.1)))

theorem exists_isPr {L : AddSubgroup V} (hL : A.Ok L) (x : E) : ∃ a, A.IsPr L x a := by
  obtain ⟨T, hT, hTL, hfix⟩ := A.fin L hL x
  have hc : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  refine ⟨(T.card : ℝ)⁻¹ • ∑ t ∈ T, A.act t x, fun s hs ↦ by rw [map_smul, hfix s hs], ?_⟩
  have : x - (T.card : ℝ)⁻¹ • ∑ t ∈ T, A.act t x =
      -((T.card : ℝ)⁻¹ • ∑ t ∈ T, (A.act t x - x)) := by
    rw [sum_sub_distrib, sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hc, one_smul, neg_sub]
  rw [this]
  exact neg_mem (Submodule.smul_mem _ _ (sum_mem fun t ht ↦ sub_mem_aug (hTL t ht) x))

variable (A) in
/-- The average of `x` over `L`. -/
def pr (L : AddSubgroup V) (x : E) : E := Classical.epsilon (A.IsPr L x)

theorem isPr {L : AddSubgroup V} (hL : A.Ok L) (x : E) : A.IsPr L x (A.pr L x) :=
  Classical.epsilon_spec (exists_isPr hL x)

theorem IsPr.eq {L : AddSubgroup V} {x a : E} (h : A.IsPr L x a) : A.pr L x = a :=
  (Classical.epsilon_spec (p := A.IsPr L x) ⟨a, h⟩).unique h

theorem fix_pr {L : AddSubgroup V} (hL : A.Ok L) (x : E) : A.Fix L (A.pr L x) := (isPr hL x).1

theorem pr_of_fix {L : AddSubgroup V} {x : E} (h : A.Fix L x) : A.pr L x = x :=
  IsPr.eq ⟨h, by simp⟩

/-- `⟪pr L x, y⟫ = ⟪x, y⟫` for `y` fixed by `L`. -/
theorem inner_pr_left {L : AddSubgroup V} (hL : A.Ok L) (x : E) {y : E} (hy : A.Fix L y) :
    ⟪A.pr L x, y⟫ = ⟪x, y⟫ := by
  have := inner_aug (isPr hL x).2 hy
  rw [inner_sub_left] at this; linarith

theorem inner_pr_right {L : AddSubgroup V} (hL : A.Ok L) {x : E} (hx : A.Fix L x) (y : E) :
    ⟪x, A.pr L y⟫ = ⟪x, y⟫ := by
  rw [real_inner_comm, inner_pr_left hL y hx, real_inner_comm]

theorem inner_pr_comm {L : AddSubgroup V} (hL : A.Ok L) (x y : E) :
    ⟪A.pr L x, y⟫ = ⟪x, A.pr L y⟫ := by
  rw [← inner_pr_right hL (fix_pr hL x), inner_pr_left hL x (fix_pr hL y)]

theorem pr_pr {L M : AddSubgroup V} (hL : A.Ok L) (hM : A.Ok M) (x : E) :
    A.pr L (A.pr M x) = A.pr (L ⊔ M) x := by
  refine (IsPr.eq ⟨(fix_pr hL _).sup ?_, ?_⟩).symm
  · -- `pr L (pr M x)` is fixed by `M`
    intro s hs
    have h1 : A.IsPr L (A.act s (A.pr M x)) (A.act s (A.pr L (A.pr M x))) := by
      refine ⟨(fix_pr hL _).act s, ?_⟩
      rw [← map_sub]
      exact map_aug (A.act s) (map_zero _) (map_add _) (map_smul _)
        (fun t ht y ↦ by rw [map_sub, act_comm]; exact sub_mem_aug ht _) (isPr hL _).2
    rw [fix_pr hM x s hs] at h1
    exact h1.unique (isPr hL _)
  · have := add_mem (aug_mono le_sup_right (isPr hM x).2)
      (aug_mono le_sup_left (isPr hL (A.pr M x)).2)
    rwa [sub_add_sub_cancel] at this

theorem pr_pr_of_le {L M : AddSubgroup V} (hL : A.Ok L) (hM : A.Ok M) (h : L ≤ M) (x : E) :
    A.pr M (A.pr L x) = A.pr M x := by rw [pr_pr hM hL, sup_eq_left.2 h]

theorem pr_sub {L : AddSubgroup V} (hL : A.Ok L) (x y : E) :
    A.pr L (x - y) = A.pr L x - A.pr L y := by
  refine IsPr.eq ⟨(fix_pr hL x).sub (fix_pr hL y), ?_⟩
  rw [sub_sub_sub_comm]; exact sub_mem (isPr hL x).2 (isPr hL y).2

theorem pr_eq_zero {L : AddSubgroup V} {x : E} (h : x ∈ A.aug L) : A.pr L x = 0 :=
  IsPr.eq ⟨fun t _ ↦ map_zero _, by simpa using h⟩

/-- Pythagoras. -/
theorem sq_sub_pr {L : AddSubgroup V} (hL : A.Ok L) (x : E) :
    ‖x - A.pr L x‖ ^ 2 = ‖x‖ ^ 2 - ‖A.pr L x‖ ^ 2 := by
  rw [norm_sub_sq_real, ← inner_pr_left hL x (fix_pr hL x), real_inner_self_eq_norm_sq]; ring

theorem sq_pr_le {L : AddSubgroup V} (hL : A.Ok L) (x : E) : ‖A.pr L x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  nlinarith [sq_sub_pr hL x, sq_nonneg ‖x - A.pr L x‖]

/-- Equivariance of averages. -/
theorem map_pr {L M : AddSubgroup V} (hL : A.Ok L) (f : E →ₗ[ℝ] E)
    (h1 : ∀ x, A.Fix L x → A.Fix M (f x))
    (h2 : ∀ t ∈ L, ∃ s ∈ M, ∀ x, f (A.act t x) = A.act s (f x)) (x : E) :
    f (A.pr L x) = A.pr M (f x) := by
  refine (IsPr.eq ⟨h1 _ (fix_pr hL x), ?_⟩).symm
  rw [← map_sub]
  refine map_aug f (map_zero _) (map_add _) (map_smul _) (fun t ht y ↦ ?_) (isPr hL x).2
  obtain ⟨s, hs, e⟩ := h2 t ht
  rw [map_sub, e]; exact sub_mem_aug hs _

end Avg

end

end ShellLib.Dc
