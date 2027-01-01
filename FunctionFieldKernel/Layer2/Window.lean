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

public import FunctionFieldKernel.Layer2.Transport

/-!
# From a finite family of factors to a window

A finite family of distinct factors in the orbit of `i₀`, permuted by `Γ`, gives a
`Crit.Words.Window`. Inner automorphisms are attained by density of `Γ`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open scoped Topology

namespace LayerWindow

open Crit Crit.Words MulAut

noncomputable section

variable {E A Γ : Type} [Group E] [Group A] [Group Γ]

/-- Every element of the kernel is matched by `Γ` on finitely many factors in the orbit
of `i₀`. -/
def Matches (L : Lyr E A) (ι : Γ →* E) : Prop :=
  ∀ (Y : Type) [Finite Y] (rep : Y → A) (c : L.θ.ker),
    ∃ g, ∀ y, L.Carries (ι g) (rep y • L.i₀) (rep y • L.i₀) (conj (L.f (rep y • L.i₀) c))

theorem matches_of_dense [TopologicalSpace E] [IsTopologicalGroup E] (L : Lyr E A)
    (ι : Γ →* E) (hC : IsCompact (L.θ.ker : Set E))
    (hf : ∀ i, IsOpen ((L.f i).ker : Set L.θ.ker))
    (hstab : IsOpen {e : E | L.θ e • L.i₀ = L.i₀})
    (hdense : (L.θ.ker : Set E) ⊆ closure (Set.range ι)) : Matches L ι := by
  intro Y _ rep c
  have ht : Filter.Tendsto (fun e : E => e * (c : E)⁻¹) (𝓝 c) (𝓝 1) := by
    have := (continuous_mul_const (c : E)⁻¹).tendsto (c : E)
    rwa [mul_inv_cancel] at this
  have hev : ∀ᶠ e in 𝓝 (c : E), ∀ y,
      L.Carries (e * (c : E)⁻¹) (rep y • L.i₀) (rep y • L.i₀) 1 :=
    Filter.eventually_all.2 fun y => ht.eventually (L.eventually_trivial hC hf hstab (rep y))
  obtain ⟨_, he, g, rfl⟩ := mem_closure_iff_nhds.1 (hdense c.2) _ hev
  refine ⟨g, fun y => ?_⟩
  have := (he y).mul (Lyr.Carries.coe (L := L) c (rep y • L.i₀))
  rwa [inv_mul_cancel_right, one_mul] at this

/-- A family of distinct factors `rep y • i₀`, permuted by `Γ`. -/
structure Fam (L : Lyr E A) (ι : Γ →* E) (Y : Type) where
  rep : Y → A
  inj : Function.Injective fun y => rep y • L.i₀
  perm : Γ →* Equiv.Perm Y
  equi : ∀ g y, rep (perm g y) • L.i₀ = L.θ (ι g) • rep y • L.i₀

namespace Fam

variable {L : Lyr E A} {ι : Γ →* E} {Y : Type} (F : Fam L ι Y)

/-- The factor at `y`. -/
def pt (y : Y) : L.I := F.rep y • L.i₀

theorem carries_perm (g : Γ) (y : Y) :
    L.Carries (ι g) (F.pt y) (F.pt (F.perm g y)) (L.α (ι g) (F.pt y)) :=
  Lyr.carries_of_eq _ (F.equi g y).symm

theorem carries_ker (g : F.perm.ker) (y : Y) :
    L.Carries (ι g) (F.pt y) (F.pt y) (L.α (ι g) (F.pt y)) :=
  Lyr.carries_of_eq _ ((F.equi g y).symm.trans (by rw [MonoidHom.mem_ker.1 g.2]; rfl))

/-- The automorphisms induced by the kernel of the permutation action. -/
def act : F.perm.ker →* (Y → MulAut L.Φ) where
  toFun g y := L.α (ι g) (F.pt y)
  map_one' := funext fun y => by
    change L.α (ι 1) (F.pt y) = 1
    rw [map_one]
    exact (Lyr.Carries.one _).alpha_eq
  map_mul' g h := funext fun y => by
    change L.α (ι (g * h)) (F.pt y) = L.α (ι g) (F.pt y) * L.α (ι h) (F.pt y)
    rw [map_mul]
    exact ((F.carries_ker g y).mul (F.carries_ker h y)).alpha_eq

/-- `g` acts on the factors as `x ∈ Φ^Y`. -/
def IsInner (g : Γ) (x : Y → L.Φ) : Prop :=
  ∀ y, L.Carries (ι g) (F.pt y) (F.pt y) (conj (x y))

variable {F}

theorem IsInner.mem_ker {g : Γ} {x : Y → L.Φ} (h : F.IsInner g x) : g ∈ F.perm.ker := by
  rw [MonoidHom.mem_ker]
  exact Equiv.ext fun y => F.inj ((F.equi g y).trans (h y).1)

theorem IsInner.act_eq {g : Γ} {x : Y → L.Φ} (h : F.IsInner g x) :
    F.act ⟨g, h.mem_ker⟩ = innerAut L.Φ Y x :=
  funext fun y => (h y).alpha_eq

variable (F)

theorem exists_isInner {g : Γ} (h : ∀ y, L.θ (ι g) ∈ L.innerAt (F.pt y)) :
    ∃ x, F.IsInner g x := by
  choose x hx using fun y => Lyr.mem_innerAt.1 (h y)
  exact ⟨x, hx⟩

/-- Every tuple of values on the factors is attained. -/
theorem joint [Fintype Y] (x : Y → L.Φ) : ∃ c : L.θ.ker, ∀ y, L.f (F.pt y) c = x y := by
  classical
  let e : Y ↪ L.I := ⟨F.pt, F.inj⟩
  obtain ⟨c, hc⟩ := L.joint (Finset.univ.map e) (Function.extend e x 1 ∘ Subtype.val)
  refine ⟨c, fun y => ?_⟩
  have := congrFun hc ⟨e y, Finset.mem_map_of_mem e (Finset.mem_univ y)⟩
  exact this.trans (e.injective.extend_apply x 1 y)

/-- The window attached to the family. -/
def window [Fintype Y] (hm : Matches L ι) : Window Γ L.Φ Y where
  perm := F.perm
  act := F.act
  inner_le x := by
    obtain ⟨c, hc⟩ := F.joint x
    obtain ⟨g, hg⟩ := hm Y F.rep c
    have hg' : F.IsInner g x := fun y => hc y ▸ hg y
    exact ⟨_, hg'.act_eq⟩

/-- An element acting innerly and commuting with an element that moves half the window is
caught. -/
theorem mem_caught [Fintype Y] [DecidableEq Y] (hm : Matches L ι) {g s : Γ}
    (hg : ∀ y, L.θ (ι g) ∈ L.innerAt (F.pt y)) (hgs : g * s = s * g)
    (hs : MovesHalf (F.perm s)) : g ∈ (F.window hm).caught := by
  obtain ⟨x, hx⟩ := F.exists_isInner hg
  refine ⟨hx.mem_ker, x, s, hx.act_eq, hs,
    orderOf_eq_of_fixed (F.perm s) (fun y => L.α (ι s) (F.pt y)) fun y => ?_⟩
  have hc := F.carries_perm s y
  have h₁ := hc.mul (hx y)
  have h₂ := (hx (F.perm s y)).mul hc
  rw [← map_mul] at h₁ h₂
  rw [← hgs] at h₁
  have h₃ := h₁.unique h₂
  rw [mul_conj_eq] at h₃
  exact conj_injective L.nonab (mul_right_cancel h₃)

/-- The permutation image is no larger than the index of a subgroup acting innerly. -/
theorem card_range_le (H : Subgroup Γ) (hfin : H.FiniteIndex)
    (h : ∀ g ∈ H, ∀ y, L.θ (ι g) ∈ L.innerAt (F.pt y)) :
    Nat.card F.perm.range ≤ H.index := by
  have hker : H ≤ F.perm.ker := fun g hg => by
    obtain ⟨x, hx⟩ := F.exists_isInner (h g hg)
    exact hx.mem_ker
  rw [← Subgroup.index_ker]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hfin.index_ne_zero) (Subgroup.index_dvd_of_le hker)

end Fam

end

end LayerWindow
