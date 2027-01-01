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

public import QuaternionKernel.Abelian2.Abstract

/-!
# Splitting a product-type subgroup along a finite set of places

`A` embeds into `∏ v, G v` through components `comp v`. A subgroup of `A` cut out by
conditions on the components splits along any finite set `Qv` of places.
-/

@[expose] public section

namespace QuaternionKernel.Abelian2

open Subgroup Ham.Abelian2
open scoped Topology

variable {A I : Type} [Group A] {G : I → Type} [∀ v, Group (G v)]

/-- `A` as a group of families with components in the `G v`. -/
structure Comps (A : Type) [Group A] {I : Type} (G : I → Type) [∀ v, Group (G v)] where
  comp : ∀ v, A →* G v
  ext : ∀ x y : A, (∀ v, comp v x = comp v y) → x = y
  /-- The components in a finite set can be kept and the others set to `1`. -/
  restrict : ∀ (Qv : Finset I) (x : A), ∃ y : A,
    (∀ v ∈ Qv, comp v y = comp v x) ∧ ∀ v ∉ Qv, comp v y = 1

/-- A common exponent for finitely many conditions. -/
theorem exists_common_pow {κ : Type*} {l : ℕ} (p : κ → ℕ → Prop)
    (hp : ∀ i k j, p i k → p i (k * j)) (T : Finset κ)
    (h : ∀ i ∈ T, ∃ k : ℕ, k.Coprime l ∧ p i k) :
    ∃ k : ℕ, k.Coprime l ∧ ∀ i ∈ T, p i k := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, Nat.coprime_one_left _, by simp⟩
  | insert i T _ ih =>
    obtain ⟨k, hk, hkT⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨k', hk', hki⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨k * k', Nat.Coprime.mul_left hk hk', fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [mul_comm]; exact hp _ _ _ hki
    · exact hp _ _ _ (hkT j hj)

namespace Comps

variable (c : Comps A G)

/-- The subgroup cut out by conditions on the components. -/
def box (H : ∀ v, Subgroup (G v)) : Subgroup A := ⨅ v, (H v).comap (c.comp v)

theorem mem_box {H : ∀ v, Subgroup (G v)} {x : A} : x ∈ c.box H ↔ ∀ v, c.comp v x ∈ H v := by
  simp [box, mem_iInf]

/-- `H` is cut out by conditions on the components. -/
def IsBox (H : Subgroup A) : Prop :=
  ∀ x ∈ H, ∀ y : A, (∀ v, c.comp v y = c.comp v x ∨ c.comp v y = 1) → y ∈ H

theorem isBox_box (H : ∀ v, Subgroup (G v)) : c.IsBox (c.box H) := fun x hx _ hy =>
  c.mem_box.2 fun v => by
    rcases hy v with h | h
    · rw [h]; exact c.mem_box.1 hx v
    · rw [h]; exact one_mem _

theorem IsBox.inf {c : Comps A G} {H H' : Subgroup A} (h : c.IsBox H) (h' : c.IsBox H') :
    c.IsBox (H ⊓ H') := fun x hx y hy => ⟨h x hx.1 y hy, h' x hx.2 y hy⟩

/-- The elements trivial at the places satisfying `p`. -/
def trivOn (p : I → Prop) : Subgroup A := ⨅ v : {v // p v}, (c.comp v).ker

theorem mem_trivOn {p : I → Prop} {x : A} :
    x ∈ c.trivOn p ↔ ∀ v, p v → c.comp v x = 1 := by
  simp [trivOn, mem_iInf]

theorem trivOn_normal (p : I → Prop) : (c.trivOn p).Normal :=
  ⟨fun x hx g => c.mem_trivOn.2 fun v hv => by simp [c.mem_trivOn.1 hx v hv]⟩

/-- The part of `V` supported on `Qv`. -/
def inner (V : Subgroup A) (Qv : Finset I) : Subgroup A := V ⊓ c.trivOn (· ∉ Qv)

/-- The part of `V` supported outside `Qv`. -/
def outer (V : Subgroup A) (Qv : Finset I) : Subgroup A := V ⊓ c.trivOn (· ∈ Qv)

theorem normalizes_inf_trivOn (V : Subgroup A) (p : I → Prop) :
    Normalizes V (V ⊓ c.trivOn p) := fun x hx _ hy =>
  ⟨V.mul_mem (V.mul_mem hx hy.1) (V.inv_mem hx), (c.trivOn_normal p).conj_mem _ hy.2 x⟩

theorem decomp {V : Subgroup A} (hV : c.IsBox V) (Qv : Finset I) {x : A} (hx : x ∈ V) :
    ∃ a ∈ c.inner V Qv, a⁻¹ * x ∈ c.outer V Qv := by
  obtain ⟨a, h1, h2⟩ := c.restrict Qv x
  have ha : a ∈ V := hV x hx a fun v => by
    by_cases hv : v ∈ Qv
    · exact Or.inl (h1 v hv)
    · exact Or.inr (h2 v hv)
  exact ⟨a, ⟨ha, c.mem_trivOn.2 h2⟩, V.mul_mem (V.inv_mem ha) hx,
    c.mem_trivOn.2 fun v hv => by simp [h1 v hv]⟩

theorem commute_inner_outer {V : Subgroup A} {Qv : Finset I} {a b : A}
    (ha : a ∈ c.inner V Qv) (hb : b ∈ c.outer V Qv) : Commute a b := c.ext _ _ fun v => by
  rw [map_mul, map_mul]
  by_cases hv : v ∈ Qv
  · simp [c.mem_trivOn.1 hb.2 v hv]
  · simp [c.mem_trivOn.1 ha.2 v hv]

variable [TopologicalSpace A]

/-- A product-type subgroup splits along `Qv`. `basis` is a family of product-type open
subgroups normalized by `K`, and `hpow` says that the components of `V` at the places of
`Qv` are pro-`l'`. -/
theorem split {l : ℕ} {K V : Subgroup A} (Qv : Finset I) (hVK : V ≤ K)
    (hVo : IsOpen (V : Set A)) (hVn : Normalizes K V) (hV : c.IsBox V)
    (basis : ∀ W : Set A, IsOpen W → (1 : A) ∈ W → ∃ (H : ∀ v, Subgroup (G v)),
      (c.box H : Set A) ⊆ W ∧ IsOpen (c.box H : Set A) ∧ Normalizes K (c.box H) ∧
      ∀ v ∈ Qv, ∀ x ∈ V, ∃ k : ℕ, k.Coprime l ∧ c.comp v x ^ k ∈ H v) :
    Split l K V (c.inner V Qv) (c.outer V Qv) where
  le_K := hVK
  isOpen := hVo
  norm := hVn
  in_le := inf_le_left
  out_le := inf_le_left
  norm_out := c.normalizes_inf_trivOn V _
  norm_in := c.normalizes_inf_trivOn V _
  comm _ ha _ hb := c.commute_inner_outer ha hb
  decomp _ hx := c.decomp hV Qv hx
  basis W hW h1 := by
    obtain ⟨H, hHW, hHo, hHn, -⟩ := basis W hW h1
    refine ⟨V ⊓ c.box H, inf_le_left, hVo.inter hHo,
      fun k hk x hx => ⟨hVn k hk x hx.1, hHn k hk x hx.2⟩, fun x hx => ?_⟩
    obtain ⟨a, ha, hao⟩ := c.decomp (hV.inf (c.isBox_box H)) Qv hx
    exact ⟨a, ⟨ha.1.1, ha.2⟩, hHW ha.1.2, hao.1.1, hao.2⟩
  coprime N hN a ha := by
    obtain ⟨H, hHN, -, -, hpow⟩ := basis N hN (one_mem N)
    obtain ⟨k, hk, hkQ⟩ := exists_common_pow (l := l) (fun v k => c.comp v a ^ k ∈ H v)
      (fun v k j h => by rw [pow_mul]; exact pow_mem h j) Qv fun v hv => hpow v hv a ha.1
    refine ⟨k, hk, hHN (c.mem_box.2 fun v => ?_)⟩
    rw [map_pow]
    by_cases hv : v ∈ Qv
    · exact hkQ v hv
    · rw [c.mem_trivOn.1 ha.2 v hv, one_pow]; exact one_mem _

end Comps

end QuaternionKernel.Abelian2
