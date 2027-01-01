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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Subdirect products of copies of a nonabelian simple group

A finite family of surjections onto a nonabelian simple group `Φ` with pairwise distinct kernels is jointly surjective (Ribet's lemma). This replaces the appeal to the proof of Lubotzky-Segal, Proposition 7.1.3.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.NL

variable {C Φ : Type} [Group C] [Group Φ]

/-- In a nonabelian simple group the center is trivial. -/
theorem eq_one_of_commute [IsSimpleGroup Φ] (hΦ : ∃ a b : Φ, a * b ≠ b * a) {z : Φ}
    (hz : ∀ x : Φ, x * z = z * x) : z = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Φ) with h | h
  · have : z ∈ Subgroup.center Φ := Subgroup.mem_center_iff.2 hz
    rwa [h, Subgroup.mem_bot] at this
  · obtain ⟨a, b, hab⟩ := hΦ
    have : b ∈ Subgroup.center Φ := h ▸ Subgroup.mem_top b
    exact absurd (Subgroup.mem_center_iff.1 this a) hab

/-- The image of a normal subgroup under a surjection onto a simple group is trivial or
everything. -/
theorem image_dichotomy [IsSimpleGroup Φ] {f : C →* Φ} (hf : Function.Surjective f)
    (N : Subgroup C) [N.Normal] : (∀ c ∈ N, f c = 1) ∨ ∀ a : Φ, ∃ c ∈ N, f c = a := by
  have : (N.map f).Normal := Subgroup.Normal.map inferInstance f hf
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map f) with h | h
  · left
    intro c hc
    have : f c ∈ N.map f := ⟨c, hc, rfl⟩
    rwa [h, Subgroup.mem_bot] at this
  · right
    intro a
    have : a ∈ N.map f := h ▸ Subgroup.mem_top a
    exact this

/-- Two surjections onto a simple group, one kernel inside the other, differ by an
automorphism. -/
theorem exists_mulAut_of_ker_le [IsSimpleGroup Φ] {f g : C →* Φ}
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker ≤ g.ker) :
    ∃ α : MulAut Φ, ∀ c, g c = α (f c) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let β : Φ →* Φ := (QuotientGroup.lift f.ker g h).comp e.symm.toMonoidHom
  have hβ : ∀ c, β (f c) = g c := fun c => by
    have : e.symm (f c) = (c : C ⧸ f.ker) := e.symm_apply_eq.2 rfl
    simp [β, this]
  have hsurj : Function.Surjective β := fun a => by
    obtain ⟨c, rfl⟩ := hg a
    exact ⟨f c, hβ c⟩
  have hinj : Function.Injective β := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal β.ker with h' | h'
    · exact (MonoidHom.ker_eq_bot_iff β).1 h'
    · obtain ⟨a, ha⟩ := exists_ne (1 : Φ)
      obtain ⟨b, rfl⟩ := hsurj a
      exact absurd (show b ∈ β.ker from h' ▸ Subgroup.mem_top b) ha
  exact ⟨MulEquiv.ofBijective β ⟨hinj, hsurj⟩, fun c => (hβ c).symm⟩

theorem ker_eq_of_ker_le [IsSimpleGroup Φ] {f g : C →* Φ}
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker ≤ g.ker) :
    f.ker = g.ker := by
  obtain ⟨α, hα⟩ := exists_mulAut_of_ker_le hf hg h
  ext c
  simp [MonoidHom.mem_ker, hα]

theorem mulAut_ext {f : C →* Φ} (hf : Function.Surjective f) {α β : MulAut Φ}
    (h : ∀ c, α (f c) = β (f c)) : α = β := by
  ext a
  obtain ⟨c, rfl⟩ := hf a
  exact h c

/-- The joint homomorphism of a family. -/
def joint {J : Type} (f : J → C →* Φ) : C →* (J → Φ) := MonoidHom.pi f

@[simp] theorem joint_apply {J : Type} (f : J → C →* Φ) (c : C) (j : J) :
    joint f c j = f j c := rfl

section Ribet

variable [IsSimpleGroup Φ] (hΦ : ∃ a b : Φ, a * b ≠ b * a)
include hΦ

/-- If a normal subgroup `N` maps onto `Φ` under `g` and `N ⊓ ker f ≤ ker g`, then
`ker f ≤ ker g`. -/
theorem ker_le_of_inf_le {f g : C →* Φ} (N : Subgroup C) [N.Normal]
    (hN : ∀ a : Φ, ∃ c ∈ N, g c = a) (h : ∀ c ∈ N, f c = 1 → g c = 1) : f.ker ≤ g.ker := by
  intro d hd
  rw [MonoidHom.mem_ker] at hd ⊢
  refine eq_one_of_commute hΦ fun a => ?_
  obtain ⟨c, hc, rfl⟩ := hN a
  have hmem : c * d * c⁻¹ * d⁻¹ ∈ N := by
    have := mul_mem hc (Subgroup.Normal.conj_mem (H := N) c⁻¹ (inv_mem hc) d)
    simpa [mul_assoc] using this
  have := h _ hmem (by simp [hd])
  simp only [map_mul, map_inv] at this
  rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this

/-- One factor can be moved while finitely many others stay fixed. -/
theorem exists_isolate {J : Type} (f : J → C →* Φ) (hf : ∀ j, Function.Surjective (f j))
    (hker : Function.Injective fun j => (f j).ker) (j : J) (S : Finset J) (hj : j ∉ S) :
    ∃ c, (∀ i ∈ S, f i c = 1) ∧ f j c ≠ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := exists_ne (1 : Φ)
    obtain ⟨c, rfl⟩ := hf j a
    exact ⟨c, by simp, ha⟩
  | insert k S hk ih =>
    rw [Finset.mem_insert, not_or] at hj
    obtain ⟨c, hcS, hcj⟩ := ih hj.2
    let N : Subgroup C := ⨅ i ∈ S, (f i).ker
    have hN : ∀ x, x ∈ N ↔ ∀ i ∈ S, f i x = 1 := fun x => by simp [N]
    have : N.Normal := ⟨fun x hx g => (hN _).2 fun i hi => by simp [(hN x).1 hx i hi]⟩
    by_contra hcon
    push Not at hcon
    have hle : ∀ x ∈ N, f k x = 1 → f j x = 1 := fun x hx hxk =>
      hcon x fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hxk
        · exact (hN x).1 hx i hi
    have hfull : ∀ a : Φ, ∃ x ∈ N, f j x = a :=
      (image_dichotomy (hf j) N).resolve_left fun h => hcj (h c ((hN c).2 hcS))
    exact hj.1 (hker (ker_eq_of_ker_le (hf k) (hf j) (ker_le_of_inf_le hΦ N hfull hle))).symm

/-- **Ribet's lemma.** Finitely many surjections onto a nonabelian simple group with
distinct kernels are jointly surjective. -/
theorem joint_surjective {J : Type} [Finite J] (f : J → C →* Φ)
    (hf : ∀ j, Function.Surjective (f j))
    (hker : Function.Injective fun j => (f j).ker) : Function.Surjective (joint f) := by
  classical
  have := Fintype.ofFinite J
  have single : ∀ (j : J) (a : Φ), Pi.mulSingle j a ∈ (joint f).range := by
    intro j a
    obtain ⟨c, hcS, hcj⟩ := exists_isolate hΦ f hf hker j (Finset.univ.erase j) (by simp)
    let N : Subgroup C := ⨅ i ∈ Finset.univ.erase j, (f i).ker
    have hN : ∀ x, x ∈ N ↔ ∀ i ∈ Finset.univ.erase j, f i x = 1 := fun x => by simp [N]
    have : N.Normal := ⟨fun x hx g => (hN _).2 fun i hi => by simp [(hN x).1 hx i hi]⟩
    obtain ⟨d, hd, hdj⟩ :=
      (image_dichotomy (hf j) N).resolve_left (fun h => hcj (h c ((hN c).2 hcS))) a
    refine ⟨d, funext fun i => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [hdj]
    · rw [Pi.mulSingle_eq_of_ne hij]
      exact (hN d).1 hd i (by simp [hij])
  have all : ∀ (S : Finset J) (x : J → Φ), (fun i => if i ∈ S then x i else 1) ∈ (joint f).range := by
    intro S x
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by funext i; simp⟩
    | insert j S hj ih =>
      convert mul_mem (single j (x j)) ih using 1
      funext i
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]
  intro x
  simpa using all Finset.univ x

end Ribet

end LayerExclusion.NL
end
