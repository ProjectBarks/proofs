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

/-! # Lemma 3: from invariant characters to central quotients -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Detect

open scoped Topology

/-- The inclusion `ℚ/ℤ → ℝ/ℤ`. -/
noncomputable def ratCircle : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)

theorem ratCircle_eq_zero {q : AddCircle (1 : ℚ)} (h : ratCircle q = 0) : q = 0 := by
  induction q using QuotientAddGroup.induction_on with | H q => ?_
  change ((q : ℝ) : AddCircle (1 : ℝ)) = 0 at h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h
  refine (AddCircle.coe_eq_zero_iff _).2 ⟨n, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hn ⊢
  exact_mod_cast hn

/-- Characters to `ℝ/ℤ` separate the points of an abelian group. -/
theorem exists_char {G : Type} [CommGroup G] {a : G} (ha : a ≠ 1) :
    ∃ χ : G → AddCircle (1 : ℝ), (∀ g h, χ (g * h) = χ g + χ h) ∧ χ a ≠ 0 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := Additive.ofMul a) ha
  let c' : Additive G →+ AddCircle (1 : ℚ) := c
  exact ⟨fun g => ratCircle (c' (Additive.ofMul g)), fun g h => by simp,
    fun h => hc (ratCircle_eq_zero h)⟩

/-- **Lemma 3.** If every continuous character of the normal subgroup `C` of `E` that is
invariant under conjugation by the elements `ι g` vanishes, then no nontrivial quotient of
`C` by a closed subgroup normal in `E` is central in `E`. -/
theorem eq_of_central {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : Subgroup E) (ι : G → E)
    (basisE : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U)
    (hyp : ∀ χ : C → AddCircle (1 : ℝ), Continuous χ → (∀ c d, χ (c * d) = χ c + χ d) →
      (∀ (g : G) (c d : C), (d : E) = ι g * c * (ι g)⁻¹ → χ d = χ c) → ∀ c, χ c = 0)
    {N : Subgroup E} (hle : N ≤ C) [hnorm : N.Normal] (hcl : IsClosed (N : Set E))
    (hcen : ∀ c ∈ C, ∀ e : E, e * c * e⁻¹ * c⁻¹ ∈ N) : N = C := by
  refine le_antisymm hle fun c₀ hc₀ => ?_
  by_contra hn
  -- an open subgroup `H` with `c₀ ∉ H ⊔ N`
  have hU : {e : E | c₀ * e⁻¹ ∉ N} ∈ 𝓝 (1 : E) :=
    (hcl.isOpen_compl.preimage (by fun_prop : Continuous fun e : E => c₀ * e⁻¹)).mem_nhds
      (by simpa using hn)
  obtain ⟨H, hH, hHU⟩ := basisE _ hU
  let M : Subgroup C := (N ⊔ H).subgroupOf C
  have hNM : ∀ c : C, (c : E) ∈ N → c ∈ M := fun c h => Subgroup.mem_sup_left h
  have hcomm : ∀ (e : E) (c d : C), (d : E) = e * c * e⁻¹ → d * c⁻¹ ∈ M :=
    fun e c d h => hNM _ (by simpa [h] using hcen c c.2 e)
  have hM : M.Normal := ⟨fun c hc e => by
    have := M.mul_mem (hcomm e c (e * c * e⁻¹) (by simp)) hc
    simpa using this⟩
  let _ : CommGroup (C ⧸ M) :=
    { (inferInstance : Group (C ⧸ M)) with
      mul_comm := fun a b => by
        induction a using QuotientGroup.induction_on with | H a => ?_
        induction b using QuotientGroup.induction_on with | H b => ?_
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have := hcomm b a (b * a * b⁻¹) (by simp)
        have h2 := hM.conj_mem _ this ((b * a)⁻¹)
        convert h2 using 1
        group }
  have hne : ((⟨c₀, hc₀⟩ : C) : C ⧸ M) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff]
    intro h
    obtain ⟨n, hn', e, he, hne⟩ := Subgroup.mem_sup_of_normal_left.1 (show c₀ ∈ N ⊔ H from h)
    exact hHU he (show c₀ * e⁻¹ ∈ N by rw [← hne]; simpa using hn')
  obtain ⟨χ, hχ, hχ0⟩ := exists_char hne
  have hopen : IsOpen (M : Set C) :=
    Subgroup.isOpen_mono (H₁ := H.subgroupOf C) (fun c h => Subgroup.mem_sup_right h)
      (hH.preimage continuous_subtype_val)
  have := QuotientGroup.discreteTopology hopen
  refine hχ0 (hyp (fun c => χ c)
    ((continuous_of_discreteTopology (f := χ)).comp QuotientGroup.continuous_mk)
    (fun c d => by simp [hχ]) (fun g c d h => ?_) ⟨c₀, hc₀⟩)
  have : (d : C ⧸ M) = c := by
    have := (QuotientGroup.eq_one_iff _).2 (hcomm _ c d h)
    rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at this
  simp [this]

end KernelCore.Detect
