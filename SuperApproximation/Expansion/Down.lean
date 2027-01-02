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

public import SuperApproximation.Expansion.Transfer
public import SuperApproximation.Expansion.Shrink

/-!
# Passing down to a finite index subgroup

`gap_down`: a uniform gap on finite quotients of `Γ` gives a uniform gap on the images of a
finite index subgroup `Δ`, following Abért and Elek (arXiv 1005.3188).
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open SuperApproximation Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- A finite set meeting every right coset of a finite index subgroup. -/
theorem exists_cover {Γ : Type*} [Group Γ] (Δ : Subgroup Γ) [Δ.FiniteIndex] :
    ∃ R : Finset Γ, ∀ g : Γ, ∃ r ∈ R, g * r⁻¹ ∈ Δ := by
  classical
  have : Fintype (Γ ⧸ Δ.normalCore) := Fintype.ofFinite _
  refine ⟨univ.image fun x : Γ ⧸ Δ.normalCore => x.out, fun g =>
    ⟨(g : Γ ⧸ Δ.normalCore).out, mem_image_of_mem _ (mem_univ _), ?_⟩⟩
  have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : Γ ⧸ Δ.normalCore))
  have := Δ.normalCore_normal.conj_mem _ h (g : Γ ⧸ Δ.normalCore).out
  refine Δ.normalCore_le ?_
  convert this using 1; group

section
variable {G H : Type} [Fintype G] [Group G] [DecidableEq G] [Fintype H] [Group H]
  [DecidableEq H]

theorem ind_image {j : H →* G} (hj : Function.Injective j) (A : Finset H) (x : H) :
    ind (A.image j) (j x) = ind A x := by simp [ind, hj.eq_iff]

theorem sh_ind_image {j : H →* G} (hj : Function.Injective j) (s : H) (A : Finset H) :
    sh (j s) (ind (A.image j)) = sh s (ind A) := by
  rw [sh_ind, sh_ind, out, out]
  congr 1
  symm
  refine Fintype.sum_of_injective j hj _ _ (fun y hy => ?_) fun x => ?_
  · exact ite_eq_right fun h => hy (by obtain ⟨x, -, rfl⟩ := mem_image.1 h.1; exact ⟨x, rfl⟩)
  · simp [← map_mul, hj.eq_iff]

/-- The union of the translates of `A` by the elements of `R`. -/
def sat {Γ : Type} (R : Finset Γ) (φ : Γ → G) (A : Finset G) : Finset G :=
  {x | ∃ r ∈ R, φ r * x ∈ A}

theorem mem_sat {Γ : Type} {R : Finset Γ} {φ : Γ → G} {A : Finset G} {x : G} :
    x ∈ sat R φ A ↔ ∃ r ∈ R, φ r * x ∈ A := by simp [sat]

theorem card_sat_le {Γ : Type} (R : Finset Γ) (φ : Γ → G) (A : Finset G) :
    #(sat R φ A) ≤ #R * #A := by
  classical
  refine (card_le_card (t := R.biUnion fun r => A.image ((φ r)⁻¹ * ·)) fun x hx => ?_).trans
    (card_biUnion_le.trans ?_)
  · obtain ⟨r, hr, h⟩ := mem_sat.1 hx
    exact mem_biUnion.2 ⟨r, hr, mem_image.2 ⟨_, h, by simp⟩⟩
  · rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ _ => card_image_le

theorem le_card_sat {Γ : Type} {R : Finset Γ} (hR : R.Nonempty) (φ : Γ → G) (A : Finset G) :
    #A ≤ #(sat R φ A) := by
  obtain ⟨r, hr⟩ := hR
  exact card_le_card_of_injOn ((φ r)⁻¹ * ·) (fun x hx => mem_sat.2 ⟨r, hr, by simpa using hx⟩)
    (mul_right_injective _).injOn

theorem sh_sat_le {Γ : Type} {R : Finset Γ} (φ : Γ → G) (A : Finset G) (s : G)
    (p : Γ → Γ) (d : Γ → G) (hp : ∀ r ∈ R, p r ∈ R)
    (hd : ∀ r ∈ R, d r * φ r = φ (p r) * s) :
    sh s (ind (sat R φ A)) ≤ ∑ r ∈ R, sh (d r) (ind A) := by
  simp only [sh_ind, ← mul_sum]
  gcongr
  have e : ∀ r, out (d r) A =
      ∑ x, if φ r * x ∈ A ∧ d r * (φ r * x) ∉ A then (1 : ℝ) else 0 := fun r =>
    (sum_mul_left' (φ r) fun y => if y ∈ A ∧ d r * y ∉ A then (1 : ℝ) else 0).symm
  simp only [e]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hnn : ∀ r ∈ R, (0 : ℝ) ≤ if φ r * x ∈ A ∧ d r * (φ r * x) ∉ A then 1 else 0 :=
    fun _ _ => by split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨r, hr, hx⟩ := mem_sat.1 h.1
    refine le_trans ?_ (single_le_sum hnn hr)
    have : d r * (φ r * x) ∉ A := by
      rw [← mul_assoc, hd r hr, mul_assoc]
      exact fun h' => h.2 (mem_sat.2 ⟨_, hp r hr, h'⟩)
    rw [ite_eq_left ⟨hx, this⟩]
  · exact sum_nonneg hnn

end

/-- A gap passes down to a finite index subgroup, uniformly over finite quotients. -/
theorem gap_down {Γ Δ : Type} [Group Γ] [Group Δ] {Ω : Finset Γ} {S : Finset Δ}
    (hΩ : Ω.Nonempty) (hS : S.Nonempty) (hgen : Subgroup.closure (S : Set Δ) = ⊤)
    (ι : Δ →* Γ) [ι.range.FiniteIndex] {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (G H : Type) [Fintype G] [Group G] [DecidableEq G]
      [Fintype H] [Group H] [DecidableEq H] (φ : Γ →* G) (ψ : Δ →* H) (j : H →* G),
      Function.Surjective ψ → Function.Injective j →
      j.comp ψ = φ.comp ι → Gap (push Ω φ) c → Gap (push S ψ) c' := by
  classical
  obtain ⟨R, hR⟩ := exists_cover ι.range
  have hRne : R.Nonempty := let ⟨r, hr, _⟩ := hR 1; ⟨r, hr⟩
  have hcoc : ∀ s r : Γ, ∃ q ∈ R, ∃ d : Δ, ι d * r = q * s := fun s r => by
    obtain ⟨q, hq, h⟩ := hR (r * s⁻¹)
    obtain ⟨d, hd⟩ := ι.range.inv_mem h
    exact ⟨q, hq, d, by rw [hd]; group⟩
  choose p hp d hd using hcoc
  obtain ⟨K, hK, hKD⟩ := exists_en_le S (Ω ×ˢ R) (fun t => d t.1 t.2) fun g _ => hgen ▸ Subgroup.mem_top g
  have hΩ0 : (0 : ℝ) < #Ω := Nat.cast_pos.2 hΩ.card_pos
  have hS0 : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  have hk : (1 : ℝ) ≤ #R := Nat.one_le_cast.2 hRne.card_pos
  set a := c * #Ω / (K + 1) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨c', hc', hall⟩ := expand_all hk ha0
  refine ⟨(c' / (2 * #S)) ^ 2 / 8, by positivity, ?_⟩
  intro G H _ _ _ _ _ _ φ ψ j hψ hj hcomp hgap
  have hjψ : ∀ s, j (ψ s) = φ (ι s) := fun s => DFunLike.congr_fun hcomp s
  refine gap_of_en_ind hS hc'.le (hall (ψ := ψ) ?_ ?_)
  · rw [← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 hψ]
  intro A hA
  set U := sat R φ (A.image j) with hU
  have hcard : #(A.image j) = #A := card_image_of_injective _ hj
  have h1 : #U ≤ #R * #A := hcard ▸ card_sat_le R φ (A.image j)
  have h2 : (#A : ℝ) ≤ #U := Nat.cast_le.2 (hcard ▸ le_card_sat hRne φ (A.image j))
  have h3 : Fintype.card H ≤ Fintype.card G := Fintype.card_le_of_injective j hj
  have h4 : 2 * #U ≤ Fintype.card G := by
    have : 2 * #R * #A ≤ Fintype.card H := by exact_mod_cast hA
    rw [mul_assoc] at this
    omega
  have h5 := en_ind_of_gap hΩ hc.le hgap h4
  have h6 : en Ω φ (ind U) ≤ en (Ω ×ˢ R) (fun t => ψ (d t.1 t.2)) (ind A) := by
    rw [en, en, sum_product]
    refine sum_le_sum fun s hs => ?_
    refine (sh_sat_le φ (A.image j) (φ s) (p s) (fun r => φ (ι (d s r))) (fun r _ => hp s r)
      fun r _ => by rw [← map_mul, hd, map_mul]).trans (le_of_eq ?_)
    exact sum_congr rfl fun r _ => by rw [← hjψ, sh_ind_image hj]
  have h7 := hKD H ψ (ind A)
  have hE := en_nonneg S ψ (ind A)
  have h8 : c * #Ω * #A ≤ c * #Ω * #U := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [ha, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- A finite index subgroup of `⟨Ω⟩` has a valid finite generating set. -/
theorem exists_valid_gen {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (hV : Shared.Valid q₀ Ω)
    {Δ : Subgroup (GL (Fin d) ℚ)} (hle : Δ ≤ gen Ω)
    (hidx : (Δ.subgroupOf (gen Ω)).FiniteIndex) :
    ∃ Ω' : Finset (GL (Fin d) ℚ), Shared.Valid q₀ Ω' ∧ gen Ω' = Δ := by
  classical
  obtain ⟨T, -, hT⟩ := (Δ.subgroupOf (gen Ω)).exists_finset_card_le_mul closure_gens
  let f : Δ.subgroupOf (gen Ω) →* GL (Fin d) ℚ := (gen Ω).subtype.comp (Subgroup.subtype _)
  have hf : f.range = Δ := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.subgroupOf_map_subtype,
      inf_eq_left.2 hle]
  have hmem : ∀ t, f t ∈ Δ := fun t => hf.le ⟨t, rfl⟩
  refine ⟨T.image f ∪ T.image fun t => (f t)⁻¹, ⟨hV.1, fun g hg => ?_, fun g hg => ?_⟩, ?_⟩
  · rcases mem_union.1 hg with hg | hg <;> obtain ⟨t, -, rfl⟩ := mem_image.1 hg
    · exact gen_le hV.2.1 (hle (hmem t))
    · exact gen_le hV.2.1 (hle (Δ.inv_mem (hmem t)))
  · rcases mem_union.1 hg with hg | hg <;> obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    · exact mem_union_right _ (mem_image_of_mem _ ht)
    · rw [inv_inv]; exact mem_union_left _ (mem_image_of_mem _ ht)
  · refine le_antisymm ((Subgroup.closure_le _).2 fun g hg => ?_) ?_
    · rcases mem_union.1 hg with hg | hg <;> obtain ⟨t, -, rfl⟩ := mem_image.1 hg
      · exact hmem t
      · exact Δ.inv_mem (hmem t)
    · refine hf.ge.trans ?_
      rw [MonoidHom.range_eq_map, ← hT, MonoidHom.map_closure]
      exact Subgroup.closure_mono fun g ⟨t, ht, e⟩ =>
        e ▸ mem_coe.2 (mem_union_left _ (mem_image_of_mem f ht))

/-- Super-approximation passes down to a finite index subgroup. -/
theorem transferDown : Shared.TransferDownC := by
  intro q₀ d Ω hV
  refine ⟨fun Δ hle hidx => exists_valid_gen hV hle hidx, fun Ω' ⟨_, hΩ', _⟩ ⟨hle, hidx⟩ H => ?_⟩
  obtain ⟨-, hΩ, -⟩ := hV
  have := finiteIndex_range hle hidx
  rcases Ω'.eq_empty_or_nonempty with rfl | hne'
  · exact superApprox_empty
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · rw [gen_empty, le_bot_iff] at hle
    exact superApprox_of_finite hΩ' (by rw [hle]; infer_instance)
  obtain ⟨c, hc, H⟩ := exists_gap_of_superApprox hΩ hne H
  obtain ⟨c', hc', H'⟩ := gap_down (gens_nonempty hne) (gens_nonempty hne') closure_gens
    (Subgroup.inclusion hle) hc
  exact superApprox_of_gap hΩ' hne' hc' fun q _ hq =>
    H' _ _ _ _ _ (proj_surjective hΩ' hq) (qincl_injective hΩ hΩ' hle hq)
      (qincl_comp hΩ hΩ' hle hq) (H q hq)

end

end Expansion
