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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Planes.Block
public import TernaryKernel.Quaternion.Embed.Global

/-!
# Universality of binary hermitian forms over a local field

Over a local field `F`, every nondegenerate binary hermitian form `c₁ N(x) + c₂ N(y)` over
`F[√-δ]` represents every element of `F`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib

open CoreLib Subgroup
open Full.Embed (IsNorm Rep IndexTwo isNorm_sq not_isNorm_mul rep_of_isNorm rep_of_isNorm_mul
  ne_zero_of_not_isSquare isNorm_of_isSquare ordHom prin e2)
open Full.Local (LField ord ord_mul ord_π π π_ne_zero Sm)

variable {F : Type} [Field F] [CharZero F] {δ : ℕ}

/-- `c` is a norm from `F[√-δ]`. -/
def Nm (F : Type) [Field F] (δ : ℕ) (c : F) : Prop := IsNorm (-(δ : F)) c

theorem nm_nq (x : QA F δ) : Nm F δ (nq x) := ⟨x.re, x.im, by simp [nq]⟩

theorem Nm.ex {c : F} (h : Nm F δ c) : ∃ x : QA F δ, nq x = c := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨⟨x, y⟩, by simp [nq]⟩

theorem nm_iff {c : F} : Nm F δ c ↔ ∃ x : QA F δ, nq x = c := ⟨Nm.ex, fun ⟨x, h⟩ => h ▸ nm_nq x⟩

theorem nm_sq (c : F) : Nm F δ (c ^ 2) := isNorm_sq _ c
theorem nm_one : Nm F δ 1 := ⟨1, 0, by ring⟩
theorem Nm.mul {c d : F} (h : Nm F δ c) (h' : Nm F δ d) : Nm F δ (c * d) := IsNorm.mul h h'
theorem Nm.inv {c : F} (hc : c ≠ 0) (h : Nm F δ c) : Nm F δ c⁻¹ := IsNorm.inv hc h

/-- A nonsquare unit of a local field. -/
theorem exists_nonsq_unit [LField F] : ∃ u : F, u ≠ 0 ∧ ord u = 0 ∧ ¬ IsSquare u := by
  set k := e2 F + 1 with hk
  have hk1 : 1 ≤ k := by omega
  have hfin := Full.Embed.relIndex_prin_units (F := F) hk1
  have hU : (ordHom F).ker.map (powMonoidHom 2) ≤ (ordHom F).ker := by
    rintro _ ⟨g, hg, rfl⟩; exact pow_mem hg 2
  have hinj : prin F k ⊓ (powMonoidHom 2 : Fˣ →* Fˣ).ker = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨hg, hg2⟩
    rcases Full.Embed.eq_or_eq_of_sq hg2 with rfl | rfl
    · exact one_mem _
    · have := (Full.Embed.mem_prin hk1).1 hg
      have h3 : Sm (e2 F + 1) (2 : F) := by
        have := Sm.neg this
        convert this using 2 <;> push_cast [hk] <;> ring
      rw [Full.Embed.e2_eq] at h3; exact absurd h3 (Full.Local.not_sm_ord_succ two_ne_zero)
  have hM : (prin F k).map (powMonoidHom 2) ≤ prin F k := by
    rw [Full.Embed.map_prin (by omega)]; exact Full.Embed.prin_anti (by omega)
  have hcard : 1 < Nat.card ((ordHom F).ker ⊓ (powMonoidHom 2 : Fˣ →* Fˣ).ker : Subgroup Fˣ) := by
    have : Finite ((ordHom F).ker ⊓ (powMonoidHom 2 : Fˣ →* Fˣ).ker : Subgroup Fˣ) := by
      refine Set.Finite.to_subtype ((Set.toFinite ({1, -1} : Set Fˣ)).subset ?_)
      exact fun g hg => Full.Embed.eq_or_eq_of_sq hg.2
    rw [Finite.one_lt_card_iff_nontrivial]
    refine ⟨⟨⟨-1, ?_, ?_⟩, 1, fun h => ?_⟩⟩
    · exact Full.Embed.mem_ordHom_ker.2 (Full.Local.vl_eq_one_iff.2 ⟨by simp, by simp⟩)
    · change (-1 : Fˣ) ^ 2 = 1; simp
    · have : ((-1 : Fˣ) : F) = 1 := congrArg (fun g => ((g.1 : Fˣ) : F)) h
      norm_num at this
  have hidx := Full.Embed.relIndex_endo_inj _ (Full.Embed.prin_le k) hfin hU hM hinj
  have hne : ¬ (ordHom F).ker ≤ (ordHom F).ker.map (powMonoidHom 2) := fun h => by
    rw [relIndex_eq_one.2 h] at hidx
    have := Nat.eq_one_of_mul_eq_one_right hidx.symm
    omega
  obtain ⟨u, hu, hu'⟩ := IsConcreteLE.not_le_iff_exists.1 hne
  obtain ⟨h0, ho⟩ := Full.Local.vl_eq_one_iff.1 (Full.Embed.mem_ordHom_ker.1 hu)
  refine ⟨u, h0, ho, ?_⟩
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
  have hr2 : r ^ 2 = u := by rw [hr, sq]
  refine hu' ⟨Units.mk0 r hr0, Full.Embed.mem_ordHom_ker.2 (Full.Local.unit_of_sq ?_), ?_⟩
  · rw [Units.val_mk0, hr2]; exact Full.Embed.mem_ordHom_ker.1 hu
  · exact Units.ext (by simpa using hr2)

theorem even_ord_of_sq [LField F] {x : F} (hx : x ≠ 0) (h : IsSquare x) : Even (ord x) := by
  obtain ⟨r, rfl⟩ := h
  rw [ord_mul (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hx)]
  exact ⟨_, rfl⟩

/-- A square class outside `{1, c}`. -/
theorem exists_third [LField F] {c : F} (hc : c ≠ 0) :
    ∃ d : F, d ≠ 0 ∧ ¬ IsSquare d ∧ ¬ IsSquare (c * d) := by
  have hπ : ¬ IsSquare (π F) := fun h => by
    have := even_ord_of_sq π_ne_zero h
    rw [ord_π] at this; exact absurd this (by decide)
  by_cases he : Even (ord c)
  · refine ⟨π F, π_ne_zero, hπ, fun h => ?_⟩
    have := even_ord_of_sq (mul_ne_zero hc π_ne_zero) h
    rw [ord_mul hc π_ne_zero, ord_π] at this
    rw [Int.even_add_one] at this
    exact this he
  · obtain ⟨u, hu, ho, hs⟩ := exists_nonsq_unit (F := F)
    refine ⟨u, hu, hs, fun h => he ?_⟩
    have := even_ord_of_sq (mul_ne_zero hc hu) h
    rwa [ord_mul hc hu, ho, add_zero] at this

/-- A nonsquare `f` such that `c` is a norm from `F(√f)`. -/
theorem exists_aux [LField F] {c : F} (hc : ¬ IsSquare c) :
    ∃ f : F, ¬ IsSquare f ∧ IsNorm f c := by
  have hc0 := ne_zero_of_not_isSquare hc
  obtain ⟨d, hd, h1, h2⟩ := exists_third hc0
  have key : ∀ f, f ≠ 0 → ¬ IsSquare f → IsNorm c f → ∃ f : F, ¬ IsSquare f ∧ IsNorm f c :=
    fun f hf hs h => ⟨f, hs, h.comm hf⟩
  by_cases e1 : IsNorm c c
  · exact key c hc0 hc e1
  by_cases e2 : IsNorm c d
  · exact key d hd h1 e2
  exact key (c * d) (mul_ne_zero hc0 hd) h2
    (Full.Embed.indexTwo_lfield.mul_of_not c c d hc0 hc0 hd e1 e2)

/-- The reduced norm of `(a, b)` is surjective. -/
theorem exists_nrd4 [LField F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (c : F) :
    ∃ w x y z : F, w ^ 2 - a * x ^ 2 - b * y ^ 2 + a * b * z ^ 2 = c := by
  have of_rep : ∀ f, Rep a b f → IsNorm f c →
      ∃ w x y z : F, w ^ 2 - a * x ^ 2 - b * y ^ 2 + a * b * z ^ 2 = c := by
    rintro f ⟨x, y, z, rfl⟩ ⟨u, v, rfl⟩
    exact ⟨u, v * x, v * y, v * z, by ring⟩
  by_cases hc : IsNorm a c
  · obtain ⟨w, x, rfl⟩ := hc
    exact ⟨w, x, 0, 0, by ring⟩
  by_cases hab : IsNorm a b
  · exact of_rep 1 (rep_of_isNorm ha hb hab 1) (isNorm_of_isSquare one_ne_zero ⟨1, by ring⟩ c)
  obtain ⟨f, hf, hfc⟩ := exists_aux (c := c) fun ⟨r, hr⟩ => hc ⟨r, 0, by rw [hr]; ring⟩
  obtain ⟨d, -, h1, h2⟩ := Full.Embed.indexTwo_lfield.exists_mid ha hb hab hf
  exact of_rep f ((rep_of_isNorm_mul ha h1).comm.rescale hb h2) hfc

/-- Every binary hermitian form is universal. -/
theorem exists_bin [LField F] (hδ : (δ : F) ≠ 0) {c₁ c₂ : F} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (c : F) : ∃ x y : QA F δ, c₁ * nq x + c₂ * nq y = c := by
  obtain ⟨w, x, y, z, h⟩ := exists_nrd4 (neg_ne_zero.2 hδ)
    (neg_ne_zero.2 (div_ne_zero h₂ h₁)) (c / c₁)
  refine ⟨⟨w, x⟩, ⟨y, z⟩, ?_⟩
  rw [eq_div_iff h₁] at h
  simp only [nq]
  rw [← h]; field_simp; ring

end PlaneLib
