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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Squares.Ext
public import ThinPart.Quaternion.Squares.Units
public import ThinPart.Quaternion.Squares.Descent

@[expose] public section

set_option linter.all false

/-!
# The rank of the norm-one `S`-units of `K(√F)`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped QuadraticAlgebra

namespace GapTheory.QF.Squares

open IsDedekindDomain NumberField InfinitePlace

variable {K : Type} [Field K] [NumberField K] {F : K}

/-- The infinite place `w` splits in `K(√F)`. -/
def SplitInf (w : InfinitePlace K) (F : K) : Prop := w.IsComplex ∨ 0 < (w.embedding F).re

/-- The number of infinite places splitting in `K(√F)`. -/
noncomputable def nInf (F : K) : ℕ := Nat.card {w : InfinitePlace K // SplitInf w F}

variable [Fact (¬ IsSquare F)]

/-- `√F` in `QE F`. -/
noncomputable def rtE (F : K) : QE F := ⟨rt F⟩

theorem rtE_mul : rtE F * rtE F = scE F := by
  apply toQ.injective
  rw [map_mul, toQ_sc]
  change rt F * rt F = _
  ext <;> simp

theorem cjE_rtE : cjE (rtE F) = -rtE F := by
  apply toQ.injective
  rw [toQ_cj, map_neg]
  change star (rt F) = -rt F
  ext <;> simp

/-- The conjugate infinite place. -/
noncomputable def cjW (W : InfinitePlace (QE F)) : InfinitePlace (QE F) :=
  W.comap (cjE (F := F)).toAlgHom.toRingHom

theorem cjW_apply (W : InfinitePlace (QE F)) (α : QE F) : cjW W α = W (cjE α) := rfl

theorem cjW_comap (W : InfinitePlace (QE F)) :
    (cjW W).comap (algebraMap K (QE F)) = W.comap (algebraMap K (QE F)) := by
  ext c
  change W (cjE (scE c)) = W (scE c)
  rw [cjE_sc]

theorem exists_above_inf (w : InfinitePlace K) :
    ∃ W : InfinitePlace (QE F), W.comap (algebraMap K (QE F)) = w := comap_surjective w

theorem cjW_ne {w : InfinitePlace K} {W : InfinitePlace (QE F)}
    (hW : W.comap (algebraMap K (QE F)) = w) (hs : SplitInf w F) : cjW W ≠ W := by
  intro e
  set φ := W.embedding
  set σ := φ.comp (algebraMap K (QE F)) with hσ
  set r := φ (rtE F) with hr
  have hrr : r * r = σ F := by
    rw [hr, ← map_mul, rtE_mul]; rfl
  have hr0 : r ≠ 0 := fun h => F_ne_zero (F := F) ((map_eq_zero σ).1 (by rw [← hrr, h, mul_zero]))
  have hw : mk σ = w := by rw [hσ, ← comap_mk, mk_embedding, hW]
  have e' : mk φ = mk (φ.comp (cjE (F := F)).toAlgHom.toRingHom) := by
    rw [← comap_mk, mk_embedding]; exact e.symm
  have hc : φ (cjE (rtE F)) = -r := by rw [cjE_rtE, map_neg]
  have hne : r ≠ -r := fun h => hr0 (by linear_combination h / 2)
  rcases mk_eq_iff.1 e' with h | h
  · exact hne ((DFunLike.congr_fun h (rtE F)).trans hc)
  · have hreal : ComplexEmbedding.IsReal σ := by
      rw [ComplexEmbedding.isReal_iff]
      ext1 c
      have := DFunLike.congr_fun h (scE c)
      change (starRingEnd ℂ) (φ (scE c)) = φ (cjE (scE c)) at this
      rw [cjE_sc] at this
      exact this
    have hconj : (starRingEnd ℂ) r = -r := (DFunLike.congr_fun h (rtE F)).trans hc
    rcases hs with hs | hs
    · exact not_isReal_iff_isComplex.2 hs ⟨σ, hreal, hw⟩
    · have hσe : σ = w.embedding := by
        rcases mk_eq_iff.1 (hw.trans (mk_embedding w).symm) with h' | h'
        · exact h'
        · rwa [ComplexEmbedding.isReal_iff.1 hreal] at h'
      have hre : r.re = 0 := by
        have := congrArg Complex.re hconj
        simp at this; linarith
      rw [← hσe, ← hrr, Complex.mul_re, hre] at hs
      nlinarith [mul_self_nonneg r.im]

/-! ### The logarithmic map -/

/-- A chosen place above `p`. -/
noncomputable def abv (F : K) [Fact (¬ IsSquare F)] (p : Pl K) : Pl (QE F) :=
  open scoped Classical in
  if h : SplitAt p F then (exists_split_above h).choose else (exists_above (F := F) p).choose

theorem abv_above (p : Pl K) : Above (abv F p) p := by
  unfold abv; split_ifs with h
  · exact (exists_split_above h).choose_spec.1
  · exact (exists_above (F := F) p).choose_spec

theorem abv_split {p : Pl K} (h : SplitAt p F) :
    ∃ δ : 𝓞 (QE F), δ ∈ (abv F p).asIdeal ∧ cj δ ∉ (abv F p).asIdeal := by
  unfold abv; rw [dite_eq_left h]; exact (exists_split_above h).choose_spec.2

/-- A chosen infinite place above `w`. -/
noncomputable def abvI (F : K) [Fact (¬ IsSquare F)] (w : InfinitePlace K) :
    InfinitePlace (QE F) := (exists_above_inf (F := F) w).choose

theorem abvI_comap (w : InfinitePlace K) : (abvI F w).comap (algebraMap K (QE F)) = w :=
  (exists_above_inf (F := F) w).choose_spec

theorem abvI_sc (w : InfinitePlace K) (c : K) : abvI F w (scE c) = w c :=
  comp_of_comap_eq (abvI_comap w) c

theorem toQ_ne_zero {α : QE F} (h : α ≠ 0) : toQ α ≠ 0 := fun e => h (toQ.injective e)

theorem nmE_ne_zero {α : QE F} (h : α ≠ 0) : nm (toQ α) ≠ 0 := nm_ne_zero (toQ_ne_zero h)

/-- `α / ᾱ` in `QE F`. -/
noncomputable def quoE (α : QE F) : QE F := ⟨quo (toQ α)⟩

theorem quoE_mul (α : QE F) (h : α ≠ 0) : quoE α * cjE α = α :=
  toQ.injective (quo_mul_star (nmE_ne_zero h))

theorem quoE_ne_zero {α : QE F} (h : α ≠ 0) : quoE α ≠ 0 := by
  intro e; have := quoE_mul α h; rw [e, zero_mul] at this; exact h this.symm

theorem quoE_add (α : QE F) : quoE α + cjE (quoE α) = scE (trq (toQ α)) := add_cjE _

theorem quoE_mul_cj {α : QE F} (h : α ≠ 0) : quoE α * cjE (quoE α) = 1 := by
  rw [mul_cjE]; change scE (nm (quo (toQ α))) = 1; rw [nm_quo (nmE_ne_zero h)]; exact map_one _

/-- Index set of the logarithmic map. -/
abbrev Idx (S : Finset (Pl K)) := S ⊕ InfinitePlace K

/-- A logarithmic absolute value of `QE F`. -/
noncomputable def lv {S : Finset (Pl K)} : Idx S → QE F → ℝ
  | .inl p, α => ord (abv F p.1) α
  | .inr w, α => wlog (abvI F w) α

variable {S : Finset (Pl K)}

theorem lv_mul (i : Idx S) {α β : QE F} (hα : α ≠ 0) (hβ : β ≠ 0) :
    lv i (α * β) = lv i α + lv i β := by
  rcases i with p | w
  · simp [lv, ord_mul _ hα hβ]
  · exact wlog_mul _ hα hβ

theorem lv_one (i : Idx S) : lv i (1 : QE F) = 0 := by
  rcases i with p | w <;> simp [lv, wlog]

/-- The logarithmic map. -/
noncomputable def lam (S : Finset (Pl K)) (α : QE F) : Idx S → ℝ :=
  fun i => lv i α - lv i (cjE α)

theorem lam_eq (i : Idx S) {α : QE F} (h : α ≠ 0) : lam S α i = lv i (quoE α) := by
  rw [lam, sub_eq_iff_eq_add, ← lv_mul i (quoE_ne_zero h) (cjE_ne_zero h), quoE_mul α h]

theorem lv_cj_quoE (i : Idx S) {α : QE F} (h : α ≠ 0) : lv i (cjE (quoE α)) = -lam S α i := by
  have := lv_mul i (quoE_ne_zero h) (cjE_ne_zero (quoE_ne_zero h))
  rw [quoE_mul_cj h, lv_one, ← lam_eq i h] at this
  linarith

theorem lam_mul {α β : QE F} (hα : α ≠ 0) (hβ : β ≠ 0) : lam S (α * β) = lam S α + lam S β := by
  ext i
  simp only [lam, map_mul, Pi.add_apply, lv_mul i hα hβ,
    lv_mul i (cjE_ne_zero hα) (cjE_ne_zero hβ)]; ring

theorem lam_cj (α : QE F) : lam S (cjE α) = -lam S α := by
  ext i; simp [lam, cjE_cjE]

theorem lam_sc (c : K) : lam S (scE c : QE F) = 0 := by ext i; simp [lam, cjE_sc]

theorem lam_one : lam S (1 : QE F) = 0 := by ext i; simp [lam]

theorem lam_rt : lam S ((rtE F) : QE F) = 0 := by
  ext i
  simp only [lam, cjE_rtE, Pi.zero_apply]
  rcases i with p | w
  · simp [lv]
  · simp only [lv, wlog]
    rw [show abvI F w (-rtE F) = abvI F w (rtE F) from map_neg_eq_map (abvI F w).1 _, sub_self]

theorem lam_inr (w : InfinitePlace K) (α : QE F) :
    lam S α (.inr w) = wlog (abvI F w) α - wlog (cjW (abvI F w)) α := by
  have : (cjW (abvI F w)).mult = (abvI F w).mult := by
    have : (cjW (abvI F w)).IsReal ↔ (abvI F w).IsReal :=
      isReal_comap_iff (f := (cjE (F := F)).toRingEquiv)
    by_cases h : (abvI F w).IsReal
    · rw [h.mult_eq_one, (this.2 h).mult_eq_one]
    · rw [(not_isReal_iff_isComplex.1 h).mult_eq_two,
        (not_isReal_iff_isComplex.1 (this.not.2 h)).mult_eq_two]
  simp only [lam, lv, wlog, this, cjW_apply]

end GapTheory.QF.Squares
