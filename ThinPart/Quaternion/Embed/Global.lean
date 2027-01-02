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

public import ThinPart.Quaternion.Embed.Hasse
public import ThinPart.Quaternion.Embed.Bridge

@[expose] public section

set_option linter.all false

/-!
# The local-global principle for embedding a quadratic extension into a quaternion algebra

J. Voight, *Quaternion algebras*, Proposition 14.6.7. The algebra `(a, b)` splits over `K(√f)`
because it splits at every place of `K(√f)`. Local solutions are carried to `K(√f)` through
global elements in the same local square class, which avoids maps between completions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Embed

open Subgroup NumberField InfinitePlace IsDedekindDomain
open GapTheory.QF.Squares (Pl SplitAt SplitInf Above QE QF scE rtE rtE_mul toQ val_ne_zero IntAt)
open GapTheory.QF.Local (emb vl Sm LField exists_near vl_lt_iff_sm sm_ord exists_sqrt_of_vl_lt)

/-! ### Changing representatives -/

section Repr

variable {L : Type*} [Field L]

theorem isNorm_of_isSquare_mul {a b c : L} (hc : c ≠ 0) (h : IsNorm a c)
    (hs : IsSquare (b * c)) : IsNorm a b := by
  obtain ⟨s, hs⟩ := hs
  have := (isNorm_sq a s).mul (h.inv hc)
  rwa [sq, ← hs, mul_inv_cancel_right₀ hc] at this

theorem isNorm_left_of_isSquare_mul {a a' b : L} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : IsNorm a b) (hs : IsSquare (a' * a)) : IsNorm a' b := by
  obtain ⟨s, hs⟩ := hs
  have hs0 : s ≠ 0 := fun h0 => mul_ne_zero ha' ha (by rw [hs, h0, mul_zero])
  have ht : s / a ≠ 0 := div_ne_zero hs0 ha
  have heq : a' = a * (s / a) ^ 2 := by
    field_simp; linear_combination hs
  obtain ⟨x, y, rfl⟩ := h
  refine ⟨x, y / (s / a), ?_⟩
  rw [heq]; generalize s / a = t at ht; field_simp

end Repr

/-! ### Approximation -/

section Near

variable {F : Type} [Field F] [LField F]

/-- The depth at which the square class of `d` is constant. -/
def dpt (d : F) : ℤ := GapTheory.QF.Local.ord (4 * d) + 1

theorem isSquare_mul_of_sm {c d : F} (hd : d ≠ 0) (h : Sm (dpt d) (c - d)) :
    c ≠ 0 ∧ IsSquare (d * c) := by
  have h4 : (4 : F) ≠ 0 := by norm_num
  have h4d := mul_ne_zero h4 hd
  have hlt : vl (c - d) < vl (4 * d) := (vl_lt_iff_sm h4d).2 h
  have hlt' : vl (c - d) < vl d := hlt.trans_le (by
    rw [map_mul]
    exact mul_le_of_le_one_left' (by simpa using (Sm.natCast (F := F) 4).le_one))
  refine ⟨fun h0 => by simp [h0] at hlt', ?_⟩
  rw [GapTheory.QF.Local.isSquare_iff_exists_sqrt]
  refine exists_sqrt_of_vl_lt (y := d) ?_
  have he : vl c = vl d := Valuation.map_eq_of_sub_lt _ hlt'
  rw [show d * c - d ^ 2 = d * (c - d) by ring, map_mul, map_mul vl 4, map_mul vl d c, he,
    mul_left_comm, ← map_mul vl 4]
  exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.2 (GapTheory.QF.Local.vl_ne_zero hd))

theorem sm_sq_sub {k m : ℤ} {x x' : F} (hkm : m ≤ k) (hx : Sm m x) (h : Sm k (x' - x)) :
    Sm (k + m) (x' ^ 2 - x ^ 2) := by
  rw [show x' ^ 2 - x ^ 2 = (x' - x) * ((x' - x) + 2 * x) by ring]
  exact h.mul ((h.mono hkm).add (Sm.two.mul' hx (by omega)))

end Near

variable {K : Type} [Field K] [NumberField K]

/-- `b` lies in the square class at `v` of a global norm from `K(√a)`. -/
def NearN (v : Pl K) (a b : K) : Prop :=
  ∃ x y : K, nrm a x y ≠ 0 ∧ SplitAt v (b * nrm a x y)

theorem emb_nrm (v : Pl K) (a x y : K) : emb v (nrm a x y) = nrm (emb v a) (emb v x) (emb v y) := by
  simp [nrm]

theorem NearN.isNorm {v : Pl K} {a b : K} (hb : b ≠ 0) (h : NearN v a b) :
    IsNorm (emb v a) (emb v b) := by
  obtain ⟨x, y, hc, hs⟩ := h
  have := (splitAt_iff (mul_ne_zero hb hc)).1 hs
  rw [map_mul] at this
  exact isNorm_of_isSquare_mul (emb_ne_zero v hc) (IsNorm.map _ ⟨x, y, rfl⟩) this

theorem nearN_of_isNorm {v : Pl K} {a b : K} (hb : b ≠ 0)
    (h : IsNorm (emb v a) (emb v b)) : NearN v a b := by
  obtain ⟨X, Y, hXY⟩ := h
  set A := emb v a
  set B := emb v b
  obtain ⟨m, hm0, hA, hX, hY⟩ : ∃ m : ℤ, m ≤ 0 ∧ Sm m A ∧ Sm m X ∧ Sm m Y :=
    ⟨min 0 (min (GapTheory.QF.Local.ord A) (min (GapTheory.QF.Local.ord X) (GapTheory.QF.Local.ord Y))),
      min_le_left _ _, (sm_ord A).mono (by omega), (sm_ord X).mono (by omega),
      (sm_ord Y).mono (by omega)⟩
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, m ≤ k ∧ dpt B ≤ k + 2 * m :=
    ⟨max m (dpt B - 2 * m), le_max_left _ _, by omega⟩
  obtain ⟨x, hx⟩ := exists_near v X k
  obtain ⟨y, hy⟩ := exists_near v Y k
  have hs : Sm (dpt B) (emb v (nrm a x y) - B) := by
    rw [emb_nrm, show nrm A (emb v x) (emb v y) - B =
      (emb v x ^ 2 - X ^ 2) - A * (emb v y ^ 2 - Y ^ 2) by rw [hXY, nrm]; ring]
    exact ((sm_sq_sub hk hX hx).mono (by omega)).sub
      (hA.mul' (sm_sq_sub hk hY hy) (by omega))
  obtain ⟨hc, hsq⟩ := isSquare_mul_of_sm (emb_ne_zero v hb) hs
  have hc' : nrm a x y ≠ 0 := fun h0 => hc (by rw [h0, map_zero])
  exact ⟨x, y, hc', (splitAt_iff (mul_ne_zero hb hc')).2 (by rwa [map_mul])⟩

theorem exists_near_class (v : Pl K) {c : Kv' v} (hc : c ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ IsSquare (emb v d * c) := by
  obtain ⟨d, hd⟩ := exists_near v c (dpt c)
  obtain ⟨h0, hsq⟩ := isSquare_mul_of_sm hc hd
  exact ⟨d, fun h => h0 (by rw [h, map_zero]), mul_comm c _ ▸ hsq⟩

/-! ### Transfer to `K(√f)` -/

section Ext

variable {f : K} [Fact (¬ IsSquare f)] {P : Pl (QE f)} {v : Pl K}

theorem above_under (P : Pl (QE f)) : Above P (P.under (𝓞 K)) := fun _ => Iff.rfl

theorem val_le_above (hP : Above P v) {x y : K} (hy : y ≠ 0) :
    P.valuation (QE f) (scE x) ≤ P.valuation (QE f) (scE y) ↔
      v.valuation K x ≤ v.valuation K y := by
  have := hP.intAt_iff (x / y)
  rwa [IntAt, IntAt, show (scE (x / y) : QE f) = scE x / scE y from map_div₀ _ _ _, map_div₀,
    map_div₀, div_le_one₀ (zero_lt_iff.2 (val_ne_zero v hy)),
    div_le_one₀ (zero_lt_iff.2 (val_ne_zero P (GapTheory.QF.Squares.scE_ne_zero hy)))] at this

theorem val_lt_above (hP : Above P v) {x y : K} (hy : y ≠ 0) :
    P.valuation (QE f) (scE x) < P.valuation (QE f) (scE y) ↔
      v.valuation K x < v.valuation K y := by
  rw [← not_le, ← not_le]
  by_cases hx : x = 0
  · simp [hx, val_ne_zero v hy, val_ne_zero P (GapTheory.QF.Squares.scE_ne_zero (F := f) hy)]
  · rw [val_le_above hP hx]

theorem splitAt_above (hP : Above P v) {x : K} (h : SplitAt v x) :
    SplitAt P (scE x : QE f) := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨scE r, GapTheory.QF.Squares.scE_ne_zero hr, ?_⟩
  have := (val_lt_above hP (mul_ne_zero (by norm_num) (mul_ne_zero hr hr))).2 h
  simpa [map_ofNat] using this

theorem NearN.above (hP : Above P v) {a b : K} (h : NearN v a b) :
    NearN P (scE a : QE f) (scE b) := by
  obtain ⟨x, y, hc, hs⟩ := h
  have he : (scE (nrm a x y) : QE f) = nrm (scE a) (scE x) (scE y) := by simp [nrm]
  refine ⟨scE x, scE y, he ▸ GapTheory.QF.Squares.scE_ne_zero hc, ?_⟩
  rw [← he, ← GapTheory.QF.Squares.scE_mul]
  exact splitAt_above hP hs

theorem rtE_sq : rtE f ^ 2 = scE f := by rw [sq, rtE_mul]

/-- Local solvability at a finite place of `K(√f)`. -/
theorem isNorm_above {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (P : Pl (QE f))
    (h : ¬ IsNorm (emb (P.under (𝓞 K)) a) (emb _ b) → ¬ IsSquare (emb (P.under (𝓞 K)) f)) :
    IsNorm (emb P (scE a)) (emb P (scE b)) := by
  have hP := above_under P
  have hf : f ≠ 0 := GapTheory.QF.Squares.F_ne_zero
  have up' : ∀ {c d : K}, d ≠ 0 → IsNorm (emb (P.under (𝓞 K)) c) (emb _ d) →
      IsNorm (emb P (scE c)) (emb P (scE d)) := fun hd H =>
    ((nearN_of_isNorm hd H).above hP).isNorm (GapTheory.QF.Squares.scE_ne_zero hd)
  by_cases hab : IsNorm (emb (P.under (𝓞 K)) a) (emb _ b)
  · exact up' hb hab
  obtain ⟨c, hc, h1, h2⟩ := indexTwo_lfield.exists_mid (emb_ne_zero _ ha) (emb_ne_zero _ hb)
    hab (h hab)
  obtain ⟨d, hd, hdc⟩ := exists_near_class _ hc
  have hd' := emb_ne_zero (P.under (𝓞 K)) hd
  have g1 := up' (c := d) (mul_ne_zero ha hf) (by
    rw [map_mul]; exact isNorm_left_of_isSquare_mul hc hd' h1 hdc)
  have g2 := up' (c := a) (mul_ne_zero hb hd) (by
    rw [map_mul]
    refine isNorm_of_isSquare_mul (mul_ne_zero (emb_ne_zero _ hb) hc) h2 ?_
    rw [mul_mul_mul_comm]; exact (IsSquare.mul_self _).mul hdc)
  simp only [map_mul] at g1 g2
  have nz : ∀ {x : K}, x ≠ 0 → emb P (scE x) ≠ 0 := fun hx =>
    emb_ne_zero P (GapTheory.QF.Squares.scE_ne_zero hx)
  have hr : Rep (emb P (scE a)) (emb P (scE b)) (emb P (scE f)) :=
    (rep_of_isNorm_mul (nz ha) g1).comm.rescale (nz hb) g2
  exact hr.isNorm (RingHom.id _) (nz ha) (nz hf) (s := emb P (rtE f)) (by rw [← map_pow, rtE_sq]; rfl)

/-- Local solvability at an infinite place of `K(√f)`. -/
theorem splitInf_above {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (W : InfinitePlace (QE f))
    (h : ∀ hw : (W.comap (algebraMap K (QE f))).IsReal,
      embedding_of_isReal hw a < 0 → embedding_of_isReal hw b < 0 →
      embedding_of_isReal hw f < 0) :
    SplitInf W (scE a) ∨ SplitInf W (scE b) := by
  by_contra! H
  have hW := isReal_of_not_splitInf H.1
  have hw : (W.comap (algebraMap K (QE f))).IsReal := hW.comap _
  have key : ∀ x : K, embedding_of_isReal hw x = embedding_of_isReal hW (scE x) := fun x => by
    rw [← re_eq, ← re_eq, comap_embedding_of_isReal _ hw]; rfl
  have := h hw (key a ▸ neg_of_not_splitInf hW (GapTheory.QF.Squares.scE_ne_zero ha) H.1)
    (key b ▸ neg_of_not_splitInf hW (GapTheory.QF.Squares.scE_ne_zero hb) H.2)
  rw [key, ← rtE_sq, map_pow] at this
  exact absurd this (not_lt.2 (sq_nonneg _))

end Ext

/-- **Embedding criterion.** If no place at which `(a, b)` ramifies splits in `K(√f)`, then `f`
is the square of a pure quaternion of `(a, b)`. -/
theorem rep_of_forall_place {a b f : K} (ha : a ≠ 0) (hb : b ≠ 0) (hf : ¬ IsSquare f)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      ¬ IsNorm (algebraMap K (v.adicCompletion K) a) (algebraMap K _ b) →
      ¬ IsSquare (algebraMap K (v.adicCompletion K) f))
    (hinf : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      embedding_of_isReal hw a < 0 → embedding_of_isReal hw b < 0 →
      embedding_of_isReal hw f < 0) : Rep a b f := by
  have : Fact (¬ IsSquare f) := ⟨hf⟩
  have H : IsNorm (scE a : QE f) (scE b) := by
    refine isNorm_of_forall_lnm (GapTheory.QF.Squares.scE_ne_zero ha) (GapTheory.QF.Squares.scE_ne_zero hb) ?_
    rintro (P | W)
    · exact mem_lnmF.2 (isNorm_above ha hb P (hfin _))
    · exact mem_lnmI.2 (splitInf_above ha hb W (hinf _))
  exact rep_of_isNorm_quadraticAlgebra ha hb (H.map (toQ (F := f)).toRingEquiv.toRingHom)

end GapTheory.QF.Embed

end
