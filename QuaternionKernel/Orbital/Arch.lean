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

public import QuaternionKernel.Orbital.Elem

/-!
# Archimedean behaviour: splitting and the window read off the trace
-/

@[expose] public section

open NumberField NumberField.InfinitePlace Module ComplexConjugate

namespace QuaternionKernel.Orbital

noncomputable section

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [_root_.Algebra k L]

omit [NumberField k] [NumberField L] in
/-- An embedding of `L` at `v` that extends the chosen embedding below. -/
theorem exists_ext (v : InfinitePlace L) :
    ∃ φ : L →+* ℂ, mk φ = v ∧ ∀ a : k, φ (algebraMap k L a) = (under k v).embedding a := by
  have h : mk (v.embedding.comp (algebraMap k L)) = under k v := by
    rw [under, ← comap_mk, mk_embedding]
  rcases embedding_mk_eq (v.embedding.comp (algebraMap k L)) with e | e
  · exact ⟨v.embedding, mk_embedding v, fun a => by rw [← h, e]; rfl⟩
  · exact ⟨ComplexEmbedding.conjugate v.embedding, by rw [mk_conjugate_eq, mk_embedding],
      fun a => by rw [← h, e]; rfl⟩

namespace Quad

variable (Q : Quad k L) {F : k} {r : L}

include Q in
theorem moved_of_isComplex {v : InfinitePlace L} (hv : (under k v).IsComplex) :
    Q.conj v ≠ v := fun h =>
  not_isReal_iff_isComplex.2 hv ((Q.conj_eq_iff v).1 h).isReal

/-- Above a real place, `L = k(√F)` is ramified exactly when `F < 0`. -/
theorem conj_eq_iff_neg (hF : ¬ IsSquare F) (hr : r ^ 2 = algebraMap k L F)
    {v : InfinitePlace L} (hv : (under k v).IsReal) :
    Q.conj v = v ↔ embedding_of_isReal hv F < 0 := by
  have hσ := Q.σ_root hF hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hr
    exact hF ⟨0, by rw [hr, mul_zero]⟩
  have hne : Q.σ r ≠ r := by
    rw [hσ]; intro h; exact hr0 (by linear_combination -h / 2)
  have hcomp := comap_embedding_of_isReal (algebraMap k L) hv
  have hsq : v.embedding r ^ 2 = (embedding_of_isReal hv F : ℂ) := by
    rw [embedding_of_isReal_apply, ← map_pow, hr]
    exact (RingHom.congr_fun hcomp F).symm
  have hreal : ComplexEmbedding.IsReal (v.embedding.comp (algebraMap k L)) := by
    rw [← hcomp]; exact isReal_iff.1 hv
  have hF0 : embedding_of_isReal hv F ≠ 0 := by
    intro h0
    rw [h0] at hsq
    exact hr0 (by simpa using hsq)
  have him : (v.embedding r).im = 0 ↔ 0 < embedding_of_isReal hv F := by
    have h1 := congrArg Complex.re hsq
    have h2 := congrArg Complex.im hsq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
    constructor
    · intro h
      rw [h] at h1
      exact lt_of_le_of_ne (by linarith [mul_self_nonneg (v.embedding r).re]) hF0.symm
    · intro h
      have : (v.embedding r).re * (v.embedding r).im = 0 := by linarith
      refine (mul_eq_zero.1 this).resolve_left fun h' => ?_
      rw [h'] at h1
      linarith [mul_self_nonneg (v.embedding r).im]
  rw [conj_eq_iff, isRamified_iff, ← not_isReal_iff_isComplex, isReal_iff]
  refine ⟨fun h => ?_, fun h => ⟨fun h' => ?_, hv⟩⟩
  · refine lt_of_le_of_ne (not_lt.1 fun hp => h.1 ?_) hF0
    rw [ComplexEmbedding.isReal_iff]
    ext x
    obtain ⟨a, b, rfl⟩ := Q.exists_coords hne x
    have hc : ∀ a : k, conj (v.embedding (algebraMap k L a)) = v.embedding (algebraMap k L a) :=
      fun a => RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) a
    have hcr : conj (v.embedding r) = v.embedding r := Complex.conj_eq_iff_im.2 (him.2 hp)
    simp only [ComplexEmbedding.conjugate_coe_eq, map_add, map_mul, hc, hcr]
  · have := him.1 (Complex.conj_eq_iff_im.1
      (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 h') r))
    linarith

/-- The indexing of the split places by a prescribed type `ι` over the places of `k`. -/
def splitOf {ι : Type} (w : ι → InfinitePlace k) (hw : Function.Injective w)
    (h : ∀ v, Q.conj v ≠ v ↔ under k v ∈ Set.range w) : Split Q ι where
  pl i := above L (w i)
  moved i := (h _).2 ⟨i, (under_above _).symm⟩
  inj i j e := hw (by simpa only [under_above] using e)
  cover v hv := let ⟨i, hi⟩ := (h v).1 hv; ⟨i, (under_above _).trans hi⟩

theorem under_splitOf {ι : Type} (w : ι → InfinitePlace k) (hw : Function.Injective w)
    (h : ∀ v, Q.conj v ≠ v ↔ under k v ∈ Set.range w) (i : ι) :
    under k ((Q.splitOf w hw h).pl i) = w i := under_above _

end Quad

/-- `|lg x|` read off any root of `Z² - (tr x) Z + 1` at the place below. -/
theorem Split.abs_lg_of_root {Q : Quad k L} {ι : Type} (S : Split Q ι) {x : L}
    (hx : x * Q.σ x = 1) (i : ι) {P : ℝ → Prop}
    (h : ∀ τ : ℂ, τ ^ 2 - (under k (S.pl i)).embedding (Q.tr x) * τ + 1 = 0 →
      P |2 * Real.log ‖τ‖|) : P |S.lg x i| := by
  obtain ⟨φ, hφ, he⟩ := exists_ext (k := k) (S.pl i)
  have := h (φ x) (by
    have := congrArg φ (Q.sq_eq hx)
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, he] using this)
  rwa [Split.lg, ← hφ, apply]

/-- The same when only roots of modulus at least one are controlled. -/
theorem Split.abs_lg_of_root' {Q : Quad k L} {ι : Type} (S : Split Q ι) {x : L}
    (hx : x * Q.σ x = 1) (i : ι) {P : ℝ → Prop}
    (h : ∀ τ : ℂ, τ ^ 2 - (under k (S.pl i)).embedding (Q.tr x) * τ + 1 = 0 → 1 ≤ ‖τ‖ →
      P (2 * Real.log ‖τ‖)) : P |S.lg x i| := by
  refine S.abs_lg_of_root hx i (P := P) fun τ hτ => ?_
  have hτ0 : τ ≠ 0 := by rintro rfl; norm_num at hτ
  have hn : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  rcases le_total 1 ‖τ‖ with h1 | h1
  · rw [abs_of_nonneg (mul_nonneg zero_le_two (Real.log_nonneg h1))]; exact h τ hτ h1
  · have := h τ⁻¹ (by field_simp; linear_combination hτ)
      (by rw [norm_inv]; exact (one_le_inv₀ hn).2 h1)
    rw [norm_inv, Real.log_inv, mul_neg] at this
    rwa [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two (Real.log_nonpos hn.le h1))]

/-- Reversing the orientation at chosen coordinates. -/
def Split.flip {Q : Quad k L} {ι : Type} (S : Split Q ι) (s : ι → Bool) : Split Q ι where
  pl i := if s i then Q.conj (S.pl i) else S.pl i
  moved i := by
    split_ifs
    · rw [Q.conj_conj]; exact (S.moved i).symm
    · exact S.moved i
  inj i j e := S.inj (by
    have key : ∀ i, under k (if s i then Q.conj (S.pl i) else S.pl i) = under k (S.pl i) :=
      fun i => by split_ifs <;> simp
    simpa only [key] using e)
  cover v hv := let ⟨i, hi⟩ := S.cover v hv; ⟨i, by split_ifs <;> simpa using hi⟩

theorem Split.lg_flip {Q : Quad k L} {ι : Type} (S : Split Q ι) (s : ι → Bool) {x : L}
    (hx : x * Q.σ x = 1) (i : ι) : (S.flip s).lg x i = if s i then -S.lg x i else S.lg x i := by
  simp only [Split.lg, Split.flip]
  split_ifs
  · rw [Q.conj_apply_of_norm hx, Real.log_inv, mul_neg]
  · rfl

end

end QuaternionKernel.Orbital
