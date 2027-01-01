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
/-! # The fundamental unit of a complex cubic field

A complex cubic field `L` has one real and one complex place. It is not Galois, its unit group
is `{±1} × ⟨ε⟩` for a unit `ε > 1` at the real place, `N(ε) = 1`, `ε` is not a square,
`log ε` is the regulator, and the regulator is bounded below by an absolute constant. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CountCover.En.FU

open NumberField InfinitePlace Module

variable {L : Type*} [Field L] [NumberField L]

/-- `L` is a complex cubic field. -/
def IsCC (L : Type*) [Field L] [NumberField L] : Prop :=
  finrank ℚ L = 3 ∧ 0 < nrComplexPlaces L

theorem IsCC.odd (h : IsCC L) : Odd (finrank ℚ L) := by rw [h.1]; decide

theorem IsCC.cards (h : IsCC L) : nrRealPlaces L = 1 ∧ nrComplexPlaces L = 1 := by
  have := card_add_two_mul_card_eq_rank L
  have := h.1; have := h.2; omega

theorem IsCC.card (h : IsCC L) : Fintype.card (InfinitePlace L) = 2 := by
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces, h.cards.1, h.cards.2]

theorem IsCC.rank (h : IsCC L) : Units.rank L = 1 := by rw [Units.rank, h.card]

theorem IsCC.not_isGalois (h : IsCC L) : ¬ IsGalois ℚ L := by
  intro _
  have := IsUnramifiedAtInfinitePlaces_of_odd_finrank (k := ℚ) h.odd
  have := IsUnramifiedAtInfinitePlaces.card_infinitePlace ℚ L
  rw [h.card, h.1, Fintype.card_unique] at this
  omega

theorem IsCC.exists_places (h : IsCC L) :
    ∃ v w : InfinitePlace L, IsReal v ∧ IsComplex w ∧ ∀ u, u = v ∨ u = w := by
  classical
  obtain ⟨⟨v, hv⟩⟩ : Nonempty {w : InfinitePlace L // IsReal w} :=
    Fintype.card_pos_iff.1 (show 0 < nrRealPlaces L by rw [h.cards.1]; omega)
  obtain ⟨⟨w, hw⟩⟩ : Nonempty {w : InfinitePlace L // IsComplex w} :=
    Fintype.card_pos_iff.1 h.2
  refine ⟨v, w, hv, hw, fun u => ?_⟩
  have hc : ({v, w} : Finset (InfinitePlace L)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair (ne_of_isReal_isComplex hv hw), h.card])
  have : u ∈ ({v, w} : Finset (InfinitePlace L)) := hc ▸ Finset.mem_univ u
  simpa using this

section Places

variable {v w : InfinitePlace L} (hv : IsReal v) (hw : IsComplex w) (hu : ∀ u, u = v ∨ u = w)
include hv hw hu

theorem univ_eq [DecidableEq (InfinitePlace L)] :
    (Finset.univ : Finset (InfinitePlace L)) = {v, w} := by
  ext u; simpa using hu u

theorem abs_norm_eq (x : L) : ((|Algebra.norm ℚ x| : ℚ) : ℝ) = v x * w x ^ 2 := by
  classical
  rw [← prod_eq_abs_norm, univ_eq hv hw hu, Finset.prod_pair (ne_of_isReal_isComplex hv hw),
    hv.mult_eq_one, hw.mult_eq_two, pow_one]

theorem norm_eq (h3 : finrank ℚ L = 3) (x : L) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = embedding_of_isReal hv x * w x ^ 2 := by
  classical
  set ψ := ComplexEmbedding.conjugate w.embedding
  have hψ : mk ψ = w := by rw [mk_conjugate_eq, mk_embedding]
  have hne := ne_of_isReal_isComplex hv hw
  have d1 : v.embedding ≠ w.embedding := fun e => hne (embedding_inj.1 e)
  have d2 : v.embedding ≠ ψ := fun e => hne (by rw [← hψ, ← e, mk_embedding])
  have d3 : w.embedding ≠ ψ := fun e =>
    isComplex_iff.1 hw (ComplexEmbedding.isReal_iff.2 e.symm)
  have hc : ({v.embedding, w.embedding, ψ} : Finset (L →+* ℂ)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_eq_three.2 ⟨_, _, _, d1, d2, d3, rfl⟩, Embeddings.card, h3])
  have e := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := L) ℂ (x := x)
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) (fun f => f x) (fun φ => φ x)
    (fun _ => by simp [RingHom.equivRatAlgHom_apply]), ← hc,
    Finset.prod_insert (by simp [d1, d2]), Finset.prod_pair d3,
    ← embedding_of_isReal_apply hv] at e
  rw [← norm_embedding_eq w]
  have e2 : w.embedding x * ψ x = ((‖w.embedding x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ψ, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e2, ← Complex.ofReal_mul] at e
  apply Complex.ofReal_injective
  rw [← e]; simp

theorem regulator_eq (h : IsCC L) (i : Fin (Units.rank L)) :
    Units.regulator L = |Real.log (v (Units.fundSystem L i))| := by
  classical
  have hne := ne_of_isReal_isComplex hv hw
  have hs : ∀ u : {u // u ≠ w}, u.1 = v := fun u => (hu u.1).resolve_right u.2
  have : Subsingleton {u // u ≠ w} := ⟨fun a b => Subtype.ext ((hs a).trans (hs b).symm)⟩
  have : Subsingleton (Fin (Units.rank L)) := by rw [h.rank]; infer_instance
  let e : {u // u ≠ w} ≃ Fin (Units.rank L) :=
    ⟨fun _ => i, fun _ => ⟨v, hne⟩, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  rw [Units.regulator_eq_det L w e, Matrix.det_eq_elem_of_subsingleton _ ⟨v, hne⟩]
  simp [e, hv.mult_eq_one]

end Places

theorem coe_neg (x : (𝓞 L)ˣ) : ((-x : (𝓞 L)ˣ) : L) = -(x : L) := by
  rw [← neg_one_mul, Units.coe_mul, Units.coe_neg_one]; simp

/-- Every unit is `± u ^ n`. -/
def Generates (u : (𝓞 L)ˣ) : Prop := ∀ x : (𝓞 L)ˣ, ∃ n : ℤ, x = u ^ n ∨ x = -(u ^ n)

theorem Generates.neg {u : (𝓞 L)ˣ} (h : Generates u) : Generates (-u) := by
  intro x
  obtain ⟨n, hn⟩ := h x
  refine ⟨n, ?_⟩
  rw [neg_eq_neg_one_mul u, mul_zpow]
  rcases Int.even_or_odd n with e | e
  · rw [e.neg_one_zpow, one_mul]; exact hn
  · rw [e.neg_one_zpow, neg_one_mul, neg_neg]; exact hn.symm

theorem Generates.inv {u : (𝓞 L)ˣ} (h : Generates u) : Generates u⁻¹ := by
  intro x
  obtain ⟨n, hn⟩ := h x
  exact ⟨-n, by rwa [inv_zpow', neg_neg]⟩

theorem IsCC.generates (h : IsCC L) (i : Fin (Units.rank L)) : Generates (Units.fundSystem L i) := by
  intro x
  obtain ⟨⟨ζ, f⟩, hx, -⟩ := Units.exist_unique_eq_mul_prod L x
  have : Subsingleton (Fin (Units.rank L)) := by rw [h.rank]; infer_instance
  have : Unique (Fin (Units.rank L)) := uniqueOfSubsingleton i
  simp only [Fintype.prod_unique, Subsingleton.elim (default : Fin (Units.rank L)) i] at hx
  refine ⟨f i, ?_⟩
  rcases Units.torsion_eq_one_or_neg_one_of_odd_finrank h.odd ζ with e | e
  · left; rw [hx, e, one_mul]
  · right; rw [hx, e, neg_one_mul]

theorem isSquare_unit {u : (𝓞 L)ˣ} (h : IsSquare (u : L)) : ∃ y : (𝓞 L)ˣ, u = y ^ 2 := by
  obtain ⟨y, hy⟩ := h
  have hi : IsIntegral ℤ y := IsIntegral.of_pow two_pos (by
    rw [sq, ← hy]; exact (u : 𝓞 L).isIntegral_coe)
  let y' : 𝓞 L := ⟨y, hi⟩
  have e : (u : 𝓞 L) = y' * y' := RingOfIntegers.ext hy
  have hy' : IsUnit y' := isUnit_of_mul_isUnit_left (e ▸ u.isUnit)
  exact ⟨hy'.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, sq]; exact e)⟩

theorem abs_real {v : InfinitePlace L} (hv : IsReal v) (x : L) :
    |embedding_of_isReal hv x| = v x := norm_embedding_of_isReal hv x

/-- **The fundamental unit of a complex cubic field.** -/
theorem IsCC.exists_fundUnit (h : IsCC L) :
    ∃ (v : InfinitePlace L) (hv : IsReal v) (ε : (𝓞 L)ˣ),
      1 < embedding_of_isReal hv ε ∧ Generates ε ∧ Algebra.norm ℚ (ε : L) = 1 ∧
      ¬ IsSquare (ε : L) ∧ Real.log (embedding_of_isReal hv ε) = Units.regulator L ∧
      ∀ x : (𝓞 L)ˣ, 0 < embedding_of_isReal hv x → ∃ n : ℤ, x = ε ^ n := by
  obtain ⟨v, w, hv, hw, hu⟩ := h.exists_places
  let i : Fin (Units.rank L) := ⟨0, by rw [h.rank]; omega⟩
  set φ := embedding_of_isReal hv with hφ
  have hR := regulator_eq hv hw hu h i
  have hR0 := Units.regulator_pos L
  obtain ⟨ε, hgen, hε, hlog⟩ : ∃ ε : (𝓞 L)ˣ, Generates ε ∧ 1 < φ ε ∧
      Real.log (φ ε) = Units.regulator L := by
    have g0 := h.generates i
    generalize Units.fundSystem L i = u at hR g0
    obtain ⟨u1, g1, p1, l1⟩ : ∃ u1 : (𝓞 L)ˣ, Generates u1 ∧ 0 < φ u1 ∧
        |Real.log (φ u1)| = Units.regulator L := by
      rw [← abs_real hv, Real.log_abs] at hR
      rcases lt_or_gt_of_ne ((map_ne_zero φ).2 (Units.coe_ne_zero u)) with n | p
      · exact ⟨-u, g0.neg, by rw [coe_neg, map_neg]; linarith, by
          rw [coe_neg, map_neg, Real.log_neg_eq_log, hR]⟩
      · exact ⟨u, g0, p, hR.symm⟩
    rcases le_or_gt 0 (Real.log (φ u1)) with l | l
    · rw [abs_of_nonneg l] at l1
      exact ⟨u1, g1, (Real.log_pos_iff p1.le).1 (l1 ▸ hR0), l1⟩
    · rw [abs_of_neg l] at l1
      have : φ ((u1⁻¹ : (𝓞 L)ˣ) : L) = (φ u1)⁻¹ := by simp
      refine ⟨u1⁻¹, g1.inv, ?_, by rw [this, Real.log_inv, l1]⟩
      rw [← Real.log_pos_iff (by rw [this]; positivity), this, Real.log_inv, l1]; exact hR0
  have hε0 : 0 < φ ε := one_pos.trans hε
  have hz : ∀ n : ℤ, φ ((ε ^ n : (𝓞 L)ˣ) : L) = φ ε ^ n := fun n => by
    rw [Units.coe_zpow, map_zpow₀]
  have hpos : ∀ x : (𝓞 L)ˣ, 0 < φ x → ∃ n : ℤ, x = ε ^ n := by
    intro x hx
    obtain ⟨n, e | e⟩ := hgen x
    · exact ⟨n, e⟩
    · rw [e, coe_neg, map_neg, hz] at hx
      linarith [zpow_pos hε0 n]
  refine ⟨v, hv, ε, hε, hgen, ?_, ?_, hlog, hpos⟩
  · have n1 := norm_eq hv hw hu h.1 (ε : L)
    have n0 : (0 : ℝ) < ((Algebra.norm ℚ (ε : L) : ℚ) : ℝ) := by
      rw [n1]; have := Units.pos_at_place ε w; positivity
    have n2 := Units.norm L ε
    rwa [abs_of_pos (by exact_mod_cast n0)] at n2
  · intro hs
    obtain ⟨y, hy⟩ := isSquare_unit hs
    have hy' : ∃ n : ℤ, ε = ε ^ (2 * n) := by
      obtain ⟨n, e | e⟩ := hgen y <;> refine ⟨n, ?_⟩ <;>
        rw [mul_comm, zpow_mul, zpow_two, ← sq] <;> nth_rw 1 [hy] <;> rw [e]
      rw [neg_sq]
    obtain ⟨n, hn⟩ := hy'
    have h2 : φ ε ^ (1 : ℤ) = φ ε ^ (2 * n) := by rw [zpow_one, ← hz, ← hn]
    have := zpow_right_injective₀ hε0 hε.ne' h2
    omega

/-- A uniform lower bound for the regulator of complex cubic fields. -/
theorem IsCC.regulator_ge (h : IsCC L) : Real.log (5 / 4) ≤ Units.regulator L := by
  obtain ⟨v, hv, ε, hε, -, -, -, hlog, -⟩ := h.exists_fundUnit
  obtain ⟨v', w, hv', hw, hu⟩ := h.exists_places
  obtain rfl : v = v' := (hu v).resolve_right (ne_of_isReal_isComplex hv hw)
  rw [← hlog]
  refine Real.log_le_log (by norm_num) ?_
  set a := embedding_of_isReal hv ε with ha
  have hva : v ε = a := by rw [← abs_real hv, abs_of_pos (one_pos.trans hε)]
  have p1 := abs_norm_eq hv hw hu (ε : L)
  rw [Units.norm, hva] at p1
  push_cast at p1
  have hne : (ε : 𝓞 L) - 1 ≠ 0 := by
    intro e
    have : (ε : L) = 1 := by
      rw [← Units.coe_coe, sub_eq_zero.1 e]; rfl
    rw [ha, this, map_one] at hε; exact lt_irrefl _ hε
  have p2 := abs_norm_eq hv hw hu ((ε : L) - 1)
  have n1 : (1 : ℝ) ≤ ((|Algebra.norm ℚ ((ε : L) - 1)| : ℚ) : ℝ) := by
    have : (1 : ℤ) ≤ |Algebra.norm ℤ ((ε : 𝓞 L) - 1)| :=
      Int.one_le_abs (Algebra.norm_ne_zero_iff.2 hne)
    have e : ((ε : L) - 1) = (((ε : 𝓞 L) - 1 : 𝓞 L) : L) := by simp
    rw [e, ← Algebra.coe_norm_int]
    exact_mod_cast this
  have d1 : v ((ε : L) - 1) = a - 1 := by
    rw [← abs_real hv, map_sub, map_one, abs_of_pos (by linarith)]
  have d2 : w ((ε : L) - 1) ≤ 2 := by
    have w1 : w ε ≤ 1 := by
      have := Units.pos_at_place ε w
      by_contra c; push Not at c
      nlinarith
    rw [← norm_embedding_eq] at w1 ⊢
    rw [map_sub, map_one]
    have := norm_sub_le (w.embedding ε) 1
    rw [norm_one] at this; linarith
  rw [p2, d1] at n1
  have d3 : w ((ε : L) - 1) ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (apply_nonneg w _) d2 2; linarith
  nlinarith

end CountCover.En.FU
end
