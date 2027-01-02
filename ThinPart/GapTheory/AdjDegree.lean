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

public import ThinPart.GapTheory.AdjWitness
public import ThinPart.GapTheory.ArithDegree

@[expose] public section

set_option linter.all false

/-!
# The thin part in large degree
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace GapTheory

open Matrix Finset MeasureTheory ThinPart Shared NumberField Real
open scoped Classical ENNReal

variable {A : Amb} {P : Arith A}

/-- Conjugation of a rational representation at an embedding. -/
noncomputable def embConj {Γ k : Type} [Group Γ] [CommRing k] {n : ℕ} (ρ : Γ →* Mat n k)
    (e : k →+* ℂ) (b : (Mat n ℂ)ˣ) : Γ →* Mat n ℂ where
  toFun g := (b : Mat n ℂ) * (ρ g).map e * ((b⁻¹ : (Mat n ℂ)ˣ) : Mat n ℂ)
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Matrix.map_mul, mul_assoc, Units.inv_mul_cancel_left]

theorem trace_embConj {Γ k : Type} [Group Γ] [CommRing k] {n : ℕ} (ρ : Γ →* Mat n k)
    (e : k →+* ℂ) (b : (Mat n ℂ)ˣ) (g : Γ) : (embConj ρ e b g).trace = e (ρ g).trace :=
  (trace_units_conj b _).trans (OrbitGeom.trace_map' _ _)

/-- A representation with unitary values. -/
def toUG {Γ : Type*} [Group Γ] {n : ℕ} (ρ : Γ →* Mat n ℂ) (h : ∀ g, ρ g ∈ UG n) : Γ →* UG n where
  toFun g := ⟨ρ g, h g⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' g h := Subtype.ext (map_mul ρ g h)

/-- The integral traces of the rational model. -/
noncomputable def arithTrace (r : Rat P) (S : Finset (P.k →+* ℂ)) (b : (P.k →+* ℂ) → (Mat P.D ℂ)ˣ)
    (hb : ∀ g, ∀ e ∉ S, ((b e : Mat P.D ℂ) * (r.σ g).map e * ((b e)⁻¹ : (Mat P.D ℂ)ˣ) :
      Mat P.D ℂ) ∈ Matrix.unitaryGroup (Fin P.D) ℂ) : ArithTrace P.k P.Γ P.D where
  tr g := ⟨(r.σ g).trace, r.integral g⟩
  S := S.image InfinitePlace.mk
  unitary w hw := by
    have : w.embedding ∉ S := fun h => hw (mem_image.2 ⟨_, h, InfinitePlace.mk_embedding w⟩)
    exact ⟨toUG (embConj r.σ _ (b _)) fun g => hb g _ this, trace_embConj r.σ _ _⟩

theorem sum_mult_image_le {k : Type} [Field k] [NumberField k] (S : Finset (k →+* ℂ)) :
    ∑ w ∈ S.image InfinitePlace.mk, InfinitePlace.mult w ≤ 2 * S.card := by
  refine (sum_le_card_nsmul _ _ 2 fun w _ => ?_).trans ?_
  · unfold InfinitePlace.mult; split_ifs <;> simp
  · rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ card_image_le

/-- The degree bound for a fixed dimension `D`. -/
theorem degree_of_dim (A : Amb) {C s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hpl : ∀ P : Arith A,
      ∃ (S : Finset (P.k →+* ℂ)) (b : (P.k →+* ℂ) → (Mat P.D ℂ)ˣ), (S.card : ℝ) ≤ s ∧
        ∀ (a : Mat P.D P.k) (g : A.G), P.Realizes a g →
          (∀ e ∉ S, ((b e : Mat P.D ℂ) * a.map e * ((b e)⁻¹ : (Mat P.D ℂ)ˣ) : Mat P.D ℂ) ∈
            Matrix.unitaryGroup (Fin P.D) ℂ) ∧
          ∀ e (x : A.G), ‖e a.trace‖ ≤ exp (C + (if e ∈ S then C else 0) * A.disp g x))
    (D : ℕ) : ∃ η c C' D₀ : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ C' ∧
      ∀ (P : Arith A) (_ : Rat P), P.D = D → P.deg ≤ D₀ ∨
        P.meas (P.thin (η * P.deg)) ≤ ENNReal.ofReal (C' * exp (-c * P.deg)) * P.vol := by
  obtain ⟨C₀, δ, hC₀, hδ, H⟩ := reductionC A ((lawFor D).len + 1)
  set K := gapConst D (2 * s) C C with hKdef
  have hK : 0 ≤ K := gapConst_nonneg _ (by positivity) _ _
  set J := lawDim D (D * D) with hJdef
  set η := 1 / (4 * (K + 1) * (J + 1) * C₀) with hηdef
  have hη : 0 < η := by positivity
  have hη' : η * (4 * (K + 1) * (J + 1) * C₀) = 1 := one_div_mul_cancel (by positivity)
  refine ⟨η, δ * η, C₀, max (2 * K + 1) (1 / η), hη, by positivity, hC₀.le, ?_⟩
  rintro P r rfl
  refine or_iff_not_imp_left.2 fun hd => ?_
  rw [not_le, max_lt_iff] at hd
  obtain ⟨hd1, hd2⟩ := hd
  have hd0 : 0 < P.deg := lt_of_le_of_lt (by positivity) hd1
  have hL : 1 ≤ η * P.deg := by rw [div_lt_iff₀ hη] at hd2; linarith
  have hL0 : 0 ≤ η * P.deg := by positivity
  obtain ⟨S, b, hS, hSb⟩ := hpl P
  let T := arithTrace r S b fun g => (hSb _ _ ⟨r.aut g, r.real_eq g⟩).1
  have hT : ((∑ w ∈ T.S, InfinitePlace.mult w : ℕ) : ℝ) ≤ 2 * s := by
    have : ((∑ w ∈ T.S, InfinitePlace.mult w : ℕ) : ℝ) ≤ 2 * S.card := by
      exact_mod_cast sum_mult_image_le S
    linarith
  have htr : ∀ g, traceLinearMap (Fin P.D) P.k P.k (r.σ g) = RingHom.id P.k (T.tr g) :=
    fun _ => rfl
  have hwit := T.exists_defect_ne r.σ _ _ htr (exists_defect_ne_rat r P.D)
  have hempty : r.good ((lawFor P.D).len + 1) (C₀ * (η * P.deg + η * P.deg)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    let := A.pdist
    have := countable_lat P.toLat
    have : NbhdMeas A.G := NbhdMeas.of_continuous (continuous_dst A)
    have hle : P.deg ≤ K * (1 + J * (C₀ * (η * P.deg + η * P.deg))) :=
      T.degree_le_of_env_eq_top (dB := P.D * P.D) (c₀ := C) (c₁ := C)
        (fun g x y => dst_mul_left (g : A.G) x y) r.σ (by simp [Module.finrank_matrix]) _ _ htr
        hwit hT (by positivity) x (fun w _ g => by
          rw [← InfinitePlace.norm_embedding_eq]
          refine ((hSb _ _ ⟨r.aut g, r.real_eq g⟩).2 _ x).trans (exp_le_exp.2 ?_)
          have : 0 ≤ A.disp g x := (OrbitGeom.opLen A.c).len_nonneg _
          change _ ≤ C + C * A.disp g x
          split_ifs
          · exact le_rfl
          · nlinarith) hx
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have h2 : K * J * C₀ * η ≤ 1 / 4 := by
      have hpos : 0 ≤ C₀ * η := by positivity
      have : K * J ≤ (K + 1) * (J + 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hpos]
    have h3 := mul_le_mul_of_nonneg_right h2 hd0.le
    have h4 : K * (1 + J * (C₀ * (η * P.deg + η * P.deg))) =
        K + 2 * (K * J * C₀ * η * P.deg) := by ring
    linarith
  have := H P r _ _ hL0 hL
  rw [hempty, show P.meas ∅ = 0 from measure_empty, zero_add] at this
  rwa [show -(δ * η) * P.deg = -δ * (η * P.deg) by ring]

/-- **Large degree.** -/
theorem degreeC (A : Amb) (hpl : PlacesC A) : DegreeC A := by
  obtain ⟨C, s, hC, hs, hpl⟩ := hpl
  choose η c C' D₀ hη hc hC' H using degree_of_dim A hC hs hpl
  let I := range (A.n + 1)
  have hI : I.Nonempty := nonempty_range_iff.2 (Nat.succ_ne_zero _)
  let η₀ := I.inf' hI η
  let c₀ := I.inf' hI c
  let C₁ := ∑ D ∈ I, C' D
  let E := ∑ D ∈ I, |D₀ D|
  have hη₀ : 0 < η₀ := (lt_inf'_iff _).2 fun D _ => hη D
  have hc₀ : 0 < c₀ := (lt_inf'_iff _).2 fun D _ => hc D
  have hC₁ : 0 ≤ C₁ := sum_nonneg fun D _ => hC' D
  refine ⟨η₀, c₀, C₁, E, hη₀, hc₀, hC₁, fun P r => or_iff_not_imp_left.2 fun hd => ?_⟩
  have hD : P.D ∈ I := mem_range.2 (Nat.lt_succ_of_le (dim_le_n P))
  have hd' : D₀ P.D < P.deg := (le_abs_self _).trans_lt
    ((single_le_sum (f := fun D => |D₀ D|) (fun _ _ => abs_nonneg _) hD).trans_lt (not_le.1 hd))
  have hdeg : 0 ≤ P.deg := Nat.cast_nonneg _
  refine le_trans (measure_mono ?_) (((H P.D P r rfl).resolve_left (not_le.2 hd')).trans ?_)
  · rintro x ⟨g, hg, hx⟩
    exact ⟨g, hg, hx.trans (mul_le_mul_of_nonneg_right (inf'_le η hD) hdeg)⟩
  · gcongr
    · exact single_le_sum (fun D _ => hC' D) hD
    · exact inf'_le c hD

end GapTheory
