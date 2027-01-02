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

public import ThinPart.Shared.Tm.Low

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open OrbitGeom.Tor (pure)
open scoped Classical

noncomputable section

open AddSubgroup MeasureTheory
open scoped Pointwise

/-- A maximal subset of `A` whose points are pairwise unrelated. -/
theorem exists_max_sep {α : Type} (R : α → α → Prop) (hR : ∀ a, R a a)
    (hs : ∀ a b, R a b → R b a) (A : Finset α) :
    ∃ P ⊆ A, (∀ a ∈ P, ∀ b ∈ P, R a b → a = b) ∧ ∀ a ∈ A, ∃ b ∈ P, R a b := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert a A ha ih =>
    obtain ⟨P, hPA, hP, hc⟩ := ih
    by_cases h : ∃ b ∈ P, R a b
    · exact ⟨P, hPA.trans (subset_insert _ _), hP, (forall_mem_insert _ _ _).2 ⟨h, hc⟩⟩
    · push Not at h
      refine ⟨insert a P, insert_subset_insert _ hPA, ?_,
        (forall_mem_insert _ _ _).2 ⟨⟨a, mem_insert_self _ _, hR a⟩, fun x hx => ?_⟩⟩
      · simp only [forall_mem_insert]
        exact ⟨⟨fun _ => trivial, fun b hb h' => absurd h' (h b hb)⟩, fun b hb =>
          ⟨fun h' => absurd (hs _ _ h') (h b hb), hP b hb⟩⟩
      · obtain ⟨b, hb, h'⟩ := hc x hx; exact ⟨b, mem_insert_of_mem hb, h'⟩

section
variable {κ J : Type} [Fintype κ] [Fintype J]

/-- Every vector is within distance `1` of a translate of a point of a finite grid. -/
theorem exists_net (C : κ → κ → ℝ) (hC : adet C ≠ 0) :
    ∃ A : Finset (κ → ℝ), ∀ y, ∃ g ∈ A, ∃ z, ‖y - g - rowE C z‖ ≤ 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (∑ i, ‖C i‖)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (sum_nonneg fun _ _ => norm_nonneg _) hm
  let a : (κ → ℝ) → κ → ℕ := fun c i => ⌊m * Int.fract (c i)⌋₊
  have ha : ∀ c i, a c i < m := fun c i => (Nat.floor_lt (by positivity)).2
    (by nlinarith [Int.fract_lt_one (c i)])
  let g : (κ → ℕ) → κ → ℝ := fun a => cmb C fun i => a i / m
  refine ⟨(Fintype.piFinset fun _ => range m).image g, fun y => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, cmb C c = y := ⟨_, cmb_rowInv hC y⟩
  refine ⟨g (a c), mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => mem_range.2 (ha c i)),
    fun i => ⌊c i⌋, ?_⟩
  have e : cmb C c - g (a c) - rowE C (fun i => ⌊c i⌋) =
      ∑ i, (Int.fract (c i) - a c i / m) • C i := by
    rw [rowE_app]
    simp only [g, cmb, ← sum_sub_distrib, ← sub_smul, Int.fract]
    exact sum_congr rfl fun i _ => by congr 1; ring
  rw [e]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g := fun i => (1 / m) * ‖C i‖)
    fun i _ => ?_) ?_)
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : (a c i : ℝ) ≤ m * Int.fract (c i) := Nat.floor_le (by positivity)
    have h2 : m * Int.fract (c i) < a c i + 1 := Nat.lt_floor_add_one _
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have : (a c i : ℝ) / m ≤ Int.fract (c i) := (div_le_iff₀' hm0).2 h1
      have : (0 : ℝ) < 1 / m := by positivity
      linarith
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀' hm0]; linarith
  · rw [← mul_sum, one_div_mul_eq_div, div_le_one hm0]; exact hm.le

/-- If translates of balls of radius `r` around the points of `P` cover space, the covolume is
at most `|P| (2r)^|κ|`. -/
theorem adet_le_of_cover {C : κ → κ → ℝ} (hC : adet C ≠ 0) (P : Finset (κ → ℝ)) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ y, ∃ p ∈ P, ∃ z, ‖y - p - rowE C z‖ ≤ r) :
    adet C ≤ P.card * (2 * r) ^ Fintype.card κ := by
  let b : Basis κ ℝ (κ → ℝ) := basisOfLinearIndependentOfCardEqFinrank' C
    (Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of C) (abs_ne_zero.1 hC))
    (finrank_fintype_fun_eq_card ℝ).symm
  have hb : ⇑b = C := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  let Λ := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : Countable Λ := by
    change Countable (Submodule.span ℤ (Set.range b)); infer_instance
  have hF := ZSpan.isAddFundamentalDomain' b volume
  set F := ZSpan.fundamentalDomain b
  have hmem : ∀ z, rowE C z ∈ Λ := fun z => by
    change _ ∈ Submodule.span ℤ (Set.range b)
    rw [hb, Submodule.mem_span_range_iff_exists_fun]; exact ⟨z, rfl⟩
  have key : volume F ≤ ENNReal.ofReal (P.card * (2 * r) ^ Fintype.card κ) := by
    calc volume F ≤ volume (⋃ p ∈ P, ⋃ l : Λ, (l +ᵥ Metric.closedBall p r) ∩ F) :=
          measure_mono fun y hy => by
            obtain ⟨p, hp, z, hz⟩ := h y
            simp only [Set.mem_iUnion]
            exact ⟨p, hp, ⟨_, hmem z⟩, ⟨y - rowE C z, by
              rw [Metric.mem_closedBall, dist_eq_norm, sub_right_comm]; exact hz, by
              simp [AddSubgroup.vadd_def]⟩, hy⟩
      _ ≤ ∑ p ∈ P, volume (⋃ l : Λ, (l +ᵥ Metric.closedBall p r) ∩ F) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ p ∈ P, ENNReal.ofReal ((2 * r) ^ Fintype.card κ) := sum_le_sum fun p _ => by
          refine (measure_iUnion_le _).trans ?_
          rw [← hF.measure_eq_tsum, Real.volume_pi_closedBall _ hr]
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  rw [ZSpan.volume_fundamentalDomain, hb] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-- Many points separated modulo the lattice spanned by the rows of `C`. -/
theorem exists_sep {C : κ → κ → ℝ} (hC : adet C ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∃ P : Finset (κ → ℝ), (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ z, ¬ ‖p - q - rowE C z‖ ≤ t) ∧
      adet C ≤ P.card * (2 * (t + 1)) ^ Fintype.card κ := by
  obtain ⟨A, hA⟩ := exists_net C hC
  obtain ⟨P, -, hP, hcov⟩ := exists_max_sep (fun p q => ∃ z, ‖p - q - rowE C z‖ ≤ t)
    (fun a => ⟨0, by simpa using ht⟩) (fun a b ⟨z, hz⟩ => ⟨-z, by
      rwa [map_neg, show b - a - -rowE C z = -(a - b - rowE C z) by abel, norm_neg]⟩) A
  refine ⟨P, fun p hp q hq hne z hz => hne (hP p hp q hq ⟨z, hz⟩),
    adet_le_of_cover hC P (by linarith) fun y => ?_⟩
  obtain ⟨g, hg, z, hz⟩ := hA y
  obtain ⟨p, hp, z', hz'⟩ := hcov g hg
  refine ⟨p, hp, z + z', ?_⟩
  rw [map_add, show y - p - (rowE C z + rowE C z') = (y - g - rowE C z) + (g - p - rowE C z') by
    abel, add_comm t]
  exact (norm_add_le _ _).trans (add_le_add hz hz')

/-- An invertible minor of a family of independent vectors. -/
theorem exists_minor (v : κ → J → ℝ) (p : (J → ℝ) →ₗ[ℝ] (κ → ℝ))
    (hp : ∀ i, p (v i) = std κ i) :
    ∃ σ : κ → J, adet (fun i j => v i (σ j)) ≠ 0 := by
  let col : J → κ → ℝ := fun j i => v i j
  have htop : Submodule.span ℝ (Set.range col) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ κ).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have : (Pi.basisFun ℝ κ k) = ∑ j, p (Pi.single j 1) k • col j := by
      ext i
      have h1 : v i = ∑ j, v i j • (Pi.single j 1 : J → ℝ) := by
        ext j; simp [Pi.single_apply]
      have h2 := congrFun (hp i) k
      rw [h1, map_sum] at h2
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
      rw [show ∑ j, p (Pi.single j 1) k * col j i = ∑ j, v i j * p (Pi.single j 1) k from
        sum_congr rfl fun _ _ => mul_comm _ _, h2]
      simp [std, Pi.single_apply, eq_comm]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨f, hf, hsp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range col)
  have hc : Fintype.card κ = Fintype.card (Fin (finrank ℝ (Submodule.span ℝ (Set.range col)))) := by
    rw [Fintype.card_fin, htop, finrank_top, finrank_fintype_fun_eq_card]
  let τ := Fintype.equivOfCardEq hc
  choose σ hσ using fun j => hf (τ j)
  refine ⟨σ, ?_⟩
  have hsurj : Function.Surjective (Matrix.of fun i j => v i (σ j)).mulVec := fun y => by
    have : y ∈ Submodule.span ℝ (Set.range fun j => col (σ j)) := by
      rw [show (fun j => col (σ j)) = f ∘ τ from funext hσ, τ.surjective.range_comp, hsp, htop]
      trivial
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
    exact ⟨c, by ext i; simp [Matrix.mulVec, dotProduct, col, mul_comm]⟩
  exact abs_ne_zero.2 ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.mulVec_surjective_iff_isUnit.1 hsurj)).ne_zero

theorem one_le_adet (z : κ → κ → ℤ) (h : adet (fun i j => (z i j : ℝ)) ≠ 0) :
    1 ≤ adet (fun i j => (z i j : ℝ)) := by
  have e : adet (fun i j => (z i j : ℝ)) = |((Matrix.of z).det : ℝ)| := adet_int (Matrix.of z)
  rw [e] at h ⊢
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs fun h0 => h (by rw [h0]; simp)

theorem card_le_of_minor {v : κ → J → ℝ} {σ : κ → J} (h : adet (fun i j => v i (σ j)) ≠ 0) :
    Fintype.card κ ≤ Fintype.card J :=
  Fintype.card_le_of_injective σ fun i j hij => by
    by_contra hne
    exact h (abs_eq_zero.2 (Matrix.det_zero_of_column_eq hne fun k => by simp [hij]))

end

variable {A B V J : Type} [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A]
  [AddCommGroup B] [Module.Free ℤ B] [Module.Finite ℤ B] [AddCommGroup V] [Module ℝ V]
  [Fintype J]

/-- Many points of the span of `e S`, separated modulo `e' T` in the coordinates `ρ`, in which
`e S` is integral. -/
theorem exists_sep_rv {e : A →+ V} {S : AddSubgroup A} {e' : B →+ V} {T : AddSubgroup B}
    (H : Cmp e S e' T) (ρ : V →ₗ[ℝ] (J → ℝ)) (hρ : ∀ v ∈ spn e S, ρ v = 0 → v = 0)
    (hint : ∀ x ∈ S, ∀ j, ∃ z : ℤ, ρ (e x) j = z) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (N : ℕ) (u : Fin N → V), (∀ a, u a ∈ spn e S) ∧
      (∀ a b, a ≠ b → ∀ x ∈ T, ¬ ∀ j, |ρ (u a - u b - e' x) j| ≤ t) ∧
      rv e S e' T ≤ N * (2 * (t + 1)) ^ Fintype.card J := by
  set v := fam e (bas S)
  have hv : ∀ c, cmb v c ∈ spn e S := cmb_mem fun i => mem_spn e (bas S i).2
  have hch : ∀ c, ch e S (cmb v c) = c := fun c => by
    rw [map_cmb, show ch e S ∘ v = _ from fam_ch H.d, cmb_id]
  obtain ⟨q, hq⟩ : ∃ q : (J → ℝ) →ₗ[ℝ] (Fin (finrank ℤ S) → ℝ), ∀ c, q (ρ (cmb v c)) = c := by
    let f : (Fin (finrank ℤ S) → ℝ) →ₗ[ℝ] (J → ℝ) := ρ ∘ₗ Fintype.linearCombination ℝ v
    have hinj : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 fun c hc => by
      rw [← hch c, hρ _ (hv c) hc, map_zero]
    obtain ⟨q, hq⟩ := f.exists_leftInverse_of_injective hinj
    exact ⟨q, fun c => LinearMap.congr_fun hq c⟩
  obtain ⟨σ, hσ⟩ := exists_minor (ρ ∘ v) q fun i => by
    have := hq (std _ i)
    rwa [show cmb v (std _ i) = v i by simp [cmb, std]] at this
  let Q : V →ₗ[ℝ] (Fin (finrank ℤ S) → ℝ) := LinearMap.funLeft ℝ ℝ σ ∘ₗ ρ
  have h1 : 1 ≤ vol (Q.toAddMonoidHom.comp e) S := by
    rw [vol_eq _ (bas S)]
    choose z hz using fun i j => hint _ (bas S i).2 (σ j)
    have e1 : fam (Q.toAddMonoidHom.comp e) (bas S) = fun i j => (z i j : ℝ) :=
      funext fun i => funext fun j => hz i j
    have hσ' : adet (fam (Q.toAddMonoidHom.comp e) (bas S)) ≠ 0 := hσ
    rw [e1] at hσ' ⊢
    exact one_le_adet z hσ'
  let b := (bas T).reindex (finCongr H.rank)
  set C := fam (Q.toAddMonoidHom.comp e') b
  have hC : adet C = rv e S e' T * vol (Q.toAddMonoidHom.comp e) S := by
    rw [← H.vol_eq', vol_eq _ b]
  have hle : rv e S e' T ≤ adet C := by
    rw [hC]; exact le_mul_of_one_le_right H.pos.le h1
  obtain ⟨P, hP, hN⟩ := exists_sep (H.pos.trans_le hle).ne' ht
  let u : (Fin (finrank ℤ S) → ℝ) → V := fun y => cmb (fam e' b) (rowInv C y)
  have hu : ∀ y, Q (u y) = y := fun y => by
    simp only [u]; rw [map_cmb]; exact cmb_rowInv (H.pos.trans_le hle).ne' y
  refine ⟨P.card, fun a => u (P.equivFin.symm a), fun a => H.eq.le (cmb_mem (v := fam e' b)
    (fun i => mem_spn e' (b i).2) _), fun a a' hne x hx h => ?_, ?_⟩
  · refine hP _ (P.equivFin.symm a).2 _ (P.equivFin.symm a').2
      (fun h => hne (P.equivFin.symm.injective (Subtype.ext h))) (b.repr ⟨x, hx⟩) ?_
    rw [rowE_app, cmb_fam, ← hu (P.equivFin.symm a), ← hu (P.equivFin.symm a')]
    refine (pi_norm_le_iff_of_nonneg ht).2 fun j => ?_
    have := h (σ j)
    rwa [map_sub, map_sub] at this
  · refine hle.trans (hN.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    exact pow_le_pow_right₀ (by linarith) (card_le_of_minor hσ)

end

end Shared.Tm
