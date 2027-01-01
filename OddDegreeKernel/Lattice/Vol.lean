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

public import OddDegreeKernel.Lattice.Dom
import all OddDegreeKernel.Lattice.Dom

/-! # Finite covolume of `SLₙ(ℤ)` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

noncomputable section

open Matrix Finset LayerPart.Sh MeasureTheory
open Inputs.BB (Bd)
open scoped ENNReal

variable {n : ℕ}

theorem pack_le {ι : Type} (T : Finset ι) (S K : Set (GR n)) (hS : MeasurableSet S)
    (t : ι → GR n) (c : GR n) (hd : Pairwise fun p p' ↦ Disjoint ((fun x ↦ (t p)⁻¹ * x) ⁻¹' S)
      ((fun x ↦ (t p')⁻¹ * x) ⁻¹' S))
    (hK : ∀ p ∈ T, ∀ g ∈ S, c * (t p * g) ∈ K) : (T.card : ℝ≥0∞) * haar S ≤ haar K := by
  have h1 : ∑ p ∈ T, haar ((fun x ↦ (t p)⁻¹ * x) ⁻¹' S) =
      haar (⋃ p ∈ T, (fun x ↦ (t p)⁻¹ * x) ⁻¹' S) :=
    (measure_biUnion_finset (fun p _ p' _ h ↦ hd h)
      fun p _ ↦ hS.preimage (measurable_const_mul _)).symm
  have h2 : (⋃ p ∈ T, (fun x ↦ (t p)⁻¹ * x) ⁻¹' S) ⊆ (fun x ↦ c * x) ⁻¹' K := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.1 hx
    have := hK p hp _ hx
    rwa [mul_inv_cancel_left] at this
  have h3 := (measure_mono (μ := haar) h2).trans (measure_preimage_mul haar c K).le
  rw [← h1] at h3
  simpa using h3

/-! ### Selection of one point per orbit -/

/-- An enumeration of `SLₙ(ℤ)`. -/
def en (m : ℕ) : GZ n := (exists_surjective_nat (GZ n)).choose m

theorem en_surj : Function.Surjective (en (n := n)) := (exists_surjective_nat (GZ n)).choose_spec

/-- Points of `D` whose first translate in `C` is the `m`-th. -/
def piece (D C : Set (GR n)) (m : ℕ) : Set (GR n) :=
  (D ∩ (fun y ↦ inc (en m) * y) ⁻¹' C) \ ⋃ k < m, (fun y ↦ inc (en k) * y) ⁻¹' C

theorem mem_piece {D C : Set (GR n)} {m : ℕ} {y : GR n} :
    y ∈ piece D C m ↔ (y ∈ D ∧ inc (en m) * y ∈ C) ∧ ∀ k < m, inc (en k) * y ∉ C := by
  simp [piece]

theorem meas_piece {D C : Set (GR n)} (hD : MeasurableSet D) (hC : MeasurableSet C) (m : ℕ) :
    MeasurableSet (piece D C m) :=
  (hD.inter (hC.preimage (measurable_const_mul _))).diff (MeasurableSet.iUnion fun k ↦
    MeasurableSet.iUnion fun _ ↦ hC.preimage (measurable_const_mul _))

/-- The `m`-th piece moved into `C`. -/
def sel (D C : Set (GR n)) (m : ℕ) : Set (GR n) := (fun x ↦ (inc (en m))⁻¹ * x) ⁻¹' piece D C m

theorem sel_sub {D C : Set (GR n)} {m : ℕ} : sel D C m ⊆ C := fun x hx ↦ by
  simpa using (mem_piece.1 hx).1.2

theorem sel_disj {D C : Set (GR n)} (hu : ∀ x, ∃! γ : GZ n, inc γ * x ∈ D) :
    Pairwise fun m m' ↦ Disjoint (sel D C m) (sel D C m') := by
  have key : ∀ m m', m < m' → ∀ x, x ∈ sel D C m → x ∈ sel D C m' → False := by
    intro m m' hlt x h h'
    obtain ⟨⟨a, -⟩, -⟩ := mem_piece.1 h
    obtain ⟨⟨a', -⟩, b'⟩ := mem_piece.1 h'
    have e : en m = en m' := inv_injective ((hu x).unique (y₁ := (en m)⁻¹) (y₂ := (en m')⁻¹)
      (by simpa using a) (by simpa using a'))
    exact b' m hlt (by rw [e, mul_inv_cancel_left]; exact sel_sub h')
  intro m m' hne
  refine Set.disjoint_left.2 fun x h h' ↦ ?_
  rcases lt_or_gt_of_ne hne with l | l
  exacts [key _ _ l x h h', key _ _ l x h' h]

theorem haar_pieces_le {D C : Set (GR n)} (hD : MeasurableSet D) (hC : MeasurableSet C)
    (hu : ∀ x, ∃! γ : GZ n, inc γ * x ∈ D) :
    haar (⋃ m, piece D C m) ≤ haar (⋃ m, sel D C m) := by
  rw [measure_iUnion (μ := haar) (sel_disj hu) fun m ↦
    (meas_piece hD hC m).preimage (measurable_const_mul _)]
  refine (measure_iUnion_le _).trans (le_of_eq (tsum_congr fun m ↦ ?_))
  exact (measure_preimage_mul haar _ _).symm

theorem mem_pieces {D C : Set (GR n)} {y : GR n} (hy : y ∈ D) {γ : GZ n}
    (h : inc γ * y ∈ C) : y ∈ ⋃ m, piece D C m := by
  classical
  obtain ⟨m, rfl⟩ := en_surj γ
  have hex : ∃ m, inc (en m) * y ∈ C := ⟨m, h⟩
  exact Set.mem_iUnion.2 ⟨Nat.find hex, mem_piece.2 ⟨⟨hy, Nat.find_spec hex⟩,
    fun k hk ↦ Nat.find_min hex hk⟩⟩

theorem sel_unique {D C : Set (GR n)} (hu : ∀ x, ∃! γ : GZ n, inc γ * x ∈ D) {x : GR n}
    {γ : GZ n} (h : x ∈ ⋃ m, sel D C m) (h' : inc γ * x ∈ ⋃ m, sel D C m) : γ = 1 := by
  obtain ⟨m, h⟩ := Set.mem_iUnion.1 h
  obtain ⟨m', h'⟩ := Set.mem_iUnion.1 h'
  have a := (mem_piece.1 h).1.1
  have a' := (mem_piece.1 h').1.1
  have e : (en m)⁻¹ = (en m')⁻¹ * γ := (hu x).unique (by simpa using a)
    (by simpa [mul_assoc] using a')
  have ey : (inc (en m'))⁻¹ * (inc γ * x) = (inc (en m))⁻¹ * x := by
    rw [← map_inv, ← map_inv, e, map_mul, mul_assoc]
  have b := (mem_piece.1 h).2
  have b' := (mem_piece.1 h').2
  have c := (mem_piece.1 h).1.2
  have c' := (mem_piece.1 h').1.2
  dsimp only at b b' c c'
  rw [ey] at b' c'
  rcases lt_trichotomy m m' with l | rfl | l
  · exact absurd c (b' m l)
  · simpa using e.symm
  · exact absurd c' (b m' l)

/-! ### Geometric sums -/

theorem geom_ne_top (m : ℕ) : ∑' E : Fin m → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, E i) ≠ ∞ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ ℕ).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simp)) ih

/-! ### Cells -/

/-- The sum of the exponents of a cell. -/
def tot (E : Fin n → ℕ) : ℕ := ∑ i, E i

/-- The scales of a cell. -/
def scl (E : Fin n → ℕ) (i : Fin n) : ℝ := 2 ^ (n * E i) / 2 ^ tot E

theorem scl_pos (E : Fin n → ℕ) (i : Fin n) : 0 < scl E i := by unfold scl; positivity

theorem prod_scl (E : Fin n → ℕ) : ∏ i, scl E i = 1 := by
  unfold scl
  rw [prod_div_distrib, prod_pow_eq_pow_sum, prod_const, card_univ,
    Fintype.card_fin, ← mul_sum, ← pow_mul, tot, mul_comm n]
  exact div_self (pow_ne_zero _ two_ne_zero)

/-- The radius constant of the cells. -/
def cB (n : ℕ) : ℝ := n * 2 ^ n

theorem cB_nonneg (n : ℕ) : 0 ≤ cB n := by unfold cB; positivity

section
variable [NeZero n]

/-- The last index. -/
def lst (n : ℕ) [NeZero n] : Fin n := (0 : Fin n).rev

/-- A cell. -/
def cellV (E : Fin n → ℕ) : Set (GR n) :=
  {g | (E 0 = 0 ∧ ∀ i, E i ≤ E (lst n)) ∧ ∀ i k, |mt g i k| ≤ cB n * scl E i}

theorem isClosed_cellV (E : Fin n → ℕ) : IsClosed (cellV E) := by
  have : cellV E = {_g | E 0 = 0 ∧ ∀ i, E i ≤ E (lst n)} ∩
      ⋂ i, ⋂ k, {g : GR n | |mt g i k| ≤ cB n * scl E i} := by
    ext g; simp [cellV]
  rw [this]
  exact isClosed_const.inter (isClosed_iInter fun i ↦ isClosed_iInter fun k ↦
    isClosed_le (cont_ent i k).abs continuous_const)

/-- The packing translates. -/
def trV (k : ℕ) : GZ n :=
  if h : lst n ≠ 0 then Matrix.SpecialLinearGroup.transvection h (k : ℤ) else 1

theorem inc_trV (h : lst n ≠ 0) (k : ℕ) : inc (trV k : GZ n) = tv h (k : ℝ) := by
  apply sl_ext
  ext a b
  rw [trV, dif_pos h, inc_apply, tv_apply]
  change ((((1 : MZ n) + single (lst n) 0 (k : ℤ) : MZ n) a b : ℤ) : ℝ) = _
  simp only [Matrix.add_apply, Matrix.one_apply, single_apply]
  split_ifs <;> simp

theorem trV_apply (k : ℕ) (g : GR n) (i j : Fin n) :
    mt (inc (trV k) * g) i j = mt g i j + if i = lst n ∧ lst n ≠ 0 then k * mt g 0 j else 0 := by
  by_cases h : lst n ≠ 0
  · rw [inc_trV h, mt_mul, mt_tv, add_mul, one_mul, Matrix.add_apply]
    congr 1
    by_cases hi : i = lst n
    · subst hi; simp [h]
    · rw [if_neg (by tauto)]; simp [Matrix.mul_apply, Ne.symm hi]
  · rw [trV, dif_neg h]; simp [h]

theorem trV_inj {E : Fin n → ℕ} (h0 : E 0 = 0) (hle : ∀ i, E i ≤ E (lst n)) {k k' : ℕ}
    (hk : k < 2 ^ tot E) (hk' : k' < 2 ^ tot E) (e : (trV k : GZ n) = trV k') : k = k' := by
  by_cases h : lst n ≠ 0
  · have := congrArg (fun γ : GZ n ↦ mt (inc γ) (lst n) 0) e
    simp only [inc_trV h, tv_apply, h, if_false, and_self, if_true, zero_add] at this
    exact_mod_cast this
  · have : tot E = 0 := sum_eq_zero fun i _ ↦ by
      have := hle i; rw [not_not.1 h, h0] at this; omega
    rw [this] at hk hk'; omega

theorem tot_le {E : Fin n → ℕ} (h : ∀ i, E i ≤ E (lst n)) : tot E ≤ n * E (lst n) := by
  simpa [tot] using sum_le_sum (s := univ) fun i _ ↦ h i

/-- The reference ball. -/
def ballV (n : ℕ) : Set (GR n) := ball (rad n (2 * cB n))

theorem rescaled_mem {E : Fin n → ℕ} {k : ℕ} (hk : k < 2 ^ tot E) {g : GR n}
    (hg : g ∈ cellV E) : (dgm (scl E))⁻¹ * (inc (trV k) * g) ∈ ballV n := by
  obtain ⟨⟨h0, hle⟩, hg⟩ := hg
  refine mem_ball_of_bd fun i j ↦ ?_
  have hs := scl_pos E i
  have hc := cB_nonneg n
  rw [mt_mul, (isDg_dgm (prod_scl E)).inv, diagonal_mul, trV_apply, abs_mul,
    abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs]
  refine (abs_add_le _ _).trans ?_
  have h1 := hg i j
  split_ifs with hi
  · obtain ⟨rfl, -⟩ := hi
    have h2 : (k : ℝ) ≤ 2 ^ (n * E (lst n)) := by
      exact_mod_cast hk.le.trans (Nat.pow_le_pow_right two_pos (tot_le hle))
    have h3 : |(k : ℝ) * mt g 0 j| ≤ 2 ^ (n * E (lst n)) * (cB n * scl E 0) :=
      abs_mul_le' (by rwa [Nat.abs_cast]) (hg 0 j)
    have h4 : 2 ^ (n * E (lst n)) * (cB n * scl E 0) = cB n * scl E (lst n) := by
      simp only [scl, h0]; ring
    linarith
  · rw [abs_zero]; nlinarith

theorem cellV_vol {D : Set (GR n)} (hD : MeasurableSet D)
    (hu : ∀ x, ∃! γ : GZ n, inc γ * x ∈ D) (E : Fin n → ℕ) :
    haar (⋃ m, piece D (cellV E) m) ≤ haar (ballV n) * 2⁻¹ ^ tot E := by
  have hC := (isClosed_cellV E).measurableSet
  refine (haar_pieces_le hD hC hu).trans ?_
  set S := ⋃ m, sel D (cellV E) m
  have hS : S ⊆ cellV E := Set.iUnion_subset fun _ ↦ sel_sub
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun m ↦
    (meas_piece hD hC m).preimage (measurable_const_mul _)
  rcases S.eq_empty_or_nonempty with he | ⟨g₀, hg₀⟩
  · simp [he]
  obtain ⟨h0, hle⟩ := (hS hg₀).1
  have h := pack_le (univ : Finset (Fin (2 ^ tot E))) S (ballV n) hSm
    (fun k ↦ inc (trV k)) (dgm (scl E))⁻¹ (fun k k' hne ↦ Set.disjoint_left.2 fun x hx hx' ↦
      hne (Fin.ext (trV_inj h0 hle k.2 k'.2 (by
        have := sel_unique hu (γ := (trV k')⁻¹ * trV k) hx (by
          rw [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]; exact hx')
        exact (inv_mul_eq_one.1 this).symm)))) fun k _ g hg ↦ rescaled_mem k.2 (hS hg)
  rw [card_univ, Fintype.card_fin] at h
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by simp))
    (Or.inl (by simp)), mul_comm]
  simpa using h

theorem exists_cellV (g : GR n) : ∃ (γ : GZ n) (E : Fin n → ℕ), inc γ * g ∈ cellV E := by
  obtain ⟨γ, l, hl, hl0, hp, hg⟩ := exists_reduced g
  have hb : 1 < 2 ^ n := Nat.one_lt_two_pow (NeZero.ne n)
  have hr : ∀ i, 1 ≤ l i / l 0 := fun i ↦ (one_le_div (hl0 0)).2 (hl (Fin.zero_le i))
  let E : Fin n → ℕ := fun i ↦ Nat.log (2 ^ n) ⌊l i / l 0⌋₊
  have hE : ∀ i, ((2 : ℝ) ^ n) ^ E i ≤ l i / l 0 ∧ l i / l 0 ≤ ((2 : ℝ) ^ n) ^ (E i + 1) := by
    intro i
    have hx := hr i
    have hf : 1 ≤ ⌊l i / l 0⌋₊ := Nat.le_floor (by simpa using hx)
    refine ⟨le_trans (by exact_mod_cast Nat.pow_log_le_self (2 ^ n) (by omega : ⌊l i / l 0⌋₊ ≠ 0))
      (Nat.floor_le (by linarith)), ?_⟩
    have := Nat.lt_pow_succ_log_self hb ⌊l i / l 0⌋₊
    have : (⌊l i / l 0⌋₊ : ℝ) + 1 ≤ ((2 : ℝ) ^ n) ^ (E i + 1) := by exact_mod_cast this
    linarith [Nat.lt_floor_add_one (l i / l 0)]
  have h0 := hl0 0
  have hlow : ∀ i, l 0 * 2 ^ (n * E i) ≤ l i := fun i ↦ by
    rw [pow_mul, mul_comm]; exact (le_div_iff₀ h0).1 (hE i).1
  have hprod : l 0 * 2 ^ tot E ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (by positivity) (NeZero.ne n)).1 (le_trans ?_ hp)
    calc (l 0 * 2 ^ tot E) ^ n = ∏ i, l 0 * 2 ^ (n * E i) := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum, prod_const, card_univ,
            Fintype.card_fin, mul_pow, ← pow_mul, mul_comm (tot E), tot]
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hlow i
  refine ⟨γ, E, ⟨by simp [E, div_self h0.ne'], fun i ↦ Nat.log_mono_right
    (Nat.floor_mono (div_le_div_of_nonneg_right (hl ?_) h0.le))⟩, fun i k ↦ ?_⟩
  · rw [Fin.le_def]; simp [lst, Fin.val_rev]; omega
  · refine (hg i k).trans ?_
    have h1 : l i ≤ 2 ^ n * (l 0 * 2 ^ (n * E i)) := by
      have := (div_le_iff₀ h0).1 (hE i).2
      rw [pow_mul]; rw [pow_succ] at this; linarith
    have h2 : l 0 * 2 ^ (n * E i) ≤ scl E i := by
      rw [scl, le_div_iff₀ (by positivity)]
      calc l 0 * 2 ^ (n * E i) * 2 ^ tot E = l 0 * 2 ^ tot E * 2 ^ (n * E i) := by ring
        _ ≤ 1 * 2 ^ (n * E i) := by gcongr
        _ = _ := one_mul _
    rw [cB, mul_assoc]
    gcongr
    exact h1.trans (by gcongr)

end

/-- A fundamental domain has finite measure. -/
theorem dom_finite {D : Set (GR n)} (hD : MeasurableSet D)
    (hu : ∀ x, ∃! γ : GZ n, inc γ * x ∈ D) : haar D ≠ ∞ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ne_top_of_le_ne_top ((isCompact_ball (G := GR 0) (rad 0 0)).measure_ne_top (μ := haar))
      (measure_mono fun g _ ↦ mem_ball_of_bd fun i ↦ i.elim0)
  have : NeZero n := ⟨hn.ne'⟩
  have hsub : D ⊆ ⋃ E : Fin n → ℕ, ⋃ m, piece D (cellV E) m := fun y hy ↦ by
    obtain ⟨γ, E, h⟩ := exists_cellV y
    exact Set.mem_iUnion.2 ⟨E, mem_pieces hy h⟩
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    ((isCompact_ball (G := GR n) (rad n (2 * cB n))).measure_ne_top (μ := haar))
    (geom_ne_top n)) ?_
  rw [← ENNReal.tsum_mul_left]
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum fun E ↦ cellV_vol hD hu E))

end

end DirectPart.K
