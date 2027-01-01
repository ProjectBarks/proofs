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

public import QuaternionKernel.Mass.Family
public import QuaternionKernel.Mass.Count

/-!
# Assembly of Proposition 19 over abstract inputs

`CleanIn` is the content of Proposition 10 for one admissible set and one modulus, and
`OrbIn` the combined content of Lemmas 5, 17 and 18. `supply_abstract` deduces the lower
bound on the mass of good elements.
-/

@[expose] public section

namespace QuaternionKernel.Mass

set_option linter.unusedSectionVars false

open Real Filter Finset NumberField Ideal Module

/-- `∑ᶠ g ∈ A, μ g`. -/
noncomputable def massOf {Γ : Type} (μ : Γ → ℝ) (A : Set Γ) : ℝ := ∑ᶠ g ∈ A, μ g

/-- Nonnegative finitely supported weights. -/
def Weights {Γ : Type} (μ : ℕ → Γ → ℝ) : Prop :=
  ∀ T, (Function.support (μ T)).Finite ∧ ∀ g, 0 ≤ μ T g

open Classical in
theorem Weights.mass_eq {Γ : Type} {μ : ℕ → Γ → ℝ} (hμ : Weights μ) (T : ℕ) (A : Set Γ) :
    massOf (μ T) A = ∑ g ∈ (hμ T).1.toFinset, if g ∈ A then μ T g else 0 := by
  rw [← sum_filter]
  refine finsum_mem_eq_sum_of_subset _ (fun g hg => ?_) fun g hg => (mem_filter.1 hg).2
  exact mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hg.2, hg.1⟩

theorem Weights.sum_le {Γ : Type} {μ : ℕ → Γ → ℝ} (hμ : Weights μ) (T : ℕ) {A : Set Γ}
    (E : Finset Γ) (hE : ∀ g ∈ E, g ∈ A) : ∑ g ∈ E, μ T g ≤ massOf (μ T) A := by
  classical
  have e : ∑ g ∈ E, μ T g = massOf (μ T) E := (finsum_mem_coe_finset _ _).symm
  rw [e, hμ.mass_eq, hμ.mass_eq]
  refine sum_le_sum fun g _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hE g h1) h2
  · exact (hμ T).2 g
  · exact le_rfl

/-- The masses of distinct fibres of a label add up. -/
theorem Weights.sum_fiber_le {Γ ι β : Type} {μ : ℕ → Γ → ℝ} (hμ : Weights μ) (T : ℕ)
    (A : Set Γ) (Z : Finset ι) (label : Γ → β) (val : ι → β) (hinj : Set.InjOn val Z) :
    ∑ i ∈ Z, massOf (μ T) {g ∈ A | label g = val i} ≤ massOf (μ T) A := by
  classical
  simp only [hμ.mass_eq]
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : ∃ i ∈ Z, g ∈ A ∧ label g = val i
  · obtain ⟨i, hi, hgA, hgi⟩ := hg
    rw [sum_eq_single_of_mem i hi]
    · simp [hgA, hgi]
    · intro j hj hji
      have : label g ≠ val j := fun h => hji (hinj hj hi (h.symm.trans hgi))
      simp [this]
  · refine (sum_eq_zero fun i hi => ite_eq_right fun h => hg ⟨i, hi, h⟩).trans_le ?_
    split_ifs; exacts [(hμ T).2 g, le_rfl]

variable {K : Type} [Field K] [NumberField K]

/-- The hypotheses of Proposition 10 for the coset `z₀ + N` in the box of `Φ`. -/
structure CleanHyp {P : Pls K} (N : Ideal (𝓞 K)) (X η X₀ : ℝ)
    (Φ : Fam P) (z₀ : 𝓞 K) : Prop where
  large : X₀ ≤ X
  two_le : 2 ≤ X
  mem : ∀ z, z - z₀ ∈ N → Φ.B.Mem z → Φ.Mem z
  bound : ∀ z, z - z₀ ∈ N → Φ.B.Mem z →
    nm (z : K) ≤ X ^ (1 + η) ∧ nm (Φ.h z : K) ≤ X ^ (1 + η)

/-- Proposition 10 for one admissible set and the modulus `N`. `X` is the size of the box. -/
structure CleanIn (P : Pls K) (clean : Fam P → 𝓞 K → Prop) where
  N : Ideal (𝓞 K)
  N_le : N ≤ P.M
  X : Box K → ℝ
  σ₁ : ℝ
  σ₂ : ℝ
  c₉ : ℝ
  η : ℝ
  X₀ : ℝ
  p : ℕ
  σ₁_pos : 0 < σ₁
  σ₂_pos : 0 < σ₂
  c₉_pos : 0 < c₉
  η_pos : 0 < η
  le_X : ∀ B, σ₁ * B.vol ≤ X B
  X_le : ∀ B, X B ≤ σ₂ * B.vol
  count : ∀ (Φ : Fam P) (z₀ : 𝓞 K), CleanHyp N (X Φ.B) η X₀ Φ z₀ →
    ∃ Z : Finset (𝓞 K), c₉ * X Φ.B / log (X Φ.B) ^ p ≤ Z.card ∧
      ∀ z ∈ Z, z - z₀ ∈ N ∧ Φ.B.Mem z ∧ SqFree (Φ.F z) ∧ clean Φ z

/-- The configuration type. -/
abbrev Cfg (K : Type) [Field K] := InfinitePlace K → Option ℝ

/-- The combined content of Lemmas 5, 17 and 18. -/
structure OrbIn (P : Pls K) {J L Γ : Type} (ok : ℕ → J → 𝓞 K → Cfg K → Prop)
    (dens : ℕ → J → ℝ) (fits : L → 𝓞 K → Prop) (clean : Fam P → 𝓞 K → Prop)
    (μ : ℕ → Γ → ℝ) (good : L → Set Γ) (label : Γ → K) where
  c₅ : ℝ
  Q₀ : ℝ
  F₀ : ℝ
  q : ℕ
  c₅_pos : 0 < c₅
  bound : ∀ᶠ T in atTop, ∀ Q : ℝ, Q₀ ≤ Q → 2 ≤ Q → ∃ e : K, e ≠ 0 ∧
    ∀ (l : L) (j : J) (Φ : Fam P) (z : 𝓞 K), ok T j Φ.A Φ.B.cfg → fits l Φ.c → Φ.Mem z →
      SqFree (Φ.F z) → clean Φ z → F₀ ≤ nm (Φ.F z : K) → nm (Φ.F z : K) ≤ Q →
      ¬ IsSquare ((Φ.F z : K) * e) →
      c₅ * dens T j * (√(nm (Φ.F z : K)) / log Q ^ q) ≤
        massOf (μ T) {g ∈ good l | label g = Φ.tr z}

variable {P : Pls K} {J L Γ : Type} {ok : ℕ → J → 𝓞 K → Cfg K → Prop}
  {dens : ℕ → J → ℝ} {fits : L → 𝓞 K → Prop} {clean : Fam P → 𝓞 K → Prop}
  {μ : ℕ → Γ → ℝ} {good : L → Set Γ} {label : Γ → K} {size : L → ℝ}

/-- The constants of the count. -/
noncomputable def consts (W : Walk P ok dens) (Lv : Levels P L size fits) (Cl : CleanIn P clean)
    (O : OrbIn P ok dens fits clean μ good label) (k : ℕ) : Consts where
  G := W.G
  Kx := 32 ^ finrank ℚ K / Cl.σ₁
  Cx := Cl.σ₂
  Kf := 32 ^ (2 * finrank ℚ K)
  Cq := 100 ^ finrank ℚ K
  Kc := Lv.Kc
  k := k * Lv.e
  c₉ := Cl.c₉
  κ := O.c₅ * W.κ
  r := 2 * smallInts K
  p := Cl.p
  q := O.q
  s := W.s
  Kx_pos := div_pos (by positivity) Cl.σ₁_pos
  Cx_pos := Cl.σ₂_pos
  Kf_pos := by positivity
  Cq_pos := by positivity
  Kc_pos := Lv.Kc_pos
  c₉_pos := Cl.c₉_pos
  κ_pos := mul_pos O.c₅_pos W.κ_pos

/-- **Proposition 19, abstract form, for every admissible choice.** -/
theorem eventually_mass_ge (hμ : Weights μ) (W : Walk P ok dens) (Lv : Levels P L size fits)
    (Cl : CleanIn P clean) (O : OrbIn P ok dens fits clean μ good label) (k : ℕ) :
    ∀ᶠ T in atTop, ∀ _ : Pick P ok dens W.G W.κ W.s T, ∀ l : L, size l ≤ (T : ℝ) ^ k →
      (consts W Lv Cl O k).τ / (T : ℝ) ^ (consts W Lv Cl O k).expo ≤ massOf (μ T) (good l) := by
  classical
  set C := consts W Lv Cl O k with hC
  set D := C.Kx * C.Kc ^ 2 with hD
  set Df := C.Kf * C.Kc ^ 2 with hDf
  set m := 2 * C.k with hm
  set U : ℝ := 10 ^ finrank ℚ K with hU
  have hσ₁ := Cl.σ₁_pos
  have hσ₂ := Cl.σ₂_pos
  have h₅ := O.c₅_pos
  have hκ := W.κ_pos
  have hCq := C.Cq_pos
  filter_upwards [C.eventually_total.{0}, O.bound, eventually_ge_atTop 1,
    W.G.eventually_le (max Cl.X₀ 2) D 0 m,
    W.G.eventually_le ((absNorm P.q0 : ℝ) + 1) (C.Kc ^ 2 * 32 ^ finrank ℚ K) 0 m,
    W.G.eventually_le 2 (32 ^ finrank ℚ K) 0 0,
    W.G.eventually_le (max O.Q₀ 2) 1 0 0,
    W.G.eventually_le O.F₀ Df 0 m,
    W.G.eventually_le_rpow (U * D) D m m Cl.η_pos] with T htot horb hT hX hvol hh hS hF hr W' l hl
  simp only [pow_zero, mul_one, one_mul] at hX hvol hh hS hF
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨c, hc, hfit, hcs⟩ := Lv.choose l
  set Φ := W'.fam ⟨W'.A_ne, hc.c_ne, W'.A_supp, W'.A_deep, hc.c_out, hc.c_in⟩ with hΦ
  have hG : W.G.Holds T Φ.S := W'.growth
  have hS0 := Φ.S_pos
  have hc0 := Φ.c_pos
  have hcK : nm Φ.B.c ≤ C.Kc * (T : ℝ) ^ C.k := by
    refine hcs.trans ?_
    rw [show C.k = k * Lv.e from rfl, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Lv.size_nonneg l) hl _) Lv.Kc_pos.le
  have hX0 : 0 < Cl.X Φ.B := lt_of_lt_of_le (mul_pos hσ₁ Φ.B.vol_pos) (Cl.le_X _)
  have hleX : Φ.S ≤ C.Kx * nm Φ.B.c ^ 2 * Cl.X Φ.B := by
    refine Φ.le_vol.trans ?_
    calc (32 : ℝ) ^ finrank ℚ K * nm Φ.B.c ^ 2 * Φ.B.vol
        = C.Kx * nm Φ.B.c ^ 2 * (Cl.σ₁ * Φ.B.vol) := by
          simp only [hC, consts]; field_simp
      _ ≤ _ := by have := C.Kx_pos; gcongr; exact Cl.le_X _
  have hXD : Φ.S ≤ D * (T : ℝ) ^ m * Cl.X Φ.B := C.le_pow_mul hc0.le hcK hX0.le hleX
  have hc2 : nm Φ.B.c ^ 2 ≤ C.Kc ^ 2 * (T : ℝ) ^ m := by
    calc nm Φ.B.c ^ 2 ≤ (C.Kc * (T : ℝ) ^ C.k) ^ 2 := by gcongr
      _ = _ := by rw [hm]; ring
  have hvol' : (absNorm P.q0 : ℝ) + 1 ≤ Φ.B.vol := by
    refine hvol Φ.S _ hG (Φ.le_vol.trans ?_) Φ.B.vol_pos.le
    have := Φ.B.vol_pos
    calc _ ≤ (32 : ℝ) ^ finrank ℚ K * (C.Kc ^ 2 * (T : ℝ) ^ m) * Φ.B.vol := by gcongr
      _ = _ := by ring
  have hS2 : Φ.S ≤ Φ.S ^ 2 := by
    have : 2 ≤ Φ.S := le_of_max_le_right (hS Φ.S Φ.S hG le_rfl hS0.le)
    nlinarith
  -- the coset
  obtain ⟨z₀, hz₀⟩ := Φ.pair.exists_coset
  have hmem : ∀ z, z - z₀ ∈ Cl.N → Φ.B.Mem z → Φ.Mem z := fun z hz hB => by
    refine ⟨hB, hz₀ z (Cl.N_le hz), ?_, ?_⟩
    · have := hB.nm_z.1.trans' (le_mul_of_one_le_left Φ.B.vol_pos.le
        (one_le_pow₀ (by norm_num)))
      linarith
    · rw [Φ.coe_h]
      refine one_lt_two.trans_le (hh Φ.S _ hG ?_ (nm_nonneg _))
      have := hB.nm_h.1
      rwa [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at this
  have hup : U * Φ.S ≤ Cl.X Φ.B ^ (1 + Cl.η) := by
    rw [rpow_add hX0, rpow_one, mul_comm (Cl.X Φ.B)]
    calc U * Φ.S ≤ U * (D * (T : ℝ) ^ m * Cl.X Φ.B) := by gcongr
      _ = U * D * (T : ℝ) ^ m * Cl.X Φ.B := by ring
      _ ≤ _ := by gcongr; exact hr Φ.S _ hG hXD hX0.le
  have hX' := hX Φ.S _ hG hXD hX0.le
  obtain ⟨Z, hcard, hZ⟩ := Cl.count Φ z₀ ⟨le_of_max_le_left hX', le_of_max_le_right hX', hmem,
    fun z hz hB => ⟨(hmem z hz hB).nm_z_le.trans hup, (hmem z hz hB).nm_h_le.trans hup⟩⟩
  have hZm : ∀ z ∈ Z, Φ.Mem z := fun z hz => hmem z (hZ z hz).1 (hZ z hz).2.1
  -- the exceptional field
  have hQ : max O.Q₀ 2 ≤ C.Cq * Φ.S ^ 2 :=
    (hS Φ.S Φ.S hG le_rfl hS0.le).trans (hS2.trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
  have hQ2 : 2 ≤ C.Cq * Φ.S ^ 2 := le_of_max_le_right hQ
  have hlog : 0 < log (C.Cq * Φ.S ^ 2) := log_pos (by linarith)
  obtain ⟨e, he, hO⟩ := horb _ (le_of_max_le_left hQ) hQ2
  let I : Instance C T (𝓞 K) :=
    { S := Φ.S, c := nm Φ.B.c, X := Cl.X Φ.B, Q := C.Cq * Φ.S ^ 2, Z := Z
      bad := fun z => IsSquare (Φ.B.F z * e)
      F := fun z => nm (Φ.F z : K)
      m := fun z => massOf (μ T) {g ∈ good l | label g = Φ.tr z}
      growth := hG, c_pos := hc0, c_le := hcK, X_nonneg := hX0.le, le_X := hleX
      X_le := (Cl.X_le _).trans (mul_le_mul_of_nonneg_left Φ.vol_le hσ₂.le)
      one_lt_Q := by linarith, Q_le := le_rfl, card_ge := hcard
      bad_le := Φ.B.card_same_class_le Z (fun z => z) Φ.F
        RingOfIntegers.coe_injective.injOn (fun z _ => Φ.coe_F z) (fun z hz => (hZm z hz).mem)
        (fun z hz => (hZ z hz).2.2.1) he
      le_F := fun z hz _ => (hZm z hz).le_F
      le_m := fun z hz hb => by
        have hmz := hZm z hz
        have hF0 : O.F₀ ≤ nm (Φ.F z : K) := by
          refine hF Φ.S _ hG ((hS2.trans hmz.le_F).trans ?_) (nm_nonneg _)
          have := nm_nonneg (Φ.F z : K)
          have := C.Kf_pos
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 C.Kf_pos.le)
            (nm_nonneg _)).trans_eq (by rw [hDf]; ring)
        rw [← Φ.coe_F] at hb
        obtain ⟨-, -, hsq, hcl⟩ := hZ z hz
        refine le_trans ?_ (hO l W'.j Φ z W'.ok_j hfit hmz hsq hcl hF0 hmz.F_le hb)
        calc C.κ / ((T : ℝ) ^ C.s * Φ.S ^ 2) * (√(nm (Φ.F z : K)) / log (C.Cq * Φ.S ^ 2) ^ C.q)
            = O.c₅ * (W.κ / ((T : ℝ) ^ W.s * Φ.S ^ 2)) *
                (√(nm (Φ.F z : K)) / log (C.Cq * Φ.S ^ 2) ^ O.q) := by
              simp only [hC, consts]; ring
          _ ≤ _ := by gcongr; exact W'.dens_ge }
  exact (htot I).trans (hμ.sum_fiber_le T _ _ label Φ.tr Φ.tr_injective.injOn)

/-- **Proposition 19, abstract form.** -/
theorem supply_abstract (hμ : Weights μ) (W : Walk P ok dens) (Lv : Levels P L size fits)
    (Cl : CleanIn P clean)
    (O : OrbIn P ok dens fits clean μ good label) :
    ∀ C₁ : ℝ, ∃ (C₃ : ℝ) (T₁ : ℕ), ∀ T : ℕ, T₁ ≤ T → ∀ l : L,
      size l ≤ (T : ℝ) ^ C₁ → (T : ℝ) ^ (-C₃) ≤ massOf (μ T) (good l) := by
  refine supply_of_poly (size := size) (mass := fun T l => massOf (μ T) (good l)) fun k =>
    ⟨_, (consts W Lv Cl O k).expo, (consts W Lv Cl O k).τ_pos, ?_⟩
  filter_upwards [W.pick, eventually_mass_ge hμ W Lv Cl O k] with T ⟨W'⟩ h
  exact h W'

end QuaternionKernel.Mass
