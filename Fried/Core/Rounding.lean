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

public import Fried.Algebra

/-! Multi-scale rounding, adapted from the earlier formalization. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false
set_option maxHeartbeats 400000

namespace Fried.Core.Build

open Finset Filter Topology
open scoped Classical

def slot (c : Col) (s : Bool) : Bool × ℕ := if s then (c.2.1, c.2.2) else (c.1, 0)

def live (c : Col) (s : Bool) : Prop := s = false ∨ 0 < c.2.2

/-- Sum over the live slots of a column. -/
noncomputable def csum {R : Type} [AddCommMonoid R] (c : Col) (f : Bool → ℕ → R) : R :=
  ∑ s : Bool, if live c s then f (slot c s).1 (slot c s).2 else 0

lemma csum_pair {R : Type} [AddCommMonoid R] (i j : Bool) (l : ℕ) (hl : 0 < l) (f : Bool → ℕ → R) :
    csum (i, j, l) f = f i 0 + f j l := by
  simp [csum, live, slot, hl, add_comm]

lemma csum_single {R : Type} [AddCommMonoid R] (i : Bool) (f : Bool → ℕ → R) :
    csum (i, false, 0) f = f i 0 := by
  simp [csum, live, slot]

lemma csum_congr {R : Type} [AddCommMonoid R] (c : Col) {f g : Bool → ℕ → R}
    (h : ∀ i l, l ≤ c.2.2 → f i l = g i l) : csum c f = csum c g := by
  refine sum_congr rfl fun s _ => ?_
  cases s <;> simp [slot, h]

lemma csum_mul {R : Type} [Semiring R] (c : Col) (x : R) (f : Bool → ℕ → R) :
    x * csum c f = csum c fun i l => x * f i l := by
  simp [csum, mul_add]

lemma csum_mul' {R : Type} [Semiring R] (c : Col) (x : R) (f : Bool → ℕ → R) :
    csum c f * x = csum c fun i l => f i l * x := by
  simp [csum, add_mul]

lemma csum_add {R : Type} [AddCommMonoid R] (c : Col) (f g : Bool → ℕ → R) :
    csum c (fun i l => f i l + g i l) = csum c f + csum c g := by
  simp only [csum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

lemma csum_sum {R ι : Type} [AddCommMonoid R] (c : Col) (S : Finset ι) (f : ι → Bool → ℕ → R) :
    csum c (fun i l => ∑ x ∈ S, f x i l) = ∑ x ∈ S, csum c (f x) := by
  simp only [csum]; rw [sum_comm]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

lemma csum_nonneg (c : Col) {f : Bool → ℕ → ℝ} (h : ∀ i l, 0 ≤ f i l) : 0 ≤ csum c f :=
  sum_nonneg fun s _ => by split_ifs <;> simp [h]

lemma csum_pos (c : Col) {f : Bool → ℕ → ℝ} (h : ∀ i l, 0 < f i l) : 0 < csum c f := by
  have := h c.1 0
  have := h c.2.1 c.2.2
  simp only [csum, Fintype.sum_bool, live, slot]
  split_ifs <;> simp_all <;> positivity

/-- The generator of a column, evaluated at `x`. -/
noncomputable def lgen {R : Type} [CommRing R] (pw : ℤ → R) (p : Bool → R) (c : Col) (r : Bool) : R :=
  csum c fun i l => (if r = i then pw (-l) else 0) * csum c fun j l' => pw l' * p j

/-! ### Stable solvability of linear systems -/

section Lin
variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def comb (g : I → J → ℂ) (c : I → ℂ) : J → ℂ := ∑ i, c i • g i

noncomputable def rcomb (g : I → J → ℂ) (c : I → ℝ) : J → ℂ := ∑ i, (c i : ℂ) • g i

lemma comb_add (g : I → J → ℂ) (c d : I → ℂ) : comb g (c + d) = comb g c + comb g d := by
  simp [comb, add_smul, sum_add_distrib]

lemma comb_sub_left (g h : I → J → ℂ) (c : I → ℂ) : comb g c - comb h c = comb (g - h) c := by
  simp [comb, smul_sub, sum_sub_distrib]

lemma rcomb_add (g : I → J → ℂ) (c d : I → ℝ) : rcomb g (c + d) = rcomb g c + rcomb g d := by
  simp [rcomb, add_smul, sum_add_distrib]

lemma rcomb_sub (g : I → J → ℂ) (c d : I → ℝ) : rcomb g (c - d) = rcomb g c - rcomb g d := by
  simp [rcomb, sub_smul, sum_sub_distrib]

lemma rcomb_smul (g : I → J → ℂ) (a : ℝ) (c : I → ℝ) : rcomb g (a • c) = (a : ℂ) • rcomb g c := by
  simp [rcomb, smul_sum, mul_smul]

lemma rcomb_sub_left (g h : I → J → ℂ) (c : I → ℝ) : rcomb g c - rcomb h c = rcomb (g - h) c := by
  simp [rcomb, smul_sub, sum_sub_distrib]

lemma norm_comb_le (g : I → J → ℂ) (c : I → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ i, ‖c i‖ ≤ a) (hg : ∀ i, ‖g i‖ ≤ b) : ‖comb g c‖ ≤ Fintype.card I * (a * b) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖c i • g i‖ ≤ ∑ _i : I, a * b := sum_le_sum fun i _ => by
        rw [norm_smul]; exact mul_le_mul (hc i) (hg i) (norm_nonneg _) ha
    _ = _ := by simp

lemma norm_rcomb_le (g : I → J → ℂ) (c : I → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ i, |c i| ≤ a) (hg : ∀ i, ‖g i‖ ≤ b) : ‖rcomb g c‖ ≤ Fintype.card I * (a * b) :=
  norm_comb_le g (fun i => c i) ha hb (fun i => by simpa using hc i) hg

/-- Symmetrization with respect to an involution. -/
noncomputable def symm (σ : J → J) (w : J → ℂ) : J → ℂ := fun j => (w j + starRingEnd ℂ (w (σ j))) / 2

def Sym (σ : J → J) (w : J → ℂ) : Prop := ∀ j, w (σ j) = starRingEnd ℂ (w j)

lemma symm_of_sym {σ : J → J} {w : J → ℂ} (h : Sym σ w) : symm σ w = w := by
  ext1 j; simp [symm, h j]

lemma rcomb_re {σ : J → J} (g : I → J → ℂ) (hg : ∀ i, Sym σ (g i)) (c : I → ℂ) :
    rcomb g (fun i => (c i).re) = symm σ (comb g c) := by
  ext1 j
  simp only [rcomb, comb, symm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [hg i j, Complex.conj_conj, ← add_mul, Complex.add_conj]
  push_cast; ring

lemma Sym.rcomb {σ : J → J} (g : I → J → ℂ) (hg : ∀ i, Sym σ (g i)) (c : I → ℝ) :
    Sym σ (rcomb g c) := by
  intro j; simp [Fried.Core.Build.rcomb, hg _ j]

lemma Sym.sub {σ : J → J} {w w' : J → ℂ} (h : Sym σ w) (h' : Sym σ w') : Sym σ (w - w') := by
  intro j; simp [h j, h' j]

lemma Sym.smul {σ : J → J} {w : J → ℂ} (h : Sym σ w) (a : ℝ) : Sym σ ((a : ℂ) • w) := by
  intro j; simp [h j]

noncomputable def combL (g : I → J → ℂ) : (I → ℂ) →ₗ[ℂ] (J → ℂ) := Fintype.linearCombination ℂ g

lemma combL_apply (g : I → J → ℂ) (c : I → ℂ) : combL g c = comb g c := rfl

/-- A surjective system stays solvable with bounded solutions under small perturbations. -/
lemma stable (σ : J → J) (g0 : I → J → ℂ) (hs : ∀ w, ∃ c, comb g0 c = w) :
    ∃ κ > 0, ∃ ε > 0, ∀ g : I → J → ℂ, (∀ i, ‖g i - g0 i‖ ≤ ε) → (∀ i, Sym σ (g i)) →
      ∀ w, Sym σ w → ∃ c : I → ℝ, rcomb g c = w ∧ ‖c‖ ≤ κ * ‖w‖ := by
  obtain ⟨R, hR⟩ := (combL g0).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun w => hs w)
  have hR' : ∀ w, comb g0 (R w) = w := fun w => LinearMap.congr_fun hR w
  let R' := LinearMap.toContinuousLinearMap R
  set K := ‖R'‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKb : ∀ w, ‖R w‖ ≤ K * ‖w‖ := fun w =>
    (R'.le_opNorm w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  set N : ℝ := Fintype.card I + 1 with hN
  have hN0 : 0 < N := by positivity
  refine ⟨2 * K, by positivity, 1 / (2 * N * K), by positivity, fun g hg hgs w hw => ?_⟩
  let A : (J → ℂ) →ₗ[ℂ] (J → ℂ) := combL g ∘ₗ R
  have hA : ∀ u, ‖A u - u‖ ≤ ‖u‖ / 2 := by
    intro u
    have : A u - u = comb (g - g0) (R u) := by
      rw [← comb_sub_left, hR']; rfl
    rw [this]
    refine (norm_comb_le _ _ (by positivity) (by positivity)
      (fun i => (norm_le_pi_norm _ i).trans (hKb u)) hg).trans ?_
    calc (Fintype.card I : ℝ) * (K * ‖u‖ * (1 / (2 * N * K))) ≤ N * (K * ‖u‖ * (1 / (2 * N * K))) := by
          gcongr; linarith
      _ = ‖u‖ / 2 := by field_simp
  have hA2 : ∀ u, ‖u‖ ≤ 2 * ‖A u‖ := by
    intro u
    have := norm_sub_norm_le u (A u)
    rw [norm_sub_rev] at this
    linarith [hA u]
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have := hA2 u
    rw [hu, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj w
  refine ⟨fun i => (R u i).re, ?_, ?_⟩
  · rw [rcomb_re g hgs]
    have : comb g (R u) = w := hu
    rw [this, symm_of_sym hw]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    calc ‖(R u i).re‖ ≤ ‖R u i‖ := Complex.abs_re_le_norm _
      _ ≤ K * ‖u‖ := (norm_le_pi_norm _ i).trans (hKb u)
      _ ≤ 2 * K * ‖w‖ := by have := hA2 u; rw [hu] at this; nlinarith

end Lin
/-! ### Abstract multi-scale rounding -/

section Abs
variable {Cl I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V]

noncomputable def val (G : Cl → V) (f : Cl →₀ ℤ) : V := f.sum fun c k => k • G c

lemma val_add (G : Cl → V) (f g : Cl →₀ ℤ) : val G (f + g) = val G f + val G g :=
  Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _)

lemma val_sub (G : Cl → V) (f g : Cl →₀ ℤ) : val G (f - g) = val G f - val G g := by
  rw [eq_sub_iff_add_eq, ← val_add, sub_add_cancel]

lemma val_zero (G : Cl → V) : val G 0 = 0 := by simp [val]

lemma val_single (G : Cl → V) (c : Cl) (k : ℤ) : val G (Finsupp.single c k) = k • G c :=
  Finsupp.sum_single_index (by simp)

lemma val_sum {ι : Type} (G : Cl → V) (S : Finset ι) (f : ι → Cl →₀ ℤ) :
    val G (∑ i ∈ S, f i) = ∑ i ∈ S, val G (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [val_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, val_add, ih]

noncomputable def blk {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) : Cl →₀ ℤ :=
  ∑ i ∈ S, Finsupp.single (col i) (z i)

lemma val_blk {ι : Type} (G : Cl → V) (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) :
    val G (blk S col z) = ∑ i ∈ S, z i • G (col i) := by
  simp [blk, val_sum, val_single]

lemma blk_add {ι : Type} (S : Finset ι) (col : ι → Cl) (z z' : ι → ℤ) :
    blk S col (z + z') = blk S col z + blk S col z' := by
  simp [blk, sum_add_distrib]

lemma blk_apply {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) (c : Cl) :
    blk S col z c = ∑ i ∈ S, if col i = c then z i else 0 := by
  simp [blk, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma blk_nonneg {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) (hz : ∀ i ∈ S, 0 ≤ z i)
    (c : Cl) : 0 ≤ blk S col z c := by
  rw [blk_apply]; exact sum_nonneg fun i hi => by split_ifs <;> simp [hz i hi]

lemma blk_pos {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) (hz : ∀ i ∈ S, 0 ≤ z i)
    {i : ι} (hi : i ∈ S) (h : 0 < z i) : 0 < blk S col z (col i) := by
  rw [blk_apply]
  refine lt_of_lt_of_le (by simpa using h) (single_le_sum (f := fun i' => if col i' = col i then z i' else 0)
    (fun i' hi' => ?_) hi)
  split_ifs <;> simp [hz i' hi']

lemma blk_supp {ι : Type} (S : Finset ι) (col : ι → Cl) (z : ι → ℤ) {c : Cl}
    (h : blk S col z c ≠ 0) : ∃ i ∈ S, col i = c := by
  rw [blk_apply] at h
  obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at h with e
  · exact ⟨i, hi, e⟩
  · exact absurd rfl h

lemma supp_add {f g : Cl →₀ ℤ} {c : Cl} (h : (f + g) c ≠ 0) : f c ≠ 0 ∨ g c ≠ 0 := by
  by_contra! H; simp [H.1, H.2] at h

def Lat (G : Cl → V) (Z : V) : Prop := ∃ f, val G f = Z

lemma Lat.add {G : Cl → V} {Z W : V} (h : Lat G Z) (h' : Lat G W) : Lat G (Z + W) := by
  obtain ⟨f, rfl⟩ := h; obtain ⟨g, rfl⟩ := h'; exact ⟨f + g, val_add _ _ _⟩

lemma Lat.sub {G : Cl → V} {Z W : V} (h : Lat G Z) (h' : Lat G W) : Lat G (Z - W) := by
  obtain ⟨f, rfl⟩ := h; obtain ⟨g, rfl⟩ := h'; exact ⟨f - g, val_sub _ _ _⟩

lemma lat_val (G : Cl → V) (f : Cl →₀ ℤ) : Lat G (val G f) := ⟨f, rfl⟩

lemma lat_gen (G : Cl → V) (c : Cl) : Lat G (G c) := ⟨Finsupp.single c 1, by simp [val_single]⟩

/-- Bottom closure. -/
lemma bottom (G : Cl → V) (F : Set V) (hF : F.Finite) (hL : ∀ Z ∈ F, Lat G Z) (req : Finset Cl) :
    ∃ (C0 : Finset Cl) (R : V), Lat G R ∧ ∀ Z ∈ F, ∃ f : Cl →₀ ℤ, val G f = Z + R ∧
      (∀ c, 0 ≤ f c) ∧ (∀ c ∈ req, 0 < f c) ∧ ∀ c, f c ≠ 0 → c ∈ C0 := by
  choose! rep hrep using hL
  let C0 := req ∪ hF.toFinset.biUnion fun Z => (rep Z).support
  let N0 : ℤ := ∑ Z ∈ hF.toFinset, ∑ c ∈ C0, |rep Z c|
  have hN0 : 0 ≤ N0 := by positivity
  refine ⟨C0, val G (blk C0 id fun _ => N0 + 1), lat_val _ _, fun Z hZ => ?_⟩
  have hZF : Z ∈ hF.toFinset := hF.mem_toFinset.2 hZ
  have hsub : (rep Z).support ⊆ C0 := fun c hc =>
    mem_union_right _ (mem_biUnion.2 ⟨Z, hZF, hc⟩)
  have hb : ∀ c ∈ C0, |rep Z c| ≤ N0 := fun c hc =>
    (single_le_sum (f := fun c => |rep Z c|) (fun _ _ => abs_nonneg _) hc).trans
      (single_le_sum (f := fun Z => ∑ c ∈ C0, |rep Z c|) (fun _ _ => by positivity) hZF)
  have hpos : ∀ c ∈ C0, 0 < ((⇑(rep Z) + fun _ => N0 + 1 : Cl → ℤ)) c := fun c hc => by
    have := neg_abs_le (rep Z c); have := hb c hc; simp; linarith
  refine ⟨blk C0 id (⇑(rep Z) + fun _ => N0 + 1), ?_, blk_nonneg _ _ _ fun c hc => (hpos c hc).le,
    fun c hc => blk_pos _ _ _ (fun c hc => (hpos c hc).le) (mem_union_left _ hc)
      (hpos c (mem_union_left _ hc)), fun c hc => ?_⟩
  · rw [blk_add, val_add, val_blk]
    congr 1
    conv_rhs => rw [← hrep Z hZ]
    exact (Finsupp.sum_of_support_subset _ hsub (fun c k => k • G c) (by simp)).symm
  · obtain ⟨i, hi, rfl⟩ := blk_supp _ _ _ hc; exact hi

lemma map_val_blk (G : Cl → V) (N : V →+ (J → ℂ)) (col : I → Cl) (z : I → ℤ) :
    N (val G (blk univ col z)) = rcomb (fun i => N (G (col i))) fun i => z i := by
  simp [val_blk, rcomb, map_sum]; rfl

/-- One rounding step. -/
lemma rstep (g : I → J → ℂ) (c : I → ℝ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i, ‖g i‖ ≤ B) :
    ‖rcomb g c - rcomb g fun i => (round (c i) : ℝ)‖ ≤ Fintype.card I * (1 * B) := by
  rw [← rcomb_sub]
  exact norm_rcomb_le g _ zero_le_one hB (fun i => (abs_sub_round _).trans (by norm_num)) hg

lemma abs_round_le {x K : ℝ} (h : |x| ≤ K) : |((round x : ℤ) : ℝ)| ≤ K + 1 := by
  have := abs_sub_round x
  have := abs_sub_abs_le_abs_sub (round x : ℝ) x
  rw [abs_sub_comm] at this
  linarith

variable (G : Cl → V) (N : ℕ → V →+ (J → ℂ)) (col : ℕ → I → Cl)

noncomputable def L (t : ℕ) : I → J → ℂ := fun i => N t (G (col t i))

noncomputable def res (N1 : ℤ) (R0 : V) : ℕ → V
  | 0 => R0
  | q + 1 => res N1 R0 q + val G (blk univ (col (q + 1)) fun _ => N1 + 1)

lemma lat_res (N1 : ℤ) {R0 : V} (h : Lat G R0) : ∀ q, Lat G (res G col N1 R0 q)
  | 0 => h
  | q + 1 => (lat_res N1 h q).add (lat_val _ _)

lemma down_le (hdown : ∀ t Z, ‖N (t + 1) Z‖ ≤ ‖N t Z‖) (t : ℕ) (Z : V) :
    ∀ d, ‖N (t + d) Z‖ ≤ ‖N t Z‖
  | 0 => le_rfl
  | d + 1 => (hdown _ _).trans (down_le hdown t Z d)

lemma res_le (hdown : ∀ t Z, ‖N (t + 1) Z‖ ≤ ‖N t Z‖) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ t i, ‖L G N col t i‖ ≤ B) (N1 : ℤ) (hN1 : 0 ≤ N1) (R0 : V) :
    ∀ q, ‖N q (res G col N1 R0 q)‖ ≤ ‖N 0 R0‖ + q * (Fintype.card I * ((N1 + 1) * B))
  | 0 => by simp [res]
  | q + 1 => by
    rw [res, map_add]
    refine (norm_add_le _ _).trans ?_
    have h1 := (hdown q _).trans (res_le hdown hB hg N1 hN1 R0 q)
    rw [map_val_blk]
    have h2 := norm_rcomb_le (L G N col (q + 1)) (fun _ => ((N1 + 1 : ℤ) : ℝ)) (a := N1 + 1)
      (by positivity) hB (fun _ => by rw [abs_of_nonneg (by positivity)]; simp) (hg (q + 1))
    unfold L at h2
    push_cast at h2 ⊢
    linarith

lemma descent (μ κ B : ℝ) (hμ : 0 ≤ μ) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hup : ∀ t Z, ‖N t Z‖ ≤ μ * ‖N (t + 1) Z‖) (hg : ∀ t i, ‖L G N col t i‖ ≤ B)
    (hsol : ∀ t Z, Lat G Z → ∃ c, rcomb (L G N col t) c = N t Z ∧ ‖c‖ ≤ κ * ‖N t Z‖)
    (N1 : ℤ) (hN1 : κ * (μ * (Fintype.card I * (1 * B))) + 1 ≤ N1)
    (C0 : Finset Cl) (req : Finset Cl) (R0 : V)
    (h0 : ∀ Z, Lat G Z → ‖N 0 Z‖ ≤ μ * (Fintype.card I * (1 * B)) → ∃ f : Cl →₀ ℤ,
      val G f = Z + R0 ∧ (∀ c, 0 ≤ f c) ∧ (∀ c ∈ req, 0 < f c) ∧ ∀ c, f c ≠ 0 → c ∈ C0) :
    ∀ q Z, Lat G Z → ‖N q Z‖ ≤ μ * (Fintype.card I * (1 * B)) → ∃ f : Cl →₀ ℤ,
      val G f = Z + res G col N1 R0 q ∧ (∀ c, 0 ≤ f c) ∧ (∀ c ∈ req, 0 < f c) ∧
        ∀ c, f c ≠ 0 → c ∈ C0 ∨ ∃ t, t ≤ q ∧ ∃ i, col t i = c := by
  intro q
  induction q with
  | zero =>
    intro Z hZ hn
    obtain ⟨f, h1, h2, h3, h4⟩ := h0 Z hZ hn
    exact ⟨f, h1, h2, h3, fun c hc => Or.inl (h4 c hc)⟩
  | succ q ih =>
    intro Z hZ hn
    obtain ⟨c, hc, hcn⟩ := hsol (q + 1) Z hZ
    let z : I → ℤ := fun i => round (c i)
    have hz : ∀ i, 0 ≤ z i + (N1 + 1) := by
      intro i
      have h1 : |c i| ≤ κ * (μ * (Fintype.card I * (1 * B))) :=
        ((norm_le_pi_norm c i).trans hcn).trans (mul_le_mul_of_nonneg_left hn hκ)
      have h2 : |((z i : ℤ) : ℝ)| ≤ N1 := (abs_round_le h1).trans hN1
      have h3 : |z i| ≤ N1 := by exact_mod_cast h2
      have := neg_abs_le (z i); omega
    have hr : ‖N (q + 1) (Z - val G (blk univ (col (q + 1)) z))‖ ≤ Fintype.card I * (1 * B) := by
      rw [map_sub, ← hc, map_val_blk]; exact rstep _ c hB (hg _)
    obtain ⟨f, h1, h2, h3, h4⟩ := ih _ (hZ.sub (lat_val _ _))
      ((hup q _).trans (mul_le_mul_of_nonneg_left hr hμ))
    refine ⟨f + blk univ (col (q + 1)) (z + fun _ => N1 + 1), ?_, fun c => add_nonneg (h2 c)
      (blk_nonneg _ _ _ (fun i _ => hz i) c), fun c hc => add_pos_of_pos_of_nonneg (h3 c hc)
      (blk_nonneg _ _ _ (fun i _ => hz i) c), fun c hc => ?_⟩
    · rw [val_add, h1, blk_add, val_add, res]; abel
    · rcases supp_add hc with h | h
      · exact (h4 c h).imp_right fun ⟨t, ht, i, e⟩ => ⟨t, Nat.le_succ_of_le ht, i, e⟩
      · obtain ⟨i, -, e⟩ := blk_supp _ _ _ h; exact Or.inr ⟨q + 1, le_rfl, i, e⟩

/-- The full multi-scale construction. -/
lemma multiscale (σ : J → J) (μ κ B : ℝ) (hμ : 1 ≤ μ) (hκ : 0 < κ) (hB : 0 ≤ B)
    (hup : ∀ t Z, ‖N t Z‖ ≤ μ * ‖N (t + 1) Z‖) (hdown : ∀ t Z, ‖N (t + 1) Z‖ ≤ ‖N t Z‖)
    (hg : ∀ t i, ‖L G N col t i‖ ≤ B) (hsym : ∀ t Z, Lat G Z → Sym σ (N t Z))
    (hsol : ∀ t w, Sym σ w → ∃ c, rcomb (L G N col t) c = w ∧ ‖c‖ ≤ κ * ‖w‖)
    (hfin : ∀ K, {Z | Lat G Z ∧ ‖N 0 Z‖ ≤ K}.Finite) (req : Finset Cl)
    (T' : Finset Cl → ℕ → V) (hT' : ∀ C0 q, Lat G (T' C0 q)) (D' : Finset Cl → ℕ → ℝ) (hD' : ∀ C0 q, 0 < D' C0 q)
    (hDlin' : ∀ C0, Tendsto (fun q : ℕ => ((q : ℝ) + 1) / D' C0 q) atTop (𝓝 0))
    (g0 : I → J → ℂ) (cs : I → ℝ) (δ : ℝ) (hδ : 0 < δ) (hcs : ∀ i, δ ≤ cs i)
    (hL : Tendsto (L G N col) atTop (𝓝 g0))
    (hlim' : ∀ C0, Tendsto (fun q => (((D' C0 q)⁻¹ : ℝ) : ℂ) • N q (T' C0 q)) atTop (𝓝 (rcomb g0 cs))) :
    ∃ (C0 : Finset Cl) (Q : ℕ), ∀ q ≥ Q, ∃ f : Cl →₀ ℤ, val G f = T' C0 q ∧ (∀ c, 0 ≤ f c) ∧
      (∀ c ∈ req, 0 < f c) ∧ ∀ c, f c ≠ 0 → c ∈ C0 ∨ ∃ t, t ≤ q ∧ ∃ i, col t i = c := by
  have hμ0 : 0 ≤ μ := by linarith
  set ρ : ℝ := Fintype.card I * (1 * B) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  obtain ⟨C0, R0, hR0, h0⟩ := bottom G _ (hfin (μ * ρ)) (fun Z hZ => hZ.1) req
  have hT := hT' C0
  have hD := hD' C0
  have hDlin := hDlin' C0
  have hlim := hlim' C0
  set T := T' C0
  set D := D' C0
  obtain ⟨N1, hN1⟩ := exists_nat_ge (κ * (μ * ρ) + 1)
  have hdesc := descent G N col μ κ B hμ0 hκ.le hB hup hg (fun t Z hZ => hsol t _ (hsym t Z hZ)) N1 hN1
    C0 req R0 fun Z hZ hn => h0 Z ⟨hZ, hn⟩
  refine ⟨C0, ?_⟩
  rw [← eventually_atTop]
  set A : ℝ := Fintype.card I * (((N1 : ℤ) + 1) * B)
  have hA : 0 ≤ A := by positivity
  set A' : ℝ := ‖N 0 R0‖ + A
  have hres : Tendsto (fun q => (((D q)⁻¹ : ℝ) : ℂ) • N q (res G col N1 R0 q)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (by simpa using hDlin.const_mul A')
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hD q)).le, ← div_eq_inv_mul,
      mul_div_assoc', div_le_div_iff_of_pos_right (hD q)]
    refine (res_le G N col hdown hB hg N1 (by positivity) R0 q).trans ?_
    have := norm_nonneg (N 0 R0)
    have : (0 : ℝ) ≤ q := q.cast_nonneg
    change _ + q * A ≤ (‖N 0 R0‖ + A) * (q + 1)
    nlinarith
  have hLc : Tendsto (fun q => rcomb (L G N col q) cs) atTop (𝓝 (rcomb g0 cs)) :=
    ((by unfold rcomb; fun_prop : Continuous fun g : I → J → ℂ => rcomb g cs).tendsto g0).comp hL
  let r : ℕ → J → ℂ := fun q =>
    (((D q)⁻¹ : ℝ) : ℂ) • N q (T q - res G col N1 R0 q) - rcomb (L G N col q) cs
  have hr : Tendsto r atTop (𝓝 0) := by
    have := (hlim.sub hres).sub hLc
    simpa [r, smul_sub] using this
  have hsmall : ∀ᶠ q in atTop, ‖r q‖ < δ / (2 * κ) :=
    (tendsto_zero_iff_norm_tendsto_zero.1 hr).eventually (gt_mem_nhds (by positivity))
  have hbig : ∀ᶠ q in atTop, 2 ≤ D q * δ := by
    have : ∀ᶠ q : ℕ in atTop, ((q : ℝ) + 1) / D q < δ / 2 := hDlin.eventually (gt_mem_nhds (by positivity))
    filter_upwards [this] with q hq
    rw [div_lt_iff₀ (hD q)] at hq
    have : (0 : ℝ) ≤ q := q.cast_nonneg
    linarith
  filter_upwards [hsmall, hbig] with q hq hq2
  have hrs : Sym σ (r q) := (hsym q _ ((hT q).sub (lat_res G col N1 hR0 q))).smul _ |>.sub (Sym.rcomb _ (fun i => hsym q _ (lat_gen _ _)) cs)
  obtain ⟨c, hc, hcn⟩ := hsol q _ hrs
  let e : I → ℝ := D q • (cs + c)
  have he : rcomb (L G N col q) e = N q (T q - res G col N1 R0 q) := by
    simp only [e]
    rw [rcomb_smul, rcomb_add, hc]
    simp only [r, add_sub_cancel, smul_smul]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hD q).ne']; simp
  have hz : ∀ i ∈ univ, 0 ≤ round (e i) := by
    intro i _
    have h1 : |c i| ≤ δ / 2 := by
      refine ((norm_le_pi_norm c i).trans hcn).trans ?_
      rw [lt_div_iff₀ (by positivity)] at hq; linarith
    have h2 : 1 ≤ e i := by
      have := neg_abs_le (c i); have := hcs i
      change 1 ≤ D q * (cs i + c i)
      nlinarith [hD q]
    rw [round_eq]; exact Int.floor_nonneg.2 (by linarith)
  have hrem : ‖N q (T q - res G col N1 R0 q - val G (blk univ (col q) fun i => round (e i)))‖ ≤ μ * ρ := by
    rw [map_sub, ← he, map_val_blk]
    exact (rstep _ e hB (hg q)).trans (le_mul_of_one_le_left hρ0 hμ)
  obtain ⟨f, h1, h2, h3, h4⟩ := hdesc q _ (((hT q).sub (lat_res G col N1 hR0 q)).sub (lat_val _ _)) hrem
  refine ⟨f + blk univ (col q) fun i => round (e i), ?_, fun c => add_nonneg (h2 c) (blk_nonneg _ _ _ hz c),
    fun c hc => add_pos_of_pos_of_nonneg (h3 c hc) (blk_nonneg _ _ _ hz c), fun c hc => ?_⟩
  · rw [val_add, h1]; abel
  · rcases supp_add hc with h | h
    · exact (h4 c h).imp_right fun ⟨t, ht, i, e⟩ => ⟨t, ht, i, e⟩
    · obtain ⟨i, -, e⟩ := blk_supp _ _ _ h; exact Or.inr ⟨_, le_rfl, i, e⟩

end Abs
lemma csum_mem {R : Type} [CommRing R] (O : Subring R) (c : Col) {f : Bool → ℕ → R}
    (h : ∀ i l, f i l ∈ O) : csum c f ∈ O :=
  sum_mem fun s _ => by split_ifs; exacts [h _ _, zero_mem _]

lemma gen_mem {R : Type} [CommRing R] (O : Subring R) (pw : ℤ → R) (hw : ∀ k, pw k ∈ O)
    (p : Bool → R) (hp : ∀ i, p i ∈ O) (c : Col) (r : Bool) : lgen pw p c r ∈ O := by
  refine csum_mem O c fun i l => mul_mem ?_ (csum_mem O c fun j l => mul_mem (hw _) (hp j))
  split_ifs
  · exact hw _
  · exact zero_mem _

lemma map_csum {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (c : Col) (f : Bool → ℕ → R) :
    φ (csum c f) = csum c fun i l => φ (f i l) := by
  simp only [csum, map_sum]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

lemma map_gen {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (pw : ℤ → R) (p : Bool → R)
    (c : Col) (r : Bool) : φ (lgen pw p c r) = lgen (fun k => φ (pw k)) (fun i => φ (p i)) c r := by
  simp only [lgen, map_csum, map_mul]
  refine csum_congr c fun i l _ => ?_
  split_ifs <;> simp


lemma lgen_eq (x : ℝ) (p : Bool → ℝ) (c : Col) (r : Bool) :
    lgen (fun l => x ^ l) p c r = gen x p c r := by
  obtain ⟨i, j, l⟩ := c
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · cases i <;> cases j <;> cases r <;> simp [lgen, csum, live, slot, gen]
  · simp only [lgen, csum_pair i j l hl, gen, hl, ite_true, true_and, zpow_neg, zpow_natCast]
    cases i <;> cases j <;> cases r <;> simp <;> ring

/-- Package a solution as a `CyclicDatum`. -/
lemma datum_of (m : ℕ) (hm : 3 ≤ m) (C : Finset Col) (hc : ∀ c ∈ C, 2 * c.2.2 < m) (n : Col → ℕ)
    (hn : ∀ c ∈ C, 0 < n c) (h0 : (false, false, 0) ∈ C) (h1 : (false, false, 1) ∈ C)
    (h2 : (true, true, 1) ∈ C) (h3 : (false, true, 1) ∈ C) (x : ℝ) (p : Bool → ℝ)
    (hp : ∀ i, 0 < p i)
    (hG : ∀ r, ∑ c ∈ C, (n c : ℝ) * lgen (fun l => x ^ l) p c r = (x ^ m + (x ^ m)⁻¹ - 2) * p r) :
    Nonempty (CyclicDatum x) :=
  ⟨{ m := m, three_le := hm, cols := C, n := n, p := p, p_pos := hp, n_pos := hn, delay_lt := hc,
     has_single := h0, has_next := fun i => by cases i <;> assumption, has_link := h3,
     solves := fun r => by simpa only [lgen_eq] using hG r }⟩

end Fried.Core.Build
