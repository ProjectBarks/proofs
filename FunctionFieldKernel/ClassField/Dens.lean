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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Ext

/-! Density of completely split places. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

/-- Comparing prime sums along a map with bounded fibres. -/
theorem ZSys.zs_le_of_fib {ι κ : Type} (Z : ZSys ι) (W : ZSys κ) (π : κ → ι) (c : ι → ℝ)
    (A : Set κ) {s : ℝ} (hs : 1 < s) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i (T : Finset κ), (∀ j ∈ T, π j = i ∧ j ∈ A) → ∑ j ∈ T, W.wt s j ≤ c i)
    {C : ℝ} (hC : HasSum c C) : W.zs A s ≤ C := by
  classical
  refine hasSum_le_of_sum_le (W.hasSum_zs A hs) fun T => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := T.image π) (g := π) fun j hj => Finset.mem_image_of_mem _ hj]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (sum_le_hasSum _ (fun i _ => hc i) hC)
  rw [← Finset.sum_filter_of_ne (p := (· ∈ A)) fun j _ => Set.mem_of_indicator_ne_zero]
  refine (Finset.sum_congr rfl fun j hj => Set.indicator_of_mem (Finset.mem_filter.1 hj).2 _).trans_le
    (h i _ fun j hj => ?_)
  simp only [Finset.mem_filter] at hj
  exact ⟨hj.1.2, hj.2⟩

theorem ZSys.le_zs_of_fib {ι κ : Type} (Z : ZSys ι) (W : ZSys κ) (π : κ → ι) (c : ι → ℝ)
    (A : Set κ) {s : ℝ} (hs : 1 < s)
    (h : ∀ i, ∃ T : Finset κ, (∀ j ∈ T, π j = i ∧ j ∈ A) ∧ c i ≤ ∑ j ∈ T, W.wt s j)
    {C : ℝ} (hC : HasSum c C) : C ≤ W.zs A s := by
  classical
  refine hasSum_le_of_sum_le hC fun U => ?_
  choose T hT hle using h
  refine (Finset.sum_le_sum fun i _ => hle i).trans ?_
  rw [← Finset.sum_biUnion fun i _ i' _ hne => Finset.disjoint_left.2 fun j a b =>
    hne ((hT i j a).1.symm.trans (hT i' j b).1)]
  refine (Finset.sum_congr rfl (g := A.indicator (W.wt s)) fun j hj => ?_).trans_le
    (sum_le_hasSum _ (fun j _ => W.ind_nonneg A s j) (W.hasSum_zs A hs))
  obtain ⟨i, -, hj⟩ := Finset.mem_biUnion.1 hj
  rw [Set.indicator_of_mem (hT i j hj).2]

theorem ZSys.zs_le_add_finite {ι : Type} (Z : ZSys ι) {A B C : Set ι} (hC : C.Finite)
    (h : A ⊆ B ∪ C) : ∃ M : ℝ, ∀ s, 1 < s → Z.zs A s ≤ Z.zs B s + M :=
  ⟨_, fun s hs => (Z.zs_mono h hs).trans ((Z.zs_union_le B C hs).trans
    (add_le_add le_rfl (Z.zs_finite_le hC hs)))⟩

/-- A Galois extension containing a given separable extension. -/
theorem exists_galois_ext (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : Algebra L M),
      IsScalarTower K L M ∧ FiniteDimensional K M ∧ IsGalois K M := by
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  let p := minpoly K pb.gen
  have hp : p.Separable := Algebra.IsSeparable.isSeparable K pb.gen
  have : IsGalois K p.SplittingField := IsGalois.of_separable_splitting_field hp
  obtain ⟨r, hr⟩ := (Polynomial.SplittingField.splits p).exists_eval_eq_zero (f := p.map (algebraMap K _))
    (by rw [Polynomial.degree_map]; exact (minpoly.degree_pos pb.isIntegral_gen).ne')
  let f : L →ₐ[K] p.SplittingField := pb.lift r (by rwa [Polynomial.aeval_def, ← Polynomial.eval_map])
  let := f.toRingHom.toAlgebra
  exact ⟨p.SplittingField, _, _, _, IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm,
    inferInstance, inferInstance⟩

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]
variable [FF F K] [FF F L] [Finite F]

theorem wt_eq {w : Pl F L} (h : ine K w = 1) (s : ℝ) : (zsys F L).wt s w = (zsys F K).wt s (dn K w) := by
  simp only [ZSys.wt, zsys, deg_up (K := K) w, h, mul_one]

theorem wt_le_sq {w : Pl F L} (h : ine K w ≠ 1) {s : ℝ} (hs : 1 ≤ s) :
    (zsys F L).wt s w ≤ (zsys F K).wt s (dn K w) ^ 2 := by
  have h2 : 2 ≤ ine K w := by have := ine_pos (K := K) w; omega
  simp only [ZSys.wt, zsys, deg_up (K := K) w, ← pow_mul]
  exact pow_le_pow_of_le_one (Real.exp_pos _).le
    (((zsys F K).base_le_half hs).trans (by norm_num)) (Nat.mul_le_mul_left _ h2)

variable (K) in
/-- The places of `L` of residue degree one over `K`. -/
def deg1 : Set (Pl F L) := {w | ine K w = 1}

/-- Places of residue degree at least two contribute a bounded amount. -/
theorem zs_deg1_ge : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), lam s ≤ (zsys F L).zs (deg1 K) s + M := by
  obtain ⟨M, hM⟩ := abs_zall_sub_lam F L
  refine ⟨M + Module.finrank K L * ∑' v, (zsys F K).wt 2 v, ?_⟩
  filter_upwards [hM, self_mem_nhdsWithin] with s hM (hs : 1 < s)
  obtain ⟨h1, h2⟩ := (zsys F K).summable_wt_sq hs.le
  have h3 : (zsys F L).zs (deg1 K)ᶜ s ≤ Module.finrank K L * ∑' v, (zsys F K).wt s v ^ 2 := by
    refine (zsys F K).zs_le_of_fib (zsys F L) (dn K) _ _ hs (fun _ => by positivity)
      (fun v T hT => ?_) (h1.hasSum.mul_left _)
    refine (Finset.sum_le_card_nsmul _ _ _ fun w hw => (hT w hw).1 ▸ wt_le_sq (hT w hw).2 hs.le).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    exact (Finset.card_le_card fun w hw => mem_fib.2 (hT w hw).1).trans (card_fib_le v)
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Module.finrank K L))
  linarith [(abs_le.1 hM).1, (zsys F L).zs_add_compl (deg1 K) hs]

/-- `∑_{w ∈ A, f(w)=1} ≤ c ∑_{v ∈ B}` when at most `c` such `w` lie over each `v`. -/
theorem zs_deg1_le {A : Set (Pl F L)} {B : Set (Pl F K)} (c : ℕ) (hA : ∀ w ∈ A, ine K w = 1 ∧ dn K w ∈ B)
    (hc : ∀ v (T : Finset (Pl F L)), (∀ w ∈ T, dn K w = v ∧ w ∈ A) → T.card ≤ c) {s : ℝ} (hs : 1 < s) :
    (zsys F L).zs A s ≤ c * (zsys F K).zs B s := by
  refine (zsys F K).zs_le_of_fib (zsys F L) (dn K) _ _ hs
    (fun v => mul_nonneg (Nat.cast_nonneg _) ((zsys F K).ind_nonneg B s v)) (fun v T hT => ?_)
    (((zsys F K).hasSum_zs B hs).mul_left _)
  rcases T.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simpa using mul_nonneg (Nat.cast_nonneg _) ((zsys F K).ind_nonneg B s v)
  rw [Set.indicator_of_mem ((hT w hw).1 ▸ (hA w (hT w hw).2).2),
    Finset.sum_congr rfl fun w hw => (wt_eq (hA w (hT w hw).2).1 s).trans (by rw [(hT w hw).1]),
    Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v T hT) ((zsys F K).wt_nonneg s v)

theorem le_zs_deg1 {A : Set (Pl F L)} {B : Set (Pl F K)} (c : ℕ)
    (h : ∀ v ∈ B, ∃ T : Finset (Pl F L), c ≤ T.card ∧ ∀ w ∈ T, dn K w = v ∧ w ∈ A ∧ ine K w = 1)
    {s : ℝ} (hs : 1 < s) : c * (zsys F K).zs B s ≤ (zsys F L).zs A s := by
  refine (zsys F K).le_zs_of_fib (zsys F L) (dn K) _ _ hs (fun v => ?_)
    (((zsys F K).hasSum_zs B hs).mul_left _)
  by_cases hv : v ∈ B
  · obtain ⟨T, hc, hT⟩ := h v hv
    refine ⟨T, fun w hw => ⟨(hT w hw).1, (hT w hw).2.1⟩, ?_⟩
    rw [Set.indicator_of_mem hv,
      Finset.sum_congr rfl fun w hw => (wt_eq (hT w hw).2.2 s).trans (by rw [(hT w hw).1]),
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ((zsys F K).wt_nonneg s v)
  · exact ⟨∅, by simp, by simp [Set.indicator_of_notMem hv]⟩

/-- The completely split places have upper density at most `1/n`. -/
theorem zs_split_le : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
    Module.finrank K L * (zsys F K).zs {v | Split L v} s ≤ lam s + M := by
  obtain ⟨M, hM⟩ := abs_zall_sub_lam F L
  refine ⟨M, ?_⟩
  filter_upwards [hM, self_mem_nhdsWithin] with s hM (hs : 1 < s)
  have := le_zs_deg1 (A := Set.univ) (B := {v : Pl F K | Split L v}) (Module.finrank K L)
    (fun v hv => ⟨fib L v, (card_fib_of_split hv).ge, fun w hw =>
      ⟨mem_fib.1 hw, trivial, ine_of_split hv (mem_fib.1 hw)⟩⟩) hs
  linarith [(abs_le.1 hM).2]

/-- In a Galois extension the completely split places have lower density at least `1/n`. -/
theorem zs_split_ge [IsGalois K L] : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
    lam s ≤ Module.finrank K L * (zsys F K).zs {v | Split L v} s + M := by
  obtain ⟨M, hM⟩ := zs_deg1_ge (F := F) (K := K) (L := L)
  obtain ⟨M', hM'⟩ := (zsys F L).zs_le_add_finite (A := deg1 K) (B := {w | Split L (dn K w)})
    finite_ram fun w hw => by
      by_cases h : ram K w = 1
      · exact Or.inl ((split_dn_iff w).2 ⟨h, hw⟩)
      · exact Or.inr h
  refine ⟨M + M', ?_⟩
  filter_upwards [hM, self_mem_nhdsWithin] with s hM (hs : 1 < s)
  have := zs_deg1_le (A := {w : Pl F L | Split L (dn K w)}) (B := {v | Split L v})
    (Module.finrank K L) (fun w hw => ⟨ine_of_split hw rfl, hw⟩)
    (fun v T hT => (Finset.card_le_card fun w hw => mem_fib.2 (hT w hw).1).trans (card_fib_le v)) hs
  linarith [hM' s hs]

theorem infinite_not_split (h : 1 < Module.finrank K L) : {v : Pl F K | ¬ Split L v}.Infinite := by
  obtain ⟨M, hM⟩ := zs_split_le (F := F) (K := K) (L := L)
  obtain ⟨M', hM'⟩ := abs_zall_sub_lam F K
  have hn : (2 : ℝ) ≤ Module.finrank K L := by exact_mod_cast h
  refine (zsys F K).infinite_of_lam_le (c := 1 / 2) (M := max M 0 + M') (by norm_num) ?_
  filter_upwards [hM, hM', self_mem_nhdsWithin] with s h1 h2 (hs : 1 < s)
  have h3 := (zsys F K).zs_add_compl {v | Split L v} hs
  change _ ≤ (zsys F K).zs {v | Split L v}ᶜ s + _
  have h6 := (abs_le.1 h2).1
  have h4 := (zsys F K).zs_nonneg {v | Split L v} s
  generalize (zsys F K).zs {v | Split L v} s = x at *
  generalize (zsys F K).zs {v | Split L v}ᶜ s = y at *
  have h7 := mul_le_mul_of_nonneg_right hn h4
  linarith [le_max_left M 0, le_max_right M 0]

/-- Places with a place of residue degree one above them have positive lower density. -/
theorem zs_has_deg1_ge : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
    lam s ≤ Module.finrank K L * (zsys F K).zs (dn K '' deg1 (F := F) (L := L) K) s + M := by
  obtain ⟨M, hM⟩ := zs_deg1_ge (F := F) (K := K) (L := L)
  refine ⟨M, ?_⟩
  filter_upwards [hM, self_mem_nhdsWithin] with s hM (hs : 1 < s)
  have := zs_deg1_le (A := deg1 (F := F) (L := L) K) (B := dn K '' deg1 K)
    (Module.finrank K L) (fun w hw => ⟨hw, w, hw, rfl⟩)
    (fun v T hT => (Finset.card_le_card fun w hw => mem_fib.2 (hT w hw).1).trans (card_fib_le v)) hs
  linarith

/-- **Second inequality.** A surjective homomorphism from a ray class group of `K` onto `Q`
that kills the norms of the places of residue degree one has `|Q| ≤ [L : K]`. -/
theorem card_le_of_kills_deg1 [IsGalois K L] {S : Finset (Pl F K)} {e : ℕ} (hS : S.Nonempty)
    {Q : Type} [CommGroup Q] [Finite Q] (φ : away S →+ Additive Q) (hφ : Function.Surjective φ)
    (hk : ∀ x ∈ cong S e, φ (drop S (pdiv F x)) = 0)
    (hw : ∀ w : Pl F L, dn K w ∉ S → ine K w = 1 → ext φ (Finsupp.single (dn K w) 1) = 1) :
    Nat.card Q ≤ Module.finrank K L := by
  obtain ⟨M, hM⟩ := ray_density hS φ hφ hk
  obtain ⟨M', hM'⟩ := zs_deg1_ge (F := F) (K := K) (L := L)
  obtain ⟨M'', hM''⟩ := (zsys F L).zs_le_add_finite (A := deg1 K)
    (B := {w | ine K w = 1 ∧ dn K w ∉ S}) (up L S).finite_toSet fun w hw => by
      by_cases h : dn K w ∈ S
      · exact Or.inr (mem_up.2 h)
      · exact Or.inl ⟨hw, h⟩
  have hn : (0 : ℝ) < Module.finrank K L := by exact_mod_cast Module.finrank_pos
  have : (Nat.card Q : ℝ) ≤ Module.finrank K L := by
    refine le_of_mul_lam_le (M := Module.finrank K L * M + Nat.card Q * (M' + M'')) ?_
    filter_upwards [hM, hM', self_mem_nhdsWithin] with s h1 h2 (hs : 1 < s)
    have h3 := zs_deg1_le (A := {w : Pl F L | ine K w = 1 ∧ dn K w ∉ S})
      (B := {v | v ∉ S ∧ ext φ (Finsupp.single v 1) = 1})
      (Module.finrank K L) (fun w hw' => ⟨hw'.1, hw'.2, hw w hw'.2 hw'.1⟩)
      (fun v T hT => (Finset.card_le_card fun w hw => mem_fib.2 (hT w hw).1).trans (card_fib_le v)) hs
    have h4 := mul_le_mul_of_nonneg_left h1 hn.le
    have h5 := mul_le_mul_of_nonneg_left (show lam s ≤ _ + (M' + M'') by linarith [hM'' s hs] :
      lam s ≤ Module.finrank K L * (zsys F K).zs {v | v ∉ S ∧ ext φ (Finsupp.single v 1) = 1} s +
        (M' + M'')) (Nat.cast_nonneg (α := ℝ) (Nat.card Q))
    linarith
  exact_mod_cast this

section Tower
variable {M : Type} [Field M] [Algebra F M] [Algebra K M] [Algebra L M] [IsScalarTower F K M]
  [IsScalarTower F L M] [IsScalarTower K L M] [FiniteDimensional K M] [FiniteDimensional L M]
  [FF F M]

theorem dn_dn (u : Pl F M) : dn K (dn L u) = dn K u := TauCeti.Place.restrict_restrict u

theorem ram_tower (u : Pl F M) : ram K u = ram L u * ram K (dn L u) :=
  TauCeti.Place.ramificationIdx_restrict_mul u

theorem ine_tower (u : Pl F M) : ine K u = ine L u * ine K (dn L u) :=
  TauCeti.Place.relativeDegree_restrict_mul u

theorem split_of_tower [Algebra.IsSeparable K L] [Algebra.IsSeparable K M] {v : Pl F K}
    (h : Split M v) : Split L v := split_iff.2 fun w hw => by
  have h1 := dn_abv (L := M) w
  obtain ⟨a, b⟩ := split_iff.1 h (abv M w) (by rw [← dn_dn (L := L), h1, hw])
  rw [ram_tower (L := L), h1, mul_eq_one] at a
  rw [ine_tower (L := L), h1, mul_eq_one] at b
  exact ⟨a.2, b.2⟩
end Tower

/-- The completely split places of a separable extension have positive lower density. -/
theorem exists_zs_split_ge [Algebra.IsSeparable K L] : ∃ c > (0 : ℝ), ∃ M : ℝ,
    ∀ᶠ s in 𝓝[>] (1 : ℝ), c * lam s ≤ (zsys F K).zs {v | Split L v} s + M := by
  obtain ⟨M, _, _, _, _, _, _⟩ := exists_galois_ext K L
  let : Algebra F M := ((algebraMap K M).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply F K L, ← IsScalarTower.algebraMap_apply K L M,
      ← IsScalarTower.algebraMap_apply]
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  have := ff_ext F K M
  obtain ⟨C, hC⟩ := zs_split_ge (F := F) (K := K) (L := M)
  have hn : (0 : ℝ) < Module.finrank K M := by exact_mod_cast Module.finrank_pos
  refine ⟨1 / Module.finrank K M, by positivity, C / Module.finrank K M, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hC (hs : 1 < s)
  have := (zsys F K).zs_mono (A := {v | Split M v}) (B := {v | Split L v})
    (fun v hv => split_of_tower hv) hs
  rw [one_div_mul_eq_div, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  nlinarith

theorem infinite_split [Algebra.IsSeparable K L] : {v : Pl F K | Split L v}.Infinite := by
  obtain ⟨c, hc, M, hM⟩ := exists_zs_split_ge (F := F) (K := K) (L := L)
  exact (zsys F K).infinite_of_lam_le hc hM

end

end ClassField
