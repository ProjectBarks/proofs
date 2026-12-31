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

public import Fried.Final.SeamCocycle

/-! Lifts of the tiles to the universal cover, their labels in the tree, and the coarse upper
bound for differences of depth. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Final

open Set Filter Topology Fried.Growth Fried.Invariance

noncomputable section

open Classical

/-- Clamp to `[0, l]`. -/
def clamp1 (l t : ℝ) : ℝ := max 0 (min l t)

lemma clamp1_mem {l : ℝ} (hl : 0 ≤ l) (t : ℝ) : clamp1 l t ∈ Icc 0 l :=
  ⟨le_max_left _ _, max_le hl (min_le_left _ _)⟩

lemma clamp1_eq {l t : ℝ} (h : t ∈ Icc 0 l) : clamp1 l t = t := by
  rw [clamp1, min_eq_right h.2, max_eq_right h.1]

@[fun_prop] lemma continuous_clamp1 (l : ℝ) : Continuous (clamp1 l) := by
  unfold clamp1; fun_prop

variable {S : Surface} {F : FlatStructure S} {ι E : Type} [Fintype E]

/-- A lifted tile. -/
abbrev LT (S : Surface) (ι : Type) := ι × Deck S

namespace Tiling
variable (T : Tiling F ι)

/-- Clamp to the box of tile `i`. -/
def clp (i : ι) (p : Plane) : Plane := (clamp1 (T.len i false) p.1, clamp1 (T.len i true) p.2)

lemma clp_mem (i : ι) (p : Plane) : T.clp i p ∈ T.box i :=
  ⟨clamp1_mem (T.len_pos i false).le _, clamp1_mem (T.len_pos i true).le _⟩

lemma clp_eq {i : ι} {p : Plane} (hp : p ∈ T.box i) : T.clp i p = p :=
  Prod.ext (clamp1_eq hp.1) (clamp1_eq hp.2)

lemma zero_mem_box (i : ι) : ((0, 0) : Plane) ∈ T.box i :=
  ⟨⟨le_rfl, (T.len_pos i false).le⟩, ⟨le_rfl, (T.len_pos i true).le⟩⟩

lemma exists_base (i : ι) : ∃ f : C(Plane, Cov S), ∀ p, pr (f p) = T.gp i (T.clp i p) := by
  have hc : Continuous fun p => T.gp i (T.clp i p) :=
    (T.cont_gp i).comp_continuous (by unfold clp; fun_prop) (T.clp_mem i)
  obtain ⟨f, -, hf⟩ := exists_lift ⟨_, hc⟩ 0 (above _) (pr_above _)
  exact ⟨f, hf⟩

/-- The parametrization of a lifted tile. -/
def lf (a : LT S ι) (p : Plane) : Cov S := a.2 • (T.exists_base a.1).choose p

lemma cont_lf (a : LT S ι) : Continuous (T.lf a) :=
  (continuous_const_smul a.2).comp (T.exists_base a.1).choose.continuous

lemma pr_lf (a : LT S ι) {p : Plane} (hp : p ∈ T.box a.1) : pr (T.lf a p) = T.gp a.1 p := by
  rw [lf, pr_smul, (T.exists_base a.1).choose_spec, T.clp_eq hp]

/-- The points of a lifted tile. -/
def K (a : LT S ι) : Set (Cov S) := T.lf a '' T.box a.1

/-- The coordinate of `u` in the lifted tile `a`. -/
def lc (a : LT S ι) (u : Cov S) : Plane := GeoSeams.crd (T := T) a.1 (pr u)

lemma lc_lf {a : LT S ι} {p : Plane} (hp : p ∈ T.box a.1) : T.lc a (T.lf a p) = p := by
  rw [lc, T.pr_lf a hp, GeoSeams.crd_gp hp]

lemma lc_spec {a : LT S ι} {u : Cov S} (h : u ∈ T.K a) :
    T.lc a u ∈ T.box a.1 ∧ T.lf a (T.lc a u) = u := by
  obtain ⟨p, hp, rfl⟩ := h
  rw [T.lc_lf hp]; exact ⟨hp, rfl⟩

lemma pr_mem {a : LT S ι} {u : Cov S} (h : u ∈ T.K a) : pr u ∈ T.gp a.1 '' T.box a.1 := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, hp, (T.pr_lf a hp).symm⟩

lemma exists_lt (i : ι) {p : Plane} (hp : p ∈ T.box i) {u : Cov S} (h : pr u = T.gp i p) :
    ∃ δ : Deck S, T.lf (i, δ) p = u :=
  exists_smul (((T.exists_base i).choose_spec p).trans (by rw [T.clp_eq hp, h]))

lemma exists_K (u : Cov S) : ∃ a, u ∈ T.K a := by
  obtain ⟨i, p, hp, h⟩ := T.cover (pr u)
  have hp' : p.swap ∈ T.box i := hp.symm
  obtain ⟨δ, hδ⟩ := T.exists_lt i hp' h.symm
  exact ⟨(i, δ), _, hp', hδ⟩

lemma isCompact_K (a : LT S ι) : IsCompact (T.K a) := (T.isCompact_box _).image (T.cont_lf a)

lemma locallyFinite_K : LocallyFinite T.K := fun u => by
  have := T.finite
  obtain ⟨L, hL, hLn⟩ := exists_compact_mem_nhds u
  refine ⟨L, hLn, ?_⟩
  refine (finite_iUnion fun i => (finite_smul_inter
    ((T.isCompact_box i).image (T.exists_base i).choose.continuous) hL).image
      fun δ => ((i, δ) : LT S ι)).subset ?_
  rintro ⟨i, δ⟩ ⟨_, ⟨p, hp, rfl⟩, hu⟩
  exact mem_iUnion.2 ⟨i, δ, ⟨_, ⟨p, hp, rfl⟩, hu⟩, rfl⟩

/-- A chosen lifted tile through `u`. -/
def tileOf (u : Cov S) : LT S ι := (T.exists_K u).choose

lemma mem_tileOf (u : Cov S) : u ∈ T.K (T.tileOf u) := (T.exists_K u).choose_spec

/-- `u` and `v` lie in lifted tiles that meet. -/
def Near (u v : Cov S) : Prop :=
  ∃ a b w, u ∈ T.K a ∧ v ∈ T.K b ∧ w ∈ T.K a ∧ w ∈ T.K b

lemma eventually_near (u : Cov S) : ∀ᶠ v in 𝓝 u, T.Near u v := by
  filter_upwards [eventually_mem_of_mem T.locallyFinite_K (fun a => (T.isCompact_K a).isClosed) u]
    with v hv
  exact ⟨_, _, u, T.mem_tileOf u, T.mem_tileOf v, T.mem_tileOf u, hv _ (T.mem_tileOf v)⟩

lemma Near.smul {u v : Cov S} (h : T.Near u v) (δ : Deck S) : T.Near (δ • u) (δ • v) := by
  have key : ∀ a : LT S ι, ∀ w ∈ T.K a, δ • w ∈ T.K (a.1, δ * a.2) := by
    rintro a _ ⟨p, hp, rfl⟩; exact ⟨p, hp, mul_smul _ _ _⟩
  obtain ⟨a, b, w, h1, h2, h3, h4⟩ := h
  exact ⟨_, _, _, key a u h1, key b v h2, key a w h3, key b w h4⟩

/-- Functions with bounded oscillation between nearby points. -/
def nadm (M : ℝ) (hM : 0 ≤ M) : Adm (Cov S) where
  P φ := ∀ u v, T.Near u v → |φ v - φ u| ≤ M
  zero _ _ _ := by simpa using hM
  neg φ h u v huv := by rw [show -φ v - -φ u = φ u - φ v by ring, abs_sub_comm]; exact h u v huv
  bdd x y := (forall_of_eventually
    (fun x y => ∃ C, ∀ φ : Cov S → ℝ, (∀ u v, T.Near u v → |φ v - φ u| ≤ M) → |φ y - φ x| ≤ C)
    (fun x => ⟨0, by simp⟩)
    (fun x y ⟨C, h⟩ => ⟨C, fun φ hφ => (abs_sub_comm (φ x) (φ y)).trans_le (h φ hφ)⟩)
    (fun x y z ⟨C, h⟩ ⟨D, h'⟩ => ⟨D + C, fun φ hφ =>
      (abs_sub_le _ (φ y) _).trans (add_le_add (h' φ hφ) (h φ hφ))⟩)
    (fun x => (T.eventually_near x).mono fun y h => ⟨M, fun φ hφ => hφ x y h⟩) x y).imp
    fun C h φ hφ => (le_abs_self _).trans (h φ hφ)

/-- A function with bounded oscillation between nearby points is coarsely Lipschitz. -/
lemma exists_coarse {M : ℝ} (hM : 0 ≤ M) : ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ φ : Cov S → ℝ, (∀ u v, T.Near u v → |φ v - φ u| ≤ M) →
      ∀ x y, φ y - φ x ≤ A * fd F one_pos one_pos x y + B := by
  let A := T.nadm M hM
  have key : ∀ (δ : Deck S) x y, A.dist (δ • x) (δ • y) ≤ A.dist x y := fun δ x y =>
    A.dist_le fun φ hφ => A.le_dist (φ := fun u => φ (δ • u))
      (fun u v h => hφ _ _ (Near.smul T h δ)) x y
  obtain ⟨a, b, ha, hb, h⟩ := fd_coarse (F := F) one_pos one_pos A.gauge
    (fun δ x y => le_antisymm (key δ x y) (by simpa using key δ⁻¹ (δ • x) (δ • y)))
    fun u => ⟨M, (T.eventually_near u).mono fun v hv =>
      A.dist_le fun φ hφ => (le_abs_self _).trans (hφ u v hv)⟩
  exact ⟨a, b, ha, hb, fun φ hφ x y => (A.le_dist hφ x y).trans (h x y)⟩

end Tiling

/-! ### Bounded displacement in the tree -/

section
variable {A B Q : Type} {G : HalfGluing A B Q}

/-- `σ` moves every point of the tree by at most `M`. -/
def Disp (M : ℕ) (σ : Equiv.Perm (Fib G)) : Prop :=
  ∀ u, dep1 (σ u) ≤ dep1 u + M ∧ dep1 u ≤ dep1 (σ u) + M

lemma Disp.mono {M N : ℕ} {σ : Equiv.Perm (Fib G)} (h : Disp M σ) (hMN : M ≤ N) : Disp N σ :=
  fun u => by have := h u; omega

lemma Disp.mul {M N : ℕ} {σ τ : Equiv.Perm (Fib G)} (h : Disp M σ) (h' : Disp N τ) :
    Disp (M + N) (σ * τ) := fun u => by
  have := h (τ u); have := h' u; rw [Equiv.Perm.mul_apply]; omega

lemma Disp.inv {M : ℕ} {σ : Equiv.Perm (Fib G)} (h : Disp M σ) : Disp M σ⁻¹ := fun u => by
  have := h (σ⁻¹ u)
  rw [show σ (σ⁻¹ u) = u from σ.apply_symm_apply u] at this
  exact this.symm

lemma disp_one : Disp 0 (1 : Equiv.Perm (Fib G)) := fun u => ⟨le_rfl, le_rfl⟩

lemma disp_mv (e : Ed Q) : Disp 1 ((tree G).mv e) := fun u => by
  have := dep_mv (G := G) (fun _ => 1) e u
  have : ew G (fun _ => 1) e ≤ 1 := by unfold ew; split_ifs <;> simp
  simp only [dep1]; omega

lemma disp_row (P : Patch G) (a : ℕ) : Disp a (P.row (tree G) a) := by
  induction a with
  | zero => exact disp_one
  | succ a ih => exact ((disp_mv _).mul ih).mono (by omega)

lemma disp_col (P : Patch G) (a b : ℕ) : Disp (a + b) (P.col (tree G) a b) := by
  induction b with
  | zero => exact disp_row P a
  | succ b ih => exact ((disp_mv _).mul ih).mono (by omega)

lemma disp_T (P : Patch G) (a b : ℕ) : Disp (P.M + b + 1) (P.T (tree G) a b) := by
  unfold Patch.T
  split_ifs
  · exact (disp_col P a b).mono (by omega)
  · exact ((disp_mv _).mul (disp_col P _ b)).mono (by omega)

lemma exists_disp_finite {X : Set (Equiv.Perm (Fib G))} (hX : X.Finite)
    (h : ∀ σ ∈ X, ∃ M, Disp M σ) : ∃ M, ∀ σ ∈ X, Disp M σ := by
  choose! M hM using h
  obtain ⟨N, hN⟩ := (hX.image M).bddAbove
  exact ⟨N, fun σ hσ => (hM σ hσ).mono (hN ⟨σ, hσ, rfl⟩)⟩

end

/-! ### Labels -/

namespace GeoSeams
variable {T : Tiling F ι} (H : GeoSeams T E) [Finite ι] (W : Wt H.Z)

/-- The fiber of the tree. -/
abbrev Fb := Fib (W.G H.noBigon)

/-- A global labeling of the lifted tiles by permutations. -/
lemma exists_labels : ∃ Λ : LT S ι → Equiv.Perm (H.Fb W), ∀ a b u, u ∈ T.K a → u ∈ T.K b →
    H.tr W (tree _) a.1 b.1 (pr u) * Λ a = Λ b := by
  have : CCocycle T.K fun a b u (ρ : Equiv.Perm (H.Fb W)) =>
      H.tr W (tree _) a.1 b.1 (pr u) * ρ :=
    { fin := T.locallyFinite_K
      closed := fun a => (T.isCompact_K a).isClosed
      conn := fun a => ((isPreconnected_Icc.prod isPreconnected_Icc)).image _
        (T.cont_lf a).continuousOn
      nonempty := fun a => ⟨_, _, T.zero_mem_box a.1, rfl⟩
      cover := T.exists_K
      self := fun a u _ ρ => by rw [tr_self, one_mul]
      comp := fun a b c u ha hb hc ρ => by
        rw [← mul_assoc, H.tr_comp W _ (T.pr_mem ha) (T.pr_mem hb) (T.pr_mem hc)]
      loc := fun a b u ha hb => by
        filter_upwards [continuous_pr.continuousAt.eventually
          (H.tr_loc W (tree _) (T.pr_mem ha) (T.pr_mem hb))] with v hv hva hvb
        rw [hv (T.pr_mem hva) (T.pr_mem hvb)] }
  exact this.exists_labels 1

lemma exists_disp : ∃ M : ℕ, ∀ a b : LT S ι, ∀ u ∈ T.K a, u ∈ T.K b →
    Disp M (H.tr W (tree _) a.1 b.1 (pr u)) := by
  have tv : ∀ i x, ∃ M, Disp M (H.tv W (tree _) i x) := fun i x => ⟨_, disp_T _ _ _⟩
  obtain ⟨M, hM⟩ := exists_disp_finite (H.finite_tr W (tree _)) (by
    rintro _ ⟨i, j, x, -, -, rfl⟩
    unfold tr
    split_ifs
    · exact ⟨_, (disp_T _ _ _).inv.mul (disp_T _ _ _)⟩
    · obtain ⟨m, hm⟩ := tv j x; obtain ⟨n, hn⟩ := tv i x
      exact ⟨_, hm.inv.mul hn⟩)
  exact ⟨M, fun a b u ha hb => hM _ ⟨_, _, _, T.pr_mem ha, T.pr_mem hb, rfl⟩⟩

end GeoSeams
end
end Fried.Final
