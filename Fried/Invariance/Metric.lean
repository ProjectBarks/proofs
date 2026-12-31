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

public import Fried.Invariance.Cone

/-! The flat `ℓ¹` pseudometric on the universal cover. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology Metric

noncomputable section

variable {S : Surface} {F : FlatStructure S} {α β : ℝ}

/-- A relation on a preconnected space that is an equivalence and holds near the diagonal
holds everywhere. -/
lemma forall_of_eventually {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (P : X → X → Prop) (hrefl : ∀ x, P x x) (hsymm : ∀ x y, P x y → P y x)
    (htrans : ∀ x y z, P x y → P y z → P x z) (hloc : ∀ x, ∀ᶠ y in 𝓝 x, P x y) (x y : X) :
    P x y := by
  have hcl : IsClopen {z | P x z} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      exact (hloc z).mono fun w hw hw' => hz (htrans _ _ _ hw' (hsymm _ _ hw))
    · rw [isOpen_iff_mem_nhds]
      intro z hz
      exact (hloc z).mono fun w hw => htrans _ _ _ hz hw
  have := hcl.eq_univ ⟨x, hrefl x⟩
  exact (this ▸ mem_univ y : y ∈ {z | P x z})

lemma flip_bdd (hα : 0 < α) (hβ : 0 < β) (x y : Cov S) :
    ∃ C, ∀ φ, FLip F α β φ → φ y - φ x ≤ C := by
  refine forall_of_eventually (fun x y => ∃ C, ∀ φ, FLip F α β φ → |φ y - φ x| ≤ C)
    (fun x => ⟨0, by simp⟩) (fun x y ⟨C, h⟩ => ⟨C, fun φ hφ => (abs_sub_comm (φ x) (φ y)).trans_le (h φ hφ)⟩)
    (fun x y z ⟨C, h⟩ ⟨D, h'⟩ => ⟨D + C, fun φ hφ =>
      (abs_sub_le _ (φ y) _).trans (add_le_add (h' φ hφ) (h φ hφ))⟩)
    (fun x => ((locCtl hα hβ x).small 1 one_pos).mono fun y h => ⟨1, h⟩) x y |>.imp
    fun C h φ hφ => (le_abs_self _).trans (h φ hφ)

variable (F) in
/-- The class of flat Lipschitz functions. -/
def fadm (hα : 0 < α) (hβ : 0 < β) : Adm (Cov S) :=
  ⟨FLip F α β, flip_const 0 hα.le hβ.le, fun _ => FLip.neg, flip_bdd hα hβ⟩

variable (F) in
/-- The flat `ℓ¹` pseudometric. -/
def fd (hα : 0 < α) (hβ : 0 < β) : Gauge (Cov S) := (fadm F hα hβ).gauge

variable (hα : 0 < α) (hβ : 0 < β)

lemma fd_le {x y : Cov S} {C : ℝ} (h : ∀ φ, FLip F α β φ → |φ y - φ x| ≤ C) :
    fd F hα hβ x y ≤ C := (fadm F hα hβ).dist_le fun φ hφ => (le_abs_self _).trans (h φ hφ)

lemma le_fd {φ : Cov S → ℝ} (hφ : FLip F α β φ) (x y : Cov S) : |φ y - φ x| ≤ fd F hα hβ x y :=
  (fadm F hα hβ).abs_le_dist hφ x y

lemma fd_small (u : Cov S) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ v in 𝓝 u, fd F hα hβ u v < ε :=
  ((locCtl hα hβ u).small (ε / 2) (half_pos hε)).mono fun _ h =>
    (fd_le hα hβ h).trans_lt (half_lt_self hε)

lemma continuous_fd (a : Cov S) : Continuous (fd F hα hβ a) :=
  continuous_iff_continuousAt.2 fun u => Metric.tendsto_nhds.2 fun ε hε =>
    (fd_small (F := F) hα hβ u hε).mono fun v hv => by
      rw [(fd F hα hβ).comm u v] at hv
      exact ((fd F hα hβ).abs_sub_le a v u).trans_lt hv

lemma flip_fd (a : Cov S) : FLip F α β (fd F hα hβ a) :=
  ⟨continuous_fd hα hβ a, fun c a' b γ h =>
    ((fd F hα hβ).abs_sub_le a _ _).trans (fd_le hα hβ fun φ hφ => by
      rw [abs_sub_comm]; exact hφ.2 c a' b γ h)⟩

lemma FLip.smul {φ : Cov S → ℝ} (hφ : FLip F α β φ) (δ : Deck S) :
    FLip F α β fun u => φ (δ • u) :=
  ⟨hφ.1.comp (continuous_const_smul δ), fun c a b γ h =>
    hφ.2 c a b (fun t => δ • γ t) ⟨h.mem, (continuous_const_smul δ).comp_continuousOn h.cont,
      h.tgt, h.proj⟩⟩

lemma fd_smul (δ : Deck S) (x y : Cov S) : fd F hα hβ (δ • x) (δ • y) = fd F hα hβ x y := by
  have key : ∀ (δ : Deck S) x y, fd F hα hβ (δ • x) (δ • y) ≤ fd F hα hβ x y := fun δ x y =>
    fd_le hα hβ fun φ hφ => le_fd hα hβ (hφ.smul δ) x y
  exact le_antisymm (key δ x y) (by simpa using key δ⁻¹ (δ • x) (δ • y))

/-- A lift of a map with derivative `±diag(l, 1/l)` stretches the flat metric by at most `l`. -/
lemma fd_map_le {l : ℝ} (hl : 1 ≤ l) {f : S ≃ₜ S} (hf : F.IsAffine f (stretch l))
    {T : C(Cov S, Cov S)} (hT : Lifts T f) (x y : Cov S) :
    fd F hα hβ (T x) (T y) ≤ l * fd F hα hβ x y := by
  have hl0 : 0 < l := by linarith
  refine (fadm F hα hβ).dist_map_le (fadm F hα hβ) T hl0 (fun φ hφ => hφ.pull hf hT hl0
    fun v => ?_) x y
  rw [l1_stretch hl0, ← l1_scale]
  have : l⁻¹ ≤ l := (inv_le_one_of_one_le₀ hl).trans hl
  unfold l1; gcongr

lemma fd_iterate_le {l : ℝ} (hl : 1 ≤ l) {f : S ≃ₜ S} (hf : F.IsAffine f (stretch l))
    {T : C(Cov S, Cov S)} (hT : Lifts T f) (n : ℕ) (x y : Cov S) :
    fd F hα hβ ((T : Cov S → Cov S)^[n] x) ((T : Cov S → Cov S)^[n] y) ≤
      l ^ n * fd F hα hβ x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (fd_map_le hα hβ hl hf hT _ _).trans (mul_le_mul_of_nonneg_left ih (by linarith))

/-- A property that holds locally with some parameters and is invariant holds uniformly. -/
lemma exists_uniform {P : Cov S → ℝ → ℝ → Prop}
    (hinv : ∀ (δ : Deck S) u r m, P (δ • u) r m → P u r m)
    (hmono : ∀ u r r' m m', 0 < r' → r' ≤ r → m ≤ m' → P u r m → P u r' m')
    (hloc : ∀ u, ∃ r > 0, ∃ m, ∀ᶠ v in 𝓝 u, P v r m) :
    ∃ r > 0, ∃ m > 0, ∀ u, P u r m := by
  obtain ⟨K, hK, hcov⟩ := exists_fund S
  choose r hr m hP using hloc
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover (fun u => {v | P v (r u) (m u)}) fun u _ => hP u
  obtain ⟨ε, hε, hεT⟩ : ∃ ε > 0, ∀ u ∈ T, ε ≤ r u := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨u, -, hu⟩ := T.exists_min_image r hne
      exact ⟨r u, hr u, hu⟩
  have hsum : 0 ≤ ∑ u ∈ T, |m u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨ε, hε, 1 + ∑ u ∈ T, |m u|, by linarith, fun u => ?_⟩
  obtain ⟨γ, hγ⟩ := hcov u
  obtain ⟨v, hv, hle⟩ := mem_iUnion₂.1 (hT hγ)
  have := Finset.single_le_sum (f := fun u => |m u|) (fun _ _ => abs_nonneg _) hv
  exact hinv γ u _ _ (hmono _ _ _ _ _ hε (hεT v hv) (by linarith [le_abs_self (m v)]) hle)

/-- An invariant, locally bounded gauge is coarsely dominated by the flat metric. -/
theorem fd_coarse (D : Gauge (Cov S)) (hinv : ∀ (δ : Deck S) x y, D (δ • x) (δ • y) = D x y)
    (hloc : ∀ u, ∃ M, ∀ᶠ v in 𝓝 u, D u v ≤ M) :
    ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x y, D x y ≤ A * fd F hα hβ x y + B := by
  obtain ⟨r, hr, M, hM, h⟩ := exists_uniform (S := S)
    (P := fun v r m => ∀ w, fd F hα hβ v w < r → D v w ≤ m)
    (fun δ u r m h w hw => by rw [← hinv δ, ← fd_smul hα hβ δ] at *; exact h _ hw)
    (fun u r r' m m' _ h1 h2 h w hw => (h w (hw.trans_le h1)).trans h2)
    fun u => by
      obtain ⟨M, hM⟩ := hloc u
      obtain ⟨φ, hφ, r, hr, hb⟩ := (locCtl (F := F) hα hβ u).barrier _ hM
      refine ⟨r, hr, 2 * M, ?_⟩
      filter_upwards [hb, hM] with v hv hvM w hw
      have : D u w ≤ M := (hv w ((le_abs_self _).trans_lt ((le_fd hα hβ hφ v w).trans_lt hw)))
      have := D.tri v u w
      rw [D.comm v u] at this
      linarith
  refine ⟨4 * M / r, M, by positivity, hM.le, (fadm F hα hβ).coarse_le D hr hM h fun φ hφ => ?_⟩
  have hlip : ∀ x y, fd F hα hβ x y < r / 2 → |φ y - φ x| ≤ fd F hα hβ x y := fun x y hxy =>
    abs_sub_le_iff.2 ⟨hφ x y hxy, by
      rw [(fd F hα hβ).comm x y] at hxy ⊢; exact hφ y x hxy⟩
  refine FLip.of_seg (K := ∅) (continuous_iff_continuousAt.2 fun u =>
    Metric.tendsto_nhds.2 fun ε hε => (fd_small (F := F) hα hβ u (lt_min hε (half_pos hr))).mono
      fun v hv => (hlip u v (hv.trans_le (min_le_right _ _))).trans_lt
        (hv.trans_le (min_le_left _ _))) finite_empty fun c a b γ hs t ht _ => ?_
  filter_upwards [(hs.contAt ht).eventually (fd_small (F := F) hα hβ _ (half_pos hr)),
    Icc_mem_nhds ht.1 ht.2] with s h1 h2
  exact (hlip _ _ h1).trans (fd_le hα hβ fun ψ hψ => hψ.sub hs (Ioo_subset_Icc_self ht) h2)

end
end Fried.Invariance
