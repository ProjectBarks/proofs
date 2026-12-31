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

public import Fried.Surface.Fan

/-! Every gluing is realized by a closed oriented surface. -/

@[expose] public section


namespace Fried.Surface

open Set Filter Topology Function

noncomputable section

lemma sq_zero (ρ : ℝ) : sqA ρ 0 = ρ ∧ sqB ρ 0 = 0 := by norm_num [sqA, sqB]
lemma sq_one (ρ : ℝ) : sqA ρ 1 = 0 ∧ sqB ρ 1 = ρ := by norm_num [sqA, sqB]

lemma sq_mem {ρ θ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    sqA ρ θ ∈ Icc (0 : ℝ) 1 ∧ sqB ρ θ ∈ Icc (0 : ℝ) 1 ∧ max (sqA ρ θ) (sqB ρ θ) = ρ := by
  obtain ⟨a, b, c, d, e⟩ := sq_spec hρ hθ
  exact ⟨⟨a, c.trans hρ.2⟩, ⟨b, d.trans hρ.2⟩, e⟩

variable {A B Q : Type} {G : Fried.Gluing A B Q}

namespace Space

def fsec (G : Fried.Gluing A B Q) (q : Q) (k : ℕ) (p : ℝ × ℝ) : Space G :=
  cpt G ((nxt G)^[k] (q, 0)) (sqA p.1 p.2) (sqB p.1 p.2)

lemma radS_fsec (q : Q) (k : ℕ) {ρ θ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    radS (fsec G q k (ρ, θ)) = ρ := by
  obtain ⟨a, b, e⟩ := sq_mem hρ hθ
  rw [fsec, radS_cpt _ a b, e]

lemma fsec_zero (q : Q) (k : ℕ) (θ : ℝ) : fsec G q k (0, θ) = pt G q (0, 0) := by
  simp only [fsec, sqA, sqB, zero_mul]; exact cpt_iter_zero q k

lemma cpt_inj {c c' : Q × Fin 4} {a b a' b' : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (ha' : a' ∈ Ioo (0 : ℝ) 1) (hb' : b' ∈ Ico (0 : ℝ) 1) (h : cpt G c a b = cpt G c' a' b') :
    c = c' ∧ a = a' ∧ b = b' := by
  rw [cpt, cpt, pt_eq_iff (loc_mem _ (Ioo_subset_Icc_self ha) (Ico_subset_Icc_self hb))
    (loc_mem _ (Ioo_subset_Icc_self ha') (Ico_subset_Icc_self hb'))] at h
  have := dec_nf G c.1 c.2 ha.1 ha.2 hb.1 hb.2
  rw [h, dec_nf G c'.1 c'.2 ha'.1 ha'.2 hb'.1 hb'.2] at this
  simpa [eq_comm] using this

lemma fsec_image (q : Q) : {x | ∃ k < nsec G q, ∃ ρ ∈ Ico (0 : ℝ) 1, ∃ θ ∈ Ico (0 : ℝ) 1,
    fsec G q k (ρ, θ) = x} = star G q := by
  ext x
  constructor
  · rintro ⟨k, -, ρ, hρ, θ, hθ, rfl⟩
    obtain ⟨a, b, c, d, e⟩ := sq_spec (Ico_subset_Icc_self hρ) (Ico_subset_Icc_self hθ)
    refine ⟨by rw [radS_fsec q k (Ico_subset_Icc_self hρ) (Ico_subset_Icc_self hθ)]; exact hρ.2, ?_⟩
    rw [fsec, nearS_cpt _ ⟨a, c.trans_lt hρ.2⟩ ⟨b, d.trans_lt hρ.2⟩, cpt_iter_zero]
  · rintro ⟨h1, h2⟩
    induction x using ind with | h r p hp => ?_
    rw [radS_pt r hp] at h1
    rw [nearS_pt r hp, nearV, cpt_zero] at h2
    obtain ⟨k, hk, e⟩ := reach G (vert_eq_of_pt h2.symm)
    obtain ⟨a, ha, b, hb, e0⟩ := exists_cpt (G := G) r hp h1
    rw [← e0]
    obtain ⟨θ, hθ, e1, e2⟩ := sq_surj ha.1 hb.1
    have hρ : max a b ∈ Ico (0 : ℝ) 1 := ⟨le_max_of_le_left ha.1, max_lt ha.2 hb.2⟩
    rcases hθ.2.eq_or_lt with rfl | hθ'
    · refine ⟨(k + 1) % nsec G q, Nat.mod_lt _ (nsec_pos G q), _, hρ, 0, ⟨le_rfl, one_pos⟩, ?_⟩
      rw [(sq_one _).1] at e1; rw [(sq_one _).2] at e2
      have : (nxt G)^[(k + 1) % nsec G q] (q, 0) = nxt G (r, nearI p) := by
        rw [← e, ← iterate_succ_apply' (nxt G)]; exact iterate_mod_minimalPeriod_eq
      simp only [fsec, this, (sq_zero _).1, (sq_zero _).2]
      rw [← cpt_nxt _ (Ico_subset_Icc_self hρ), e1, e2]
    · exact ⟨k, hk, _, hρ, θ, ⟨hθ.1, hθ'⟩, by simp only [fsec, e, e1, e2]⟩

/-- The fan around the vertex at the lower-left corner of `q`. -/
def fan (G : Fried.Gluing A B Q) (q : Q) : Fan (Space G) where
  N := nsec G q
  pos := nsec_pos G q
  sec := fsec G q
  cont k := ((continuous_pt _).comp ((continuous_loc _).comp
    (continuous_sqA.prodMk continuous_sqB))).continuousOn
  glue k ρ hρ := by
    simp only [fsec, (sq_one _).1, (sq_one _).2, (sq_zero _).1, (sq_zero _).2]
    rw [iterate_succ_apply', cpt_nxt _ hρ]
  per k := by funext p; simp only [fsec, nxt_iter_add]
  center k θ _ := by rw [fsec_zero, fsec_zero]
  inj k hk l hl ρ hρ ρ' hρ' θ hθ θ' hθ' h := by
    have r1 := Ioo_subset_Icc_self hρ
    have t1 := Ico_subset_Icc_self hθ
    have t2 := Ico_subset_Icc_self hθ'
    obtain rfl : ρ = ρ' := by rw [← radS_fsec (G := G) q k r1 t1, h, radS_fsec q l hρ' t2]
    obtain ⟨-, b, c, d, -⟩ := sq_spec r1 t1
    obtain ⟨-, b', c', d', -⟩ := sq_spec r1 t2
    obtain ⟨e, e1, e2⟩ := cpt_inj ⟨sqA_pos hρ.1 hθ.2, c.trans_lt hρ.2⟩ ⟨b, d.trans_lt hρ.2⟩
      ⟨sqA_pos hρ.1 hθ'.2, c'.trans_lt hρ.2⟩ ⟨b', d'.trans_lt hρ.2⟩ h
    exact ⟨iterate_injOn_Iio_minimalPeriod hk hl e, sq_inj hρ.1 e1 e2 hρ.1.le⟩
  ne_center l _ ρ' hρ' θ' hθ' h := by
    have := congrArg radS h
    rw [radS_fsec q l (Ioc_subset_Icc_self hρ') (Ico_subset_Icc_self hθ'),
      radS_fsec q 0 zero_mem01 zero_mem01] at this
    exact hρ'.1.ne' this
  isOpen := by rw [fsec_image]; exact isOpen_star q

lemma fan_image (q : Q) : (fan G q).g '' Metric.ball 0 1 = star G q :=
  (fan G q).image_g.trans (fsec_image q)

lemma exists_any_chart (x : Space G) : ∃ e : Chart (Space G), x ∈ e.source := by
  by_cases h : x ∈ verts G
  · obtain ⟨q, rfl⟩ := h
    have := (fan G q).mem_chart
    rw [show (fan G q).sec 0 (0, 0) = pt G q (0, 0) from fsec_zero q 0 0] at this
    exact ⟨_, this⟩
  · obtain ⟨q, i, h⟩ := exists_chart h
    exact ⟨_, h⟩

end Space

open Space

/-- The surface glued from the cells of `G`. -/
def surface (G : Fried.Gluing A B Q) : Fried.Surface where
  carrier := Space G
  locallyEuclidean := exists_any_chart
  atlas := Space.atlas G
  atlas_finite_compl := by
    have := G.finite
    refine (finite_range fun q => pt G q (0, 0)).subset fun x hx => ?_
    by_contra h
    obtain ⟨q, i, hi⟩ := exists_chart h
    exact hx _ ⟨q, i, rfl⟩ hi
  atlas_oriented := by
    rintro _ ⟨q, i, rfl⟩ _ ⟨r, j, rfl⟩ x hx
    exact chartsAgreeAt_of_affine hx (by simp) (chart_transition q r i j hx)

/-- A parametrization that is affine with positive determinant in cell `q` near `p` is
positive. -/
lemma positiveAt_cell (q : Q) {g : Plane → Space G} {U : Set Plane} {p : Plane} {M : Mat2}
    (c : Plane) (hM : 0 < M.det) (hU : U ∈ 𝓝 p) (hp : act M p + c ∈ openSq)
    (hg : ∀ᶠ z in 𝓝 p, g z = pt G q (act M z + c)) : (surface G).PositiveAt g U p := by
  have hc : Continuous fun z => act M z + c := (continuous_act M).add continuous_const
  have hn : ∀ᶠ z in 𝓝 p, act M z + c ∈ openSq := hc.continuousAt (isOpen_openSq.mem_nhds hp)
  refine Fried.Surface.positiveAt_of_affine (S := surface G) (e := chart G q 0) (Exists.intro q ⟨0, rfl⟩) ?_ ?_ hM
    ⟨c, ?_⟩
  · rw [hg.self_of_nhds]; exact pt_mem_chart q hp
  · filter_upwards [hU, hn, hg] with z h1 h2 h3
    exact ⟨h1, by rw [h3]; exact pt_mem_chart q h2⟩
  · filter_upwards [hn, hg] with z h2 h3
    rw [h3]; exact chart_pt q h2

lemma half_mem_open : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSq := by norm_num [mem_openSq]

/-- The realization of `G`. -/
def realization (G : Fried.Gluing A B Q) : Realization G (surface G) where
  cell := pt G
  continuousOn q := (continuous_pt q).continuousOn
  surj x := ⟨_, _, norm_mem' x, pt_norm x⟩
  eq_iff _ _ _ hp _ hp' := pt_eq_iff_glue hp hp'
  oriented q := positiveAt_cell (M := 1) q 0 (by simp) (isOpen_openSq.mem_nhds half_mem_open)
    (by simpa using half_mem_open) (Eventually.of_forall fun z => by simp)

@[simp] lemma realization_cell (q : Q) (p : Plane) : (realization G).cell q p = pt G q p := rfl

/-- Every connected gluing is realized by a surface. -/
theorem realize : Fried.Contract.Realize := fun _ _ _ G => ⟨surface G, ⟨realization G⟩⟩

end
end Fried.Surface
