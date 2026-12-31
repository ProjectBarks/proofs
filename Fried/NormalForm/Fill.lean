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

public import Fried.NormalForm.Aspherical

/-! Filling squares and cubes with prescribed boundary. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth (cl cl_mem cl_eq continuous_cl cl_of_nonpos cl_of_one_le mem01 mem11)

noncomputable section

variable {X : Type} [TopologicalSpace X]

/-- Clamp into the unit interval. -/
def ui (t : ℝ) : unitInterval := projIcc 0 1 zero_le_one t
@[fun_prop] lemma continuous_ui : Continuous ui := continuous_projIcc (h := zero_le_one)
lemma coe_ui {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : (ui t : ℝ) = t := by rw [ui, projIcc_of_mem _ h]
@[simp] lemma ui_zero : ui 0 = 0 := Subtype.ext (coe_ui mem01)
@[simp] lemma ui_one : ui 1 = 1 := Subtype.ext (coe_ui mem11)

/-- A path on `[0, 1]`. -/
def pth (p : ℝ → X) (hp : Continuous p) : Path (p 0) (p 1) := ⟨⟨fun t => p t, by fun_prop⟩, rfl, rfl⟩

lemma pth_extend (p : ℝ → X) (hp : Continuous p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (pth p hp).extend t = p t := (pth p hp).extend_apply ht

/-- The weight used to map the square onto the homotopy square. -/
def wgt (x y : ℝ) : ℝ := x * (1 - y) / (x * (1 - y) + y * (1 - x))

lemma wgt_mem {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    wgt x y ∈ Icc (0 : ℝ) 1 := by
  have a : 0 ≤ x * (1 - y) := mul_nonneg hx.1 (by linarith [hy.2])
  have b : 0 ≤ y * (1 - x) := mul_nonneg hy.1 (by linarith [hx.2])
  exact ⟨div_nonneg a (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- Reparametrize a homotopy of paths as a square. -/
lemma sq_of_hom {K : ℝ → ℝ → X} (cK : Continuous fun z : ℝ × ℝ => K z.1 z.2)
    (Ks : ∀ s, K s 0 = K 0 0) (Ke : ∀ s, K s 1 = K 0 1) :
    ∃ Q : ℝ → ℝ → X, (Continuous fun z : ℝ × ℝ => Q z.1 z.2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Q t 0 = K 1 (t / 2) ∧ Q t 1 = K 0 ((1 + t) / 2) ∧
        Q 0 t = K 0 (t / 2) ∧ Q 1 t = K 1 ((1 + t) / 2) := by
  let Q : ℝ → ℝ → X := fun x y => K (wgt (cl x) (cl y)) ((cl x + cl y) / 2)
  have Qe : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, Q x y = K (wgt x y) ((x + y) / 2) :=
    fun x hx y hy => by simp only [Q, cl_eq hx, cl_eq hy]
  refine ⟨Q, ?_, fun t ht => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    have ct' : Continuous fun z : ℝ × ℝ => (cl z.1 + cl z.2) / 2 := by fun_prop
    have corner : ∀ c : ℝ, (cl z.1 + cl z.2) / 2 = c → (∀ s, K s c = K 0 c) →
        ContinuousAt (fun z : ℝ × ℝ => Q z.1 z.2) z := by
      intro c hc hK
      refine tendsto_nhds.2 fun U hUo hU => ?_
      have hU' : ∀ s, K s c ∈ U := fun s => by
        rw [hK, ← hK (wgt (cl z.1) (cl z.2)), ← hc]; exact hU
      have h2 : ∀ᶠ t in 𝓝 c, ∀ s ∈ Icc (0 : ℝ) 1, K s t ∈ U :=
        isCompact_Icc.eventually_forall_of_forall_eventually (P := fun t s => K s t ∈ U)
          fun s _ => ((cK.comp continuous_swap).tendsto (c, s)).eventually (hUo.mem_nhds (hU' s))
      rw [← hc] at h2
      exact (ct'.tendsto z |>.eventually h2).mono fun w hw =>
        hw _ (wgt_mem (cl_mem _) (cl_mem _))
    by_cases hden : cl z.1 * (1 - cl z.2) + cl z.2 * (1 - cl z.1) = 0
    · have hx := cl_mem z.1; have hy := cl_mem z.2
      have a : 0 ≤ cl z.1 * (1 - cl z.2) := mul_nonneg hx.1 (by linarith [hy.2])
      have b : 0 ≤ cl z.2 * (1 - cl z.1) := mul_nonneg hy.1 (by linarith [hx.2])
      have a0 : cl z.1 * (1 - cl z.2) = 0 := by linarith
      have b0 : cl z.2 * (1 - cl z.1) = 0 := by linarith
      rcases mul_eq_zero.1 a0 with e | e
      · rw [e] at b0
        exact corner 0 (by linarith) Ks
      · have : cl z.2 = 1 := by linarith
        rw [this] at b0
        exact corner 1 (by linarith) Ke
    · have c1 : Continuous fun z : ℝ × ℝ => cl z.1 * (1 - cl z.2) := by fun_prop
      have c2 : Continuous fun z : ℝ × ℝ => cl z.1 * (1 - cl z.2) + cl z.2 * (1 - cl z.1) := by
        fun_prop
      have cw : ContinuousAt (fun z : ℝ × ℝ => wgt (cl z.1) (cl z.2)) z :=
        ContinuousAt.div c1.continuousAt c2.continuousAt hden
      exact ContinuousAt.comp (g := fun z : ℝ × ℝ => K z.1 z.2) cK.continuousAt
        (cw.prodMk ct'.continuousAt)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Qe t ht 0 mem01, add_zero]
      rcases eq_or_ne t 0 with rfl | e
      · rw [zero_div, Ks, Ks 1]
      · rw [show wgt t 0 = 1 by simp [wgt, e]]
    · rw [Qe t ht 1 mem11, add_comm, show wgt t 1 = 0 by simp [wgt]]
    · rw [Qe 0 mem01 t ht, zero_add, show wgt 0 t = 0 by simp [wgt]]
    · rw [Qe 1 mem11 t ht]
      rcases eq_or_ne t 1 with rfl | e
      · rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Ke, Ke 1]
      · rw [show wgt 1 t = 1 by simp [wgt]; exact sub_ne_zero.2 e.symm]

/-- Fill a square with sides `bot` (`y = 0`), `top` (`y = 1`), `lft` (`x = 0`), `rgt` (`x = 1`). -/
lemma fill_sq [SimplyConnectedSpace X] {bot top lft rgt : ℝ → X} (cb : Continuous bot)
    (ct : Continuous top) (cl' : Continuous lft) (cr : Continuous rgt)
    (h00 : bot 0 = lft 0) (h10 : bot 1 = rgt 0) (h01 : lft 1 = top 0) (h11 : top 1 = rgt 1) :
    ∃ Q : ℝ → ℝ → X, (Continuous fun z : ℝ × ℝ => Q z.1 z.2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Q t 0 = bot t ∧ Q t 1 = top t ∧ Q 0 t = lft t ∧ Q 1 t = rgt t := by
  let p : Path (bot 0) (rgt 1) := ((pth lft cl').trans ((pth top ct).cast h01 rfl)).cast h00 h11.symm
  let q : Path (bot 0) (rgt 1) := (pth bot cb).trans ((pth rgt cr).cast h10 rfl)
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p q
  have e : ∀ {a b : X} (P : Path a b) t, t ∈ Icc (0 : ℝ) 1 → P (ui t) = P.extend t :=
    fun P t ht => by rw [← Path.extend_extends' P (ui t), coe_ui ht]
  have K0 : ∀ t ∈ Icc (0 : ℝ) 1, H (ui 0, ui t) = p.extend t := fun t ht => by
    rw [ui_zero, H.apply_zero]; exact e p t ht
  have K1 : ∀ t ∈ Icc (0 : ℝ) 1, H (ui 1, ui t) = q.extend t := fun t ht => by
    rw [ui_one, H.apply_one]; exact e q t ht
  have tr1 : ∀ {a b c : X} (P : Path a b) (Q : Path b c) t, t ∈ Icc (0 : ℝ) 1 →
      (P.trans Q).extend (t / 2) = P.extend t ∧ (P.trans Q).extend ((1 + t) / 2) = Q.extend t := by
    intro a b c P Q t ht
    constructor
    · rw [Path.extend_trans_of_le_half _ _ (by linarith [ht.2])]; congr 1; ring
    · rw [Path.extend_trans_of_half_le _ _ (by linarith [ht.1])]; congr 1; ring
  obtain ⟨Q, cQ, hQ⟩ := sq_of_hom (K := fun s t => H (ui s, ui t)) (by fun_prop)
    (fun s => by simp) (fun s => by simp)
  refine ⟨Q, cQ, fun t ht => ?_⟩
  have m1 : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m2 : (1 + t) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have tp := tr1 (pth lft cl') ((pth top ct).cast h01 rfl) t ht
  have tq := tr1 (pth bot cb) ((pth rgt cr).cast h10 rfl) t ht
  obtain ⟨h1, h2, h3, h4⟩ := hQ t ht
  exact ⟨(h1.trans (K1 _ m1)).trans (tq.1.trans (pth_extend _ cb ht)),
    (h2.trans (K0 _ m2)).trans (tp.2.trans (pth_extend _ ct ht)),
    (h3.trans (K0 _ m1)).trans (tp.1.trans (pth_extend _ cl' ht)),
    (h4.trans (K1 _ m2)).trans (tq.2.trans (pth_extend _ cr ht))⟩

/-! ### Cubes -/

/-- Glue continuous pieces over finitely many closed sets. -/
lemma continuousOn_iUnion_fin {Y : Type} [TopologicalSpace Y] {ι : Type} [Finite ι]
    {f : Y → X} (A : ι → Set Y) (hA : ∀ i, IsClosed (A i)) (hf : ∀ i, ContinuousOn f (A i)) :
    ContinuousOn f (⋃ i, A i) :=
  (locallyFinite_of_finite A).continuousOn_iUnion hA hf

/-- The boundary of the unit square. -/
def bdy (p : Plane) : Prop := p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1

/-- Fill a cube with bottom `a`, top `b` and sides `w`. -/
lemma fill_cube (hX : FillsCubes X) {a b : Plane → X} {w : ℝ → Plane → X}
    (ca : Continuous a) (cb : Continuous b)
    (cw : ContinuousOn (fun z : ℝ × Plane => w z.1 z.2) {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ unitSq ∧ bdy z.2})
    (h0 : ∀ p ∈ unitSq, bdy p → w 0 p = a p) (h1 : ∀ p ∈ unitSq, bdy p → w 1 p = b p) :
    ∃ C : ℝ → Plane → X, (Continuous fun z : ℝ × Plane => C z.1 z.2) ∧
      (∀ p ∈ unitSq, C 0 p = a p ∧ C 1 p = b p) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSq, bdy p → C r p = w r p := by
  classical
  let g : ℝ × Plane → X := fun z => if z.1 = 0 then a z.2 else if z.1 = 1 then b z.2 else w z.1 z.2
  let D : Set (ℝ × Plane) := Icc 0 1 ×ˢ unitSq
  have g0 : ∀ p, g (0, p) = a p := fun p => by simp [g]
  have g1 : ∀ p, g (1, p) = b p := fun p => by simp [g]
  have gw : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSq, bdy p → g (r, p) = w r p := fun r hr p hp hb => by
    simp only [g]; split_ifs with e e
    · rw [e, h0 p hp hb]
    · rw [e, h1 p hp hb]
    · rfl
  have cD : IsClosed D := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  let A : Fin 3 → Set (ℝ × Plane) := ![{z ∈ D | z.1 = 0}, {z ∈ D | z.1 = 1},
    {z ∈ D | bdy z.2}]
  have cg : ContinuousOn g (⋃ i, A i) := by
    refine continuousOn_iUnion_fin A (fun i => ?_) fun i => ?_
    · fin_cases i
      · exact cD.inter (isClosed_eq continuous_fst continuous_const)
      · exact cD.inter (isClosed_eq continuous_fst continuous_const)
      · exact cD.inter ((isClosed_eq (by fun_prop) continuous_const).union
          ((isClosed_eq (by fun_prop) continuous_const).union
          ((isClosed_eq (by fun_prop) continuous_const).union
          (isClosed_eq (by fun_prop) continuous_const))))
    · fin_cases i
      · exact (ca.comp continuous_snd).continuousOn.congr fun z hz => by
          obtain ⟨r, p⟩ := z; obtain ⟨-, rfl⟩ := hz; exact g0 p
      · exact (cb.comp continuous_snd).continuousOn.congr fun z hz => by
          obtain ⟨r, p⟩ := z; obtain ⟨-, rfl⟩ := hz; exact g1 p
      · change ContinuousOn g {z ∈ D | bdy z.2}
        have sub : {z ∈ D | bdy z.2} ⊆ {z : ℝ × Plane | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ unitSq ∧ bdy z.2} :=
          fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩
        exact (cw.mono sub).congr fun z hz => gw _ (sub hz).1 _ (sub hz).2.1 (sub hz).2.2
  let o : (Fin 3 → unitInterval) → ℝ × Plane := fun z => (z 0, (z 1, z 2))
  have co : Continuous o := by fun_prop
  have hb : ∀ z : Fin 3 → unitInterval, z ∈ Cube.boundary (Fin 3) ↔ o z ∈ ⋃ i, A i := fun z => by
    have hD : o z ∈ D := ⟨(z 0).2, (z 1).2, (z 2).2⟩
    simp only [Cube.boundary, mem_ofPred_eq, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      mem_iUnion, ← Subtype.coe_inj]
    simp [A, hD, o, bdy, or_assoc]
  obtain ⟨G, hG⟩ := hX ⟨fun z => g (o z), cg.comp_continuous (co.comp continuous_subtype_val)
    fun z => (hb z).1 z.2⟩
  let i : ℝ × Plane → Fin 3 → unitInterval := fun z => ![ui z.1, ui z.2.1, ui z.2.2]
  have ci : Continuous i := continuous_pi fun k => by fin_cases k <;> simp [i] <;> fun_prop
  have key : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSq, (r, p) ∈ ⋃ i, A i → G (i (r, p)) = g (r, p) := by
    intro r hr p hp hm
    have e : o (i (r, p)) = (r, p) := by simp [o, i, coe_ui hr, coe_ui hp.1, coe_ui hp.2]
    have := hG ⟨i (r, p), (hb _).2 (by rw [e]; exact hm)⟩
    rw [this]; exact congrArg g e
  refine ⟨fun r p => G (i (r, p)), G.continuous.comp ci, fun p hp => ⟨?_, ?_⟩,
    fun r hr p hp hbd => ?_⟩ <;> dsimp only
  · rw [key 0 mem01 p hp (mem_iUnion.2 ⟨0, ⟨mem01, hp⟩, rfl⟩), g0]
  · rw [key 1 mem11 p hp (mem_iUnion.2 ⟨1, ⟨mem11, hp⟩, rfl⟩), g1]
  · rw [key r hr p hp (mem_iUnion.2 ⟨2, ⟨hr, hp⟩, hbd⟩), gw r hr p hp hbd]

end
end Fried.NormalForm
