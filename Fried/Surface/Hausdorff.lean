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

public import Fried.Surface.Space

/-! The glued space is Hausdorff and second countable. -/

@[expose] public section


namespace Fried.Surface

open Set Filter Topology

noncomputable section

lemma coe_one_circle : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1

lemma coe_wrap (x : ℝ) : ((wrap x : ℝ) : UnitAddCircle) = x := by
  unfold wrap; split_ifs with h
  · rw [h, coe_one_circle]; rfl
  · rfl

lemma coe_inj {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (h : (x : UnitAddCircle) = y) : x = y :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hx) (by simpa using hy)).1 h

/-- Tent function of half-width `1/2`. -/
def tent (c x : ℝ) : ℝ := max 0 (1 - 2 * |x - c|)

lemma tent_nonneg (c x : ℝ) : 0 ≤ tent c x := le_max_left _ _
lemma tent_pos {c x : ℝ} : 0 < tent c x ↔ |x - c| < 1 / 2 := by
  unfold tent; rw [lt_max_iff]; constructor
  · rintro (h | h) <;> linarith
  · intro h; right; linarith
lemma tent_zero {c x : ℝ} (h : 1 / 2 ≤ |x - c|) : tent c x = 0 :=
  le_antisymm (not_lt.1 fun h' => absurd (tent_pos.1 h') (not_lt.2 h)) (tent_nonneg _ _)
@[fun_prop] lemma continuous_tent (c : ℝ) : Continuous (tent c) := by unfold tent; fun_prop

/-- Grid coordinate. -/
def gc (i : Fin 3) : ℝ := (i : ℕ) / 2

lemma gc_cases (i : Fin 3) : gc i = 0 ∨ gc i = 1 / 2 ∨ gc i = 1 := by
  fin_cases i <;> simp [gc] <;> norm_num

lemma gc_mem (i : Fin 3) : gc i ∈ Icc (0 : ℝ) 1 := by
  rcases gc_cases i with h | h | h <;> rw [h] <;> norm_num

variable {A B Q : Type} (G : Fried.Gluing A B Q)

open Classical in
/-- Weight of the node `ν` at `(q, p)`. -/
def wt (ν : Q × Plane) (q : Q) (p : Plane) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, if nf G q (gc i, gc j) = ν then tent (gc i) p.1 * tent (gc j) p.2 else 0

lemma gc0 : gc 0 = 0 := by simp [gc]
lemma gc1 : gc 1 = 1 / 2 := by simp [gc]
lemma gc2 : gc 2 = 1 := by simp [gc]

lemma sum_one (f : Fin 3 → ℝ) : ∑ i, tent (gc i) 1 * f i = f 2 := by
  simp [Fin.sum_univ_three, gc0, gc1, gc2]; norm_num [tent]
lemma sum_zero (f : Fin 3 → ℝ) : ∑ i, tent (gc i) 0 * f i = f 0 := by
  simp [Fin.sum_univ_three, gc0, gc1, gc2]; norm_num [tent]

open Classical in
lemma wt_eq (ν : Q × Plane) (q : Q) (p : Plane) : wt G ν q p =
    ∑ i : Fin 3, tent (gc i) p.1 * ∑ j : Fin 3, tent (gc j) p.2 *
      (if nf G q (gc i, gc j) = ν then 1 else 0) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma compat_wt (ν : Q × Plane) : Space.Compat G (wt G ν) := by
  constructor
  · intro q y _
    rw [wt_eq, wt_eq]; dsimp only; rw [sum_one, sum_zero, gc2, gc0]
    exact Finset.sum_congr rfl fun j _ => by rw [show nf G q (1, gc j) = _ from nf_right G q _]
  · intro q x _
    rw [wt_eq, wt_eq]; dsimp only; simp only [sum_one, sum_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [gc2, gc0, nf_up]

lemma continuous_wt (ν : Q × Plane) (q : Q) : Continuous (wt G ν q) := by
  unfold wt
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs <;> fun_prop

lemma wt_pos_iff (ν : Q × Plane) (q : Q) (p : Plane) :
    0 < wt G ν q p ↔ ∃ i j, nf G q (gc i, gc j) = ν ∧ |p.1 - gc i| < 1 / 2 ∧ |p.2 - gc j| < 1 / 2 := by
  classical
  have nn : ∀ i j, 0 ≤ (if nf G q (gc i, gc j) = ν then tent (gc i) p.1 * tent (gc j) p.2 else 0) :=
    fun i j => by split_ifs; exacts [mul_nonneg (tent_nonneg _ _) (tent_nonneg _ _), le_rfl]
  unfold wt
  rw [Finset.sum_pos_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  rw [Finset.sum_pos_iff_of_nonneg fun j _ => nn i j]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun j => ?_
  rw [← tent_pos, ← tent_pos]
  split_ifs with h
  · simp only [h, true_and]
    constructor
    · intro h'
      exact ⟨(tent_nonneg _ _).lt_of_ne fun e => by simp [← e] at h',
        (tent_nonneg _ _).lt_of_ne fun e => by simp [← e] at h'⟩
    · exact fun h' => mul_pos h'.1 h'.2
  · simp [h]

/-- The grid coordinate attached to a coordinate in `[0, 1)`. -/
def kc (x : ℝ) : Fin 3 := if x = 0 then 0 else 1

lemma kc_spec {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (gc (kc x) = 0 ↔ x = 0) ∧ gc (kc x) ≠ 1 ∧ |x - gc (kc x)| < 1 / 2 := by
  unfold kc; split_ifs with h
  · subst h; norm_num [gc0]
  · rw [gc1]; have := lt_of_le_of_ne hx.1 (Ne.symm h)
    refine ⟨by norm_num [h], by norm_num, abs_lt.2 ⟨by linarith, by linarith [hx.2]⟩⟩

lemma kc_unique {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {i : Fin 3} (h1 : |x - gc i| < 1 / 2)
    (h2 : wrap (gc i) = gc (kc x)) : gc i = gc (kc x) := by
  obtain ⟨k1, -, -⟩ := kc_spec hx
  rw [abs_lt] at h1
  rcases gc_cases i with e | e | e <;> rw [e] at h1 h2 ⊢
  · rw [wrap_zero] at h2; exact h2
  · rw [wrap_of_ne (by norm_num)] at h2; exact h2
  · rw [wrap_one] at h2; have := k1.1 h2.symm; linarith

lemma nf_key (q : Q) {c d c' d' : ℝ} (hc : c ≠ 1) (hd : d ≠ 1) (hc' : c' ≠ 1) (hd' : d' ≠ 1)
    (h1 : c = 0 ↔ c' = 0) (h2 : d = 0 ↔ d' = 0) : (nf G q (c, d)).1 = (nf G q (c', d')).1 := by
  simp only [nf, nfX_of_ne G q hc, nfX_of_ne G q hc', nfY_of_ne G q hd, nfY_of_ne G q hd', h1, h2]

lemma nf_nf (x : Space G) : nf G (Space.norm x).1 (Space.norm x).2 = Space.norm x := by
  rw [← Space.norm_pt _ (Space.norm_mem' x), Space.pt_norm]

namespace Space
variable {G}

/-- Global coordinates modulo one. -/
def torus : Space G → UnitAddCircle × UnitAddCircle :=
  lift (fun _ p => ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle)))
    ⟨fun _ _ _ => by simp [coe_one_circle], fun _ _ _ => by simp [coe_one_circle]⟩

lemma torus_pt (q : Q) {p : Plane} (hp : p ∈ unitSq) :
    torus (pt G q p) = ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle)) := lift_pt _ q hp

lemma continuous_torus : Continuous (torus (G := G)) :=
  continuous_lift _ fun _ => Continuous.continuousOn (by fun_prop)

/-- An embedding into a Hausdorff second countable space. -/
def feat (x : Space G) : (UnitAddCircle × UnitAddCircle) × (Q × Fin 3 × Fin 3 → ℝ) :=
  (torus x, fun k => lift (wt G (nf G k.1 (gc k.2.1, gc k.2.2))) (compat_wt G _) x)

lemma continuous_feat : Continuous (feat (G := G)) :=
  continuous_torus.prodMk (continuous_pi fun _ =>
    continuous_lift _ fun q => (continuous_wt G _ q).continuousOn)

lemma feat_injective : Function.Injective (feat (G := G)) := by
  intro x y h
  have hx := norm_mem x; have hy := norm_mem y
  have hx' := norm_mem' x; have hy' := norm_mem' y
  have nx := nf_nf G x; have ny := nf_nf G y
  rw [← pt_norm x, ← pt_norm y] at h ⊢
  generalize norm x = a at *; generalize norm y = b at *
  obtain ⟨q, u, v⟩ := a; obtain ⟨r, u', v'⟩ := b
  simp only [feat, torus_pt _ hx', torus_pt _ hy', Prod.mk.injEq] at h
  obtain ⟨⟨e1, e2⟩, e3⟩ := h
  obtain rfl := coe_inj hx.1 hy.1 e1
  obtain rfl := coe_inj hx.2 hy.2 e2
  obtain ⟨k1, k2, k3⟩ := kc_spec hx.1
  obtain ⟨l1, l2, l3⟩ := kc_spec hx.2
  have e4 := congrFun e3 (q, kc u, kc v)
  simp only [lift_pt _ _ hx'] at e4
  have pos : 0 < wt G (nf G q (gc (kc u), gc (kc v))) q (u, v) :=
    (wt_pos_iff G _ _ _).2 ⟨_, _, rfl, k3, l3⟩
  rw [e4, wt_pos_iff] at pos
  obtain ⟨i, j, hij, hi, hj⟩ := pos
  have s := congrArg Prod.snd hij
  simp only [nf_snd, Prod.mk.injEq, wrap_of_ne k2, wrap_of_ne l2] at s
  rw [kc_unique hx.1 hi s.1, kc_unique hx.2 hj s.2] at hij
  have f := congrArg Prod.fst hij
  rw [nf_key G r k2 l2 hx.1.2.ne hx.2.2.ne k1 l1, nf_key G q k2 l2 hx.1.2.ne hx.2.2.ne k1 l1,
    nx, ny] at f
  simp only at f; rw [f]

lemma isEmbedding_feat : IsEmbedding (feat (G := G)) :=
  (continuous_feat.isClosedEmbedding feat_injective).isEmbedding

instance : T2Space (Space G) := isEmbedding_feat.t2Space

instance : SecondCountableTopology (Space G) :=
  have := G.finite; isEmbedding_feat.secondCountableTopology

end Space
end
end Fried.Surface
