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

public import CriticalFPP.Lattice

/-!
# Hammersley's lemma

If the expected number `φ(n)` of open exits from the cluster of the origin in `B(n)` is less
than one, the one-arm probability decays exponentially. Hence `φ(n) ≥ 1` at `p_c`.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

section Phi
variable {d : ℕ}

/-- Exits from `B(n)`. -/
abbrev exits (d n : ℕ) : Finset (Site d × Dir d) :=
  (bx 0 n ×ˢ (univ : Finset (Dir d))).filter fun q => n < supNorm (mv q.1 q.2)

lemma mem_exits {n : ℕ} {q : Site d × Dir d} :
    q ∈ exits d n ↔ supNorm q.1 ≤ n ∧ n < supNorm (mv q.1 q.2) := by
  simp [exits, mem_bx0]

lemma exit_coord {n : ℕ} {q : Site d × Dir d} (h : q ∈ exits d n) :
    supNorm q.1 = n ∧ q.1 q.2.1 = n * sg q.2.2 := by
  obtain ⟨x, a⟩ := q
  rw [mem_exits] at h
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have h3 := le_supNorm x a.1
  rw [← not_le, supNorm_le] at h2
  push Not at h2
  obtain ⟨i, hi⟩ := h2
  by_cases hia : i = a.1
  · subst hia
    rw [mv_self] at hi
    obtain ⟨i, b⟩ := a
    dsimp only at *
    cases b <;> simp [sg] at hi ⊢ <;> omega
  · rw [mv_ne _ _ hia] at hi; have := le_supNorm x i; omega

lemma card_exits (d n : ℕ) : (exits d n).card ≤ 2 * d * (2 * n + 1) ^ (d - 1) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
  refine (sum_le_card_nsmul _ _ ((2 * n + 1) ^ (d - 1)) fun a _ => ?_).trans ?_
  · refine (card_le_card_of_injOn (t := Fintype.piFinset fun i =>
      if i = a.1 then {(n : ℤ) * sg a.2} else Icc (-(n : ℤ)) n) Prod.fst ?_ ?_).trans ?_
    · intro q hq0
      have hq0' : q ∈ (exits d n).filter fun q => q.2 = a := hq0
      obtain ⟨hq, ha⟩ := Finset.mem_filter.1 hq0'
      subst ha
      have h1 := (exit_coord hq).2
      have h2 := supNorm_le.1 (mem_exits.1 hq).1
      refine Fintype.mem_piFinset.2 fun i => ?_
      split_ifs with hi
      · subst hi; simpa using h1
      · have := h2 i; rw [mem_Icc]; omega
    · intro q hq q' hq' h
      exact Prod.ext h ((mem_filter.1 (mem_coe.1 hq)).2.trans (mem_filter.1 (mem_coe.1 hq')).2.symm)
    · rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ a.1)]
      simp only [ite_true, card_singleton, one_mul]
      rw [prod_congr rfl (g := fun _ => 2 * n + 1) fun i hi => by
        rw [ite_eq_right (ne_of_mem_erase hi), Int.card_Icc]; omega]
      simp
  · simp [mul_comm]

def phi (d : ℕ) (p : ℝ) (n : ℕ) : ℝ := p * ∑ q ∈ exits d n, Pb p (Cn (bx 0 n) 0 q.1)

def u (d : ℕ) (p : ℝ) (n : ℕ) : ℝ := Pb p (Arm (0 : Site d) n)

lemma u_anti (p : ℝ) : Antitone (u d p) := fun _ _ h => Pb_mono p fun _ => Arm.mono h

lemma loc_one (e : Edge d) : Loc {e} fun ω => ω e = true :=
  fun ω ω' H => by simp only [H e (by simp)]

lemma Pb_sum {κ : Type*} {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {s : Finset (Edge d)} (t : Finset κ)
    {f : κ → Config d → Prop} {g : Config d → Prop} (hf : ∀ i ∈ t, Loc s (f i)) (hg : Loc s g)
    (h : ∀ ω, ind (g ω) = ∑ i ∈ t, ind (f i ω)) : Pb p g = ∑ i ∈ t, Pb p (f i) := by
  rw [Pb_eq hp hg, sum_congr rfl fun i hi => Pb_eq hp (hf i hi)]
  simp only [Pr, Ex, ← avg_sum]
  exact avg_congr p _ h _

lemma Pb_const_and (p : ℝ) (P : Prop) (f : Config d → Prop) :
    Pb p (fun ω => P ∧ f ω) = ind P * Pb p f := by
  by_cases h : P <;> simp [h, ind, Pb]

lemma Pb_const_and' (p : ℝ) (P : Prop) (f : Config d → Prop) :
    Pb p (fun ω => f ω ∧ P) = Pb p f * ind P := by
  by_cases h : P <;> simp [h, ind, Pb]

/-- The cluster of the origin inside `B(n)`. -/
def cl (n : ℕ) (ω : Config d) : Finset (Site d) := (bx 0 n).filter fun x => Cn (bx 0 n) 0 x ω

lemma mem_cl {n : ℕ} {ω : Config d} {x : Site d} :
    x ∈ cl n ω ↔ supNorm x ≤ n ∧ Cn (bx 0 n) 0 x ω := by simp [cl, mem_bx0]

lemma rch_cl {n : ℕ} {ω : Config d} {x : Site d} (h : Cn (bx 0 n) 0 x ω) :
    Cn (cl n ω) 0 x ω := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail hr hs ih =>
    obtain ⟨a, h1, h2⟩ := hs
    exact ReflTransGen.tail ih ⟨a, ⟨mem_coe.2 (mem_filter.2 ⟨h1.1, hr⟩),
      mem_coe.2 (mem_filter.2 ⟨h1.2, ReflTransGen.tail hr ⟨a, h1, h2⟩⟩)⟩, h2⟩

/-- The event that the cluster equals `K`. -/
def IsCl (n : ℕ) (K : Finset (Site d)) (ω : Config d) : Prop :=
  (0 : Site d) ∈ K ∧ (∀ x ∈ K, Cn K 0 x ω) ∧
    ∀ x y (a : Adj x y), x ∈ K → y ∉ K → supNorm y ≤ n → ω (edg a) = false

lemma isCl_iff {n : ℕ} {K : Finset (Site d)} (hK : K ⊆ bx 0 n) (ω : Config d) :
    IsCl n K ω ↔ cl n ω = K := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    ext x
    rw [mem_cl]
    refine ⟨fun ⟨_, hr⟩ => ?_, fun hx => ⟨mem_bx0.1 (hK hx), Cn.mono hK (h1 x hx)⟩⟩
    rcases rch_exit (C := (K : Set (Site d))) hr h0 with ⟨hx, _⟩ | ⟨u, hu, v, hv, a, g1, g2, _⟩
    · exact hx
    · rw [h2 u v a hu hv (mem_bx0.1 g1.2)] at g2; cases g2
  · rintro rfl
    refine ⟨mem_cl.2 ⟨by simp, ReflTransGen.refl⟩, fun x hx => rch_cl (mem_cl.1 hx).2,
      fun x y a hx hy hyn => ?_⟩
    rw [mem_cl] at hx
    by_contra hc
    exact hy (mem_cl.2 ⟨hyn, hx.2.trans (Rch.single a
      ⟨mem_coe.2 (mem_bx0.2 hx.1), mem_coe.2 (mem_bx0.2 hyn)⟩ (by simpa using hc))⟩)

def dif (U K : Finset (Site d)) : Finset (Site d) := U.filter fun w => w ∉ K

lemma mem_dif {U K : Finset (Site d)} {w : Site d} : w ∈ dif U K ↔ w ∈ U ∧ w ∉ K := mem_filter

lemma disj_edgesOf {K U : Finset (Site d)} (h : Disjoint K U) :
    Disjoint (edgesOf K) (edgesIn U) := by
  refine disjoint_left.2 fun e he he' => ?_
  obtain ⟨⟨x, b⟩, hq, rfl⟩ := mem_image.1 he
  exact disjoint_left.1 h (mem_product.1 hq).1 ((mem_edgesIn _).1 he').1

lemma ham_step {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (n m : ℕ) :
    u d p (n + 1 + m) ≤ phi d p n * u d p m := by
  let g : Finset (Site d) → Site d × Dir d → Config d → Prop := fun K q ω =>
    ∃ z ∈ bx (mv q.1 q.2) m, supNorm (z - mv q.1 q.2) = m ∧
      Cn (dif (bx (mv q.1 q.2) m) K) (mv q.1 q.2) z ω
  let f : Finset (Site d) → Site d × Dir d → Config d → Prop := fun K q ω =>
    q.1 ∈ K ∧ ω (E1 q.1 q.2) = true ∧ g K q ω
  let F : Finset (Site d) → Config d → Prop := fun K ω => ∃ q ∈ exits d n, f K q ω
  let S : Finset (Site d) → Finset (Edge d) := fun K =>
    edgesIn (dif (bx 0 (n + 1 + m)) K) ∪ (exits d n).image fun q => E1 q.1 q.2
  have hsub : ∀ K q, q ∈ exits d n → dif (bx (mv q.1 q.2) m) K ⊆ dif (bx 0 (n + 1 + m)) K := by
    intro K q hq w hw
    obtain ⟨hw1, hw2⟩ := mem_dif.1 hw
    rw [mem_bx] at hw1
    rw [mem_dif, mem_bx0]
    have := (mem_exits.1 hq).1
    have := supNorm_adj (adj_mv q.1 q.2)
    have := supNorm_tri w (mv q.1 q.2) 0
    rw [sub_zero, sub_zero] at this
    exact ⟨by omega, hw2⟩
  have lg : ∀ K q, q ∈ exits d n → Loc (edgesIn (dif (bx 0 (n + 1 + m)) K)) (g K q) :=
    fun K q hq => Loc.ex fun z _ => Dep.map (f := Cn (dif (bx (mv q.1 q.2) m) K) (mv q.1 q.2) z)
      (Rch.dep (fun _ _ a h => (mem_edgesIn a).2 ⟨hsub K q hq h.1, hsub K q hq h.2⟩) _ z)
      fun P => supNorm (z - mv q.1 q.2) = m ∧ P
  have lF : ∀ K, Loc (S K) (F K) := fun K => Loc.ex fun q hq ω ω' H => by
    have h1 := H (E1 q.1 q.2) (mem_union_right _ (mem_image_of_mem _ hq))
    have h2 := (lg K q hq).mono subset_union_left ω ω' H
    simp only [f, h1, h2]
  have hd : ∀ K, K ⊆ bx 0 n → Disjoint (edgesOf K ∩ edgesIn (bx 0 n)) (S K) := by
    intro K _
    refine disjoint_union_right.2 ⟨disjoint_of_subset_left inter_subset_left
      (disj_edgesOf (disjoint_right.2 fun _ h => (mem_dif.1 h).2)), disjoint_right.2 fun e he he' => ?_⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    have := mem_bx0.1 ((mem_edgesIn _).1 (mem_inter.1 he').2).2
    have := (mem_exits.1 hq).2
    omega
  -- `IsCl` only uses edges inside the box
  have lI : ∀ K : Finset (Site d), K ⊆ bx 0 n → Loc (edgesOf K ∩ edgesIn (bx 0 n)) (IsCl n K) := by
    intro K hK ω ω' H
    have h1 : (∀ x ∈ K, Cn K 0 x ω) ↔ ∀ x ∈ K, Cn K 0 x ω' := forall₂_congr fun x _ => by
      have := Rch.dep (ok := ins K) (s := (edgesOf K ∩ edgesIn (bx 0 n) : Finset _))
        (fun _ _ a h => mem_coe.2 (mem_inter.2 ⟨mem_edgesOf a h.1,
          (mem_edgesIn a).2 ⟨hK h.1, hK h.2⟩⟩)) 0 x ω ω' H
      exact Iff.of_eq this
    have h2 : ∀ x y (a : Adj x y), x ∈ K → supNorm y ≤ n → ω (edg a) = ω' (edg a) :=
      fun _ _ a hx hy => H _ (mem_coe.2 (mem_inter.2 ⟨mem_edgesOf a hx,
        (mem_edgesIn a).2 ⟨hK hx, mem_bx0.2 hy⟩⟩))
    refine propext (and_congr_right fun _ => and_congr h1 ?_)
    exact ⟨fun h x y a hx hy hn => h2 x y a hx hn ▸ h x y a hx hy hn,
      fun h x y a hx hy hn => (h2 x y a hx hn).symm ▸ h x y a hx hy hn⟩
  have h1 : u d p (n + 1 + m) ≤
      Pb p fun ω => ∃ K ∈ (bx (0 : Site d) n).powerset, IsCl n K ω ∧ F K ω := by
    refine Pb_mono p fun ω ⟨y, _, hy, hr⟩ => ?_
    rw [sub_zero] at hy
    have hK : cl n ω ⊆ bx 0 n := filter_subset _ _
    have hI := (isCl_iff hK ω).2 rfl
    rcases rch_last (C := (cl n ω : Set (Site d))) hr hI.1
      (fun h => by have := (mem_cl.1 h).1; omega) with ⟨x, hx, v, hv, a, _, ho, _, hr2⟩
    have hx1 := (mem_cl.1 hx).1
    have hv2 : n < supNorm v := by
      by_contra hc
      rw [hI.2.2 x v a hx hv (by omega)] at ho; cases ho
    obtain ⟨b, rfl⟩ := exists_mv a
    have hv1 := supNorm_adj a
    obtain ⟨z, hz, hr3⟩ := arm_of_rch (n := m) hr2 (by
      have := supNorm_tri y (mv x b) 0
      rw [sub_zero, sub_zero] at this; omega)
    exact ⟨cl n ω, mem_powerset.2 hK, hI, (x, b), mem_exits.2 ⟨hx1, hv2⟩, hx, ho, z,
      mem_bx.2 hz.le, hz, hr3.weaken fun _ _ g =>
        ⟨mem_coe.2 (mem_dif.2 ⟨g.2.1, g.1.2.1⟩), mem_coe.2 (mem_dif.2 ⟨g.2.2, g.1.2.2⟩)⟩⟩
  have h2 : ∀ K, K ⊆ bx 0 n → Pb p (F K) ≤
      ∑ q ∈ exits d n, ind (q.1 ∈ K) * (p * u d p m) := by
    intro K hK
    refine (Pb_union p _ _).trans (sum_le_sum fun q hq => ?_)
    rw [Pb_const_and]
    by_cases hqK : q.1 ∈ K
    swap
    · simp [ind_neg hqK]
    rw [ind_pos hqK, one_mul, one_mul, Pb_indep hp (loc_one _) (lg K q hq), Pb_one hp]
    · exact mul_le_mul_of_nonneg_left ((Pb_mono p fun ω ⟨z, hz, hzn, hc⟩ =>
        ⟨z, hz, hzn, Cn.mono (filter_subset _ _) hc⟩).trans (Pb_arm_tr hp _ m).le) hp.1
    · exact disjoint_singleton_left.2 fun he => (mem_dif.1 ((mem_edgesIn _).1 he).1).2 hqK
  have h3 : ∀ q ∈ exits d n, ∑ K ∈ (bx (0 : Site d) n).powerset, Pb p (IsCl n K) * ind (q.1 ∈ K)
      = Pb p (Cn (bx 0 n) 0 q.1) := by
    intro q hq
    simp only [← Pb_const_and']
    refine (Pb_sum hp (s := edgesIn (bx 0 n)) _ (fun K hK => ?_) (Cn.loc _ _ _) fun ω => ?_).symm
    · exact Dep.map ((lI K (mem_powerset.1 hK)).mono inter_subset_right) fun P => P ∧ q.1 ∈ K
    · rw [sum_eq_single (cl n ω)]
      · apply ind_congr
        rw [isCl_iff (n := n) (K := cl n ω) (filter_subset _ _), mem_cl]
        exact ⟨fun h => ⟨rfl, (mem_exits.1 hq).1, h⟩, fun h => h.2.2⟩
      · intro K hK hne
        exact ind_neg fun h => hne ((isCl_iff (mem_powerset.1 hK) ω).1 h.1).symm
      · exact fun h => absurd (mem_powerset.2 (filter_subset _ _)) h
  calc u d p (n + 1 + m) ≤ _ := h1
    _ ≤ ∑ K ∈ (bx (0 : Site d) n).powerset, Pb p fun ω => IsCl n K ω ∧ F K ω := Pb_union p _ _
    _ ≤ ∑ K ∈ (bx (0 : Site d) n).powerset,
        ∑ q ∈ exits d n, Pb p (IsCl n K) * ind (q.1 ∈ K) * (p * u d p m) := by
      refine sum_le_sum fun K hK => ?_
      rw [mem_powerset] at hK
      rw [Pb_indep hp (lI K hK) (lF K) (hd K hK)]
      simp only [mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (h2 K hK) (Pb_nonneg _ _)
    _ = phi d p n * u d p m := by
      rw [sum_comm, phi, mul_sum, sum_mul]
      refine sum_congr rfl fun q hq => ?_
      rw [← sum_mul, h3 q hq]; ring

end Phi
end
end CriticalFPP.Proof

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

section Crit
variable {d : ℕ}

lemma inf_iff (ω : Config d) :
    {x : Site d | LatticeWalk ω 0 x 0}.Infinite ↔ ∀ n, Arm 0 n ω := by
  constructor
  · intro h n
    obtain ⟨x, hx, hxn⟩ := (h.sdiff (bx (0 : Site d) n).finite_toSet).nonempty
    simp only [mem_coe, mem_bx0, not_le] at hxn
    exact Arm.of_rch (rch_of_path0 (lw_to_path hx) rfl) (by rw [sub_zero]; exact hxn.le)
  · intro h hf
    obtain ⟨N, hN⟩ := (hf.image supNorm).bddAbove
    obtain ⟨y, _, hy, hr⟩ := h (N + 1)
    have := hN ⟨y, path_to_lw hr.toPath, rfl⟩
    rw [sub_zero] at hy; omega

lemma theta_le (p : ℝ) (n : ℕ) : theta d p ≤ u d p n :=
  Pb_mono p fun ω h => (inf_iff ω).1 h n

lemma le_theta (p : ℝ) {c : ℝ} (h : ∀ n, c ≤ u d p n) : c ≤ theta d p := by
  have : {ω : Config d | {x : Site d | LatticeWalk ω 0 x 0}.Infinite} =
      ⋂ n, {ω | Arm (0 : Site d) n ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, inf_iff]
  have ht := tendsto_measure_iInter_atTop (μ := pm (Edge d) p)
    (s := fun n => {ω | Arm (0 : Site d) n ω}) (fun n => (Arm.loc 0 n).meas.nullMeasurableSet)
    (fun _ _ hmn _ => Arm.mono hmn) ⟨0, measure_ne_top _ _⟩
  rw [theta, this, perc_eq, measureReal_def]
  exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht) h

lemma theta_zero {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {n : ℕ} (h : phi d p n < 1) : theta d p = 0 := by
  have h0 : 0 ≤ phi d p n := mul_nonneg hp.1 (sum_nonneg fun _ _ => Pb_nonneg _ _)
  have key : ∀ k, u d p (k * (n + 1)) ≤ phi d p n ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact Pb_le_one p _
    | succ k ih =>
      rw [show (k + 1) * (n + 1) = n + 1 + k * (n + 1) by ring, pow_succ']
      exact (ham_step hp n _).trans (mul_le_mul_of_nonneg_left ih h0)
  refine le_antisymm ?_ measureReal_nonneg
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h)
    fun k => (theta_le p _).trans (key k)

lemma phi_zero_le {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) : phi d p 0 ≤ p * (2 * d) := by
  refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ 1 fun _ _ => Pb_le_one _ _).trans ?_) hp.1
  simpa using (Nat.cast_le (α := ℝ)).2 (card_exits d 0)

lemma phi_mono {p q : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) (n : ℕ) :
    phi d p n ≤ phi d q n :=
  mul_le_mul hpq (sum_le_sum fun _ _ => Pb_mono_p h0 hpq h1 (Cn.loc _ _ _) (Cn.incr _ _ _))
    (sum_nonneg fun _ _ => Pb_nonneg _ _) (h0.trans hpq)

lemma phi_cont (n : ℕ) : ContinuousOn (fun p => phi d p n) (Set.Icc 0 1) :=
  continuousOn_id.mul (continuousOn_finsetSum _ fun _ _ => Pb_cont (Cn.loc _ _ _))

/-- Consequences of a supercritical parameter below one. -/
lemma pc_props (hd : 2 ≤ d) {q : ℝ} (hq : 0 ≤ q ∧ q < 1) (hθ : 0 < theta d q) :
    0 < pc d ∧ pc d < 1 ∧ ∀ n, 1 ≤ phi d (pc d) n := by
  set S := {p ∈ Set.Icc (0 : ℝ) 1 | 0 < theta d p}
  have hqS : q ∈ S := ⟨⟨hq.1, hq.2.le⟩, hθ⟩
  have hbdd : BddBelow S := ⟨0, fun _ h => h.1.1⟩
  have hS : ∀ p ∈ S, ∀ n, 1 ≤ phi d p n := fun p hp n => by
    by_contra hc
    exact hp.2.ne' (theta_zero hp.1 (not_le.1 hc))
  have hd' : (0 : ℝ) < 2 * d := by positivity
  have hlow : 1 / (2 * d) ≤ pc d := le_csInf ⟨q, hqS⟩ fun p hp => by
    rw [div_le_iff₀ hd']; exact (hS p hp 0).trans (phi_zero_le hp.1)
  have hpos : 0 < pc d := lt_of_lt_of_le (by positivity) hlow
  have hlt : pc d < 1 := (csInf_le hbdd hqS).trans_lt hq.2
  refine ⟨hpos, hlt, fun n => ?_⟩
  have hcl : IsClosed (Set.Icc (0 : ℝ) 1 ∩ (fun p => phi d p n) ⁻¹' Set.Ici 1) :=
    (phi_cont n).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsub : S ⊆ Set.Icc (0 : ℝ) 1 ∩ (fun p => phi d p n) ⁻¹' Set.Ici 1 :=
    fun p hp => ⟨hp.1, hS p hp n⟩
  exact (closure_minimal hsub hcl (csInf_mem_closure ⟨q, hqS⟩ hbdd)).2

end Crit
end
end CriticalFPP.Proof

