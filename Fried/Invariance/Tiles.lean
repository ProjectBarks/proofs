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

public import Fried.Invariance.Lift
public import Fried.Invariance.Metric
public import Fried.Growth.Walk

/-! The tiling of the universal cover induced by a realization of a gluing, and the weighted
distance along its lifted 1-skeleton. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology
open Fried.Growth (cl cl_mem cl_eq lerp Fr Ed rev crs skel skel_rev Pc clp clp_mem clp_eq Inv desc
  desc_pt mem01 mem11)

noncomputable section

/-! ### Spokes from a point of a cell to its corners -/

/-- A coordinate of a corner. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma bit_not (b : Bool) : bit (!b) = 1 - bit b := by cases b <;> simp [bit]
lemma bit_mem (b : Bool) : bit b ∈ Icc (0 : ℝ) 1 := by cases b; exacts [mem01, mem11]

/-- The end `b` is admissible for the coordinate `t`. -/
def adm (t : ℝ) (b : Bool) : Prop := t ≠ bit (!b)

@[simp] lemma adm_sub (t : ℝ) (b : Bool) : adm (1 - t) (!b) ↔ adm t b := by
  simp only [adm, Bool.not_not, bit_not]; constructor <;> intro h e <;> exact h (by linarith)
@[simp] lemma adm_bit (b c : Bool) : adm (bit b) c ↔ c = b := by cases b <;> cases c <;> simp [adm, bit]
lemma exists_adm (t : ℝ) : ∃ b, adm t b := by
  by_cases h : t = 0
  · exact ⟨false, by simp [adm, bit, h]⟩
  · exact ⟨true, h⟩

/-- The straight path from `p` to the corner `c`. -/
def spk (p : Plane) (c : Bool × Bool) (t : ℝ) : Plane := (lerp t p.1 (bit c.1), lerp t p.2 (bit c.2))

@[simp] lemma spk_zero (p : Plane) (c : Bool × Bool) : spk p c 0 = p := by simp [spk]
@[simp] lemma spk_one (p : Plane) (c : Bool × Bool) : spk p c 1 = (bit c.1, bit c.2) := by simp [spk]
@[fun_prop] lemma continuous_spk (p : Plane) (c : Bool × Bool) : Continuous (spk p c) := by
  unfold spk; fun_prop
lemma spk_mem {p : Plane} (hp : p ∈ unitSq) (c : Bool × Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    spk p c t ∈ unitSq := ⟨Growth.lerp_mem ht hp.1 (bit_mem _), Growth.lerp_mem ht hp.2 (bit_mem _)⟩

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} (R : HalfRealization G S)

/-- The paths from `p` to the corners of the smallest face containing it. -/
def spokes (x : Fr Q) (p : Plane) : Set (ℝ → S) :=
  {s | ∃ c : Bool × Bool, adm p.1 c.1 ∧ adm p.2 c.2 ∧ s = fun t => Pc R false x (spk p c (cl t))}

variable {R}

lemma spokes_sub (x y : Fr Q) (p r : Plane) (hp : p ∈ unitSq) (hr : r ∈ unitSq)
    (σ : Bool × Bool → Bool × Bool)
    (h1 : ∀ c, adm p.1 c.1 → adm p.2 c.2 → adm r.1 (σ c).1 ∧ adm r.2 (σ c).2)
    (h2 : ∀ c, adm p.1 c.1 → adm p.2 c.2 → ∀ t ∈ Icc (0 : ℝ) 1,
      R.pt x (spk p c t) = R.pt y (spk r (σ c) t)) : spokes R x p ⊆ spokes R y r := by
  rintro _ ⟨c, a, b, rfl⟩
  refine ⟨σ c, (h1 c a b).1, (h1 c a b).2, funext fun t => ?_⟩
  exact (Growth.Pc_eq R false x (spk_mem hp c (cl_mem t))).trans
    ((h2 c a b _ (cl_mem t)).trans (Growth.Pc_eq R false y (spk_mem hr _ (cl_mem t))).symm)

lemma spokes_turn (x : Fr Q) {p : Plane} (hp : p ∈ unitSq) :
    spokes R x p ⊆ spokes R (halfTurn x) (turnPt p) :=
  spokes_sub _ _ _ _ hp (Growth.turnPt_mem hp) (fun c => (!c.1, !c.2))
    (fun c a b => ⟨(adm_sub _ _).2 a, (adm_sub _ _).2 b⟩)
    fun c _ _ t _ => by
      change Growth.P R false x _ = Growth.P R false _ _
      rw [← Growth.P_turn R false x]
      congr 1; simp only [turnPt, bit_not, lerp]; ext <;> simp <;> ring

lemma inv_spokes : Inv G (spokes R) where
  turn x p hp := (by simpa using spokes_turn (R := R) (halfTurn x) (Growth.turnPt_mem hp) :
    spokes R _ _ ⊆ spokes R x p).antisymm (spokes_turn x hp)
  right x y hy := by
    have k : ∀ c : Bool, adm 1 c ↔ c = true := adm_bit true
    have k' : ∀ c : Bool, adm 0 c ↔ c = false := adm_bit false
    have e : ∀ d t, t ∈ Icc (0 : ℝ) 1 →
        R.pt x (spk (1, y) (true, d) t) = R.pt (G.right x) (spk (0, y) (false, d) t) :=
      fun d t ht => by simpa [spk, bit] using Growth.pt_right R x (Growth.lerp_mem ht hy (bit_mem d))
    refine (spokes_sub x (G.right x) (1, y) (0, y) ⟨mem11, hy⟩ ⟨mem01, hy⟩ (fun c => (false, c.2))
      (fun c _ b => ⟨(k' _).2 rfl, b⟩) ?_).antisymm
      (spokes_sub (G.right x) x (0, y) (1, y) ⟨mem01, hy⟩ ⟨mem11, hy⟩ (fun c => (true, c.2)) (fun c _ b => ⟨(k _).2 rfl, b⟩) ?_)
    · rintro ⟨c, d⟩ a - t ht; obtain rfl := (k c).1 a; exact e d t ht
    · rintro ⟨c, d⟩ a - t ht; obtain rfl := (k' c).1 a; exact (e d t ht).symm
  up x s hs := by
    have k : ∀ c : Bool, adm 1 c ↔ c = true := adm_bit true
    have k' : ∀ c : Bool, adm 0 c ↔ c = false := adm_bit false
    have e : ∀ d t, t ∈ Icc (0 : ℝ) 1 →
        R.pt x (spk (s, 1) (d, true) t) = R.pt (G.up x) (spk (s, 0) (d, false) t) :=
      fun d t ht => by simpa [spk, bit] using Growth.pt_up R x (Growth.lerp_mem ht hs (bit_mem d))
    refine (spokes_sub x (G.up x) (s, 1) (s, 0) ⟨hs, mem11⟩ ⟨hs, mem01⟩ (fun c => (c.1, false))
      (fun c a _ => ⟨a, (k' _).2 rfl⟩) ?_).antisymm
      (spokes_sub (G.up x) x (s, 0) (s, 1) ⟨hs, mem01⟩ ⟨hs, mem11⟩ (fun c => (c.1, true)) (fun c a _ => ⟨a, (k _).2 rfl⟩) ?_)
    · rintro ⟨d, c⟩ - b t ht; obtain rfl := (k c).1 b; exact e d t ht
    · rintro ⟨d, c⟩ - b t ht; obtain rfl := (k' c).1 b; exact (e d t ht).symm

/-! ### Tiles -/

/-- A tile of the cover. -/
abbrev Tile (Q : Type) (S : Surface) := Q × Deck S

variable (R) in
/-- A chosen lift of a cell. -/
def lift0 (q : Q) : C(Plane, Cov S) :=
  (exists_lift ⟨Pc R false (q, false), Growth.continuous_Pc R _ _⟩ (0, 0) (above _)
    (pr_above _)).choose

variable (R) in
/-- The point `p` of a tile. -/
def tpt (T : Tile Q S) (p : Plane) : Cov S := T.2 • lift0 R T.1 p

@[fun_prop] lemma continuous_tpt (T : Tile Q S) : Continuous (tpt R T) :=
  (continuous_const_smul T.2).comp (lift0 R T.1).continuous

lemma pr_tpt (T : Tile Q S) (p : Plane) : pr (tpt R T p) = Pc R false (T.1, false) p :=
  (exists_lift ⟨Pc R false (T.1, false), Growth.continuous_Pc R _ _⟩ (0, 0) (above _)
    (pr_above _)).choose_spec.2 p

lemma tpt_clp (T : Tile Q S) (p : Plane) : tpt R T (clp p) = tpt R T p := by
  have : ∀ p, Pc R false (T.1, false) (clp p) = Pc R false (T.1, false) p := fun p =>
    Growth.Pc_eq R _ _ (clp_mem p)
  exact congrFun (lift_unique (g₁ := fun p => tpt R T (clp p)) (g₂ := tpt R T)
    ((continuous_tpt T).comp Growth.continuous_clp) (continuous_tpt T)
    (fun p => by rw [pr_tpt, pr_tpt, this]) (0, 0) (by rw [clp_eq ⟨mem01, mem01⟩])) p

lemma tpt_smul (δ : Deck S) (T : Tile Q S) (p : Plane) :
    tpt R (T.1, δ * T.2) p = δ • tpt R T p := mul_smul _ _ _

variable (R) in
lemma exists_tpt (u : Cov S) : ∃ T : Tile Q S, ∃ p ∈ unitSq, tpt R T p = u := by
  obtain ⟨q, p, hp, e⟩ := R.surj (pr u)
  obtain ⟨δ, hδ⟩ := exists_smul (u := lift0 R q p) (v := u) (by
    rw [← e]; exact (pr_tpt (R := R) (q, 1) p).trans (Growth.Pc_eq R _ _ hp))
  exact ⟨(q, δ), p, hp, hδ⟩

lemma isCompact_tile (T : Tile Q S) : IsCompact (range (tpt R T)) := by
  have : range (tpt R T) = tpt R T '' unitSq := by
    ext u; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, clp_mem p, tpt_clp T p⟩
    · rintro ⟨p, -, rfl⟩; exact ⟨p, rfl⟩
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).image (continuous_tpt T)

variable (R) in
lemma finite_tiles {K : Set (Cov S)} (hK : IsCompact K) :
    {T : Tile Q S | (range (tpt R T) ∩ K).Nonempty}.Finite := by
  have := G.finite
  have h : ∀ q, ({δ : Deck S | ∃ u ∈ range (lift0 R q), δ • u ∈ K}).Finite := fun q =>
    finite_smul_inter (by
      have := isCompact_tile (R := R) (q, 1)
      rwa [show tpt R (q, 1) = lift0 R q from funext fun p => one_smul _ _] at this) hK
  refine (finite_iUnion fun q => (h q).image fun δ => (q, δ)).subset ?_
  rintro ⟨q, δ⟩ ⟨_, ⟨p, rfl⟩, hu⟩
  exact mem_iUnion.2 ⟨q, δ, ⟨_, ⟨p, rfl⟩, hu⟩, rfl⟩

variable (R) in
/-- Near `u` only tiles through `u` occur. -/
lemma eventually_tile (u : Cov S) :
    ∀ᶠ v in 𝓝 u, ∀ T : Tile Q S, v ∈ range (tpt R T) → u ∈ range (tpt R T) := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds u
  have hF := (finite_tiles R hK).sdiff (t := {T | u ∈ range (tpt R T)})
  have : ∀ᶠ v in 𝓝 u, ∀ T ∈ {T : Tile Q S | (range (tpt R T) ∩ K).Nonempty} \
      {T | u ∈ range (tpt R T)}, v ∉ range (tpt R T) :=
    (eventually_all_finite hF).2 fun T hT =>
      (isCompact_tile T).isClosed.isOpen_compl.mem_nhds hT.2
  filter_upwards [hKn, this] with v hv h T hT
  by_contra hu
  exact h T ⟨⟨v, hT, hv⟩, hu⟩ hT

/-! ### Corners -/

variable (R) in
/-- Lifted walks on the skeleton. -/
abbrev SW (a : Cov S) (l : List (Ed Q)) (b : Cov S) : Prop := Wk (skel R) a l b

variable (R) in
/-- `a` and `b` are joined along the skeleton. -/
def Reach (a b : Cov S) : Prop := ∃ l, SW R a l b

lemma Reach.refl (a : Cov S) : Reach R a a := ⟨[], .nil a⟩
lemma Reach.symm {a b : Cov S} (h : Reach R a b) : Reach R b a :=
  h.imp' _ fun _ h => h.reverse (skel_rev R)
lemma Reach.trans {a b c : Cov S} (h : Reach R a b) (h' : Reach R b c) : Reach R a c := by
  obtain ⟨l, h⟩ := h; obtain ⟨l', h'⟩ := h'; exact ⟨_, h.append h'⟩

lemma reach_edge (T : Tile Q S) (e : Ed Q) (f : ℝ → Plane) (hf : Continuous f)
    (h : ∀ u, (skel R).path e u = Pc R false (T.1, false) (f u)) :
    Reach R (tpt R T (f 0)) (tpt R T (f 1)) :=
  ⟨[e], .single ⟨fun u => tpt R T (f u), ⟨(continuous_tpt T).comp hf,
    fun u _ => by rw [pr_tpt, h]⟩, rfl, rfl⟩⟩

lemma cl_sub (u : ℝ) : cl (1 - u) = 1 - cl u := by
  simp only [cl, max_def, min_def]; split_ifs <;> linarith

lemma reach_corner (T : Tile Q S) (c : Bool × Bool) :
    Reach R (tpt R T (0, 0)) (tpt R T (bit c.1, bit c.2)) := by
  have h1 : Reach R (tpt R T (0, 0)) (tpt R T (1, 0)) :=
    reach_edge T (false, (T.1, false)) (fun u => (u, 0)) (by fun_prop) fun _ => rfl
  have h2 : Reach R (tpt R T (0, 0)) (tpt R T (0, 1)) :=
    reach_edge T (true, (T.1, false)) (fun u => (0, u)) (by fun_prop) fun _ => rfl
  have h3 : Reach R (tpt R T (1 - 0, 1)) (tpt R T (1 - 1, 1)) :=
    reach_edge T (false, (T.1, true)) (fun u => (1 - u, 1)) (by fun_prop) fun u => by
      change R.cell T.1 (1 - cl u, 1 - cl 0) = R.cell T.1 (cl (1 - u), cl 1)
      rw [cl_sub, cl_eq mem01, cl_eq mem11, sub_zero]
  obtain ⟨_ | _, _ | _⟩ := c
  · exact .refl _
  · exact h2
  · exact h1
  · simp only [sub_zero, sub_self] at h3; exact h2.trans h3.symm

/-! ### Anchors -/

variable (R) in
/-- `a` is a corner attached to `u`. -/
def Att (u a : Cov S) : Prop := ∃ s ∈ desc R (spokes R) (pr u), Ends s u a

lemma att_smul {u a : Cov S} (h : Att R u a) (δ : Deck S) : Att R (δ • u) (δ • a) := by
  obtain ⟨s, hs, h⟩ := h; exact ⟨s, hs, h.smul δ⟩

lemma ends_spk (T : Tile Q S) (p : Plane) (c : Bool × Bool) :
    Ends (fun t => Pc R false (T.1, false) (spk p c (cl t))) (tpt R T p)
      (tpt R T (bit c.1, bit c.2)) :=
  ⟨fun t => tpt R T (spk p c (cl t)),
    ⟨(continuous_tpt T).comp ((continuous_spk _ _).comp Growth.continuous_cl),
      fun t _ => pr_tpt _ _⟩, by simp only [cl_eq mem01, spk_zero],
    by simp only [cl_eq mem11, spk_one]⟩

lemma spokes_tpt (T : Tile Q S) {p : Plane} (hp : p ∈ unitSq) :
    desc R (spokes R) (pr (tpt R T p)) = spokes R (T.1, false) p := by
  rw [pr_tpt, Growth.Pc_eq R _ _ hp]; exact desc_pt inv_spokes _ hp

lemma att_tpt (T : Tile Q S) (p : Plane) {a : Cov S} (h : Att R (tpt R T p) a) :
    ∃ c : Bool × Bool, tpt R T (bit c.1, bit c.2) = a := by
  rw [← tpt_clp] at h
  obtain ⟨s, hs, h⟩ := h
  rw [spokes_tpt T (clp_mem p)] at hs
  obtain ⟨c, -, -, rfl⟩ := hs
  exact ⟨c, (ends_spk T _ c).unique h⟩

variable (R) in
lemma exists_att (u : Cov S) : ∃ a, Att R u a := by
  obtain ⟨T, p, hp, rfl⟩ := exists_tpt R u
  obtain ⟨c, hc⟩ := exists_adm p.1
  obtain ⟨d, hd⟩ := exists_adm p.2
  refine ⟨_, _, ?_, ends_spk T p (c, d)⟩
  rw [spokes_tpt T hp]; exact ⟨(c, d), hc, hd, rfl⟩

/-- The deck transformation from the chosen point over `pr u` to `u`. -/
def shift (u : Cov S) : Deck S := (exists_smul (pr_above (pr u))).choose

lemma shift_smul (u : Cov S) : shift u • above (pr u) = u :=
  (exists_smul (pr_above (pr u))).choose_spec

lemma shift_mul (δ : Deck S) (u : Cov S) : shift (δ • u) = δ * shift u :=
  smul_inj (u := above (pr u)) (by rw [mul_smul, shift_smul]; exact shift_smul (δ • u))

variable (R) in
/-- An equivariant choice of a corner near each point of the cover. -/
def anch (u : Cov S) : Cov S := shift u • (exists_att R (above (pr u))).choose

lemma anch_smul (δ : Deck S) (u : Cov S) : anch R (δ • u) = δ • anch R u := by
  rw [anch, shift_mul, mul_smul]; rfl

lemma att_anch (u : Cov S) : Att R u (anch R u) := by
  have := att_smul (exists_att R (above (pr u))).choose_spec (shift u)
  rwa [shift_smul] at this

lemma reach_anch (T : Tile Q S) (p : Plane) : Reach R (tpt R T (0, 0)) (anch R (tpt R T p)) :=
  (att_tpt T p (att_anch _)).elim fun c e => e ▸ reach_corner T c

variable (R) in
lemma reach_all (u v : Cov S) : Reach R (anch R u) (anch R v) := by
  have loc : ∀ u, ∀ᶠ v in 𝓝 u, Reach R (anch R u) (anch R v) := fun u =>
    (eventually_tile R u).mono fun v hv => by
      obtain ⟨T, p, -, rfl⟩ := exists_tpt R v
      obtain ⟨r, rfl⟩ := hv T ⟨p, rfl⟩
      exact (reach_anch T r).symm.trans (reach_anch T p)
  have hcl : IsClopen {w | Reach R (anch R u) (anch R w)} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      exact fun z hz => (loc z).mono fun w hw hw' => hz (Reach.trans hw' hw.symm)
    · rw [isOpen_iff_mem_nhds]
      exact fun z hz => (loc z).mono fun w hw => Reach.trans hz hw
  have := hcl.eq_univ ⟨u, Reach.refl _⟩
  exact (this ▸ mem_univ v : v ∈ {w | Reach R (anch R u) (anch R w)})


/-! ### Weighted distance -/

variable (G) in
/-- The cost of a walk, charging `w v` for each crossing of `v`. -/
def cost (w : A ⊕ B → ℝ) (l : List (Ed Q)) : ℝ := (l.map fun e => w (crs G e)).sum

@[simp] lemma cost_nil (w : A ⊕ B → ℝ) : cost G w [] = 0 := rfl
@[simp] lemma cost_cons (w : A ⊕ B → ℝ) (e : Ed Q) (l : List (Ed Q)) :
    cost G w (e :: l) = w (crs G e) + cost G w l := by simp [cost]
@[simp] lemma cost_append (w : A ⊕ B → ℝ) (l l' : List (Ed Q)) :
    cost G w (l ++ l') = cost G w l + cost G w l' := by simp [cost]
@[simp] lemma cost_rev (w : A ⊕ B → ℝ) (l : List (Ed Q)) :
    cost G w (l.reverse.map (rev G)) = cost G w l := by simp [cost, Function.comp_def]

lemma cost_nonneg {w : A ⊕ B → ℝ} (hw : ∀ v, 0 ≤ w v) (l : List (Ed Q)) : 0 ≤ cost G w l :=
  List.sum_nonneg fun x hx => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx; exact hw _

lemma cost_le_cost {w w' : A ⊕ B → ℝ} {k : ℝ} (h : ∀ v, w v ≤ k * w' v) (l : List (Ed Q)) :
    cost G w l ≤ k * cost G w' l := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [cost_cons]; linarith [h (crs G e)]

variable (R) in
/-- The costs of the walks from `a` to `b`. -/
def costs (w : A ⊕ B → ℝ) (a b : Cov S) : Set ℝ := cost G w '' {l | SW R a l b}

variable (R) in
/-- The weighted distance along the skeleton. -/
def sd (w : A ⊕ B → ℝ) (a b : Cov S) : ℝ := sInf (costs R w a b)

variable {w : A ⊕ B → ℝ}

lemma sd_le (hw : ∀ v, 0 ≤ w v) {a b : Cov S} {l : List (Ed Q)} (h : SW R a l b) :
    sd R w a b ≤ cost G w l :=
  csInf_le ⟨0, by rintro _ ⟨l, -, rfl⟩; exact cost_nonneg hw l⟩ ⟨l, h, rfl⟩

lemma Reach.costs {a b : Cov S} (h : Reach R a b) : (costs R w a b).Nonempty :=
  h.elim fun l h => ⟨_, l, h, rfl⟩

lemma le_sd {a b : Cov S} (h : Reach R a b) {C : ℝ}
    (hC : ∀ l, SW R a l b → C ≤ cost G w l) : C ≤ sd R w a b :=
  le_csInf h.costs (by rintro _ ⟨l, hl, rfl⟩; exact hC l hl)

lemma exists_sd {a b : Cov S} (h : Reach R a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ l, SW R a l b ∧ cost G w l < sd R w a b + ε := by
  obtain ⟨_, ⟨l, hl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (h.costs (w := w))
    (lt_add_of_pos_right _ hε)
  exact ⟨l, hl, hlt⟩

lemma sd_comm_le (hw : ∀ v, 0 ≤ w v) {a b : Cov S} (h : Reach R a b) : sd R w b a ≤ sd R w a b :=
  le_sd h fun l hl => (sd_le hw (hl.reverse (skel_rev R))).trans_eq (cost_rev w l)

lemma sd_tri (hw : ∀ v, 0 ≤ w v) {a b c : Cov S} (h : Reach R a b) (h' : Reach R b c) :
    sd R w a c ≤ sd R w a b + sd R w b c := by
  rw [← sub_le_iff_le_add]
  refine le_sd h fun l hl => ?_
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine le_sd h' fun l' hl' => ?_
  have := sd_le hw (hl.append hl')
  rw [cost_append] at this; linarith

lemma sd_smul (δ : Deck S) (a b : Cov S) : sd R w (δ • a) (δ • b) = sd R w a b := by
  have : {l | SW R (δ • a) l (δ • b)} = {l | SW R a l b} := by
    ext l; exact ⟨fun h => by simpa using h.smul δ⁻¹, fun h => h.smul δ⟩
  simp only [sd, costs, this]

variable (R) in
/-- The weighted skeleton distance, pulled back to the cover along `anch`. -/
def sg (w : A ⊕ B → ℝ) (hw : ∀ v, 0 ≤ w v) : Gauge (Cov S) where
  d u v := sd R w (anch R u) (anch R v)
  self _ := le_antisymm (sd_le hw (.nil _)) (le_sd (.refl _) fun l _ => cost_nonneg hw l)
  comm u v := le_antisymm (sd_comm_le hw (reach_all R v u)) (sd_comm_le hw (reach_all R u v))
  tri u v x := sd_tri hw (reach_all R u v) (reach_all R v x)

lemma sg_apply (hw : ∀ v, 0 ≤ w v) (u v : Cov S) : sg R w hw u v = sd R w (anch R u) (anch R v) :=
  rfl

lemma sg_smul (hw : ∀ v, 0 ≤ w v) (δ : Deck S) (u v : Cov S) :
    sg R w hw (δ • u) (δ • v) = sg R w hw u v := by
  simp only [sg_apply, anch_smul, sd_smul]

variable (R) in
/-- A function of two points that is constant on the classes of `anch` and finite on pairs of
tiles is locally bounded. -/
lemma loc_bdd_of_anch (h : Cov S → Cov S → ℝ) (u : Cov S) :
    ∃ M, ∀ᶠ v in 𝓝 u, h (anch R u) (anch R v) ≤ M := by
  have hF := finite_tiles R (isCompact_singleton (x := u))
  let V : Set (Cov S) := ⋃ T ∈ {T : Tile Q S | (range (tpt R T) ∩ {u}).Nonempty},
    range fun c : Bool × Bool => tpt R T (bit c.1, bit c.2)
  have hV : V.Finite := hF.biUnion fun T _ => finite_range _
  obtain ⟨M, hM⟩ := (hV.image (h (anch R u))).bddAbove
  refine ⟨M, (eventually_tile R u).mono fun v hv => hM ⟨_, ?_, rfl⟩⟩
  obtain ⟨T, p, -, rfl⟩ := exists_tpt R v
  obtain ⟨r, hr⟩ := hv T ⟨p, rfl⟩
  exact mem_iUnion₂.2 ⟨T, ⟨_, ⟨r, rfl⟩, hr⟩, att_tpt T p (att_anch _)⟩

lemma sg_loc (hw : ∀ v, 0 ≤ w v) (u : Cov S) : ∃ M, ∀ᶠ v in 𝓝 u, sg R w hw u v ≤ M :=
  loc_bdd_of_anch R (sd R w) u

end
end Fried.Invariance
