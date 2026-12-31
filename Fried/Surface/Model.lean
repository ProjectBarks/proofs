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

public import Fried.Surface.Build
public import Fried.Surface.Twist

/-! Lemma 2.1: the surface of a cyclic datum with its symmetry and twists. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Surface

open Set Filter Topology

noncomputable section

/-! ### Genus -/

lemma hasWinding_W {X : Type} [TopologicalSpace X] (φ : C(X, UnitAddCircle)) (c : Loop X) :
    HasWinding (φ.comp c) (Growth.W φ c) :=
  have h := Growth.isLift_lift (φ.comp c)
  ⟨_, h.cont, h.coe, by have := h.add 0; rwa [zero_add] at this⟩

lemma genus_of_W {S : Fried.Surface} (φ : Fin 4 → C(S, UnitAddCircle)) (γ : Fin 4 → Loop S)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i j, Growth.W (φ i) (γ j) = M i j) (hM : M.det ≠ 0) :
    GenusAtLeastTwo S := ⟨φ, γ, M, fun i j => h i j ▸ hasWinding_W _ _, hM⟩

lemma det_ne_zero_of_ker {M : Matrix (Fin 4) (Fin 4) ℤ} (h : ∀ v, M.mulVec v = 0 → v = 0) :
    M.det ≠ 0 := fun e => by
  obtain ⟨v, hv, e'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
  exact hv (h v e')

/-! ### The cyclic gluing -/

variable {x : ℝ} {D : CyclicDatum x}

/-- Shift of crossings. -/
def shiftCross (s : ZMod D.m) : Equiv.Perm D.Cross where
  toFun q := ⟨(shiftA D s q.1.1, shiftB D s q.1.2), (cross_shift s _ _).2 q.2⟩
  invFun q := ⟨(shiftA D (-s) q.1.1, shiftB D (-s) q.1.2), (cross_shift (-s) _ _).2 q.2⟩
  left_inv q := by simp
  right_inv q := by simp

lemma iter_shiftCross (k : ℕ) (q : D.Cross) :
    (shiftCross (1 : ZMod D.m) : _ → _)^[k] q = shiftCross k q := by
  induction k with
  | zero => exact Subtype.ext (by simp [shiftCross])
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Subtype.ext (by simp [shiftCross, add_assoc])

/-- An equivariant key ordering the crossings along each curve. -/
def xKey (q : D.Cross) : ℕ :=
  2 * (Fintype.equivFin D.cols q.1.2.1 : ℕ) + if q.1.1.2 = q.1.2.2 then 0 else 1

lemma xKey_shift (s : ZMod D.m) (q : D.Cross) : xKey (shiftCross s q) = xKey q := by
  simp [xKey, shiftCross]

lemma xKey_inj {q r : D.Cross} (h : xKey q = xKey r) :
    q.1.2.1 = r.1.2.1 ∧ (q.1.1.2 = q.1.2.2 ↔ r.1.1.2 = r.1.2.2) := by
  unfold xKey at h
  refine ⟨(Fintype.equivFin D.cols).injective (Fin.ext ?_), ?_⟩ <;> split_ifs at h <;> simp_all <;> omega

lemma cross_cases (q : D.Cross) : q.1.1 = (q.1.2.1.1.1, q.1.2.2) ∨
    (q.1.1.2 ≠ q.1.2.2 ∧ q.1.1 = (q.1.2.1.1.2.1, q.1.2.2 + q.1.2.1.1.2.2)) := by
  obtain ⟨⟨a, b⟩, hq⟩ := q
  rcases id hq with h | ⟨h0, h⟩
  · exact Or.inl h
  · have := delay_lt' b.1; simp only at h0
    refine Or.inr ⟨?_, h⟩
    simp only at h ⊢; rw [h]
    simpa using cast_ne_zero (D := D) h0 (by omega)

lemma xKey_inj_row (q r : D.Cross) (h : q.1.1 = r.1.1) (hk : xKey q = xKey r) : q = r := by
  obtain ⟨hc, hs⟩ := xKey_inj hk
  refine Subtype.ext (Prod.ext h (Prod.ext hc ?_))
  rcases cross_cases q with e | ⟨e0, e⟩ <;> rcases cross_cases r with e' | ⟨e0', e'⟩
  · rw [e, e'] at h; exact (Prod.mk.inj h).2
  · exact absurd (hs.1 (by rw [e])) e0'
  · exact absurd (hs.2 (by rw [e'])) e0
  · rw [e, e', hc] at h; exact add_right_cancel (Prod.mk.inj h).2

lemma xKey_inj_col (q r : D.Cross) (h : q.1.2 = r.1.2) (hk : xKey q = xKey r) : q = r := by
  obtain ⟨-, hs⟩ := xKey_inj hk
  refine Subtype.ext (Prod.ext ?_ h)
  rw [h] at hs
  rcases cross_cases q with e | ⟨e0, e⟩ <;> rcases cross_cases r with e' | ⟨e0', e'⟩
  · rw [e, e', h]
  · exact absurd (hs.1 (by rw [e, h])) e0'
  · exact absurd (hs.2 (by rw [e'])) (h ▸ e0)
  · rw [e, e', h]

variable (D)

/-- The equivariant tiling on the crossings. -/
def xTiling : Tiling D.Cross D.VA D.VB :=
  Tiling.ofKey (·.1.1) (·.1.2) xKey xKey_inj_row xKey_inj_col

lemma xTiling_connected : (xTiling D).Connected := by
  have : Nonempty D.Cross := ⟨⟨((false, 0), (⟨_, D.has_single⟩, 0)), Or.inl rfl⟩⟩
  refine (xTiling D).connected fun a a' => ?_
  let R : D.VA → D.VA → Prop := fun a a' =>
    ∃ q r, (xTiling D).row q = a ∧ (xTiling D).row r = a' ∧ (xTiling D).col q = (xTiling D).col r
  let P : CA D ⊕ CB D → Prop := fun v => match v with
    | .inl a' => Relation.ReflTransGen R a a'
    | .inr b => ∃ a', cross D a' b ∧ Relation.ReflTransGen R a a'
  have step : ∀ u v, (cgraph D).Adj u v → P u → P v := by
    rintro (u | u) (v | v) h hu
    · exact h.elim
    · exact ⟨u, h, hu⟩
    · obtain ⟨w, hw, h4⟩ := hu
      exact h4.tail ⟨⟨(w, u), hw⟩, ⟨(v, u), h⟩, rfl, rfl, rfl⟩
    · exact h.elim
  obtain ⟨w⟩ := cgraph_connected D (.inl a) (.inl a')
  have : ∀ {u v} (_ : (cgraph D).Walk u v), P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (step _ _ h hu)
  exact this w Relation.ReflTransGen.refl

/-- The gluing of a cyclic datum. -/
def xGluing : Fried.Gluing D.VA D.VB D.Cross :=
  (xTiling D).glue (fun a => ⟨⟨(a, (⟨_, D.has_next a.1⟩, a.2)), Or.inl rfl⟩, rfl⟩)
    (fun b => ⟨⟨(_, b), cross_base b⟩, rfl⟩) (xTiling_connected D)

variable {D}

lemma xAut (s : ZMod D.m) : (comb (xGluing D)).Aut (shiftCross s) :=
  ⟨cycPerm_comm xKey_inj_row _ _ (shiftA D s).injective (fun _ => rfl) (xKey_shift s),
   cycPerm_comm xKey_inj_col _ _ (shiftB D s).injective (fun _ => rfl) (xKey_shift s)⟩

lemma xInter : (xGluing D).inter = D.inter := by
  ext a b
  exact card_edge (cross D) a b

lemma card_hv (a : D.VA) (b : D.VB) :
    Nat.card {q // (hside (xGluing D)).L.lab q = a ∧ (vside (xGluing D)).L.lab q = b} = D.inter a b :=
  congrFun (congrFun xInter a) b

lemma card_vh (a : D.VA) (b : D.VB) :
    Nat.card {q // (vside (xGluing D)).L.lab q = b ∧ (hside (xGluing D)).L.lab q = a} = D.inter a b :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)).trans (card_hv a b)

/-! ### The model -/

open Classical in
lemma inter_ite (a : D.VA) (b : D.VB) : D.inter a b = if crosses b.1.1 b.2 a then 1 else 0 := rfl

lemma W_self {A B Q I : Type} {G : Fried.Gluing A B Q} (S : Side G I) (i j : I) :
    Growth.W (S.dual i) (S.core j) = 0 := by
  by_cases e : i = j
  · exact e ▸ S.W_dual_self i
  · rw [S.W_core j _ (fun _ => 0) fun q hq s hs => ?_]
    · simp
    · rw [S.dual_pt _ _ (S.mem_sw hs half_mem01), Side.tr, ite_eq_right (hq ▸ Ne.symm e)]; simp

/-- The column `(false, false, 1)` at position `k`. -/
def nb (k : ZMod D.m) : D.VB := (⟨_, D.has_next false⟩, k)

lemma inter_nb (k l : ZMod D.m) : D.inter (false, l) (nb k) = if l = k ∨ l = k + 1 then 1 else 0 := by
  rw [inter_ite]; simp [nb, crosses]

/-- Genus at least two from two rows and two columns with a triangular intersection pattern. -/
lemma genus_of_cross {A B Q : Type} {G : Fried.Gluing A B Q} (a a' : A) (b b' : B)
    (h00 : G.inter a b = 1) (h10 : G.inter a' b = 1) (h01 : G.inter a b' = 0)
    (h11 : G.inter a' b' = 1) : GenusAtLeastTwo (surface G) := by
  have e1 : ∀ a b, Growth.W ((vside G).dual b) ((hside G).core a) = G.inter a b :=
    fun a b => cross_hv.W_dual a b
  have e2 : ∀ a b, Growth.W ((hside G).dual a) ((vside G).core b) = G.inter a b := fun a b =>
    (cross_vh.W_dual b a).trans (congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)))
  refine genus_of_W (S := surface G) ![(vside G).dual b, (vside G).dual b', (hside G).dual a,
    (hside G).dual a'] ![(hside G).core a, (hside G).core a', (vside G).core b, (vside G).core b']
    !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1] (fun i j => ?_) (det_ne_zero_of_ker fun v hv => ?_)
  · fin_cases i <;> fin_cases j
    · exact (e1 a b).trans (by rw [h00]; rfl)
    · exact (e1 a' b).trans (by rw [h10]; rfl)
    · exact W_self _ _ _
    · exact W_self _ _ _
    · exact (e1 a b').trans (by rw [h01]; rfl)
    · exact (e1 a' b').trans (by rw [h11]; rfl)
    · exact W_self _ _ _
    · exact W_self _ _ _
    · exact W_self _ _ _
    · exact W_self _ _ _
    · exact (e2 a b).trans (by rw [h00]; rfl)
    · exact (e2 a b').trans (by rw [h01]; rfl)
    · exact W_self _ _ _
    · exact W_self _ _ _
    · exact (e2 a' b).trans (by rw [h10]; rfl)
    · exact (e2 a' b').trans (by rw [h11]; rfl)
  · have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
    ext i; fin_cases i <;> simp <;> omega

lemma xGenus : GenusAtLeastTwo (surface (xGluing D)) := by
  have h10 : (1 : ZMod D.m) ≠ 0 := one_ne_zero'
  have h02 : (0 : ZMod D.m) ≠ 1 + 1 := by
    have := D.three_le
    simpa [eq_comm] using cast_add_ne_zero (D := D) (l := 1) (l' := 1) one_pos (by omega) (by omega)
  refine genus_of_cross (false, 0) (false, 1) (nb 0) (nb 1) ?_ ?_ ?_ ?_ <;>
    simp [xInter, inter_nb, h10.symm, h02]

/-- The symmetry. -/
def xSym (D : CyclicDatum x) : Space (xGluing D) ≃ₜ Space (xGluing D) := permHomeo (xAut 1)

lemma xSym_pt (q : D.Cross) (p : Plane) (hp : p ∈ unitSq) :
    xSym D (Space.pt (xGluing D) q p) = Space.pt _ (shiftCross 1 q) p := permHomeo_pt _ q hp

/-- The cyclic model of `D`. -/
def xModel (D : CyclicDatum x) : CyclicModel D where
  S := surface (xGluing D)
  genus := xGenus
  G := xGluing D
  row_eq _ := rfl
  col_eq _ := rfl
  R := realization _
  P := pair _
  carries := carries
  inter_eq := pair_inter.trans xInter
  distinctA a a' h := by
    obtain ⟨b, hb⟩ := exists_sepA h
    refine cross_hv.not_sameClass b ?_
    rw [card_hv, card_hv, inter_ite, inter_ite]
    unfold cross at hb
    split_ifs <;> simp_all
  distinctB b b' := fun ⟨a, h⟩ => cross_vh.not_sameClass a (by rwa [card_vh, card_vh])
  σ := xSym D
  σ_oriented := permHomeo_oriented _
  σ_order y := by
    induction y using Space.ind with | h q p hp => ?_
    refine (hpow_permHomeo (xAut 1) D.m q hp).trans ?_
    rw [iter_shiftCross, ZMod.natCast_self]
    congr 1; exact Subtype.ext (by simp [shiftCross])
  σ_free k h0 h1 := by
    obtain ⟨q⟩ := (xGluing D).nonempty
    refine ⟨Space.pt _ q (1 / 2, 1 / 2), fun e => ?_⟩
    have e := (hpow_permHomeo (xAut 1) k q (sub_openSq half_mem_open)).symm.trans e
    rw [iter_shiftCross] at e
    have := congrArg (·.1.1.2) (Space.eq_of_pt_eq_open half_mem_open (sub_openSq half_mem_open) e).1
    exact cast_ne_zero h0 h1 (by simpa [shiftCross] using this)
  σ_cells := xSym_pt
  σ_curves
    | .inl a => (Loop.range_map (xSym D) _).trans
        ((hside _).image_core (π := shiftCross 1) (ρ := shiftA D 1) (fun _ => rfl)
          (shiftA D 1).injective xSym_pt a)
    | .inr b => (Loop.range_map (xSym D) _).trans
        ((vside _).image_core (π := shiftCross 1) (ρ := shiftB D 1) (fun _ => rfl)
          (shiftB D 1).injective xSym_pt b)
  twist := twist _
  isShear := isShear_twist
  isTwist := isDehnTwist_twist
  equivariant
    | .inl a, y => (hside _).twist_equiv (ρ := shiftA D 1) (xAut 1).right (fun _ => rfl)
        (shiftA D 1).injective xSym_pt a y
    | .inr b, y => (vside _).twist_equiv (ρ := shiftB D 1) (xAut 1).up (fun _ => rfl)
        (shiftB D 1).injective xSym_pt b y

/-- Lemma 2.1. -/
theorem cyclicSurface : Fried.Contract.CyclicSurface := fun _ D => ⟨xModel D⟩


end
end Fried.Surface
