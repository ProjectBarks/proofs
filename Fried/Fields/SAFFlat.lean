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

public import Fried.Fields.SAFPenner
public import Fried.GeoContracts

/-! The Sah–Arnoux–Fathi invariant of the foliations of a translation surface glued from
parallelograms, through the `J` invariant of Kenyon and Smillie (Calta–Smillie,
arXiv:math/0703567, §2; Calta–Schmidt, arXiv:1210.1293, §2.2). -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Fields

open Polynomial IntermediateField Finset Matrix

lemma qsmul_nn {E : Type*} [AddCommGroup E] [Module ℚ E] (r : ℚ) (e : E) : (-r) • (-e) = r • e := by
  rw [neg_smul, smul_neg, neg_neg]

lemma nsmul_comm' {E : Type*} [AddCommGroup E] [Module ℚ E] (n : ℕ) (r : ℚ) (e : E) :
    n • r • -e = -(r • n • e) := by
  rw [smul_comm, smul_neg, smul_neg]

/-! ### The projected `J` invariant of polygons -/

lemma wedge_para (o a b : ℝ) :
    wedge o (o + a) + wedge (o + a) (o + a + b) + wedge (o + a + b) (o + b) + wedge (o + b) o =
      (2 : ℚ) • wedge a b := by
  simp only [map_add, LinearMap.add_apply, wedge_self]
  rw [wedge_swap o a, wedge_swap o b, two_smul]
  abel

lemma paraJ_eq (π : Plane →ₗ[ℝ] ℝ) (o a b : Plane) :
    paraJ π o a b = (2 : ℚ) • wedge (π a) (π b) := by
  rw [← wedge_para (π o)]
  simp [paraJ, polyJ, Fin.sum_univ_four, finRotate_apply]

@[simp] lemma actL_apply (L : Mat2) (p : Plane) : actL L p = act L p := rfl

/-! ### Agreement with interval exchanges -/

/-- The projected `J` invariant of Veech's suspension polygon of an interval exchange: the
lower side runs through the intervals in the order `π`, the upper side in the order
`0, …, n-1`. -/
noncomputable def veechJ {n : ℕ} (π : Equiv.Perm (Fin n)) (l : Fin n → ℝ) : Wedge :=
  (∑ i, wedge (∑ j, if π j < π i then l j else 0) (l i)) +
    ∑ i, wedge ((∑ j, if j < i then l j else 0) + l i) (∑ j, if j < i then l j else 0)

/-- On Veech's suspensions the projected `J` invariant is the Sah–Arnoux–Fathi invariant of
the interval exchange, up to sign. -/
theorem veechJ_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (l : Fin n → ℝ) :
    veechJ π l = - ietSAF π l := by
  rw [veechJ, ietSAF, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_add, LinearMap.add_apply, wedge_self, zero_add, ietShift, map_sub,
    wedge_swap (l i) (∑ j, if π j < π i then l j else 0)]
  abel

/-! ### Glued parallelograms -/

section Glued
variable {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q] [DecidableEq A] [DecidableEq B]

/-- The edge cocycle: the value of `π` on the side of a cell crossing the curve `v`. -/
def edge (σ : Gluing.Shape A B) (π : Plane → ℝ) : A ⊕ B → ℝ :=
  Sum.elim (fun a => π (σ.ey a)) fun b => π (σ.ex b)

/-- The shape with edge cocycles `u` and `v`. -/
def shapeOf (u v : A ⊕ B → ℝ) : Gluing.Shape A B :=
  ⟨fun b => (u (.inr b), v (.inr b)), fun a => (u (.inl a), v (.inl a))⟩

@[simp] lemma edge_shapeOf_dx (u v : A ⊕ B → ℝ) : edge (shapeOf u v) dx = u := by
  ext (a | b) <;> rfl
@[simp] lemma edge_shapeOf_dy (u v : A ⊕ B → ℝ) : edge (shapeOf u v) dy = v := by
  ext (a | b) <;> rfl

lemma sum_cells {E : Type*} [AddCommMonoid E] (G : Gluing A B Q) (f : A → B → E) :
    ∑ q, f (G.row q) (G.col q) = ∑ a, ∑ b, G.inter a b • f a b := by
  rw [← Fintype.sum_prod_type', ← sum_fiberwise univ (fun q => (G.row q, G.col q))]
  refine sum_congr rfl fun ab _ => ?_
  rw [sum_congr rfl (g := fun _ => f ab.1 ab.2) fun q hq => by
    rw [← (mem_filter.1 hq).2], sum_const]
  congr 1
  rw [Gluing.inter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Prod.ext_iff]

lemma saf_interForm (Ω : Matrix A B ℕ) (e : A ⊕ B → ℝ) :
    saf (interForm Ω) e = (2 : ℚ) • ∑ a, ∑ b, Ω a b • wedge (e (.inl a)) (e (.inr b)) := by
  have h1 : ∀ a b, interForm Ω (.inl a) (.inr b) • wedge (e (.inl a)) (e (.inr b)) =
      Ω a b • wedge (e (.inl a)) (e (.inr b)) := fun a b => by
    simp [interForm, side, adjQ, bipartiteAdj, Nat.cast_smul_eq_nsmul]
  have h2 : ∀ a b, interForm Ω (.inr b) (.inl a) • wedge (e (.inr b)) (e (.inl a)) =
      Ω a b • wedge (e (.inl a)) (e (.inr b)) := fun a b => by
    rw [interForm_skew Ω (.inl a), wedge_swap (e (.inl a)), ← h1, qsmul_nn]
  have h3 : ∀ a a' : A, interForm Ω (.inl a) (.inl a') = 0 := fun _ _ => by
    simp [interForm, adjQ, bipartiteAdj]
  have h4 : ∀ b b' : B, interForm Ω (.inr b) (.inr b') = 0 := fun _ _ => by
    simp [interForm, adjQ, bipartiteAdj]
  rw [saf_eq_sum, two_smul]
  simp only [Fintype.sum_sum_type, h1, h2, h3, h4, zero_smul, sum_const_zero, zero_add, add_zero]
  rw [sum_comm (f := fun b a => Ω a b • wedge (e (.inl a)) (e (.inr b)))]

/-- The projected `J` invariant of a glued surface is the cohomological invariant of its edge
cocycle. -/
theorem shapeSAF_eq (G : Gluing A B Q) (σ : Gluing.Shape A B) (π : Plane →ₗ[ℝ] ℝ) :
    shapeSAF G σ π = - saf (interForm G.inter) (edge σ π) := by
  rw [shapeSAF, saf_interForm, sum_cells G fun a b => paraJ π 0 (σ.ex b) (σ.ey a)]
  simp only [paraJ_eq, smul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  change _ • _ • wedge (edge σ π (.inr b)) (edge σ π (.inl a)) = _
  rw [wedge_swap (edge σ π (.inl a))]
  exact nsmul_comm' _ _ _

/-! ### Holonomy of the core curves -/

/-- The holonomy of the core curve `v`, measured by `π`. -/
noncomputable def coreHol (G : Gluing A B Q) (σ : Gluing.Shape A B) (π : Plane → ℝ) :
    A ⊕ B → ℝ :=
  Sum.elim (fun a => ∑ q, if G.row q = a then π (σ.ex (G.col q)) else 0)
    fun b => ∑ q, if G.col q = b then π (σ.ey (G.row q)) else 0

lemma coreHol_eq (G : Gluing A B Q) (σ : Gluing.Shape A B) (π : Plane → ℝ) :
    coreHol G σ π = toR (adjQ G.inter) *ᵥ edge σ π := by
  ext (a | b)
  · simp only [coreHol, Sum.elim_inl]
    rw [sum_cells G fun a' b => if a' = a then π (σ.ex b) else 0]
    simp [mulVec, dotProduct, toR, adjQ, bipartiteAdj, edge]
  · simp only [coreHol, Sum.elim_inr]
    rw [sum_cells G fun a b' => if b' = b then π (σ.ey a) else 0]
    simp [mulVec, dotProduct, toR, adjQ, bipartiteAdj, edge]

lemma toR_interForm_mulVec (Ω : Matrix A B ℕ) (e : A ⊕ B → ℝ) (v : A ⊕ B) :
    (toR (interForm Ω) *ᵥ e) v = (side v : ℝ) * (toR (adjQ Ω) *ᵥ e) v := by
  simp only [interForm, mulVec, dotProduct, toR, mul_sum, mul_assoc, map_apply, of_apply, map_mul, eq_ratCast]

lemma wedge_add_ker (Ω : Matrix A B ℕ) (a : A → ℝ) (b : B → ℝ) (da : A → ℝ) (db : B → ℝ)
    (ha : ∀ x, ∑ y, (Ω x y : ℝ) * db y = 0) (hb : ∀ y, ∑ x, (Ω x y : ℝ) * da x = 0) :
    ∑ x, ∑ y, Ω x y • wedge (a x + da x) (b y + db y) = ∑ x, ∑ y, Ω x y • wedge (a x) (b y) := by
  have k : ∀ (n : ℕ) (u w : ℝ), n • wedge u w = wedge u (n * w) := fun n u w => by
    rw [← nsmul_eq_mul, map_nsmul]
  have k' : ∀ (n : ℕ) (u w : ℝ), n • wedge u w = wedge (n * u) w := fun n u w => by
    rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply]
  have h1 : ∀ (u : A → ℝ), ∑ x, ∑ y, Ω x y • wedge (u x) (db y) = 0 := fun u =>
    sum_eq_zero fun x _ => by simp only [k, ← map_sum, ha, map_zero]
  have h2 : ∑ x, ∑ y, Ω x y • wedge (da x) (b y) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun y _ => by
      simp only [k', ← LinearMap.sum_apply, ← map_sum, hb, map_zero, LinearMap.zero_apply]
  simp only [map_add, LinearMap.add_apply, smul_add, sum_add_distrib, h1, h2, add_zero]

lemma saf_add_ker (Ω : Matrix A B ℕ) (e d : A ⊕ B → ℝ) (hd : toR (adjQ Ω) *ᵥ d = 0) :
    saf (interForm Ω) (e + d) = saf (interForm Ω) e := by
  rw [saf_interForm, saf_interForm]
  congr 1
  refine wedge_add_ker Ω _ _ _ _ (fun x => ?_) fun y => ?_
  · simpa [mulVec, dotProduct, toR, adjQ, bipartiteAdj] using congrFun hd (.inl x)
  · simpa [mulVec, dotProduct, toR, adjQ, bipartiteAdj] using congrFun hd (.inr y)

/-- The invariant depends only on the holonomy of the core curves. -/
theorem shapeSAF_congr (G : Gluing A B Q) {σ σ' : Gluing.Shape A B} {π π' : Plane →ₗ[ℝ] ℝ}
    (h : coreHol G σ π = coreHol G σ' π') : shapeSAF G σ π = shapeSAF G σ' π' := by
  rw [coreHol_eq, coreHol_eq] at h
  rw [shapeSAF_eq, shapeSAF_eq]
  congr 1
  have hd : toR (adjQ G.inter) *ᵥ (edge σ π - edge σ' π') = 0 := by
    rw [mulVec_sub, h, sub_self]
  rw [← saf_add_ker G.inter (edge σ' π') _ hd, add_sub_cancel]

/-! ### Vanishing -/

lemma saf_penner_eq_zero' (Ω : Matrix A B ℕ) (w : List (A ⊕ B)) {x : ℝ} (hx : IsBiPerron x)
    (hmu : mu x = x) (h : traceField x = ℚ⟮x⟯) {k : ℕ} (hk : 1 ≤ k) {v : A ⊕ B → ℝ} {c : ℝ}
    (hv : toR (pennerQ Ω w) *ᵥ v = c • v)
    (hc : c = x ^ k ∨ c = -x ^ k ∨ c = (x ^ k)⁻¹ ∨ c = -(x ^ k)⁻¹) :
    saf (interForm Ω) v = 0 := by
  have hi : IsIntegral ℚ (x ^ k) := (hx.2.1.pow k).tower_top
  have h1 : 1 < x ^ k := one_lt_pow₀ hx.1 (by omega)
  exact saf_eq_zero_of_stretch (pennerQ_preserves Ω w) h1 hi
    (traceField_eq hi (by linarith) (not_isConj_inv_pow hx hmu h hk)) hv hc

/-- If the edge cocycle of a foliation on a glued surface is an eigenvector of a Penner matrix
with eigenvalue `±x^(±k)`, where `x` is as in Remark 6.2, its Sah–Arnoux–Fathi invariant
vanishes. -/
theorem shapeSAF_eq_zero (G : Gluing A B Q) (σ : Gluing.Shape A B) (π : Plane →ₗ[ℝ] ℝ)
    (w : List (A ⊕ B)) {x : ℝ} (hx : IsBiPerron x) (hmu : mu x = x)
    (h : traceField x = ℚ⟮x⟯) {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hv : toR (pennerQ G.inter w) *ᵥ edge σ π = c • edge σ π)
    (hc : c = x ^ k ∨ c = -x ^ k ∨ c = (x ^ k)⁻¹ ∨ c = -(x ^ k)⁻¹) : shapeSAF G σ π = 0 := by
  rw [shapeSAF_eq, saf_penner_eq_zero' _ w hx hmu h hk hv hc, neg_zero]

/-! ### The action of the twists on edge cocycles -/

lemma toR_mul {V : Type*} [Fintype V] (M N : Matrix V V ℚ) : toR (M * N) = toR M * toR N :=
  Matrix.map_mul

lemma toR_twistQ_mulVec (Ω : Matrix A B ℕ) (v : A ⊕ B) (e : A ⊕ B → ℝ) :
    toR (twistQ Ω v) *ᵥ e = Function.update e v (e v + (toR (adjQ Ω) *ᵥ e) v) := by
  have : toR (twistQ Ω v) = 1 + Matrix.of fun u t => if u = v then toR (adjQ Ω) v t else 0 := by
    ext u t
    simp [twistQ, toR, Matrix.one_apply]; split_ifs <;> simp
  rw [this, add_mulVec, one_mulVec]
  ext u
  by_cases hu : u = v
  · subst hu; simp [mulVec, dotProduct]
  · simp [mulVec, dotProduct, hu]

lemma pennerQ_cons_mulVec (Ω : Matrix A B ℕ) (v : A ⊕ B) (w : List (A ⊕ B)) (e : A ⊕ B → ℝ) :
    toR (pennerQ Ω (v :: w)) *ᵥ e = toR (pennerQ Ω w) *ᵥ (toR (twistQ Ω v) *ᵥ e) := by
  rw [pennerQ_cons, toR_mul, mulVec_mulVec]

/-- The pullback of an edge cocycle by the shear about `v`: the side crossing `v` is carried
once around the cylinder of `v`. -/
noncomputable def shearPull (G : Gluing A B Q) (v : A ⊕ B) (e : A ⊕ B → ℝ) : A ⊕ B → ℝ :=
  Function.update e v (e v + Sum.elim
    (fun a => ∑ q, if G.row q = a then e (.inr (G.col q)) else 0)
    (fun b => ∑ q, if G.col q = b then e (.inl (G.row q)) else 0) v)

lemma shearPull_eq (G : Gluing A B Q) (v : A ⊕ B) (e : A ⊕ B → ℝ) :
    shearPull G v e = toR (twistQ G.inter v) *ᵥ e := by
  have h := congrFun (coreHol_eq G (shapeOf e e) dx) v
  rw [edge_shapeOf_dx] at h
  rw [toR_twistQ_mulVec, ← h, shearPull]
  rfl

lemma pennerQ_nil_mulVec (Ω : Matrix A B ℕ) (e : A ⊕ B → ℝ) : toR (pennerQ Ω []) *ᵥ e = e := by
  rw [toR_pennerQ]; simp [penner, Matrix.map_one]

lemma pennerQ_append_mulVec (Ω : Matrix A B ℕ) (w w' : List (A ⊕ B)) (e : A ⊕ B → ℝ) :
    toR (pennerQ Ω (w ++ w')) *ᵥ e = toR (pennerQ Ω w') *ᵥ (toR (pennerQ Ω w) *ᵥ e) := by
  induction w generalizing e with
  | nil => rw [List.nil_append, pennerQ_nil_mulVec]
  | cons v w ih => rw [List.cons_append, pennerQ_cons_mulVec, pennerQ_cons_mulVec, ih]

/-- The pullback of edge cocycles by the product of the shears of `w`, the first acting first,
is the Penner matrix of the reversed word. -/
theorem foldr_shearPull (G : Gluing A B Q) (w : List (A ⊕ B)) (e : A ⊕ B → ℝ) :
    w.foldr (shearPull G) e = toR (pennerQ G.inter w.reverse) *ᵥ e := by
  induction w with
  | nil => rw [toR_pennerQ]; simp [penner, Matrix.map_one]
  | cons v w ih =>
    rw [List.foldr_cons, ih, shearPull_eq, List.reverse_cons, pennerQ_append_mulVec,
      pennerQ_cons_mulVec, pennerQ_nil_mulVec]

/-- Reversing the orientation of the edges crossing the curves of `B`. -/
noncomputable def flip (e : A ⊕ B → ℝ) : A ⊕ B → ℝ := fun v => (side v : ℝ) * e v

lemma flip_flip (e : A ⊕ B → ℝ) : flip (flip e) = e := by
  ext (a | b) <;> simp [flip, side]

lemma flip_smul (c : ℝ) (e : A ⊕ B → ℝ) : flip (c • e) = c • flip e := by
  ext v; simp [flip]; ring

lemma adjQ_mulVec_update (Ω : Matrix A B ℕ) (v : A ⊕ B) (e : A ⊕ B → ℝ) (r : ℝ) :
    (toR (adjQ Ω) *ᵥ Function.update e v r) v = (toR (adjQ Ω) *ᵥ e) v := by
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t = v
  · subst ht; rcases t with t | t <;> simp [toR, adjQ, bipartiteAdj]
  · simp [ht]

lemma adjQ_mulVec_flip (Ω : Matrix A B ℕ) (v : A ⊕ B) (e : A ⊕ B → ℝ) :
    (toR (adjQ Ω) *ᵥ flip e) v = - (side v : ℝ) * (toR (adjQ Ω) *ᵥ e) v := by
  simp only [mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rcases v with v | v <;> rcases t with t | t <;> simp [toR, adjQ, bipartiteAdj, flip, side]

lemma twist_flip_inv (Ω : Matrix A B ℕ) (v : A ⊕ B) (e : A ⊕ B → ℝ) :
    toR (twistQ Ω v) *ᵥ flip (toR (twistQ Ω v) *ᵥ e) = flip e := by
  have h : ∀ r, flip (Function.update e v r) = Function.update (flip e) v (side v * r) := by
    intro r; ext u
    by_cases hu : u = v
    · subst hu; simp [flip]
    · simp [flip, hu]
  rw [toR_twistQ_mulVec, toR_twistQ_mulVec, h, adjQ_mulVec_update, adjQ_mulVec_flip,
    Function.update_self, Function.update_idem, Function.update_eq_self_iff]
  simp only [flip]; ring

lemma penner_flip_inv (Ω : Matrix A B ℕ) (w : List (A ⊕ B)) (e : A ⊕ B → ℝ) :
    toR (pennerQ Ω w.reverse) *ᵥ flip (toR (pennerQ Ω w) *ᵥ e) = flip e := by
  induction w generalizing e with
  | nil => simp [pennerQ_nil_mulVec]
  | cons v w ih =>
    rw [List.reverse_cons, pennerQ_append_mulVec, pennerQ_cons_mulVec Ω v w, ih,
      pennerQ_cons_mulVec, twist_flip_inv, pennerQ_nil_mulVec]

/-- After flipping signs, an eigenvector of the Penner matrix of `w` with eigenvalue `c` is an
eigenvector for the reversed word with eigenvalue `1/c`. -/
theorem flip_eigen (Ω : Matrix A B ℕ) (w : List (A ⊕ B)) {e : A ⊕ B → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : toR (pennerQ Ω w) *ᵥ e = c • e) :
    toR (pennerQ Ω w.reverse) *ᵥ flip e = c⁻¹ • flip e := by
  have := penner_flip_inv Ω w e
  rw [h, flip_smul, mulVec_smul] at this
  rw [eq_inv_smul_iff₀, this]
  exact hc

/-- The shape of the invariant flat structure of a Penner word, from a positive eigenvector
`u` of the reversed word and a positive eigenvector `v` of the word itself. -/
noncomputable def pennerShape (u v : A ⊕ B → ℝ) : Gluing.Shape A B := shapeOf u (flip v)

lemma pennerShape_valid (G : Gluing A B Q) {u v : A ⊕ B → ℝ} (hu : ∀ t, 0 < u t)
    (hv : ∀ t, 0 < v t) : Gluing.Shape.Valid G (pennerShape u v) := fun q => by
  have := hu (.inr (G.col q)); have := hu (.inl (G.row q))
  have := hv (.inr (G.col q)); have := hv (.inl (G.row q))
  simp [pennerShape, shapeOf, flip, side]; positivity

/-- Both invariant foliations of `pennerShape` have vanishing invariant. -/
theorem pennerShape_saf_zero (G : Gluing A B Q) (w : List (A ⊕ B)) {x : ℝ} (hx : IsBiPerron x)
    (hmu : mu x = x) (h : traceField x = ℚ⟮x⟯) {k : ℕ} (hk : 1 ≤ k) {u v : A ⊕ B → ℝ}
    (hu : toR (pennerQ G.inter w.reverse) *ᵥ u = x ^ k • u)
    (hv : toR (pennerQ G.inter w) *ᵥ v = x ^ k • v) :
    w.foldr (shearPull G) (edge (pennerShape u v) dx) = x ^ k • edge (pennerShape u v) dx ∧
    w.foldr (shearPull G) (edge (pennerShape u v) dy) = (x ^ k)⁻¹ • edge (pennerShape u v) dy ∧
    shapeSAF G (pennerShape u v) dx = 0 ∧ shapeSAF G (pennerShape u v) dy = 0 := by
  have h0 : x ^ k ≠ 0 := pow_ne_zero _ (by linarith [hx.1])
  have hv' := flip_eigen _ w h0 hv
  simp only [pennerShape, edge_shapeOf_dx, edge_shapeOf_dy, foldr_shearPull]
  refine ⟨hu, hv', shapeSAF_eq_zero G _ dx _ hx hmu h hk (by rwa [edge_shapeOf_dx]) (Or.inl rfl),
    shapeSAF_eq_zero G _ dy _ hx hmu h hk (by rwa [edge_shapeOf_dy]) (Or.inr (Or.inr (Or.inl rfl)))⟩

end Glued

/-! ### Statement on flat structures -/

theorem flatSAFZero_of_eigen {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q]
    [DecidableEq A] [DecidableEq B] {G : Gluing A B Q} {S : Surface} {R : Realization G S}
    {σ : Gluing.Shape A B} {L : Mat2} {F : FlatStructure S} (hσ : Gluing.Shape.Valid G σ)
    (hL : 0 < L.det) (hF : R.IsFlatOf σ L F) (w : List (A ⊕ B)) {x : ℝ} (hx : IsBiPerron x)
    (hmu : mu x = x) (h : traceField x = ℚ⟮x⟯) {k : ℕ} (hk : 1 ≤ k) {c c' : ℝ}
    (hu : toR (pennerQ G.inter w) *ᵥ edge σ (dx ∘ₗ actL L) = c • edge σ (dx ∘ₗ actL L))
    (hc : c = x ^ k ∨ c = -x ^ k ∨ c = (x ^ k)⁻¹ ∨ c = -(x ^ k)⁻¹)
    (hv : toR (pennerQ G.inter w) *ᵥ edge σ (dy ∘ₗ actL L) = c' • edge σ (dy ∘ₗ actL L))
    (hc' : c' = x ^ k ∨ c' = -x ^ k ∨ c' = (x ^ k)⁻¹ ∨ c' = -(x ^ k)⁻¹) : FlatSAFZero F :=
  ⟨A, B, Q, inferInstance, inferInstance, inferInstance, G, R, σ, L, hσ, hL, hF,
    shapeSAF_eq_zero G σ _ w hx hmu h hk hu hc, shapeSAF_eq_zero G σ _ w hx hmu h hk hv hc'⟩

end Fried.Fields
