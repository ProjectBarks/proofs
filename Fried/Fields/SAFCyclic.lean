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

public import Fried.Fields.SAFFlat
public import Fried.Fields.Main
public import Fried.Anosov.Eigen

/-! Remark 6.2 on the glued surface of a cyclic datum: the invariant flat structure built from
the two eigenvectors of Lemma 2.2 has vanishing Sah–Arnoux–Fathi invariant. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Fields

open Polynomial IntermediateField Finset Matrix

lemma expand_reverse {V : Type} (l : List (V × ℕ)) :
    Anosov.expand l.reverse = (Anosov.expand l).reverse := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [Anosov.expand] at ih ⊢
    simp [ih]

variable {x : ℝ} (D : CyclicDatum x)

lemma cΩ_eq : Anosov.cΩ D = D.inter := rfl

/-- The expanding edge cocycle of a cyclic datum. -/
noncomputable def cycU (hx : 1 < x) : D.VA ⊕ D.VB → ℝ := (Anosov.solL D hx).vec

/-- The weight vector of Lemma 2.2. -/
noncomputable def cycV (hx : 1 < x) : D.VA ⊕ D.VB → ℝ := (Anosov.solW D hx).vec

/-- The word of Lemma 2.2. -/
noncomputable def cycWord : List (D.VA ⊕ D.VB) := Anosov.word D

lemma cycU_pos (hx : 1 < x) (t) : 0 < cycU D hx t := (Anosov.solL D hx).vec_pos t
lemma cycV_pos (hx : 1 < x) (t) : 0 < cycV D hx t := (Anosov.solW D hx).vec_pos t

lemma cycV_eigen (hx : 1 < x) : toR (pennerQ D.inter (cycWord D)) *ᵥ cycV D hx = x ^ D.m • cycV D hx := by
  rw [toR_pennerQ, ← cΩ_eq]
  change (Anosov.pennerR (Anosov.cA D) (Anosov.expand (Anosov.pre D D.m))) *ᵥ _ = _
  rw [Anosov.pennerR_expand _ (Anosov.cA_diag D)]
  exact (Anosov.solW D hx).full

lemma cycU_eigen (hx : 1 < x) :
    toR (pennerQ D.inter (cycWord D).reverse) *ᵥ cycU D hx = x ^ D.m • cycU D hx := by
  rw [toR_pennerQ, ← cΩ_eq, cycWord, Anosov.word, ← expand_reverse]
  exact Anosov.word_dual D hx

/-- The shape of the invariant flat structure of a cyclic datum. -/
noncomputable def cycShape (hx : 1 < x) : Gluing.Shape D.VA D.VB :=
  pennerShape (cycU D hx) (cycV D hx)

/-- On every gluing with the crossings of a cyclic datum, the invariant shape is valid, its
two edge cocycles are multiplied by `x^m` and `x^(-m)` under pullback by the shears of the
word, and both foliations have vanishing Sah–Arnoux–Fathi invariant. -/
theorem cycShape_spec (hx : IsBiPerron x) (hmu : mu x = x) (h : traceField x = ℚ⟮x⟯)
    {Q : Type} [Fintype Q] (G : Gluing D.VA D.VB Q) (hG : G.inter = D.inter) :
    Gluing.Shape.Valid G (cycShape D hx.1) ∧
    (cycWord D).foldr (shearPull G) (edge (cycShape D hx.1) dx) =
      x ^ D.m • edge (cycShape D hx.1) dx ∧
    (cycWord D).foldr (shearPull G) (edge (cycShape D hx.1) dy) =
      (x ^ D.m)⁻¹ • edge (cycShape D hx.1) dy ∧
    shapeSAF G (cycShape D hx.1) dx = 0 ∧ shapeSAF G (cycShape D hx.1) dy = 0 := by
  refine ⟨pennerShape_valid G (cycU_pos D hx.1) (cycV_pos D hx.1), ?_⟩
  refine pennerShape_saf_zero G _ hx hmu h (k := D.m) (by have := D.three_le; omega) ?_ ?_
  · rw [hG]; exact cycU_eigen D hx.1
  · rw [hG]; exact cycV_eigen D hx.1

lemma gluing_inter_eq (G : Gluing D.VA D.VB D.Cross) (hr : ∀ q, G.row q = q.1.1)
    (hc : ∀ q, G.col q = q.1.2) : G.inter = D.inter := by
  ext a b
  classical
  simp only [Gluing.inter, CyclicDatum.inter, hr, hc]
  split_ifs with h
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun q q' => ?_⟩, ⟨⟨⟨(a, b), h⟩, rfl, rfl⟩⟩⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (q.2.1.trans q'.2.1.symm) (q.2.2.trans q'.2.2.symm)))
  · have : IsEmpty {q : D.Cross // q.1.1 = a ∧ q.1.2 = b} :=
      ⟨fun ⟨⟨⟨a', b'⟩, h'⟩, e1, e2⟩ => by simp only at e1 e2; subst e1 e2; exact h h'⟩
    exact Nat.card_of_isEmpty

lemma edge_actL_one {A B : Type} (σ : Gluing.Shape A B) (π : Plane →ₗ[ℝ] ℝ) :
    edge σ (π ∘ₗ actL 1) = edge σ π := by
  have : ∀ p, act 1 p = p := fun p => by ext <;> simp [act]
  ext (a | b) <;> simp [edge, this]

/-- The same, for the flat structure carried by the surface of a cyclic model. -/
theorem cycModel_saf_zero (hx : IsBiPerron x) (hmu : mu x = x) (h : traceField x = ℚ⟮x⟯)
    (M : CyclicModel D) {F : FlatStructure M.S} (hF : M.R.IsFlatOf (cycShape D hx.1) 1 F) :
    FlatSAFZero F := by
  obtain ⟨h1, -, -, h2, h3⟩ := cycShape_spec D hx hmu h M.G (gluing_inter_eq D M.G M.row_eq M.col_eq)
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, M.G, M.R, _, 1, h1, by simp, hF, ?_, ?_⟩
  · rwa [shapeSAF_eq, edge_actL_one, ← shapeSAF_eq]
  · rwa [shapeSAF_eq, edge_actL_one, ← shapeSAF_eq]

/-- The two edge cocycles of the invariant flat structure, in either orientation. -/
def IsCycCocycle (hx : 1 < x) (e : D.VA ⊕ D.VB → ℝ) : Prop :=
  ∃ (r : ℝ) (u : D.VA ⊕ D.VB → ℝ), (u = cycU D hx ∨ u = cycV D hx ∨ u = flip (cycU D hx) ∨
    u = flip (cycV D hx)) ∧ e = r • u

lemma IsCycCocycle.eigen {hx : 1 < x} {e : D.VA ⊕ D.VB → ℝ} (h : IsCycCocycle D hx e) :
    ∃ (w : List (D.VA ⊕ D.VB)) (c : ℝ), toR (pennerQ D.inter w) *ᵥ e = c • e ∧
      (c = x ^ D.m ∨ c = -x ^ D.m ∨ c = (x ^ D.m)⁻¹ ∨ c = -(x ^ D.m)⁻¹) := by
  have h0 : x ^ D.m ≠ 0 := pow_ne_zero _ (by linarith)
  obtain ⟨r, u, hu, rfl⟩ := h
  suffices ∃ (w : List (D.VA ⊕ D.VB)) (c : ℝ), toR (pennerQ D.inter w) *ᵥ u = c • u ∧
      (c = x ^ D.m ∨ c = -x ^ D.m ∨ c = (x ^ D.m)⁻¹ ∨ c = -(x ^ D.m)⁻¹) by
    obtain ⟨w, c, h1, h2⟩ := this
    exact ⟨w, c, by rw [mulVec_smul, h1, smul_comm], h2⟩
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨_, _, cycU_eigen D hx, Or.inl rfl⟩
  · exact ⟨_, _, cycV_eigen D hx, Or.inl rfl⟩
  · exact ⟨_, _, flip_eigen _ _ h0 (cycU_eigen D hx), Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨_, _, flip_eigen _ _ h0 (cycV_eigen D hx), Or.inr (Or.inr (Or.inl rfl))⟩

lemma shapeSAF_cyc (hx : IsBiPerron x) (hmu : mu x = x) (h : traceField x = ℚ⟮x⟯)
    {Q : Type} [Fintype Q] (G : Gluing D.VA D.VB Q) (hG : G.inter = D.inter)
    {σ : Gluing.Shape D.VA D.VB} {π : Plane →ₗ[ℝ] ℝ} (he : IsCycCocycle D hx.1 (edge σ π)) :
    shapeSAF G σ π = 0 := by
  obtain ⟨w, c, h1, h2⟩ := he.eigen
  exact shapeSAF_eq_zero G σ π w hx hmu h (by have := D.three_le; omega) (hG ▸ h1) h2

/-- Any flat structure on a gluing of the cyclic datum whose two coordinate cocycles are
multiples of the eigenvectors of Lemma 2.2, in either orientation, has vanishing invariant. -/
theorem flatSAFZero_cyc (hx : IsBiPerron x) (hmu : mu x = x) (h : traceField x = ℚ⟮x⟯)
    {Q : Type} [Fintype Q] {G : Gluing D.VA D.VB Q} (hG : G.inter = D.inter) {S : Surface}
    {R : Realization G S} {σ : Gluing.Shape D.VA D.VB} {L : Mat2} {F : FlatStructure S}
    (hσ : Gluing.Shape.Valid G σ) (hL : 0 < L.det) (hF : R.IsFlatOf σ L F)
    (h1 : IsCycCocycle D hx.1 (edge σ (dx ∘ₗ actL L)))
    (h2 : IsCycCocycle D hx.1 (edge σ (dy ∘ₗ actL L))) : FlatSAFZero F :=
  ⟨_, _, _, inferInstance, inferInstance, inferInstance, G, R, σ, L, hσ, hL, hF,
    shapeSAF_cyc D hx hmu h G hG h1, shapeSAF_cyc D hx hmu h G hG h2⟩

/-- The shape with sides `ex b = (w b, l b)` and `ey a = (-w a, l a)`, where `w` is the weight
vector and `l` the dual vector of Lemma 2.2. -/
noncomputable def cutShape (hx : 1 < x) : Gluing.Shape D.VA D.VB :=
  ⟨fun b => (cycV D hx (.inr b), cycU D hx (.inr b)),
    fun a => (-cycV D hx (.inl a), cycU D hx (.inl a))⟩

lemma cutShape_valid (hx : 1 < x) {Q : Type} (G : Gluing D.VA D.VB Q) :
    Gluing.Shape.Valid G (cutShape D hx) := fun q => by
  have := cycV_pos D hx (.inr (G.col q)); have := cycV_pos D hx (.inl (G.row q))
  have := cycU_pos D hx (.inr (G.col q)); have := cycU_pos D hx (.inl (G.row q))
  simp only [cutShape]; nlinarith

/-- The flat structure of `cutShape` has vanishing Sah–Arnoux–Fathi invariant. -/
theorem cutShape_saf_zero (hx : IsBiPerron x) (hmu : mu x = x) (h : traceField x = ℚ⟮x⟯)
    {Q : Type} [Fintype Q] {G : Gluing D.VA D.VB Q} (hG : G.inter = D.inter) {S : Surface}
    {R : Realization G S} {F : FlatStructure S} (hF : R.IsFlatOf (cutShape D hx.1) 1 F) :
    FlatSAFZero F := by
  refine flatSAFZero_cyc D hx hmu h hG (cutShape_valid D hx.1 G) (by simp) hF ?_ ?_
  · rw [edge_actL_one]
    exact ⟨-1, _, Or.inr (Or.inr (Or.inr rfl)), by ext (a | b) <;> simp [edge, cutShape, flip, side, dx]⟩
  · rw [edge_actL_one]
    exact ⟨1, _, Or.inl rfl, by ext (a | b) <;> simp [edge, cutShape, dy]⟩

/-- **Remark 6.2**, up to the construction of the homeomorphism: for every real number field
`K` of degree at least `3` there are `x` with `ℚ(x) = ℚ(x + 1/x) = K` and a cyclic datum for
`x` whose invariant flat structure, on any surface realizing it, has vanishing
Sah–Arnoux–Fathi invariant. -/
theorem remark_6_2_model (hFwd : Contract.Forward) (hSurf : Contract.CyclicSurface)
    (hCell : Contract.CellFlat) (K : IntermediateField ℚ ℝ) (hK : FiniteDimensional ℚ K)
    (h3 : 3 ≤ Module.finrank ℚ K) :
    ∃ x : ℝ, ∃ hx : IsBiPerron x, OffCircle x ∧ mu x = x ∧ ℚ⟮x⟯ = K ∧ traceField x = K ∧
      ∃ (D : CyclicDatum x) (M : CyclicModel D) (F : FlatStructure M.S),
        F.IsTranslation ∧ M.R.IsFlatOf (cycShape D hx.1) 1 F ∧ FlatSAFZero F := by
  obtain ⟨x, hx, hoff, hmu, hK1, hK2⟩ := fieldsSAF K hK h3
  obtain ⟨D⟩ : Nonempty (CyclicDatum x) := hmu ▸ hFwd x hx hoff
  obtain ⟨M⟩ := hSurf x D
  obtain ⟨F, hT, hF, -⟩ := hCell _ _ _ M.G M.S M.R (cycShape D hx.1) 1 1
    (pennerShape_valid _ (cycU_pos D hx.1) (cycV_pos D hx.1)) (by simp) (by simp)
  exact ⟨x, hx, hoff, hmu, hK1, hK2, D, M, F, hT, hF, cycModel_saf_zero D hx hmu (hK2.trans hK1.symm) M hF⟩

end Fried.Fields
