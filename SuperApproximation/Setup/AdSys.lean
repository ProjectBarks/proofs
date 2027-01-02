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

public import SuperApproximation.Algebraic.Frame
public import SuperApproximation.Algebraic.LieQ

/-!
# The adjoint representation of a group with connected semisimple closure

An `AdSys Γ` identifies `lieQ Γ` with a `LieModel` and records that conjugation by elements
of `Γ` acts by automorphisms of the model.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open ProductTheory (ev MVan cf evS expS evS_expS_eq_zero evS_gen)

namespace ModelSetup

noncomputable section

variable {d : ℕ}

/-! ### Connectedness and the determinant -/

theorem zirr_of_connPerfect {Γ : Subgroup (GL (Fin d) ℚ)} (h : ConnPerfect Γ) :
    ZariskiIrreducible (zclG (bar Γ) : Set (GB d)) :=
  zirr_of_idComp _ (zclosed_zclG _) h.1

theorem connPerfect_of_zclG {Γ Δ : Subgroup (GL (Fin d) ℚ)} (e : zclG (bar Δ) = zclG (bar Γ))
    (h : ConnPerfect Γ) : ConnPerfect Δ := by
  unfold ConnPerfect at *; rwa [zariskiGroup_eq, e]

/-- Elements of a group with perfect closure have determinant `1`. -/
theorem det_eq_one_bar {Γ : Subgroup (GB d)} (hc : IsPerfect (zclG Γ : Set (GB d))) {g : GB d}
    (hg : g ∈ Γ) : (g : MB d).det = 1 := by
  let K : Subgroup (GB d) := (Matrix.GeneralLinearGroup.det (n := Fin d) (R := Qbar)).ker
  have hK : ∀ x : GB d, x ∈ K ↔ (x : MB d).det = 1 := fun x => by
    rw [MonoidHom.mem_ker, Units.ext_iff]; rfl
  have hcl : ZClosed (K : Set (GB d)) := by
    have : (K : Set (GB d)) = {x | evalAt x ((genM d).det - 1) = 0} := by
      ext x
      rw [SetLike.mem_coe, hK, Set.mem_setOf_eq, evalAt_eq, map_sub, evM_det, map_one,
        sub_eq_zero]
    rw [this]; exact zclosed_zero _
  have hle : der Γ ≤ K := der_le hcl fun a _ b _ => by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
      mul_comm]
  exact (hK g).1 (hle (der_zclG_le Γ ((isPerfect_iff_der (zclosed_zclG Γ)).1 hc (le_zclG Γ hg))))

theorem det_eq_one {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ) {g : GL (Fin d) ℚ}
    (hg : g ∈ Γ) : (g : QMat d).det = 1 := by
  apply (algebraMap ℚ Qbar).injective
  rw [RingHom.map_det, map_one]
  exact det_eq_one_bar (Γ := bar Γ) hc.2 ⟨g, hg, rfl⟩

/-! ### Operators commuting with brackets commute with conjugation -/

/-- The bracket as a bilinear map. -/
def brB (K : Type) [Field K] (d : ℕ) :
    Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K :=
  LinearMap.mul K _ - (LinearMap.mul K _).flip

theorem brB_apply {K : Type} [Field K] (x y : Matrix (Fin d) (Fin d) K) :
    brB K d x y = x * y - y * x := rfl

section Comm
variable {H : Subgroup (GB d)} (C : MB d →ₗ[Qbar] MB d)

/-- The elements of `H` whose conjugation action on `lieG H` commutes with `C`. -/
def commC (H : Subgroup (GB d)) (hC : ∀ w ∈ lieG H, C w ∈ lieG H) : Subgroup (GB d) where
  carrier := {g | g ∈ H ∧ ∀ w ∈ lieG H, Ad g (C w) = C (Ad g w)}
  one_mem' := ⟨H.one_mem, fun w _ => by rw [Ad_one, Ad_one]⟩
  mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, fun w hw => by
    rw [Ad_mul, Ad_mul, hb' w hw, ha' _ (Ad_mem_self hb hw)]⟩
  inv_mem' := fun {a} ⟨ha, ha'⟩ => ⟨inv_mem ha, fun w hw => by
    have := ha' _ (Ad_mem_self (inv_mem ha) hw)
    rw [Ad_Ad_inv] at this
    rw [← this, Ad_inv_Ad]⟩

/-- Equations cutting out `commC`. -/
def commEqs (H : Subgroup (GB d)) : Set (Poly d) :=
  {P | ∃ w ∈ lieG H, ∃ l : MB d →ₗ[Qbar] Qbar, P = adP (C w) l - adP w (l ∘ₗ C)}

theorem ev_commEq (w : MB d) (l : MB d →ₗ[Qbar] Qbar) (g : GB d) :
    evalAt g (adP (C w) l - adP w (l ∘ₗ C)) = (g : MB d).det * l (Ad g (C w) - C (Ad g w)) := by
  rw [evalAt_eq]
  change ev (g : MB d) _ = _
  rw [map_sub, ev_adP _ _ (val_mul_inv g), ev_adP _ _ (val_mul_inv g), ← mul_sub,
    LinearMap.comp_apply, map_sub C, ← map_sub]
  congr 2; unfold Ad; abel

theorem mem_commC_of_eqs {hC : ∀ w ∈ lieG H, C w ∈ lieG H} {g : GB d} (hg : g ∈ H)
    (h : ∀ P ∈ commEqs C H, evalAt g P = 0) : g ∈ commC C H hC :=
  ⟨hg, fun w hw => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff Qbar _).1 fun l =>
    (mul_eq_zero.1 ((ev_commEq C w l g).symm.trans (h _ ⟨w, hw, l, rfl⟩))).resolve_left
      (det_ne_zero g))⟩

theorem cf_adS_comm {y w : MB d} {W : Submodule Qbar (MB d)} (hw : w ∈ W)
    (hy : ∀ v ∈ W, y * v - v * y ∈ W)
    (hC : ∀ v ∈ W, C (y * v - v * y) = y * C v - C v * y) (m : ℕ) :
    cf m (adS y (C w)) = C (cf m (adS y w)) := by
  induction m with
  | zero => rw [cf_zero_adS, cf_zero_adS]
  | succ m ih =>
    have hm : cf m (adS y w) ∈ W := by
      cases m with
      | zero => rwa [cf_zero_adS]
      | succ m => exact cf_adS_mem le_rfl hw hy m
    refine smul_right_injective _ (Nat.cast_add_one_ne_zero (R := Qbar) m) ?_
    change ((m : Qbar) + 1) • _ = ((m : Qbar) + 1) • _
    rw [cf_adS_succ, ← map_smul, cf_adS_succ, ih, hC _ hm]

theorem zclosed_commC (hH : ZClosed (H : Set (GB d))) {hC : ∀ w ∈ lieG H, C w ∈ lieG H} :
    ZClosed (commC C H hC : Set (GB d)) := by
  have : (commC C H hC : Set (GB d)) = (H : Set (GB d)) ∩ zeros (commEqs C H) := by
    ext g
    refine ⟨fun hg => ⟨hg.1, ?_⟩, fun hg => mem_commC_of_eqs C (hC := hC) hg.1 hg.2⟩
    rintro _ ⟨w, hw, l, rfl⟩
    rw [ev_commEq, hg.2 w hw, sub_self, map_zero, mul_zero]
  rw [this]; exact hH.inter (zclosed_zeros _)

theorem evS_commEq {y w : MB d} (hw : w ∈ lieG H)
    (hC : ∀ v ∈ lieG H, C (y * v - v * y) = y * C v - C v * y) (hy : y ∈ lieG H)
    (l : MB d →ₗ[Qbar] Qbar) : evS (expS 1 y) (adP (C w) l - adP w (l ∘ₗ C)) = 0 := by
  have : evS (adS y (C w)) (ProductTheory.linP l - MvPolynomial.C (l (C w))) =
      evS (adS y w) (ProductTheory.linP (l ∘ₗ C) - MvPolynomial.C ((l ∘ₗ C) w)) := by
    ext m
    rw [coeff_adS, coeff_adS, cf_adS_comm C hw (fun v hv => br_mem hy hv) hC,
      LinearMap.comp_apply, cf_cS, cf_cS, map_sub C]
    split_ifs <;> simp
  rw [map_sub, evS_adP, evS_adP, this, sub_self]

/-- An operator on the Lie algebra of a connected group commuting with brackets commutes
with conjugation. -/
theorem Ad_comm (hH : ZClosed (H : Set (GB d))) (hi : ZariskiIrreducible (H : Set (GB d)))
    (hC : ∀ w ∈ lieG H, C w ∈ lieG H)
    (hbr : ∀ y ∈ lieG H, ∀ v ∈ lieG H, C (y * v - v * y) = y * C v - C v * y)
    {g : GB d} (hg : g ∈ H) {w : MB d} (hw : w ∈ lieG H) : Ad g (C w) = C (Ad g w) := by
  have : H ≤ commC C H hC := le_of_lieG_le (zclosed_commC C hH) hi (fun _ h => h.1) fun y hy =>
    mem_lieG_of_cut hH (commEqs C H) (fun g hg => mem_commC_of_eqs C hg) hy (by
      rintro _ ⟨w, hw, l, rfl⟩
      exact evS_commEq C hw (hbr y hy) hy l)
  exact (this hg).2 w hw

end Comm

/-- The rational form of `Ad_comm`. -/
theorem AdQ_comm {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ)
    (C : QMat d →ₗ[ℚ] QMat d) (hC : ∀ w ∈ lieQ Γ, C w ∈ lieQ Γ)
    (hbr : ∀ y ∈ lieQ Γ, ∀ v ∈ lieQ Γ, C (y * v - v * y) = y * C v - C v * y)
    {g : GL (Fin d) ℚ} (hg : g ∈ Γ) {w : QMat d} (hw : w ∈ lieQ Γ) :
    AdQ g (C w) = C (AdQ g w) := by
  have hmem : ∀ w ∈ lieG (zclG (bar Γ)), extL C w ∈ lieG (zclG (bar Γ)) := fun w hw => by
    rw [lieG_zclG_bar] at hw ⊢
    refine (extB_le (T := (extB (lieQ Γ)).comap (extL C)) fun x hx => ?_) hw
    rw [Submodule.mem_comap, extL_mb]; exact mb_mem_extB (hC x hx)
  have hbr' : ∀ y ∈ lieG (zclG (bar Γ)), ∀ v ∈ lieG (zclG (bar Γ)),
      extL C (y * v - v * y) = y * extL C v - extL C v * y := fun y hy v hv => by
    rw [lieG_zclG_bar] at hy hv
    let B := (brB Qbar d).compr₂ (extL C) - (brB Qbar d).compl₂ (extL C)
    have h1 : ∀ a ∈ lieQ Γ, ∀ v ∈ extB (lieQ Γ), B (mb d a) v = 0 := fun a ha v hv =>
      (extB_le (T := LinearMap.ker (B (mb d a))) fun b hb => by
        change extL C (_ * _ - _ * _) - (_ * extL C _ - extL C _ * _) = 0
        rw [← map_mul, ← map_mul, ← map_sub, extL_mb, extL_mb, hbr a ha b hb, map_sub, map_mul,
          map_mul, sub_self]) hv
    exact sub_eq_zero.1 ((extB_le (T := LinearMap.ker (B.flip v)) fun a ha => h1 a ha v hv) hy)
  have := Ad_comm (extL C) (zclosed_zclG _) (zirr_of_connPerfect hc) hmem hbr'
    (le_zclG _ ⟨g, hg, rfl⟩) (w := mb d w) (by rw [lieG_zclG_bar]; exact mb_mem_extB hw)
  apply mb_inj
  rw [extL_mb] at this
  rwa [← extL_mb, mb_AdQ, mb_AdQ]

/-! ### The span of the differences `τ g - 1` -/

section Span
variable {G : Type*} [Group G] {D : ℕ} (τ : G →* QMat D)

/-- The span of the matrices `τ g - 1`. -/
def subSpan : Submodule ℚ (QMat D) := Submodule.span ℚ (Set.range fun g => τ g - 1)

variable {τ}

theorem mem_subSpan (g : G) : τ g - 1 ∈ subSpan τ := Submodule.subset_span ⟨g, rfl⟩

theorem mul_mem_subSpan (g : G) {y : QMat D} (hy : y ∈ subSpan τ) : τ g * y ∈ subSpan τ :=
  (Submodule.span_le (p := (subSpan τ).comap (LinearMap.mulLeft ℚ (τ g)))).2 (by
    rintro _ ⟨h, rfl⟩
    change τ g * (τ h - 1) ∈ subSpan τ
    rw [mul_sub, mul_one, ← map_mul]
    simpa using sub_mem (mem_subSpan (τ := τ) (g * h)) (mem_subSpan g)) hy

theorem mem_subSpan_mul (g : G) {y : QMat D} (hy : y ∈ subSpan τ) : y * τ g ∈ subSpan τ :=
  (Submodule.span_le (p := (subSpan τ).comap (LinearMap.mulRight ℚ (τ g)))).2 (by
    rintro _ ⟨h, rfl⟩
    change (τ h - 1) * τ g ∈ subSpan τ
    rw [sub_mul, one_mul, ← map_mul]
    simpa using sub_mem (mem_subSpan (τ := τ) (h * g)) (mem_subSpan g)) hy

theorem subSpan_mul {x y : QMat D} (hx : x ∈ subSpan τ) (hy : y ∈ subSpan τ) :
    x * y ∈ subSpan τ :=
  (Submodule.span_le (p := (subSpan τ).comap (LinearMap.mulRight ℚ y))).2 (by
    rintro _ ⟨h, rfl⟩
    change (τ h - 1) * y ∈ subSpan τ
    rw [sub_mul, one_mul]
    exact sub_mem (mul_mem_subSpan h hy) hy) hx

theorem list_prod_mem_subSpan {l : List (QMat D)} (hl : l ≠ []) (h : ∀ x ∈ l, x ∈ subSpan τ) :
    l.prod ∈ subSpan τ := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x l ih =>
    rw [List.prod_cons]
    by_cases h0 : l = []
    · rw [h0, List.prod_nil, mul_one]; exact h x (by simp)
    · exact subSpan_mul (h x (by simp)) (ih h0 fun y hy => h y (by simp [hy]))

theorem mem_subSpan_of_E {𝔤 : LieModel} {τ : G →* QMat 𝔤.D}
    (h : ∀ x, 𝔤.ad x ∈ subSpan τ) {y : QMat 𝔤.D} (hy : y ∈ 𝔤.E) : y ∈ subSpan τ := by
  obtain ⟨R, hR, hE⟩ := 𝔤.gen_ad
  refine (Submodule.span_le.2 ?_ : Submodule.span ℚ (adWords 𝔤.ad R) ≤ subSpan τ) (hE y hy)
  rintro _ ⟨x, rfl⟩
  refine list_prod_mem_subSpan (fun e => ?_) fun z hz => ?_
  · have := congrArg List.length e
    simp at this; omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    exact h _

theorem mem_span_of_subSpan {y : QMat D} (hy : y ∈ subSpan τ) :
    y ∈ Submodule.span ℚ (Set.range τ) :=
  (Submodule.span_le (p := Submodule.span ℚ (Set.range τ))).2 (by
    rintro _ ⟨g, rfl⟩
    exact sub_mem (Submodule.subset_span ⟨g, rfl⟩)
      (Submodule.subset_span ⟨1, map_one τ⟩)) hy

end Span

/-! ### Coordinates on the Lie algebra -/

/-- The operator `x ↦ g x g⁻¹` in the coordinates `(emb, co)`. -/
def opOf {D : ℕ} (emb : QVec D →ₗ[ℚ] QMat d) (co : QMat d →ₗ[ℚ] QVec D) (g : GL (Fin d) ℚ) :
    QMat D :=
  LinearMap.toMatrix' (co ∘ₗ ProductTheory.conjL (g : QMat d) ((g⁻¹ : GL (Fin d) ℚ) : QMat d) ∘ₗ emb)

theorem opOf_mulVec {D : ℕ} (emb : QVec D →ₗ[ℚ] QMat d) (co : QMat d →ₗ[ℚ] QVec D)
    (g : GL (Fin d) ℚ) (x : QVec D) : opOf emb co g *ᵥ x = co (AdQ g (emb x)) :=
  LinearMap.toMatrix'_mulVec _ _

/-- Coordinates on `lieQ Γ` identifying it with a `LieModel`. -/
structure AdSys (Γ : Subgroup (GL (Fin d) ℚ)) where
  𝔤 : LieModel
  emb : QVec 𝔤.D →ₗ[ℚ] QMat d
  co : QMat d →ₗ[ℚ] QVec 𝔤.D
  co_emb : ∀ x, co (emb x) = x
  emb_mem : ∀ x, emb x ∈ lieQ Γ
  emb_co : ∀ x ∈ lieQ Γ, emb (co x) = x
  emb_ad : ∀ x y, emb (𝔤.ad x *ᵥ y) = emb x * emb y - emb y * emb x
  emb_int : ∀ x, IntV x → IntM (emb x)
  conn : ConnPerfect Γ
  aut : ∀ g ∈ Γ, 𝔤.IsAut (opOf emb co g)
  sint : ∀ q₀ : ℕ, 1 ≤ q₀ → ∀ g ∈ Γ, InGL q₀ g → ∀ i j, opOf emb co g i j ∈ Expansion.sint q₀

namespace AdSys
variable {Γ : Subgroup (GL (Fin d) ℚ)} (S : AdSys Γ)

/-- The adjoint action of `g` in coordinates. -/
def op (g : GL (Fin d) ℚ) : QMat S.𝔤.D := opOf S.emb S.co g

theorem emb_op {g : GL (Fin d) ℚ} (hg : g ∈ Γ) (x : QVec S.𝔤.D) :
    S.emb (S.op g *ᵥ x) = AdQ g (S.emb x) := by
  rw [op, opOf_mulVec, S.emb_co _ (AdQ_mem hg (S.emb_mem x))]

theorem emb_inj : Function.Injective S.emb := Function.LeftInverse.injective S.co_emb

theorem op_one : S.op 1 = 1 := mat_ext_mulVec fun x => S.emb_inj (by
  rw [S.emb_op Γ.one_mem, AdQ_one, one_mulVec])

theorem op_mul {g h : GL (Fin d) ℚ} (hg : g ∈ Γ) (hh : h ∈ Γ) :
    S.op (g * h) = S.op g * S.op h := mat_ext_mulVec fun x => S.emb_inj (by
  rw [← mulVec_mulVec, S.emb_op (mul_mem hg hh), S.emb_op hg, S.emb_op hh, AdQ_mul])

variable {Δ : Subgroup (GL (Fin d) ℚ)} (hle : Δ ≤ Γ)

/-- The adjoint representation of a subgroup. -/
def hom : Δ →* QMat S.𝔤.D where
  toFun g := S.op g
  map_one' := S.op_one
  map_mul' g h := S.op_mul (hle g.2) (hle h.2)

/-- The adjoint representation of a subgroup. -/
def rep : Δ →* GL (Fin S.𝔤.D) ℚ := (S.hom hle).toHomUnits

theorem glMat_rep (g : Δ) : glMat (S.rep hle g) = S.op g := rfl

theorem rep_int {q₀ : ℕ} (hq : 1 ≤ q₀) (hΔ : Δ ≤ Expansion.glS q₀ d) (g : Δ) :
    InGL q₀ (S.rep hle g) := fun i j =>
  ⟨S.sint q₀ hq g (hle g.2) (hΔ g.2) i j, by
    rw [← map_inv]; exact S.sint q₀ hq _ (hle (g⁻¹).2) (hΔ (g⁻¹).2) i j⟩

theorem rep_aut (g : Δ) : S.𝔤.IsAut (glMat (S.rep hle g)) := S.aut g (hle g.2)

/-! ### The polynomial map -/

/-- The `i`-th coordinate form. -/
def form (i : Fin S.𝔤.D) : QMat d →ₗ[ℚ] ℚ := LinearMap.proj i ∘ₗ S.co

/-- The adjoint map as a matrix of polynomials. -/
def pmap : Matrix (Fin S.𝔤.D) (Fin S.𝔤.D) (QPoly d) := Matrix.of fun i j =>
  adP (S.emb (Pi.single j 1)) (S.form i) + C ((1 : QMat S.𝔤.D) i j)

theorem form_single (i j : Fin S.𝔤.D) : S.form i (S.emb (Pi.single j 1)) = (1 : QMat S.𝔤.D) i j := by
  rw [form, LinearMap.comp_apply, S.co_emb, mat_apply_eq 1, one_mulVec]; rfl

theorem ev_pmap {g : GL (Fin d) ℚ} (hg : g ∈ Γ) : S.pmap.map (ev (g : QMat d)) = S.op g := by
  ext i j
  rw [Matrix.map_apply, pmap, of_apply, map_add, ev_adP _ _ (Units.mul_inv g), det_eq_one S.conn hg,
    ProductTheory.ev_C, one_mul, ← S.form_single, ← map_add, sub_add_cancel, mat_apply_eq (S.op g), op,
    opOf_mulVec]
  rfl

theorem coeff_one_evS_adP (y w : QMat d) (l : QMat d →ₗ[ℚ] ℚ) :
    PowerSeries.coeff 1 (evS (adS y w) (ProductTheory.linP l - C (l w))) = l (y * w - w * y) := by
  rw [coeff_adS, cf_one_adS, cf_cS]; simp

include hle in
theorem ad_mem_subSpan (hΔ : lieQ Δ = lieQ Γ) (x : QVec S.𝔤.D) :
    S.𝔤.ad x ∈ subSpan (S.hom hle) := mem_of_dual fun l hl => by
  let y := S.emb x
  have hy : y ∈ lieQ Δ := hΔ ▸ S.emb_mem x
  let F : QPoly d := ∑ ij : Fin S.𝔤.D × Fin S.𝔤.D,
    C (l (Matrix.single ij.1 ij.2 1)) * adP (S.emb (Pi.single ij.2 1)) (S.form ij.1)
  have hF : MVan (mq Δ) F := mvan_mq.2 fun g hg => by
    rw [← hl _ (mem_subSpan (τ := S.hom hle) ⟨g, hg⟩), ProductTheory.lin_eq_sum l]
    simp only [F, map_sum, map_mul, ProductTheory.ev_C, ev_adP _ _ (Units.mul_inv g),
      det_eq_one S.conn (hle hg), one_mul]
    refine sum_congr rfl fun ij _ => ?_
    congr 1
    change _ = S.op g ij.1 ij.2 - (1 : QMat S.𝔤.D) ij.1 ij.2
    rw [map_sub, S.form_single, mat_apply_eq (S.op g), op, opOf_mulVec]; rfl
  have h2 : ∑ ij : Fin S.𝔤.D × Fin S.𝔤.D, PowerSeries.C (l (Matrix.single ij.1 ij.2 1)) *
      evS (adS y (S.emb (Pi.single ij.2 1))) (ProductTheory.linP (S.form ij.1) -
        C (S.form ij.1 (S.emb (Pi.single ij.2 1)))) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (det_expS_ne y)
    rw [← evS_expS_eq_zero (mgrpQ Δ) (mgrpQ Δ).one hy hF, mul_sum]
    simp only [F, map_sum, map_mul, ProductTheory.evS_C, evS_adP, mul_left_comm]
  rw [ProductTheory.lin_eq_sum l, ← map_zero (PowerSeries.coeff (R := ℚ) 1), ← h2, map_sum]
  refine sum_congr rfl fun ij _ => ?_
  rw [PowerSeries.coeff_C_mul, coeff_one_evS_adP, mat_apply_eq (S.𝔤.ad x)]
  congr 1
  rw [show y * S.emb (Pi.single ij.2 1) - S.emb (Pi.single ij.2 1) * y = _ from
    (S.emb_ad x _).symm, form, LinearMap.comp_apply, S.co_emb]; rfl

theorem span_sub (hΔ : lieQ Δ = lieQ Γ) : ∀ y ∈ S.𝔤.E,
    y ∈ Submodule.span ℚ (Set.range fun g => glMat (S.rep hle g) - 1) :=
  fun _ hy => mem_subSpan_of_E (S.ad_mem_subSpan hle hΔ) hy

theorem span (hΔ : lieQ Δ = lieQ Γ) : ∀ y ∈ S.𝔤.E,
    y ∈ Submodule.span ℚ (Set.range fun g => glMat (S.rep hle g)) :=
  fun _ hy => mem_span_of_subSpan (S.ad_mem_subSpan hle hΔ |> mem_subSpan_of_E |> fun h => h hy)

theorem ev_pmapB (g : Δ) :
    PMap.ev (S.pmap.map upP : PMap d S.𝔤.D) (toBar (g : GL (Fin d) ℚ) : MB d) =
      (toBar (S.rep hle g) : MB S.𝔤.D) := by
  ext i j
  change ev (mb d ((g : GL (Fin d) ℚ) : QMat d)) (upP (S.pmap i j)) = algebraMap ℚ Qbar (S.op g i j)
  rw [ev_upP, ← S.ev_pmap (hle g.2)]; rfl

theorem rep_conn (hc : ConnPerfect Δ) : ConnPerfect (S.rep hle).range := by
  refine connPerfect_image (Γ := bar Δ) (Δ := bar (S.rep hle).range) (S.pmap.map upP) ?_ ?_ ?_
    hc.1 hc.2
  · simpa using S.ev_pmapB hle 1
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
    have := S.ev_pmapB hle (⟨g, hg⟩ * ⟨g', hg'⟩)
    rw [map_mul, map_mul] at this
    rw [← map_mul, S.ev_pmapB hle ⟨g, hg⟩, S.ev_pmapB hle ⟨g', hg'⟩]; exact this
  · intro y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, g.2, rfl⟩, S.ev_pmapB hle g⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, e⟩
      exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, Units.ext ((S.ev_pmapB hle ⟨g, hg⟩).symm.trans e)⟩

end AdSys

/-! ### Construction -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The inclusion of `lieQ Γ`, flattened. -/
def ambQ (Γ : Subgroup (GL (Fin d) ℚ)) : lieQA Γ →ₗ[ℚ] (Fin d × Fin d → ℚ) :=
  (flatV d).toLinearMap ∘ₗ (lieQ Γ).subtype

theorem ambQ_inj (Γ : Subgroup (GL (Fin d) ℚ)) : Function.Injective (ambQ Γ) :=
  (flatV d).injective.comp Subtype.val_injective

theorem mul_zq {x y : QMat d} (hx : ∀ i j, x i j ∈ zq) (hy : ∀ i j, y i j ∈ zq) (i j : Fin d) :
    (x * y) i j ∈ zq :=
  show ∑ k, x i k * y k j ∈ zq from zq.sum_mem fun k _ => zq.mul_mem (hx i k) (hy k j)

theorem ambQ_br {Γ : Subgroup (GL (Fin d) ℚ)} (x y : lieQA Γ)
    (hx : ∀ j, (ambQ Γ x j).den = 1) (hy : ∀ j, (ambQ Γ y j).den = 1) (j : Fin d × Fin d) :
    (ambQ Γ ⁅x, y⁆ j).den = 1 :=
  zq.sub_mem (mul_zq (x := x) (y := y) (fun a b => hx (a, b)) (fun a b => hy (a, b)) j.1 j.2)
    (mul_zq (x := y) (y := x) (fun a b => hy (a, b)) (fun a b => hx (a, b)) j.1 j.2)

/-- Conjugation on `lieQA Γ`. -/
def adOp {Γ : Subgroup (GL (Fin d) ℚ)} {g : GL (Fin d) ℚ} (hg : g ∈ Γ) :
    Module.End ℚ (lieQA Γ) :=
  (ProductTheory.conjL (g : QMat d) ((g⁻¹ : GL (Fin d) ℚ) : QMat d)).restrict (p := lieQ Γ)
    (q := lieQ Γ) fun _ hx => AdQ_mem hg hx

theorem nonempty_adSys {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ)
    (hr : LieAlgebra.HasTrivialRadical ℚ (lieQA Γ)) (hne : lieQ Γ ≠ ⊥) : Nonempty (AdSys Γ) := by
  have : Nontrivial (lieQA Γ) := (Submodule.nontrivial_iff_ne_bot (p := lieQ Γ)).2 hne
  let F := lframe (ambQ_inj Γ) ambQ_br
  obtain ⟨π, hπ⟩ := (lieQ Γ).subtype.exists_leftInverse_of_injective (lieQ Γ).ker_subtype
  let π' : QMat d →ₗ[ℚ] lieQA Γ := π
  have hπ' : ∀ x : lieQA Γ, π' x = x := LinearMap.congr_fun hπ
  let emb : QVec F.𝔤.D →ₗ[ℚ] QMat d := (lieQ Γ).subtype ∘ₗ F.e.toLinearMap
  let co : QMat d →ₗ[ℚ] QVec F.𝔤.D := F.e.symm.toLinearMap ∘ₗ π'
  have hemb : ∀ x, emb x = F.e x := fun _ => rfl
  have hco : ∀ x : lieQA Γ, co x = F.e.symm x := fun x => congrArg F.e.symm (hπ' x)
  have hop : ∀ g (hg : g ∈ Γ), opOf emb co g = F.mat (adOp hg) := fun g hg =>
    eq_matE F.e fun x => by
      rw [opOf_mulVec, show AdQ g (emb x) = adOp hg (F.e x) from rfl, hco,
        LinearEquiv.apply_symm_apply]
  have hcomm : ∀ g (hg : g ∈ Γ) c, IsCtr c → adOp hg * c = c * adOp hg := fun g hg c hc' =>
    LinearMap.ext fun x => Subtype.ext (by
      let C : QMat d →ₗ[ℚ] QMat d := (lieQ Γ).subtype ∘ₗ (c ∘ₗ π')
      have hC : ∀ x : lieQA Γ, C x = c x := fun x => congrArg (fun z => ((c z : lieQA Γ) : QMat d)) (hπ' x)
      have := AdQ_comm hc C (fun w _ => (c (π' w)).2) (fun y hy v hv => by
        change C (⁅(⟨y, hy⟩ : lieQA Γ), ⟨v, hv⟩⁆ : lieQA Γ) = _
        rw [hC, hc', hC ⟨v, hv⟩]; rfl) hg x.2
      rw [hC] at this
      exact this.trans (hC (adOp hg x)))
  refine ⟨⟨F.𝔤, emb, co, fun x => by rw [hemb, hco, LinearEquiv.symm_apply_apply],
    fun x => (F.e x).2, fun x hx => ?_, fun x y => by rw [hemb, F.e_ad]; rfl,
    fun x hx i j => F.amb_int hx (i, j), hc, fun g hg => ?_, fun q₀ hq g hg hG => ?_⟩⟩
  · rw [hemb, hco ⟨x, hx⟩, LinearEquiv.apply_symm_apply]
  · rw [hop g hg]
    exact F.isAut_mat (mem_envE_of_comm fun i a => hcomm g hg _ (isCtr_cinc i a))
      fun x y => Subtype.ext (AdQ_bracket g x y)
  · rw [hop g hg]
    exact F.mat_sint hq (hcomm g hg) fun x hx j =>
      mat_mul_sint (mat_mul_sint (fun a b => (hG a b).1) fun a b => hx (a, b))
        (fun a b => (hG a b).2) j.1 j.2

end

end ModelSetup
