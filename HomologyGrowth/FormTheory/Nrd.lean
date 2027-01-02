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

public import HomologyGrowth.FormTheory.Bridge
public import TauCeti.Algebra.CentralSimple.Degree

@[expose] public section

/-!
# Splittings and the reduced norm of the torus elements

A ring homomorphism from the endomorphisms of a `D`-vector space to those of a vector space
over a field multiplies the ranks of idempotents by a constant. Hence the torus elements of
Section 3.1 have reduced norm one through every splitting.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule LinearMap
open scoped TensorProduct

/-- The rank of an endomorphism. -/
noncomputable def rk {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]
    (f : Module.End D V) : ℕ := finrank D (range f)

section Rank

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] [Module.Finite D V]

theorem rk_zero : rk (0 : Module.End D V) = 0 := by simp [rk]

theorem rk_one : rk (1 : Module.End D V) = finrank D V := by
  unfold rk; rw [Module.End.one_eq_id, range_id, finrank_top]

theorem rk_mul_le_left (f g : Module.End D V) : rk (f * g) ≤ rk f :=
  finrank_mono (range_comp_le_range g f)

theorem rk_mul_le_right (f g : Module.End D V) : rk (f * g) ≤ rk g := by
  unfold rk
  rw [Module.End.mul_eq_comp, range_comp]
  exact finrank_map_le f _

theorem idem_apply {p : Module.End D V} (hp : IsIdempotentElem p) (x : V) : p (p x) = p x :=
  congrArg (fun f : Module.End D V ↦ f x) hp

theorem rk_add {p q : Module.End D V} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : p * q = 0) (hqp : q * p = 0) : rk (p + q) = rk p + rk q := by
  have h1 : ∀ x, p (q x) = 0 := fun x ↦ congrArg (fun f : Module.End D V ↦ f x) hpq
  have h2 : ∀ x, q (p x) = 0 := fun x ↦ congrArg (fun f : Module.End D V ↦ f x) hqp
  have hd : Disjoint (range p) (range q) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    rw [← idem_apply hp, ← hy, h1]
  have hs : range (p + q) = range p ⊔ range q := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩; exact ⟨p x, by simp [idem_apply hp, h2]⟩
      · rintro _ ⟨x, rfl⟩; exact ⟨q x, by simp [idem_apply hq, h1]⟩
  have := finrank_sup_add_finrank_inf_eq (range p) (range q)
  rw [hd.eq_bot, finrank_bot, add_zero, ← hs] at this
  exact this

/-- A rank one idempotent. -/
def IsRankOne (e : Module.End D V) : Prop :=
  ∃ (f : V →ₗ[D] D) (v : V), f v = 1 ∧ e = f.smulRight v

theorem IsRankOne.rk_eq {e : Module.End D V} (he : IsRankOne e) : rk e = 1 := by
  obtain ⟨f, v, hv, rfl⟩ := he
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have : range (f.smulRight v) = D ∙ v := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact smul_mem _ _ (mem_span_singleton_self v)
    · rw [span_singleton_le_iff_mem]; exact ⟨v, by simp [hv]⟩
  unfold rk; rw [this, finrank_span_singleton hv0]

theorem IsRankOne.idem {e : Module.End D V} (he : IsRankOne e) : IsIdempotentElem e := by
  obtain ⟨f, v, hv, rfl⟩ := he
  ext x; simp [hv]

theorem IsRankOne.factor {e e' : Module.End D V} (he : IsRankOne e) (he' : IsRankOne e') :
    ∃ a b : Module.End D V, a * e' * b = e := by
  obtain ⟨f, v, hv, rfl⟩ := he
  obtain ⟨f', v', hv', rfl⟩ := he'
  exact ⟨f'.smulRight v, f.smulRight v', by ext x; simp [hv']⟩

theorem exists_split_rankOne {p : Module.End D V} (hp : IsIdempotentElem p) (h0 : rk p ≠ 0) :
    ∃ e, IsRankOne e ∧ p * e = e ∧ e * p = e := by
  have : range p ≠ ⊥ := fun h ↦ h0 (by unfold rk; rw [h, finrank_bot])
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (Submodule.ne_bot_iff _).mp this
  obtain ⟨g, -, hg⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule D V) →ₗ[D] D)
    (v := p x) (by simpa using hx) 1
  refine ⟨(g ∘ₗ p).smulRight (p x), ⟨_, _, by simp [idem_apply hp, hg], rfl⟩, ?_, ?_⟩ <;>
    ext y <;> simp [idem_apply hp]

end Rank

section Transfer

variable {D V K X : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] [Module.Finite D V]
  [Field K] [AddCommGroup X] [Module K X] [Module.Finite K X]
  (φ : Module.End D V →+* Module.End K X)

theorem rk_map_rankOne {e e' : Module.End D V} (he : IsRankOne e) (he' : IsRankOne e') :
    rk (φ e) = rk (φ e') := by
  have key : ∀ {e e' : Module.End D V}, IsRankOne e → IsRankOne e' → rk (φ e) ≤ rk (φ e') := by
    intro e e' he he'
    obtain ⟨a, b, rfl⟩ := he.factor he'
    rw [map_mul, map_mul]
    exact (rk_mul_le_left _ _).trans (rk_mul_le_right _ _)
  exact le_antisymm (key he he') (key he' he)

theorem rk_map {e₀ : Module.End D V} (he₀ : IsRankOne e₀) {p : Module.End D V}
    (hp : IsIdempotentElem p) : rk (φ p) = rk (φ e₀) * rk p := by
  induction hn : rk p generalizing p with
  | zero =>
    have : p = 0 := range_eq_bot.mp (Submodule.finrank_eq_zero.mp hn)
    simp [this, rk_zero]
  | succ n ih =>
    obtain ⟨e, he, hpe, hep⟩ := exists_split_rankOne hp (by omega)
    have hee : e * e = e := he.idem
    have hpp : p * p = p := hp
    have h1 : e * (p - e) = 0 := by rw [mul_sub, hep, hee, sub_self]
    have h2 : (p - e) * e = 0 := by rw [sub_mul, hpe, hee, sub_self]
    have hq : IsIdempotentElem (p - e) := by
      change (p - e) * (p - e) = p - e
      rw [sub_mul, h1, sub_zero, mul_sub, hpp, hpe]
    have hsum : e + (p - e) = p := by abel
    have r1 := rk_add he.idem hq h1 h2
    have r2 := rk_add (p := φ e) (q := φ (p - e)) (by unfold IsIdempotentElem; rw [← map_mul, hee])
      (by unfold IsIdempotentElem; rw [← map_mul, hq.eq])
      (by rw [← map_mul, h1, map_zero]) (by rw [← map_mul, h2, map_zero])
    rw [hsum, he.rk_eq] at r1
    rw [← map_add, hsum, rk_map_rankOne φ he he₀, ih hq (by omega)] at r2
    rw [r2, mul_add, mul_one, add_comm]

/-- The determinant of `a p + b (1 - p)` for an idempotent `p`. -/
theorem det_idem {p : Module.End K X} (hp : IsIdempotentElem p) (a b : K) :
    LinearMap.det (a • p + b • (1 - p)) = a ^ rk p * b ^ (finrank K X - rk p) := by
  let e := prodEquivOfIsCompl _ _ hp.isCompl
  have : a • p + b • (1 - p) =
      (e : _ →ₗ[K] X) ∘ₗ (LinearMap.prodMap (a • (LinearMap.id : range p →ₗ[K] range p))
        (b • (LinearMap.id : ker p →ₗ[K] ker p))) ∘ₗ (e.symm : X →ₗ[K] _) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    simp only [comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, prodMap_apply,
      LinearMap.smul_apply, id_apply]
    change (a • p + b • (1 - p)) ((u : X) + v) = a • (u : X) + b • (v : X)
    have hu : p u = u := (LinearMap.IsIdempotentElem.mem_range_iff hp).mp u.2
    have hv : p v = 0 := v.2
    simp [hu, hv]
  rw [this, det_conj, det_prodMap, det_smul, det_smul, det_id, det_id, mul_one, mul_one]
  have := finrank_range_add_finrank_ker p
  unfold rk
  congr 2; omega

end Transfer

/-! ### Splittings of `M_m(D)` -/

open HomologyGrowth

variable {E D : Type} [Field E] [DivisionRing D] [Algebra E D] {d m : ℕ}

/-- `ofEnd` as an algebra homomorphism. -/
def ofEndHom : EndV D m →ₐ[E] Mat D m where
  toFun := ofEnd
  map_one' := ofEnd_one
  map_mul' := ofEnd_mul
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    apply Function.LeftInverse.injective ofEnd_toEnd
    refine LinearMap.ext fun x ↦ ?_
    rw [toEnd_ofEnd, toEnd_apply]
    ext i
    simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal, Algebra.smul_def]

/-- Splittings exist. -/
theorem nonempty_splitting [Algebra.IsCentral E D] (hd : 1 ≤ d) (hD : finrank E D = d ^ 2) :
    Nonempty (Splitting E D d m) := by
  have : Module.Finite E D := Module.finite_of_finrank_pos (by rw [hD]; positivity)
  have h := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed E
    (AlgebraicClosure E) D
  rw [TauCeti.Algebra.deg_eq_of_finrank_eq_sq hD] at h
  obtain ⟨e⟩ := h
  let f : D →ₐ[E] Matrix (Fin d) (Fin d) (AlgebraicClosure E) :=
    (e.toAlgHom.restrictScalars E).comp Algebra.TensorProduct.includeRight
  exact ⟨((Matrix.reindexAlgEquiv E _ finProdFinEquiv).toAlgHom.comp
    (Matrix.compAlgEquiv (Fin m) (Fin d) (AlgebraicClosure E) E).toAlgHom).comp f.mapMatrix⟩

/-- The reduced norm of `a p + b (1 - p)` for an idempotent `p`. -/
theorem det_split (φ : Splitting E D d m) {p : EndV D m} (hp : IsIdempotentElem p) (a b : E) :
    (φ (ofEnd (a • p + b • (1 - p)))).det =
      algebraMap E _ a ^ (d * rk p) * algebraMap E _ b ^ (d * (m - rk p)) := by
  let ψ : EndV D m →+* Module.End (AlgebraicClosure E) (Fin (m * d) → AlgebraicClosure E) :=
    (Matrix.toLinAlgEquiv'.toAlgHom.toRingHom).comp (φ.comp ofEndHom).toRingHom
  have hψ : ∀ f, ψ f = Matrix.toLin' (φ (ofEnd f)) := fun _ ↦ rfl
  have hsm : ∀ (c : E) f, ψ (c • f) = algebraMap E (AlgebraicClosure E) c • ψ f := fun c f ↦ by
    have : ofEnd (c • f) = c • ofEnd f := rfl
    rw [hψ, hψ, this, ← map_smul, algebraMap_smul]
    exact congrArg _ (map_smul φ c _)
  have hX : finrank (AlgebraicClosure E) (Fin (m * d) → AlgebraicClosure E) = m * d := by simp
  have hle : rk p ≤ m := (finrank_le (range p)).trans finrank_vec.le
  have hrk : rk (ψ p) = d * rk p := by
    by_cases h0 : rk p = 0
    · have : p = 0 := range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
      simp [this, rk_zero]
    obtain ⟨e, he, -⟩ := exists_split_rankOne hp h0
    have h1 := rk_map ψ he IsIdempotentElem.one
    rw [map_one, rk_one, rk_one, hX, finrank_vec] at h1
    have : rk (ψ e) = d := Nat.eq_of_mul_eq_mul_right (by omega) (h1.symm.trans (mul_comm m d))
    rw [rk_map ψ he hp, this]
  have hidem : IsIdempotentElem (ψ p) := by
    unfold IsIdempotentElem; rw [← map_mul, hp.eq]
  rw [← LinearMap.det_toLin', ← hψ, map_add, hsm, hsm, map_sub, map_one, det_idem hidem, hrk, hX,
    Nat.mul_sub, mul_comm d m]

variable {F : Type} [Field F] [Algebra F D] {ι : Involution F D} {ε : ℤ}
  {h : HomologyGrowth.Form ι ε m} {hε : ε = 1 ∨ ε = -1}

theorem torus_mem_G {W : Sub D m} (hW : IsCompl W ((toForm h hε).perp W)) {y : Eˣ}
    (hy : algebraMap E D y * ι.toFun (algebraMap E D y) = 1) :
    ofAut (Form.torus hW y) ∈ G E d h := by
  rw [mem_G]
  refine ⟨(toAut_mem_isom h hε).mp ?_, fun φ ↦ ?_⟩
  · rw [toAut_ofAut]
    exact Form.torus_mem_isom hW (MulOpposite.unop_injective (by
      change ι.toFun (algebraMap E D y) * algebraMap E D y = 1
      rw [← Algebra.commutes, hy]))
  · have hc : (W.projection _ hW) + ((toForm h hε).perp W).projection W hW.symm = 1 :=
      projection_add_projection_eq_id hW
    have hc' := eq_sub_of_add_eq' hc
    have hsum := finrank_add_eq_of_isCompl hW
    rw [finrank_vec] at hsum
    change (φ (ofEnd (_ • W.projection _ hW + _ • ((toForm h hε).perp W).projection W hW.symm))).det = 1
    rw [hc', det_split φ (isIdempotentElem_projection hW)]
    unfold rk
    rw [range_projection, show m - finrank Dᵐᵒᵖ W = finrank Dᵐᵒᵖ ((toForm h hε).perp W) by omega,
      ← map_pow, ← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← pow_mul, inv_pow, ← pow_mul,
      show finrank Dᵐᵒᵖ ((toForm h hε).perp W) * (d * finrank Dᵐᵒᵖ W) =
        finrank Dᵐᵒᵖ W * (d * finrank Dᵐᵒᵖ ((toForm h hε).perp W)) by ring]
    simp

end FormTheory
