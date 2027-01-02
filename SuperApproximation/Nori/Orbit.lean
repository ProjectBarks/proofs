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

public import SuperApproximation.Nori.Tensor

/-!
# A spanning orbit detecting proper subgroups of the reduction
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix Filter
open SuperApproximation (red InGL gen Qbar ratMod)
open Shared (QMat QVec LieModel redM redV Model moduli KCovers Coord coord SpanningOrbit
  ConnPerfect formAt Primitive DvdS act)
open Expansion (sint sintMod rco remb sdot cform)

noncomputable section

/-! ### Flattening -/

/-- Flattening a square matrix. -/
def flT {ι R : Type} [CommRing R] : Matrix ι ι R ≃ₗ[R] (ι × ι → R) where
  toFun T ij := T ij.1 ij.2
  invFun v := Matrix.of fun i j => v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Left multiplication on flattened matrices. -/
def lmul {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Matrix ι ι R) :
    Matrix (ι × ι) (ι × ι) R :=
  Matrix.of fun a b => if a.2 = b.2 then T a.1 b.1 else 0

theorem lmul_mulVec {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T U : Matrix ι ι R) :
    lmul T *ᵥ flT U = flT (T * U) := by
  funext ⟨i, j⟩
  change ∑ b : ι × ι, (if j = b.2 then T i b.1 else 0) * U b.1 b.2 = ∑ k, T i k * U k j
  rw [Fintype.sum_prod_type]
  simp

theorem lmul_map {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (f : R →+* S)
    (T : Matrix ι ι R) : (lmul T).map f = lmul (T.map f) :=
  Matrix.ext fun a b => by simp only [lmul, Matrix.map_apply, Matrix.of_apply]; split_ifs; exacts [rfl, map_zero f]

/-! ### Operators in coordinates over any ring -/

section Coord
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Submodule ℚ (ι → ℚ)} (C : Coord V)
  {R S : Type} [CommRing R] [CommRing S]

/-- The embedding matrix. -/
def embM : Matrix ι (Fin C.n) ℚ := LinearMap.toMatrix' C.emb
/-- The coordinate matrix. -/
def coM : Matrix (Fin C.n) ι ℚ := LinearMap.toMatrix' C.co

theorem embM_mulVec (x : QVec C.n) : embM C *ᵥ x = C.emb x := LinearMap.toMatrix'_mulVec _ _
theorem coM_mulVec (y : ι → ℚ) : coM C *ᵥ y = C.co y := LinearMap.toMatrix'_mulVec _ _

/-- An ambient operator in coordinates. -/
def opM (f : ℚ →+* R) (T : Matrix ι ι R) : Mat C.n R := (coM C).map f * T * (embM C).map f

theorem opM_map (f : ℚ →+* R) (g : R →+* S) (T : Matrix ι ι R) :
    (opM C f T).map g = opM C (g.comp f) (T.map g) := by
  simp only [opM, Matrix.map_mul]; rfl

theorem opM_mulVec (T : Matrix ι ι ℚ) (x : QVec C.n) :
    opM C (RingHom.id ℚ) T *ᵥ x = C.co (T *ᵥ C.emb x) := by
  change (coM C * T * embM C) *ᵥ x = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, embM_mulVec, coM_mulVec]

/-- If no primitive form vanishes modulo `p` on `S`, the reductions of `S` span those of
`V`. -/
theorem span_of_forms {q₀ p : ℕ} (hq₀ : 1 ≤ q₀) [hp : Fact p.Prime] (hc : p.Coprime q₀)
    {Γ : Type} (F : Γ → ι → ℚ) (hV : ∀ g, F g ∈ V) (hs : ∀ g i, F g i ∈ sint q₀) (A : Set Γ)
    (h : ∀ l : Fin C.n → ℤ, Primitive p l → ∃ g ∈ A, ¬ DvdS q₀ p (cform C l (F g))) (g : Γ) :
    (fun i => ratMod p (F g i)) ∈
      Submodule.span (ZMod p) ((fun a i => ratMod p (F a i)) '' A) := by
  let W := Submodule.span (ZMod p) ((fun a => rco C hc (F a)) '' A)
  have hW : W = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hWf⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hne)
    let l : Fin C.n → ℤ := fun j => (f (Pi.single j 1)).val
    have hl : ∀ v : Fin C.n → ZMod p, (fun j => (l j : ZMod p)) ⬝ᵥ v = f v := fun v => by
      conv_rhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, l, Int.cast_natCast,
        ZMod.natCast_zmod_val]
      exact sum_congr rfl fun j _ => mul_comm _ _
    have hprim : Primitive p l := fun t ht htd => by
      obtain rfl := (Nat.prime_dvd_prime_iff_eq ht hp.out).1 htd
      by_contra h
      push Not at h
      refine hf (LinearMap.ext fun v => ?_)
      rw [← hl]
      exact sum_eq_zero fun j _ => by
        simp only [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h j), zero_mul]
    obtain ⟨a, ha, hna⟩ := h l hprim
    apply hna
    rw [Expansion.dv_sdot_iff C hq₀ (hV a) (hs a), Expansion.dv_sint_iff ⟨hp.out.pos, hc⟩,
      Expansion.sintMod_sdot, hl]
    exact hWf (Submodule.subset_span ⟨a, ha, rfl⟩)
  have h1 : remb C p (rco C hc (F g)) ∈ W.map (remb C p) :=
    Submodule.mem_map_of_mem (hW ▸ Submodule.mem_top)
  rw [Expansion.remb_rco C hq₀ hc (hV g) (hs g), Submodule.map_span, Set.image_image] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, ha, (Expansion.remb_rco C hq₀ hc (hV a) (hs a)).symm⟩

end Coord

/-- Connectedness and perfectness pass along a polynomial map of representations. -/
theorem connPerfect_of_pmap {a b : ℕ} {Γ : Type*} [Group Γ] {ρ : Γ →* GL (Fin a) ℚ}
    {σ : Γ →* GL (Fin b) ℚ} (h : ConnPerfect ρ.range) (F : Shared.PMap a b)
    (key : ∀ g, F.ev (Shared.toBar (ρ g) : Shared.MB a) = Shared.toBar (σ g)) :
    ConnPerfect σ.range := by
  refine Shared.connPerfect_image (Γ := Shared.bar ρ.range) (Δ := Shared.bar σ.range)
    F ?_ ?_ ?_ h.1 h.2
  · simpa using key 1
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩ _ ⟨_, ⟨g', rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul, key, key, key, map_mul, map_mul]; rfl
  · intro y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, key g⟩
    · rintro ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, e⟩
      exact ⟨_, ⟨g, rfl⟩, Units.ext ((key g).symm.trans e)⟩

/-! ### The orbit of the model -/

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- The flattened tensor power of `Ad g`. -/
def tv (g : gen Ω) : TI M.𝔤.D (tN M.𝔤.D + 1) × TI M.𝔤.D (tN M.𝔤.D + 1) → ℚ := flT (tt (M.A g))

/-- The span of the tensor powers. -/
def tV : Submodule ℚ (TI M.𝔤.D (tN M.𝔤.D + 1) × TI M.𝔤.D (tN M.𝔤.D + 1) → ℚ) :=
  Submodule.span ℚ (Set.range (tv M))

/-- Coordinates on the span. -/
abbrev tC : Coord (tV M) := coord (tV M)

theorem tv_mem (g : gen Ω) : tv M g ∈ tV M := Submodule.subset_span ⟨g, rfl⟩

theorem tt_sA (g : gen Ω) : (tt (Expansion.sA M g)).map (sint q₀).subtype = tt (M.A g) :=
  tp_map _ _ _

theorem tv_sint (g : gen Ω) (i) : tv M g i ∈ sint q₀ := by
  rw [tv, ← tt_sA]; exact (tt (Expansion.sA M g) i.1 i.2).2

theorem tv_red {q : ℕ} (hq : q.Coprime q₀) (g : gen Ω) :
    (fun i => ratMod q (tv M g i)) = flT (tt (rd M q g)) := by
  rw [tv, ← tt_sA, rd_apply hq]
  change _ = flT (tp _ ((Expansion.sA M g).map (sintMod hq)))
  rw [← tp_map]; rfl

theorem lmul_tv (g h : gen Ω) : lmul (tt (M.A g)) *ᵥ tv M h = tv M (g * h) := by
  rw [tv, tv, lmul_mulVec, M.A_mul, tt, tt, tt, tp_mul]

theorem lmul_mem (g : gen Ω) {y} (hy : y ∈ tV M) : lmul (tt (M.A g)) *ᵥ y ∈ tV M := by
  refine (Submodule.span_le (p := (tV M).comap (lmul (tt (M.A g))).mulVecLin)).2 ?_ hy
  rintro _ ⟨h, rfl⟩
  change lmul _ *ᵥ tv M h ∈ tV M
  rw [lmul_tv]; exact tv_mem M _

theorem lmul_sint (g : gen Ω) {y} (hy : ∀ i, y i ∈ sint q₀) (i) :
    (lmul (tt (M.A g)) *ᵥ y) i ∈ sint q₀ := by
  rw [← tt_sA, ← lmul_map]
  have := RingHom.map_mulVec (sint q₀).subtype (lmul (tt (Expansion.sA M g)))
    (fun j => ⟨y j, hy j⟩) i
  exact this ▸ Subtype.property _

/-- The operator of `g` in coordinates. -/
def tσ (g : gen Ω) : QMat (tC M).n := opM (tC M) (RingHom.id ℚ) (lmul (tt (M.A g)))

theorem tσ_mulVec (g : gen Ω) (x : QVec (tC M).n) :
    tσ M g *ᵥ x = (tC M).co (lmul (tt (M.A g)) *ᵥ (tC M).emb x) := opM_mulVec _ _ _

/-- The representation on the span of the tensor powers. -/
def tRep : gen Ω →* GL (Fin (tC M).n) ℚ :=
  MonoidHom.toHomUnits
    { toFun := tσ M
      map_one' := Calculus.Ad.mat_ext fun x => by
        have : lmul (1 : TT M.𝔤.D ℚ) *ᵥ (tC M).emb x = (tC M).emb x := by
          rw [← (flT (R := ℚ)).apply_symm_apply ((tC M).emb x), lmul_mulVec, one_mul]
        rw [tσ_mulVec, M.A_one, tt, tp_one, one_mulVec, this, (tC M).co_emb]
      map_mul' := fun g h => Calculus.Ad.mat_ext fun x => by
        rw [← mulVec_mulVec, tσ_mulVec, tσ_mulVec, tσ_mulVec,
          (tC M).emb_co _ (lmul_mem M h ((tC M).emb_mem x)), M.A_mul, tt, tp_mul]
        congr 1
        rw [← (flT (R := ℚ)).apply_symm_apply ((tC M).emb x), lmul_mulVec, lmul_mulVec,
          lmul_mulVec, mul_assoc] }

theorem act_tRep (g : gen Ω) : act (tRep M g) ((tC M).co (tv M 1)) = (tC M).co (tv M g) := by
  change tσ M g *ᵥ _ = _
  rw [tσ_mulVec, (tC M).emb_co _ (tv_mem M 1), lmul_tv, mul_one]

theorem tRep_conn : ConnPerfect (tRep M).range := by
  let f : ℚ →+* Shared.Poly M.𝔤.D := MvPolynomial.C.comp (algebraMap ℚ Qbar)
  refine connPerfect_of_pmap M.conn (opM (tC M) f (lmul (tt (Shared.genM M.𝔤.D)))) fun g => ?_
  change (opM (tC M) f _).map (Shared.evM (Shared.toMB (M.A g))) =
    (opM (tC M) (RingHom.id ℚ) _).map (algebraMap ℚ Qbar)
  rw [opM_map, opM_map, lmul_map, lmul_map, tt, tt, tp_map, tp_map, Shared.map_genM,
    RingHom.comp_id]
  congr 1
  exact RingHom.ext fun c => MvPolynomial.eval_C _

theorem tRep_orbit : SpanningOrbit q₀ (tRep M) ((tC M).co (tv M 1)) := by
  have hq := M.valid.1
  have hs : ∀ g i j, tσ M g i j ∈ sint q₀ := fun g i j => by
    have : tσ M g i j = (tσ M g *ᵥ Pi.single j 1) i := by simp
    rw [this, tσ_mulVec]
    exact (tC M).co_sint hq (lmul_mem M g ((tC M).emb_mem _))
      (lmul_sint M g fun k => Shared.sint_of_den ((tC M).int_single j k)) i
  refine ⟨M.valid, tRep_conn M, fun g i j => ⟨hs g i j, by rw [← map_inv]; exact hs g⁻¹ i j⟩,
    (tC M).co_sint hq (tv_mem M 1) (tv_sint M 1), ?_⟩
  simp only [act_tRep]
  have : (Set.range fun g => (tC M).co (tv M g)) = (tC M).co '' Set.range (tv M) :=
    Set.range_comp _ _
  rw [this, ← Submodule.map_span, eq_top_iff]
  exact fun x _ => ⟨_, (tC M).emb_mem x, (tC M).co_emb x⟩

/-- The spanning clause of strong approximation. -/
theorem span_clause : ∃ p₀ : ℕ, ∃ (r : ℕ) (σ : gen Ω →* GL (Fin r) ℚ) (v : Fin r → ℚ),
    SpanningOrbit q₀ σ v ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p → ∀ H : Subgroup (gen Ω),
      (∀ l : Fin r → ℤ, Primitive p l → ∃ g ∈ H, ¬ DvdS q₀ p (formAt σ v l g)) →
        KCovers (M.ker p) H := by
  obtain ⟨p₀, h⟩ := large_red_elim (M := M) (P := fun p => ∀ H : Subgroup (gen Ω),
      (∀ l, Primitive p l → ∃ g ∈ H, ¬ DvdS q₀ p (formAt (tRep M) ((tC M).co (tv M 1)) l g)) →
        KCovers (M.ker p) H) ⟨0, fun p _ _ _ h H hH => by
    simp only [formAt, act_tRep] at hH
    have hT : TSpan (Set.range (rd M p)) (rd M p '' H) := by
      rintro _ ⟨g, rfl⟩
      have := span_of_forms (tC M) M.valid.1 h.mod.2 (tv M) (tv_mem M) (tv_sint M) H hH g
      simp only [tv_red M h.mod.2] at this
      have := Submodule.mem_map_of_mem (f := (flT (R := ZMod p)).symm.toLinearMap) this
      rw [Submodule.map_span, Set.image_image] at this
      simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this
      rwa [Set.image_image]
    exact h.kcovers_of_crit (hT.spans h.spans) (hT.crit h.crit)⟩
  exact ⟨p₀, _, _, _, tRep_orbit M, h⟩

end Model

end

end StrongApprox
