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

public import ThinPart.GapTheory.AdjReduction
public import ThinPart.GapTheory.InfWitness

@[expose] public section

set_option linter.all false

/-!
# Nonvanishing of the defect of the almost law on a lattice
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Finset Submodule MeasureTheory ThinPart Shared Filter Topology
open OrbitGeom (cplx blk locRep locRep_eq Pl)
open scoped TensorProduct

/-! ### Lifting maps to tensor powers -/

section Lift

variable {m κ B : Type*} [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]
  [AddCommGroup B] [Module ℝ B]

/-- The entry `(i, j)` of a matrix. -/
def entryL (i j : m) : Matrix m m ℝ →ₗ[ℝ] ℝ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The tensor power of a linear map on matrices. -/
noncomputable def liftT (Ψ : Matrix m m ℝ →ₗ[ℝ] B) :
    Matrix (κ → m) (κ → m) ℝ →ₗ[ℝ] ⨂[ℝ] _ : κ, B :=
  ∑ p : κ → m × m, (entryL (fun s => (p s).1) fun s => (p s).2).smulRight
    (PiTensorProduct.tprod ℝ fun s => Ψ (single (p s).1 (p s).2 1))

theorem liftT_tpow (Ψ : Matrix m m ℝ →ₗ[ℝ] B) (M : κ → Matrix m m ℝ) :
    liftT Ψ (tpow M) = PiTensorProduct.tprod ℝ fun s => Ψ (M s) := by
  have e : ∀ s, Ψ (M s) = ∑ p : m × m, M s p.1 p.2 • Ψ (single p.1 p.2 1) := fun s => by
    conv_lhs => rw [matrix_eq_sum_single (M s)]
    simp only [map_sum, Fintype.sum_prod_type, ← map_smul, smul_single, smul_eq_mul, mul_one]
  simp only [e, MultilinearMap.map_sum, MultilinearMap.map_smul_univ, liftT, LinearMap.sum_apply]
  rfl

end Lift

variable {A : Amb} {P : Arith A} (σ : Pl P.pr)

/-- The restriction of a real matrix to a block. -/
noncomputable def locL : Mat A.n ℝ →ₗ[ℝ] Mat P.D ℂ where
  toFun X := (blk (multFree P) σ).loc (cplx A.n X)
  map_add' X Y := by simp [OrbitGeom.Block.loc, Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    have : cplx A.n (r • X) = (r : ℂ) • cplx A.n X := by ext i j; simp [OrbitGeom.cplx_apply]
    rw [this]; simp [OrbitGeom.Block.loc, Matrix.mul_smul, Matrix.smul_mul]

/-- The adjoint operator of a rational vector on a block. -/
noncomputable def adσ (x : Vec P.D P.k) : Mat P.D ℂ := (ad P.ck x).map (σ : P.k →+* ℂ)

theorem locL_ad (x : Vec P.D P.k) : locL σ (ad A.c (P.φ x)) = adσ σ x := by
  rw [← P.pr.real_ad]; exact (blk (multFree P) σ).loc_ρ _

theorem eq_zero_of_adσ {x : Vec P.D P.k} (h : adσ σ x = 0) : x = 0 := by
  refine OrbitGeom.ad_injective P.simple.2.1 ?_
  rw [OrbitGeom.ad_zero]
  exact Matrix.map_injective (σ : P.k →+* ℂ).injective (by simpa [adσ] using h)

theorem lie_adσ (x y : Vec P.D P.k) : lie (adσ σ x) (adσ σ y) = adσ σ (br P.ck x y) := by
  rw [lie, adσ, adσ, adσ, OrbitGeom.ad_br P.simple.2.1, ← Matrix.map_mul, ← Matrix.map_mul,
    Matrix.map_sub _ (map_sub _)]

variable {σ}

theorem locRep_rat (r : Rat P) (g : P.Γ) :
    locRep (multFree P) σ g = (r.σ g).map (σ : P.k →+* ℂ) := locRep_eq _ _ (r.real_eq g)

theorem conj_adσ (r : Rat P) (g : P.Γ) (y : Vec P.D P.k) :
    locRep (multFree P) σ g * adσ σ y * locRep (multFree P) σ (g : A.G)⁻¹ =
      adσ σ (r.σ g *ᵥ y) := by
  have : adσ σ (r.σ g *ᵥ y) * locRep (multFree P) σ g = locRep (multFree P) σ g * adσ σ y := by
    rw [locRep_rat, adσ, adσ, ← Matrix.map_mul, ← Matrix.map_mul,
      OrbitGeom.ad_mulVec_of_preserves (r.aut g)]
  rw [← this, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- A `k`-subspace of matrices containing `r.σ(Γ)` is everything. -/
theorem forall_of_rat (r : Rat P) (W : Submodule P.k (Mat P.D P.k)) (h : ∀ g, r.σ g ∈ W)
    (a : Mat P.D P.k) : a ∈ W :=
  (span_le.2 (Set.range_subset_iff.2 h) : span P.k _ ≤ W) (r.span ▸ mem_top)

theorem exists_br_rat_ne (r : Rat P) {x y : Vec P.D P.k} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g, br P.ck x (r.σ g *ᵥ y) ≠ 0 := by
  by_contra! h
  refine hx (OrbitGeom.ad_injective P.simple.2.1 ?_)
  rw [OrbitGeom.ad_zero]
  refine ext_iff_mulVec.2 fun z => ?_
  obtain ⟨a, rfl⟩ := LieArith.exists_mulVec_eq hy z
  rw [OrbitGeom.ad_mulVec, zero_mulVec]
  let W : Submodule P.k (Mat P.D P.k) :=
    { carrier := {a | br P.ck x (a *ᵥ y) = 0}
      add_mem' := fun {a b} ha hb => by
        change br P.ck x ((a + b) *ᵥ y) = 0
        rw [add_mulVec, OrbitGeom.br_add_right, ha, hb, add_zero]
      zero_mem' := by change br P.ck x _ = 0; rw [zero_mulVec, OrbitGeom.br_zero_right]
      smul_mem' := fun c a ha => by
        change br P.ck x ((c • a) *ᵥ y) = 0
        rw [smul_mulVec, OrbitGeom.br_smul_right, ha, smul_zero] }
  exact forall_of_rat r W h a

theorem exists_trace_rat_ne (r : Rat P) {x : Vec P.D P.k} (hx : x ≠ 0) :
    ∃ g, (ad P.ck x * r.σ g).trace ≠ 0 := by
  by_contra! h
  exact hx (OrbitGeom.eq_zero_of_killing P.simple.2.1 fun y =>
    forall_of_rat r (LinearMap.ker (traceLinearMap _ P.k P.k ∘ₗ LinearMap.mulLeft P.k (ad P.ck x)))
      h _)

/-- The one-parameter group through a vector. -/
noncomputable def curveG (A : Amb) (v : Vec A.n ℝ) (t : ℝ) : A.G := expG A.adm.2.1 (t • v)

section Normed

open scoped Matrix.Norms.Operator

variable (σ) in
/-- Infinitesimal data on a block, with rational leading terms. -/
noncomputable def infData (r : Rat P) {x₀ : Vec P.D P.k} (hx₀ : x₀ ≠ 0) :
    InfData (𝕜 := ℂ) (locRep (multFree P) σ)
      (traceLinearMap (Fin P.D) ℂ ℂ).toContinuousLinearMap where
  𝔤 := {L | ∃ x, x ≠ 0 ∧ L = adσ σ x}
  curve := curveG A (P.φ x₀)
  X := adσ σ x₀
  mem := ⟨x₀, hx₀, rfl⟩
  ne h := hx₀ (eq_zero_of_adσ σ h)
  lead := by
    have h1 := (((locL σ).continuous_of_finiteDimensional.tendsto _).comp
      (tendsto_mexp_slope (ad A.c (P.φ x₀)))).mono_left (nhdsGT_le_nhdsNE 0)
    rw [locL_ad] at h1
    refine h1.congr fun t => ?_
    change locL σ (t⁻¹ • (NormedSpace.exp (t • ad A.c (P.φ x₀)) - 1)) =
      _ • (locL σ (NormedSpace.exp (ad A.c (t • P.φ x₀))) - 1)
    rw [OrbitGeom.ad_smul, map_smul, map_sub, pow_one]
    rw [show locL σ 1 = 1 from map_one (locRep (multFree P) σ)]
    rfl
  nsmul_mem := by
    rintro _ ⟨x, hx, rfl⟩ m hm
    refine ⟨(m : P.k) • x, smul_ne_zero (Nat.cast_ne_zero.2 hm.ne') hx, ?_⟩
    ext i j; simp [adσ, OrbitGeom.ad_smul]
  step := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ _
    obtain ⟨g, hg⟩ := exists_br_rat_ne r hx hy
    refine ⟨g, ?_⟩
    rw [conj_adσ, lie_adσ]
    exact ⟨⟨_, hg, rfl⟩, fun h => hg (eq_zero_of_adσ σ h)⟩
  detect := by
    rintro _ ⟨x, hx, rfl⟩ _
    obtain ⟨g, hg⟩ := exists_trace_rat_ne r hx
    refine ⟨g, ?_⟩
    change (adσ σ x * locRep (multFree P) σ g).trace ≠ 0
    rw [locRep_rat, adσ, ← Matrix.map_mul, OrbitGeom.trace_map']
    exact (map_ne_zero _).2 hg

theorem exists_defect_ne_loc (r : Rat P) (N : ℕ) :
    ∃ v, (lawFor N).defect (fun g => (locRep (multFree P) σ g).trace) v ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := LieArith.exists_br_ne_zero P.simple
  exact (infData σ r hxy).exists_defect_ne (lawFor_spec N).1 (lawFor_spec N).2.1

end Normed

/-! ### Transfer to the lattice -/

variable (σ) in
/-- Reading a slot of `locRep` off a slot of `slotR`. -/
noncomputable def toSlot :
    Matrix (SlotI (Fin A.n)) (SlotI (Fin A.n)) ℝ →ₗ[ℝ] Slot ℝ (Mat P.D ℂ) :=
  let U : Mat A.n ℝ →ₗ[ℝ] Mat P.D ℂ := locL σ ∘ₗ
    { toFun := fun X => (coords A).P⁻¹ * X * (coords A).P
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  (entryL (.inl ()) (.inl ())).prod ((U ∘ₗ slotRPos).prod
    ((MulOpposite.opLinearEquiv ℝ (M := Mat P.D ℂ)).toLinearMap ∘ₗ U ∘ₗ slotRNeg))

theorem toSlot_apply (g : A.G) :
    toSlot σ (slotR (coords A).rep g) = slotRep ℝ (locRep (multFree P) σ) g := by
  have e : ∀ X, (coords A).P⁻¹ * (coords A).cj X * (coords A).P = X := fun X => by
    rw [mul_assoc, Coords.cj_mul_P, ← mul_assoc, Coords.inv_mul, one_mul]
  change ((1 : ℝ), locL σ ((coords A).P⁻¹ * (coords A).cj (mat g) * (coords A).P),
    MulOpposite.op (locL σ ((coords A).P⁻¹ * (coords A).cj (mat g⁻¹) * (coords A).P))) = _
  rw [e, e]; rfl

theorem wordR_mem_envTop (Λ : Lat A) (q : ℕ) (g : A.G) :
    wordR (coords A).rep q g ∈ envTop ℝ ((wordR (coords A).rep q).comp Λ.Γ.subtype) := by
  have := A.haar.1
  have := countable_lat Λ
  have := isMulRightInvariant_lat Λ
  have h := (latData Λ).genAlg_le (cartanFam A) (Transport.word (coords A).rep q)
    (measurable_wordR A q)
  rw [lieSpan_cartanFam] at h
  exact h ((coords A).mem_genAlg A.adm.2.1 _ g)

/-- The defect of the almost law does not vanish identically on the lattice. -/
theorem exists_defect_ne_rat (r : Rat P) (N : ℕ) :
    ∃ v, (lawFor N).defect (fun g => (r.σ g).trace) v ≠ 0 := by
  obtain ⟨σ⟩ := nonempty_pl P
  obtain ⟨v₀, h₀⟩ := exists_defect_ne_loc (σ := σ) r N
  let ρ := locRep (multFree P) σ
  let z := (lawFor N).defect (fun g => (ρ g).trace) v₀
  let lam : ℂ →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ LinearMap.mulLeft ℝ z⁻¹
  let tr : Mat P.D ℂ →ₗ[ℝ] ℝ := lam ∘ₗ traceLinearMap (Fin P.D) ℝ ℂ
  have hmap : ∀ v, (lawFor N).defect (fun g => tr (ρ g)) v =
      lam ((lawFor N).defect (fun g => (ρ g).trace) v) :=
    map_defect _ (MonoidHom.id _) _ _ lam (map_sub lam) fun _ => rfl
  obtain ⟨v, hv⟩ := exists_defect_ne_of_dense ρ tr N P.Γ.subtype (fun g => by
    have h1 := mem_map_of_mem (f := liftT (toSlot σ))
      (wordR_mem_envTop P.toLat ((lawFor N).len + 1) g)
    have e : ∀ g, liftT (κ := Fin ((lawFor N).len + 1)) (toSlot σ) (wordR (coords A).rep _ g) =
        wordRep ℝ ρ _ g := fun g => by
      change liftT (toSlot σ) (tpow fun _ => _) = _
      rw [liftT_tpow, toSlot_apply]; rfl
    rw [envTop, Submodule.map_span, ← Set.range_comp] at h1
    simp only [Function.comp_def, MonoidHom.comp_apply, e] at h1
    exact h1) ⟨v₀, by rw [hmap]; change (z⁻¹ * z).re ≠ 0; rw [inv_mul_cancel₀ h₀]; simp⟩
  refine ⟨v, fun h => hv ?_⟩
  have := map_defect (lawFor N) (MonoidHom.id _) (fun g => (r.σ g).trace)
    (fun g => tr (ρ (P.Γ.subtype g))) (fun a => lam ((σ : P.k →+* ℂ) a))
    (fun a b => by simp) (fun g => by
      change lam (locRep (multFree P) σ g).trace = _
      rw [locRep_rat r, OrbitGeom.trace_map']) v
  simp only [MonoidHom.id_apply, h, map_zero] at this
  exact this

end GapTheory
