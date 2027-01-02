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

public import ThinPart.LieArith.LieBridge
public import ThinPart.LieArith.Ctrl

@[expose] public section

set_option linter.all false

/-!
# Finiteness of the index of the congruence subgroup in the integral automorphisms

Let `Δ` be the group of automorphisms of `ck` preserving the lattice `congLat ρ`. The
adjoint image of `congruenceSet ρ N` has finite index in `Δ`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart NumberField

noncomputable section

/-! ### Galois action -/

section Gal

variable {k : Type} [Field k] {n : ℕ}

/-- The action of a Galois automorphism on invertible matrices. -/
def galU (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) : GLF k n →* GLF k n :=
  Units.map ((σ : AlgebraicClosure k →+* AlgebraicClosure k).mapMatrix (m := Fin n)).toMonoidHom

theorem galU_apply (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (u : GLF k n) (i j : Fin n) :
    (galU σ u : MF k n) i j = σ ((u : MF k n) i j) := rfl

theorem gal_up (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (A : Mat n k) :
    (up A).map σ = up A := by ext i j; simp

theorem up_injective : Function.Injective (up (k := k) (m := n)) :=
  Matrix.map_injective (algebraMap k _).injective

theorem exists_up_of_fixed [CharZero k] {A : MF k n}
    (h : ∀ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k, A.map σ = A) :
    ∃ B : Mat n k, A = up B := by
  choose B hB using fun i j => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k)
    (A i j)).2 fun σ => congrFun (congrFun (h σ) i) j
  exact ⟨Matrix.of B, Matrix.ext fun i j => (hB i j).symm⟩

/-- Finitely many automorphisms represent all restrictions to a finitely generated field. -/
theorem exists_finite_gal {C : Set (AlgebraicClosure k)} (hC : C.Finite) :
    ∃ (S : Set (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)), S.Finite ∧
      ∀ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k, ∃ τ ∈ S,
        ∀ x ∈ IntermediateField.adjoin k C, σ x = τ x := by
  classical
  let key : (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) → C → AlgebraicClosure k :=
    fun σ x => σ x
  have : Finite C := hC
  have hfin : (Set.range key).Finite := by
    refine (Set.Finite.pi (t := fun x : C =>
      ((minpoly k (x : AlgebraicClosure k)).aroots (AlgebraicClosure k)).toFinset) fun x =>
        Finset.finite_toSet _).subset ?_
    rintro _ ⟨σ, rfl⟩ x _
    have hint : IsIntegral k (x : AlgebraicClosure k) := Algebra.IsIntegral.isIntegral _
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero hint, by
      dsimp only [key]; rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  refine ⟨Function.invFun key '' Set.range key, hfin.image _, fun σ =>
    ⟨_, ⟨_, ⟨σ, rfl⟩, rfl⟩, fun x hx => ?_⟩⟩
  have e := Function.invFun_eq (f := key) ⟨σ, rfl⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact (congrFun e ⟨x, hx⟩).symm
  | algebraMap a => simp
  | add x y _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | inv x _ h => rw [map_inv₀, map_inv₀, h]
  | mul x y _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]

/-- **Galois descent up to finite index.** -/
theorem finCov_of_cocycle [CharZero k] {T Z : Set (GLF k n)} {N : Subgroup (GLF k n)}
    {C : Set (AlgebraicClosure k)} (hC : C.Finite) (hZ : Z.Finite)
    (hT : ∀ u ∈ T, ∀ i j, (u : MF k n) i j ∈ IntermediateField.adjoin k C)
    (hcoc : ∀ u ∈ T, ∀ σ, galU σ u * u⁻¹ ∈ Z)
    (hN : ∀ u ∈ T, ∀ v ∈ T, (∃ B : Mat n k, ((v⁻¹ * u : GLF k n) : MF k n) = up B) →
      v⁻¹ * u ∈ N) : FinCov T N := by
  obtain ⟨S, hS, hrep⟩ := exists_finite_gal (k := k) hC
  have : Finite S := hS
  have : Finite Z := hZ
  let coc : GLF k n → S → GLF k n := fun u σ => galU σ u * u⁻¹
  refine FinCov.of_finite coc ((Set.Finite.pi (t := fun _ : S => Z) fun _ => hZ).subset ?_)
    fun u hu v hv e => hN u hu v hv (exists_up_of_fixed fun σ => ?_)
  · rintro _ ⟨u, hu, rfl⟩ σ _
    exact hcoc u hu σ
  obtain ⟨τ, hτ, hag⟩ := hrep σ
  have hg : ∀ w ∈ T, galU σ w = galU τ w := fun w hw =>
    Units.ext (Matrix.ext fun i j => hag _ (hT w hw i j))
  have e' : galU τ u * u⁻¹ = galU τ v * v⁻¹ := congrFun e ⟨τ, hτ⟩
  change ((galU σ (v⁻¹ * u) : GLF k n) : MF k n) = _
  congr 1
  rw [map_mul, map_inv, hg u hu, hg v hv]
  calc (galU τ v)⁻¹ * galU τ u = v⁻¹ * ((galU τ v * v⁻¹)⁻¹ * (galU τ u * u⁻¹)) * u := by group
    _ = v⁻¹ * u := by rw [e']; group

end Gal

/-! ### The cover group inside the enveloping algebra -/

section Env

variable {k : Type} [Field k] [CharZero k] {D m : ℕ} {c : Bracket D k}
  {ρ : Vec D k →ₗ[k] Mat m k}

variable (ρ) in
/-- The generators of the enveloping algebra. -/
abbrev gens : Set (MF k m) := Set.range (extL ρ (AlgebraicClosure k))

theorem extL_mem_gens (x : Vec D (AlgebraicClosure k)) :
    extL ρ _ x ∈ Algebra.adjoin (AlgebraicClosure k) (gens ρ) :=
  Algebra.subset_adjoin ⟨x, rfl⟩

theorem nilExp_mem {A : Subalgebra (AlgebraicClosure k) (MF k m)} {X : MF k m} (hX : X ∈ A) :
    nilExp X ∈ A := sum_mem fun _ _ => A.smul_mem (pow_mem hX _) _

theorem mem_env_of_mem_coverGroup {u : GLF k m} (hu : u ∈ coverGroup ρ) :
    (u : MF k m) ∈ Algebra.adjoin (AlgebraicClosure k) (gens ρ) := by
  suffices h : (u : MF k m) ∈ Algebra.adjoin (AlgebraicClosure k) (gens ρ) ∧
      ((u⁻¹ : GLF k m) : MF k m) ∈ Algebra.adjoin (AlgebraicClosure k) (gens ρ) from h.1
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨x, hx, e⟩ := hu
    have h1 := extL_mem_gens (ρ := ρ) x
    refine ⟨e ▸ nilExp_mem h1, ?_⟩
    have : ((u⁻¹ : GLF k m) : MF k m) = nilExp (extL ρ _ (-x)) := by
      obtain rfl : u = expU hx := Units.ext (e.trans (nilExp_eq hx))
      rw [map_neg, extL_apply, nilExp_eq hx.neg]; rfl
    rw [this]; exact nilExp_mem (extL_mem_gens _)
  | one => exact ⟨one_mem _, one_mem _⟩
  | mul u v _ _ h1 h2 => exact ⟨mul_mem h1.1 h2.1, by rw [_root_.mul_inv_rev]; exact mul_mem h2.2 h1.2⟩
  | inv u _ h => exact ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem det_blk_of_mem_coverGroup {f : Frame (AlgebraicClosure k) m} (hf : f.Good (gens ρ))
    {u : GLF k m} (hu : u ∈ coverGroup ρ) : (f.blk u).det = 1 := by
  have hmul : ∀ u ∈ coverGroup ρ, ∀ v : GLF k m,
      (f.blk (u * v : GLF k m)).det = (f.blk u).det * (f.blk v).det := fun u hu v => by
    rw [Units.val_mul, (hf.pres' (mem_env_of_mem_coverGroup hu)).blk_mul, det_mul]
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨x, hx, e⟩ := hu
    have hp : f.Pres (extendRep ρ _ x) := hf.pres _ ⟨x, rfl⟩
    rw [e, nilExp]
    simp only [Frame.blk_sum, Frame.blk_smul, hp.blk_pow]
    have hn := hp.isNilpotent hx
    rw [show ∑ i ∈ range (m + 1), ((i.factorial : AlgebraicClosure k)⁻¹) • f.blk
      (extendRep ρ _ x) ^ i = 1 + f.blk (extendRep ρ _ x) * ∑ i ∈ range m,
        (((i + 1).factorial : AlgebraicClosure k)⁻¹) • f.blk (extendRep ρ _ x) ^ i by
      rw [sum_range_succ', add_comm, mul_sum]; simp [pow_succ']]
    exact det_one_add_of_isNilpotent (Commute.isNilpotent_mul_right
      (Commute.sum_right _ _ _ fun i _ => ((Commute.refl _).pow_right i).smul_right _) hn)
  | one => rw [Units.val_one, Frame.blk_one, det_one]
  | mul u v hu _ h1 h2 => rw [hmul u hu, h1, h2, one_mul]
  | inv u hu h =>
    have := hmul u hu u⁻¹
    rwa [mul_inv_cancel, h, one_mul, Units.val_one, Frame.blk_one, det_one, eq_comm] at this

theorem exists_frames_cover (hc : IsSemisimple c) (hρ : IsFaithfulRep c ρ) :
    ∃ (q : ℕ) (f : Fin q → Frame (AlgebraicClosure k) m), ∑ i, (f i).pr = 1 ∧
      ∀ i, (f i).Good (gens ρ) :=
  exists_frames fun W hW =>
    let ⟨P, h1, h2, h3⟩ := exists_proj_extL hc hρ W fun x => hW _ ⟨x, rfl⟩
    ⟨P, h1, h2, by rintro _ ⟨x, rfl⟩; exact h3 x⟩

/-- The kernel of the adjoint action is finite. -/
theorem finite_center (hc : IsSemisimple c) (hρ : IsFaithfulRep c ρ) :
    {z : GLF k m | z ∈ coverGroup ρ ∧ Acts ρ z 1}.Finite := by
  classical
  obtain ⟨q, f, hf, hg⟩ := exists_frames_cover hc hρ
  have hsc : ∀ z : {z : GLF k m | z ∈ coverGroup ρ ∧ Acts ρ z 1}, ∀ i, ∃ a : AlgebraicClosure k,
      a ^ (f i).r = 1 ∧ (f i).blk (z : GLF k m) = a • 1 := fun z i => by
    obtain ⟨a, ha⟩ := (hg i).scalar ((hg i).pres' (mem_env_of_mem_coverGroup z.2.1))
      (by rintro _ ⟨x, rfl⟩; have := z.2.2 x; rw [one_mulVec, eq_comm, cju_eq_self] at this
          exact this)
    refine ⟨a, ?_, ha⟩
    have := det_blk_of_mem_coverGroup (hg i) z.2.1
    rwa [ha, det_smul, det_one, mul_one, Fintype.card_fin] at this
  choose a ha ha' using hsc
  let R : Set (Fin q → AlgebraicClosure k) := Set.pi Set.univ fun i =>
    ((Polynomial.nthRoots (f i).r (1 : AlgebraicClosure k)).toFinset : Set _)
  have hR : R.Finite := Set.Finite.pi fun i => finite_toSet _
  have := hR.to_subtype
  refine Finite.of_injective (β := R) (fun z => ⟨a z, fun i _ =>
    Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots (f i).pos).2 (ha z i))⟩) fun z w e => ?_
  have e' : a z = a w := congrArg Subtype.val e
  refine Subtype.ext (Units.ext ?_)
  rw [eq_sum_frames hf fun i => (hg i).pres' (mem_env_of_mem_coverGroup z.2.1),
    eq_sum_frames hf fun i => (hg i).pres' (mem_env_of_mem_coverGroup w.2.1)]
  simp only [ha', e']

theorem gal_extL (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (x : Vec D (AlgebraicClosure k)) : (extL ρ _ x).map σ = extL ρ _ (σ ∘ x) := by
  ext a b
  simp [extL_apply, extendRep, Matrix.sum_apply]

theorem galU_mem (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) {u : GLF k m}
    (hu : u ∈ coverGroup ρ) : galU σ u ∈ coverGroup ρ := by
  have : coverGroup ρ ≤ (coverGroup ρ).comap (galU σ) := (Subgroup.closure_le _).2 <| by
    rintro u ⟨x, hx, e⟩
    let φ : MF k m →+* MF k m := (σ : AlgebraicClosure k →+* AlgebraicClosure k).mapMatrix
    have hx' : IsNilpotent (extL ρ _ x) := hx
    refine Subgroup.subset_closure ⟨σ ∘ x, ?_, ?_⟩
    · rw [← extL_apply, ← gal_extL]; exact hx'.map φ
    · change φ u = _
      rw [e, ← extL_apply, ← extL_apply, ← gal_extL, nilExp_eq hx']
      change _ = nilExp (φ _)
      rw [nilExp_eq (hx'.map φ)]
      exact hx'.map_exp φ
  exact this hu

theorem Acts.gal (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) {u : GLF k m}
    {g : Mat D k} (h : Acts ρ u (up g)) : Acts ρ (galU σ u) (up g) := fun x => by
  let y : Vec D (AlgebraicClosure k) := σ.symm ∘ x
  have hy : σ ∘ y = x := funext fun i => σ.apply_symm_apply _
  have h1 : σ ∘ (up g *ᵥ y) = up g *ᵥ x := by
    rw [← hy]
    conv_rhs => rw [← gal_up σ g]
    exact funext fun i => (σ : AlgebraicClosure k →+* AlgebraicClosure k).map_mulVec _ _ i
  have h2 : (extL ρ _ y).map σ = extL ρ _ x := by rw [gal_extL, hy]
  rw [← h1, ← gal_extL, h, ← h2]
  simp only [cju, Matrix.map_mul]; rfl

end Env

end

end LieArith
