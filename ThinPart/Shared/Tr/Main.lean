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

public import ThinPart.Shared.Tr.Rl

@[expose] public section

set_option linter.all false

/-!
# Polynomial transfer from the cover to any representation

`exists_transfer`: for a cover representation `P` containing a highest weight vector of each
fundamental weight and any faithful representation `σ` of the same Lie algebra over an
algebraically closed field of characteristic zero, there is a homomorphism
`Φ : P.G0 →* (Mat m F)ˣ` sending root group elements to the corresponding exponentials, acting
on `σ` as the adjoint image, and given by fixed polynomials in the entries of the first matrix.
`exists_cover_transfer` specializes this to `coverGroup ρ`.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tr

open Module Finset Matrix ThinPart LieArith LieArith.Cv

noncomputable section

variable {X : Dat} {F : Type} [Field F] [CharZero F] (P : Rep X F)

/-- A combinatorial criterion: each fundamental weight is the weight of a coordinate from
which no simple root leads up. -/
theorem fund_of_wt (h : ∀ j, ∃ a, X.wt a = Pi.single j 1 ∧
    ∀ b i, X.wt b ≠ X.wt a + fw X.S (X.S.A (X.S.s i))) : Fund P := fun j => by
  obtain ⟨a, ha, hb⟩ := h j
  refine ⟨Pi.single a 1, fun e => by simpa using congrFun e a, fun l => ?_, fun i => ?_⟩
  · change P.τ (P.R.cart _) *ᵥ _ = _
    rw [P.diag, ← ha]
    ext b; rw [mulVec_diagonal]; by_cases e : b = a <;> simp [e]
  · change P.τ (P.R.e _) *ᵥ _ = 0
    ext b
    rw [mulVec_single_one]
    by_contra h0
    exact hb b i (P.shift h0)

/-- Evaluation of a polynomial at the entries of a matrix. -/
def evM {n : ℕ} (q : MvPolynomial (Fin n × Fin n) F) (A : Mat n F) : F :=
  MvPolynomial.eval (fun p => A p.1 p.2) q

variable {P}

theorem exists_poly {f : P.G0 → F} (hf : f ∈ pol P) :
    ∃ q : MvPolynomial (Fin X.n × Fin X.n) F, ∀ g : P.G0,
      f g = evM q ((g : Pr X F).1 : Mat X.n F) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨i, j, rfl⟩ := hf
    exact ⟨MvPolynomial.X (i, j), fun g => by simp [evM]⟩
  | algebraMap r => exact ⟨MvPolynomial.C r, fun g => by simp [evM]⟩
  | add _ _ _ _ h h' =>
    obtain ⟨q, hq⟩ := h; obtain ⟨q', hq'⟩ := h'
    exact ⟨q + q', fun g => by simp [evM] at *; simp [hq, hq']⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨q, hq⟩ := h; obtain ⟨q', hq'⟩ := h'
    exact ⟨q * q', fun g => by simp [evM] at *; simp [hq, hq']⟩

variable {m : ℕ} {σ : Vec X.D F →ₗ[F] Mat m F}
  {hσ : ∀ x y, σ (br P.c x y) = σ x * σ y - σ y * σ x}

theorem nil_σ (hσ : ∀ x y, σ (br P.c x y) = σ x * σ y - σ y * σ x) (i : Fin X.S.m) (t : F) :
    IsNilpotent (σ (t • P.R.e i)) := by
  rw [map_smul]
  exact LieOf.isNilpotent_toLin_iff.1 (by rw [map_smul]; exact nil_e' P (Md.ofMat σ hσ) i t)

/-- The realization as a homomorphism to `GL_m`. -/
def Rl.hom (R : Rl P (Md.ofMat σ hσ)) : P.G0 →* (Mat m F)ˣ :=
  (Units.map (toLinAlgEquiv' (R := F) (n := Fin m)).symm.toMonoidHom).comp R.Φ.toHomUnits

theorem Rl.hom_apply (R : Rl P (Md.ofMat σ hσ)) (g : P.G0) :
    (R.hom g : Mat m F) = toLinAlgEquiv'.symm (R.Φ g) := rfl

theorem Rl.hom_xg (R : Rl P (Md.ofMat σ hσ)) (i : Fin X.S.m) (t : F) :
    R.hom (xg P i t) = ex (σ (t • P.R.e i)) := Units.ext (by
  rw [hom_apply, R.xr, coe_ex (nil_σ hσ i t), nilExp_eq (nil_σ hσ i t),
    AlgEquiv.symm_apply_eq, ← exp_toLin (nil_σ hσ i t), map_smul, map_smul]; rfl)

theorem Rl.hom_act (R : Rl P (Md.ofMat σ hσ)) (hi : Function.Injective σ) (g : P.G0)
    (x : Vec X.D F) : σ (ac g x) = cju (R.hom g) (σ x) := by
  refine g0_ind P (p := fun g => ∀ x, σ (ac g x) = cju (R.hom g) (σ x))
    (fun x => by simp [cju]) (fun g h hg hh x => ?_) (fun i t x => ?_) g x
  · rw [Subgroup.coe_mul, ac_mul, hg, hh, map_mul, cju_mul_left]
  · have hn := nil_σ hσ i t
    have hn' := (Rep.nil_e (P := P) i).smul t
    rw [hom_xg, ex, dif_pos hn, ← (exp_adj hi hσ hn).2, ← nilExp_eq hn'.ad, ← Rep.coe_E_snd hn']
    rfl

theorem Rl.hom_pf (R : Rl P (Md.ofMat σ hσ)) : InA (pol P) fun g => (R.hom g : Mat m F) :=
  fun i j => (R.pf.map (Matrix.entryLinearMap F F i j ∘ₗ
    (toLinAlgEquiv' (R := F) (n := Fin m)).symm.toLinearMap)).mem

theorem Rl.hom_poly (R : Rl P (Md.ofMat σ hσ)) :
    ∃ q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin X.n × Fin X.n) F), ∀ g : P.G0,
      (R.hom g : Mat m F) = q.map fun q => evM q ((g : Pr X F).1 : Mat X.n F) := by
  choose q hq using R.hom_pf |> fun h i j => exists_poly (h i j)
  exact ⟨Matrix.of q, fun g => Matrix.ext fun i j => hq i j g⟩

/-- Uniqueness of the transfer. -/
theorem hom_unique {Φ Φ' : P.G0 →* (Mat m F)ˣ}
    (h : ∀ i t, (Φ (xg P i t) : Mat m F) = nilExp (σ (t • P.R.e i)))
    (h' : ∀ i t, (Φ' (xg P i t) : Mat m F) = nilExp (σ (t • P.R.e i))) : Φ = Φ' :=
  MonoidHom.ext fun g => g0_ind P (p := fun g => Φ g = Φ' g) (by simp)
    (fun g h a b => by rw [map_mul, map_mul, a, b])
    (fun i t => Units.ext ((h i t).trans (h' i t).symm)) g

/-- The properties of a transfer. -/
structure IsTr (σ : Vec X.D F →ₗ[F] Mat m F) (Φ : P.G0 →* (Mat m F)ˣ) : Prop where
  xr : ∀ i t, (Φ (xg P i t) : Mat m F) = nilExp (σ (t • P.R.e i))
  act : ∀ (g : P.G0) x, σ (ac g x) = cju (Φ g) (σ x)
  poly : ∃ q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin X.n × Fin X.n) F), ∀ g : P.G0,
    (Φ g : Mat m F) = q.map fun q => evM q ((g : Pr X F).1 : Mat X.n F)

theorem IsTr.mem {Φ : P.G0 →* (Mat m F)ˣ} (h : IsTr σ Φ)
    (hσ : ∀ x y, σ (br P.c x y) = σ x * σ y - σ y * σ x) {K : Subgroup (Mat m F)ˣ}
    (hK : ∀ x (u : (Mat m F)ˣ), IsNilpotent (σ x) → (u : Mat m F) = nilExp (σ x) → u ∈ K)
    (g : P.G0) : Φ g ∈ K :=
  g0_ind P (p := fun g => Φ g ∈ K) (by simp) (fun g h a b => by rw [map_mul]; exact mul_mem a b)
    (fun i t => hK _ _ (nil_σ hσ i t) (h.xr i t)) g

/-- The transfer intertwines conjugates of root vectors. -/
theorem IsTr.conj {Φ : P.G0 →* (Mat m F)ˣ} (h : IsTr σ Φ) (g : P.G0) (i : Fin X.S.m) (t : F) :
    (Φ (g * xg P i t * g⁻¹) : Mat m F) = nilExp (σ (ac g (t • P.R.e i))) := by
  rw [h.act, ← cju_nilExp, ← h.xr, map_mul, map_mul, map_inv]; rfl

/-- **Transfer to an arbitrary faithful representation.** -/
theorem exists_transfer [IsAlgClosed F] (hS' : Sgn X.S) (hF : Fund P)
    (hσ : IsFaithfulRep P.c σ) : ∃ Φ : P.G0 →* (Mat m F)ˣ, IsTr σ Φ := by
  obtain ⟨R⟩ := nonempty_rl (M := Md.ofMat σ hσ.2) hS' hF
  exact ⟨R.hom, fun i t => by rw [R.hom_xg, coe_ex (nil_σ hσ.2 i t)], R.hom_act hσ.1, R.hom_poly⟩

/-! ### The cover group of the statement -/

section Cover
variable {k : Type} [Field k] [CharZero k] {c : Bracket X.D k} {ρ : Vec X.D k →ₗ[k] Mat m k}
  {Q : Rep X (AlgebraicClosure k)}

/-- **Transfer into `coverGroup ρ`.** `B` carries the coordinates of `Q` to those of `ρ`. -/
theorem exists_cover_transfer (hS' : Sgn X.S) (hF : Fund Q) (hρ : IsFaithfulRep c ρ)
    (B : (Mat X.D (AlgebraicClosure k))ˣ)
    (hB : ∀ x y, (B : Mat X.D (AlgebraicClosure k)) *ᵥ br Q.c x y =
      br (c.map (algebraMap k _)) ((B : Mat X.D (AlgebraicClosure k)) *ᵥ x)
        ((B : Mat X.D (AlgebraicClosure k)) *ᵥ y)) :
    ∃ Φ : Q.G0 →* GL (Fin m) (AlgebraicClosure k),
      IsTr (extL ρ _ ∘ₗ (B : Mat X.D (AlgebraicClosure k)).mulVecLin) Φ ∧
      (∀ g, Φ g ∈ coverGroup ρ) ∧
      ∀ g : Q.G0, Acts ρ (Φ g) (cju B ((g.1.2 : (Mat X.D (AlgebraicClosure k))ˣ) :
        Mat X.D (AlgebraicClosure k))) := by
  have hBi : Function.Injective (B : Mat X.D (AlgebraicClosure k)).mulVec := fun x y e => by
    have := congrArg (((B⁻¹ : (Mat X.D (AlgebraicClosure k))ˣ) : Mat X.D _) *ᵥ ·) e
    simpa [mulVec_mulVec] using this
  have hf : IsFaithfulRep Q.c (extL ρ _ ∘ₗ (B : Mat X.D (AlgebraicClosure k)).mulVecLin) :=
    ⟨(extL_injective _ hρ.1).comp hBi, fun x y => by
      simp only [LinearMap.comp_apply, mulVecLin_apply, hB, extL_br _ hρ]⟩
  obtain ⟨Φ, h⟩ := exists_transfer hS' hF hf
  refine ⟨Φ, h, h.mem hf.2 fun x u hx e => Subgroup.subset_closure ⟨_, hx, e⟩, fun g x => ?_⟩
  have := h.act g (((B⁻¹ : (Mat X.D (AlgebraicClosure k))ˣ) : Mat X.D _) *ᵥ x)
  simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, Units.mul_inv,
    one_mulVec] at this
  rw [← this, cju, ac, mulVec_mulVec, mulVec_mulVec, mul_assoc]

end Cover

end

end Shared.Tr
