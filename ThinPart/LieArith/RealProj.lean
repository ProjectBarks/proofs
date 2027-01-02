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

public import ThinPart.LieArith.LieBasic

@[expose] public section

set_option linter.all false

/-!
# The realization of `M_D(k)` in `M_n(ℝ)` attached to a real projection

For `φ : k^D → ℝ^n` as in `ThinPart.IsRealProjection`, every `k`-linear endomorphism `a` of
`k^D` induces a real endomorphism `P.real a` of `ℝ^n`. This is a ring homomorphism, injective
when `n > 0`. Membership in `k`-subspaces descends along it, and a real ideal of `ℝ^n`
containing the image of `P.real a - 1` for some `a ≠ 1` is everything.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

variable {k : Type} [Field k] {D n : ℕ}

/-- `A` realizes `a` along `φ`. -/
def Realizes (φ : Vec D k →+ Vec n ℝ) (a : Mat D k) (A : Mat n ℝ) : Prop :=
  ∀ x, A *ᵥ φ x = φ (a *ᵥ x)

/-! ### Two-sided combinations of matrices -/

/-- Every matrix is a two-sided combination of a fixed nonzero matrix. -/
theorem exists_eq_sum_mul_mul {a : Mat D k} (ha : a ≠ 0) (b : Mat D k) :
    ∃ l r : Fin D × Fin D → Mat D k, b = ∑ p, l p * a * r p := by
  obtain ⟨i, j, hij⟩ : ∃ i j, a i j ≠ 0 := by
    by_contra! h; exact ha (Matrix.ext h)
  refine ⟨fun p => single p.1 i 1, fun p => single j p.2 ((a i j)⁻¹ * b p.1 p.2), ?_⟩
  simp only [single_mul_mul_single, one_mul, ← mul_assoc, mul_inv_cancel₀ hij]
  rw [Fintype.sum_prod_type]
  exact matrix_eq_sum_single b

/-- Every vector is the image of a fixed nonzero vector. -/
theorem exists_mulVec_eq {x : Vec D k} (hx : x ≠ 0) (y : Vec D k) :
    ∃ a : Mat D k, a *ᵥ x = y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  refine ⟨vecMulVec y (Pi.single j (x j)⁻¹), ?_⟩
  have hj' : x j ≠ 0 := hj
  ext i
  simp [mulVec, dotProduct, vecMulVec, Pi.single_apply, mul_assoc, hj']

/-- The trace, as a scalar matrix, is a two-sided combination. -/
theorem sum_single_mul_mul_single (a : Mat D k) :
    ∑ p : Fin D × Fin D, single p.1 p.2 (1 : k) * a * single p.2 p.1 1 = a.trace • 1 := by
  simp only [single_mul_mul_single, one_mul, mul_one]
  rw [Fintype.sum_prod_type, ← sum_single_one, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_single, smul_eq_mul, mul_one]
  exact (map_sum (singleAddMonoidHom i i) (fun j => a j j) _).symm

/-- Every linear form on matrices is a trace pairing. -/
theorem exists_eq_trace_mul (ℓ : Mat D k →ₗ[k] k) : ∃ m : Mat D k, ∀ a, ℓ a = (m * a).trace := by
  refine ⟨Matrix.of fun j i => ℓ (single i j 1), fun a => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single a]
  simp only [map_sum, trace, Matrix.diag, Matrix.mul_apply, of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

/-! ### The realization -/

/-- Data of a real projection of an absolutely simple Lie algebra. -/
structure Proj (ck : Bracket D k) (c : Bracket n ℝ) (φ : Vec D k →+ Vec n ℝ) : Prop where
  simple : IsAbsSimple ck
  br_eq : ∀ x y, φ (br ck x y) = br c (φ x) (φ y)
  span : Submodule.span ℝ (Set.range φ) = ⊤

theorem Proj.of_isRealProjection [NumberField k] {ck : Bracket D k} {c : Bracket n ℝ}
    {φ : Vec D k →+ Vec n ℝ} (hc : IsAbsSimple ck) (h : IsRealProjection ck c φ) :
    Proj ck c φ := by
  obtain ⟨n', c', ψ, -, -, -, h1, -, h2⟩ := h
  refine ⟨hc, h1, ?_⟩
  have := congrArg (Submodule.map (LinearMap.fst ℝ (Vec n ℝ) (Vec n' ℝ))) h2
  rwa [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 LinearMap.fst_surjective, ← Set.range_comp] at this

namespace Proj

variable {ck : Bracket D k} {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ} (P : Proj ck c φ)
include P

theorem ext {A B : Mat n ℝ} (h : ∀ x, A *ᵥ φ x = B *ᵥ φ x) : A = B :=
  toLin'.injective (LinearMap.ext_on_range P.span h : toLin' A = toLin' B)

theorem induction {p : Vec n ℝ → Prop} (h0 : ∀ x, p (φ x)) (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x + y)) (hs : ∀ (r : ℝ) x, p x → p (r • x)) (v : Vec n ℝ) :
    p v :=
  Submodule.span_induction (p := fun v _ => p v) (by rintro _ ⟨x, rfl⟩; exact h0 x) hz
    (fun x y _ _ => ha x y) (fun r x _ => hs r x) (P.span ▸ Submodule.mem_top)

theorem realizes_ad (x : Vec D k) : Realizes φ (ad ck x) (ad c (φ x)) := fun y => by
  rw [ad_mulVec, ad_mulVec, P.br_eq]

theorem exists_realizes (a : Mat D k) : ∃ A, Realizes φ a A := by
  let G : AddSubgroup (Mat D k) :=
    { carrier := {a | ∃ A, Realizes φ a A}
      zero_mem' := ⟨0, fun x => by simp⟩
      add_mem' := by
        rintro a b ⟨A, hA⟩ ⟨B, hB⟩
        exact ⟨A + B, fun x => by rw [add_mulVec, add_mulVec, map_add, hA, hB]⟩
      neg_mem' := by
        rintro a ⟨A, hA⟩
        exact ⟨-A, fun x => by rw [neg_mulVec, neg_mulVec, map_neg, hA]⟩ }
  have : AddSubgroup.closure (adWords ck) ≤ G := by
    refine (AddSubgroup.closure_le _).2 fun a ha => ?_
    change ∃ A, Realizes φ a A
    induction ha using Subsemigroup.closure_induction with
    | mem a ha => obtain ⟨x, rfl⟩ := ha; exact ⟨_, P.realizes_ad x⟩
    | mul a b _ _ ha hb =>
      obtain ⟨A, hA⟩ := ha; obtain ⟨B, hB⟩ := hb
      exact ⟨A * B, fun x => by rw [← mulVec_mulVec, ← mulVec_mulVec, hB, hA]⟩
  exact this (closure_adWords_eq_top P.simple ▸ AddSubgroup.mem_top a)

/-- The ring homomorphism `M_D(k) → M_n(ℝ)` induced by `φ`. -/
def real : Mat D k →+* Mat n ℝ where
  toFun a := (P.exists_realizes a).choose
  map_one' := P.ext fun x => by rw [(P.exists_realizes 1).choose_spec, one_mulVec, one_mulVec]
  map_mul' a b := P.ext fun x => by
    rw [(P.exists_realizes _).choose_spec, ← mulVec_mulVec, ← mulVec_mulVec,
      (P.exists_realizes b).choose_spec, (P.exists_realizes a).choose_spec]
  map_zero' := P.ext fun x => by rw [(P.exists_realizes 0).choose_spec]; simp
  map_add' a b := P.ext fun x => by
    rw [(P.exists_realizes _).choose_spec, add_mulVec, add_mulVec, map_add,
      (P.exists_realizes a).choose_spec, (P.exists_realizes b).choose_spec]

theorem real_mulVec (a : Mat D k) (x : Vec D k) : P.real a *ᵥ φ x = φ (a *ᵥ x) :=
  (P.exists_realizes a).choose_spec x

theorem real_eq {a : Mat D k} {A : Mat n ℝ} (h : Realizes φ a A) : P.real a = A :=
  P.ext fun x => by rw [P.real_mulVec, h]

theorem real_ad (x : Vec D k) : P.real (ad ck x) = ad c (φ x) := P.real_eq (P.realizes_ad x)

/-- Induction on matrices over `k` from adjoint operators. -/
theorem real_induction {p : Mat n ℝ → Prop} (had : ∀ x, p (ad c (φ x)))
    (hmul : ∀ A B, p A → p B → p (A * B)) (hz : p 0) (hadd : ∀ A B, p A → p B → p (A + B))
    (hneg : ∀ A, p A → p (-A)) (a : Mat D k) : p (P.real a) := by
  have ha : a ∈ AddSubgroup.closure (adWords ck) :=
    closure_adWords_eq_top P.simple ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    induction ha using Subsemigroup.closure_induction with
    | mem a ha => obtain ⟨x, rfl⟩ := ha; rw [P.real_ad]; exact had x
    | mul a b _ _ ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | zero => rwa [map_zero]
  | add a b _ _ ha hb => rw [map_add]; exact hadd _ _ ha hb
  | neg a _ ha => rw [map_neg]; exact hneg _ ha

/-- A real subspace stable under the adjoint operators is stable under all of `M_D(k)`. -/
theorem real_mulVec_mem {I : Submodule ℝ (Vec n ℝ)}
    (hI : ∀ x, ∀ v ∈ I, ad c (φ x) *ᵥ v ∈ I) (a : Mat D k) {v : Vec n ℝ} (hv : v ∈ I) :
    P.real a *ᵥ v ∈ I :=
  P.real_induction (p := fun A => ∀ v ∈ I, A *ᵥ v ∈ I) hI
    (fun A B hA hB v hv => by rw [← mulVec_mulVec]; exact hA _ (hB v hv))
    (fun v _ => by rw [zero_mulVec]; exact I.zero_mem)
    (fun A B hA hB v hv => by rw [add_mulVec]; exact I.add_mem (hA v hv) (hB v hv))
    (fun A hA v hv => by rw [neg_mulVec]; exact I.neg_mem (hA v hv)) a v hv

/-- A matrix commuting with the adjoint operators commutes with all of `M_D(k)`. -/
theorem commute_real {M : Mat n ℝ} (hM : ∀ x, Commute M (ad c (φ x))) (a : Mat D k) :
    Commute M (P.real a) :=
  P.real_induction (p := Commute M) hM (fun _ _ => Commute.mul_right) (Commute.zero_right _)
    (fun _ _ => Commute.add_right) (fun _ => Commute.neg_right) a

/-- The action of `k` on `ℝ^n`. -/
def scal : k →+* Mat n ℝ := P.real.comp (algebraMap k (Mat D k))

theorem scal_apply (r : k) : P.scal r = P.real (r • 1) := by
  rw [scal, RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]

theorem real_smul (r : k) (a : Mat D k) : P.real (r • a) = P.scal r * P.real a := by
  rw [scal_apply, ← map_mul, smul_mul_assoc, one_mul]

theorem commute_scal_real (r : k) (a : Mat D k) : Commute (P.scal r) (P.real a) := by
  rw [scal_apply]; exact Commute.map (by simp [Commute, SemiconjBy]) P.real

theorem commute_scal_ad (r : k) (v : Vec n ℝ) : Commute (P.scal r) (ad c v) := by
  refine P.induction (p := fun v => Commute (P.scal r) (ad c v)) (fun x => ?_) ?_ ?_ ?_ v
  · rw [← P.real_ad]; exact P.commute_scal_real r _
  · rw [ad_zero]; exact Commute.zero_right _
  · intro x y hx hy; rw [ad_add]; exact hx.add_right hy
  · intro s x hx; rw [ad_smul]; exact hx.smul_right s

/-! ### Injectivity -/

theorem injective (hn : 0 < n) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).2 fun x hx => ?_
  by_contra h0
  have : ∀ y, φ y = 0 := fun y => by
    obtain ⟨a, rfl⟩ := exists_mulVec_eq h0 y
    rw [← P.real_mulVec, hx, mulVec_zero]
  have h1 : (1 : Mat n ℝ) = 0 := P.ext fun y => by simp [this]
  have := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  simp at this

theorem real_injective (hn : 0 < n) : Function.Injective P.real := fun a b h =>
  toLin'.injective (LinearMap.ext fun x => P.injective hn (by
    simp only [toLin'_apply, ← P.real_mulVec, h]))

/-! ### Descent and irreducibility -/

/-- **Descent.** A matrix over `k` whose realization lies in the real span of the realization
of a `k`-subspace lies in that subspace. -/
theorem mem_of_real_mem (hn : 0 < n) {W : Submodule k (Mat D k)} {b : Mat D k}
    (hb : P.real b ∈ Submodule.span ℝ (P.real '' W)) : b ∈ W := by
  by_contra hnb
  obtain ⟨ℓ, hℓ, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnb inferInstance
  obtain ⟨m, hm⟩ := exists_eq_trace_mul ℓ
  let T : Mat n ℝ →ₗ[ℝ] Mat n ℝ := ∑ p : Fin D × Fin D,
    LinearMap.mulRight ℝ (P.real (single p.2 p.1 1)) ∘ₗ
      LinearMap.mulLeft ℝ (P.real (single p.1 p.2 1 * m))
  have hT : ∀ a, T (P.real a) = P.scal (ℓ a) := fun a => by
    rw [scal_apply, hm, ← sum_single_mul_mul_single, map_sum, LinearMap.sum_apply]
    simp [T, mul_assoc]
  have hle : Submodule.span ℝ (P.real '' W) ≤ LinearMap.ker T := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have : ℓ a ∈ W.map ℓ := ⟨a, ha, rfl⟩
    rw [hW, Submodule.mem_bot] at this
    simp [hT, this]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h3 := hle hb
  rw [LinearMap.mem_ker, hT] at h3
  exact hℓ ((map_eq_zero P.scal).1 h3)

/-- **Irreducibility.** If `a ≠ 1` and a real subspace stable under the adjoint operators
contains the image of `P.real a - 1`, it is everything. -/
theorem eq_top_of_sub_mem {I : Submodule ℝ (Vec n ℝ)}
    (hI : ∀ x, ∀ v ∈ I, ad c (φ x) *ᵥ v ∈ I) {a : Mat D k} (ha : a ≠ 1)
    (h : ∀ v, (P.real a - 1) *ᵥ v ∈ I) : I = ⊤ := by
  obtain ⟨l, r, e⟩ := exists_eq_sum_mul_mul (sub_ne_zero.2 ha) 1
  refine eq_top_iff.2 fun v _ => ?_
  have : v = P.real (∑ p, l p * (a - 1) * r p) *ᵥ v := by rw [← e, map_one, one_mulVec]
  rw [this, map_sum, sum_mulVec]
  refine sum_mem fun p _ => ?_
  rw [map_mul, map_mul, map_sub, map_one, ← mulVec_mulVec, ← mulVec_mulVec]
  exact P.real_mulVec_mem hI _ (h _)

theorem eq_top_of_isIdeal {I : Submodule ℝ (Vec n ℝ)} (hI : IsIdeal c I) {a : Mat D k}
    (ha : a ≠ 1) (h : ∀ v, P.real a *ᵥ v - v ∈ I) : I = ⊤ :=
  P.eq_top_of_sub_mem (fun x v hv => by rw [ad_mulVec]; exact hI _ v hv) ha
    fun v => by rw [sub_mulVec, one_mulVec]; exact h v

end Proj

end

end LieArith
