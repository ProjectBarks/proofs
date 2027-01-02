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

public import Mathlib

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix

noncomputable section

/-! # An auxiliary lattice carrying the cokernel of an integer matrix

For an integer matrix `C` of determinant `e > 0` and a group acting on `ℤ^r` and preserving
`C ℤ^r`, we build a signed permutation lattice `W` indexed by the pairs `{χ, -χ}` of nonzero
characters of `ℤ^r / C ℤ^r`, and an equivariant embedding of this cokernel into `W/eW`. -/

variable {r e : ℕ}

/-- Reduction modulo `e`. -/
def red (e : ℕ) (z : Fin r → ℤ) : Fin r → ZMod e := fun j => z j

/-- Reduction of a matrix modulo `e`. -/
def redM (e : ℕ) {q : ℕ} (M : Matrix (Fin q) (Fin r) ℤ) : Matrix (Fin q) (Fin r) (ZMod e) :=
  M.map (Int.castRingHom (ZMod e))

theorem red_mulVec {q : ℕ} (M : Matrix (Fin q) (Fin r) ℤ) (z : Fin r → ℤ) :
    red e (M *ᵥ z) = redM e M *ᵥ red e z :=
  funext fun i => (Int.castRingHom (ZMod e)).map_mulVec M z i

theorem red_vecMul {q : ℕ} (M : Matrix (Fin q) (Fin r) ℤ) (z : Fin q → ℤ) :
    red e (z ᵥ* M) = red e z ᵥ* redM e M :=
  funext fun i => (Int.castRingHom (ZMod e)).map_vecMul M z i

theorem red_dot (v z : Fin r → ℤ) : ((v ⬝ᵥ z : ℤ) : ZMod e) = red e v ⬝ᵥ red e z :=
  (Int.castRingHom (ZMod e)).map_dotProduct v z

theorem red_eq_zero {z : Fin r → ℤ} : red e z = 0 ↔ ∃ w, z = (e : ℤ) • w := by
  simp only [funext_iff, red, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Pi.smul_apply,
    smul_eq_mul]
  exact Classical.skolem

theorem red_smul (z : Fin r → ℤ) : red e ((e : ℤ) • z) = 0 := red_eq_zero.2 ⟨z, rfl⟩

/-- An integer lift. -/
def lift (χ : Fin r → ZMod e) : Fin r → ℤ := fun j => (χ j).val

theorem red_lift [NeZero e] (χ : Fin r → ZMod e) : red e (lift χ) = χ :=
  funext fun j => by simp [red, lift]

/-- `χ` is a character of the cokernel of `C`. -/
def IsCh (C : Matrix (Fin r) (Fin r) ℤ) (χ : Fin r → ZMod e) : Prop := χ ᵥ* redM e C = 0

variable {C : Matrix (Fin r) (Fin r) ℤ}

theorem isCh_iff {χ : Fin r → ZMod e} : IsCh C χ ↔ ∀ w, χ ⬝ᵥ red e (C *ᵥ w) = 0 := by
  simp only [red_mulVec, dotProduct_mulVec]
  refine ⟨fun h w => by rw [h, zero_dotProduct], fun h => funext fun j => ?_⟩
  have := h (Pi.single j 1)
  have e1 : red e (Pi.single j 1 : Fin r → ℤ) = Pi.single j 1 := funext fun i => by
    by_cases hi : i = j <;> simp [red, hi]
  rwa [e1, dotProduct_single_one] at this

theorem IsCh.neg {χ : Fin r → ZMod e} (h : IsCh C χ) : IsCh C (-χ) := by
  rw [IsCh, neg_vecMul, h, neg_zero]

theorem isCh_adj (he : C.det = e) (v : Fin r → ℤ) : IsCh C (red e (v ᵥ* C.adjugate)) := by
  rw [IsCh, ← red_vecMul, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, he, red_smul]

/-- The characters separate the cokernel. -/
theorem exists_mulVec_of_isCh (he : C.det = e) (h0 : e ≠ 0) {z : Fin r → ℤ}
    (h : ∀ χ : Fin r → ZMod e, IsCh C χ → χ ⬝ᵥ red e z = 0) : ∃ w, C *ᵥ w = z := by
  obtain ⟨w, hw⟩ := (red_eq_zero (e := e) (z := C.adjugate *ᵥ z)).1 (funext fun i => by
    change ((C.adjugate i ⬝ᵥ z : ℤ) : ZMod e) = 0
    rw [red_dot]
    refine h _ ?_
    have := isCh_adj he (Pi.single i 1)
    rwa [single_one_vecMul] at this)
  refine ⟨w, funext fun i => mul_left_cancel₀ (show (e : ℤ) ≠ 0 by exact_mod_cast h0) ?_⟩
  have := congrArg (C *ᵥ ·) hw
  simp only [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul, he] at this
  exact (congrFun this i).symm

/-- There are at most `e` characters. -/
theorem card_isCh_le (he : C.det = e) (h0 : e ≠ 0) [NeZero e] [DecidablePred (IsCh (e := e) C)] :
    (univ.filter (IsCh (e := e) C)).card ≤ e := by
  have hinj : Function.Injective Cᵀ.mulVecLin := fun v w h => by
    have := congrArg (Cᵀ.adjugate *ᵥ ·) h
    simp only [mulVecLin_apply, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      det_transpose, he] at this
    exact funext fun j => mul_left_cancel₀ (show (e : ℤ) ≠ 0 by exact_mod_cast h0) (congrFun this j)
  let N := LinearMap.range Cᵀ.mulVecLin
  let E := (LinearEquiv.ofInjective _ hinj).toAddEquiv
  have hN : Nat.card ((Fin r → ℤ) ⧸ N) = e := by
    rw [← Submodule.natAbs_det_equiv N E]
    have : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (E : (Fin r → ℤ) →+ N) = toLin' Cᵀ :=
      LinearMap.ext fun _ => rfl
    rw [this, LinearMap.det_toLin', det_transpose, he, Int.natAbs_natCast]
  have : Finite ((Fin r → ℤ) ⧸ N) := Nat.finite_of_card_ne_zero (hN ▸ h0)
  let F : (Fin r → ℤ) ⧸ N → Fin r → ZMod e :=
    N.liftQ (f := (show (Fin r → ℤ) →ₗ[ℤ] (Fin r → ZMod e) from
      { toFun := fun v => red e (v ᵥ* C.adjugate)
        map_add' := fun v w => funext fun j => by simp [red, add_vecMul]
        map_smul' := fun a v => funext fun j => by
          change ((((a • v) ᵥ* C.adjugate) j : ℤ) : ZMod e) = a • red e (v ᵥ* C.adjugate) j
          rw [smul_vecMul]; simp [red] })) (by
      rintro _ ⟨v, rfl⟩
      change red e ((Cᵀ *ᵥ v) ᵥ* C.adjugate) = 0
      rw [mulVec_transpose, vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, he, red_smul])
  refine le_trans ?_ hN.le
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_surjective (fun x => ⟨F x, ?_⟩) ?_
  · obtain ⟨v, rfl⟩ := N.mkQ_surjective x
    exact isCh_adj he v
  · rintro ⟨χ, hχ⟩
    rw [IsCh, ← red_lift χ, ← red_vecMul] at hχ
    obtain ⟨u, hu⟩ := red_eq_zero.1 hχ
    refine ⟨N.mkQ u, Subtype.ext ?_⟩
    change red e (u ᵥ* C.adjugate) = χ
    have : u ᵥ* C.adjugate = lift χ := funext fun j =>
      mul_left_cancel₀ (show (e : ℤ) ≠ 0 by exact_mod_cast h0) (by
        have := congrArg (· ᵥ* C.adjugate) hu
        simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, smul_vecMul, he] at this
        exact (congrFun this j).symm)
    rw [this, red_lift]

/-! ### Representatives of pairs -/

/-- A numbering of the vectors modulo `e`. -/
def num [NeZero e] (χ : Fin r → ZMod e) : ℕ := Fintype.equivFin _ χ

theorem num_inj [NeZero e] : Function.Injective (num (r := r) (e := e)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

/-- The representative of `{χ, -χ}`. -/
def rep [NeZero e] (χ : Fin r → ZMod e) : Fin r → ZMod e := if num χ ≤ num (-χ) then χ else -χ

/-- The sign relating `χ` to its representative. -/
def sgn [NeZero e] (χ : Fin r → ZMod e) : ℤ := if num χ ≤ num (-χ) then 1 else -1

variable [NeZero e]

theorem rep_neg (χ : Fin r → ZMod e) : rep (-χ) = rep χ := by
  unfold rep; rw [neg_neg]
  rcases lt_trichotomy (num χ) (num (-χ)) with h | h | h
  · simp [h.le, not_le.2 h]
  · rw [← num_inj h]
  · simp [h.le, not_le.2 h]

theorem rep_cases (χ : Fin r → ZMod e) : (rep χ = χ ∧ sgn χ = 1) ∨ (rep χ = -χ ∧ sgn χ = -1) := by
  unfold rep sgn; split_ifs <;> simp

theorem rep_rep (χ : Fin r → ZMod e) : rep (rep χ) = rep χ := by
  rcases rep_cases χ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [h, (rep_neg χ).trans h]

theorem sgn_dot (χ z : Fin r → ZMod e) : (sgn χ : ZMod e) * (rep χ ⬝ᵥ z) = χ ⬝ᵥ z := by
  rcases rep_cases χ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> simp

theorem sgn_neg {χ : Fin r → ZMod e} (h : χ ≠ -χ) : sgn (-χ) = -sgn χ := by
  unfold sgn; rw [neg_neg]
  rcases lt_or_gt_of_ne (num_inj.ne h) with h | h <;> simp [h.le, not_le.2 h]

/-- The representatives of the pairs of nonzero characters. -/
abbrev Rep (C : Matrix (Fin r) (Fin r) ℤ) (e : ℕ) [NeZero e] : Type :=
  {χ : Fin r → ZMod e // IsCh C χ ∧ χ ≠ 0 ∧ rep χ = χ}

instance : Fintype (Rep C e) := open Classical in Fintype.ofFinite _

theorem card_rep_lt (he : C.det = e) (h : e ≤ r ∨ (e = r + 1 ∧ ∃ χ : Fin r → ZMod e, IsCh C χ ∧
    χ ≠ -χ)) : Fintype.card (Rep C e) < r := by
  classical
  have h1 := card_isCh_le he (NeZero.ne e)
  let A := univ.filter (IsCh (e := e) C)
  have h0 : (0 : Fin r → ZMod e) ∈ A := by simp [A, IsCh]
  have h2 : (A.erase 0).card + 1 = A.card := card_erase_add_one h0
  have h3 : Fintype.card (Rep C e) = ((A.erase 0).filter fun χ => rep χ = χ).card := by
    rw [Fintype.card_subtype]; congr 1; ext χ; simp [A, and_assoc, and_comm, and_left_comm]
  have h4 := card_filter_le (A.erase 0) fun χ => rep χ = χ
  change A.card ≤ e at h1
  rcases h with h | ⟨rfl', χ, hχ, hne⟩
  · omega
  · have : ∃ ψ : Fin r → ZMod e, ψ ∈ A.erase 0 ∧ ¬ rep ψ = ψ := by
      have hz : χ ≠ 0 := by rintro rfl; simp at hne
      rcases rep_cases χ with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨-χ, mem_erase.2 ⟨neg_ne_zero.2 hz, mem_filter.2 ⟨mem_univ _, hχ.neg⟩⟩, by rw [rep_neg, h]; exact hne⟩
      · exact ⟨χ, mem_erase.2 ⟨hz, mem_filter.2 ⟨mem_univ _, hχ⟩⟩, by rw [h]; exact hne.symm⟩
    have := card_lt_card (filter_ssubset.2 this)
    omega

/-! ### The lattice -/

/-- An auxiliary lattice for the cokernel of `C` under the action `M`. -/
structure AuxW {Γ : Type} [Group Γ] (C : Matrix (Fin r) (Fin r) ℤ)
    (M : Γ →* Matrix (Fin r) (Fin r) ℤ) (e : ℕ) where
  q : ℕ
  lt : q < r
  σ : Γ →* Matrix (Fin q) (Fin q) ℤ
  Φ : Matrix (Fin q) (Fin r) ℤ
  ker : ∀ z, (∀ j, (e : ℤ) ∣ (Φ *ᵥ z) j) → ∃ w, C *ᵥ w = z
  equivar : ∀ g z j, (e : ℤ) ∣ (Φ *ᵥ (M g *ᵥ z) - σ g *ᵥ (Φ *ᵥ z)) j

section
variable {Γ : Type} [Group Γ] (M : Γ →* Matrix (Fin r) (Fin r) ℤ)
  (hM : ∀ g w, ∃ w', C *ᵥ w' = M g *ᵥ (C *ᵥ w))

/-- The pulled back character. -/
def pull (g : Γ) (χ : Fin r → ZMod e) : Fin r → ZMod e := χ ᵥ* redM e (M g)


theorem pull_mul (g h : Γ) (χ : Fin r → ZMod e) : pull M (g * h) χ = pull M h (pull M g χ) := by
  rw [pull, pull, pull, vecMul_vecMul, map_mul, redM, Matrix.map_mul]; rfl

theorem pull_one (χ : Fin r → ZMod e) : pull M 1 χ = χ := by
  rw [pull, map_one, redM, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one]

theorem pull_neg (g : Γ) (χ : Fin r → ZMod e) : pull M g (-χ) = -pull M g χ := neg_vecMul _ _

include hM in
/-- The representative of the pulled back character. -/
def nxt (g : Γ) (ρ : Rep C e) : Rep C e :=
  ⟨rep (pull M g ρ.1), by
    have h1 : IsCh C (pull M g ρ.1) := isCh_iff.2 fun w => by
      obtain ⟨w', hw'⟩ := hM g w
      rw [pull, ← dotProduct_mulVec, ← red_mulVec, ← hw']
      exact isCh_iff.1 ρ.2.1 w'
    have h2 : pull M g ρ.1 ≠ 0 := fun h => ρ.2.2.1 (by
      have := congrArg (pull M g⁻¹) h
      rwa [← pull_mul, mul_inv_cancel, pull_one, pull, zero_vecMul] at this)
    refine ⟨?_, ?_, rep_rep _⟩ <;> rcases rep_cases (pull M g ρ.1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    exacts [h1, h1.neg, h2, neg_ne_zero.2 h2]⟩

theorem nxt_mul (g h : Γ) (ρ : Rep C e) : nxt M hM (g * h) ρ = nxt M hM h (nxt M hM g ρ) := by
  refine Subtype.ext ?_
  simp only [nxt, pull_mul]
  rcases rep_cases (pull M g ρ.1) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
  rw [pull_neg, rep_neg]

theorem nxt_one (ρ : Rep C e) : nxt M hM 1 ρ = ρ :=
  Subtype.ext (by simp only [nxt, pull_one, ρ.2.2.2])

theorem sgn_mul (g h : Γ) (ρ : Rep C e) :
    sgn (pull M (g * h) ρ.1) = sgn (pull M g ρ.1) * sgn (pull M h (nxt M hM g ρ).1) := by
  simp only [nxt, pull_mul]
  rcases rep_cases (pull M g ρ.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [one_mul]
  · have : pull M g ρ.1 ≠ -pull M g ρ.1 := fun e => by
      unfold sgn at h2; rw [← e] at h2; simp at h2
    rw [pull_neg, sgn_neg fun e => this ?_]
    · ring
    · have := congrArg (pull M h⁻¹) e
      rwa [pull_neg, ← pull_mul, mul_inv_cancel, pull_one] at this

/-- The signed permutation matrix of `g`. -/
def sgnM (g : Γ) : Matrix (Rep C e) (Rep C e) ℤ :=
  Matrix.of fun ρ τ => if nxt M hM g ρ = τ then sgn (pull M g ρ.1) else 0

theorem sgnM_mul (e : ℕ) [NeZero e] (g h : Γ) : sgnM (e := e) M hM (g * h) = sgnM (e := e) M hM g * sgnM (e := e) M hM h := by
  ext ρ τ
  rw [Matrix.mul_apply, sum_eq_single (nxt M hM g ρ) (fun j _ hj => by simp [sgnM, Ne.symm hj])
    (by simp)]
  simp only [sgnM, of_apply, if_true, nxt_mul, sgn_mul M hM, mul_ite, mul_zero]

theorem sgnM_one (e : ℕ) [NeZero e] : sgnM (e := e) M hM 1 = 1 := by
  ext ρ τ
  have : sgn ρ.1 = 1 := by
    rcases rep_cases ρ.1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · have : ρ.1 = -ρ.1 := ρ.2.2.2.symm.trans h
      unfold sgn; rw [← this]; simp
  simp [sgnM, nxt_one, pull_one, this, Matrix.one_apply]

theorem sgnM_mulVec (g : Γ) (w : Rep C e → ℤ) (ρ : Rep C e) :
    (sgnM (e := e) M hM g *ᵥ w) ρ = sgn (pull M g ρ.1) * w (nxt M hM g ρ) := by
  simp [sgnM, mulVec, dotProduct]

include hM in
theorem nonempty_auxW (he : C.det = e) (hlt : Fintype.card (Rep C e) < r) :
    Nonempty (AuxW C M e) := by
  let f := Fintype.equivFin (Rep C e)
  let Φ : Matrix (Fin (Fintype.card (Rep C e))) (Fin r) ℤ := Matrix.of fun j => lift (f.symm j).1
  have hΦ : ∀ z j, ((Φ *ᵥ z) j : ZMod e) = (f.symm j).1 ⬝ᵥ red e z := fun z j => by
    change ((lift (f.symm j).1 ⬝ᵥ z : ℤ) : ZMod e) = _
    rw [red_dot, red_lift]
  refine ⟨⟨_, hlt, ⟨⟨fun g => (sgnM (e := e) M hM g).submatrix f.symm f.symm, ?_⟩, fun g h => ?_⟩, Φ,
    fun z hz => ?_, fun g z j => ?_⟩⟩
  · rw [sgnM_one]; simp
  · dsimp only; rw [sgnM_mul]; simp
  · refine exists_mulVec_of_isCh he (NeZero.ne e) fun χ hχ => ?_
    by_cases h0 : χ = 0
    · simp [h0]
    have h1 : IsCh C (rep χ) ∧ rep χ ≠ 0 ∧ rep (rep χ) = rep χ := by
      refine ⟨?_, ?_, rep_rep _⟩ <;> rcases rep_cases χ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      exacts [hχ, hχ.neg, h0, neg_ne_zero.2 h0]
    have := hΦ z (f ⟨_, h1⟩)
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hz _), Equiv.symm_apply_apply] at this
    rw [← sgn_dot, ← this, mul_zero]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Pi.sub_apply, Int.cast_sub, sub_eq_zero, hΦ,
      red_mulVec, dotProduct_mulVec]
    change pull M g (f.symm j).1 ⬝ᵥ red e z =
      (((sgnM (e := e) M hM g).submatrix f.symm f.symm *ᵥ (Φ *ᵥ z)) j : ZMod e)
    rw [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply, sgnM_mulVec, Int.cast_mul,
      Function.comp_apply, hΦ, Equiv.symm_apply_apply, ← sgn_dot (pull M g _)]
    rfl

end

end

end LieArith
