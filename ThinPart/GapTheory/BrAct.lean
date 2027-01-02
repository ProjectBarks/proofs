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

public import ThinPart.GapTheory.Homotopy
public import ThinPart.GapTheory.SelfAdj

@[expose] public section

set_option linter.all false

/-!
# The action of matrices on brackets
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom
open NormedSpace (exp)

variable {n : ℕ}

/-- Action in the output slot. -/
def sOut : Mat n ℝ →ₗ[ℝ] Bracket n ℝ →ₗ[ℝ] Bracket n ℝ :=
  LinearMap.mk₂ ℝ (fun A c i j l => ∑ m, A l m * c i j m)
    (fun A B c => by funext i j l; simp [add_mul, sum_add_distrib])
    (fun r A c => by funext i j l; simp [mul_sum, mul_assoc])
    (fun A c d => by funext i j l; simp [mul_add, sum_add_distrib])
    (fun r A c => by funext i j l; simp [mul_sum, mul_left_comm])

/-- Action in the first input slot. -/
def sIn1 : Mat n ℝ →ₗ[ℝ] Bracket n ℝ →ₗ[ℝ] Bracket n ℝ :=
  LinearMap.mk₂ ℝ (fun A c i j l => ∑ m, A m i * c m j l)
    (fun A B c => by funext i j l; simp [add_mul, sum_add_distrib])
    (fun r A c => by funext i j l; simp [mul_sum, mul_assoc])
    (fun A c d => by funext i j l; simp [mul_add, sum_add_distrib])
    (fun r A c => by funext i j l; simp [mul_sum, mul_left_comm])

/-- Action in the second input slot. -/
def sIn2 : Mat n ℝ →ₗ[ℝ] Bracket n ℝ →ₗ[ℝ] Bracket n ℝ :=
  LinearMap.mk₂ ℝ (fun A c i j l => ∑ m, A m j * c i m l)
    (fun A B c => by funext i j l; simp [add_mul, sum_add_distrib])
    (fun r A c => by funext i j l; simp [mul_sum, mul_assoc])
    (fun A c d => by funext i j l; simp [mul_add, sum_add_distrib])
    (fun r A c => by funext i j l; simp [mul_sum, mul_left_comm])

theorem sOut_apply (A : Mat n ℝ) (c : Bracket n ℝ) (i j l : Fin n) :
    sOut A c i j l = ∑ m, A l m * c i j m := rfl
theorem sIn1_apply (A : Mat n ℝ) (c : Bracket n ℝ) (i j l : Fin n) :
    sIn1 A c i j l = ∑ m, A m i * c m j l := rfl
theorem sIn2_apply (A : Mat n ℝ) (c : Bracket n ℝ) (i j l : Fin n) :
    sIn2 A c i j l = ∑ m, A m j * c i m l := rfl

theorem br_sOut (A : Mat n ℝ) (c : Bracket n ℝ) (x y : Vec n ℝ) :
    br (sOut A c) x y = A *ᵥ br c x y := by
  have : sOut A c = ofB ((brL c).compr₂ A.mulVecLin) := by
    funext i j l
    change _ = (A *ᵥ brL c (eb i) (eb j)) l
    rw [brL_apply, br_single]; rfl
  rw [this, br_ofB]; simp

theorem br_sIn1 (A : Mat n ℝ) (c : Bracket n ℝ) (x y : Vec n ℝ) :
    br (sIn1 A c) x y = br c (A *ᵥ x) y := by
  have : sIn1 A c = ofB ((brL c).comp A.mulVecLin) := by
    funext i j l
    change _ = brL c (A *ᵥ eb i) (eb j) l
    rw [brL_apply, ← ad_mulVec, mulVec_single_one]
    simp [ad, sIn1_apply]
  rw [this, br_ofB]; simp

theorem br_sIn2 (A : Mat n ℝ) (c : Bracket n ℝ) (x y : Vec n ℝ) :
    br (sIn2 A c) x y = br c x (A *ᵥ y) := by
  have : sIn2 A c = ofB ((brL c).compl₂ A.mulVecLin) := by
    funext i j l
    change _ = brL c (eb i) (A *ᵥ eb j) l
    rw [brL_apply, ← ad_mulVec, mulVec_single_one]
    simp [ad, sIn2_apply, mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [this, br_ofB]; simp

theorem chg_eq (g h : Mat n ℝ) (c : Bracket n ℝ) : chg g h c = sOut g (sIn1 h (sIn2 h c)) :=
  br_ext fun x y => by rw [br_chg, br_sOut, br_sIn1, br_sIn2]

/-- The infinitesimal action. -/
def bact : Mat n ℝ →ₗ[ℝ] Bracket n ℝ →ₗ[ℝ] Bracket n ℝ := sOut - sIn1 - sIn2

theorem bact_apply (A : Mat n ℝ) (c : Bracket n ℝ) :
    bact A c = sOut A c - sIn1 A c - sIn2 A c := rfl

theorem br_bact (A : Mat n ℝ) (c : Bracket n ℝ) (x y : Vec n ℝ) :
    br (bact A c) x y = A *ᵥ br c x y - br c (A *ᵥ x) y - br c x (A *ᵥ y) := by
  rw [bact_apply, br_sub, br_sub, br_sOut, br_sIn1, br_sIn2]

theorem bact_eq_zero_iff (A : Mat n ℝ) (c : Bracket n ℝ) : bact A c = 0 ↔ IsDer c A := by
  constructor
  · intro h x y
    have := br_bact A c x y
    rw [h, br_zero, sub_sub, eq_comm, sub_eq_zero] at this
    exact this
  · intro h
    refine br_ext fun x y => ?_
    rw [br_bact, br_zero, h, sub_sub, sub_self]

theorem bact_brk (A B : Mat n ℝ) (c : Bracket n ℝ) :
    bact (brk A B) c = bact A (bact B c) - bact B (bact A c) := by
  refine br_ext fun x y => ?_
  simp only [br_bact, br_sub, brk, sub_mulVec, ← mulVec_mulVec, mulVec_sub, br_sub_left,
    br_sub_right]
  abel

/-! ### The inner product -/

/-- The standard inner product on brackets. -/
def bdot (c d : Bracket n ℝ) : ℝ := ∑ i, ∑ j, ∑ l, c i j l * d i j l

theorem bdot_comm (c d : Bracket n ℝ) : bdot c d = bdot d c := by
  simp only [bdot, mul_comm]

theorem bdot_sub_left (c c' d : Bracket n ℝ) : bdot (c - c') d = bdot c d - bdot c' d := by
  simp [bdot, sub_mul, sum_sub_distrib]

theorem bdot_zero_left (d : Bracket n ℝ) : bdot 0 d = 0 := by simp [bdot]

theorem bdot_self_nonneg (c : Bracket n ℝ) : 0 ≤ bdot c c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

theorem eq_zero_of_bdot_self {c : Bracket n ℝ} (h : bdot c c = 0) : c = 0 := by
  have h1 : ∀ (f : Fin n → ℝ), (∀ i, 0 ≤ f i) → ∑ i, f i = 0 → ∀ i, f i = 0 :=
    fun f hf h i => (sum_eq_zero_iff_of_nonneg fun i _ => hf i).1 h i (mem_univ i)
  funext i j l
  have := h1 _ (fun i => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) h i
  have := h1 _ (fun i => sum_nonneg fun _ _ => mul_self_nonneg _) this j
  exact mul_self_eq_zero.1 (h1 _ (fun _ => mul_self_nonneg _) this l)

theorem sum_swap_adj (A : Mat n ℝ) (u v : Vec n ℝ) :
    ∑ l, (∑ m, A l m * u m) * v l = ∑ m, u m * ∑ l, A l m * v l := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bdot_bact (A : Mat n ℝ) (c d : Bracket n ℝ) : bdot (bact A c) d = bdot c (bact Aᵀ d) := by
  have h0 : bdot (sOut A c) d = bdot c (sOut Aᵀ d) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_swap_adj A (c i j) (d i j)
  have h2 : bdot (sIn2 A c) d = bdot c (sIn2 Aᵀ d) := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_comm (f := fun j l => c i j l * sIn2 Aᵀ d i j l)]
    exact sum_congr rfl fun l _ => sum_swap_adj Aᵀ (fun j => c i j l) (fun j => d i j l)
  have h1 : bdot (sIn1 A c) d = bdot c (sIn1 Aᵀ d) := by
    have e : ∀ f : Fin n → Fin n → Fin n → ℝ,
        ∑ i, ∑ j, ∑ l, f i j l = ∑ j, ∑ l, ∑ i, f i j l := fun f => by
      rw [sum_comm]; exact sum_congr rfl fun j _ => sum_comm
    rw [bdot, bdot, e fun i j l => sIn1 A c i j l * d i j l,
      e fun i j l => c i j l * sIn1 Aᵀ d i j l]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
      sum_swap_adj Aᵀ (fun i => c i j l) (fun i => d i j l)
  have hr : ∀ c d d' : Bracket n ℝ, bdot c (d - d') = bdot c d - bdot c d' := fun c d d' => by
    rw [bdot_comm, bdot_sub_left, bdot_comm d, bdot_comm d']
  rw [bact_apply, bact_apply, bdot_sub_left, bdot_sub_left, hr, hr, h0, h1, h2]

/-- At a critical point of the norm, transposes of derivations are derivations. -/
theorem isDer_transpose {c : Bracket n ℝ}
    (hcrit : ∀ X Y : Mat n ℝ, bdot (bact (brk X Y) c) c = 0) {X : Mat n ℝ} (hX : IsDer c X) :
    IsDer c Xᵀ := by
  rw [← bact_eq_zero_iff] at hX ⊢
  have := hcrit X Xᵀ
  rw [bact_brk, hX, map_zero, sub_zero, bdot_bact] at this
  exact eq_zero_of_bdot_self this

/-! ### Exponentials -/

/-- Intertwining by a linear map passes to exponentials. -/
theorem mexp_intertwine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) {X : Matrix ι ι ℝ} {Y : Matrix κ κ ℝ}
    (h : ∀ u, L (X *ᵥ u) = Y *ᵥ L u) (u : ι → ℝ) : L (exp X *ᵥ u) = exp Y *ᵥ L u := by
  have hp : ∀ k : ℕ, L (X ^ k *ᵥ u) = Y ^ k *ᵥ L u := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, h, ih]
  have h1 := (hasSum_mexp X).map (L ∘ₗ evAt u).toAddMonoidHom
    (L ∘ₗ evAt u).continuous_of_finiteDimensional
  have h2 := (hasSum_mexp Y).map (evAt (L u)).toAddMonoidHom
    (evAt (L u)).continuous_of_finiteDimensional
  have e : (⇑(L ∘ₗ evAt u).toAddMonoidHom ∘ fun k : ℕ => ((k.factorial : ℝ)⁻¹) • X ^ k) =
      ⇑(evAt (L u)).toAddMonoidHom ∘ fun k : ℕ => ((k.factorial : ℝ)⁻¹) • Y ^ k := by
    funext k
    change L (_ *ᵥ u) = _ *ᵥ L u
    rw [smul_mulVec, smul_mulVec, map_smul, hp]
  rw [e] at h1
  exact h1.unique h2

/-- The exponential of a derivation is an automorphism. -/
theorem IsDer.mexp {c : Bracket n ℝ} {D : Mat n ℝ} (hD : IsDer c D) : IsHom c c (exp D) := by
  intro x y
  have := mexp_intertwine ((flat (Fin n)).toLinearMap ∘ₗ adL c) (X := D) (Y := adMat D)
    (fun u => by
      change flat _ (ad c (D *ᵥ u)) = adMat D *ᵥ flat _ (ad c u)
      rw [adMat_mulVec, hD.ad_apply]; rfl) x
  have e : exp (adMat D) = lmulHom (exp D) * rmulTHom (exp (-D))ᵀ := by
    rw [← Matrix.exp_transpose, transpose_neg, map_mexp, map_mexp,
      map_neg rmulTHom, ← Matrix.exp_add_of_commute _ _ (commute_lmul_rmul D Dᵀ).neg_right,
      adMat_apply, sub_eq_add_neg]
  change flat _ (ad c (exp D *ᵥ x)) = exp (adMat D) *ᵥ flat _ (ad c x) at this
  rw [e, ← mulVec_mulVec, rmulTHom_mulVec, lmulHom_mulVec, transpose_transpose] at this
  rw [← ad_mulVec, ← ad_mulVec, (flat _).injective this, mulVec_mulVec, mulVec_mulVec,
    mul_assoc, mul_assoc, mexp_neg_add, mul_one]

end GapTheory
