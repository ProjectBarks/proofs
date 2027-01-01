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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Central.Gen
public import TernaryKernel.Planes.Plane

/-!
# Splitting at split places

If a central extension of `G_v ≅ SL₃(ℚ_v)` splits over `H_v`, it splits over `G_v`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace CoreLib.G

open TernaryKernel LayerLib CoreLib.NC
open CoreLib (Setup MatModel InH evQ)
open OrbitLib (evH sq_neg' ext_evH dualM snd_eq_dualM gramInv valued_root r_ne_zero good_facts)

variable {F : Type} [Field F]

theorem col_mul {A B : M3 F} (h : ∀ k, B k 0 = (1 : M3 F) k 0) (i : Fin 3) :
    (A * B) i 0 = A i 0 := by
  conv_rhs => rw [← Matrix.mul_one A]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [h k]

theorem row_mul {A B : M3 F} (h : ∀ k, A 0 k = (1 : M3 F) 0 k) (i : Fin 3) :
    (A * B) 0 i = B 0 i := by
  conv_rhs => rw [← Matrix.one_mul B]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [h k]

/-- The block subgroup `diag(1, SL₂)`. -/
def blkS (F : Type) [Field F] : Subgroup (SL3 F) where
  carrier := {g | ∀ i, LayerLib.mat g i 0 = (1 : M3 F) i 0 ∧ LayerLib.mat g 0 i = (1 : M3 F) 0 i}
  one_mem' _ := ⟨rfl, rfl⟩
  mul_mem' {g h} hg hh i :=
    ⟨(col_mul (fun k => (hh k).1) i).trans (hg i).1, (row_mul (fun k => (hg k).2) i).trans (hh i).2⟩
  inv_mem' {g} hg i := by
    constructor
    · rw [← col_mul (A := LayerLib.mat g⁻¹) (fun k => (hg k).1) i, mat_inv_mul]
    · rw [← row_mul (B := LayerLib.mat g⁻¹) (fun k => (hg k).2) i, ← mat_mul, mul_inv_cancel]; rfl

theorem tv_mem_blkS {i j : Fin 3} (h : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) (c : F) :
    tv h c ∈ blkS F := fun k => by
  rw [tv_apply, tv_apply, Matrix.one_apply, Matrix.one_apply]
  simp [hi, hj]

variable {Z : Setup} {v : Place}

theorem model_eq (M : MatModel Z v) (g : Z.Gv v) :
    (Z.lval g).map (evH M.r M.r_sq) = LayerLib.mat (M.e g) := Matrix.ext fun i j => (M.e_eq g i j).symm

/-- Elements of the block subgroup come from `H_v`. -/
theorem inH_of_blkS (hv : Z.GoodPl v) (M : MatModel Z v) {g : Z.Gv v}
    (hg : M.e g ∈ blkS (Kv v)) : InH (Z.lval g) := by
  have h0 := r_ne_zero (valued_root (good_facts hv).2.1 M.r_sq)
  have b1 : (Z.b₁ : Kv v) ≠ 0 := Nat.cast_ne_zero.2 Z.pos.2.1.ne'
  have b2 : (Z.b₂ : Kv v) ≠ 0 := Nat.cast_ne_zero.2 Z.pos.2.2.ne'
  have hinv : ∀ i, (LayerLib.mat (M.e g)).adjugate 0 i = (1 : M3 (Kv v)) 0 i := fun i =>
    ((inv_mem hg) i).2
  have hd : ∀ i, dualM Z.b₁ Z.b₂ (LayerLib.mat (M.e g)) i 0 = (1 : M3 (Kv v)) i 0 := fun i => by
    rw [dualM, CoreLib.gram, gramInv, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply, hinv]
    fin_cases i <;> simp [Matrix.one_apply]
  have hs : (Z.lval g).map (evH (-M.r) (sq_neg' M.r_sq)) = dualM Z.b₁ Z.b₂ (LayerLib.mat (M.e g)) := by
    rw [← model_eq]; exact snd_eq_dualM M.r_sq b1 b2 ⟨g.1, (Z.GvS_eq hv.1).le g.2⟩
  have key : ∀ i, Z.lval g i 0 = (1 : M3 (Z.Kloc v)) i 0 := fun i => ext_evH M.r_sq h0 (by
      have := congrFun (congrFun (model_eq M g) i) 0
      rw [Matrix.map_apply] at this
      rw [this, (hg i).1, ← Matrix.map_apply (f := evH M.r M.r_sq), Matrix.map_one _ (map_zero _)
        (map_one _)]) (by
      have := congrFun (congrFun hs i) 0
      rw [Matrix.map_apply] at this
      rw [this, hd, ← Matrix.map_apply (f := evH (-M.r) (sq_neg' M.r_sq)),
        Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨by simpa using key 0, by simpa using key 1, by simpa using key 2⟩

variable {A E : Type} [Group A] [Group E] {q : ℕ} [NeZero q]

/-- If the cover splits over `diag(1, SL₂)`, its Steinberg symbol vanishes. -/
theorem sy_eq_zero [CharZero F] (C : Cov A E q) (j : SL3 F →* A) {τ : Subgroup E}
    (hτ : C.Inj τ) (h : ∀ g ∈ blkS F, ∃ e ∈ τ, C.θ e = j g) (s t : Fˣ) : C.sy j s t = 0 := by
  have hX : ∀ {i k : Fin 3} (hik : i ≠ k), i ≠ 0 → k ≠ 0 → ∀ c, C.X j hik c ∈ τ :=
    fun hik hi hk c => Cov.can_mem (h _ (tv_mem_blkS hik hi hk _))
  have hH : ∀ t, (C.f2 j).H t ∈ τ := fun t => (C.f2 j).sp_le
    (hX n12 (by decide) (by decide)) (hX n12.symm (by decide) (by decide)) ((C.f2 j).H_sp t)
  have h0 : ∀ s t, (C.f2 j).c s t = 0 := fun s t => hτ _ (by
    have := mul_mem (hH s) (hH t)
    rw [Frame.H_mul] at this
    exact (mul_mem_cancel_right (hH _)).1 this)
  rw [← neg_eq_zero, ← Cov.c2_eq, h0]

/-- A cover of `G_v` at a good split place that splits over `K_v` and over `H_v` splits. -/
theorem exists_split_pl (hv : Z.GoodPl v) (M : MatModel Z v) (C : Cov A E q)
    (j : Z.Gv v →* A) (hj : Function.Injective j) {σ τ : Subgroup E} (hτ : C.Inj τ)
    (hσ' : ∀ g, Z.InK v 0 g → ∃ e ∈ σ, C.θ e = j g)
    (hτ' : ∀ g, InH (Z.lval g) → ∃ e ∈ τ, C.θ e = j g) :
    ∃ s : Z.Gv v →* E, (∀ g, C.θ (s g) = j g) ∧ ∀ g, Z.InK v 0 g → s g ∈ σ := by
  have : CharZero (Kv v) := charZero_of_injective_algebraMap (algebraMap ℚ (Kv v)).injective
  let j' : SL3 (Kv v) →* A := j.comp M.e.symm.toMonoidHom
  have hj' : ∀ g, j' g = j (M.e.symm g) := fun _ => rfl
  obtain ⟨s, hs, -⟩ := Cov.exists_split (C := C) (j := j') (hj.comp M.e.symm.injective)
    (sy_eq_zero C j' hτ fun g hg => hτ' _ (inH_of_blkS hv M (g := M.e.symm g) (by rwa [M.e.apply_symm_apply])))
  refine ⟨s.comp M.e.toMonoidHom, fun g => ?_, fun g hg => ?_⟩
  · change C.θ (s (M.e g)) = _
    rw [hs, hj', M.e.symm_apply_apply]
  · exact mem_of_KS0 C j' s hs σ (fun g hg => hσ' (M.e.symm g) ((M.mem_K 0 _).1 (by
      rw [M.e.apply_symm_apply]; exact hg))) ((M.mem_K 0 g).2 hg)

end CoreLib.G

end
