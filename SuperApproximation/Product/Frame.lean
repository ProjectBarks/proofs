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

public import SuperApproximation.Product.Eigenvalues
public import SuperApproximation.Return.Roots
public import SuperApproximation.Product.Factor

/-!
# Root frames

A `Frame` records a Cartan subalgebra of a factor together with its root vectors, in ambient
coordinates. Operators diagonal in the frame have explicit power sums.
-/

@[expose] public section

set_option linter.all false

open Matrix Module
open StrongApprox hiding Mat Vec
open Shared (LieModel)
open Calculus.Ad (mat_ext)

namespace ProductTheory

noncomputable section

variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K]

/-- A Cartan subalgebra with its roots. -/
structure Frame (F : Fac 𝔤 K) where
  h : Submodule K (Fin 𝔤.D → K)
  n : ℕ
  v : Fin n → Fin 𝔤.D → K
  α : Fin n → (Fin 𝔤.D → K) →ₗ[K] K
  φ : Fin n → (Fin 𝔤.D → K) →ₗ[K] K
  le : h ≤ F.sp
  v_mem : ∀ i, v i ∈ F.sp
  comm : ∀ x ∈ h, ∀ y ∈ h, ad 𝔤 K x *ᵥ y = 0
  act : ∀ x ∈ h, ∀ i, ad 𝔤 K x *ᵥ v i = α i x • v i
  φ_v : ∀ i j, φ i (v j) = if i = j then 1 else 0
  φ_h : ∀ i, ∀ x ∈ h, φ i x = 0
  φ_e : ∀ i y, φ i (F.e *ᵥ y) = φ i y
  rest : ∀ w ∈ F.sp, w - ∑ i, φ i w • v i ∈ h
  ne : ∀ i, ∃ x ∈ h, α i x ≠ 0
  inj : ∀ i j, i ≠ j → ∃ x ∈ h, α i x ≠ α j x
  sep : ∀ x ∈ h, (∀ i, α i x = 0) → x = 0

namespace Frame
variable {F : Fac 𝔤 K} (C : Frame F)

/-- The part of a vector outside the root lines. -/
def r0 : (Fin 𝔤.D → K) →ₗ[K] Fin 𝔤.D → K :=
  LinearMap.id - ∑ i, (C.φ i).smulRight (C.v i)

theorem r0_apply (w : Fin 𝔤.D → K) : C.r0 w = w - ∑ i, C.φ i w • C.v i := by
  simp [r0, LinearMap.sum_apply]

theorem decomp (w : Fin 𝔤.D → K) : w = C.r0 w + ∑ i, C.φ i w • C.v i := by
  rw [r0_apply, sub_add_cancel]

theorem φ_sum (i : Fin C.n) (c : Fin C.n → K) : C.φ i (∑ j, c j • C.v j) = c i := by
  simp [map_sum, C.φ_v]

theorem φ_r0 (i : Fin C.n) (w : Fin 𝔤.D → K) : C.φ i (C.r0 w) = 0 := by
  rw [r0_apply, map_sub, φ_sum, sub_self]

theorem r0_of {w : Fin 𝔤.D → K} (hw : ∀ i, C.φ i w = 0) : C.r0 w = w := by simp [r0_apply, hw]

theorem r0_v (i : Fin C.n) : C.r0 (C.v i) = 0 := by simp [r0_apply, C.φ_v]

theorem r0_mem {w : Fin 𝔤.D → K} (hw : w ∈ F.sp) : C.r0 w ∈ C.h := by
  rw [r0_apply]; exact C.rest w hw

theorem mem_h {w : Fin 𝔤.D → K} (hw : w ∈ F.sp) (h0 : ∀ i, C.φ i w = 0) : w ∈ C.h :=
  C.r0_of h0 ▸ C.r0_mem hw

theorem v_ne (i : Fin C.n) : C.v i ≠ 0 := fun h => by simpa [h] using C.φ_v i i

theorem card : finrank K C.h + C.n = F.d := by
  let E : (C.h × (Fin C.n → K)) →ₗ[K] F.sp :=
    { toFun := fun p => ⟨p.1 + ∑ i, p.2 i • C.v i,
        add_mem (C.le p.1.2) (sum_mem fun i _ => Submodule.smul_mem _ _ (C.v_mem i))⟩
      map_add' := fun p q => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib]; abel)
      map_smul' := fun c p => Subtype.ext (by simp [Finset.smul_sum, mul_smul]) }
  have hE : ∀ p, (E p : Fin 𝔤.D → K) = p.1 + ∑ i, p.2 i • C.v i := fun _ => rfl
  have hφ : ∀ p i, C.φ i (E p) = p.2 i := fun p i => by
    rw [hE, map_add, C.φ_h i _ p.1.2, φ_sum, zero_add]
  have hb : Function.Bijective E := by
    refine ⟨fun p q e => ?_, fun w => ⟨(⟨_, C.r0_mem w.2⟩, fun i => C.φ i w), ?_⟩⟩
    · have h2 : p.2 = q.2 := funext fun i => by rw [← hφ p, ← hφ q, e]
      refine Prod.ext (Subtype.ext ?_) h2
      have := congrArg Subtype.val e
      rwa [hE, hE, h2, add_left_inj] at this
    · exact Subtype.ext (C.decomp w).symm
  rw [Fac.d, ← (LinearEquiv.ofBijective E hb).finrank_eq, finrank_prod, finrank_fin_fun]

theorem pos : 0 < finrank K C.h := by
  rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h0
  rcases Nat.eq_zero_or_pos C.n with hn | hn
  · have := C.card
    rw [h0, finrank_bot, hn] at this
    have h1 : F.sp = ⊥ := Submodule.finrank_eq_zero.1 this.symm
    exact F.ne (F.idem.eq_zero fun x => (Submodule.mem_bot K).1 (h1 ▸ Fac.sp_mem x))
  · obtain ⟨x, hx, hne⟩ := C.ne ⟨0, hn⟩
    rw [h0, Submodule.mem_bot] at hx
    exact hne (by rw [hx, map_zero])

/-- The eigenvalues `c0` and `c i` are pairwise distinct. -/
def Dist {n : ℕ} (c0 : K) (c : Fin n → K) : Prop := (∀ i, c i ≠ c0) ∧ Function.Injective c

/-! ### Diagonal operators -/

/-- `M` acts by `c i` on the `i`-th root line and by `c0` elsewhere. -/
structure Diag (c0 : K) (c : Fin C.n → K) (M : Mat (Fin 𝔤.D) K) : Prop where
  root : ∀ i, M *ᵥ C.v i = c i • C.v i
  base : ∀ w, (∀ i, C.φ i w = 0) → M *ᵥ w = c0 • w

variable {C} {c0 : K} {c : Fin C.n → K} {M : Mat (Fin 𝔤.D) K}

theorem diag_of (h1 : ∀ i, M *ᵥ C.v i = c i • C.v i) (h2 : ∀ w ∈ C.h, M *ᵥ w = c0 • w)
    (h3 : ∀ y, M *ᵥ ((1 - F.e) *ᵥ y) = c0 • ((1 - F.e) *ᵥ y)) : C.Diag c0 c M := ⟨h1, fun w hw => by
  have : F.e *ᵥ w ∈ C.h := C.mem_h (Fac.sp_mem w) fun i => by rw [C.φ_e, hw]
  rw [show w = F.e *ᵥ w + (1 - F.e) *ᵥ w by rw [sub_mulVec, one_mulVec]; abel, mulVec_add,
    h2 _ this, h3, smul_add]⟩

theorem diag_ad {x : Fin 𝔤.D → K} (hx : x ∈ C.h) : C.Diag 0 (fun i => C.α i x) (ad 𝔤 K x) :=
  diag_of (C.act x hx) (fun w hw => by rw [C.comm x hx w hw, zero_smul])
    fun y => by rw [Fac.br_compl x y (C.le hx), zero_smul]

namespace Diag

theorem apply (hM : C.Diag c0 c M) (w : Fin 𝔤.D → K) :
    M *ᵥ w = c0 • C.r0 w + ∑ i, (c i * C.φ i w) • C.v i := by
  conv_lhs => rw [C.decomp w]
  simp [mulVec_add, mulVec_sum, mulVec_smul, hM.base _ (fun i => C.φ_r0 i w), hM.root, smul_smul,
    mul_comm]

theorem φ_apply (hM : C.Diag c0 c M) (w : Fin 𝔤.D → K) (i : Fin C.n) :
    C.φ i (M *ᵥ w) = c i * C.φ i w := by
  rw [hM.apply, map_add, map_smul, C.φ_r0, smul_zero, zero_add, φ_sum]

theorem r0_apply (hM : C.Diag c0 c M) (w : Fin 𝔤.D → K) : C.r0 (M *ᵥ w) = c0 • C.r0 w := by
  rw [C.r0_apply]
  simp only [hM.φ_apply]
  rw [hM.apply, add_sub_cancel_right]

theorem pow (hM : C.Diag c0 c M) (k : ℕ) : C.Diag (c0 ^ k) (fun i => c i ^ k) (M ^ k) := by
  induction k with
  | zero => exact ⟨fun i => by simp, fun w _ => by simp⟩
  | succ k ih =>
    exact ⟨fun i => by rw [pow_succ, ← mulVec_mulVec, hM.root, mulVec_smul, ih.root, smul_smul,
      pow_succ'], fun w hw => by rw [pow_succ, ← mulVec_mulVec, hM.base w hw, mulVec_smul,
      ih.base w hw, smul_smul, pow_succ']⟩

theorem trace (hM : C.Diag c0 c M) :
    M.trace = ((𝔤.D - C.n : ℕ) : K) * c0 + ∑ i, c i := by
  have hle : C.n ≤ 𝔤.D := by
    have h1 := C.card
    have h2 : F.d ≤ 𝔤.D := (Submodule.finrank_le F.sp).trans (by simp)
    omega
  have : Matrix.toLin' M = c0 • (1 : End K (Fin 𝔤.D → K)) +
      ∑ i, (c i - c0) • (C.φ i).smulRight (C.v i) := by
    refine LinearMap.ext fun w => ?_
    rw [Matrix.toLin'_apply, hM.apply, C.r0_apply]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, LinearMap.sum_apply,
      LinearMap.smulRight_apply, smul_sub, smul_smul, Finset.smul_sum, sub_smul, sub_mul,
      Finset.sum_sub_distrib]
    abel
  rw [← Matrix.trace_toLin'_eq, this]
  simp [C.φ_v, Finset.sum_sub_distrib, Nat.cast_sub hle]
  ring

theorem trace_pow [DecidableEq K] (hM : C.Diag c0 c M) (k : ℕ) :
    (M ^ k).trace = ∑ x ∈ insert c0 (Finset.univ.image c),
      ((if x = c0 then ((𝔤.D - C.n : ℕ) : K) else 0) +
        ((Finset.univ.filter fun j => c j = x).card : K)) * x ^ k := by
  rw [(hM.pow k).trace]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_insert_self, ite_true]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := insert c0 (Finset.univ.image c))
    (fun i _ => by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => x ^ k) fun i hi => by rw [(Finset.mem_filter.1 hi).2]]
  simp

theorem gram_iff (hM : C.Diag c0 c M) : gram (C.n + 1) M ≠ 0 ↔ Dist c0 c := by
  classical
  have hlt : C.n < 𝔤.D := by
    have h1 := C.card
    have h2 : F.d ≤ 𝔤.D := (Submodule.finrank_le F.sp).trans (by simp)
    have h3 := C.pos
    omega
  constructor
  · intro hg
    by_contra hd
    refine hg (hank_eq_zero _ _ _ hM.trace_pow ?_)
    unfold Dist at hd
    by_cases h0 : ∀ i, c i ≠ c0
    · have hi : ¬ Function.Injective c := fun hi => hd ⟨h0, hi⟩
      have : (Finset.univ.image c).card < C.n := by
        refine lt_of_le_of_ne (Finset.card_image_le.trans (by simp)) fun e => hi ?_
        exact fun a b => Finset.card_image_iff.1 (show _ = (Finset.univ : Finset (Fin C.n)).card by simpa using e)
          (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b))
      have := Finset.card_insert_le c0 (Finset.univ.image c)
      omega
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      rw [Finset.insert_eq_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans (by simp))
  · rintro ⟨h0, hi⟩
    refine hank_ne_zero _ _ (fun x hx => ?_) _ hM.trace_pow ?_
    · rw [← Nat.cast_zero (R := K), ← apply_ite (Nat.cast : ℕ → K), ← Nat.cast_add, Ne, Nat.cast_inj]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp; omega
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        have : 0 < (Finset.univ.filter fun j => c j = c i).card :=
          Finset.card_pos.2 ⟨i, by simp⟩
        omega
    · rw [Finset.card_insert_of_notMem (by simpa using h0), Finset.card_image_of_injective _ hi]
      simp

theorem eig_root (hM : C.Diag c0 c M) (hd : Dist c0 c) {i : Fin C.n} {w : Fin 𝔤.D → K}
    (hw : M *ᵥ w = c i • w) : w = C.φ i w • C.v i := by
  have h1 : C.r0 w = 0 := by
    have := hM.r0_apply w
    rw [hw, map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
    exact this.resolve_left (sub_ne_zero.2 (hd.1 i))
  conv_lhs => rw [C.decomp w]
  rw [h1, zero_add]
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
  have := hM.φ_apply w j
  rw [hw, map_smul, smul_eq_mul] at this
  rw [(mul_eq_mul_right_iff.1 this).resolve_left fun e => hj (hd.2 e).symm, zero_smul]

theorem eig_base (hM : C.Diag c0 c M) (hd : Dist c0 c) {w : Fin 𝔤.D → K}
    (hw : M *ᵥ w = c0 • w) (hs : w ∈ F.sp) : w ∈ C.h := C.mem_h hs fun i => by
  have := hM.φ_apply w i
  rw [hw, map_smul, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left (hd.1 i).symm

/-- An automorphism commuting with a diagonal operator with distinct eigenvalues fixes the
Cartan subalgebra pointwise. -/
theorem fix (hM : C.Diag c0 c M) (hd : Dist c0 c) {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G)
    (hc : g * M = M * g) {x : Fin 𝔤.D → K} (hx : x ∈ C.h) : g *ᵥ x = x := by
  have eig : ∀ {a : K} {w}, M *ᵥ w = a • w → M *ᵥ (g *ᵥ w) = a • (g *ᵥ w) := fun {a w} hw => by
    rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, hw, mulVec_smul]
  have hgx : g *ᵥ x ∈ C.h :=
    hM.eig_base hd (eig (hM.base x fun i => C.φ_h i x hx)) (Fac.G_mem hg (C.le hx))
  refine sub_eq_zero.1 (C.sep _ (sub_mem hgx hx) fun i => ?_)
  rw [map_sub, sub_eq_zero]
  have h1 := hg.1.br x (C.v i)
  rw [C.act x hx, mulVec_smul] at h1
  have hne : g *ᵥ C.v i ≠ 0 := fun e => C.v_ne i (by
    have := congrArg (invL g *ᵥ ·) e
    simpa [mulVec_mulVec, mul_comm_one (mul_invL hg.1.toIsHom)] using this)
  rw [hM.eig_root hd (eig (hM.root i)), mulVec_smul, C.act _ hgx, smul_comm _ (C.α i (g *ᵥ x))] at h1
  rw [hM.eig_root hd (eig (hM.root i))] at hne
  exact (smul_left_injective K hne h1).symm

end Diag

variable (C)

/-- An automorphism fixing the Cartan subalgebra pointwise is diagonal. -/
theorem diag_of_fix {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (hf : ∀ x ∈ C.h, g *ᵥ x = x) :
    C.Diag 1 (fun i => C.φ i (g *ᵥ C.v i)) g := by
  refine diag_of (fun i => ?_) (fun w hw => by rw [hf w hw, one_smul])
    fun y => by rw [Fac.G_compl hg, one_smul]
  have eig : ∀ x ∈ C.h, ad 𝔤 K x *ᵥ (g *ᵥ C.v i) = C.α i x • (g *ᵥ C.v i) := fun x hx => by
    have := hg.1.br x (C.v i)
    rwa [C.act x hx, mulVec_smul, hf x hx, eq_comm] at this
  set w := g *ᵥ C.v i
  have h1 : C.r0 w = 0 := by
    obtain ⟨x, hx, h0⟩ := C.ne i
    have := (diag_ad hx).r0_apply w
    rw [eig x hx, map_smul, zero_smul, smul_eq_zero] at this
    exact this.resolve_left h0
  conv_lhs => rw [C.decomp w]
  rw [h1, zero_add]
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
  obtain ⟨x, hx, h0⟩ := C.inj i j hj.symm
  have := (diag_ad hx).φ_apply w j
  rw [eig x hx, map_smul, smul_eq_mul] at this
  rw [(mul_eq_mul_right_iff.1 this).resolve_left h0, zero_smul]

/-- A generic element of the Cartan subalgebra. -/
theorem exists_dist : ∃ x ∈ C.h, Dist 0 fun i => C.α i x := by
  obtain ⟨x, hx, H⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists C.h
    (fun p : {p : Option (Fin C.n) × Option (Fin C.n) // p.1 ≠ p.2} =>
      (p.1.1.elim 0 C.α) - (p.1.2.elim 0 C.α)) (by
      rintro ⟨⟨_ | i, _ | j⟩, hp⟩
      · exact absurd rfl hp
      · simpa using C.ne j
      · simpa using C.ne i
      · simpa [sub_ne_zero] using C.inj i j fun e => hp (by rw [e]))
  refine ⟨x, hx, fun i => ?_, fun i j e => ?_⟩
  · simpa using H ⟨(some i, none), by simp⟩
  · by_contra hne
    exact H ⟨(some i, some j), by simpa using hne⟩ (by simpa [sub_eq_zero] using e)


end Frame

end

end ProductTheory
