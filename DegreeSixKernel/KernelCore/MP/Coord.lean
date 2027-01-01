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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.MP.VT
public import DegreeSixKernel.KernelCore.Ap.Filt
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # A V-topology on D is a product topology -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.MP

noncomputable section

open DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Ap TensorProduct

variable {Z : Setup}

/-- The `i`-th coordinate. -/
abbrev cr (i : Ix Z) (x : Z.D) : ℚ := (zb Z).repr x i

theorem sum_dual (z : Z.D) : ∑ i, trd (z * zb Z i) • dual Z i = z :=
  sub_eq_zero.1 <| eq_zero_of_trd fun y ↦ by
    rw [sub_mul, map_sub, sub_eq_zero]
    conv_rhs => rw [← (zb Z).sum_repr y, Finset.mul_sum]
    simp [Finset.sum_mul, trd_dual, mul_comm]

/-- The trace as a sum of two-sided multiplications. -/
def trSum (x : Z.D) : Z.D := ∑ i, dual Z i * x * zb Z i

theorem trSum_central (x y : Z.D) : y * trSum x = trSum x * y := by
  simp only [trSum, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [← mul_assoc, ← mul_assoc, ← sum_dual (y * dual Z i),
    Finset.sum_mul, Finset.sum_mul]
  conv_rhs => enter [2, j]; rw [mul_assoc, ← (zb Z).sum_repr (zb Z j * y), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc y, trd_comm, mul_assoc,
    mul_assoc, trd_dual]

theorem trd_trSum (x : Z.D) : trd (trSum x) = Z.n * trd x := by
  rw [← trace_lmul, LinearMap.trace_eq_matrix_trace ℚ (zb Z), trSum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, trd_dual]; simp [Matrix.trace, LinearMap.toMatrix_apply]

theorem trSum_eq (x : Z.D) : trSum x = trd x • (1 : Z.D) := by
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff ℚ (x := trSum x)).1
    (Subalgebra.mem_center_iff.2 fun y ↦ trSum_central x y)
  have := trd_trSum x
  rw [ha, Algebra.algebraMap_eq_smul_one, map_smul, trd_one, smul_eq_mul, mul_comm] at this
  have ha' : a = trd x := mul_left_cancel₀ (n_ne' Z) this
  rw [ha, Algebra.algebraMap_eq_smul_one, ha']

theorem ct_trd (T : VT Z.D) (c : Z.D) : T.Ct fun x ↦ algebraMap ℚ Z.D (trd (c * x)) := by
  intro P hP
  refine T.mono (T.ct_sum Finset.univ (fun i ↦ T.ct_lr (dual Z i * c) (zb Z i)) P hP)
    fun x hx ↦ ?_
  dsimp only
  rw [Algebra.algebraMap_eq_smul_one, ← trSum_eq]
  simpa only [trSum, mul_assoc] using hx

theorem ct_cr (T : VT Z.D) (i : Ix Z) : T.Ct fun x ↦ algebraMap ℚ Z.D (cr i x) := by
  simpa only [cr, ← trd_dual] using ct_trd T (dual Z i)

/-- The restriction to `ℚ`. -/
def ratT (T : VT Z.D) : VT ℚ := T.comap (algebraMap ℚ Z.D) fun hP ↦ by
  obtain ⟨x, hx, hx0⟩ := T.nz (T.all Finset.univ fun i _ ↦ ct_cr T i _ hP)
  by_contra h
  push Not at h
  refine hx0 ((zb Z).repr.injective (Finsupp.ext fun i ↦ ?_))
  simpa using h _ (hx i (Finset.mem_univ i))

/-- `T` is the topology of `g`. -/
structure IsG (T : VT ℚ) (g : Gau) : Prop where
  coarse : ∀ {W}, T.N W → ∃ c : ℚ, c ≠ 0 ∧ ∀ x, g.U (c * x) → W x
  fine : T.N g.U

theorem isG_of {T : VT ℚ} {g : Gau} {M : ℚ → Prop} (hM : T.N M) {c : ℚ} (hc : c ≠ 0)
    (h : ∀ x, M x → g.U (c * x)) : IsG T g :=
  ⟨Gau.exists_in T hM hc h, T.mono (T.left c⁻¹ hM) fun x hx ↦
    Gau.congr (h _ hx) (by field_simp)⟩

/-- All coordinates lie in a ball. -/
def Box (g : Gau) (c : ℚ) (x : Z.D) : Prop := ∀ i, g.U (c * cr i x)

variable {T : VT Z.D} {g : Gau}

theorem IsG.box (h : IsG (ratT T) g) {P : Z.D → Prop} (hP : T.N P) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x, Box g c x → P x := by
  -- induct over the set of coordinates
  have key : ∀ (s : Finset (Ix Z)) {P : Z.D → Prop}, T.N P →
      ∃ c : ℚ, c ≠ 0 ∧ ∀ x : Z.D, Box g c x → P (∑ i ∈ s, cr i x • zb Z i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun hP ↦ ⟨1, one_ne_zero, fun _ _ ↦ by simpa using T.zero hP⟩
    | insert i s hi ih =>
      intro P hP
      obtain ⟨R, hR, hRR⟩ := T.add hP
      obtain ⟨c, hc, h1⟩ := h.coarse (W := fun q ↦ R (algebraMap ℚ Z.D q * zb Z i))
        ⟨_, T.right (zb Z i) hR, fun _ ↦ id⟩
      obtain ⟨d, hd, h2⟩ := ih hR
      obtain ⟨e, he, h3⟩ := Gau.exists_both (g := g) hc hd
      refine ⟨e, he, fun x hx ↦ ?_⟩
      rw [Finset.sum_insert hi, Algebra.smul_def]
      exact hRR _ _ (h1 _ (h3 _ (hx i)).1) (h2 x fun j ↦ (h3 _ (hx j)).2)
  obtain ⟨c, hc, h'⟩ := key Finset.univ hP
  exact ⟨c, hc, fun x hx ↦ by simpa using h' x hx⟩

theorem IsG.near (h : IsG (ratT T) g) (d : Z.D) (c : ℚ) :
    T.N fun x ↦ g.U (c * trd (d * x)) := by
  obtain ⟨R, hR, h'⟩ := h.fine
  exact T.mono (ct_trd T (c • d) _ hR) fun x hx ↦ by
    simpa using h' _ hx

/-! ### Approximate zero divisors -/

/-- Multiplication in coordinates over any field. -/
def mulC {K : Type} [Field K] (u w : Ix Z → K) : Ix Z → K :=
  fun l ↦ ∑ i, ∑ j, u i * w j * (cr l (zb Z i * zb Z j) : K)

theorem cr_mul (x y : Z.D) (l : Ix Z) :
    cr l (x * y) = ∑ i, ∑ j, cr i x * cr j y * cr l (zb Z i * zb Z j) := by
  conv_lhs => rw [← (zb Z).sum_repr x, ← (zb Z).sum_repr y]
  simp only [cr, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
    map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

section Split

variable {K : Type} [Field K] [Algebra ℚ K]

variable (K) in
/-- Coordinates on `K ⊗ D`. -/
def cK : K ⊗[ℚ] Z.D ≃ₗ[K] (Ix Z → K) := ((zb Z).baseChange K).equivFun

theorem cK_tmul (x : Z.D) (i : Ix Z) : cK K ((1 : K) ⊗ₜ x) i = (cr i x : K) := by
  rw [← eq_ratCast (algebraMap ℚ K), Algebra.algebraMap_eq_smul_one]; simp [cK]

theorem sum_cK (x : K ⊗[ℚ] Z.D) : ∑ i, cK K x i • ((1 : K) ⊗ₜ[ℚ] zb Z i) = x := by
  simpa [cK] using ((zb Z).baseChange K).sum_equivFun x

theorem cK_mul (x y : K ⊗[ℚ] Z.D) : cK K (x * y) = mulC (cK K x) (cK K y) := by
  funext l
  conv_lhs => rw [← sum_cK x, ← sum_cK y]
  simp only [mulC, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, cK_tmul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem exists_zeroDiv {r : ℕ} {A : Type} [Ring A] [Algebra K A] [Nontrivial A] (hr : 2 ≤ r)
    (e : K ⊗[ℚ] Z.D ≃ₐ[K] Matrix (Fin r) (Fin r) A) :
    ∃ a b : K ⊗[ℚ] Z.D, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hne : ∀ k : Fin r, e.symm (Matrix.single k k (1 : A)) ≠ 0 := fun k h ↦ by
    simpa using congrFun (congrFun ((map_eq_zero_iff _ e.symm.injective).1 h) k) k
  exact ⟨_, _, hne i, hne j, by rw [← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij,
    map_zero]⟩

variable [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]

theorem continuous_mulC :
    Continuous fun p : (Ix Z → K) × (Ix Z → K) ↦ mulC p.1 p.2 := by
  unfold mulC; fun_prop

/-- If `D` has zero divisors over a completion `K` of `ℚ` inducing `g`, no V-topology on `D`
restricts to `g`. -/
theorem IsG.false_of_split (h : IsG (ratT T) g)
    (hz : ∃ a b : K ⊗[ℚ] Z.D, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0)
    (hd : DenseRange ((↑) : ℚ → K)) {U W : Set K} (hU : IsOpen U) (hU0 : (0 : K) ∈ U)
    (hUg : ∀ q : ℚ, (q : K) ∈ U → g.U q) (hW : IsClosed W) (hgW : ∀ q : ℚ, g.U q → (q : K) ∈ W)
    (hs : ∀ a : K, a ≠ 0 → ∃ s : ℚ, (s : K) * a ∉ W) : False := by
  obtain ⟨c, hc, h'⟩ := h.box (T.mul_away (T.all Finset.univ fun i _ ↦ h.near (dual Z i) 1))
  obtain ⟨a, b, ha, hb, hab⟩ := hz
  have big : ∀ a : K ⊗[ℚ] Z.D, a ≠ 0 → ∃ a' : K ⊗[ℚ] Z.D, ∃ i, (∃ s : K, a' = s • a) ∧
      cK K a' i ∉ W := fun a ha ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((map_ne_zero_iff _ (cK K).injective).2 ha)
    obtain ⟨s, hs⟩ := hs _ hi
    exact ⟨(s : K) • a, i, ⟨_, rfl⟩, by simpa using hs⟩
  obtain ⟨_, i, ⟨s, rfl⟩, hi⟩ := big a ha
  obtain ⟨_, j, ⟨t, rfl⟩, hj⟩ := big b hb
  let O : Set ((Ix Z → K) × (Ix Z → K)) :=
    ((fun p ↦ p.1 i) ⁻¹' Wᶜ ∩ (fun p ↦ p.2 j) ⁻¹' Wᶜ) ∩
      ⋂ l, (fun p : (Ix Z → K) × (Ix Z → K) ↦ (c : K) * mulC p.1 p.2 l) ⁻¹' U
  have hO : IsOpen O :=
    ((hW.isOpen_compl.preimage ((continuous_apply i).comp continuous_fst)).inter
      (hW.isOpen_compl.preimage ((continuous_apply j).comp continuous_snd))).inter
      (isOpen_iInter_of_finite fun l ↦ hU.preimage
        (continuous_const.mul ((continuous_apply l).comp continuous_mulC)))
  have hne : O.Nonempty := ⟨(cK K ((s : K) • a), cK K ((t : K) • b)), ⟨hi, hj⟩,
    Set.mem_iInter.2 fun l ↦ by
      change (c : K) * mulC _ _ l ∈ U
      rw [← cK_mul, smul_mul_smul_comm, hab]; simpa using hU0⟩
  have hd' : DenseRange fun (q : Ix Z → ℚ) i ↦ (q i : K) := DenseRange.piMap fun _ ↦ hd
  obtain ⟨⟨p, q⟩, ⟨h1, h2⟩, h3⟩ := (hd'.prodMap hd').exists_mem_open hO hne
  let x := (zb Z).equivFun.symm p
  let y := (zb Z).equivFun.symm q
  have hx : ∀ l, cr l x = p l := fun l ↦ congrFun ((zb Z).equivFun.apply_symm_apply p) l
  have hy : ∀ l, cr l y = q l := fun l ↦ congrFun ((zb Z).equivFun.apply_symm_apply q) l
  have hxy : Box g c (x * y) := fun l ↦ hUg _ (by
    have := Set.mem_iInter.1 h3 l
    change (c : K) * mulC (fun i ↦ (p i : K)) (fun i ↦ (q i : K)) l ∈ U at this
    rw [cr_mul x y l]
    convert this using 1
    simp only [mulC, hx, hy, Rat.cast_mul, Rat.cast_sum])
  rcases h' _ hxy x y rfl with h4 | h4
  · have := hgW _ (h4 i (Finset.mem_univ i))
    rw [one_mul, trd_dual, ← cr, hx] at this
    exact h1 this
  · have := hgW _ (h4 j (Finset.mem_univ j))
    rw [one_mul, trd_dual, ← cr, hy] at this
    exact h2 this

end Split

end

end KernelCore.MP
end
