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
public import DegreeSixKernel.LatticeDecay.Ei.Sys
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Finiteness of double cosets for SL₁(A). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField
open scoped Quaternion

noncomputable section
variable {Z : Setup} {I : Invol Z} {v : Place}

/-- A fixed multiple of a linear map preserves integrality everywhere. -/
theorem exists_at_linear (f : Z.D →ₗ[ℚ] Z.D) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ (v : Place) x, At v x → At v ((d : ℚ) • f x) := by
  obtain ⟨d, hd, h⟩ := exists_nsmul_mem_all fun i ↦ f (zb Z i)
  refine ⟨d, hd, fun v x hx ↦ ?_⟩
  rw [← (zb Z).sum_repr x, map_sum, Finset.smul_sum]
  refine gd_sum _ fun i _ ↦ ?_
  rw [map_smul, smul_comm, natCast_smul_D]
  have := GD.smul (gd_iff.1 hx i) (gd_of_mem (v := v) (h i))
  rwa [add_zero] at this

theorem exists_int_of_gq {q : ℚ} (h : ∀ v, GQ v 0 q) : ∃ z : ℤ, (z : ℚ) = q :=
  exists_int_of_vdeep h

theorem exists_int_of_isIntegral {q : ℚ} (h : IsIntegral ℤ q) : ∃ z : ℤ, (z : ℚ) = q :=
  IsIntegrallyClosed.isIntegral_iff.1 h

theorem abs_le_of_sq_le {a : ℚ} {C : ℕ} (h : a ^ 2 ≤ C) : |a| ≤ C := by
  rw [abs_le]
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · have : a = 0 := by push_cast at h; nlinarith
    simp [this]
  · have : (1 : ℚ) ≤ C := by exact_mod_cast hC
    constructor <;> nlinarith

/-- The reduced norm is bounded on the image of the unit cube under a linear map. -/
theorem exists_nrd_bound_map (f : Z.D →ₗ[ℚ] Z.D) : ∃ C : ℕ, ∀ c : Ix Z → ℚ,
    (∀ i, |c i| ≤ 1) → |nrdQ (f (∑ i, c i • zb Z i))| ≤ C := by
  obtain ⟨C, hC⟩ := exists_nrd_bound (Z := Z)
  obtain ⟨B, hB⟩ := exists_nat_ge (∑ j, ∑ i, |(zb Z).repr (f (zb Z i)) j| + 1)
  have hB0 : (0 : ℚ) < B := by
    have : (0 : ℚ) ≤ ∑ j, ∑ i, |(zb Z).repr (f (zb Z i)) j| := by positivity
    linarith
  refine ⟨B ^ Z.n * C, fun c hc ↦ ?_⟩
  set y := f (∑ i, c i • zb Z i) with hy
  have hb : ∀ j, |(zb Z).repr y j| ≤ B := fun j ↦ by
    have e : (zb Z).repr y j = ∑ i, c i * (zb Z).repr (f (zb Z i)) j := by
      simp [hy, map_sum]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hB)
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ ∑ i, |(zb Z).repr (f (zb Z i)) j|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc i)
  have := hC (fun j ↦ (B : ℚ)⁻¹ * (zb Z).repr y j) fun j ↦ by
    rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hB0, mul_one]; exact hb j
  simp only [mul_smul, ← Finset.smul_sum, Basis.sum_repr, nrdQ_smul, abs_mul, inv_pow, abs_inv,
    abs_pow, Nat.abs_cast] at this
  rw [inv_mul_le_iff₀ (by positivity)] at this
  exact_mod_cast this

namespace Cen

variable (E : Cen I)

/-- The coordinates of an element of `F`. -/
def re (c : E.F) : ℚ := (E.κ.symm c).re
def im (c : E.F) : ℚ := (E.κ.symm c).im

theorem re_add_im (c : E.F) : (E.re c : E.F) + E.im c * E.ω = c := by
  rw [re, im, ← κ_eq, RingEquiv.apply_symm_apply]

theorem eq_of_re_im {c c' : E.F} (h1 : E.re c = E.re c') (h2 : E.im c = E.im c') : c = c' :=
  E.κ.symm.injective (QuadraticAlgebra.ext h1 h2)

theorem norm_re_im (c : E.F) : Algebra.norm ℚ c = E.re c ^ 2 - I.r * E.im c ^ 2 := by
  obtain ⟨z, rfl⟩ := E.κ.surjective c
  rw [norm_κ, QuadraticAlgebra.norm_def, re, im, RingEquiv.symm_apply_apply]; ring

theorem re_rat_mul (q : ℚ) (c : E.F) : E.re (q * c) = q * E.re c ∧ E.im (q * c) = q * E.im c := by
  have : E.κ.symm (q * c) = algebraMap ℚ (K0 I) q * E.κ.symm c :=
    E.κ.injective (by rw [RingEquiv.apply_symm_apply, map_mul, κ_rat,
      RingEquiv.apply_symm_apply])
  simp [re, im, this]

/-- Coordinates of integral elements of `F`. -/
theorem coords_int {c : E.F} (hc : IsIntegral ℤ c) :
    (∃ z : ℤ, (z : ℚ) = 2 * E.re c) ∧ ∃ z : ℤ, (z : ℚ) = 2 * I.r * E.im c := by
  have hc' := E.isIntegral_cjF hc
  have h0 := E.re_add_im c
  have hcj : E.cjF c = E.re c - E.im c * E.ω := by
    rw [← h0]; nth_rw 2 [h0]; nth_rw 2 [h0]
    rw [map_add, map_mul, map_ratCast, map_ratCast, cjF_ω]; ring
  have hω : IsIntegral ℤ E.ω := IsIntegral.of_pow two_pos (by
    rw [sq, ω_sq]; exact isIntegral_algebraMap (R := ℤ) (x := I.r))
  rw [hcj] at hc'
  generalize E.re c = a at *
  generalize E.im c = b at *
  subst h0
  constructor
  · have h := hc.add hc'
    have e : (a : E.F) + b * E.ω + (a - b * E.ω) = algebraMap ℚ E.F (2 * a) := by
      simp; ring
    rw [e] at h
    exact exists_int_of_isIntegral (isIntegral_algebraMap_iff.1 h)
  · have h := hω.mul (hc.sub hc')
    have e : E.ω * ((a : E.F) + b * E.ω - (a - b * E.ω)) = algebraMap ℚ E.F (2 * I.r * b) := by
      simp; linear_combination 2 * (b : E.F) * E.ω_sq
    rw [e] at h
    exact exists_int_of_isIntegral (isIntegral_algebraMap_iff.1 h)

/-- Coordinates of the reduced norm of a locally integral element. -/
theorem coords_N {x : E.A} (hx : At v (E.ι x)) :
    GQ v 0 (2 * E.re (E.N x)) ∧ GQ v 0 (2 * I.r * E.im (E.N x)) := by
  obtain ⟨s, hs, h⟩ := dp_loc_iff.1 hx
  have hi : IsIntegral ℤ (((s : ℚ) : E.F) • x) := by
    have := isIntegral_of_mem Z.maxO.1 h
    rw [← ι_smul_rat] at this
    exact (isIntegral_algHom_iff E.ι.toIntAlgHom E.inj).1 this
  obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := E.coords_int (isIntegral_nr (F := E.F) hi)
  rw [nr_smul, ← Rat.cast_pow, ← N_apply] at hz hw
  obtain ⟨e1, e2⟩ := E.re_rat_mul ((s : ℚ) ^ 3) (E.N x)
  rw [e1] at hz
  rw [e2] at hw
  have key : ∀ (z : ℤ) (q : ℚ), (z : ℚ) = (s : ℚ) ^ 3 * q → GQ v 0 q := fun z q e ↦ by
    have := vdeep_intCast (v := v) z
    rw [← map_intCast (algebraMap ℚ (Kv v)), e, vdeep_zero_iff, map_mul, map_pow,
      map_mul, map_pow, valued_of_notMem hs, one_pow, one_mul, ← vdeep_zero_iff] at this
    rwa [GQ, ← kv_eq]
  exact ⟨key z _ (by rw [hz]; ring), key w _ (by rw [hw]; ring)⟩

/-- A map onto the centralizer commuting with left multiplication, and a second one. -/
theorem exists_maps : ∃ f g : Z.D →ₗ[ℚ] Z.D,
    (∀ x, Commute (f x) I.s ∧ Commute (g x) I.s) ∧
    (∀ a x, Commute a I.s → f (a * x) = a * f x ∧ g (a * x) = a * g x) ∧
    ∀ x, x ≠ 0 → f x ≠ 0 ∨ g x ≠ 0 := by
  obtain ⟨J, hJ, hJa⟩ := exists_anti I
  refine ⟨fPlus I, LinearMap.mulRight ℚ J ∘ₗ fMinus I, fun x ↦ ⟨comm_fPlus I x, ?_⟩,
    fun a x ha ↦ ?_, fun x hx ↦ ?_⟩
  · change fMinus I x * J * I.s = I.s * (fMinus I x * J)
    rw [mul_assoc, hJa, mul_neg, ← mul_assoc, anti_fMinus, neg_mul, neg_neg, mul_assoc]
  · have e : I.s * (a * x) * I.s = a * (I.s * x * I.s) := by
      rw [← mul_assoc, ← ha.eq]; simp only [mul_assoc]
    change _ ∧ fMinus I (a * x) * J = a * (fMinus I x * J)
    rw [fPlus_apply, fPlus_apply, fMinus_apply, fMinus_apply, e]
    constructor
    · rw [mul_add, mul_smul_comm]
    · rw [← mul_assoc a _ J, _root_.mul_sub a, mul_smul_comm]
  · by_contra! h
    obtain ⟨h1, h2⟩ := h
    change fMinus I x * J = 0 at h2
    rw [mul_eq_zero, or_iff_left hJ] at h2
    have := fPlus_add_fMinus I x
    rw [h1, h2, add_zero, eq_comm, smul_eq_zero] at this
    exact hx (this.resolve_left (mul_ne_zero two_ne_zero (r_ne I)))

/-- Uniformly short vectors of `A` in moved lattices. -/
theorem exists_short (V : Finset Place) : ∃ C : ℕ, ∀ x : E.SL, ∃ y : E.A, y ≠ 0 ∧
    |nrdQ (E.ι y)| ≤ C ∧ (∀ v ∉ V, At v (E.ι y)) ∧
    ∀ v ∈ V, At v (E.ι ((E.av x)⁻¹ * y)) := by
  classical
  obtain ⟨f, g, hc, hm, hne⟩ := exists_maps (I := I)
  obtain ⟨d, hd, hfd⟩ := exists_at_linear f
  obtain ⟨d', hd', hgd⟩ := exists_at_linear g
  obtain ⟨C, hC⟩ := exists_nrd_bound_map ((d : ℚ) • f)
  obtain ⟨C', hC'⟩ := exists_nrd_bound_map ((d' : ℚ) • g)
  refine ⟨C + C', fun x ↦ ?_⟩
  obtain ⟨y, hy0, ⟨c, hcc, rfl⟩, ho, hi⟩ := exists_moved_short V x.1
  have key : ∀ (f : Z.D →ₗ[ℚ] Z.D) (d : ℕ), d ≠ 0 → Commute (f (∑ i, c i • zb Z i)) I.s →
      f (∑ i, c i • zb Z i) ≠ 0 → (∀ y, f ((val x.1)⁻¹ * y) = (val x.1)⁻¹ * f y) →
      (∀ (v : Place) x, At v x → At v ((d : ℚ) • f x)) →
      |nrdQ ((d : ℚ) • f (∑ i, c i • zb Z i))| ≤ (C + C' : ℕ) →
      ∃ y : E.A, y ≠ 0 ∧ |nrdQ (E.ι y)| ≤ (C + C' : ℕ) ∧ (∀ v ∉ V, At v (E.ι y)) ∧
        ∀ v ∈ V, At v (E.ι ((E.av x)⁻¹ * y)) := fun f d hd hc h0 hm hfd hC ↦ by
    obtain ⟨w, hw⟩ := E.surj _ (hc.smul_left (d : ℚ))
    refine ⟨w, fun e ↦ smul_ne_zero (Nat.cast_ne_zero.2 hd) h0 (by rw [← hw, e, map_zero]),
      hw ▸ hC, fun v hv ↦ hw ▸ hfd v _ (ho v hv), fun v hv ↦ ?_⟩
    have := hfd v _ (hi v hv)
    rwa [hm, ← mul_smul_comm, ← hw, ← ι_av, ← map_inv₀, ← map_mul] at this
  have hcx : Commute (val x.1)⁻¹ I.s := by rw [← ι_av, ← map_inv₀]; exact E.comm _
  by_cases h : f (∑ i, c i • zb Z i) = 0
  · refine key g d' hd' (hc _).2 ((hne _ hy0).resolve_left (not_not.2 h))
      (fun y ↦ (hm _ y hcx).2) hgd ?_
    push_cast
    exact (hC' c hcc).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · refine key f d hd (hc _).1 h (fun y ↦ (hm _ y hcx).1) hfd ?_
    push_cast
    exact (hC c hcc).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Finitely many elements of `F` with integral coordinates and bounded norm. -/
theorem finite_coords (C : ℕ) : {c : E.F | Algebra.norm ℚ c ≤ C ∧
    (∃ z : ℤ, (z : ℚ) = 2 * E.re c) ∧ ∃ z : ℤ, (z : ℚ) = 2 * I.r * E.im c}.Finite := by
  let B : ℤ := 2 * (-I.r) * C
  let S : Set (ℚ × ℚ) := (fun p : ℤ × ℤ ↦ ((p.1 : ℚ) / 2, (p.2 : ℚ) / (2 * I.r))) ''
    (Set.Icc (-B) B ×ˢ Set.Icc (-B) B)
  have hS : S.Finite := ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _
  have hr := r_neg I
  have hr1 : (I.r : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt I.neg
  have hr0 := r_ne I
  refine Set.Finite.of_finite_image (f := fun c ↦ (E.re c, E.im c)) (hS.subset ?_)
    fun c _ c' _ e ↦ E.eq_of_re_im (congrArg Prod.fst e) (congrArg Prod.snd e)
  rintro _ ⟨c, ⟨hn, ⟨z, hz⟩, ⟨w, hw⟩⟩, rfl⟩
  rw [norm_re_im] at hn
  have h1 : |E.re c| ≤ C := abs_le_of_sq_le (by nlinarith [sq_nonneg (E.im c)])
  have h2 : |E.im c| ≤ C := abs_le_of_sq_le (by nlinarith [sq_nonneg (E.im c), sq_nonneg (E.re c)])
  have hB : (B : ℚ) = 2 * -I.r * C := by simp [B]
  have mem : ∀ (z : ℤ), |(z : ℚ)| ≤ B → z ∈ Set.Icc (-B) B := fun z h ↦ by
    rw [abs_le] at h; exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  refine ⟨(z, w), ⟨mem z ?_, mem w ?_⟩, ?_⟩
  · rw [hz, hB, abs_mul, abs_two]
    have : (0 : ℚ) ≤ C := Nat.cast_nonneg _
    nlinarith
  · rw [hw, hB, abs_mul, abs_mul, abs_two, abs_of_neg hr]
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  · simp only [hz, hw, Prod.mk.injEq]
    constructor <;> field_simp

/-- **Finiteness** of the double cosets. -/
theorem finG (V : Finset Place) : E.sys.FinG (fun _ ↦ True) V := by
  classical
  obtain ⟨C, hC⟩ := E.exists_short V
  have hM : C.factorial ≠ 0 := Nat.factorial_ne_zero C
  obtain ⟨β, _, f, hf⟩ := exists_classes_on (Z := Z) (· ∉ V) hM
  obtain ⟨β', _, f', hf'⟩ := exists_classes_on (Z := Z) (· ∈ V) hM
  choose y hy0 hyC hyo hyi using hC
  have hNi : ∀ x, E.N ((E.av x)⁻¹ * y x) = E.N (y x) := fun x ↦ by simp
  have hni : ∀ x, nrdQ (E.ι ((E.av x)⁻¹ * y x)) = nrdQ (E.ι (y x)) := fun x ↦ by
    rw [nrdQ_ι, nrdQ_ι, hNi]
  have hall : ∀ x v, At v (E.ι (y x)) ∨ At v (E.ι ((E.av x)⁻¹ * y x)) := fun x v ↦
    (em (v ∈ V)).symm.imp (hyo x v) (hyi x v)
  have hco : ∀ x v, GQ v 0 (2 * E.re (E.N (y x))) ∧ GQ v 0 (2 * I.r * E.im (E.N (y x))) :=
    fun x v ↦ (hall x v).elim E.coords_N fun h ↦ hNi x ▸ E.coords_N h
  have hfin := E.finite_coords C
  have := hfin.to_subtype
  let g : E.SL → _ := fun x ↦ (⟨E.N (y x), by
    rw [← nrdQ_ι]; exact (le_abs_self _).trans (hyC x),
    exists_int_of_gq fun v ↦ (hco x v).1, exists_int_of_gq fun v ↦ (hco x v).2⟩ :
      {c : E.F | Algebra.norm ℚ c ≤ C ∧
        (∃ z : ℤ, (z : ℚ) = 2 * E.re c) ∧ ∃ z : ℤ, (z : ℚ) = 2 * I.r * E.im c})
  have hint : ∀ x, ∃ m : ℕ, m ≠ 0 ∧ m ∣ C.factorial ∧ |nrdQ (E.ι (y x))| = m := fun x ↦ by
    obtain ⟨z, hz⟩ := exists_int_of_vdeep (q := nrdQ (E.ι (y x))) fun v ↦ by
      rw [← eq_ratCast (algebraMap ℚ (Kv v))]
      exact (hall x v).elim At.nrd fun h ↦ hni x ▸ h.nrd
    have := hyC x
    rw [← hz, ← Int.cast_abs, Int.abs_eq_natAbs] at this
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact E.ι_ne (hy0 x) (nrdQ_eq_zero.1 (by simpa using hz.symm))
    have hm : z.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hz0
    refine ⟨z.natAbs, hm, Nat.dvd_factorial (Nat.pos_of_ne_zero hm) (by exact_mod_cast this), ?_⟩
    rw [← hz, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
  obtain ⟨N, col, hcol⟩ := exists_col fun x ↦ (g x, f (E.ι (y x)), f' (E.ι ((E.av x)⁻¹ * y x)))
  refine ⟨N, col, fun x x' _ _ e ↦ ?_⟩
  obtain ⟨e0, e1, e2⟩ : g x = g x' ∧ f (E.ι (y x)) = f (E.ι (y x')) ∧
      f' (E.ι ((E.av x)⁻¹ * y x)) = f' (E.ι ((E.av x')⁻¹ * y x')) := by
    simpa using hcol x x' e
  have hn : E.N (y x') = E.N (y x) := (congrArg Subtype.val e0).symm
  obtain ⟨m, hm, hd, habs⟩ := hint x
  refine ⟨E.mkS (y x' * (y x)⁻¹) (by rw [map_mul, N_inv, hn, mul_inv_cancel₀ (E.N_ne (hy0 x))]),
    fun v hv ↦ (E.mem_K0).2 ?_, fun v hv ↦ (E.mem_K0).2 ?_⟩
  · rw [show ∀ w : E.A, ∀ h, E.av (E.sys.f v (E.mkS w h)) = w from fun w h ↦ E.av_mkS w h,
      map_mul, map_inv₀]
    exact at_mul_inv hm (hyo x v hv) habs ((hf _ _ (hyo x') (hyo x) e1.symm v hv).of_dvd hM hd)
  · have := at_mul_inv hm (hyi x' v hv) (by rw [hni, nrdQ_ι, hn, ← nrdQ_ι, habs])
      ((hf' _ _ (hyi x) (hyi x') e2 v hv).of_dvd hM hd)
    change At v (E.ι (E.av ((_ * x)⁻¹ * x')))
    convert this using 1
    simp [mul_inv_rev, mul_assoc]

end Cen

end

end LatticeDecay.Ei
end
