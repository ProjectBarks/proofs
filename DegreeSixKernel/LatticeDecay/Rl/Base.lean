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
public import DegreeSixKernel.LatticeDecay.Ord.Char
public import DegreeSixKernel.LatticeDecay.Sh.Short
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Integer coordinates on the order and finitely many orbits of bounded norm -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Rl

open KernelCore LatticeDecay.Ord DegreeSixKernel Module Polynomial

noncomputable section
/-- Index type of a basis of `D`. -/
abbrev Jx (Z : Setup) : Type := Fin (finrank ℚ Z.D)

/-- A `ℤ`-basis of the order. -/
theorem exists_zb (Z : Setup) : ∃ B : Basis (Jx Z) ℚ Z.D,
    ∀ x, x ∈ Z.O ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = B.repr x i := by
  have : Z.O.IsFullLattice ℚ :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ Z.maxO.1.fg
      span_eq_top := Z.maxO.1.span }
  have := Submodule.IsLattice.finite ℚ Z.O
  have := Submodule.IsLattice.free ℚ Z.O
  let b := (finBasis ℤ Z.O).reindex
    (((finBasis ℤ Z.O).extendOfIsFullLattice ℚ).indexEquiv (finBasis ℚ Z.D))
  let B := b.extendOfIsFullLattice ℚ
  have hB : ∀ i, B i = b i := Basis.extendOfIsFullLattice_apply ℚ b
  refine ⟨B, fun x ↦ ⟨fun hx i ↦ ⟨b.repr ⟨x, hx⟩ i, ?_⟩, fun h ↦ ?_⟩⟩
  · have e : ∑ i, ((b.repr ⟨x, hx⟩ i : ℤ) : ℚ) • B i = x := by
      conv_rhs => rw [show x = Z.O.subtype ⟨x, hx⟩ from rfl, ← b.sum_repr ⟨x, hx⟩]
      simp only [map_sum, map_zsmul, hB, Int.cast_smul_eq_zsmul]; rfl
    have := congrFun (B.repr_sum_self fun i ↦ ((b.repr ⟨x, hx⟩ i : ℤ) : ℚ)) i
    rw [e] at this
    exact this.symm
  · rw [← B.sum_repr x]
    refine Z.O.sum_mem fun i _ ↦ ?_
    obtain ⟨z, hz⟩ := h i
    rw [← hz, hB, Int.cast_smul_eq_zsmul]; exact Z.O.smul_mem z (b i).2

/-- A `ℤ`-basis of the order. -/
def zb (Z : Setup) : Basis (Jx Z) ℚ Z.D := (exists_zb Z).choose

variable {Z : Setup}

theorem mem_O_iff {x : Z.D} : x ∈ Z.O ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = (zb Z).repr x i :=
  (exists_zb Z).choose_spec x

variable (Z) in
/-- The element of the order with given coordinates. -/
def lat : (Jx Z → ℤ) →+ Z.D :=
  AddMonoidHom.mk' (fun w ↦ ∑ i, (w i : ℚ) • zb Z i) fun u w ↦ by
    simp [add_smul, Finset.sum_add_distrib]

theorem repr_lat (w : Jx Z → ℤ) (i : Jx Z) : (zb Z).repr (lat Z w) i = w i :=
  congrFun ((zb Z).repr_sum_self fun i ↦ (w i : ℚ)) i

theorem lat_mem (w : Jx Z → ℤ) : lat Z w ∈ Z.O := mem_O_iff.2 fun i ↦ ⟨w i, (repr_lat w i).symm⟩

theorem lat_inj : Function.Injective (lat Z) := fun u w h ↦ funext fun i ↦ by
  have := congrArg (fun x ↦ (zb Z).repr x i) h
  simpa [repr_lat] using this

theorem exists_lat {x : Z.D} (hx : x ∈ Z.O) : ∃ w, lat Z w = x := by
  choose w hw using mem_O_iff.1 hx
  exact ⟨w, (zb Z).ext_elem fun i ↦ by rw [repr_lat, hw]⟩

theorem lat_smul (m : ℤ) (w : Jx Z → ℤ) : lat Z (m • w) = m • lat Z w := map_zsmul _ _ _

theorem nonempty_jx (Z : Setup) : Nonempty (Jx Z) := ⟨⟨0, finrank_pos⟩⟩

/-- Some positive multiple of `x` lies in the order. -/
theorem exists_den (x : Z.D) : ∃ m : ℕ, m ≠ 0 ∧ (m : ℤ) • x ∈ Z.O := by
  refine ⟨∏ i, ((zb Z).repr x i).den, Finset.prod_ne_zero_iff.2 fun i _ ↦ Rat.den_nz _,
    mem_O_iff.2 fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i ↦ ((zb Z).repr x i).den) (Finset.mem_univ i)
  refine ⟨k * ((zb Z).repr x i).num, ?_⟩
  rw [map_zsmul, Finsupp.smul_apply, hk, zsmul_eq_mul]
  push_cast
  rw [← Rat.den_mul_eq_num]; ring

/-- A common denominator for finitely many elements. -/
theorem exists_den_all {ι : Type} [Fintype ι] (x : ι → Z.D) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ i, (m : ℤ) • x i ∈ Z.O := by
  choose m hm hx using fun i ↦ exists_den (x i)
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ ↦ hm i, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hk, Nat.cast_mul, mul_comm, mul_smul]
  exact Z.O.smul_mem _ (hx i)

/-- A linear endomorphism of `D` has a multiple preserving the order. -/
theorem exists_den_map (f : Z.D →ₗ[ℚ] Z.D) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ x ∈ Z.O, (m : ℤ) • f x ∈ Z.O := by
  obtain ⟨m, hm, h⟩ := exists_den_all fun i ↦ f (zb Z i)
  refine ⟨m, hm, fun x hx ↦ ?_⟩
  obtain ⟨w, rfl⟩ := exists_lat hx
  change (m : ℤ) • f (∑ i, (w i : ℚ) • zb Z i) ∈ _
  rw [map_sum, Finset.smul_sum]
  refine Z.O.sum_mem fun i _ ↦ ?_
  rw [map_smul, Int.cast_smul_eq_zsmul, smul_comm]
  exact Z.O.smul_mem _ (h i)

/-! ## Elements of `Γ` -/

theorem nrdQ_val (g : Z.G) : nrdQ (val g) = 1 := (mem_G_iff _).1 g.2

theorem nrdQ_inv {x : Z.D} (hx : x ≠ 0) : nrdQ x⁻¹ = (nrdQ x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ hx, map_one])

theorem val_inv' (g : Z.G) : val g⁻¹ = (val g)⁻¹ := Units.val_inv_eq_inv_val _

theorem inOS_of_mem {x : Z.D} (hx : x ∈ Z.O) : InOS Z.O ∅ x :=
  ⟨1, ⟨one_ne_zero, fun v hv ↦
    absurd (Nat.dvd_one.1 hv) (Rat.HeightOneSpectrum.prime_natGenerator v).ne_one⟩,
    by simpa using hx⟩

theorem mem_of_inOS {x : Z.D} (h : InOS Z.O ∅ x) : x ∈ Z.O := by
  obtain ⟨m, ⟨hm, hp⟩, hx⟩ := h
  obtain rfl : m = 1 := by
    by_contra h1
    obtain ⟨p, hp', hd⟩ := Nat.exists_prime_and_dvd h1
    exact absurd (hp (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp'⟩) (by
      rwa [show Place.prime (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp'⟩) = p from
        congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).apply_symm_apply ⟨p, hp'⟩)])) (Finset.notMem_empty _)
  simpa using hx

theorem elt_mem (g : Z.Gamma) : Z.elt g ∈ Z.O := mem_of_inOS g.2.1

theorem elt_inj : Function.Injective (Z.elt) := fun _ _ e ↦
  Subtype.ext (Subtype.ext (Units.ext e))

theorem elt_mul (g h : Z.Gamma) : Z.elt (g * h) = Z.elt g * Z.elt h := rfl
theorem elt_inv (g : Z.Gamma) : Z.elt g⁻¹ = (Z.elt g)⁻¹ := val_inv' _

/-- The element of `Γ` with underlying element `x`. -/
def mkΓ (x : Z.D) (hx : x ∈ Z.O) (h : nrdQ x = 1) : Z.Gamma :=
  ⟨⟨Units.mk0 x (by rintro rfl; simp at h), (mem_G_iff _).2 h⟩, inOS_of_mem hx, by
    rw [val_inv']; exact inOS_of_mem (inv_mem_O hx h)⟩

theorem elt_mkΓ (x : Z.D) (hx : x ∈ Z.O) (h : nrdQ x = 1) : Z.elt (mkΓ x hx h) = x := rfl

/-! ## Orbits -/

/-- `nrd(y) y⁻¹` lies in the order. -/
theorem exists_adj {y : Z.D} (hy : y ∈ Z.O) (hy0 : y ≠ 0) :
    ∃ z : ℤ, (z : ℚ) = nrdQ y ∧ z • y⁻¹ ∈ Z.O := by
  obtain ⟨f, -, -, hf⟩ := exists_chr_int (isIntegral_of_mem Z.maxO.1 hy)
  have hf' := hasChar_iff.1 hf
  let z : ℤ := (-1) ^ Z.n * f.coeff 0
  have hz : (z : ℚ) = nrdQ y := by
    change _ = (-1) ^ Z.n * (chr y).coeff 0
    rw [← hf', castP, coeff_map]; simp [z]
  refine ⟨z, hz, ?_⟩
  have h0 : aeval y f = 0 := by
    rw [← aeval_map_algebraMap ℚ]; exact (congrArg (aeval y) hf').trans (aeval_chr y)
  have h1 := congrArg (aeval y) (X_mul_divX_add f)
  rw [h0, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h1
  have h2 : f.coeff 0 • y⁻¹ = -aeval y f.divX := by
    rw [zsmul_eq_mul, ← eq_intCast (algebraMap ℤ Z.D), Algebra.commutes,
      ← neg_neg (algebraMap ℤ Z.D _), ← h1, mul_neg, inv_mul_cancel_left₀ hy0]
  rw [show z • y⁻¹ = ((-1) ^ Z.n : ℤ) • (f.coeff 0 • y⁻¹) from mul_smul _ _ _, h2]
  refine Z.O.smul_mem _ (Z.O.neg_mem ?_)
  exact aeval_mem_subring (toSubalg Z.maxO.1).toSubring
    (fun a ↦ (toSubalg Z.maxO.1).algebraMap_mem a) hy _

/-- Elements of `O` of bounded nonzero norm fall into finitely many `Γ`-orbits; the
translating element is a quotient of two such elements. -/
theorem exists_orbits (P : Z.D → Prop) (C : ℕ) : ∃ R : Set Z.D, R.Finite ∧
    (∀ r ∈ R, r ≠ 0 ∧ P r) ∧
    ∀ y ∈ Z.O, y ≠ 0 → P y → |nrdQ y| ≤ C → ∃ r ∈ R, ∃ γ : Z.Gamma, Z.elt γ * r = y := by
  classical
  let M := C.factorial
  have hM : M ≠ 0 := Nat.factorial_ne_zero C
  have : NeZero M := ⟨hM⟩
  let Q : Z.D → Prop := fun y ↦ y ∈ Z.O ∧ y ≠ 0 ∧ P y ∧ |nrdQ y| ≤ C
  have key : ∀ y : {y // Q y}, ∃ z : ℤ, (z : ℚ) = nrdQ y.1 ∧ z.natAbs ≤ C ∧
      (M : ℤ) • y.1⁻¹ ∈ Z.O := fun y ↦ by
    obtain ⟨z, hz, hadj⟩ := exists_adj y.2.1 y.2.2.1
    have hC := y.2.2.2.2
    rw [← hz, ← Int.cast_abs, Int.abs_eq_natAbs] at hC
    have hC' : z.natAbs ≤ C := by exact_mod_cast hC
    have hz0 : z ≠ 0 := fun e ↦ y.2.2.1 (nrdQ_eq_zero.1 (by rw [← hz, e]; simp))
    obtain ⟨k, hk⟩ : z ∣ (M : ℤ) := Int.dvd_natCast.2
      (Nat.dvd_factorial (Int.natAbs_pos.2 hz0) hC')
    exact ⟨z, hz, hC', by rw [hk, mul_comm, mul_smul]; exact Z.O.smul_mem _ hadj⟩
  choose z hz hzC hadj using key
  choose w hw using fun y : {y // Q y} ↦ exists_lat y.2.1
  let col : {y // Q y} → Finset.Icc (-(C : ℤ)) C × (Jx Z → ZMod M) := fun y ↦
    (⟨z y, by have := hzC y; rw [Finset.mem_Icc]; omega⟩, fun i ↦ w y i)
  let rep : Set.range col → {y // Q y} := fun r ↦ r.2.choose
  refine ⟨Set.range fun r ↦ (rep r).1, Set.finite_range _, ?_, fun y hy hy0 hP hyC ↦ ?_⟩
  · rintro _ ⟨r, rfl⟩; exact ⟨(rep r).2.2.1, (rep r).2.2.2.1⟩
  let y' : {y // Q y} := ⟨y, hy, hy0, hP, hyC⟩
  let k : Set.range col := ⟨col y', y', rfl⟩
  have e : col (rep k) = col y' := k.2.choose_spec
  have hk : (rep k).1 ∈ Set.range fun r ↦ (rep r).1 := ⟨k, rfl⟩
  generalize rep k = r at e hk
  refine ⟨_, hk, ?_⟩
  have hn : nrdQ y = nrdQ r.1 := by
    rw [show nrdQ y = z y' from (hz y').symm, ← hz r,
      show z r = z y' from congrArg (fun c ↦ c.1.1) e]
  have hd : ∀ i, ∃ c : ℤ, w y' i - w r i = M * c := fun i ↦
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) i)
  choose c hc using hd
  have hdiff : y - r.1 = (M : ℤ) • lat Z c := by
    rw [← lat_smul, show y = lat Z (w y') from (hw y').symm, ← hw r, ← map_sub]
    exact congrArg _ (funext hc)
  have hr0 := r.2.2.1
  refine ⟨mkΓ (y * r.1⁻¹) ?_ (by
    rw [map_mul, nrdQ_inv hr0, hn, mul_inv_cancel₀ (nrdQ_eq_zero.not.2 hr0)]), ?_⟩
  · have : y * r.1⁻¹ = 1 + lat Z c * ((M : ℤ) • r.1⁻¹) := by
      rw [mul_smul_comm, ← smul_mul_assoc, ← hdiff, sub_mul, mul_inv_cancel₀ hr0]; abel
    rw [this]
    exact Z.O.add_mem Z.maxO.1.one_mem (Z.maxO.1.mul_mem _ (lat_mem c) _ (hadj r))
  · exact inv_mul_cancel_right₀ hr0 y

end

end LatticeDecay.Rl
end
