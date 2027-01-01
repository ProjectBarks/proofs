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
public import DegreeSixKernel.KernelCore.Ord.Norm
public import DegreeSixKernel.KernelCore.Ord.Val
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The order and its local completions -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KernelCore.Ord

open KernelCore DegreeSixKernel NumberField TensorProduct Module WithZero IsDedekindDomain KernelCore.Ord

noncomputable section
/-! ## Scalars -/

section Scal

variable {v : Place}

/-- `q` is an algebraic integer. -/
def IsInt (q : ℚ) : Prop := ∃ r : 𝓞 ℚ, (r : ℚ) = q

theorem isInt_coe (r : 𝓞 ℚ) : IsInt (r : ℚ) := ⟨r, rfl⟩

theorem IsInt.add {a b : ℚ} (ha : IsInt a) (hb : IsInt b) : IsInt (a + b) := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; exact ⟨a + b, by simp⟩

theorem IsInt.mul {a b : ℚ} (ha : IsInt a) (hb : IsInt b) : IsInt (a * b) := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; exact ⟨a * b, by simp⟩

theorem IsInt.neg {a : ℚ} (ha : IsInt a) : IsInt (-a) := by
  obtain ⟨a, rfl⟩ := ha; exact ⟨-a, by simp⟩

theorem IsInt.natCast (n : ℕ) : IsInt (n : ℚ) := ⟨n, by simp⟩

theorem IsInt.intCast (n : ℤ) : IsInt (n : ℚ) := ⟨n, by simp⟩

theorem IsInt.zero : IsInt (0 : ℚ) := ⟨0, by simp⟩

theorem IsInt.vdeep {a : ℚ} (ha : IsInt a) : VDeep v 0 (kv v a) := by
  obtain ⟨a, rfl⟩ := ha; exact vdeep_int a

theorem isInt_of_vdeep {a : ℚ} (h : ∀ v : Place, VDeep v 0 (kv v a)) : IsInt a :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ a fun v ↦ by
    rw [← valued_kv]; exact vdeep_zero_iff.1 (h v)

/-- A common natural denominator. -/
theorem exists_nat_den {ι : Type} [Finite ι] (f : ι → ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, IsInt ((n : ℚ) * f i) := by
  classical
  have := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic ℤ ℚ := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).2 inferInstance
  obtain ⟨z, hz, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image f)
  refine ⟨z.natAbs, Int.natAbs_ne_zero.2 hz, fun i ↦ ?_⟩
  have hi := h (f i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [zsmul_eq_mul] at hi
  rcases Int.natAbs_eq z with e | e
  · rw [e, Int.cast_natCast] at hi; exact ⟨⟨_, hi⟩, rfl⟩
  · rw [e, Int.cast_neg, Int.cast_natCast, neg_mul] at hi
    have := hi.neg; rw [neg_neg] at this; exact ⟨⟨_, this⟩, rfl⟩

theorem notMem_mul {s t : 𝓞 ℚ} (hs : s ∉ v.asIdeal) (ht : t ∉ v.asIdeal) :
    s * t ∉ v.asIdeal := fun h ↦ (v.isPrime.mem_or_mem h).elim hs ht

theorem one_notMem (v : Place) : (1 : 𝓞 ℚ) ∉ v.asIdeal :=
  fun h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem valued_of_notMem {s : 𝓞 ℚ} (hs : s ∉ v.asIdeal) : Valued.v (kv v (s : ℚ)) = 1 := by
  rw [valued_kv]
  exact (v.valuation_of_algebraMap (K := ℚ) s).trans
    ((HeightOneSpectrum.intValuation_eq_one_iff).2 hs)

theorem coe_add (a b : 𝓞 ℚ) : ((a + b : 𝓞 ℚ) : ℚ) = a + b := by simp
theorem coe_mul (a b : 𝓞 ℚ) : ((a * b : 𝓞 ℚ) : ℚ) = a * b := by simp
theorem kv_mul (a b : ℚ) : kv v (a * b) = kv v a * kv v b := map_mul _ _ _
theorem kv_inv (a : ℚ) : kv v a⁻¹ = (kv v a)⁻¹ := map_inv₀ _ _
theorem kv_nat (n : ℕ) : kv v (n : ℚ) = n := map_natCast _ _

theorem coe_ne_zero {s : 𝓞 ℚ} (hs : s ≠ 0) : (s : ℚ) ≠ 0 := by simpa using hs

theorem ne_zero_of_notMem {s : 𝓞 ℚ} (hs : s ∉ v.asIdeal) : s ≠ 0 :=
  fun e ↦ hs (e ▸ v.asIdeal.zero_mem)

theorem exists_valued_eq {x : Kv v} (hx : x ≠ 0) : ∃ j : ℤ, Valued.v x = exp (-j) :=
  ⟨-log (Valued.v x), by rw [neg_neg, exp_log (by simpa using hx)]⟩

theorem vdeep_self {j : ℤ} {c : Kv v} (hc : Valued.v c = exp (-j)) : VDeep v j c := hc.le

theorem valued_inv_eq {j : ℤ} {c : Kv v} (hc : Valued.v c = exp (-j)) :
    Valued.v c⁻¹ = exp (-(-j)) := by rw [map_inv₀, hc, exp_neg, inv_inv, neg_neg]

theorem kv_coe (r : 𝓞 ℚ) : kv v (r : ℚ) = algebraMap (𝓞 ℚ) (Kv v) r :=
  (IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ (Kv v) r).symm

theorem exists_int_near' {x : Kv v} (hx : VDeep v 0 x) (j : ℤ) :
    ∃ r : 𝓞 ℚ, VDeep v j (x - kv v r) := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (vdeep_mem_nhds x j)
  obtain ⟨r, hr⟩ := exists_int_near v (Valued.toNormedField.norm_le_one_iff.2
    (vdeep_zero_iff.1 hx)) hε
  refine ⟨r, ?_⟩
  have : VDeep v j (algebraMap (𝓞 ℚ) (Kv v) r - x) := h (by rwa [Metric.mem_ball, dist_eq_norm])
  rw [kv_coe]; simpa using vd_neg this

theorem exists_den_of_vdeep {c : ℚ} (h : VDeep v 0 (kv v c)) :
    ∃ s : 𝓞 ℚ, s ∉ v.asIdeal ∧ IsInt ((s : ℚ) * c) := by
  rw [vdeep_zero_iff, valued_kv] at h
  obtain ⟨n, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer c h
  exact ⟨d, d.2, n, by rw [mul_comm]; exact e.symm⟩

theorem exists_den_of_vdeep_all {ι : Type} [Fintype ι] (f : ι → ℚ)
    (h : ∀ i, VDeep v 0 (kv v (f i))) :
    ∃ s : 𝓞 ℚ, s ∉ v.asIdeal ∧ ∀ i, IsInt ((s : ℚ) * f i) := by
  choose s hs hin using fun i ↦ exists_den_of_vdeep (h i)
  refine ⟨∏ i, s i, prod_mem (S := v.asIdeal.primeCompl) fun i _ ↦ hs i, fun i ↦ ?_⟩
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  rw [ht, mul_comm (s i), RingOfIntegers.coe_eq_algebraMap, map_mul, mul_assoc]
  exact (isInt_coe t).mul (hin i)

end Scal

/-! ## The global order -/

variable {Z : Setup} {v : Place}

theorem int_smul_mem (r : 𝓞 ℚ) {x : Z.D} (hx : x ∈ Z.O) : (r : ℚ) • x ∈ Z.O := by
  obtain ⟨z, rfl⟩ := exists_int_eq r
  rw [show ((z : 𝓞 ℚ) : ℚ) = (z : ℚ) by simp, Int.cast_smul_eq_zsmul]
  exact Z.O.smul_mem z hx

theorem IsInt.smul_mem {a : ℚ} (ha : IsInt a) {x : Z.D} (hx : x ∈ Z.O) : a • x ∈ Z.O := by
  obtain ⟨r, rfl⟩ := ha; exact int_smul_mem r hx

theorem natCast_smul_D (n : ℕ) (x : Z.D) : (n : ℚ) • x = (n : ℤ) • x := by
  rw [natCast_zsmul, Nat.cast_smul_eq_nsmul]

theorem mem_O_of_isInt {x : Z.D} (h : ∀ i, IsInt ((ob Z).repr x i)) : x ∈ Z.O := by
  rw [← (ob Z).sum_repr x]
  exact Z.O.sum_mem fun i _ ↦ (h i).smul_mem (ob_mem i)

theorem repr_smul (a : ℚ) (x : Z.D) (i : Ix Z) : (ob Z).repr (a • x) i = a * (ob Z).repr x i := by
  simp

theorem exists_nat_mem (x : Z.D) : ∃ n : ℕ, n ≠ 0 ∧ (n : ℚ) • x ∈ Z.O :=
  let ⟨n, hn, h⟩ := exists_nat_den fun i ↦ (ob Z).repr x i
  ⟨n, hn, mem_O_of_isInt fun i ↦ by rw [repr_smul]; exact h i⟩

theorem exists_cond (Z : Setup) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ Z.O, ∀ i, IsInt ((n : ℚ) * (ob Z).repr x i) := by
  obtain ⟨s, hs⟩ := Z.maxO.1.fg
  obtain ⟨n, hn, h⟩ := exists_nat_den fun p : s × Ix Z ↦ (ob Z).repr p.1 p.2
  refine ⟨n, hn, fun x hx ↦ ?_⟩
  have hx' : x ∈ Submodule.span ℤ (s : Set Z.D) := by rw [hs]; exact hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact fun i ↦ h (⟨y, hy⟩, i)
  | zero => exact fun i ↦ by simpa using IsInt.zero
  | add y z _ _ hy hz => exact fun i ↦ by simpa [mul_add] using (hy i).add (hz i)
  | smul a y _ hy =>
    intro i
    rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, mul_left_comm]
    exact (IsInt.intCast a).mul (hy i)

/-- A natural number carrying `O` into the coordinate lattice of `ob`. -/
def cond (Z : Setup) : ℕ := (exists_cond Z).choose

theorem cond_ne (Z : Setup) : cond Z ≠ 0 := (exists_cond Z).choose_spec.1

theorem isInt_cond {x : Z.D} (hx : x ∈ Z.O) (i : Ix Z) :
    IsInt ((cond Z : ℚ) * (ob Z).repr x i) := (exists_cond Z).choose_spec.2 x hx i

theorem inNO_one {x : Z.D} : Z.InNO 1 x ↔ x ∈ Z.O := by simp [Setup.InNO]

theorem inNO_iff_smul {n : ℕ} (hn : n ≠ 0) {x : Z.D} :
    Z.InNO n x ↔ (n : ℚ)⁻¹ • x ∈ Z.O := by
  have h0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [← natCast_smul_D, inv_smul_smul₀ h0]
  · exact fun h ↦ ⟨_, h, by rw [← natCast_smul_D, smul_inv_smul₀ h0]⟩

/-- `x` lies in the localization of `O` at `v`. -/
def Locz (v : Place) (x : Z.D) : Prop := ∃ s : 𝓞 ℚ, s ∉ v.asIdeal ∧ (s : ℚ) • x ∈ Z.O

theorem locz_of_mem {x : Z.D} (hx : x ∈ Z.O) : Locz v x := ⟨1, one_notMem v, by simpa using hx⟩

/-- The ideal of denominators of `x`. -/
def denI (x : Z.D) : Ideal (𝓞 ℚ) where
  carrier := {s | (s : ℚ) • x ∈ Z.O}
  add_mem' {a b} ha hb := by
    change ((a + b : 𝓞 ℚ) : ℚ) • x ∈ Z.O
    rw [coe_add, add_smul]; exact Z.O.add_mem ha hb
  zero_mem' := by change ((0 : 𝓞 ℚ) : ℚ) • x ∈ Z.O; simp
  smul_mem' a b hb := by
    change ((a * b : 𝓞 ℚ) : ℚ) • x ∈ Z.O
    rw [coe_mul, mul_smul]; exact int_smul_mem a hb

theorem mem_O_of_locz {x : Z.D} (h : ∀ v, Locz v x) : x ∈ Z.O := by
  by_contra hx
  have hne : denI x ≠ ⊤ := fun e ↦ hx (by
    have : (1 : 𝓞 ℚ) ∈ denI x := e ▸ Submodule.mem_top
    change ((1 : 𝓞 ℚ) : ℚ) • x ∈ Z.O at this
    simpa using this)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨s, hs, hsx⟩ := h ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM
    (RingOfIntegers.not_isField ℚ)⟩
  exact hs (hle hsx)

theorem inOS_empty_iff {x : Z.D} : InOS Z.O ∅ x ↔ x ∈ Z.O := by
  constructor
  · rintro ⟨m, ⟨hm, h⟩, hx⟩
    obtain rfl : m = 1 := by
      by_contra h1
      have hp := Nat.minFac_prime h1
      exact absurd (h (placeOf _ hp) (by rw [prime_placeOf]; exact Nat.minFac_dvd m)) (by simp)
    simpa using hx
  · exact fun hx ↦ ⟨1, ⟨one_ne_zero, fun v hv ↦
      absurd (Nat.dvd_one.1 hv) (prime_prime v).ne_one⟩, by simpa using hx⟩

/-! ## Local lattices -/

theorem loc_apply (x : Z.D) : Z.loc v x = (1 : Kv v) ⊗ₜ x := rfl

@[simp] theorem co_loc (x : Z.D) (i : Ix Z) : co (Kv v) (Z.loc v x) i = kv v ((ob Z).repr x i) := by
  rw [loc_apply, co_tmul, one_mul]

theorem sum_co' (x : Z.Dv v) : ∑ i, co (Kv v) x i • Z.loc v (ob Z i) = x := sum_co x

theorem loc_smul (q : ℚ) (x : Z.D) : Z.loc v (q • x) = kv v q • Z.loc v x := by
  rw [map_smul, algebraMap_smul]

/-- The lattice `ϖ^n (O ⊗ O_v)`. -/
def dpG (v : Place) (n : ℤ) : AddSubgroup (Z.Dv v) :=
  AddSubgroup.closure {x | ∃ r : Kv v, VDeep v n r ∧ ∃ y ∈ Z.O, x = r • Z.loc v y}

/-- `x ∈ ϖ^n (O ⊗ O_v)`, for any integer `n`. -/
def Dp (v : Place) (n : ℤ) (x : Z.Dv v) : Prop := x ∈ dpG v n

theorem inOv_iff {n : ℕ} {x : Z.Dv v} : Z.InOv v n x ↔ Dp v n x := Iff.rfl

theorem dp_gen {n : ℤ} {r : Kv v} {y : Z.D} (hr : VDeep v n r) (hy : y ∈ Z.O) :
    Dp v n (r • Z.loc v y) := AddSubgroup.subset_closure ⟨r, hr, y, hy, rfl⟩

theorem dp_zero (n : ℤ) : Dp v n (0 : Z.Dv v) := zero_mem (dpG v n)

theorem Dp.add {n : ℤ} {x y : Z.Dv v} (hx : Dp v n x) (hy : Dp v n y) : Dp v n (x + y) :=
  (dpG v n).add_mem hx hy

theorem Dp.neg {n : ℤ} {x : Z.Dv v} (hx : Dp v n x) : Dp v n (-x) := (dpG v n).neg_mem hx

theorem Dp.sub {n : ℤ} {x y : Z.Dv v} (hx : Dp v n x) (hy : Dp v n y) : Dp v n (x - y) :=
  (dpG v n).sub_mem hx hy

theorem dp_sum {ι : Type} (s : Finset ι) {n : ℤ} {f : ι → Z.Dv v}
    (h : ∀ i ∈ s, Dp v n (f i)) : Dp v n (∑ i ∈ s, f i) := sum_mem h

theorem Dp.ind {n : ℤ} {x : Z.Dv v} {P : Z.Dv v → Prop} (hx : Dp v n x)
    (gen : ∀ r y, VDeep v n r → y ∈ Z.O → P (r • Z.loc v y)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (neg : ∀ x, P x → P (-x)) : P x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨r, hr, y, hy, rfl⟩ := hx; exact gen r y hr hy
  | zero => exact zero
  | add x y _ _ a b => exact add x y a b
  | neg x _ a => exact neg x a

/-- Images under additive maps. -/
theorem Dp.map {n : ℤ} {x : Z.Dv v} {A : Type} [AddCommGroup A] (f : Z.Dv v →+ A)
    (H : AddSubgroup A) (hx : Dp v n x)
    (gen : ∀ r y, VDeep v n r → y ∈ Z.O → f (r • Z.loc v y) ∈ H) : f x ∈ H :=
  hx.ind (P := fun x ↦ f x ∈ H) gen (by rw [map_zero]; exact H.zero_mem)
    (fun _ _ a b ↦ by rw [map_add]; exact H.add_mem a b)
    (fun _ a ↦ by rw [map_neg]; exact H.neg_mem a)

theorem Dp.mono {m n : ℤ} {x : Z.Dv v} (hx : Dp v n x) (h : m ≤ n) : Dp v m x :=
  hx.map (AddMonoidHom.id _) (dpG v m) fun _ _ hr hy ↦ dp_gen (vd_mono hr h) hy

theorem Dp.smul {m n : ℤ} {r : Kv v} {x : Z.Dv v} (hr : VDeep v m r) (hx : Dp v n x) :
    Dp v (m + n) (r • x) :=
  hx.map (DistribSMul.toAddMonoidHom _ r) (dpG v (m + n)) fun s y hs hy ↦ by
    change Dp v _ (r • s • _)
    rw [smul_smul]; exact dp_gen (vd_mul hr hs) hy

theorem Dp.smul0 {n : ℤ} {r : Kv v} {x : Z.Dv v} (hr : VDeep v 0 r) (hx : Dp v n x) :
    Dp v n (r • x) := by simpa using Dp.smul hr hx

theorem Dp.smul0' {n : ℤ} {r : Kv v} {x : Z.Dv v} (hr : VDeep v n r) (hx : Dp v 0 x) :
    Dp v n (r • x) := by simpa using Dp.smul hr hx

theorem dp_loc {x : Z.D} (hx : x ∈ Z.O) : Dp v 0 (Z.loc v x) := by
  simpa using dp_gen (v := v) vdeep_one hx

theorem dp_one : Dp v 0 (1 : Z.Dv v) := by simpa using dp_loc (v := v) Z.maxO.1.one_mem

theorem dp_smul_of_eq {n j : ℤ} {c : Kv v} {x : Z.Dv v} (hc : Valued.v c = exp (-j)) :
    Dp v (j + n) (c • x) ↔ Dp v n x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (vdeep_self hc)⟩
  have := h.smul (vdeep_self (valued_inv_eq hc))
  rwa [inv_smul_smul₀ (ne_zero_of_valued hc), neg_add_cancel_left] at this

theorem dp_of_eq {j : ℤ} {c : Kv v} {x : Z.Dv v} (hc : Valued.v c = exp (-j)) :
    Dp v j x ↔ Dp v 0 (c⁻¹ • x) := by
  rw [← dp_smul_of_eq (n := 0) hc, add_zero, smul_inv_smul₀ (ne_zero_of_valued hc)]

theorem Dp.mul {m n : ℤ} {x y : Z.Dv v} (hx : Dp v m x) (hy : Dp v n y) :
    Dp v (m + n) (x * y) :=
  hx.map (AddMonoidHom.mulRight y) (dpG v (m + n)) fun r a hr ha ↦
    hy.map (AddMonoidHom.mulLeft (r • Z.loc v a)) (dpG v (m + n)) fun s b hs hb ↦ by
      change Dp v _ (r • Z.loc v a * s • Z.loc v b)
      rw [smul_mul_smul_comm, ← map_mul]; exact dp_gen (vd_mul hr hs) (Z.maxO.1.mul_mem _ ha _ hb)

theorem Dp.mul' {x y : Z.Dv v} (hx : Dp v 0 x) (hy : Dp v 0 y) : Dp v 0 (x * y) := by
  simpa using hx.mul hy

theorem Dp.mul0 {n : ℤ} {x y : Z.Dv v} (hx : Dp v 0 x) (hy : Dp v n y) : Dp v n (x * y) := by
  simpa using hx.mul hy

theorem Dp.mul0' {n : ℤ} {x y : Z.Dv v} (hx : Dp v n x) (hy : Dp v 0 y) : Dp v n (x * y) := by
  simpa using hx.mul hy

/-! ## Comparison with coordinates -/

/-- Every coordinate has depth at least `n`. -/
def Cd (v : Place) (n : ℤ) (x : Z.Dv v) : Prop := ∀ i, VDeep v n (co (Kv v) x i)

theorem Cd.dp {n : ℤ} {x : Z.Dv v} (h : Cd v n x) : Dp v n x := by
  rw [← sum_co' x]; exact dp_sum _ fun i _ ↦ dp_gen (h i) (ob_mem i)

theorem Dp.cd {n : ℤ} {x : Z.Dv v} (h : Dp v n x) : Cd v (n - ordN v (cond Z)) x := by
  intro i
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r, hr, y, hy, rfl⟩ := hx
    have := (isInt_cond hy i).vdeep (v := v)
    rw [kv_mul, kv_nat] at this
    have h2 : VDeep v (-(ordN v (cond Z) : ℤ)) (kv v ((ob Z).repr y i)) :=
      (vdeep_mul_of_eq (valued_natCast (cond_ne Z))).1 (by simpa using this)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, co_loc, sub_eq_add_neg]
    exact vd_mul hr h2
  | zero => simpa using vdeep_null _
  | add x y _ _ a b => simpa using vd_add a b
  | neg x _ a => simpa using vd_neg a

theorem exists_cd (x : Z.Dv v) : ∃ n : ℕ, Cd v (-n) x := exists_vdeep_all _

theorem exists_dp (x : Z.Dv v) : ∃ n : ℕ, Dp v (-n) x :=
  let ⟨n, h⟩ := exists_cd x; ⟨n, h.dp⟩

theorem exists_dp_all {ι : Type} [Finite ι] (f : ι → Z.Dv v) : ∃ n : ℕ, ∀ i, Dp v (-n) (f i) :=
  let ⟨n, h⟩ := exists_vdeep_all fun p : ι × Ix Z ↦ co (Kv v) (f p.1) p.2
  ⟨n, fun i ↦ Cd.dp fun j ↦ h (i, j)⟩

theorem eq_zero_of_forall_dp {x : Z.Dv v} (h : ∀ n : ℕ, Dp v n x) : x = 0 :=
  (co (Kv v)).map_eq_zero_iff.1 (funext fun i ↦ eq_zero_of_forall_vdeep fun n ↦ by
    simpa using (h (n + ordN v (cond Z))).cd i)

theorem exists_dp_linear (f : Z.Dv v →ₗ[Kv v] Kv v) :
    ∃ k : ℕ, ∀ n x, Dp v n x → VDeep v (n - k) (f x) := by
  obtain ⟨k, hk⟩ := exists_vdeep_all fun i ↦ f (Z.loc v (ob Z i))
  refine ⟨ordN v (cond Z) + k, fun n x hx ↦ ?_⟩
  rw [← sum_co' x, map_sum]
  refine vdeep_sum _ fun i _ ↦ ?_
  rw [map_smul, show n - ((ordN v (cond Z) + k : ℕ) : ℤ) = n - ordN v (cond Z) + -k by
    push_cast; ring]
  exact vd_mul (hx.cd i) (hk i)

theorem exists_dp_linear' (f : Z.Dv v →ₗ[Kv v] Z.Dv v) :
    ∃ k : ℕ, ∀ n x, Dp v n x → Dp v (n - k) (f x) := by
  obtain ⟨k, hk⟩ := exists_dp_all fun i ↦ f (Z.loc v (ob Z i))
  refine ⟨ordN v (cond Z) + k, fun n x hx ↦ ?_⟩
  rw [← sum_co' x, map_sum]
  refine dp_sum _ fun i _ ↦ ?_
  rw [map_smul, show n - ((ordN v (cond Z) + k : ℕ) : ℤ) = n - ordN v (cond Z) + -k by
    push_cast; ring]
  exact Dp.smul (hx.cd i) (hk i)

/-! ## Density and the local-global principle -/

theorem exists_near {x : Z.Dv v} (hx : Dp v 0 x) (n : ℤ) :
    ∃ y ∈ Z.O, Dp v n (x - Z.loc v y) := by
  refine hx.ind (P := fun x ↦ ∃ y ∈ Z.O, Dp v n (x - Z.loc v y)) (fun r y hr hy ↦ ?_)
    ⟨0, Z.O.zero_mem, by simpa using dp_zero n⟩ ?_ ?_
  · obtain ⟨s, hs⟩ := exists_int_near' hr n
    exact ⟨_, int_smul_mem s hy, by rw [loc_smul, ← sub_smul]; exact dp_gen hs hy⟩
  · rintro x x' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    exact ⟨y + y', Z.O.add_mem hy hy', by rw [map_add, add_sub_add_comm]; exact h.add h'⟩
  · rintro x ⟨y, hy, h⟩
    exact ⟨-y, Z.O.neg_mem hy, by rw [map_neg, neg_sub_neg, ← neg_sub]; exact h.neg⟩

theorem exists_near_k (x : Z.Dv v) (n : ℤ) : ∃ y : Z.D, Dp v n (x - Z.loc v y) := by
  obtain ⟨m, hm⟩ := exists_dp x
  have hc := valued_pw (v := v) m
  obtain ⟨y, -, hy⟩ := exists_near (x := pw v m • x)
    (by simpa using (dp_smul_of_eq hc).2 hm) (m + n)
  have e : ∀ w : Place, kv w (((unif w) ^ m : 𝓞 ℚ) : ℚ) = pw w m := fun w ↦ by
    rw [kv_coe, map_pow]; rfl
  refine ⟨(((unif v) ^ m : 𝓞 ℚ) : ℚ)⁻¹ • y, (dp_smul_of_eq hc).1 ?_⟩
  rwa [smul_sub, loc_smul, smul_smul, kv_inv, e, mul_inv_cancel₀ (ne_zero_of_valued hc),
    one_smul]

theorem dp_loc_iff {x : Z.D} : Dp v 0 (Z.loc v x) ↔ Locz v x := by
  constructor
  · intro hx
    obtain ⟨y, hy, hd⟩ := exists_near hx (ordN v (cond Z))
    have hd' := hd.cd
    rw [sub_self, ← map_sub] at hd'
    obtain ⟨s, hs, hin⟩ := exists_den_of_vdeep_all (v := v)
      (fun i ↦ (ob Z).repr (x - y) i) fun i ↦ by simpa using hd' i
    refine ⟨s, hs, ?_⟩
    have := Z.O.add_mem (mem_O_of_isInt (x := (s : ℚ) • (x - y)) fun i ↦ by
      rw [repr_smul]; exact hin i) (int_smul_mem s hy)
    rwa [← smul_add, sub_add_cancel] at this
  · rintro ⟨s, hs, hsx⟩
    have := (dp_loc (v := v) hsx).smul0 (vdeep_inv (valued_of_notMem hs))
    rwa [loc_smul, inv_smul_smul₀ (by
      simpa using coe_ne_zero (ne_zero_of_notMem hs))] at this

theorem mem_O_iff_dp {x : Z.D} : x ∈ Z.O ↔ ∀ v, Dp v 0 (Z.loc v x) :=
  ⟨fun h _ ↦ dp_loc h, fun h ↦ mem_O_of_locz fun v ↦ dp_loc_iff.1 (h v)⟩

theorem inNO_iff' {n : ℕ} (hn : n ≠ 0) (x : Z.D) :
    Z.InNO n x ↔ ∀ v, Dp v (ordN v n) (Z.loc v x) := by
  rw [inNO_iff_smul hn, mem_O_iff_dp]
  refine forall_congr' fun v ↦ ?_
  rw [dp_of_eq (valued_natCast hn), loc_smul, kv_inv, kv_nat]

theorem finite_not_dp (x : Z.D) : {v : Place | ¬ Dp v 0 (Z.loc v x)}.Finite := by
  obtain ⟨n, hn, h⟩ := exists_nat_mem x
  refine (finite_ordN hn).subset fun v hv h0 ↦ hv (dp_loc_iff.2 ⟨n, (ordN_eq_zero_iff hn).1 h0, ?_⟩)
  simpa using h

/-! ## Local maximality -/

theorem fg_of_smul_le {O' : Subring Z.D} {c : ℚ} (hc : c ≠ 0)
    (h : ∀ y ∈ O', c • y ∈ Z.O) : (AddSubgroup.toIntSubmodule O'.toAddSubgroup).FG := by
  let f : Z.D →+ Z.D := DistribSMul.toAddMonoidHom Z.D c⁻¹
  refine Submodule.FG.of_le (Z.maxO.1.fg.map f.toIntLinearMap) fun y hy ↦ ?_
  exact ⟨c • y, h y hy, inv_smul_smul₀ hc y⟩

/-- A bounded overorder of `O ⊗ O_v` equals it. -/
theorem dp_of_overorder (Λ : Subring (Z.Dv v)) (k : ℕ) (hle : ∀ x, Dp v 0 x → x ∈ Λ)
    (hbd : ∀ x ∈ Λ, Dp v (-k) x) {x : Z.Dv v} (hx : x ∈ Λ) : Dp v 0 x := by
  obtain ⟨s, hs0, hs, hsw⟩ := exists_only_at v k
  obtain ⟨j, hj⟩ := exists_valued_eq (x := kv v (s : ℚ)) (by simpa using hs0)
  let O' : Subring Z.D :=
    { carrier := {y | Z.loc v y ∈ Λ ∧ ∀ w, w ≠ v → Dp w 0 (Z.loc w y)}
      mul_mem' := fun {a b} ha hb ↦ ⟨by rw [map_mul]; exact Λ.mul_mem ha.1 hb.1,
        fun w hw ↦ by rw [map_mul]; exact (ha.2 w hw).mul' (hb.2 w hw)⟩
      one_mem' := ⟨by rw [map_one]; exact Λ.one_mem, fun w _ ↦ by rw [map_one]; exact dp_one⟩
      add_mem' := fun {a b} ha hb ↦ ⟨by rw [map_add]; exact Λ.add_mem ha.1 hb.1,
        fun w hw ↦ by rw [map_add]; exact (ha.2 w hw).add (hb.2 w hw)⟩
      zero_mem' := ⟨by rw [map_zero]; exact Λ.zero_mem, fun w _ ↦ by rw [map_zero]; exact dp_zero _⟩
      neg_mem' := fun {a} ha ↦ ⟨by rw [map_neg]; exact Λ.neg_mem ha.1,
        fun w hw ↦ by rw [map_neg]; exact (ha.2 w hw).neg⟩ }
  have hO' : ∀ y, y ∈ O' ↔ Z.loc v y ∈ Λ ∧ ∀ w, w ≠ v → Dp w 0 (Z.loc w y) := fun y ↦ Iff.rfl
  have hsub : ∀ y ∈ Z.O, y ∈ O' := fun y hy ↦ (hO' y).2 ⟨hle _ (dp_loc hy), fun w _ ↦ dp_loc hy⟩
  have hc : (s : ℚ) ≠ 0 := coe_ne_zero hs0
  have hk : ∀ z ∈ Λ, Dp v 0 (kv v (s : ℚ) • z) := fun z hz ↦ by
    have := (hbd _ hz).smul hs; rwa [add_neg_cancel] at this
  have hmem : ∀ y ∈ O', (s : ℚ) • y ∈ Z.O := fun y hy ↦ mem_O_iff_dp.2 fun w ↦ by
    rw [loc_smul]
    rcases eq_or_ne w v with rfl | hw
    · exact hk _ ((hO' y).1 hy).1
    · exact Dp.smul0 (vdeep_int s) (((hO' y).1 hy).2 w hw)
  have hfg := fg_of_smul_le hc hmem
  have hord : IsOrder (AddSubgroup.toIntSubmodule O'.toAddSubgroup) :=
    ⟨hfg, O'.one_mem, fun _ ha _ hb ↦ O'.mul_mem ha hb,
    top_unique (Z.maxO.1.span.ge.trans (Submodule.span_mono hsub))⟩
  have hback := Z.maxO.2 hord fun y hy ↦ hsub y hy
  obtain ⟨y, hy, hd⟩ := exists_near (x := kv v (s : ℚ) • x)
    (hk _ hx) j
  have hdiff : Dp v 0 (x - Z.loc v ((s : ℚ)⁻¹ • y)) := by
    have := (dp_smul_of_eq (n := 0) hj (x := x - Z.loc v ((s : ℚ)⁻¹ • y))).1
    rw [add_zero] at this
    apply this
    rwa [smul_sub, ← loc_smul, smul_inv_smul₀ hc]
  have hy' : (s : ℚ)⁻¹ • y ∈ O' := by
    refine (hO' _).2 ⟨?_, fun w hw ↦ ?_⟩
    · have := Λ.sub_mem hx (hle _ hdiff)
      rwa [sub_sub_cancel] at this
    · rw [loc_smul, kv_inv]
      exact (dp_loc hy).smul0 (vdeep_inv (valued_of_notMem (hsw w hw)))
  simpa using hdiff.add (dp_loc (hback hy'))

end

end KernelCore.Ord
end
