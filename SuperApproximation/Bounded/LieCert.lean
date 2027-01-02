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

public import SuperApproximation.Bounded.ModelKernels
public import SuperApproximation.Affine.Algebra

/-!
# Certificates in the Lie algebra of the adjoint model

Divisibility of rationals localized at a modulus `r`, the fact that derivations of a
semisimple Lie algebra are inner, and its consequence modulo `r`: an approximate derivation
is approximately inner. We also record that the identity is a fixed combination of brackets
and of operators `Ad g - 1`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Local divisibility -/

/-- `x ∈ m ℤ_(r)`, where `ℤ_(r)` consists of the rationals with denominator prime to `r`. -/
def Ld (r m : ℕ) (x : ℚ) : Prop := ∃ n : ℕ, n.Coprime r ∧ ∃ z : ℤ, (n : ℚ) * x = m * z

namespace Ld
variable {r m k : ℕ} {x y : ℚ}

theorem int (z : ℤ) : Ld r 1 z := ⟨1, Nat.coprime_one_left _, z, by simp⟩
theorem zero : Ld r m 0 := ⟨1, Nat.coprime_one_left _, 0, by simp⟩
theorem one : Ld r 1 1 := by simpa using int (r := r) 1

theorem add (hx : Ld r m x) (hy : Ld r m y) : Ld r m (x + y) := by
  obtain ⟨a, ha, z, hz⟩ := hx; obtain ⟨b, hb, w, hw⟩ := hy
  exact ⟨a * b, Nat.Coprime.mul_left ha hb, b * z + a * w, by
    push_cast; linear_combination (b : ℚ) * hz + (a : ℚ) * hw⟩

theorem neg (hx : Ld r m x) : Ld r m (-x) := by
  obtain ⟨a, ha, z, hz⟩ := hx
  exact ⟨a, ha, -z, by push_cast; linear_combination -hz⟩

theorem sub (hx : Ld r m x) (hy : Ld r m y) : Ld r m (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul (hx : Ld r m x) (hy : Ld r k y) : Ld r (m * k) (x * y) := by
  obtain ⟨a, ha, z, hz⟩ := hx; obtain ⟨b, hb, w, hw⟩ := hy
  exact ⟨a * b, Nat.Coprime.mul_left ha hb, z * w, by
    push_cast; linear_combination ((b : ℚ) * y) * hz + ((m : ℚ) * z) * hw⟩

theorem mul_left (hx : Ld r 1 x) (hy : Ld r m y) : Ld r m (x * y) := by
  simpa using hx.mul hy

theorem mul_right (hx : Ld r m x) (hy : Ld r 1 y) : Ld r m (x * y) := by
  simpa using hx.mul hy

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℚ} (h : ∀ i ∈ s, Ld r m (f i)) :
    Ld r m (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Ld r m) (fun _ _ => add) zero h

theorem of_den (h : x.den.Coprime r) : Ld r 1 x :=
  ⟨x.den, h, x.num, by rw [num_eq]; push_cast; ring⟩

theorem of_sint {q₀ : ℕ} (hr : r.Coprime q₀) (hx : x ∈ sint q₀) : Ld r 1 x :=
  of_den (coprime_den hx hr)

theorem of_den_one (h : x.den = 1) : Ld r 1 x := of_den (by rw [h]; exact Nat.coprime_one_left _)

theorem natCast_mul (m : ℕ) (hx : Ld r 1 x) : Ld r m (m * x) := by
  obtain ⟨a, ha, z, hz⟩ := hx
  exact ⟨a, ha, z, by push_cast at hz; linear_combination (m : ℚ) * hz⟩

/-- Every element of `ℤ_(r)` is congruent to an integer. -/
theorem exists_int (hr : 0 < r) (hx : Ld r 1 x) : ∃ z : ℤ, Ld r r (x - z) := by
  obtain ⟨a, ha, z, hz⟩ := hx
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 ha
  have huv' : (u : ℚ) * a + v * r = 1 := by exact_mod_cast huv
  push_cast at hz
  exact ⟨u * z, a, ha, v * z, by push_cast; linear_combination hz - (z : ℚ) * huv'⟩

theorem dvd_of_int {z : ℤ} (h : Ld r r z) : (r : ℤ) ∣ z := by
  obtain ⟨a, ha, w, hw⟩ := h
  have : (a : ℤ) * z = r * w := by exact_mod_cast hw
  have hc : IsCoprime (r : ℤ) a := Nat.isCoprime_iff_coprime.2 ha.symm
  exact hc.dvd_of_dvd_mul_left ⟨w, this⟩

end Ld

theorem ld_iff_dv {q₀ r : ℕ} (hr : r ∈ moduli q₀) (x : sint q₀) : Ld r r x ↔ Dv r x := by
  constructor
  · rintro ⟨a, ha, z, hz⟩
    rw [dv_sint_iff hr]
    have := ratMod_mul (coprime_den x.2 hr.2) (n := r * z) (m := a) (by push_cast; linarith)
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at this
    exact (ZMod.unitOfCoprime a ha).isUnit.mul_left_eq_zero.1 this
  · rintro ⟨y, rfl⟩
    simpa using Ld.natCast_mul r (Ld.of_sint hr.2 y.2)

/-- A fixed finite family of rationals is integral at all moduli prime to some `N`. -/
theorem exists_ld {ι : Type*} [Fintype ι] (c : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ r, r.Coprime N → ∀ i, Ld r 1 (c i) :=
  ⟨∏ i, (c i).den, prod_pos fun i _ => (c i).den_pos, fun _ hr i =>
    Ld.of_den (Nat.Coprime.coprime_dvd_left (dvd_prod_of_mem (fun i => (c i).den) (mem_univ i))
      hr.symm)⟩

/-- Entrywise local divisibility. -/
def LdV {ι : Type*} (r m : ℕ) (x : ι → ℚ) : Prop := ∀ i, Ld r m (x i)

/-- Entrywise local divisibility. -/
def LdM {D : ℕ} (r m : ℕ) (x : QMat D) : Prop := ∀ i j, Ld r m (x i j)

theorem exists_ldM {D : ℕ} (c : QMat D) : ∃ N : ℕ, 0 < N ∧ ∀ r, r.Coprime N → LdM r 1 c :=
  let ⟨N, hN, h⟩ := exists_ld fun ij : Fin D × Fin D => c ij.1 ij.2
  ⟨N, hN, fun r hr i j => h r hr (i, j)⟩

section Linalg
variable {r m k D : ℕ}

theorem LdM.mul {x y : QMat D} (hx : LdM r m x) (hy : LdM r k y) : LdM r (m * k) (x * y) :=
  fun i j => by
  rw [Matrix.mul_apply]; exact Ld.sum fun l _ => (hx i l).mul (hy l j)

theorem LdM.mul_left {x y : QMat D} (hx : LdM r 1 x) (hy : LdM r m y) : LdM r m (x * y) :=
  fun i j => by
  rw [Matrix.mul_apply]; exact Ld.sum fun l _ => (hx i l).mul_left (hy l j)

theorem LdM.mul_right {x y : QMat D} (hx : LdM r m x) (hy : LdM r 1 y) : LdM r m (x * y) :=
  fun i j => by
  rw [Matrix.mul_apply]; exact Ld.sum fun l _ => (hx i l).mul_right (hy l j)

theorem LdM.add {x y : QMat D} (hx : LdM r m x) (hy : LdM r m y) : LdM r m (x + y) :=
  fun i j => (hx i j).add (hy i j)

theorem LdM.sub {x y : QMat D} (hx : LdM r m x) (hy : LdM r m y) : LdM r m (x - y) :=
  fun i j => (hx i j).sub (hy i j)

theorem LdM.trace {x : QMat D} (hx : LdM r m x) : Ld r m x.trace := Ld.sum fun i _ => hx i i

theorem LdM.mulVec {x : QMat D} {v : QVec D} (hx : LdM r 1 x) (hv : LdV r m v) :
    LdV r m (x *ᵥ v) := fun i => by
  simp only [Matrix.mulVec, dotProduct]; exact Ld.sum fun l _ => (hx i l).mul_left (hv l)

theorem LdM.mulVec' {x : QMat D} {v : QVec D} (hx : LdM r m x) (hv : LdV r 1 v) :
    LdV r m (x *ᵥ v) := fun i => by
  simp only [Matrix.mulVec, dotProduct]; exact Ld.sum fun l _ => (hx i l).mul_right (hv l)

theorem LdM.of_int {x : QMat D} (hx : IntM x) : LdM r 1 x := fun i j => Ld.of_den_one (hx i j)

theorem LdV.sub {x y : QVec D} (hx : LdV r m x) (hy : LdV r m y) : LdV r m (x - y) :=
  fun i => (hx i).sub (hy i)

theorem LdV.single (i : Fin D) : LdV r 1 (Pi.single i 1 : QVec D) := fun j => by
  rw [Pi.single_apply]; split_ifs
  exacts [Ld.one, Ld.zero]

theorem ldM_iff_dv {q₀ : ℕ} (hr : r ∈ moduli q₀) (x : SMat q₀ D) :
    LdM r r (sqm q₀ D x) ↔ Dv r x := by
  rw [dv_smat_iff]; exact forall₂_congr fun i j => ld_iff_dv hr _

end Linalg

/-! ### The bracket -/

section Lie
variable (𝔤 : LieModel)

/-- The standard basis. -/
abbrev eb {D : ℕ} (i : Fin D) : QVec D := Pi.single i 1

theorem intV_eb {D : ℕ} (i : Fin D) : IntV (eb i) := fun j => by
  rw [eb, Pi.single_apply]; split_ifs <;> simp

theorem ad_skew (x y : QVec 𝔤.D) : 𝔤.ad x *ᵥ y = -(𝔤.ad y *ᵥ x) := by
  have := 𝔤.alt (x + y)
  simp only [map_add, add_mulVec, Matrix.mulVec_add, 𝔤.alt, add_zero, zero_add] at this
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact this)

theorem ad_eq_sum (x : QVec 𝔤.D) : 𝔤.ad x = ∑ i, x i • 𝔤.ad (eb i) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [map_sum]

theorem ldM_ad {r m : ℕ} {x : QVec 𝔤.D} (hx : LdV r m x) : LdM r m (𝔤.ad x) := fun i j => by
  rw [ad_eq_sum, Matrix.sum_apply]
  exact Ld.sum fun l _ => (hx l).mul_right (Ld.of_den_one (𝔤.ad_int _ (intV_eb l) i j))

/-- The traces against the adjoint operators of the basis. -/
def ktr (Y : QMat 𝔤.D) : QVec 𝔤.D := fun i => (𝔤.ad (eb i) * Y).trace

theorem ldV_ktr {r m : ℕ} {Y : QMat 𝔤.D} (hY : LdM r m Y) : LdV r m (ktr 𝔤 Y) := fun i =>
  ((LdM.of_int (𝔤.ad_int _ (intV_eb i))).mul_left hY).trace

theorem ktr_ad (x : QVec 𝔤.D) : ktr 𝔤 (𝔤.ad x) = killing 𝔤.ad *ᵥ x := by
  ext i
  rw [ktr, ad_eq_sum 𝔤 x, mul_sum, trace_sum]
  simp [killing, mulVec, dotProduct, mul_comm]

theorem ktr_sub (Y Z : QMat 𝔤.D) : ktr 𝔤 (Y - Z) = ktr 𝔤 Y - ktr 𝔤 Z := by
  ext i; simp [ktr, mul_sub]

theorem kill_unit : IsUnit (killing 𝔤.ad).det := isUnit_iff_ne_zero.2 𝔤.kill

theorem kill_inj : Function.Injective (killing 𝔤.ad).mulVec :=
  mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (kill_unit 𝔤))

/-- The retraction of `ad` given by the Killing form. -/
def krec (Y : QMat 𝔤.D) : QVec 𝔤.D := (killing 𝔤.ad)⁻¹ *ᵥ ktr 𝔤 Y

theorem krec_ad (x : QVec 𝔤.D) : krec 𝔤 (𝔤.ad x) = x := by
  rw [krec, ktr_ad, mulVec_mulVec, nonsing_inv_mul _ (kill_unit 𝔤), one_mulVec]

theorem ktr_krec (Y : QMat 𝔤.D) : ktr 𝔤 (Y - 𝔤.ad (krec 𝔤 Y)) = 0 := by
  rw [ktr_sub, ktr_ad, krec, mulVec_mulVec, mul_nonsing_inv _ (kill_unit 𝔤), one_mulVec, sub_self]

theorem trace_mul_ad_eq_zero {Y : QMat 𝔤.D} (h : ktr 𝔤 Y = 0) (x : QVec 𝔤.D) :
    (Y * 𝔤.ad x).trace = 0 := by
  rw [ad_eq_sum 𝔤 x, mul_sum, trace_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [mul_smul_comm, trace_smul, trace_mul_comm]
  have : (𝔤.ad (eb i) * Y).trace = 0 := congrFun h i
  rw [this, smul_zero]

/-- The defect of `Y` from being a derivation at `x`. -/
def ddef (Y : QMat 𝔤.D) (x : QVec 𝔤.D) : QMat 𝔤.D :=
  𝔤.ad (Y *ᵥ x) - (Y * 𝔤.ad x - 𝔤.ad x * Y)

theorem ddef_sub_ad (Y : QMat 𝔤.D) (z x : QVec 𝔤.D) : ddef 𝔤 (Y - 𝔤.ad z) x = ddef 𝔤 Y x := by
  simp only [ddef, sub_mulVec, map_sub, 𝔤.jacobi, sub_mul, mul_sub]; abel

/-- The explicit formula behind the fact that derivations are inner. -/
theorem ktr_ddef {Y : QMat 𝔤.D} (h : ktr 𝔤 Y = 0) (x : QVec 𝔤.D) :
    ktr 𝔤 (ddef 𝔤 Y x) = killing 𝔤.ad *ᵥ (Y *ᵥ x) := by
  rw [← ktr_ad]
  ext i
  simp only [ktr, ddef, mul_sub, trace_sub, sub_eq_self]
  have := trace_mul_ad_eq_zero 𝔤 h (𝔤.ad x *ᵥ eb i)
  rw [𝔤.jacobi, mul_sub, trace_sub] at this
  have e1 : (𝔤.ad (eb i) * (Y * 𝔤.ad x)).trace = (Y * (𝔤.ad x * 𝔤.ad (eb i))).trace := by
    rw [trace_mul_comm, mul_assoc]
  have e2 : (𝔤.ad (eb i) * (𝔤.ad x * Y)).trace = (Y * (𝔤.ad (eb i) * 𝔤.ad x)).trace := by
    rw [← mul_assoc, trace_mul_comm]
  rw [e1, e2, this]

/-- Approximate derivations are approximately inner, and `ad` is injective modulo `r`. -/
theorem exists_inner : ∃ N : ℕ, 0 < N ∧ ∀ r, 0 < r → r.Coprime N →
    (∀ x : QVec 𝔤.D, LdM r r (𝔤.ad x) → LdV r r x) ∧
    ∀ Y : QMat 𝔤.D, LdM r 1 Y → (∀ i, LdM r r (ddef 𝔤 Y (eb i))) →
      ∃ z : Fin 𝔤.D → ℤ, LdM r r (Y - 𝔤.ad fun i => (z i : ℚ)) := by
  obtain ⟨N, hN, hK⟩ := exists_ldM (killing 𝔤.ad)⁻¹
  refine ⟨N, hN, fun r hr hrN => ?_⟩
  have hrec : ∀ {m} {Y : QMat 𝔤.D}, LdM r m Y → LdV r m (krec 𝔤 Y) := fun hY =>
    (hK r hrN).mulVec (ldV_ktr 𝔤 hY)
  refine ⟨fun x hx => krec_ad 𝔤 x ▸ hrec hx, fun Y hY hd => ?_⟩
  set Y' := Y - 𝔤.ad (krec 𝔤 Y) with hY'
  have hcol : ∀ i, LdV r r (Y' *ᵥ eb i) := fun i => by
    have := hrec (hd i)
    rwa [← ddef_sub_ad 𝔤 Y (krec 𝔤 Y), krec, ktr_ddef 𝔤 (ktr_krec 𝔤 Y), ← ktr_ad, ← krec,
      krec_ad] at this
  have hY'd : LdM r r Y' := fun i j => by simpa using hcol j i
  choose z hz using fun i => Ld.exists_int hr (hrec hY i)
  refine ⟨z, ?_⟩
  have := hY'd.add (ldM_ad 𝔤 (x := krec 𝔤 Y - fun i => (z i : ℚ)) hz)
  rwa [hY', map_sub, sub_add_sub_cancel] at this

/-! ### Fixed combinations -/

/-- Elements of a span are finite combinations. -/
theorem exists_comb {V : Type*} [AddCommGroup V] [Module ℚ V] {S : Set V} {x : V}
    (hx : x ∈ Submodule.span ℚ S) :
    ∃ (n : ℕ) (c : Fin n → ℚ) (v : Fin n → V), (∀ k, v k ∈ S) ∧ ∑ k, c k • v k = x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, fun _ => 1, fun _ => x, fun _ => hx, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, c, v, hv, rfl⟩ := hx
    obtain ⟨m, c', v', hv', rfl⟩ := hy
    exact ⟨n + m, Fin.append c c', Fin.append v v',
      Fin.addCases (fun k => by simpa using hv k) (fun k => by simpa using hv' k),
      by simp [Fin.sum_univ_add]⟩
  | smul r x _ hx =>
    obtain ⟨n, c, v, hv, rfl⟩ := hx
    exact ⟨n, fun k => r * c k, v, hv, by simp [smul_sum, mul_smul]⟩

/-- Every vector is a sum of brackets with fixed first arguments, modulo good `r`. -/
theorem exists_brackets : ∃ (n N : ℕ) (a : Fin n → Fin 𝔤.D → ℤ), 0 < N ∧
    ∀ r, 0 < r → r.Coprime N → ∀ x : Fin 𝔤.D → ℤ, ∃ y : Fin n → Fin 𝔤.D → ℤ,
      LdV r r ((fun i => (x i : ℚ)) - ∑ k, 𝔤.ad (fun i => (a k i : ℚ)) *ᵥ fun i => (y k i : ℚ)) := by
  obtain ⟨R, hR, h⟩ := 𝔤.gen_ad
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  obtain ⟨n, c, v, hv, hs⟩ := exists_comb (h 1 𝔤.one_mem_E)
  choose w hw using hv
  -- clear denominators of the first arguments
  obtain ⟨M, hM, hMw⟩ := exists_common_den fun ki : Fin n × Fin 𝔤.D => w ki.1 0 ki.2
  choose a ha using fun k => exists_castV (y := (M : ℚ) • w k 0) fun i => hMw (k, i)
  let b : Fin n → QMat 𝔤.D := fun k => (c k / M) • (List.ofFn fun l => 𝔤.ad (w k l.succ)).prod
  have hid : ∑ k, 𝔤.ad (castV _ (a k)) * b k = 1 := by
    rw [← hs]
    refine sum_congr rfl fun k _ => ?_
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [ha, hw, List.ofFn_succ, List.prod_cons, map_smul, smul_mul_smul_comm,
      mul_div_cancel₀ _ hM']
  obtain ⟨N, hN, hb⟩ := exists_ld fun t : Fin n × Fin 𝔤.D × Fin 𝔤.D => b t.1 t.2.1 t.2.2
  refine ⟨n, N, a, hN, fun r hr hrN x => ?_⟩
  let xq : QVec 𝔤.D := fun i => x i
  have hxq : LdV r 1 xq := fun i => Ld.int _
  have hbk : ∀ k, LdV r 1 (b k *ᵥ xq) := fun k =>
    LdM.mulVec (fun i j => hb r hrN (k, i, j)) hxq
  choose y hy using fun k i => Ld.exists_int hr (hbk k i)
  refine ⟨y, ?_⟩
  have e : xq = ∑ k, 𝔤.ad (castV _ (a k)) *ᵥ (b k *ᵥ xq) := by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, hid, one_mulVec]
  change LdV r r (xq - ∑ k, 𝔤.ad (castV _ (a k)) *ᵥ fun i => (y k i : ℚ))
  rw [e, ← sum_sub_distrib]
  intro i
  rw [Finset.sum_apply]
  refine Ld.sum fun k _ => ?_
  rw [← Matrix.mulVec_sub]
  exact (ldM_ad 𝔤 fun l => Ld.int _).mulVec (fun l => hy k l) i

end Lie

/-- Every vector is a sum of vectors `(Ad g - 1) y` for fixed `g`, modulo good `r`. -/
theorem exists_shifts {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω) :
    ∃ (n N : ℕ) (h : Fin n → gen Ω), 0 < N ∧
    ∀ r ∈ moduli q₀, r.Coprime N → ∀ x : Fin M.𝔤.D → ℤ, ∃ y : Fin n → Fin M.𝔤.D → ℤ,
      LdV r r ((fun i => (x i : ℚ)) - ∑ k, (M.A (h k) - 1) *ᵥ fun i => (y k i : ℚ)) := by
  obtain ⟨n, c, v, hv, hs⟩ := exists_comb (M.span_sub 1 M.𝔤.one_mem_E)
  choose h hh using hv
  obtain ⟨N, hN, hc⟩ := exists_ld c
  refine ⟨n, N, h, hN, fun r hr hrN x => ?_⟩
  let xq : QVec M.𝔤.D := fun i => x i
  have hxq : LdV r 1 xq := fun i => Ld.int _
  choose y hy using fun k i => Ld.exists_int hr.1 ((hc r hrN k).mul_left (hxq i))
  refine ⟨y, ?_⟩
  have e : xq = ∑ k, (M.A (h k) - 1) *ᵥ (c k • xq) := by
    simp only [Matrix.mulVec_smul, ← smul_mulVec, hh]
    rw [← sum_mulVec, hs, one_mulVec]
  change LdV r r (xq - _)
  rw [e, ← sum_sub_distrib]
  intro i
  rw [Finset.sum_apply]
  refine Ld.sum fun k _ => ?_
  rw [← Matrix.mulVec_sub]
  have hA : LdM r 1 (M.A (h k) - 1) :=
    LdM.sub (fun i j => Ld.of_sint hr.2 (M.A_sint _ i j)) fun i j => Ld.of_sint hr.2 (one_sint i j)
  exact hA.mulVec (fun l => hy k l) i

end

end Expansion
