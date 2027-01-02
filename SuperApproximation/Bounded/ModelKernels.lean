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

public import SuperApproximation.Escape.Selection
public import SuperApproximation.Shared.Lift
public import SuperApproximation.Affine.AdjointForms

/-!
# The congruence kernels of the adjoint model

Matrices over `ℤ[1/q₀]`, divisibility of such matrices by integers, and the properties of
the family `M.ker`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Matrices over `ℤ[1/q₀]` -/

section SMat
variable {q₀ q r D : ℕ}

/-- Matrices over `ℤ[1/q₀]`. -/
abbrev SMat (q₀ D : ℕ) : Type := Matrix (Fin D) (Fin D) (sint q₀)

/-- Matrices modulo `q`. -/
abbrev RMat (q D : ℕ) : Type := Matrix (Fin D) (Fin D) (ZMod q)

/-- Reduction of matrices over `ℤ[1/q₀]`. -/
abbrev smod (hq : q.Coprime q₀) : SMat q₀ D →+* RMat q D := (sintMod hq).mapMatrix

/-- Forgetting integrality. -/
abbrev sqm (q₀ D : ℕ) : SMat q₀ D →+* QMat D := (sint q₀).subtype.mapMatrix

theorem sqm_inj : Function.Injective (sqm q₀ D) := Matrix.map_injective Subtype.val_injective

theorem redM_sqm (hq : q.Coprime q₀) (x : SMat q₀ D) : redM q (sqm q₀ D x) = smod hq x := rfl

theorem sintMod_cast (hq : q.Coprime q₀) (hr : r ∣ q) (x : sint q₀) :
    sintMod (Nat.Coprime.coprime_dvd_left hr hq) x = ZMod.castHom hr (ZMod r) (sintMod hq x) := by
  have hx := coprime_den x.2 hq
  refine ratMod_eq_of (coprime_den x.2 (Nat.Coprime.coprime_dvd_left hr hq))
    (Nat.Coprime.coprime_dvd_right hr hx) (num_eq x).symm ?_
  have := congrArg (ZMod.castHom hr (ZMod r)) ((ratMod_eq_iff hx _).1 rfl)
  rw [map_mul, map_intCast, map_natCast] at this
  exact this.symm

theorem smod_cast (hq : q.Coprime q₀) (hr : r ∣ q) (x : SMat q₀ D) :
    smod (Nat.Coprime.coprime_dvd_left hr hq) x =
      (ZMod.castHom hr (ZMod r)).mapMatrix (smod hq x) :=
  Matrix.ext fun i j => sintMod_cast hq hr _

/-- `x` is `m` times an element of the same module. -/
def Dv {V : Type*} [AddCommMonoid V] (m : ℕ) (x : V) : Prop := ∃ y : V, x = m • y

namespace Dv
variable {V : Type*} [AddCommGroup V] {m n : ℕ} {x y : V}

theorem zero : Dv m (0 : V) := ⟨0, by simp⟩
theorem one (x : V) : Dv 1 x := ⟨x, by simp⟩
theorem smul (m : ℕ) (y : V) : Dv m (m • y) := ⟨y, rfl⟩
theorem add (hx : Dv m x) (hy : Dv m y) : Dv m (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, (smul_add _ _ _).symm⟩
theorem neg (hx : Dv m x) : Dv m (-x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨-a, (smul_neg _ _).symm⟩
theorem sub (hx : Dv m x) (hy : Dv m y) : Dv m (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem of_dvd (h : n ∣ m) (hx : Dv m x) : Dv n x := by
  obtain ⟨k, rfl⟩ := h; obtain ⟨a, rfl⟩ := hx; exact ⟨k • a, mul_smul _ _ _⟩
theorem smul_smul (n : ℕ) (hx : Dv m x) : Dv (n * m) (n • x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨a, (mul_smul _ _ _).symm⟩
theorem nsmul (n : ℕ) (hx : Dv m x) : Dv m (n • x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨n • a, smul_comm _ _ _⟩
theorem zsmul (n : ℤ) (hx : Dv m x) : Dv m (n • x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨n • a, smul_comm _ _ _⟩
theorem sum {ι : Type*} (s : Finset ι) (f : ι → V) (h : ∀ i ∈ s, Dv m (f i)) :
    Dv m (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Dv m) (fun _ _ => add) zero h

section Ring
variable {R : Type*} [Ring R] {a b : R}
theorem mul (ha : Dv m a) (hb : Dv n b) : Dv (m * n) (a * b) := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  exact ⟨a * b, by rw [smul_mul_assoc, mul_smul_comm, mul_smul]⟩
theorem mul_right (ha : Dv m a) (b : R) : Dv m (a * b) := by
  obtain ⟨a, rfl⟩ := ha; exact ⟨a * b, smul_mul_assoc _ _ _⟩
theorem mul_left (a : R) (hb : Dv m b) : Dv m (a * b) := by
  obtain ⟨b, rfl⟩ := hb; exact ⟨a * b, mul_smul_comm _ _ _⟩
end Ring
end Dv

theorem dv_sint_iff (hq : q ∈ moduli q₀) (x : sint q₀) : Dv q x ↔ sintMod hq.2 x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · intro h
    obtain ⟨y, hy, e⟩ := (dvdS_iff hq.2 hq.1 x).2 h
    exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using e)⟩

theorem dv_iff_dvdS {x : sint q₀} : Dv q x ↔ DvdS q₀ q x :=
  ⟨fun ⟨y, e⟩ => ⟨y, y.2, by rw [e]; simp⟩, fun ⟨y, hy, e⟩ => ⟨⟨y, hy⟩, Subtype.ext (by simpa using e)⟩⟩

theorem dv_smat_iff {x : SMat q₀ D} : Dv q x ↔ ∀ i j, Dv q (x i j) := by
  constructor
  · rintro ⟨y, rfl⟩ i j; exact ⟨y i j, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨Matrix.of y, Matrix.ext hy⟩

theorem dv_iff_smod (hq : q ∈ moduli q₀) (x : SMat q₀ D) : Dv q x ↔ smod hq.2 x = 0 := by
  rw [dv_smat_iff, ← Matrix.ext_iff]
  simp only [dv_sint_iff hq]; rfl

theorem smod_eq_iff (hq : q ∈ moduli q₀) (x y : SMat q₀ D) :
    smod hq.2 x = smod hq.2 y ↔ Dv q (x - y) := by
  rw [dv_iff_smod hq, map_sub, sub_eq_zero]

theorem dv_mul_of_coprime {x : sint q₀} (hq : 0 < q) (hr : 0 < r) (h : q.Coprime r)
    (h1 : Dv q x) (h2 : Dv r x) : Dv (q * r) x :=
  dv_iff_dvdS.2 (dvdS_mul hq hr h (dv_iff_dvdS.1 h1) (dv_iff_dvdS.1 h2))

/-- Cancellation of a common factor. -/
theorem dv_of_nsmul {m n : ℕ} (hm : 0 < m) {x : sint q₀} (h : Dv (m * n) (m • x)) : Dv n x := by
  obtain ⟨y, e⟩ := h
  refine ⟨y, Subtype.ext ?_⟩
  have e' : (m : ℚ) * x = m * n * y := by simpa using congrArg Subtype.val e
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_assoc] at e'
  simpa using mul_left_cancel₀ this e'

theorem dv_of_nsmul_smat {m n : ℕ} (hm : 0 < m) {x : SMat q₀ D} (h : Dv (m * n) (m • x)) :
    Dv n x := dv_smat_iff.2 fun i j => dv_of_nsmul hm (dv_smat_iff.1 h i j)

/-- Every element of `ℤ[1/q₀]` is congruent to an integer modulo `q`. -/
theorem exists_int_dv (hq : q ∈ moduli q₀) (x : sint q₀) : ∃ z : ℤ, Dv q (x - z) := by
  have : NeZero q := ⟨hq.1.ne'⟩
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (sintMod hq.2 x)
  exact ⟨z, (dv_sint_iff hq _).2 (by rw [map_sub, map_intCast, hz, sub_self])⟩

theorem dv_intCast_iff (hq : q ∈ moduli q₀) (z : ℤ) : Dv q (z : sint q₀) ↔ (q : ℤ) ∣ z := by
  rw [dv_sint_iff hq, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

open Classical in
/-- A matrix over `ℤ[1/q₀]` read in the subring, `0` otherwise. -/
def toS (q₀ : ℕ) (x : QMat D) : SMat q₀ D :=
  if h : ∀ i j, x i j ∈ sint q₀ then liftMat x h else 0

theorem sqm_toS {x : QMat D} (h : ∀ i j, x i j ∈ sint q₀) : sqm q₀ D (toS q₀ x) = x := by
  unfold toS; rw [dite_eq_left h]; rfl

theorem sint_of_intM {x : QMat D} (h : IntM x) (i j : Fin D) : x i j ∈ sint q₀ :=
  sint_of_den (h i j)

theorem redM_eq_smod (hq : q.Coprime q₀) {x : QMat D} (h : ∀ i j, x i j ∈ sint q₀) :
    redM q x = smod hq (toS q₀ x) := by
  rw [← redM_sqm, sqm_toS h]

end SMat

/-! ### The kernels of the model -/

section Model
variable {q₀ d q r : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- `Ad g` as a matrix over `ℤ[1/q₀]`. -/
def sA : gen Ω →* SMat q₀ M.𝔤.D where
  toFun g := liftMat (M.A g) (M.A_sint g)
  map_one' := sqm_inj (by rw [map_one]; exact M.A_one)
  map_mul' g h := sqm_inj (by rw [map_mul]; exact M.A_mul g h)

theorem sqm_sA (g : gen Ω) : sqm q₀ _ (sA M g) = M.A g := rfl

/-- Reduction modulo `q` in the model. -/
def mred (hq : q.Coprime q₀) : gen Ω →* RMat q M.𝔤.D := (smod hq).toMonoidHom.comp (sA M)

theorem mred_apply (hq : q.Coprime q₀) (g : gen Ω) : mred M hq g = smod hq (sA M g) := rfl

theorem red_eq_mred (hq : q.Coprime q₀) (g : gen Ω) : red q (M.ρ g) = mred M hq g := rfl

theorem mem_mker (hq : q ∈ moduli q₀) (g : gen Ω) : g ∈ M.ker q ↔ mred M hq.2 g = 1 :=
  M.mem_ker q hq g

theorem mem_mker_dv (hq : q ∈ moduli q₀) (g : gen Ω) : g ∈ M.ker q ↔ Dv q (sA M g - 1) := by
  rw [mem_mker M hq, ← smod_eq_iff hq, map_one]; rfl

theorem mker_eq (hq : q ∈ moduli q₀) : M.ker q = (mred M hq.2).toHomUnits.ker := by
  ext g; rw [mem_mker M hq, MonoidHom.mem_ker, Units.ext_iff]; rfl

theorem mker_normal (hq : q ∈ moduli q₀) : (M.ker q).Normal := by
  rw [mker_eq M hq]; infer_instance

theorem mker_fin (hq : q ∈ moduli q₀) : (M.ker q).FiniteIndex := by
  have : NeZero q := ⟨hq.1.ne'⟩
  rw [mker_eq M hq]; infer_instance

theorem mred_eq_iff (hq : q ∈ moduli q₀) (g h : gen Ω) :
    mred M hq.2 g = mred M hq.2 h ↔ g⁻¹ * h ∈ M.ker q := by
  rw [mker_eq M hq, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, Units.ext_iff]; rfl

theorem mker_anti (hq : q ∈ moduli q₀) (hr : r ∣ q) : M.ker q ≤ M.ker r := fun g hg =>
  (mem_mker_dv M (mem_moduli_of_dvd hq hr) g).2 (((mem_mker_dv M hq g).1 hg).of_dvd hr)

theorem mker_crt (hq : q ∈ moduli q₀) (hr : r ∈ moduli q₀) (h : q.Coprime r) :
    M.ker q ⊓ M.ker r ≤ M.ker (q * r) := fun g hg =>
  (mem_mker_dv M (mul_mem_moduli hq hr) g).2 (dv_smat_iff.2 fun i j =>
    dv_mul_of_coprime hq.1 hr.1 h (dv_smat_iff.1 ((mem_mker_dv M hq g).1 hg.1) i j)
      (dv_smat_iff.1 ((mem_mker_dv M hr g).1 hg.2) i j))

theorem mker_size (hq : q ∈ moduli q₀) : (M.ker q).index ≤ q ^ (M.𝔤.D ^ 2) := by
  have : NeZero q := ⟨hq.1.ne'⟩
  rw [mker_eq M hq, Subgroup.index_ker]
  refine (Nat.card_le_card_of_injective (fun x : (mred M hq.2).toHomUnits.range =>
    ((x : (RMat q M.𝔤.D)ˣ) : RMat q M.𝔤.D)) fun x y h => Subtype.ext (Units.ext h)).trans ?_
  change Nat.card (Fin M.𝔤.D → Fin M.𝔤.D → ZMod q) ≤ _
  simp [← pow_mul, sq]

theorem sA_inv_mul (g : gen Ω) : sA M g⁻¹ * sA M g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem sA_mul_inv (g : gen Ω) : sA M g * sA M g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

/-- `⁅g, h⁆ - 1 = (g h - h g) g⁻¹ h⁻¹`. -/
theorem sA_comm_sub (g h : gen Ω) : sA M ⁅g, h⁆ - 1 =
    ((sA M g - 1) * (sA M h - 1) - (sA M h - 1) * (sA M g - 1)) * (sA M g⁻¹ * sA M h⁻¹) := by
  have e : sA M g * sA M h * (sA M g⁻¹ * sA M h⁻¹) = sA M ⁅g, h⁆ := by
    simp only [commutatorElement_def, map_mul, mul_assoc]
  have e' : sA M h * sA M g * (sA M g⁻¹ * sA M h⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (sA M g), sA_mul_inv, one_mul, sA_mul_inv]
  have e'' : (sA M g - 1) * (sA M h - 1) - (sA M h - 1) * (sA M g - 1) =
      sA M g * sA M h - sA M h * sA M g := by noncomm_ring
  rw [e'', sub_mul, e, e']

theorem mker_comm {m n : ℕ} (hm : m ∈ moduli q₀) (hn : n ∈ moduli q₀) {g h : gen Ω}
    (hg : g ∈ M.ker m) (hh : h ∈ M.ker n) : ⁅g, h⁆ ∈ M.ker (m * n) := by
  rw [mem_mker_dv M hm] at hg
  rw [mem_mker_dv M hn] at hh
  rw [mem_mker_dv M (mul_mem_moduli hm hn), sA_comm_sub]
  exact ((hg.mul hh).sub (mul_comm n m ▸ hh.mul hg)).mul_right _

theorem mker_kcomm : KComm (moduli q₀) M.ker := by
  intro p j k hp hj hk hf g hg h hh
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact (mem_mker_dv M hf _).2 (Dv.one _)
  have hcop : p.Coprime q₀ := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk0.ne') hf.2
  have hmem : ∀ i, p ^ i ∈ moduli q₀ := fun i => ⟨pow_pos hp.pos i, hcop.pow_left i⟩
  have := mker_comm M (hmem j) (hmem j) hg hh
  rw [← pow_add, ← two_mul] at this
  exact mker_anti M (hmem _) (pow_dvd_pow p hk) this

/-- The kernels of the model form a family. -/
theorem mfam : KFam (moduli q₀) M.ker (M.𝔤.D ^ 2) where
  pos _ h := h.1
  dvd_mem _ h _ := mem_moduli_of_dvd h
  normal _ := mker_normal M
  fin _ := mker_fin M
  anti _ h _ := mker_anti M h
  crt _ h _ h' := mker_crt M h h'
  size _ := mker_size M
  comm p j hp hj := mker_kcomm M p j _ hp hj le_rfl

theorem prime_mem_moduli {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ q₀) : p ∈ moduli q₀ :=
  ⟨hp.pos, hp.coprime_iff_not_dvd.2 h⟩

/-- The quotient of the model modulo `q`. -/
abbrev mquot (q : ℕ) : FQuot (gen Ω) := (mfam M).tower.quot q

theorem mquot_eq_one (hq : q ∈ moduli q₀) (g : gen Ω) : (mquot M q).π g = 1 ↔ g ∈ M.ker q := by
  rw [← MonoidHom.mem_ker, (mfam M).tower_ker hq]

theorem mquot_eq_iff (hq : q ∈ moduli q₀) (g h : gen Ω) :
    (mquot M q).π g = (mquot M q).π h ↔ g⁻¹ * h ∈ M.ker q := by
  rw [← mquot_eq_one M hq, map_mul, map_inv, inv_mul_eq_one]

theorem mquot_card (hq : q ∈ moduli q₀) : Fintype.card (mquot M q).G = (M.ker q).index :=
  (mfam M).tower_card hq

end Model

end

end Expansion
