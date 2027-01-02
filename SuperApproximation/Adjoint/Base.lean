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

public import SuperApproximation.Calculus.PadicExp
public import SuperApproximation.Shared.Coord
public import SuperApproximation.Algebraic.Morph

/-!
# Extension of scalars from `ℚ` to `ℚ_p` and uniform bounds
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open Shared (QMat QVec PMat toP IntM IntV den_one_iff exists_common_den num_cast)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- Vectors over `ℚ_p`. -/
abbrev PVec (p : ℕ) [Fact p.Prime] (D : ℕ) : Type := Fin D → ℚ_[p]

variable (p : ℕ) [hp : Fact p.Prime] {D : ℕ}

/-- `toP` as a ring homomorphism. -/
def tp : QMat D →+* PMat p D := (Rat.castHom ℚ_[p]).mapMatrix

/-- A rational vector read over `ℚ_p`. -/
def vp (x : QVec D) : PVec p D := fun i => x i

variable {p}

theorem tp_eq (x : QMat D) : tp p x = toP p x := rfl
@[simp] theorem tp_apply (x : QMat D) (i j : Fin D) : tp p x i j = x i j := rfl
@[simp] theorem vp_apply (x : QVec D) (i : Fin D) : vp p x i = x i := rfl
@[simp] theorem vp_add (x y : QVec D) : vp p (x + y) = vp p x + vp p y := by ext; simp
@[simp] theorem vp_sub (x y : QVec D) : vp p (x - y) = vp p x - vp p y := by ext; simp
@[simp] theorem vp_neg (x : QVec D) : vp p (-x) = -vp p x := by ext; simp
@[simp] theorem vp_zero : vp p (0 : QVec D) = 0 := by ext; simp
theorem vp_smul (r : ℚ) (x : QVec D) : vp p (r • x) = (r : ℚ_[p]) • vp p x := by ext; simp
theorem tp_smul (r : ℚ) (x : QMat D) : tp p (r • x) = (r : ℚ_[p]) • tp p x := by ext; simp
theorem vp_sum {ι : Type*} (s : Finset ι) (f : ι → QVec D) :
    vp p (∑ i ∈ s, f i) = ∑ i ∈ s, vp p (f i) := by ext; simp [Finset.sum_apply]
theorem tp_mulVec (x : QMat D) (v : QVec D) : tp p x *ᵥ vp p v = vp p (x *ᵥ v) := by
  ext i; simp [mulVec, dotProduct]
@[simp] theorem vp_single (i : Fin D) : vp p (Pi.single i 1 : QVec D) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]
theorem tp_single (i j : Fin D) : tp p (single i j 1 : QMat D) = single i j 1 := by
  ext a b; simp only [tp_apply, single_apply]; split_ifs <;> simp

theorem tp_inj : Function.Injective (tp p (D := D)) := fun x y h => by
  ext i j; exact Rat.cast_injective (α := ℚ_[p]) (congrFun (congrFun h i) j)
theorem vp_inj : Function.Injective (vp p (D := D)) := fun x y h => by
  ext i; exact Rat.cast_injective (α := ℚ_[p]) (congrFun h i)

/-! ### Extending linear maps -/

section Ext
variable {W : Type*} [AddCommGroup W] [Module ℚ_[p] W]

theorem vec_eq_sum {R : Type*} [Semiring R] (x : Fin D → R) :
    x = ∑ i, x i • (Pi.single i 1 : Fin D → R) := (pi_eq_sum_univ' x)

theorem mat_eq_sum {R : Type*} [Semiring R] (x : Matrix (Fin D) (Fin D) R) :
    x = ∑ i, ∑ j, x i j • (single i j 1 : Matrix (Fin D) (Fin D) R) := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp

/-- The linear map with prescribed values on the standard basis. -/
def extV (f : QVec D → W) : PVec p D →ₗ[ℚ_[p]] W :=
  Fintype.linearCombination ℚ_[p] fun i => f (Pi.single i 1)

theorem extV_apply (f : QVec D → W) (x : PVec p D) :
    extV f x = ∑ i, x i • f (Pi.single i 1) := rfl

/-- The linear map with prescribed values on the matrix units. -/
def extM (f : QMat D → W) : PMat p D →ₗ[ℚ_[p]] W where
  toFun x := ∑ i, ∑ j, x i j • f (single i j 1)
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' r x := by simp [smul_sum, mul_smul]

theorem extM_apply (f : QMat D → W) (x : PMat p D) :
    extM f x = ∑ i, ∑ j, x i j • f (single i j 1) := rfl

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (ι : V →+ W)
  (hι : ∀ (r : ℚ) v, ι (r • v) = (r : ℚ_[p]) • ι v)
include hι

theorem extV_vp (f : QVec D →ₗ[ℚ] V) (x : QVec D) : extV (fun y => ι (f y)) (vp p x) = ι (f x) := by
  conv_rhs => rw [vec_eq_sum x]
  simp [extV_apply, map_sum, hι]

theorem extM_tp (f : QMat D →ₗ[ℚ] V) (x : QMat D) : extM (fun y => ι (f y)) (tp p x) = ι (f x) := by
  conv_rhs => rw [mat_eq_sum x]
  simp only [extM_apply, map_sum, map_smul, hι, tp_apply]

end Ext

variable (p D) in
/-- `vp` as an additive map. -/
def vpH : QVec D →+ PVec p D := ⟨⟨vp p, vp_zero⟩, vp_add⟩

/-- Base change of maps between vectors and matrices. -/
def bcVM (f : QVec D →ₗ[ℚ] QMat D) : PVec p D →ₗ[ℚ_[p]] PMat p D := extV fun y => tp p (f y)
def bcMV (f : QMat D →ₗ[ℚ] QVec D) : PMat p D →ₗ[ℚ_[p]] PVec p D := extM fun y => vp p (f y)
def bcMM (f : QMat D →ₗ[ℚ] QMat D) : PMat p D →ₗ[ℚ_[p]] PMat p D := extM fun y => tp p (f y)
def bcVV (f : QVec D →ₗ[ℚ] QVec D) : PVec p D →ₗ[ℚ_[p]] PVec p D := extV fun y => vp p (f y)

@[simp] theorem bcVM_vp (f : QVec D →ₗ[ℚ] QMat D) (x : QVec D) : bcVM f (vp p x) = tp p (f x) :=
  extV_vp (tp p).toAddMonoidHom tp_smul f x
@[simp] theorem bcMV_tp (f : QMat D →ₗ[ℚ] QVec D) (x : QMat D) : bcMV f (tp p x) = vp p (f x) :=
  extM_tp (vpH p D) vp_smul f x
@[simp] theorem bcMM_tp (f : QMat D →ₗ[ℚ] QMat D) (x : QMat D) : bcMM f (tp p x) = tp p (f x) :=
  extM_tp (tp p).toAddMonoidHom tp_smul f x
@[simp] theorem bcVV_vp (f : QVec D →ₗ[ℚ] QVec D) (x : QVec D) : bcVV f (vp p x) = vp p (f x) :=
  extV_vp (vpH p D) vp_smul f x

section Ind
variable {W : Type*} [AddCommGroup W] [Module ℚ_[p] W]

/-- A submodule containing all rational vectors is everything. -/
theorem mem_of_vp {S : Submodule ℚ_[p] (PVec p D)} (h : ∀ x, vp p x ∈ S) (x : PVec p D) :
    x ∈ S := by
  rw [vec_eq_sum x]
  exact S.sum_mem fun i _ => S.smul_mem _ (vp_single (p := p) i ▸ h _)

theorem mem_of_tp {S : Submodule ℚ_[p] (PMat p D)} (h : ∀ x, tp p x ∈ S) (x : PMat p D) :
    x ∈ S := by
  rw [mat_eq_sum x]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (tp_single (p := p) i j ▸ h _)

theorem extV_eq {f g : PVec p D →ₗ[ℚ_[p]] W} (h : ∀ x, f (vp p x) = g (vp p x)) : f = g :=
  LinearMap.ext fun x => mem_of_vp (S := LinearMap.eqLocus f g) h x

theorem extM_eq {f g : PMat p D →ₗ[ℚ_[p]] W} (h : ∀ x, f (tp p x) = g (tp p x)) : f = g :=
  LinearMap.ext fun x => mem_of_tp (S := LinearMap.eqLocus f g) h x

end Ind

/-- The `ℚ_p`-span of a set of rational matrices. -/
def spanP (S : Set (QMat D)) : Submodule ℚ_[p] (PMat p D) := Submodule.span ℚ_[p] (tp p '' S)

theorem tp_mem_spanP {S : Set (QMat D)} {x : QMat D} (hx : x ∈ S) : tp p x ∈ spanP S :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem tp_mem_spanP' {S : Set (QMat D)} {x : QMat D} (hx : x ∈ Submodule.span ℚ S) :
    tp p x ∈ spanP S := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact tp_mem_spanP hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [tp_smul]; exact Submodule.smul_mem _ _ hx

theorem spanP_le {S : Set (QMat D)} {T : Submodule ℚ_[p] (PMat p D)}
    (h : ∀ x ∈ S, tp p x ∈ T) : spanP S ≤ T :=
  Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- Bilinear maps send spans into a subspace. -/
theorem bilin_mem_span {U V W : Type*} [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup V]
    [Module ℚ_[p] V] [AddCommGroup W] [Module ℚ_[p] W] (B : U →ₗ[ℚ_[p]] V →ₗ[ℚ_[p]] W)
    {S : Set U} {T : Set V} {R : Submodule ℚ_[p] W} (h : ∀ x ∈ S, ∀ y ∈ T, B x y ∈ R)
    {x : U} {y : V} (hx : x ∈ Submodule.span ℚ_[p] S) (hy : y ∈ Submodule.span ℚ_[p] T) :
    B x y ∈ R := by
  have h1 : ∀ x ∈ S, y ∈ (R.comap (B x)) := fun x hx =>
    (Submodule.span_le.2 fun y hy => h x hx y hy : Submodule.span ℚ_[p] T ≤ R.comap (B x)) hy
  exact (Submodule.span_le.2 fun x hx => h1 x hx :
    Submodule.span ℚ_[p] S ≤ R.comap (B.flip y)) hx

/-! ### Depth of scalars and vectors -/

/-- `r ∈ p^i ℤ_p`. -/
def Ds (i : ℤ) (r : ℚ_[p]) : Prop := ‖r‖ ≤ (p : ℝ) ^ (-i)

/-- `x ∈ p^i ℤ_p^D`. -/
def Dv (i : ℤ) (x : PVec p D) : Prop := ∀ a, Ds i (x a)

namespace Ds
variable {i j k : ℤ} {r s : ℚ_[p]}

theorem mono (h : Ds i r) (hij : j ≤ i) : Ds j r :=
  le_trans h (zpow_le_zpow_right₀ one_lt_p.le (by omega))
theorem zero (i : ℤ) : Ds i (0 : ℚ_[p]) := by
  simpa [Ds] using (zpow_pos (p_pos (p := p)) (-i)).le
theorem add (h : Ds i r) (h' : Ds i s) : Ds i (r + s) :=
  (Padic.nonarchimedean _ _).trans (max_le h h')
theorem neg (h : Ds i r) : Ds i (-r) := by simpa [Ds] using h
theorem sub (h : Ds i r) (h' : Ds i s) : Ds i (r - s) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem sum {ι : Type*} {t : Finset ι} {f : ι → ℚ_[p]} (h : ∀ a ∈ t, Ds i (f a)) :
    Ds i (∑ a ∈ t, f a) := sum_induction f (Ds i) (fun _ _ => add) (zero i) h
theorem mul (h : Ds i r) (h' : Ds j s) : Ds (i + j) (r * s) := by
  rw [Ds, norm_mul, neg_add, zpow_add₀ p_pos.ne']
  exact mul_le_mul h h' (norm_nonneg _) (zpow_pos p_pos _).le
theorem int (z : ℤ) : Ds 0 (z : ℚ_[p]) := by simpa [Ds] using Padic.norm_int_le_one (p := p) z
theorem nat (z : ℕ) : Ds 0 (z : ℚ_[p]) := by simpa using int (p := p) z
theorem pint (z : ℤ_[p]) : Ds 0 (z : ℚ_[p]) := by simpa [Ds] using PadicInt.norm_le_one z
theorem one : Ds 0 (1 : ℚ_[p]) := by simp [Ds]
theorem zpow_mul_iff (k : ℤ) : Ds (k + i) ((p : ℚ_[p]) ^ k * r) ↔ Ds i r := by
  rw [Ds, Ds, norm_mul, Padic.norm_p_zpow, neg_add, zpow_add₀ p_pos.ne',
    mul_le_mul_iff_right₀ (zpow_pos p_pos _)]
theorem zpow (k : ℤ) : Ds k ((p : ℚ_[p]) ^ k) := by rw [Ds, Padic.norm_p_zpow]
theorem of_not (h : ¬ Ds (i + 1) r) : (p : ℝ) ^ (-i) ≤ ‖r‖ := by
  rw [Ds, Padic.norm_le_pow_iff_norm_lt_pow_add_one, not_lt] at h
  rwa [show -(i + 1) + 1 = -i by ring] at h
theorem not_of (h : (p : ℝ) ^ (-i) ≤ ‖r‖) : ¬ Ds (i + 1) r := by
  rw [Ds, Padic.norm_le_pow_iff_norm_lt_pow_add_one, not_lt, show -(i + 1) + 1 = -i by ring]
  exact h
/-- The inverse of an element of valuation at most `i`. -/
theorem inv (h : ¬ Ds (i + 1) r) : Ds (-i) r⁻¹ := by
  rw [Ds, norm_inv, neg_neg, ← inv_inv ((p : ℝ) ^ i), ← _root_.zpow_neg]
  exact inv_anti₀ (zpow_pos p_pos _) (of_not h)
theorem ne_zero (h : ¬ Ds i r) : r ≠ 0 := fun e => h (e ▸ zero i)
theorem toPint (h : Ds 0 r) : ∃ z : ℤ_[p], (z : ℚ_[p]) = r := ⟨⟨r, by simpa [Ds] using h⟩, rfl⟩
theorem int_iff (n : ℕ) (z : ℤ) : Ds n (z : ℚ_[p]) ↔ (p ^ n : ℤ) ∣ z :=
  Padic.norm_int_le_pow_iff_dvd z n
theorem exists_bound (r : ℚ_[p]) : ∃ i : ℤ, Ds i r := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖r‖ (one_lt_p (p := p))
  exact ⟨-n, by rw [Ds, neg_neg, zpow_natCast]; exact hn.le⟩
/-- The valuation of a nonzero scalar. -/
theorem exists_val (hr : r ≠ 0) : ∃ i : ℤ, Ds i r ∧ ¬ Ds (i + 1) r :=
  ⟨r.valuation, by rw [Ds, Padic.norm_eq_zpow_neg_valuation hr],
    not_of (by rw [Padic.norm_eq_zpow_neg_valuation hr])⟩

end Ds

theorem dp_iff {i : ℤ} {x : PMat p D} : Dp i x ↔ ∀ a b, Ds i (x a b) := Iff.rfl

namespace Dv
variable {i j : ℤ} {x y : PVec p D} {A : PMat p D}
theorem mono (h : Dv i x) (hij : j ≤ i) : Dv j x := fun a => (h a).mono hij
theorem zero (i : ℤ) : Dv i (0 : PVec p D) := fun _ => Ds.zero i
theorem add (h : Dv i x) (h' : Dv i y) : Dv i (x + y) := fun a => (h a).add (h' a)
theorem sub (h : Dv i x) (h' : Dv i y) : Dv i (x - y) := fun a => (h a).sub (h' a)
theorem sum {ι : Type*} {t : Finset ι} {f : ι → PVec p D} (h : ∀ a ∈ t, Dv i (f a)) :
    Dv i (∑ a ∈ t, f a) := sum_induction f (Dv i) (fun _ _ => add) (zero i) h
theorem mulVec' (hA : Dp i A) (h : Dv j x) : Dv (i + j) (A *ᵥ x) := fun a =>
  show Ds (i + j) (∑ b, A a b * x b) from Ds.sum fun b _ => Ds.mul (dp_iff.1 hA a b) (h b)
theorem smul {r : ℚ_[p]} (hr : Ds i r) (h : Dv j x) : Dv (i + j) (r • x) := fun a => hr.mul (h a)
end Dv

theorem ds_smul_dp {i j : ℤ} {r : ℚ_[p]} {A : PMat p D} (hr : Ds i r) (h : Dp j A) :
    Dp (i + j) (r • A) := Dp.smul hr h

theorem exists_dp_val {i : ℤ} {x : PMat p D} (h : Dp i x) (hx : x ≠ 0) :
    ∃ v, i ≤ v ∧ Dp v x ∧ ¬ Dp (v + 1) x := by
  classical
  have : ∃ n : ℕ, ¬ Dp (i + n) x := by
    by_contra hc; push Not at hc
    exact hx (Dp.eq_zero fun n => (hc (n - i).toNat).mono (by omega))
  have hn := Nat.find_spec this
  obtain ⟨n, hn'⟩ : ∃ n, Nat.find this = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun e => hn (by rw [e]; simpa using h)
  rw [hn'] at hn
  refine ⟨i + n, by omega, not_not.1 (Nat.find_min this (by omega)), ?_⟩
  rwa [add_assoc]

/-! ### Uniform bounds for fixed rational data -/

/-- A positive integer `N` has valuation less than `N` at every prime. -/
theorem not_ds_nat {N : ℕ} (hN : 0 < N) : ¬ Ds N (N : ℚ_[p]) := by
  intro h
  have : (p ^ N : ℤ) ∣ (N : ℤ) := (Ds.int_iff N N).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd hN (by exact_mod_cast this)
  exact absurd this (not_le.2 (Nat.lt_pow_self hp.out.one_lt))

theorem ds_rat (x : ℚ) : Ds (-x.den) (x : ℚ_[p]) := by
  have h := Ds.inv (p := p) (i := x.den) (r := x.den) fun h => not_ds_nat x.den_pos (h.mono (by omega))
  have e : (x : ℚ_[p]) = (x.num : ℚ_[p]) * (x.den : ℚ_[p])⁻¹ := by
    rw [← div_eq_mul_inv]; exact_mod_cast (congrArg (Rat.cast : ℚ → ℚ_[p]) x.num_div_den).symm
  rw [e]; simpa using (Ds.int x.num).mul h

theorem ds_rat_int {x : ℚ} (h : x.den = 1) : Ds 0 (x : ℚ_[p]) := by
  rw [← num_cast h]; exact_mod_cast Ds.int (p := p) x.num

theorem dp_tp_int {x : QMat D} (h : IntM x) : Dp 0 (tp p x) := fun a b => ds_rat_int (h a b)
theorem dv_vp_int {x : QVec D} (h : IntV x) : Dv 0 (vp p x) := fun a => ds_rat_int (h a)

/-- A property of a bound that holds for all large bounds. -/
def EvB (P : ℕ → Prop) : Prop := ∃ c₀, ∀ c, c₀ ≤ c → P c

theorem EvB.and {P Q : ℕ → Prop} (h : EvB P) (h' : EvB Q) : EvB fun c => P c ∧ Q c :=
  let ⟨a, ha⟩ := h; let ⟨b, hb⟩ := h'; ⟨max a b, fun c hc => ⟨ha c (by omega), hb c (by omega)⟩⟩
theorem EvB.imp {P Q : ℕ → Prop} (h : EvB P) (h' : ∀ c, P c → Q c) : EvB Q :=
  let ⟨a, ha⟩ := h; ⟨a, fun c hc => h' c (ha c hc)⟩
theorem EvB.all {ι : Type*} [Finite ι] {P : ι → ℕ → Prop} (h : ∀ i, EvB (P i)) :
    EvB fun c => ∀ i, P i c := by
  choose f hf using h
  obtain ⟨c₀, hc⟩ := (Set.finite_range f).bddAbove
  exact ⟨c₀, fun c h i => hf i c ((hc ⟨i, rfl⟩).trans h)⟩
theorem EvB.shift {P : ℕ → Prop} (h : EvB P) (k : ℕ) : EvB fun c => k ≤ c ∧ P (c - k) :=
  let ⟨a, ha⟩ := h; ⟨a + k, fun c hc => ⟨by omega, ha _ (by omega)⟩⟩
theorem EvB.get {P : ℕ → Prop} (h : EvB P) : ∃ c, P c := let ⟨a, ha⟩ := h; ⟨a, ha a le_rfl⟩
theorem EvB.of_mono {P : ℕ → Prop} (c₀ : ℕ) (h : P c₀) (hm : ∀ c c', c ≤ c' → P c → P c') :
    EvB P := ⟨c₀, fun c hc => hm _ _ hc h⟩

/-- `P c p` holds at every prime for all large `c`. -/
def Unif (P : ℕ → ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop :=
  EvB fun c => ∀ (p : ℕ) [Fact p.Prime], P c p

theorem unif_rat (x : ℚ) : Unif fun c p _ => Ds (-c) (x : ℚ_[p]) :=
  ⟨x.den, fun c hc p _ => (ds_rat x).mono (by omega)⟩
theorem unif_mat (x : QMat D) : Unif fun c p _ => Dp (-c) (tp p x) :=
  (EvB.all fun a => EvB.all fun b => unif_rat (x a b)).imp fun _ h p _ a b => h a b p
theorem unif_vec (x : QVec D) : Unif fun c p _ => Dv (-c) (vp p x) :=
  (EvB.all fun a => unif_rat (x a)).imp fun _ h p _ a => h a p

/-- `f` loses at most `c` digits. -/
def LossMM (c : ℤ) (f : PMat p D → PMat p D) : Prop := ∀ i x, Dp i x → Dp (i - c) (f x)

theorem lossMM_of_single {c : ℤ} (f : PMat p D →ₗ[ℚ_[p]] PMat p D)
    (h : ∀ a b, Dp (-c) (f (single a b 1))) : LossMM c f := fun i x hx => by
  rw [mat_eq_sum x, map_sum]
  exact Dp.sum fun a _ => by
    rw [map_sum]
    exact Dp.sum fun b _ => by rw [map_smul]; exact ds_smul_dp (hx a b) (h a b)

theorem unif_MM (f : QMat D →ₗ[ℚ] QMat D) : Unif fun c p _ => LossMM c (bcMM (p := p) f) :=
  (EvB.all fun a => EvB.all fun b => unif_mat (f (single a b 1))).imp fun _ h p _ =>
    lossMM_of_single _ fun a b => by rw [← tp_single, bcMM_tp]; exact h a b p

theorem unif_VM (f : QVec D →ₗ[ℚ] QMat D) :
    Unif fun c p _ => ∀ i x, Dv i x → Dp (i - c) (bcVM (p := p) f x) :=
  (EvB.all fun a => unif_mat (f (Pi.single a 1))).imp fun c h p _ i x hx => by
    change Dp _ (∑ a, x a • tp p (f (Pi.single a 1)))
    exact Dp.sum fun a _ => ds_smul_dp (hx a) (h a p)

theorem unif_MV (f : QMat D →ₗ[ℚ] QVec D) :
    Unif fun c p _ => ∀ i x, Dp i x → Dv (i - c) (bcMV (p := p) f x) :=
  (EvB.all fun a => EvB.all fun b => unif_vec (f (single a b 1))).imp fun c h p _ i x hx => by
    change Dv _ (∑ a, ∑ b, x a b • vp p (f (single a b 1)))
    exact Dv.sum fun a _ => Dv.sum fun b _ => Dv.smul (r := x a b) (hx a b) (h a b p)

theorem Unif.all {ι : Type*} [Finite ι] {P : ι → ℕ → ∀ (p : ℕ) [Fact p.Prime], Prop}
    (h : ∀ i, Unif (P i)) : Unif fun c p _ => ∀ i, P i c p :=
  (EvB.all h).imp fun _ h p _ i => h i p
theorem Unif.and {P Q : ℕ → ∀ (p : ℕ) [Fact p.Prime], Prop} (h : Unif P) (h' : Unif Q) :
    Unif fun c p _ => P c p ∧ Q c p := (EvB.and h h').imp fun _ h p _ => ⟨h.1 p, h.2 p⟩
theorem Unif.imp {P Q : ℕ → ∀ (p : ℕ) [Fact p.Prime], Prop} (h : Unif P)
    (h' : ∀ c (p : ℕ) [Fact p.Prime], P c p → Q c p) : Unif Q :=
  EvB.imp h fun c h p _ => h' c p (h p)
/-- Weaken a bound by a fixed factor and shift. -/
theorem Unif.scale {P Q : ℕ → ∀ (p : ℕ) [Fact p.Prime], Prop} (h : Unif P) (k l : ℕ)
    (h' : ∀ c c' (p : ℕ) [Fact p.Prime], k * c + l ≤ c' → P c p → Q c' p) : Unif Q :=
  let ⟨a, ha⟩ := h; ⟨k * a + l, fun c hc p _ => h' a c p hc (ha a le_rfl p)⟩

end

end Calculus.Ad
