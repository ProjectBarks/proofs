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

public import CubicKernel.Base
public import CubicKernel.Approx.Unit

@[expose] public section

/-! # The congruence filtration at a place and realizable vectors -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## Depth of global elements at a place -/

/-- `x ∈ p^n O_v`. -/
def GD (v : Place) (n : ℤ) (x : Z.D) : Prop := Dp v n (Z.loc v x)

/-- `q ∈ p^n ℤ_v`. -/
def GQ (v : Place) (n : ℤ) (q : ℚ) : Prop := VDeep v n (q : Kv v)

theorem gd_zero (n : ℤ) : GD v n (0 : Z.D) := by unfold GD; rw [map_zero]; exact dp_zero n
theorem GD.add {n : ℤ} {x y : Z.D} (hx : GD v n x) (hy : GD v n y) : GD v n (x + y) := by
  unfold GD; rw [map_add]; exact Dp.add hx hy
theorem GD.sub {n : ℤ} {x y : Z.D} (hx : GD v n x) (hy : GD v n y) : GD v n (x - y) := by
  unfold GD; rw [map_sub]; exact Dp.sub hx hy
theorem GD.neg {n : ℤ} {x : Z.D} (hx : GD v n x) : GD v n (-x) := by
  unfold GD; rw [map_neg]; exact Dp.neg hx
theorem GD.mul {m n : ℤ} {x y : Z.D} (hx : GD v m x) (hy : GD v n y) : GD v (m + n) (x * y) := by
  unfold GD; rw [map_mul]; exact Dp.mul hx hy
theorem GD.mono {m n : ℤ} {x : Z.D} (hx : GD v n x) (h : m ≤ n) : GD v m x := Dp.mono hx h
theorem GD.smul {m n : ℤ} {q : ℚ} {x : Z.D} (hq : GQ v m q) (hx : GD v n x) :
    GD v (m + n) (q • x) := by
  unfold GD; rw [loc_smul]; exact Dp.smul hq hx
theorem GD.swap {n : ℤ} {x y : Z.D} (h : GD v n (x - y)) : GD v n (y - x) := by
  simpa using h.neg
theorem GD.trans {n : ℤ} {x y z : Z.D} (h : GD v n (x - y)) (h' : GD v n (y - z)) :
    GD v n (x - z) := by simpa using h.add h'
theorem gd_sum {ι : Type} (s : Finset ι) {n : ℤ} {f : ι → Z.D} (h : ∀ i ∈ s, GD v n (f i)) :
    GD v n (∑ i ∈ s, f i) := by
  unfold GD; rw [map_sum]; exact dp_sum s h
theorem gd_iff {n : ℤ} {x : Z.D} : GD v n x ↔ ∀ i, GQ v n ((ob Z).repr x i) := by
  simp [GD, GQ, Dp]
theorem GD.trd {n : ℤ} {x : Z.D} (hx : GD v n x) : GQ v n (trd x) := by
  simpa [GQ] using Dp.trd hx
theorem gq_int (z : ℤ) : GQ v 0 z := by simpa [GQ] using vdeep_intCast (v := v) z
theorem gq_nat (z : ℕ) : GQ v 0 z := by simpa [GQ] using vdeep_natCast (v := v) z
theorem GD.int {n : ℤ} {x : Z.D} (hx : GD v n x) (z : ℤ) : GD v n ((z : ℚ) • x) := by
  simpa using hx.smul (gq_int z)
theorem GD.nat {n : ℤ} {x : Z.D} (hx : GD v n x) (z : ℕ) : GD v n ((z : ℚ) • x) := by
  simpa using hx.smul (gq_nat z)
theorem gd_of_mem {x : Z.D} (hx : x ∈ Z.O) : GD v 0 x := dp_loc hx
theorem GQ.smul1 {n : ℤ} {q : ℚ} (hq : GQ v n q) : GD v n (q • (1 : Z.D)) := by
  simpa using (gd_of_mem (Z := Z) (v := v) (ord Z).one_mem).smul hq

theorem GD.pr {n : ℤ} {x : Z.D} (hx : GD v n x) : GD v n (pr x) :=
  (hx.nat 3).sub hx.trd.smul1

theorem gd_pow_smul {m : ℕ} {n : ℤ} {x : Z.D} :
    GD v (m + n) ((v.prime : ℚ) ^ m • x) ↔ GD v n x := by
  unfold GD; rw [loc_smul]; push_cast; exact dp_pow_smul

/-- A linear map loses boundedly much depth. -/
theorem exists_gd_linear (f : Module.End ℚ Z.D) :
    ∃ k : ℕ, ∀ n x, GD v n x → GD v (n - k) (f x) := by
  choose m hm using fun i ↦ exists_dp (Z.loc v (f (ob Z i)))
  refine ⟨Finset.univ.sup m, fun n x hx ↦ ?_⟩
  rw [← (ob Z).sum_repr x, map_sum]
  refine gd_sum _ fun i _ ↦ ?_
  rw [map_smul, sub_eq_add_neg]
  exact GD.smul (gd_iff.1 hx i)
    (Dp.mono (hm i) (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup (Finset.mem_univ i)))))

/-! ## The filtration of `G(ℚ)` at a place -/

/-- `g - 1`. -/
def vec (g : Z.G) : Z.D := val g - 1

variable (Z v) in
/-- Global elements in `K_v(n)`. -/
def FG (n : ℕ) : Subgroup Z.G := (Ksub Z v n).comap (Z.toLoc v)

theorem mem_FG {n : ℕ} {g : Z.G} : g ∈ FG Z v n ↔ GD v n (vec g) := by
  change Dp v n (Z.loc v (val g) - 1) ↔ _
  rw [GD, vec, map_sub, map_one]

theorem FG_anti {m n : ℕ} (h : m ≤ n) : FG Z v n ≤ FG Z v m := fun _ hg ↦ Ksub_anti h hg

theorem vec_one : vec (1 : Z.G) = 0 := sub_self _

theorem gd_vec_mul {r : ℕ} {g h : Z.G} (hg : g ∈ FG Z v r) (hh : h ∈ FG Z v r) :
    GD v (r + r) (vec (g * h) - (vec g + vec h)) := by
  rw [show vec (g * h) - (vec g + vec h) = vec g * vec h by simp only [vec, val_mul]; noncomm_ring]
  exact (mem_FG.1 hg).mul (mem_FG.1 hh)

theorem gd_vec_inv {r : ℕ} {g : Z.G} (hg : g ∈ FG Z v r) :
    GD v (r + r) (vec g⁻¹ - -vec g) := by
  have := gd_vec_mul (inv_mem hg) hg
  rw [inv_mul_cancel, vec_one] at this
  convert this.neg using 1; abel

theorem gd_vec_pow {r : ℕ} {g : Z.G} (hg : g ∈ FG Z v r) (n : ℕ) :
    GD v (r + r) (vec (g ^ n) - (n : ℚ) • vec g) := by
  induction n with
  | zero => simpa [vec_one] using gd_zero (Z := Z) (v := v) _
  | succ n ih =>
    convert (gd_vec_mul (pow_mem hg n) hg).add ih using 1
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]; abel

theorem gd_vec_pow_pow {r : ℕ} (hr : 2 ≤ r) {g : Z.G} (hg : g ∈ FG Z v r) (t : ℕ) :
    g ^ v.prime ^ t ∈ FG Z v (r + t) ∧
      GD v (r + t + 1) (vec (g ^ v.prime ^ t) - (v.prime : ℚ) ^ t • vec g) := by
  induction t with
  | zero => simpa using ⟨hg, gd_zero _⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 := (gd_vec_pow h1 v.prime).mono (m := r + t + 1 + 1) (by push_cast; omega)
    have e2 := (gd_pow_smul (m := 1)).2 h2
    rw [pow_one] at e2
    have e3 : GD v (r + (t + 1 : ℕ) + 1)
        (vec (g ^ v.prime ^ (t + 1)) - (v.prime : ℚ) ^ (t + 1) • vec g) := by
      rw [pow_succ, pow_mul, pow_succ', mul_smul]
      rw [smul_sub] at e2
      convert e1.trans (e2.mono (by push_cast; omega)) using 2
      all_goals (push_cast; ring)
    refine ⟨mem_FG.2 ?_, e3⟩
    have e4 := (gd_pow_smul (m := t + 1)).2 (mem_FG.1 hg)
    have := (e3.mono (m := r + (t + 1 : ℕ)) (by omega)).add (e4.mono (by push_cast; omega))
    simpa using this

/-! ## Realizable vectors -/

/-- Some element of `H` of depth `r` has `h - 1 ≡ y` modulo level `s`. -/
def Rz (H : Subgroup Z.G) (v : Place) (r s : ℕ) (y : Z.D) : Prop :=
  ∃ h ∈ H, h ∈ FG Z v r ∧ GD v s (vec h - y)

section Rz

variable {H : Subgroup Z.G} {r s : ℕ} (hs : s ≤ r + r)
include hs

theorem Rz.add {x y : Z.D} (hx : Rz H v r s x) (hy : Rz H v r s y) : Rz H v r s (x + y) := by
  obtain ⟨g, hg, hg', ex⟩ := hx
  obtain ⟨h, hh, hh', ey⟩ := hy
  refine ⟨g * h, mul_mem hg hh, mul_mem hg' hh', ?_⟩
  convert ((gd_vec_mul hg' hh').mono (by omega)).add (ex.add ey) using 1; abel

theorem Rz.neg {x : Z.D} (hx : Rz H v r s x) : Rz H v r s (-x) := by
  obtain ⟨g, hg, hg', ex⟩ := hx
  refine ⟨g⁻¹, inv_mem hg, inv_mem hg', ?_⟩
  convert ((gd_vec_inv hg').mono (by omega)).sub ex using 1; abel

theorem Rz.nat {x : Z.D} (hx : Rz H v r s x) (n : ℕ) : Rz H v r s ((n : ℚ) • x) := by
  obtain ⟨g, hg, hg', ex⟩ := hx
  refine ⟨g ^ n, pow_mem hg n, pow_mem hg' n, ?_⟩
  convert ((gd_vec_pow hg' n).mono (by omega)).add (ex.nat n) using 1
  rw [smul_sub]; abel

theorem Rz.int {x : Z.D} (hx : Rz H v r s x) (z : ℤ) : Rz H v r s ((z : ℚ) • x) := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simpa using hx.nat hs n
  · simpa using (hx.nat hs n).neg hs

theorem Rz.sum {ι : Type} (S : Finset ι) {f : ι → Z.D} (h : ∀ i ∈ S, Rz H v r s (f i)) :
    Rz H v r s (∑ i ∈ S, f i) :=
  Finset.sum_induction f (Rz H v r s) (fun _ _ ↦ Rz.add hs)
    ⟨1, one_mem _, one_mem _, by simpa [vec_one] using gd_zero _⟩ h

end Rz

theorem Rz.congr {H : Subgroup Z.G} {r s : ℕ} {x y : Z.D} (hx : Rz H v r s x)
    (h : GD v s (x - y)) : Rz H v r s y :=
  let ⟨g, hg, hg', e⟩ := hx; ⟨g, hg, hg', e.trans h⟩

end

end CubicKernel.Arith
