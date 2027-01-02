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

/-!
# Lie lattices in `M_d(ℤ_p)` and their exponential calculus

Operations on group elements are written in logarithmic coordinates: `lmul x y` is
`log (exp x exp y)`, `lad x y` is `exp x · y · exp (-x)`. A `LieLat` is a lattice `L` in a Lie
subalgebra `V` of `M_d(ℚ_p)` with `p^c (V ∩ M_d(ℤ_p)) ⊆ L ⊆ V ∩ M_d(ℤ_p)`. `M.F i` is `p^i L`.
The loss in all estimates is `M.ω = c + 8`.
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Shared Filter Topology

noncomputable section

variable {p d : ℕ} [hp : Fact p.Prime]

/-- The Lie bracket of matrices. -/
def br (x y : PMat p d) : PMat p d := x * y - y * x

/-- `p^i • x`. -/
def sc (i : ℤ) (x : PMat p d) : PMat p d := (p : ℚ_[p]) ^ i • x

section Ops
variable {x y z : PMat p d} {a b i j : ℤ}

theorem sc_sc (i j : ℤ) (x : PMat p d) : sc i (sc j x) = sc (i + j) x := by
  rw [sc, sc, sc, smul_smul, zpow_add₀ p_ne]
@[simp] theorem sc_zero (x : PMat p d) : sc 0 x = x := by simp [sc]
@[simp] theorem sc_zero' (i : ℤ) : sc i (0 : PMat p d) = 0 := smul_zero _
theorem sc_add (i : ℤ) (x y : PMat p d) : sc i (x + y) = sc i x + sc i y := smul_add _ _ _
theorem sc_sub (i : ℤ) (x y : PMat p d) : sc i (x - y) = sc i x - sc i y := smul_sub _ _ _
theorem sc_neg (i : ℤ) (x : PMat p d) : sc i (-x) = -sc i x := smul_neg _ _
theorem sc_sum {ι : Type*} (i : ℤ) (s : Finset ι) (f : ι → PMat p d) :
    sc i (∑ t ∈ s, f t) = ∑ t ∈ s, sc i (f t) := smul_sum
theorem sc_neg_sc (i : ℤ) (x : PMat p d) : sc (-i) (sc i x) = x := by simp [sc_sc]
theorem sc_sc_neg (i : ℤ) (x : PMat p d) : sc i (sc (-i) x) = x := by simp [sc_sc]
theorem sc_nat (n : ℕ) (x : PMat p d) : sc n x = (p ^ n) • x := by
  rw [sc, zpow_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
theorem sc_zsmul (i n : ℤ) (x : PMat p d) : sc i (n • x) = n • sc i x := smul_comm _ _ _

theorem dp_sc : Dp (i + j) (sc i x) ↔ Dp j x := Dp.zpow_smul_iff i

theorem br_add_left (x y z : PMat p d) : br (x + y) z = br x z + br y z := by
  simp only [br]; noncomm_ring
theorem br_add_right (x y z : PMat p d) : br x (y + z) = br x y + br x z := by
  simp only [br]; noncomm_ring
theorem br_sub_left (x y z : PMat p d) : br (x - y) z = br x z - br y z := by
  simp only [br]; noncomm_ring
theorem br_sub_right (x y z : PMat p d) : br x (y - z) = br x y - br x z := by
  simp only [br]; noncomm_ring
theorem br_swap (x y : PMat p d) : br y x = -br x y := by simp [br]
theorem br_smul_left (r : ℚ_[p]) (x y : PMat p d) : br (r • x) y = r • br x y := by
  simp [br, smul_sub]
theorem br_smul_right (r : ℚ_[p]) (x y : PMat p d) : br x (r • y) = r • br x y := by
  simp [br, smul_sub]
theorem br_sc_left (i : ℤ) (x y : PMat p d) : br (sc i x) y = sc i (br x y) := br_smul_left ..
theorem br_sc_right (i : ℤ) (x y : PMat p d) : br x (sc i y) = sc i (br x y) := br_smul_right ..
theorem br_zsmul_left (n : ℤ) (x y : PMat p d) : br (n • x) y = n • br x y := by
  rw [← Int.cast_smul_eq_zsmul ℚ_[p], br_smul_left, Int.cast_smul_eq_zsmul]
theorem br_zsmul_right (n : ℤ) (x y : PMat p d) : br x (n • y) = n • br x y := by
  rw [← Int.cast_smul_eq_zsmul ℚ_[p], br_smul_right, Int.cast_smul_eq_zsmul]
@[simp] theorem br_zero_left (x : PMat p d) : br 0 x = 0 := by simp [br]
@[simp] theorem br_zero_right (x : PMat p d) : br x 0 = 0 := by simp [br]

theorem Dp.br (hx : Dp i x) (hy : Dp j y) : Dp (i + j) (br x y) :=
  (hx.mul hy).sub (hy.mul' hx (by omega))

/-- Multiplication in logarithmic coordinates. -/
def lmul (x y : PMat p d) : PMat p d := plog (pexp x * pexp y)

/-- Conjugation by `exp x`. -/
def lad (x y : PMat p d) : PMat p d := pexp x * y * pexp (-x)

/-- The commutator in logarithmic coordinates. -/
def lcomm (x y : PMat p d) : PMat p d := lmul (lad x y) (-y)

theorem dp_pexp_mul (ha : 2 ≤ a) (hx : Dp a x) (hy : Dp a y) : Dp a (pexp x * pexp y - 1) :=
  dp_mul_sub_one (by omega) (dp_pexp ha hx) (dp_pexp ha hy)

theorem pexp_lmul (hx : Dp 2 x) (hy : Dp 2 y) : pexp (lmul x y) = pexp x * pexp y :=
  pexp_plog (dp_pexp_mul le_rfl hx hy)

theorem dp_lmul (ha : 2 ≤ a) (hx : Dp a x) (hy : Dp a y) : Dp a (lmul x y) :=
  dp_plog ha (dp_pexp_mul ha hx hy)

theorem lmul_zero (hx : Dp 2 x) : lmul x 0 = x := by rw [lmul, pexp_zero, mul_one, plog_pexp hx]
theorem zero_lmul (hx : Dp 2 x) : lmul 0 x = x := by rw [lmul, pexp_zero, one_mul, plog_pexp hx]
theorem lmul_neg (hx : Dp 2 x) : lmul x (-x) = 0 := by rw [lmul, pexp_mul_neg hx, plog_one]

theorem lmul_assoc (hx : Dp 2 x) (hy : Dp 2 y) (hz : Dp 2 z) :
    lmul (lmul x y) z = lmul x (lmul y z) := by
  conv_lhs => rw [lmul, pexp_lmul hx hy]
  conv_rhs => rw [lmul, pexp_lmul hy hz]
  rw [mul_assoc]

theorem dp_lmul_neg_iff (hx : Dp 2 x) (hy : Dp 2 y) (hj : 2 ≤ j) :
    Dp j (lmul (-x) y) ↔ Dp j (y - x) := by
  rw [← dp_neg_mul_iff hx hy]
  refine ⟨fun h => ?_, dp_plog hj⟩
  have := dp_pexp hj h
  rwa [pexp_lmul hx.neg hy] at this

theorem dp_pexp_sub_rem (ha : 2 ≤ a) (hx : Dp a x) (hy : Dp a y) (h : Dp j (x - y)) :
    Dp (j + a - 1) (pexp x - pexp y - (x - y)) := by
  have h1 := (pexp_sub_texp (hx.mono ha) ((j + a).toNat + 3)).mono (j := j + a - 1) (by omega)
  have h2 := (pexp_sub_texp (hy.mono ha) ((j + a).toNat + 3)).mono (j := j + a - 1) (by omega)
  have h3 : Dp (j + a - 1) (texp ((j + a).toNat + 3) x - texp ((j + a).toNat + 3) y - (x - y)) := by
    rw [Filt.texp_eq', Filt.texp_eq', add_sub_add_left_eq_sub]
    exact Filt.tame_exp.sub_rem (V := pfilt p d) (by omega) (by omega) hx hy h
  convert (h1.sub h2).add h3 using 1; abel

theorem lad_sub (x y z : PMat p d) : lad x (y - z) = lad x y - lad x z := by
  simp [lad, mul_sub, sub_mul]
theorem lad_add (x y z : PMat p d) : lad x (y + z) = lad x y + lad x z := by
  simp [lad, mul_add, add_mul]
theorem lad_smul (r : ℚ_[p]) (x y : PMat p d) : lad x (r • y) = r • lad x y := by
  simp [lad]
theorem lad_sc (i : ℤ) (x y : PMat p d) : lad x (sc i y) = sc i (lad x y) := lad_smul ..
theorem lad_zsmul (n : ℤ) (x y : PMat p d) : lad x (n • y) = n • lad x y := by
  rw [← Int.cast_smul_eq_zsmul ℚ_[p], lad_smul, Int.cast_smul_eq_zsmul]

theorem dp_lad (hx : Dp 2 x) (hy : Dp b y) : Dp b (lad x y) :=
  ((apx_pexp hx).mem.mul' hy (k := b) (by omega)).mul' (apx_pexp hx.neg).mem (by omega)

theorem lad_sub_self (hx : Dp 2 x) (y : PMat p d) :
    lad x y - y = (pexp x * y - y * pexp x) * pexp (-x) := by
  rw [sub_mul, mul_assoc y, pexp_mul_neg hx, mul_one, lad]

theorem dp_lad_sub (ha : 2 ≤ a) (hx : Dp a x) (hy : Dp b y) : Dp (a + b) (lad x y - y) := by
  rw [lad_sub_self (hx.mono ha), show pexp x * y - y * pexp x = br (pexp x - 1) y by
    simp only [br]; noncomm_ring]
  exact ((dp_pexp ha hx).br hy).mul' (apx_pexp (hx.mono ha).neg).mem (by omega)

theorem dp_lad_rem (ha : 2 ≤ a) (hx : Dp a x) (hy : Dp b y) :
    Dp (a + a + b - 1) (lad x y - y - br x y) := by
  have e : lad x y - y - br x y = br (pexp x - 1 - x) y * pexp (-x) + br x y * (pexp (-x) - 1) := by
    rw [lad_sub_self (hx.mono ha)]; simp only [br]; noncomm_ring
  rw [e]
  exact (((dp_pexp_rem ha hx).br hy).mul' (apx_pexp (hx.mono ha).neg).mem (by omega)).add
    ((hx.br hy).mul' (dp_pexp ha hx.neg) (by omega))

/-- First-order variation of `lad · z`. -/
theorem dp_lad_diff (ha : 2 ≤ a) (hx : Dp a x) (hy : Dp a y) (h : Dp j (x - y)) (hz : Dp b z) :
    Dp (j + a + b - 1) (lad x z - lad y z - br (x - y) z) := by
  have hx2 := hx.mono ha
  have hy2 := hy.mono ha
  have hn : Dp j (-x - -y) := by rw [neg_sub_neg]; exact h.symm
  set E := pexp x - pexp y
  set E' := pexp (-x) - pexp (-y)
  have hE : Dp j E := dp_pexp_sub hx2 hy2 h
  have hE' : Dp j E' := dp_pexp_sub hx2.neg hy2.neg hn
  have r1 : Dp (j + a - 1) (E - (x - y)) := dp_pexp_sub_rem ha hx hy h
  have r2 : Dp (j + a - 1) (E' - (-x - -y)) := dp_pexp_sub_rem ha hx.neg hy.neg hn
  have e : lad x z - lad y z - br (x - y) z = E * z * (pexp (-x) - 1) + (E - (x - y)) * z +
      (pexp y - 1) * z * E' + z * (E' - (-x - -y)) := by
    simp only [E, E', lad, br]; noncomm_ring
  rw [e]
  refine (((hE.mul hz).mul' (dp_pexp ha hx.neg) (by omega)).add (r1.mul' hz (by omega))).add
    (((dp_pexp ha hy).mul hz).mul' hE' (by omega)) |>.add (hz.mul' r2 (by omega))

theorem pexp_lad (hx : Dp 2 x) (hy : Dp 2 y) : pexp (lad x y) = pexp x * pexp y * pexp (-x) := by
  have hpow : ∀ n : ℕ, lad x y ^ n = lad x (y ^ n) := fun n => by
    induction n with
    | zero => simp [lad, pexp_mul_neg hx]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ, lad, lad, lad]
      calc pexp x * y ^ n * pexp (-x) * (pexp x * y * pexp (-x))
          = pexp x * y ^ n * (pexp (-x) * pexp x) * y * pexp (-x) := by noncomm_ring
        _ = _ := by rw [pexp_neg_mul hx]; noncomm_ring
  have ht : ∀ K, texp K (lad x y) = lad x (texp K y) := fun K => by
    simp only [texp, dpow]
    simp only [hpow]
    simp only [lad, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
  refine (apx_pexp (dp_lad hx hy)).eq_const (y := lad x (pexp y)) fun K _ => ?_
  rw [ht, ← lad_sub]
  exact dp_lad hx (pexp_sub_texp hy K).symm

theorem lcomm_eq (hx : Dp 2 x) (hy : Dp 2 y) :
    lcomm x y = plog (pexp x * pexp y * pexp (-x) * pexp (-y)) := by
  rw [lcomm, lmul, pexp_lad hx hy]

theorem lmul_lcomm (hx : Dp 2 x) (hy : Dp 2 y) : lmul (lmul (lmul x y) (-x)) (-y) = lcomm x y := by
  rw [lcomm_eq hx hy, lmul, pexp_lmul (dp_lmul le_rfl hx hy) hx.neg, pexp_lmul hx hy]

end Ops

/-! ### Closure of Lie subalgebras -/

section Lie
variable {V : Submodule ℚ_[p] (PMat p d)} {x y : PMat p d}

theorem mem_of_approx (h : ∀ K : ℕ, ∃ z ∈ V, Dp K (x - z)) : x ∈ V := by
  choose z hz hd using h
  have ht : Tendsto z atTop (𝓝 x) := by
    have := Dp.tendsto_zero (f := fun K => x - z K) fun i =>
      eventually_atTop.2 ⟨i, fun K hK => (hd K).mono (by omega)⟩
    simpa using (tendsto_const_nhds (x := x)).sub this
  exact (Submodule.isClosed_of_finiteDimensional V).mem_of_tendsto ht
    (Eventually.of_forall hz)

variable (hV : ∀ x ∈ V, ∀ y ∈ V, br x y ∈ V)
include hV

theorem lmul_mem (hx : Dp 2 x) (hy : Dp 2 y) (hxV : x ∈ V) (hyV : y ∈ V) : lmul x y ∈ V := by
  refine mem_of_approx fun K => ?_
  obtain ⟨z, hz, hd⟩ := Filt.tlog_mul_mem_lie (V := pfilt p d) (L := V.restrictScalars ℚ) hV
    (K := K + 3) (by omega) le_rfl hx hy hxV hyV
  exact ⟨z, hz, ((apx_plog ((apx_pexp hx).mul (apx_pexp hy)) (dp_pexp_mul le_rfl hx hy)).sub
    K).trans (Dp.mono hd (by omega))⟩

theorem lad_mem (hx : Dp 2 x) (hyV : y ∈ V) (hxV : x ∈ V) : lad x y ∈ V := by
  obtain ⟨i, hi⟩ := Dp.exists_bound y
  have hy : Dp 2 (sc (2 - i) y) := (dp_sc.2 hi).mono (by omega)
  set w := sc (2 - i) y
  have hwV : w ∈ V := V.smul_mem _ hyV
  suffices lad x w ∈ V by
    have := V.smul_mem ((p : ℚ_[p]) ^ (-(2 - i))) this
    rwa [← sc, ← lad_sc, sc_neg_sc] at this
  refine mem_of_approx fun K => ?_
  have hu := Filt.lift_mem0 (V := pfilt p d) (K := K + 3) le_rfl hx
  have hw := Filt.lift_mem0 (V := pfilt p d) (K := K + 3) le_rfl hy
  have hL := Ser.inL_conj (L := V.restrictScalars ℚ) hV (Ser.InL.mono' (K := K + 3) 1 hxV).neg
    (Ser.InL.mono' 1 hwV)
  refine ⟨Ser.ev (Ser.conj (-Ser.mono 1 x : Ser (K + 3) _) (Ser.mono 1 w)),
    V.sum_mem fun n _ => hL n, ?_⟩
  have hry : (pfilt p d).Rel (Ser.mono 1 w : Ser (K + 3) _) w := by
    simpa [Ser.ev_mono (show 1 < K + 3 by omega)] using Filt.rel_of_G hw
  have h := ((Filt.rel_lift (by omega) le_rfl hx).mul hry).mul
    (Filt.rel_lift (by omega) le_rfl (neg_mem hx))
  rw [Filt.mono_neg, mul_assoc, Ser.mul_ex hu.1.neg, ← mul_assoc, Ser.ex_mul_neg hu.1,
    one_mul] at h
  have h' := (((apx_pexp hx).mul (Apx.const (hy.mono (by omega)))).mul (apx_pexp hx.neg)).sub
    (K + 3)
  exact (h'.trans (Dp.symm h.2)).mono (by omega)

end Lie

/-! ### Lattices -/

/-- A Lie lattice in `M_d(ℤ_p)`. -/
structure LieLat (p d : ℕ) [Fact p.Prime] where
  /-- The ambient Lie algebra. -/
  V : Submodule ℚ_[p] (PMat p d)
  /-- The lattice. -/
  L : AddSubgroup (PMat p d)
  /-- `p^c (V ∩ M_d(ℤ_p)) ⊆ L`. -/
  c : ℕ
  le_V : ∀ x ∈ L, x ∈ V
  int : ∀ x ∈ L, Dp 0 x
  lie : ∀ x ∈ V, ∀ y ∈ V, br x y ∈ V
  br_mem : ∀ x ∈ L, ∀ y ∈ L, br x y ∈ L
  sat : ∀ x ∈ V, Dp c x → x ∈ L

namespace LieLat
variable (M : LieLat p d) {x y z : PMat p d} {a b i j k : ℤ}

/-- The loss in the exponential calculus of `M`. -/
def ω : ℤ := M.c + 8

theorem ω_ge : 8 ≤ M.ω := by unfold ω; omega

/-- `p^i L`. -/
def F (i : ℤ) : AddSubgroup (PMat p d) where
  carrier := {x | sc (-i) x ∈ M.L}
  add_mem' hx hy := by rw [Set.mem_ofPred_eq, sc_add]; exact add_mem hx hy
  zero_mem' := by rw [Set.mem_ofPred_eq, sc_zero']; exact zero_mem _
  neg_mem' hx := by rw [Set.mem_ofPred_eq, sc_neg]; exact neg_mem hx

variable {M}

theorem mem_F : x ∈ M.F i ↔ sc (-i) x ∈ M.L := Iff.rfl
theorem mem_F_zero : x ∈ M.F 0 ↔ x ∈ M.L := by simp [mem_F]

theorem sc_mem_iff : sc i x ∈ M.F (i + j) ↔ x ∈ M.F j := by
  rw [mem_F, mem_F, sc_sc]; ring_nf

theorem sc_mem (hx : x ∈ M.F j) (i : ℤ) : sc i x ∈ M.F (i + j) := sc_mem_iff.2 hx

theorem sc_mem' (hx : x ∈ M.F j) (hk : k = i + j) : sc i x ∈ M.F k := hk ▸ sc_mem hx i

theorem F_V (hx : x ∈ M.F i) : x ∈ M.V := by
  have := M.V.smul_mem ((p : ℚ_[p]) ^ i) (M.le_V _ hx)
  rwa [← sc, sc_sc_neg] at this

theorem F_dp (hx : x ∈ M.F i) : Dp i x := by
  have := (dp_sc (i := i)).2 (M.int _ hx)
  rwa [sc_sc_neg, add_zero] at this

theorem mem_F_of_dp (hV : x ∈ M.V) (hx : Dp (i + M.c) x) : x ∈ M.F i :=
  M.sat _ (M.V.smul_mem _ hV) ((dp_sc (i := -i)).2 hx |>.mono (by omega))

theorem mem_F_of_dp' (hV : x ∈ M.V) (hx : Dp j x) (h : i + M.c ≤ j) : x ∈ M.F i :=
  mem_F_of_dp hV (hx.mono h)

theorem F_le (hx : x ∈ M.F i) (h : j ≤ i) : x ∈ M.F j := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  rw [mem_F, show -j = n + -i by omega, ← sc_sc, sc_nat]
  exact M.L.nsmul_mem hx _

theorem F_br (hx : x ∈ M.F i) (hy : y ∈ M.F j) : br x y ∈ M.F (i + j) := by
  rw [mem_F, neg_add, ← sc_sc, ← br_sc_right, ← br_sc_left]
  exact M.br_mem _ hx _ hy

theorem F_br' (hx : x ∈ M.F i) (hy : y ∈ M.F j) (hk : k ≤ i + j) : br x y ∈ M.F k :=
  F_le (F_br hx hy) hk

theorem F_trans (h1 : x - y ∈ M.F i) (h2 : y - z ∈ M.F i) : x - z ∈ M.F i := by
  simpa using add_mem h1 h2

theorem F_symm (h : x - y ∈ M.F i) : y - x ∈ M.F i := by simpa using neg_mem h

theorem F_of_sub (h1 : x - y ∈ M.F i) (h2 : y ∈ M.F i) : x ∈ M.F i := by
  simpa using add_mem h1 h2

/-- The standing lower bound on depths. -/
theorem two_le (ha : 2 * M.ω ≤ a) : 2 ≤ a := by have := M.ω_ge; omega

theorem F_lmul (ha : 2 * M.ω ≤ a) (hx : x ∈ M.F a) (hy : y ∈ M.F a) : lmul x y ∈ M.F a := by
  have h2 := two_le ha
  have hV := lmul_mem M.lie ((F_dp hx).mono h2) ((F_dp hy).mono h2) (F_V hx) (F_V hy)
  have := M.ω_ge
  unfold ω at ha
  exact F_of_sub (mem_F_of_dp' (sub_mem hV (add_mem (F_V hx) (F_V hy)))
    (plog_mul h2 h2 (F_dp hx) (F_dp hy)) (by omega)) (add_mem hx hy)

/-- First-order expansion of the product. -/
theorem lmul_sub (ha : 2 * M.ω ≤ a) (hb : 2 * M.ω ≤ b) (hx : x ∈ M.F a) (hy : y ∈ M.F b) :
    lmul x y - (x + y) ∈ M.F (a + b - M.ω) := by
  have h2 := two_le ha
  have h3 := two_le hb
  have hV := lmul_mem M.lie ((F_dp hx).mono h2) ((F_dp hy).mono h3) (F_V hx) (F_V hy)
  exact mem_F_of_dp' (sub_mem hV (add_mem (F_V hx) (F_V hy)))
    (plog_mul h2 h3 (F_dp hx) (F_dp hy)) (by unfold ω; omega)

/-- `log (exp (-x) exp y) ≡ y - x` modulo `p^(j+a-ω) L`. -/
theorem lmul_neg_sub (ha : 2 * M.ω ≤ a) (haj : a ≤ j) (hx : x ∈ M.F a)
    (hxy : y - x ∈ M.F j) : lmul (-x) y - (y - x) ∈ M.F (j + a - M.ω) := by
  have h2 := two_le ha
  have hy : y ∈ M.F a := F_of_sub (F_le hxy haj) hx
  have hV := lmul_mem M.lie ((F_dp hx).mono h2).neg ((F_dp hy).mono h2) (neg_mem (F_V hx))
    (F_V hy)
  exact mem_F_of_dp' (sub_mem hV (F_V hxy)) (plog_neg_mul h2 haj (F_dp hx) (F_dp hxy))
    (by unfold ω; omega)

/-- The isometry property. -/
theorem lmul_neg_mem_iff (ha : 2 * M.ω ≤ a) (haj : a ≤ j) (hx : x ∈ M.F a) (hy : y ∈ M.F a) :
    lmul (-x) y ∈ M.F j ↔ y - x ∈ M.F j := by
  have h2 := two_le ha
  have hx2 := (F_dp hx).mono h2
  have hy2 := (F_dp hy).mono h2
  have hω := M.ω_ge
  constructor
  · intro h
    have hd : Dp j (y - x) := (dp_lmul_neg_iff hx2 hy2 (h2.trans haj)).1 (F_dp h)
    have hV := lmul_mem M.lie hx2.neg hy2 (neg_mem (F_V hx)) (F_V hy)
    have := mem_F_of_dp' (i := j) (sub_mem hV (sub_mem (F_V hy) (F_V hx)))
      (plog_neg_mul h2 haj (F_dp hx) hd) (by unfold ω at ha; omega)
    simpa using sub_mem h this
  · intro h
    exact F_of_sub (F_le (lmul_neg_sub ha haj hx h) (by omega)) h

theorem F_lad (hx : x ∈ M.F a) (ha : 2 * M.ω ≤ a) (hy : y ∈ M.F b) : lad x y ∈ M.F b := by
  have h2 := two_le ha
  have hV := lad_mem M.lie ((F_dp hx).mono h2) (F_V hy) (F_V hx)
  exact F_of_sub (mem_F_of_dp' (sub_mem hV (F_V hy)) (dp_lad_sub h2 (F_dp hx) (F_dp hy))
    (by unfold ω at ha; omega)) hy

theorem lad_sub_mem (ha : 2 * M.ω ≤ a) (hx : x ∈ M.F a) (hy : y ∈ M.F b) :
    lad x y - y ∈ M.F (a + b - M.ω) :=
  mem_F_of_dp' (sub_mem (lad_mem M.lie ((F_dp hx).mono (two_le ha)) (F_V hy) (F_V hx)) (F_V hy))
    (dp_lad_sub (two_le ha) (F_dp hx) (F_dp hy)) (by unfold ω; omega)

/-- First-order expansion of conjugation. -/
theorem lad_rem (ha : 2 * M.ω ≤ a) (hx : x ∈ M.F a) (hy : y ∈ M.F b) :
    lad x y - y - br x y ∈ M.F (a + a + b - M.ω) :=
  mem_F_of_dp' (sub_mem (sub_mem (lad_mem M.lie ((F_dp hx).mono (two_le ha)) (F_V hy) (F_V hx))
    (F_V hy)) (M.lie _ (F_V hx) _ (F_V hy)))
    (dp_lad_rem (two_le ha) (F_dp hx) (F_dp hy)) (by unfold ω; omega)

theorem lad_sub_mem' (ha : 2 * M.ω ≤ a) (hx : x ∈ M.F a) (hy : y ∈ M.F b) :
    lad x y - y ∈ M.F (a + b) :=
  F_of_sub (F_le (lad_rem ha hx hy) (by have := M.ω_ge; omega)) (F_br hx hy)

theorem lad_diff (ha : 2 * M.ω ≤ a) (hx : x ∈ M.F a) (hy : y ∈ M.F a) (h : x - y ∈ M.F j)
    (hz : z ∈ M.F b) : lad x z - lad y z - br (x - y) z ∈ M.F (j + a + b - M.ω) := by
  have h2 := two_le ha
  exact mem_F_of_dp' (sub_mem (sub_mem (lad_mem M.lie ((F_dp hx).mono h2) (F_V hz) (F_V hx))
    (lad_mem M.lie ((F_dp hy).mono h2) (F_V hz) (F_V hy))) (M.lie _ (F_V h) _ (F_V hz)))
    (dp_lad_diff h2 (F_dp hx) (F_dp hy) (F_dp h) (F_dp hz)) (by unfold ω; omega)

/-- First-order expansion of the commutator. -/
theorem lcomm_sub (ha : 2 * M.ω ≤ a) (hb : 2 * M.ω ≤ b) (hx : x ∈ M.F a) (hy : y ∈ M.F b) :
    lcomm x y - br x y ∈ M.F (a + b + min a b - M.ω) := by
  have h2 := two_le ha
  have h3 := two_le hb
  have hx2 := (F_dp hx).mono h2
  have hy2 := (F_dp hy).mono h3
  have hV : lcomm x y ∈ M.V := lmul_mem M.lie (dp_lad hx2 hy2) hy2.neg
    (lad_mem M.lie hx2 (F_V hy) (F_V hx)) (neg_mem (F_V hy))
  have := plog_comm h2 h3 (F_dp hx) (F_dp hy)
  rw [← lcomm_eq hx2 hy2] at this
  exact mem_F_of_dp' (sub_mem hV (M.lie _ (F_V hx) _ (F_V hy))) this (by unfold ω; omega)

theorem F_lcomm (ha : 2 * M.ω ≤ a) (hb : 2 * M.ω ≤ b) (hx : x ∈ M.F a) (hy : y ∈ M.F b) :
    lcomm x y ∈ M.F (a + b) :=
  F_of_sub (F_le (lcomm_sub ha hb hx hy) (by have := M.ω_ge; omega)) (F_br hx hy)

/-- The valuation of a nonzero element, capped at `n`. -/
theorem exists_val (hx : x ∈ M.F a) (n : ℕ) :
    ∃ v : ℤ, a ≤ v ∧ v ≤ a + n ∧ x ∈ M.F v ∧ (v < a + n → x ∉ M.F (v + 1)) := by
  classical
  have key : ∀ n : ℕ, ∃ v : ℤ, a ≤ v ∧ v ≤ a + n ∧ x ∈ M.F v ∧ (v < a + n → x ∉ M.F (v + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨a, le_rfl, by simp, hx, by simp⟩
    | succ n ih =>
      obtain ⟨v, h1, h2, h3, h4⟩ := ih
      by_cases hv : v < a + n
      · exact ⟨v, h1, by omega, h3, fun _ => h4 hv⟩
      · by_cases hm : x ∈ M.F (v + 1)
        · exact ⟨v + 1, by omega, by omega, hm, fun _ => by omega⟩
        · exact ⟨v, h1, by omega, h3, fun _ => hm⟩
  exact key n

end LieLat

end

end Calculus
