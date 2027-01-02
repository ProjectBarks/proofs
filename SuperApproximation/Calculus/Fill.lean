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

public import SuperApproximation.Calculus.Lattice

/-!
# Successive approximation and exact filling in a Lie lattice

`M.Gen Φ s χ` says that every element of `p^(s+χ) L` is `Φ z` for some family `z` in `p^s L`.
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Shared Filter Topology

noncomputable section

variable {p d : ℕ} [hp : Fact p.Prime]

theorem lad_zero (y : PMat p d) : lad 0 y = y := by simp [lad, pexp_zero]

theorem lad_zero' (x : PMat p d) : lad x 0 = 0 := by simp [lad]

namespace LieLat
variable {M : LieLat p d} {J : Type*} [Fintype J]

/-- Every member of the family `z` lies in `p^s L`. -/
def Fam (M : LieLat p d) (s : ℤ) (z : J → PMat p d) : Prop := ∀ j, z j ∈ M.F s

/-- `Φ` maps `(p^s L)^J` onto a set containing `p^(s+χ) L`. -/
def Gen (M : LieLat p d) (Φ : (J → PMat p d) → PMat p d) (s χ : ℤ) : Prop :=
  ∀ t ∈ M.F (s + χ), ∃ z, M.Fam s z ∧ Φ z = t

/-- `Φ` maps `(p^s L)^J` onto a set containing `p^(s+χ) L` modulo `p^e L`. -/
def GenMod (M : LieLat p d) (Φ : (J → PMat p d) → PMat p d) (s χ e : ℤ) : Prop :=
  ∀ t ∈ M.F (s + χ), ∃ z, M.Fam s z ∧ t - Φ z ∈ M.F e

/-- `∑ j, [f j, z j]`. -/
def brSum (f z : J → PMat p d) : PMat p d := ∑ j, br (f j) (z j)

/-- `∑ j, (Ad (exp (c j)) - 1) (z j)`. -/
def adSum (c z : J → PMat p d) : PMat p d := ∑ j, (lad (c j) (z j) - z j)

/-- `∑ j, (Ad (exp (z j)) - 1) (u j)`. -/
def fillSum (u z : J → PMat p d) : PMat p d := ∑ j, (lad (z j) (u j) - u j)

variable {Φ Ψ : (J → PMat p d) → PMat p d} {s χ e a b μ γ : ℤ} {f g z w u : J → PMat p d}

omit [Fintype J] in
theorem Fam.zero (s : ℤ) : M.Fam s (0 : J → PMat p d) := fun _ => zero_mem _
omit [Fintype J] in
theorem Fam.le (h : M.Fam s z) (hs : e ≤ s) : M.Fam e z := fun j => F_le (h j) hs
omit [Fintype J] in
theorem Fam.add (h : M.Fam s z) (h' : M.Fam s w) : M.Fam s (z + w) := fun j => add_mem (h j) (h' j)
omit [Fintype J] in
theorem Fam.sub (h : M.Fam s z) (h' : M.Fam s w) : M.Fam s (z - w) := fun j => sub_mem (h j) (h' j)
omit [Fintype J] in
theorem Fam.sc (h : M.Fam s z) (i : ℤ) : M.Fam (i + s) fun j => sc i (z j) := fun j => sc_mem (h j) i

omit [Fintype J] in
theorem Gen.mod (h : M.Gen Φ s χ) (e : ℤ) : M.GenMod Φ s χ e := fun t ht => by
  obtain ⟨z, hz, rfl⟩ := h t ht
  exact ⟨z, hz, by simp⟩

omit [Fintype J] in
theorem GenMod.mono (h : M.GenMod Φ s χ e) {χ' e' : ℤ} (h1 : χ ≤ χ') (h2 : e' ≤ e) :
    M.GenMod Φ s χ' e' := fun t ht => by
  obtain ⟨z, hz, hd⟩ := h t (F_le ht (by omega))
  exact ⟨z, hz, F_le hd h2⟩

omit [Fintype J] in
/-- Shifting a homogeneous map. -/
theorem Gen.shift (h : M.Gen Φ s χ) (hΦ : ∀ i z, Φ (fun j => sc i (z j)) = sc i (Φ z)) (s' : ℤ) :
    M.Gen Φ s' χ := fun t ht => by
  obtain ⟨z, hz, hzt⟩ := h (sc (s - s') t) (sc_mem' ht (by omega))
  refine ⟨_, (hz.sc (s' - s)).le (by omega), ?_⟩
  rw [hΦ, hzt, sc_sc]; simp

omit [Fintype J] in
/-- Successive approximation. If `Ψ` follows the additive map `Φ` to first order and `Φ`
generates at every depth, then `Ψ` generates modulo any depth. -/
theorem genMod_of_approx (hΦ : ∀ s', s ≤ s' → M.GenMod Φ s' χ (s' + χ + 1))
    (h0 : Ψ 0 = 0)
    (hΨ : ∀ s' z w, s ≤ s' → M.Fam s z → M.Fam s' w → Ψ (z + w) - Ψ z - Φ w ∈ M.F (s' + χ + 1))
    (e : ℤ) : M.GenMod Ψ s χ e := fun t ht => by
  have key : ∀ n : ℕ, ∃ z, M.Fam s z ∧ t - Ψ z ∈ M.F (s + n + χ) := by
    intro n
    induction n with
    | zero => exact ⟨0, Fam.zero s, by simpa [h0] using ht⟩
    | succ n ih =>
      obtain ⟨z, hz, hd⟩ := ih
      obtain ⟨w, hw, hw'⟩ := hΦ (s + n) (by omega) _ hd
      refine ⟨z + w, hz.add (hw.le (by omega)), ?_⟩
      have := sub_mem hw' (hΨ (s + n) z w (by omega) hz hw)
      convert F_le this (j := s + (n + 1 : ℕ) + χ) (by omega) using 1
      abel
  obtain ⟨z, hz, hd⟩ := key (e - s - χ).toNat
  exact ⟨z, hz, F_le hd (by omega)⟩

omit [Fintype J] in
/-- Perturbing an additive generating map. -/
theorem Gen.perturb (h : M.Gen Φ s χ) (hΦ : ∀ i z, Φ (fun j => sc i (z j)) = sc i (Φ z))
    (h0 : Ψ 0 = 0) (hadd : ∀ z w, Ψ (z + w) = Ψ z + Ψ w)
    (hΨ : ∀ s' w, s ≤ s' → M.Fam s' w → Ψ w - Φ w ∈ M.F (s' + χ + 1)) (e : ℤ) :
    M.GenMod Ψ s χ e :=
  genMod_of_approx (fun s' _ => (h.shift hΦ s').mod _) h0
    (fun s' z w hs _ hw => by rw [hadd, add_sub_cancel_left]; exact hΨ s' w hs hw) e

/-! ### Sums of brackets -/

theorem brSum_sc (f : J → PMat p d) (i : ℤ) (z : J → PMat p d) :
    brSum f (fun j => sc i (z j)) = sc i (brSum f z) := by simp [brSum, br_sc_right, sc_sum]
theorem brSum_sc_left (f : J → PMat p d) (i : ℤ) (z : J → PMat p d) :
    brSum (fun j => sc i (f j)) z = sc i (brSum f z) := by simp [brSum, br_sc_left, sc_sum]
@[simp] theorem brSum_zero (f : J → PMat p d) : brSum f 0 = 0 := by simp [brSum]
theorem brSum_add (f z w : J → PMat p d) : brSum f (z + w) = brSum f z + brSum f w := by
  simp [brSum, br_add_right, sum_add_distrib]
theorem brSum_sub (f z w : J → PMat p d) : brSum f (z - w) = brSum f z - brSum f w := by
  simp [brSum, br_sub_right, sum_sub_distrib]
theorem brSum_sub_left (f g z : J → PMat p d) : brSum (f - g) z = brSum f z - brSum g z := by
  simp [brSum, br_sub_left, sum_sub_distrib]
theorem brSum_mem (hf : M.Fam a f) (hz : M.Fam b z) : brSum f z ∈ M.F (a + b) :=
  sum_mem fun j _ => F_br (hf j) (hz j)

theorem Gen.brSum_shift (h : M.Gen (brSum f) s χ) (s' : ℤ) : M.Gen (brSum f) s' χ :=
  h.shift (brSum_sc f) s'

theorem Gen.brSum_scale (h : M.Gen (brSum f) s χ) (i : ℤ) :
    M.Gen (brSum fun j => sc i (f j)) s (χ + i) := fun t ht => by
  obtain ⟨z, hz, hzt⟩ := h (sc (-i) t) (sc_mem' ht (by omega))
  exact ⟨z, hz, by rw [brSum_sc_left, hzt, sc_sc_neg]⟩

theorem Gen.brSum_perturb (h : M.Gen (brSum f) s χ) (hg : M.Fam (χ + 1) (g - f)) (e : ℤ) :
    M.GenMod (brSum g) s χ e :=
  h.perturb (brSum_sc f) (brSum_zero g) (brSum_add g) (fun s' w _ hw => by
    rw [← brSum_sub_left]; exact F_le (brSum_mem hg hw) (by omega)) e

/-! ### Sums of conjugation differences -/

@[simp] theorem adSum_zero (c : J → PMat p d) : adSum c 0 = 0 := by simp [adSum, lad_zero']
theorem adSum_add (c z w : J → PMat p d) : adSum c (z + w) = adSum c z + adSum c w := by
  simp only [adSum, ← sum_add_distrib, Pi.add_apply, lad_add]
  exact sum_congr rfl fun _ _ => by abel
theorem adSum_sub (c z w : J → PMat p d) : adSum c (z - w) = adSum c z - adSum c w := by
  simp only [adSum, ← sum_sub_distrib, Pi.sub_apply, lad_sub]
  exact sum_congr rfl fun _ _ => by abel
theorem adSum_mem (ha : 2 * M.ω ≤ a) (hf : M.Fam a f) (hz : M.Fam b z) :
    adSum f z ∈ M.F (a + b) := sum_mem fun j _ => lad_sub_mem' ha (hf j) (hz j)
theorem adSum_sub_brSum (ha : 2 * M.ω ≤ a) (hf : M.Fam a f) (hz : M.Fam b z) :
    adSum f z - brSum f z ∈ M.F (a + a + b - M.ω) := by
  rw [adSum, brSum, ← sum_sub_distrib]
  exact sum_mem fun j _ => lad_rem ha (hf j) (hz j)

/-- Conjugation differences generate where brackets do. -/
theorem Gen.adSum (ha : 2 * M.ω ≤ a) (hf : M.Fam a f) (h : M.Gen (brSum f) 0 (a + χ))
    (hχ : χ + M.ω + 1 ≤ a) (s e : ℤ) : M.GenMod (adSum f) s (a + χ) e :=
  (h.brSum_shift s).perturb (brSum_sc f) (adSum_zero f) (adSum_add f)
    (fun _ _ _ hw => F_le (adSum_sub_brSum ha hf hw) (by omega)) e

/-! ### Exact filling -/

@[simp] theorem fillSum_zero (u : J → PMat p d) : fillSum u 0 = 0 := by
  simp [fillSum, lad_zero]

theorem fillSum_mem (hγ : 2 * M.ω ≤ γ) (hu : M.Fam μ u) (hz : M.Fam γ z) :
    fillSum u z ∈ M.F (γ + μ) := sum_mem fun j _ => lad_sub_mem' hγ (hz j) (hu j)

theorem fillSum_diff (hγ : 2 * M.ω ≤ γ) (hγs : γ ≤ s) (hu : M.Fam μ u) (hz : M.Fam γ z)
    (hw : M.Fam s w) : fillSum u (z + w) - fillSum u z - -brSum u w ∈ M.F (s + γ + μ - M.ω) := by
  rw [sub_neg_eq_add, fillSum, fillSum, brSum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_mem fun j _ => ?_
  have := lad_diff hγ (add_mem (hz j) (F_le (hw j) hγs)) (hz j)
    (j := s) (by rw [add_sub_cancel_left]; exact hw j) (hu j)
  rw [add_sub_cancel_left, br_swap (u j)] at this
  convert this using 1
  simp only [Pi.add_apply]; abel

theorem GenMod.brSum_neg (h : M.GenMod (brSum f) s χ e) :
    M.GenMod (fun w => -brSum f w) s χ e := fun t ht => by
  obtain ⟨z, hz, hd⟩ := h (-t) (neg_mem ht)
  refine ⟨z, hz, ?_⟩
  simpa [sub_eq_add_neg, add_comm] using neg_mem hd

/-- **Exact filling**, modulo any depth: if `u j ∈ p^μ L` and
`∑ j, [L, u j] ⊇ p^(μ+χ) L`, then every element of `p^(γ+μ+χ) L` is congruent modulo `p^e L`
to `∑ j, (exp (ad (z j)) - 1) (u j)` for some `z j ∈ p^γ L`. -/
theorem fill_mod (hγ : 2 * M.ω ≤ γ) (hχ : χ + M.ω + 1 ≤ γ) (hu : M.Fam μ u)
    (h : ∀ s, γ ≤ s → M.GenMod (brSum u) s (μ + χ) (s + (μ + χ) + 1)) (e : ℤ) :
    M.GenMod (fillSum u) γ (μ + χ) e :=
  genMod_of_approx (fun s hs => (h s hs).brSum_neg) (fillSum_zero u)
    (fun _ _ _ hs hz hw => F_le (fillSum_diff hγ hs hu hz hw) (by omega)) e

theorem F_tsum {g : ℕ → PMat p d} (hg : ∀ n : ℕ, g n ∈ M.F (s + n)) : ∑' n, g n ∈ M.F s := by
  have hs : Summable g := Dp.summable fun i => eventually_atTop.2
    ⟨(i - s).toNat, fun n hn => (F_dp (hg n)).mono (by omega)⟩
  have hV : ∑' n, g n ∈ M.V := tsum_mem (Submodule.isClosed_of_finiteDimensional M.V)
    fun n => F_V (hg n)
  have hpart : ∑ n ∈ range M.c, g n ∈ M.F s := sum_mem fun n _ => F_le (hg n) (by omega)
  have htail : ∑' n, g (n + M.c) ∈ M.F s := by
    refine mem_F_of_dp ?_ (Dp.of_tendsto ((summable_nat_add_iff M.c).2 hs).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun _ => Dp.sum fun n _ => (F_dp (hg _)).mono (by omega)))
    have := sub_mem hV (F_V hpart)
    rwa [← hs.sum_add_tsum_nat_add M.c, add_sub_cancel_left] at this
  rw [← hs.sum_add_tsum_nat_add M.c]
  exact add_mem hpart htail

theorem F_eq_zero {x : PMat p d} (h : ∀ n : ℕ, x ∈ M.F (s + n)) : x = 0 :=
  Dp.eq_zero fun n => (F_dp (h (n - s).toNat)).mono (by omega)

/-- **Exact filling.** Let `u j ∈ p^μ L` with `∑ j, [L, u j] ⊇ p^(μ+χ) L` and
`γ ≥ max (2ω) (χ + ω + 1)`. Every element of `p^(γ+μ+χ) L` equals
`∑ j, (exp (ad (z j)) - 1) (u j)` for some `z j ∈ p^γ L`. -/
theorem exact_fill (hγ : 2 * M.ω ≤ γ) (hχ : χ + M.ω + 1 ≤ γ) (hu : M.Fam μ u)
    (h : M.Gen (brSum u) 0 (μ + χ)) : M.Gen (fillSum u) γ (μ + χ) := by
  classical
  intro t ht
  -- one correction step
  have step : ∀ (n : ℕ) (z : J → PMat p d), ∃ w : J → PMat p d, M.Fam (γ + n) w ∧
      (M.Fam γ z → t - fillSum u z ∈ M.F (γ + n + (μ + χ)) →
        t - fillSum u (z + w) ∈ M.F (γ + (n + 1 : ℕ) + (μ + χ))) := by
    intro n z
    by_cases hc : M.Fam γ z ∧ t - fillSum u z ∈ M.F (γ + n + (μ + χ))
    · obtain ⟨w, hw, hw'⟩ := ((h.brSum_shift (γ + n)).mod 0).brSum_neg _ hc.2
      obtain ⟨w, hw, hw'⟩ := h.brSum_shift (γ + n) _ (neg_mem hc.2)
      refine ⟨w, hw, fun _ _ => ?_⟩
      have := fillSum_diff hγ (by omega) hu hc.1 hw
      rw [hw'] at this
      convert F_le (neg_mem this) (j := γ + (n + 1 : ℕ) + (μ + χ)) (by omega) using 1
      abel
    · exact ⟨0, Fam.zero _, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose W hW hW' using step
  let Z : ℕ → J → PMat p d := fun n => Nat.rec 0 (fun n z => z + W n z) n
  have hZ : ∀ n, Z (n + 1) = Z n + W n (Z n) := fun _ => rfl
  have inv : ∀ n : ℕ, M.Fam γ (Z n) ∧ t - fillSum u (Z n) ∈ M.F (γ + n + (μ + χ)) := by
    intro n
    induction n with
    | zero => exact ⟨Fam.zero _, by simpa [Z] using ht⟩
    | succ n ih => exact ⟨ih.1.add ((hW n _).le (by omega)), hW' n _ ih.1 ih.2⟩
  let g : ℕ → J → PMat p d := fun n => W n (Z n)
  have hsum : ∀ n, Z n = ∑ i ∈ range n, g i := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hZ, sum_range_succ, ← ih]
  refine ⟨fun j => ∑' n, g n j, fun j => F_tsum fun n => hW n _ j, ?_⟩
  symm
  rw [← sub_eq_zero]
  refine F_eq_zero (M := M) (s := γ + μ + min χ 0) fun n => ?_
  have htail : M.Fam (γ + n) ((fun j => ∑' n, g n j) - Z n) := fun j => by
    have hs : Summable fun i => g i j := Dp.summable fun i => eventually_atTop.2
      ⟨(i - γ).toNat, fun n hn => (F_dp (hW n (Z n) j)).mono (by omega)⟩
    rw [Pi.sub_apply, hsum, Finset.sum_apply, ← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
    exact F_tsum fun i => F_le (hW _ _ j) (by omega)
  have := fillSum_diff hγ (by omega) hu (inv n).1 htail
  rw [add_sub_cancel] at this
  have h2 := add_mem (sub_mem (F_le (inv n).2 (j := γ + μ + min χ 0 + n) (by omega))
    (F_le this (by omega))) (F_le (brSum_mem hu htail) (by omega))
  convert h2 using 1
  abel

end LieLat

end

end Calculus
