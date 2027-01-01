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

public import WaveKinetic.Barriers
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Discrete profiles

Stationary discrete profiles, obtained from Brouwer's fixed point theorem in the TauCeti
library.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false

@[expose] public section

section
/-! ## Discrete self-similar profiles via Brouwer's fixed point theorem. -/

namespace WaveKinetic.Laws

open MeasureTheory Set Filter Topology _root_.WaveKinetic.Frame

noncomputable section

variable {ρ B r₀ h : ℝ} {n : ℕ}

/-- Extension by zero. -/
def ext' (x : Fin (n + 1) → ℝ) (i : ℕ) : ℝ := if hi : i < n + 1 then x ⟨i, hi⟩ else 0

theorem ext'_val (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ext' x i = x i := dite_eq_left i.2

theorem cont_ext' (i : ℕ) : Continuous fun x : Fin (n + 1) → ℝ => ext' x i := by
  unfold ext'; split_ifs <;> fun_prop

theorem cont_pr {f : (Fin (n + 1) → ℝ) → ℕ → ℝ} (hf : ∀ i, Continuous fun x => f x i)
    (g : ℕ → ℝ) : Continuous fun x => pr n g (f x) :=
  continuous_finsetSum _ fun i _ => (hf i).mul continuous_const

theorem cont_mass : Continuous fun x : Fin (n + 1) → ℝ => mass n (ext' x) :=
  continuous_finsetSum _ fun i _ => cont_ext' i

theorem cont_Tr (M : ℝ) (i : ℕ) : Continuous fun x : Fin (n + 1) → ℝ => Tr ρ M n (ext' x) i := by
  have := cont_ext' (n := n) i
  have := cont_ext' (n := n) (i + 1)
  unfold Tr; split_ifs <;> fun_prop

/-- The polytope in coordinates. -/
def poly (ρ B r₀ h : ℝ) (n : ℕ) : Set (Fin (n + 1) → ℝ) := {x | InP ρ B r₀ h n (ext' x)}

theorem poly_closed : IsClosed (poly ρ B r₀ h n) := by
  have : poly ρ B r₀ h n = (⋂ i ∈ sites n, {x | 0 ≤ ext' x i}) ∩
      ({x | mass n (ext' x) = Mb ρ h n} ∩
      ((⋂ k, ⋂ (_ : k ≤ n), {x | lb ρ h k ≤ wk h n (ext' x) k}) ∩
      (⋂ k, ⋂ (_ : k ≤ n), ⋂ (_ : r₀ ≤ pos h k), {x | wk h n (ext' x) k ≤ ub ρ B h k}))) := by
    ext x
    simp only [poly, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun H => ⟨H.1, H.2, H.3, H.4⟩, fun H => ⟨H.1, H.2.1, H.2.2.1, H.2.2.2⟩⟩
  rw [this]
  refine (isClosed_biInter fun i _ => isClosed_le continuous_const (cont_ext' i)).inter
    ((isClosed_eq cont_mass continuous_const).inter
    ((isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le continuous_const (cont_pr cont_ext' _)).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (cont_pr cont_ext' _) continuous_const)))

theorem poly_compact : IsCompact (poly ρ B r₀ h n) := by
  refine (isCompact_Icc (a := (0 : Fin (n + 1) → ℝ)) (b := fun _ => Mb ρ h n)).of_isClosed_subset
    poly_closed fun x hx => ⟨fun i => ?_, fun i => ?_⟩
  · rw [← ext'_val x i]; exact hx.nonneg i (mem_sites.mpr (Nat.lt_succ_iff.mp i.2))
  · rw [← ext'_val x i, ← hx.total]
    exact Finset.single_le_sum hx.nonneg (mem_sites.mpr (Nat.lt_succ_iff.mp i.2))

theorem poly_convex : Convex ℝ (poly ρ B r₀ h n) := by
  intro x hx y hy s t hs ht hst
  have hx : InP ρ B r₀ h n (ext' x) := hx
  have hy : InP ρ B r₀ h n (ext' y) := hy
  have e : ext' (s • x + t • y) = fun i => s * ext' x i + t * ext' y i := by
    funext i; unfold ext'; split_ifs <;> simp
  have comb : ∀ {a b c : ℝ}, c ≤ a → c ≤ b → c ≤ s * a + t * b := fun ha hb => by
    have := add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
    rwa [← add_mul, hst, one_mul] at this
  change InP ρ B r₀ h n (ext' _)
  rw [e]
  refine ⟨fun i hi => add_nonneg (mul_nonneg hs (hx.nonneg i hi)) (mul_nonneg ht (hy.nonneg i hi)),
    ?_, fun k hk => ?_, fun k hk hr => ?_⟩
  · rw [← pr_one, pr_lin, pr_one, pr_one, hx.total, hy.total, ← add_mul, hst, one_mul]
  · rw [wk, pr_lin]; exact comb (hx.lower k hk) (hy.lower k hk)
  · rw [wk, pr_lin]
    have := comb (neg_le_neg (hx.upper k hk hr)) (neg_le_neg (hy.upper k hk hr))
    unfold wk at this; linarith

/-- A stationary point on one lattice. -/
theorem Grid.exists_stat (G : Grid ρ B r₀ h n) {C₀ : ℝ} (hC : C₀ * 8 ^ 3 = B / 4)
    (hU : ∀ (g : Measure ℝ) (A Q : ℝ), IsRadon g → 0 ≤ A → 0 < Q →
      (∀ q, Q ≤ q → W g q ≤ A * q ^ (2 - ρ)) →
      ∀ r, Q ≤ r → Integrable (kr3 r) (cube g) ∧ D g r ≤ C₀ * A ^ 3 * r ^ (3 - 3 * ρ)) :
    ∃ m, InP ρ B r₀ h n m ∧ ∀ i ≤ n, vel ρ h n m i = 0 := by
  set ε := (srate ρ h n)⁻¹
  have hε : 0 < ε := inv_pos.mpr G.srate_pos
  have hεr : ε * srate ρ h n ≤ 1 := (inv_mul_cancel₀ G.srate_pos.ne').le
  have congr : ∀ {m m' : ℕ → ℝ}, (∀ i ≤ n, m i = m' i) → InP ρ B r₀ h n m → InP ρ B r₀ h n m' := by
    intro m m' e hm
    have e1 : ∀ f, pr n f m' = pr n f m := fun f =>
      Finset.sum_congr rfl fun i hi => by rw [e i (mem_sites.mp hi)]
    refine ⟨fun i hi => e i (mem_sites.mp hi) ▸ hm.nonneg i hi, ?_, fun k hk => ?_,
      fun k hk hr => ?_⟩
    · rw [← pr_one, e1, pr_one, hm.total]
    · rw [wk, e1]; exact hm.lower k hk
    · rw [wk, e1]; exact hm.upper k hk hr
  have ee : ∀ (m : ℕ → ℝ), ∀ i ≤ n, m i = ext' (fun j : Fin (n + 1) => m j) i := fun m i hi =>
    (ext'_val (fun j : Fin (n + 1) => m j) ⟨i, Nat.lt_succ_of_le hi⟩).symm
  have hc : Continuous fun (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) => stp ρ h ε n (ext' x) j :=
    continuous_pi fun j => (cont_ext' j).add ((continuous_const (y := ε)).mul
      ((cont_Tr (ρ := ρ) (Mb ρ h n) j).add (continuous_Q (h := h) (n := n) cont_ext' j)))
  obtain ⟨x, hx, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (C := poly ρ B r₀ h n) poly_compact poly_convex ⟨_, congr (ee _) G.witness⟩
    (f := fun x j => stp ρ h ε n (ext' x) j)
    hc.continuousOn
    (fun x hx => congr (ee _) (G.step_mem hε hεr (fun k _ hr => by
      have := (hU _ 8 r₀ (lat_radon G.h_pos n _) (by norm_num) G.r_pos
        (fun q hq => G.growth hx hq) _ hr).2
      rw [hC] at this
      exact (QL_le G.h_pos hx.nonneg _).trans this) hx))
  refine ⟨ext' x, hx, fun i hi => ?_⟩
  have h1 : ext' x i + ε * vel ρ h n (ext' x) i = ext' x i := by
    have := congrFun hfix ⟨i, Nat.lt_succ_of_le hi⟩
    rw [← ext'_val x] at this
    exact this
  exact (mul_eq_zero.mp (by linarith : ε * vel ρ h n (ext' x) i = 0)).resolve_left hε.ne'

theorem fixedC (hU : UpperC) : FixedC := by
  intro ρ hρ
  obtain ⟨C₀, hC₀, hU⟩ := hU ρ hρ
  set B := 4 * (C₀ * 8 ^ 3) with hBdef
  have hB : 0 < B := by positivity
  have hβ := beta_pos hρ
  set r₀ := max 1 (B ^ beta ρ) with hr₀def
  have hr1 : 1 ≤ r₀ := le_max_left _ _
  have hr0 : 0 < r₀ := by linarith
  have hbig : B ≤ r₀ ^ (2 * ρ - 1) := by
    rw [← rpow_beta hρ hB.le]
    exact Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith [hρ.1])
  set h₀ := B * r₀ ^ (2 - 2 * ρ) / (16 * beta ρ) with hh₀def
  have hh₀ : 0 < h₀ := by positivity
  have hsm : 16 * beta ρ * h₀ ≤ B * r₀ ^ (2 - 2 * ρ) := by
    rw [hh₀def, mul_div_cancel₀ _ (by positivity)]
  set n₀ := ⌈r₀ / h₀⌉₊ + 1
  have hn₀ : r₀ ≤ n₀ * h₀ := by
    rw [← div_le_iff₀ hh₀]
    exact (Nat.le_ceil _).trans (by simp [n₀])
  have hn0 : (0 : ℝ) < n₀ := by positivity
  let hs : ℕ → ℝ := fun j => h₀ / (j + 1)
  let ns : ℕ → ℕ := fun j => n₀ * (j + 1) ^ 2
  have hlen : ∀ j, pos (hs j) (ns j) = n₀ * h₀ * (j + 1) := fun j => by
    simp only [hs, ns, pos]; push_cast; field_simp
  have G : ∀ j, Grid ρ B r₀ (hs j) (ns j) := fun j => by
    have hj : (1 : ℝ) ≤ j + 1 := by simp
    refine ⟨hρ, hB, hr0, hbig, by positivity, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (div_le_self hh₀.le hj) (by positivity)).trans hsm
    · rw [hlen]; nlinarith
  choose ms hms using fun j => (G j).exists_stat (C₀ := C₀) (by rw [hBdef]; ring) hU
  refine ⟨B, r₀, _, hs, ns, ms, hB, hr0, fun j => (G j).sol hr1 (hms j).1 (hms j).2, ?_, ?_⟩
  · simpa [hs, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul h₀
  · simp only [hlen]
    exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)

end

end WaveKinetic.Laws
end

end
