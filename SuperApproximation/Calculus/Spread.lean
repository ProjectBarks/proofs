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

public import SuperApproximation.Calculus.Deepen
public import SuperApproximation.Calculus.Summer

/-!
# Spreading one element into a window
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Shared LieLat

noncomputable section

section Chain
variable {p d : ℕ} [hp : Fact p.Prime]

/-- `[f (l-1), [f (l-2), … [f 0, x]]]`. -/
def chain (f : ℕ → PMat p d) (x : PMat p d) : ℕ → PMat p d
  | 0 => x
  | l + 1 => br (f l) (chain f x l)

/-- Extend a finite family by zero. -/
def ext0 {R : ℕ} (f : Fin R → PMat p d) (l : ℕ) : PMat p d := if h : l < R then f ⟨l, h⟩ else 0

theorem chain_sc (f : ℕ → PMat p d) (i : ℤ) (x : PMat p d) (l : ℕ) :
    chain f (sc i x) l = sc i (chain f x l) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [chain, chain, ih, br_sc_right]

namespace LieLat
variable {M : LieLat p d} {J : Type*} [Fintype J] {R : ℕ} {χ v γ μ ε : ℤ} {D : ℤ}
  {x u c f g : PMat p d}

variable (M) in
/-- The spanning hypothesis for spreading: for every `x` of valuation `0` in `L`,
`∑ j, [Z_j x, L] ⊇ p^χ L`, where `Z_j = ad (f j (R-1)) ⋯ ad (f j 0)`. -/
def Spreads (f : J → Fin R → PMat p d) (χ : ℤ) : Prop :=
  ∀ x ∈ M.F 0, x ∉ M.F 1 → M.Gen (brSum fun j => chain (ext0 (f j)) x R) 0 χ

theorem Spreads.at {f : J → Fin R → PMat p d} (h : M.Spreads f χ) (hx : x ∈ M.F v)
    (hx' : x ∉ M.F (v + 1)) : M.Gen (brSum fun j => chain (ext0 (f j)) x R) 0 (χ + v) := by
  have := (h (sc (-v) x) (sc_mem' hx (by omega)) fun h1 =>
    hx' (by have := sc_mem h1 v; rwa [sc_sc_neg] at this)).brSum_scale v
  simpa only [← chain_sc, sc_sc_neg] using this

theorem chain_mem {f : ℕ → PMat p d} (hf : ∀ l, f l ∈ M.F 0) (hx : x ∈ M.F v) (l : ℕ) :
    chain f x l ∈ M.F v := by
  induction l with
  | zero => exact hx
  | succ l ih => exact F_br' (hf l) ih (by omega)

/-- One step of the realization of a chain. -/
theorem chain_step {m : ℤ} (hγ : 2 * M.ω ≤ γ) (hμ : 0 ≤ μ) (hε : 0 ≤ ε ∧ ε ≤ γ - M.ω)
    (hm : γ + μ + ε ≤ m) (hf : f ∈ M.F 0) (hc : c ∈ M.F γ) (hcf : sc γ f - c ∈ M.F m)
    (hu : u ∈ M.F μ) (hug : u - g ∈ M.F (μ + ε))
    (hx : x - D • (lad c u - u) ∈ M.F m) :
    x ∈ M.F (γ + μ) ∧ x - D • br (sc γ f) g ∈ M.F (γ + μ + ε) := by
  have hω := M.ω_ge
  have hfγ : sc γ f ∈ M.F γ := sc_mem' hf (by omega)
  have h1 : lad c u - u - br (sc γ f) g ∈ M.F (γ + μ + ε) := by
    have a1 := F_le (lad_rem hγ hc hu) (j := γ + μ + ε) (by omega)
    have a2 := F_br' hcf hu (k := γ + μ + ε) (by omega)
    have a3 := F_br' hfγ hug (k := γ + μ + ε) (by omega)
    rw [br_sub_left] at a2
    rw [br_sub_right] at a3
    exact F_trans (F_trans a1 (F_symm a2)) a3
  refine ⟨F_of_sub (F_le hx (by omega)) (zsmul_mem (lad_sub_mem' hγ hc hu) _), ?_⟩
  have h2 := zsmul_mem h1 D
  rw [smul_sub] at h2
  exact F_trans (F_le hx hm) h2

/-- The local part of spreading: the realized family fills. -/
theorem Spreads.fill {f : J → Fin R → PMat p d} {u : J → PMat p d} {κ : ℕ} {m : ℤ}
    (h : M.Spreads f χ) (hD : DvdPow p D κ) (hγ : 2 * M.ω ≤ γ)
    (hχ : χ + (κ * R + κ : ℕ) + M.ω + 1 ≤ γ) (hx : x ∈ M.F v) (hx' : x ∉ M.F (v + 1))
    (hu : M.Fam (v + R * γ) u)
    (hug : M.Fam (v + R * γ + (γ - M.ω))
      (u - fun j => D ^ R • sc (R * γ) (chain (ext0 (f j)) x R))) :
    M.GenMod (fun z => D • fillSum u z) γ (v + R * γ + (χ + (κ * R : ℕ)) + κ) m := by
  have hω := M.ω_ge
  have h1 := ((h.at hx hx').brSum_scale (R * γ)).brSum_zsmul (hD.pow R)
  rw [show χ + v + R * γ + (κ * R : ℕ) = v + R * γ + (χ + (κ * R : ℕ)) by ring] at h1
  push_cast at hχ
  refine GenMod.zsmul (fill_mod hγ (by push_cast; omega) hu (fun s _ => ?_) m) hD
  exact (h1.brSum_shift s).brSum_perturb (hug.le (by push_cast; omega)) _

end LieLat
end Chain

namespace Sys.Summer
variable {G ι : Type*} [Group G] {S : Sys G ι} {N J R : ℕ} (W : S.Summer N)

/-- `u₀ = y`, `u_(l+1) = 𝔖(c_l ∘ u_l)`. -/
def real (c : ℕ → G) (y : G) : ℕ → G
  | 0 => y
  | l + 1 => W.diff (fun _ : Fin 1 => c l) fun _ => real c y l

theorem real_mem {H : Subgroup G} {c : ℕ → G} {y : G} (hy : y ∈ H)
    (hc : ∀ l, ∀ g ∈ H, c l * g * (c l)⁻¹ ∈ H) (l : ℕ) : W.real c y l ∈ H := by
  induction l with
  | zero => exact hy
  | succ l ih => exact W.diff_mem (fun _ => hc l _ ih) fun _ => ih

theorem real_mem_ball {A : Set G} {B : ℕ} {c : ℕ → G} {y : G} (hy : y ∈ ball A B)
    (hc : ∀ l, c l ∈ ball A B) (l : ℕ) : W.real c y l ∈ ball A ((3 * W.len + 1) ^ l * B) := by
  induction l with
  | zero => simpa [real] using hy
  | succ l ih =>
    have h1 : B ≤ (3 * W.len + 1) ^ l * B := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    refine ball_le (W.diff_mem_ball (fun _ => ball_le (hc l) h1) fun _ => ih) ?_
    rw [pow_succ]
    nlinarith

/-- Conjugates of elements trivial on `Q` are trivial on `Q`. -/
theorem conj_mem_deep {Q : Set ι} {c g : G} (hc : c ∈ S.H) (hg : g ∈ S.deep Q S.m) :
    c * g * c⁻¹ ∈ S.deep Q S.m :=
  ⟨conj_mem hc hg.1, fun i hi => by
    rw [lg_conj hc hg.1]; exact F_lad (S.lg_mem i c hc) (S.base i) (hg.2 i hi)⟩

theorem diff_mem_triv {Q : Set ι} {n : ℕ} {c y : Fin n → G} (hc : ∀ j, c j ∈ S.H)
    (hy : ∀ j, y j ∈ S.deep Q S.m) : W.diff c y ∈ S.deep Q S.m :=
  W.diff_mem (fun j => conj_mem_deep (hc j) (hy j)) hy

/-- The realization of a chain at one component. -/
theorem lg_real (hN : 1 + 1 ≤ N) {i : ι} {c : ℕ → G} {y : G} {f : ℕ → PMat (S.p i) S.d}
    {v γ : ℤ} (hc : ∀ l, c l ∈ S.H) (hy : y ∈ S.H) (hγ : S.a i ≤ γ) (hv : S.a i ≤ v)
    (hx : S.lg i y ∈ (S.lat i).F v) (l : ℕ) (hm : v + l * γ + (γ - (S.lat i).ω) ≤ S.m i)
    (hf : ∀ k < l, f k ∈ (S.lat i).F 0) (hcγ : ∀ k < l, S.lg i (c k) ∈ (S.lat i).F γ)
    (hcf : ∀ k < l, sc γ (f k) - S.lg i (c k) ∈ (S.lat i).F (S.m i)) :
    S.lg i (W.real c y l) ∈ (S.lat i).F (v + l * γ) ∧
      S.lg i (W.real c y l) - W.D ^ l • sc (l * γ) (chain f (S.lg i y) l) ∈
        (S.lat i).F (v + l * γ + (γ - (S.lat i).ω)) := by
  have hb := base_of_le hγ
  have h2 := two_le hb
  have h3 := two_le (base_of_le hv)
  induction l with
  | zero => simpa [real, chain] using hx
  | succ l ih =>
    push_cast at hm ⊢
    obtain ⟨ih1, ih2⟩ := ih (by linarith) (fun k hk => hf k (by omega))
      (fun k hk => hcγ k (by omega)) fun k hk => hcf k (by omega)
    have hl : (0 : ℤ) ≤ l * γ := mul_nonneg (by omega) (by omega)
    have hd := W.lg_diff (i := i) hN (c := fun _ : Fin 1 => c l)
      (y := fun _ => W.real c y l) (fun _ => hc l)
      fun _ => W.real_mem hy (fun k _ hg => conj_mem (hc k) hg) l
    simp only [adSum, univ_unique, sum_singleton] at hd
    have := chain_step hb (by omega) ⟨by have := (S.lat i).ω_ge; omega, le_rfl⟩ (by linarith) (hf l (by omega)) (hcγ l (by omega))
      (hcf l (by omega)) ih1 ih2 hd
    rw [show v + (l + 1) * γ = γ + (v + l * γ) by ring,
      show ((l : ℤ) + 1) * γ = γ + l * γ by ring, chain, ← sc_sc, ← br_sc_right, ← br_sc_left,
      ← br_zsmul_right, pow_succ', mul_smul, br_zsmul_right]
    exact this


/-- **Spreading.** Let `B` fill `[γ, m)` on `U`, and let `y ∈ H` be trivial on `Q`
(that is, of depth `m` there) with valuation `< ρ` on `U`. Suppose the chains `f i` of length
`R` spread every element, with loss `χ`. Then elements trivial on `Q`, of length at most
`(3 len + 1)^(R+1) L` in `A`, fill `[ρ + (R+2) γ, m)` on `U`. -/
theorem spread {A B : Set G} {L : ℕ} {Q U : Set ι} {γ ρ χ : ι → ℤ} {y : G}
    (f : ∀ i, Fin J → Fin R → PMat (S.p i) S.d) (hN : 1 + 1 ≤ N) (hN' : J + J ≤ N)
    (hB : S.Fills B U γ S.m) (hBA : B ⊆ ball A L) (hyA : y ∈ ball A L)
    (hy : y ∈ S.deep Q S.m) (hρ : ∀ i ∈ U, S.lg i y ∉ (S.lat i).F (ρ i))
    (hγ : ∀ i ∈ U, S.a i ≤ γ i)
    (hχ : ∀ i ∈ U, χ i + (W.κ i * R + W.κ i : ℕ) + (S.lat i).ω + 1 ≤ γ i)
    (hm : ∀ i ∈ U, ρ i + (R + 2) * γ i ≤ S.m i)
    (hf : ∀ i ∈ U, ∀ j l, f i j l ∈ (S.lat i).F 0)
    (hsp : ∀ i ∈ U, (S.lat i).Spreads (f i) (χ i)) :
    S.Fills (ball A ((3 * W.len + 1) ^ (R + 1) * L) ∩ S.deep Q S.m) U
      (fun i => ρ i + (R + 2) * γ i) S.m := by
  classical
  have hyH : y ∈ S.H := hy.1
  -- valuations
  have hval : ∀ i, ∃ v : ℤ, i ∈ U →
      S.a i ≤ v ∧ v < ρ i ∧ S.lg i y ∈ (S.lat i).F v ∧ S.lg i y ∉ (S.lat i).F (v + 1) := by
    intro i
    by_cases hi : i ∈ U
    · have hlt : S.a i < ρ i := not_le.1 fun h => hρ i hi (F_le (S.lg_mem i y hyH) h)
      obtain ⟨v, h1, h2, h3, h4⟩ := exists_val (S.lg_mem i y hyH) (ρ i - S.a i).toNat
      have hv : v < ρ i := not_le.1 fun h => hρ i hi (F_le h3 h)
      exact ⟨v, fun _ => ⟨h1, hv, h3, h4 (by omega)⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose v hv using hval
  -- the conjugating elements
  have hch : ∀ (j : Fin J) (l : Fin R), ∃ c ∈ B, c ∈ S.H ∧ ∀ i ∈ U,
      S.lg i c ∈ (S.lat i).F (γ i) ∧ sc (γ i) (f i j l) - S.lg i c ∈ (S.lat i).F (S.m i) :=
    fun j l => hB (fun i => sc (γ i) (f i j l)) fun i hi => sc_mem' (hf i hi j l) (by omega)
  choose c hcB hcH hc using hch
  let c' : Fin J → ℕ → G := fun j l => if h : l < R then c j ⟨l, h⟩ else 1
  have hc' : ∀ j (l : Fin R), c' j l = c j l := fun j l => dite_eq_left l.2
  have hc'H : ∀ j l, c' j l ∈ S.H := fun j l => by
    simp only [c']; split_ifs
    exacts [hcH _ _, one_mem _]
  have hc'A : ∀ j l, c' j l ∈ ball A L := fun j l => by
    simp only [c']; split_ifs
    exacts [hBA (hcB _ _), ball_one]
  let u : Fin J → G := fun j => W.real (c' j) y R
  have hu : ∀ j, u j ∈ S.deep Q S.m := fun j =>
    W.real_mem hy (fun l _ hg => conj_mem_deep (hc'H j l) hg) R
  have harith : ∀ i ∈ U, v i + R * γ i + (γ i - (S.lat i).ω) ≤ S.m i ∧
      γ i + (v i + R * γ i + (χ i + (W.κ i * R : ℕ)) + W.κ i) ≤ ρ i + (R + 2) * γ i := by
    intro i hi
    have := hv i hi; have := hχ i hi; have := hm i hi; have := (S.lat i).ω_ge
    have := two_le (base_of_le (hγ i hi))
    push_cast at *
    constructor <;> linarith
  have hreal : ∀ i ∈ U, ∀ j, S.lg i (u j) ∈ (S.lat i).F (v i + R * γ i) ∧
      S.lg i (u j) - W.D ^ R • sc (R * γ i) (chain (ext0 (f i j)) (S.lg i y) R) ∈
        (S.lat i).F (v i + R * γ i + (γ i - (S.lat i).ω)) := fun i hi j => by
    refine W.lg_real hN (hc'H j) hyH (hγ i hi) (hv i hi).1 (hv i hi).2.2.1 R (harith i hi).1
      (fun k hk => ?_) (fun k hk => ?_) fun k hk => ?_
    · rw [ext0, dite_eq_left hk]; exact hf i hi j _
    · rw [hc' j ⟨k, hk⟩]; exact (hc j _ i hi).1
    · rw [hc' j ⟨k, hk⟩, ext0, dite_eq_left hk]; exact (hc j _ i hi).2
  intro t ht
  obtain ⟨z, hz⟩ := choose_on (C := U) (n := J)
    (P := fun i z => (S.lat i).Fam (γ i) z ∧
      t i - W.D • fillSum (fun j => S.lg i (u j)) z ∈ (S.lat i).F (S.m i))
    fun i hi => (hsp i hi).fill (W.dvd i) (base_of_le (hγ i hi)) (hχ i hi) (hv i hi).2.2.1
      (hv i hi).2.2.2 (fun j => (hreal i hi j).1) (fun j => (hreal i hi j).2) (t i)
      (F_le (ht i hi) (harith i hi).2)
  obtain ⟨w, hwB, hwH, hw⟩ := hB.choose z fun j i hi => (hz i hi).1 j
  have hmem := W.diff_mem_triv hwH hu
  refine ⟨_, ⟨?_, hmem⟩, hmem.1, fun i hi => ?_⟩
  · have h1 : L ≤ (3 * W.len + 1) ^ R * L := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    refine ball_le (W.diff_mem_ball (fun j => ball_le (hBA (hwB j)) h1)
      fun j => W.real_mem_ball hyA (hc'A j) R) ?_
    rw [pow_succ]
    nlinarith
  · have hb := base_of_le (hγ i hi)
    have h1 := W.lg_diff (i := i) hN' hwH fun j => (hu j).1
    have h2 : W.D • (fillSum (fun j => S.lg i (u j)) (fun j => z j i) -
        adSum (fun j => S.lg i (w j)) fun j => S.lg i (u j)) ∈ (S.lat i).F (S.m i) := by
      refine zsmul_mem ?_ _
      rw [fillSum, adSum, ← sum_sub_distrib]
      refine sum_mem fun j _ => ?_
      have h3 := lad_diff hb ((hz i hi).1 j) (hw j i hi).1 (hw j i hi).2 (hreal i hi j).1
      have h4 := (hv i hi).1
      have h5 := two_le (S.base i)
      have h6 := (S.lat i).ω_ge
      have h7 : (0 : ℤ) ≤ R * γ i := mul_nonneg (by omega) (by have := two_le hb; omega)
      convert F_of_sub (F_le h3 (j := S.m i) (by omega))
        (F_br' (hw j i hi).2 (hreal i hi j).1 (by omega)) using 1
      abel
    rw [smul_sub] at h2
    have hd := F_trans (F_trans (hz i hi).2 h2) (F_symm h1)
    exact ⟨by simpa using sub_mem (ht i hi) (F_le hd (hm i hi)), hd⟩

end Sys.Summer

/-- Gluing two windows: if `Y` fills `[ζ, m)` on `Q`
with elements of depth `η` on `U`, and `Y'` fills `[η, m)` on `U` with elements trivial on
`Q`, then `Y Y'` fills `[ζ, m)` on `Q` and `[η, m)` on `U`. -/
theorem Sys.Fills.glue {G ι : Type*} [Group G] {S : Sys G ι} {Y Y' : Set G} {Q U : Set ι}
    [DecidablePred (· ∈ Q)] {ζ η : ι → ℤ} (h : S.Fills Y Q ζ S.m) (h' : S.Fills Y' U η S.m)
    (hQU : Disjoint Q U) (hY : Y ⊆ S.deep U η) (hY' : Y' ⊆ S.deep Q S.m)
    (hζ : ∀ i ∈ Q, S.a i ≤ ζ i ∧ ζ i ≤ S.m i) (hη : ∀ i ∈ U, S.a i ≤ η i ∧ η i ≤ S.m i) :
    S.Fills {z | ∃ y ∈ Y, ∃ y' ∈ Y', z = y * y'} (Q ∪ U)
      (fun i => if i ∈ Q then ζ i else η i) S.m := fun t ht => by
  obtain ⟨y, hy, hyH, hy'⟩ := h t fun i hi => by simpa [hi] using ht i (Or.inl hi)
  have hU : ∀ i ∈ U, i ∉ Q := fun i hi hq => Set.disjoint_left.1 hQU hq hi
  have htU : ∀ i ∈ U, t i ∈ (S.lat i).F (η i) := fun i hi => by
    simpa [hU i hi] using ht i (Or.inr hi)
  have hyU := ((Sys.mem_deep fun i hi => (hη i hi).1).1 (hY hy)).2
  have hr : ∀ i ∈ U, lmul (-S.lg i y) (t i) ∈ (S.lat i).F (η i) := fun i hi =>
    F_lmul (Sys.base_of_le (hη i hi).1) (neg_mem (hyU i hi)) (htU i hi)
  obtain ⟨w, hw, hwH, hw'⟩ := h' (fun i => lmul (-S.lg i y) (t i)) hr
  refine ⟨y * w, ⟨y, hy, w, hw, rfl⟩, mul_mem hyH hwH, fun i hi => ?_⟩
  by_cases hq : i ∈ Q
  · simp only [hq, ite_true]
    obtain ⟨ha, hle⟩ := hζ i hq
    have hwm : S.lg i w ∈ (S.lat i).F (S.m i) := F_le ((hY' hw).2 i hq) (le_max_left _ _)
    have hb := Sys.base_of_le ha
    have := lmul_congr_right hb hle (hy' i hq).1 (zero_mem _) (F_le hwm hle)
      (by rwa [sub_zero])
    rw [lmul_zero (F_dp2 hb (hy' i hq).1), ← S.lg_mul i y hyH w hwH] at this
    exact ⟨F_of_sub (F_le this hle) (hy' i hq).1, F_trans (hy' i hq).2 (F_symm this)⟩
  · simp only [hq, ite_false]
    have hu : i ∈ U := hi.resolve_left hq
    obtain ⟨ha, hle⟩ := hη i hu
    have hb := Sys.base_of_le ha
    rw [S.lg_mul i y hyH w hwH]
    refine ⟨F_lmul hb (hyU i hu) (hw' i hu).1, ?_⟩
    have := lmul_congr_right hb hle (hyU i hu) (hw' i hu).1 (hr i hu) (hw' i hu).2
    rwa [lmul_neg_cancel (F_dp2 hb (hyU i hu)) (F_dp2 hb (htU i hu))] at this

end

end Calculus
