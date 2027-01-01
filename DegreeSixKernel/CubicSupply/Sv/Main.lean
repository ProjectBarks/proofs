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
public import DegreeSixKernel.CubicSupply.Sv.Sift
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The sifted family -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sv

open Finset Real Filter CubicSupply.Box CubicSupply.Pr

/-- The absolute threshold: every prime below `K₀` must divide the modulus. -/
def K₀ : ℕ := 16385

/-- `t` is deficient at no prime `p < P` outside the modulus. -/
def Cls.Clean (F : Cls) (P : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  ∀ p, p.Prime → ¬ p ∣ F.M → p < P → ¬ Def p t.1 t.2.1 t.2.2

/-- Size facts for the grid at scale `k`. -/
theorem grid_sizes (F : Cls) {k u L₀ : ℕ} (hk : 20 ≤ k) (hMk : F.M ≤ k) (hLk : L₀ ≤ k)
    (h1 : k ^ 16 ≤ u) (h2 : u ≤ 2 * k ^ 16) :
    K₀ ≤ k ^ 4 ∧ k ^ 4 ≤ (grid F u).I ∧ L₀ ≤ (grid F u).hi' - (grid F u).lo' ∧
    ((k ^ 4) ^ 2 * F.qh) ^ 2 ≤ (grid F u).hi' - (grid F u).lo' ∧
    2 ≤ (grid F u).hi' - (grid F u).lo' ∧
    (grid F u).hi' ≤ ((grid F u).hi' - (grid F u).lo') ^ 2 ∧
    (grid F u).I ≤ 2 * k ^ 16 ∧ (grid F u).hi - (grid F u).lo ≤ 400 * k ^ 32 ∧
    (grid F u).hi' - (grid F u).lo' ≤ 400 * k ^ 32 := by
  have hM : 0 < F.M := F.pos
  have hh := F.Dh_pos
  have hq := F.qh_pos
  have hDh : F.Dh ≤ k := ((Nat.le_mul_of_pos_right _ hq).trans F.eq.le).trans hMk
  have hqh : F.qh ≤ k := ((Nat.le_mul_of_pos_left _ hh).trans F.eq.le).trans hMk
  have hk1 : 1 ≤ k := by omega
  have pw : ∀ i j, i ≤ j → k ^ i ≤ k ^ j := fun i j h => Nat.pow_le_pow_right hk1 h
  have h32 : k ^ 32 ≤ u ^ 2 := by
    calc k ^ 32 = (k ^ 16) ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left h1 2
  have h32' : u ^ 2 ≤ 4 * k ^ 32 := by
    calc u ^ 2 ≤ (2 * k ^ 16) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = _ := by ring
  have hL : k ^ 30 ≤ 9900 * u ^ 2 / F.Dh / 100 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), Nat.le_div_iff_mul_le hh]
    calc k ^ 30 * 100 * F.Dh ≤ k ^ 30 * 100 * k := by gcongr
      _ ≤ k ^ 30 * 9900 * k ^ 2 := by
          gcongr
          · norm_num
          · exact Nat.le_self_pow two_ne_zero _
      _ = 9900 * k ^ 32 := by ring
      _ ≤ _ := by gcongr
  have hup : ∀ c d, c ≤ 10000 * u ^ 2 → c / d / 100 ≤ 400 * k ^ 32 := fun c d hc => by
    have := Nat.div_le_self c d
    omega
  simp only [grid, Nat.add_sub_cancel_left]
  have h30 : 400 ≤ k ^ 30 := le_trans (by norm_num : 400 ≤ 20 ^ 2) ((Nat.pow_le_pow_left hk 2).trans (pw 2 30 (by norm_num)))
  refine ⟨?_, ?_, ?_, ?_, by omega, ?_, (Nat.div_le_self _ _).trans h2, hup _ _ le_rfl,
    hup _ _ (by omega)⟩
  · exact (by norm_num [K₀] : K₀ ≤ 20 ^ 4).trans (Nat.pow_le_pow_left hk 4)
  · rw [Nat.le_div_iff_mul_le hM]
    calc k ^ 4 * F.M ≤ k ^ 4 * k := by gcongr
      _ = k ^ 5 := by ring
      _ ≤ _ := (pw 5 16 (by norm_num)).trans h1
  · exact hLk.trans ((Nat.le_self_pow (by norm_num) k).trans hL)
  · calc ((k ^ 4) ^ 2 * F.qh) ^ 2 ≤ ((k ^ 4) ^ 2 * k) ^ 2 := by gcongr
      _ = k ^ 18 := by ring
      _ ≤ _ := (pw 18 30 (by norm_num)).trans hL
  · generalize 9900 * u ^ 2 / F.Dh = x at *
    rw [pow_two]
    calc x + x / 100 ≤ 400 * (x / 100) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Sifting the grid at one scale. -/
theorem sift_at (F : Cls) (hK : ∀ p, p.Prime → p < K₀ → p ∣ F.M) {k u L₀ : ℕ} {H : ℝ}
    (hup : Upper L₀) (hk : 20 ≤ k) (hMk : F.M ≤ k) (hLk : L₀ ≤ k)
    (h1 : k ^ 16 ≤ u) (h2 : u ≤ 2 * k ^ 16) (hH1 : 100 * (u : ℝ) ≤ H) (hH2 : H ≤ 100 * u + 100)
    (hbig : 4 * 10 ^ 7 * log H ^ 2 ≤ F.cst * k)
    (hg : F.cst * (u : ℝ) ^ 5 / log H ^ 2 ≤ #((grid F u).set F))
    (hc : (((grid F u).hi' : ℝ) - (grid F u).lo') / (2 * F.qh.totient * log (grid F u).hi') ≤
      #((grid F u).Ms F))
    (U : ℤ × ℤ × ℤ → Prop)
    (hU : ∀ T : Finset (ℤ × ℤ × ℤ), (∀ t ∈ T, F.Good H t ∧ U t) → #T ≤ k ^ 79) :
    ∃ S : Finset (ℤ × ℤ × ℤ), F.cst * (k : ℝ) ^ 80 / log H ^ 2 / 2 ≤ #S ∧
      ∀ t ∈ S, F.Good H t ∧ F.Clean (k ^ 30) t ∧ ¬ U t := by
  classical
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := grid_sizes F hk hMk hLk h1 h2
  have hku : k ≤ u := (Nat.le_self_pow (by norm_num) k).trans h1
  have hu200 : 200 ≤ u := le_trans (by norm_num : 200 ≤ 20 ^ 2)
    ((Nat.pow_le_pow_left hk 2).trans ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans h1))
  set G := grid F u with hG
  let f : ℕ × ℕ × ℕ → ℤ × ℤ × ℤ := fun t => F.coef (G.pt F t)
  have hf : Function.Injective f := F.coef_inj.comp Grid.pt_inj
  have hgood : ∀ t ∈ G.set F, F.Good H (f t) := fun t ht =>
    ⟨_, Grid.mem_pt (grid_mod F u) ht, rfl, grid_inBox F hu200 (hMk.trans hku) hH1 hH2 ht⟩
  let A := (G.set F).filter (G.Bad F K₀ (k ^ 4))
  let B := (G.set F).filter (G.Bad F (k ^ 4) (k ^ 30))
  let C := (G.set F).filter fun t => U (f t)
  let S := (G.set F).filter fun t => F.Clean (k ^ 30) (f t) ∧ ¬ U (f t)
  have hcov : G.set F ⊆ S ∪ A ∪ B ∪ C := fun t ht => by
    simp only [S, A, B, C, mem_union, mem_filter, ht, true_and]
    by_cases hu : U (f t)
    · exact Or.inr hu
    by_cases hcl : F.Clean (k ^ 30) (f t)
    · exact Or.inl (Or.inl (Or.inl ⟨hcl, hu⟩))
    unfold Cls.Clean at hcl
    push Not at hcl
    obtain ⟨p, hp, hout, hlt, r, hr⟩ := hcl
    have hpK : K₀ ≤ p := not_lt.1 fun h => hout (hK p hp h)
    rcases lt_or_ge p (k ^ 4) with h | h
    · exact Or.inl (Or.inl (Or.inr ⟨p, hp, hout, hpK, h, r, hr⟩))
    · exact Or.inl (Or.inr ⟨p, hp, hout, h, hlt, r, hr⟩)
  have hcard : #(G.set F) ≤ #S + #A + #B + #C :=
    (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hle : G.lo' ≤ G.hi' := by omega
  have hLc : (G.hi' : ℝ) - G.lo' = ((G.hi' - G.lo' : ℕ) : ℝ) := (Nat.cast_sub hle).symm
  have hl : 0 < log ((G.hi' : ℝ) - G.lo') := by
    rw [hLc]; exact log_pos (by exact_mod_cast s5)
  have hl' : 0 < log G.hi' := log_pos (by exact_mod_cast (by omega : 1 < G.hi'))
  have hll : log G.hi' ≤ 2 * log ((G.hi' : ℝ) - G.lo') := by
    rw [hLc, show 2 * log ((G.hi' - G.lo' : ℕ) : ℝ) = log (((G.hi' - G.lo' : ℕ) : ℝ) ^ 2) by
      rw [log_pow]; norm_num]
    exact log_le_log (by exact_mod_cast (by omega : 0 < G.hi')) (by exact_mod_cast s6)
  have hA := Grid.card_small hup (by norm_num [K₀]) s1 s2 s3 s4 hl hl' hll hc A
    (filter_subset _ _) fun t ht => (mem_filter.1 ht).2
  have hB := Grid.card_mid (K' := k ^ 30) (le_trans (by norm_num [K₀]) s1) B
    (filter_subset _ _) fun t ht => (mem_filter.1 ht).2
  have hC : #C ≤ k ^ 79 := by
    rw [← card_image_of_injective C hf]
    refine hU _ fun t ht => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    exact ⟨hgood s (mem_filter.1 hs).1, (mem_filter.1 hs).2⟩
  have hk' : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hku' : (k : ℝ) ^ 16 ≤ u := by exact_mod_cast h1
  have hlH : 0 < log H := log_pos (by
    have : (200 : ℝ) ≤ u := by exact_mod_cast hu200
    linarith)
  have hc0 := F.cst_pos
  refine ⟨S.image f, ?_, fun t ht => ?_⟩
  · rw [card_image_of_injective _ hf]
    refine final_num (g := #(G.set F)) (s := #A) (m := #B) (t := #C) hc0 (by linarith) hlH hbig
      (le_trans ?_ hg) ?_ ?_ (by exact_mod_cast hC) (by exact_mod_cast hcard)
    · gcongr
      calc (k : ℝ) ^ 80 = ((k : ℝ) ^ 16) ^ 5 := by ring
        _ ≤ _ := by gcongr
    · simpa [K₀] using hA
    · push_cast at hB
      exact hB.trans (mid_num (by linarith) (by positivity) (by exact_mod_cast s7)
        (by positivity) (by exact_mod_cast s8) (by positivity) (by exact_mod_cast s9))
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    exact ⟨hgood s (mem_filter.1 hs).1, (mem_filter.1 hs).2⟩

theorem eventually_log_sq (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, 4 * 10 ^ 7 * (18 * log k) ^ 2 ≤ c * k := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 one_pos).comp_tendsto tendsto_natCast_atTop_atTop
  have hpos : (0 : ℝ) < c / (4 * 10 ^ 7 * 324) := by positivity
  filter_upwards [h.bound hpos, eventually_ge_atTop 1] with k hk hk1
  simp only [Function.comp, rpow_one, rpow_two, Real.norm_eq_abs] at hk
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hk
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hk
  linarith

/-- **The sifted family.** For large `H` there is a scale `k` with `k¹⁶ ≤ H ≤ 400 k¹⁶` such
that, after removing any set `U` of at most `k⁷⁹` members, at least `c H⁵ / log² H` members
remain that are deficient at no prime `p < k³⁰` outside the modulus. -/
theorem sift (F : Cls) (hK : ∀ p, p.Prime → p < K₀ → p ∣ F.M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop, ∃ k : ℕ, 20 ≤ k ∧ (k : ℝ) ^ 16 ≤ H ∧ H ≤ 400 * k ^ 16 ∧
      ∀ U : ℤ × ℤ × ℤ → Prop,
        (∀ T : Finset (ℤ × ℤ × ℤ), (∀ t ∈ T, F.Good H t ∧ U t) → #T ≤ k ^ 79) →
        ∃ S : Finset (ℤ × ℤ × ℤ), c * H ^ 5 / log H ^ 2 ≤ #S ∧
          ∀ t ∈ S, F.Good H t ∧ F.Clean (k ^ 30) t ∧ ¬ U t := by
  have hc0 := F.cst_pos
  obtain ⟨L₀, hup⟩ := upper
  obtain ⟨u₀, hlow⟩ := grid_lower F
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (eventually_log_sq _ hc0)
  set n₀ := k₀ + L₀ + u₀ + F.M
  refine ⟨F.cst / (2 * 400 ^ 5), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (100 * ((n₀ + 32 : ℕ) : ℝ) ^ 16)] with H hH
  obtain ⟨k, hk, h1, h2⟩ := exists_scale (n₀ := n₀) (X := H / 100) (by linarith)
  have hk32 : (32 : ℝ) ≤ k := by exact_mod_cast (by omega : 32 ≤ k)
  have hku : k ^ 16 ≤ ⌊H / 100⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have hku' : ⌊H / 100⌋₊ ≤ 2 * k ^ 16 := Nat.floor_le_of_le (by exact_mod_cast h2)
  have hk1 : k ≤ k ^ 16 := Nat.le_self_pow (by norm_num) k
  have hH1 : 100 * (⌊H / 100⌋₊ : ℝ) ≤ H := by
    have := Nat.floor_le (show 0 ≤ H / 100 by linarith [show (0:ℝ) ≤ (k:ℝ)^16 by positivity])
    linarith
  have hH2 : H ≤ 100 * (⌊H / 100⌋₊ : ℝ) + 100 := by
    have := Nat.lt_floor_add_one (H / 100); linarith
  have hkk : (k : ℝ) ≤ k ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
  have hH3 : H ≤ 400 * k ^ 16 := by linarith
  have hH4 : (k : ℝ) ^ 16 ≤ H := by linarith
  obtain ⟨g1, g2⟩ := hlow _ H (by omega) hH1
  have hbig : 4 * 10 ^ 7 * log H ^ 2 ≤ F.cst * k := by
    refine le_trans ?_ (hk₀ k (by omega))
    have hl0 : 0 ≤ log H := log_nonneg (by linarith)
    have : log H ≤ 18 * log k := by
      rw [show 18 * log k = log ((k : ℝ) ^ 18) by rw [log_pow]; norm_num]
      refine log_le_log (by linarith) ?_
      calc H ≤ 400 * k ^ 16 := hH3
        _ ≤ k ^ 2 * k ^ 16 := by gcongr; nlinarith
        _ = _ := by ring
    gcongr
  refine ⟨k, by omega, hH4, hH3, fun U hU => ?_⟩
  obtain ⟨S, hS, hS'⟩ := sift_at F hK hup (by omega) (by omega) (by omega) hku hku' hH1 hH2
    hbig g1 g2 U hU
  refine ⟨S, le_trans ?_ hS, hS'⟩
  have hH0 : 0 ≤ H := by linarith
  calc F.cst / (2 * 400 ^ 5) * H ^ 5 / log H ^ 2
      ≤ F.cst / (2 * 400 ^ 5) * (400 * k ^ 16) ^ 5 / log H ^ 2 := by gcongr
    _ = _ := by ring

end CubicSupply.Sv
end
