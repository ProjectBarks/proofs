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

public import Fried.Full.Descent.Basic

/-! §9 of the proof: multiscale descent with nonnegative integer counts. -/

@[expose] public section


set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Fried.Full.Descent

open Finset Filter Topology
open scoped Classical

section Abs
variable {Cl I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V]
  (G : Cl → V) (N : ℕ → V →+ (J → ℂ)) (col : ℕ → I → Cl)

/-- The columns of scale `t`. -/
abbrev L (t : ℕ) (i : I) : J → ℂ := N t (G (col t i))

/-- Reserve accumulated up to scale `t`. -/
noncomputable def res (R0 : V) (K : ℤ) : ℕ → V
  | 0 => R0 + val G (blk univ (col 0) fun _ => K)
  | t + 1 => res R0 K t + val G (blk univ (col (t + 1)) fun _ => K)

/-- Generators allowed at scale `t`. -/
def allowed (C0 : Finset Cl) (t : ℕ) : Set Cl := {c | c ∈ C0 ∨ ∃ s ≤ t, ∃ i, col s i = c}

variable {G N col} {μ κ B : ℝ}

lemma allowed_succ (C0 : Finset Cl) (t : ℕ) (c : Cl) :
    c ∈ allowed col C0 t ∪ col (t + 1) '' ↑(univ : Finset I) ↔ c ∈ allowed col C0 (t + 1) := by
  simp only [allowed, Set.mem_union, Set.mem_setOf_eq, coe_univ, Set.image_univ, Set.mem_range,
    Nat.le_succ_iff]
  constructor
  · rintro ((h | ⟨s, hs, i, rfl⟩) | ⟨i, rfl⟩)
    exacts [Or.inl h, Or.inr ⟨s, Or.inl hs, i, rfl⟩, Or.inr ⟨t + 1, Or.inr rfl, i, rfl⟩]
  · rintro (h | ⟨s, hs | rfl, i, rfl⟩)
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr ⟨s, hs, i, rfl⟩), Or.inr ⟨i, rfl⟩]

lemma lat_res {R0 : V} (h : Lat G R0) (K : ℤ) : ∀ t, Lat G (res G col R0 K t)
  | 0 => lat_add h (lat_val _ _)
  | t + 1 => lat_add (lat_res h K t) (lat_val _ _)

lemma res_le (hB : 0 ≤ B) (hdown : ∀ t Z, ‖N (t + 1) Z‖ ≤ ‖N t Z‖)
    (hL : ∀ t i, ‖L G N col t i‖ ≤ B) (R0 : V) (K : ℤ) : ∀ t,
    ‖N t (res G col R0 K t)‖ ≤ ‖N 0 R0‖ + (t + 1) * (Fintype.card I * (|(K : ℝ)| * B))
  | 0 => by
    rw [res, map_add, map_val_blk]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    simpa using norm_rcomb_le (L G N col 0) _ (abs_nonneg (K : ℝ)) hB (fun _ => le_rfl) (hL 0)
  | t + 1 => by
    rw [res, map_add, map_val_blk]
    refine (norm_add_le _ _).trans ((add_le_add ((hdown t _).trans (res_le hB hdown hL R0 K t))
      (norm_rcomb_le (L G N col (t + 1)) _ (abs_nonneg (K : ℝ)) hB (fun _ => le_rfl)
        (hL _))).trans (le_of_eq ?_))
    push_cast; ring

/-- One rounding step on the lattice. -/
lemma step (hB : 0 ≤ B) (hL : ∀ t i, ‖L G N col t i‖ ≤ B)
    (hsolve : ∀ t Z, Lat G Z → ∃ c, rcomb (L G N col t) c = N t Z ∧ ‖c‖ ≤ κ * ‖N t Z‖)
    (K : ℤ) (t : ℕ) (Z : V) (hZ : Lat G Z) (hK : κ * ‖N t Z‖ + 3 ≤ K) :
    ∃ z : I → ℤ, (∀ i, 2 ≤ (z + fun _ => K : I → ℤ) i) ∧
      Lat G (Z - val G (blk univ (col t) z)) ∧
      ‖N t (Z - val G (blk univ (col t) z))‖ ≤ Fintype.card I * (1 * B) := by
  obtain ⟨c, hc, hcK⟩ := hsolve t Z hZ
  refine ⟨fun i => round (c i), fun i => ?_, lat_sub hZ (lat_val _ _), ?_⟩
  · have h1 := abs_round_le ((norm_le_pi_norm c i).trans hcK)
    have : (2 : ℝ) ≤ (round (c i) : ℝ) + K := by linarith [neg_abs_le (round (c i) : ℝ)]
    exact_mod_cast this
  · rw [map_sub, map_val_blk, ← hc]
    exact rstep _ c hB (hL t)

/-- Lemma 9.1: the descent, down to and including scale `0`. -/
lemma descend (hμ : 1 ≤ μ) (hκ : 0 < κ) (hB : 0 ≤ B)
    (hup : ∀ t Z, ‖N t Z‖ ≤ μ * ‖N (t + 1) Z‖) (hL : ∀ t i, ‖L G N col t i‖ ≤ B)
    (hsolve : ∀ t Z, Lat G Z → ∃ c, rcomb (L G N col t) c = N t Z ∧ ‖c‖ ≤ κ * ‖N t Z‖)
    (R0 : V) (K : ℤ) (C0 : Finset Cl)
    (hK : κ * (μ * (Fintype.card I * (1 * B))) + 3 ≤ K)
    (hbot : ∀ Z, Lat G Z → ‖N 0 Z‖ ≤ Fintype.card I * (1 * B) →
      ∃ f : Cl →₀ ℤ, val G f = Z + R0 ∧ Fits C0 f) : ∀ t Z, Lat G Z →
    ‖N t Z‖ ≤ μ * (Fintype.card I * (1 * B)) →
    ∃ f : Cl →₀ ℤ, val G f = Z + res G col R0 K t ∧ Fits (allowed col C0 t) f
  | 0, Z, hZ, hn => by
    obtain ⟨z, hz, hl, hn'⟩ := step hB hL hsolve K 0 Z hZ
      (by linarith [mul_le_mul_of_nonneg_left hn hκ.le])
    obtain ⟨f, hf, hfit⟩ := hbot _ hl hn'
    refine ⟨f + blk univ (col 0) (z + fun _ => K), ?_, ?_⟩
    · rw [val_add, hf, blk_add, val_add, res]; abel
    · refine (hfit.add (fits_blk univ (col 0) _ fun i _ => hz i)).congr fun c => ?_
      simp [allowed]
  | t + 1, Z, hZ, hn => by
    obtain ⟨z, hz, hl, hn'⟩ := step hB hL hsolve K (t + 1) Z hZ
      (by linarith [mul_le_mul_of_nonneg_left hn hκ.le])
    obtain ⟨f, hf, hfit⟩ := descend hμ hκ hB hup hL hsolve R0 K C0 hK hbot t _ hl
      ((hup t _).trans (mul_le_mul_of_nonneg_left hn' (by linarith)))
    refine ⟨f + blk univ (col (t + 1)) (z + fun _ => K), ?_, ?_⟩
    · rw [val_add, hf, blk_add, val_add, res]; abel
    · exact (hfit.add (fits_blk univ (col (t + 1)) _ fun i _ => hz i)).congr
        (allowed_succ C0 t)

/-- Proposition 9.3 on a given bottom set `C0`. -/
lemma multiscale_on (hμ : 1 ≤ μ) (hκ : 0 < κ) (hB : 0 ≤ B)
    (hup : ∀ t Z, ‖N t Z‖ ≤ μ * ‖N (t + 1) Z‖) (hdown : ∀ t Z, ‖N (t + 1) Z‖ ≤ ‖N t Z‖)
    (hL : ∀ t i, ‖L G N col t i‖ ≤ B)
    (hsolve : ∀ t Z, Lat G Z → ∃ c, rcomb (L G N col t) c = N t Z ∧ ‖c‖ ≤ κ * ‖N t Z‖)
    (hfin : ∀ K : ℝ, {Z | Lat G Z ∧ ‖N 0 Z‖ ≤ K}.Finite)
    (C0 : Finset Cl)
    (hspan : ∀ Z, Lat G Z → ‖N 0 Z‖ ≤ Fintype.card I * (1 * B) →
      ∃ f : Cl →₀ ℤ, val G f = Z ∧ f.support ⊆ C0)
    (T' : ℕ → V) (D' : ℕ → ℝ) (δ : ℝ) (hT : ∀ q, Lat G (T' q)) (hD : ∀ q, 0 < D' q)
    (hgrow : Tendsto (fun q : ℕ => ((q : ℝ) + 1) / D' q) atTop (𝓝 0)) (hδ : 0 < δ)
    (htop : ∀ᶠ q in atTop, ∃ c : I → ℝ, (∀ i, δ ≤ c i) ∧
      rcomb (L G N col q) c = (((D' q)⁻¹ : ℝ) : ℂ) • N q (T' q)) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∃ f : Cl →₀ ℤ, val G f = T' q ∧
      (∀ c ∈ C0, 2 ≤ f c) ∧ (∀ t ≤ q, ∀ i, 2 ≤ f (col t i)) ∧
      ∀ c, f c ≠ 0 → c ∈ C0 ∨ ∃ t ≤ q, ∃ i, col t i = c := by
  set E : ℝ := Fintype.card I * (1 * B) with hE
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨R0, hR0, hbot⟩ := bottom G _ (hfin E) C0 fun Z hZ => hspan Z hZ.1 hZ.2
  set K : ℤ := ⌈κ * (μ * E) + 3⌉ with hKdef
  have hK : κ * (μ * E) + 3 ≤ K := Int.le_ceil _
  set A : ℝ := ‖N 0 R0‖ + Fintype.card I * (|(K : ℝ)| * B) with hA
  have hsmall : ∀ᶠ q : ℕ in atTop, κ * (A * (((q : ℝ) + 1) / D' q)) +
      1 / ((q : ℝ) + 1) * (((q : ℝ) + 1) / D' q) < δ := by
    have h1 : Tendsto (fun q : ℕ => 1 / ((q : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ((hgrow.const_mul A).const_mul κ).add (h1.mul hgrow)
    simp only [mul_zero, add_zero] at h2
    exact h2.eventually (gt_mem_nhds hδ)
  refine eventually_atTop.1 ((htop.and hsmall).mono fun q ⟨⟨cs, hcs, hcsT⟩, hq⟩ => ?_)
  obtain ⟨c, hc, hcK⟩ := hsolve q _ (lat_res (col := col) hR0 K q)
  have hDq := hD q
  have hres : ‖N q (res G col R0 K q)‖ ≤ A * ((q : ℝ) + 1) := by
    refine (res_le hB hdown hL R0 K q).trans ?_
    have : 0 ≤ ‖N 0 R0‖ * q := by positivity
    rw [hA]; linarith
  have hbig : ∀ i, 1 ≤ (D' q • cs - c) i := fun i => by
    have h1 : c i ≤ κ * (A * ((q : ℝ) + 1)) :=
      (le_abs_self _).trans (((norm_le_pi_norm c i).trans hcK).trans
        (mul_le_mul_of_nonneg_left hres hκ.le))
    have hq0 : (q : ℝ) + 1 ≠ 0 := by positivity
    have h2 : κ * (A * ((q : ℝ) + 1)) + 1 < D' q * δ := by
      have := mul_lt_mul_of_pos_left hq hDq
      have e : D' q * (κ * (A * (((q : ℝ) + 1) / D' q)) +
          1 / ((q : ℝ) + 1) * (((q : ℝ) + 1) / D' q)) = κ * (A * ((q : ℝ) + 1)) + 1 := by
        field_simp
      linarith
    have h3 := mul_le_mul_of_nonneg_left (hcs i) hDq.le
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  set e : I → ℝ := D' q • cs - c with he
  have heN : rcomb (L G N col q) e = N q (T' q - res G col R0 K q) := by
    rw [he, rcomb_sub, rcomb_smul, hcsT, hc, map_sub, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hDq.ne', Complex.ofReal_one, one_smul]
  set z : I → ℤ := fun i => round (e i) with hz
  have hz0 : ∀ i, 0 ≤ z i := fun i => by
    have h2 := (abs_le.1 (abs_sub_round (e i))).2
    have : (-1 : ℝ) < round (e i) := by linarith [hbig i]
    have : (-1 : ℤ) < round (e i) := by exact_mod_cast this
    show (0 : ℤ) ≤ round (e i)
    omega
  obtain ⟨f, hf, hfit⟩ := descend hμ hκ hB hup hL hsolve R0 K C0 hK
    (fun Z h1 h2 => hbot Z ⟨h1, h2⟩) q (T' q - res G col R0 K q - val G (blk univ (col q) z))
    (lat_sub (lat_sub (hT q) (lat_res hR0 K q)) (lat_val _ _)) (by
      rw [map_sub, map_val_blk, ← heN]
      exact (rstep _ e hB (hL q)).trans (le_mul_of_one_le_left hE0 hμ))
  have hfit' := fits_add_nonneg hfit (col q) z hz0 fun i => Or.inr ⟨q, le_rfl, i, rfl⟩
  refine ⟨_, ?_, fun c hc => hfit'.2.1 c (Or.inl hc),
    fun t ht i => hfit'.2.1 _ (Or.inr ⟨t, ht, i, rfl⟩), hfit'.2.2⟩
  rw [val_add, hf]; abel

end Abs

/-- The abstract form of Proposition 9.3. -/
theorem descent : Fried.Full.Contract.Descent := by
  intro Cl I J V _ _ _ G N col μ κ B L hμ hκ hB hup hdown hL hsolve hfin req T' D' δ hT hD
    hgrow hδ htop
  have hF := hfin (Fintype.card I * (1 * B))
  choose! rep hrep using fun Z (hZ : Z ∈ {Z | Lat G Z ∧ ‖N 0 Z‖ ≤ Fintype.card I * (1 * B)}) => hZ.1
  let C0 : Finset Cl := req ∪ hF.toFinset.biUnion fun Z => (rep Z).support
  obtain ⟨Q, hQ⟩ := multiscale_on (col := col) hμ hκ hB hup hdown hL hsolve hfin C0
    (fun Z h1 h2 => ⟨rep Z, hrep Z ⟨h1, h2⟩, fun c hc =>
      mem_union_right _ (mem_biUnion.2 ⟨Z, hF.mem_toFinset.2 ⟨h1, h2⟩, hc⟩)⟩)
    (T' C0) (D' C0) δ (hT C0) (hD C0) (hgrow C0) hδ (htop C0)
  exact ⟨C0, Q, subset_union_left, hQ⟩

end Fried.Full.Descent
