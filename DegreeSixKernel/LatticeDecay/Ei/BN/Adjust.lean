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
public import DegreeSixKernel.LatticeDecay.Ei.BN.Depth
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Adjusting a preimage under the norm of a cyclic cubic extension to be close to `1` -/

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Ei.BN

noncomputable section
section One

variable {K : Type} [Field K] [NumberField K] {m k j : ℕ} {x y : K}

/-- Weak approximation. -/
theorem exists_approx (S : Finset (Pl K)) (a : Pl K → K) (γ : Pl K → ℤᵐ⁰)
    (hγ : ∀ v ∈ S, γ v ≠ 0) : ∃ x : K, ∀ v ∈ S, vl v (x - a v) < γ v := by
  obtain ⟨x, hx, -⟩ :=
    TauCeti.GlobalNumberFields.exists_fieldUnit_valuation_sub_lt_and_signHom_eq a γ hγ 1
  exact ⟨x, hx⟩

theorem natCast_pow_ne_zero (hm : m ≠ 0) (k : ℕ) : (m : K) ^ k ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 hm)

/-- Every element has bounded denominator. -/
theorem exists_sm_mul (hm : m ≠ 0) (x : K) : ∃ j : ℕ, Sm m 0 ((m : K) ^ j * x) := by
  by_cases hx : x = 0
  · exact ⟨0, by simpa [hx] using sm_zero (K := K) m 0⟩
  obtain ⟨j, hj⟩ := exists_depth (K := K) hm (fun v ↦ vl v x⁻¹) fun v _ ↦
    vl_ne_zero v (inv_ne_zero hx)
  refine ⟨j, fun v hv ↦ ?_⟩
  have := hj v hv
  rw [map_inv₀] at this
  rw [map_mul, map_pow, pow_zero]
  calc vl v (m : K) ^ j * vl v x ≤ (vl v x)⁻¹ * vl v x := mul_le_mul' this le_rfl
    _ = 1 := inv_mul_cancel₀ (vl_ne_zero v hx)

theorem Sm.mul_bd (hm : m ≠ 0) (hx : Sm m (k + j) x) (hy : Sm m 0 ((m : K) ^ j * y)) :
    Sm m k (x * y) := by
  rw [sm_iff_div hm] at hx ⊢
  convert hx.mul hy using 1
  have := natCast_pow_ne_zero (K := K) hm j
  have := natCast_pow_ne_zero (K := K) hm k
  rw [pow_add]; field_simp

theorem bd_mono (h : Sm m 0 ((m : K) ^ j * x)) (hjk : j ≤ k) : Sm m 0 ((m : K) ^ k * x) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [pow_add, mul_right_comm]; exact h.mul ((sm_natCast m).pow i)

theorem exists_sm_mul_all {ι : Type} [Fintype ι] (hm : m ≠ 0) (f : ι → K) :
    ∃ j : ℕ, ∀ i, Sm m 0 ((m : K) ^ j * f i) := by
  obtain ⟨j, hj⟩ := exists_bound Finset.univ (fun i j ↦ Sm m 0 ((m : K) ^ j * f i))
    (fun i a b h h' ↦ bd_mono h' h) fun i _ ↦ exists_sm_mul hm (f i)
  exact ⟨j, fun i ↦ hj i (Finset.mem_univ i)⟩

theorem nr_ne_zero (h : Nr m k x) (hk : k ≠ 0) (hne : ∃ v : Pl K, Abv m v) : x ≠ 0 := by
  obtain ⟨v, hv⟩ := hne
  rintro rfl
  simpa using h.unit hk hv

/-- One Newton step for cube roots. -/
theorem newton_step (hm : m ≠ 0) {b : ℕ} (hb : Sm m 0 ((m : K) ^ b * (1 / 27)))
    {e : K} (he : Sm m (b + (k + 1)) e) :
    Nr m (k + 1) (1 - e / 3) ∧ Sm m (b + (k + 2)) ((1 + e) * (1 - e / 3) ^ 3 - 1) := by
  have h1 : Sm m (k + 1) (e * (1 / 27)) := by
    rw [add_comm] at he; exact he.mul_bd hm hb
  have h9 : Sm m (k + 1) (e / 3) := by
    convert h1.mul_right (sm_ofNat 9) using 1; ring
  refine ⟨?_, ?_⟩
  · rw [Nr, sub_sub_cancel_left]; exact h9.neg
  · have : (1 + e) * (1 - e / 3) ^ 3 - 1 = e * (e * (1 / 27)) * (-18 + 8 * e + -e * e) := by ring
    rw [this]
    have he0 : Sm m 0 e := he.mono (Nat.zero_le _)
    have hc : Sm m 0 (-18 + 8 * e + -e * e) :=
      (((sm_ofNat 18).neg).add ((sm_ofNat 8).mul he0)).add (he0.neg.mul he0)
    exact ((he.mul h1).mul_right hc).mono (by omega)

/-- Deepening modulo cubes. -/
theorem exists_deepen (hm : m ≠ 0) {b : ℕ} (hb : Sm m 0 ((m : K) ^ b * (1 / 27)))
    (hk : k ≠ 0) {d : K} (hd : Nr m (b + k + 1) d) (n : ℕ) :
    ∃ q : K, Nr m k q ∧ Nr m (b + k + 1 + n) (d * q ^ 3) := by
  induction n with
  | zero => exact ⟨1, nr_one, by simpa using hd⟩
  | succ n ih =>
    obtain ⟨q, hq, h⟩ := ih
    obtain ⟨h1, h2⟩ := newton_step hm hb (k := k + n) (e := d * q ^ 3 - 1)
      (h.mono (by omega))
    refine ⟨q * (1 - (d * q ^ 3 - 1) / 3), hq.mul (h1.mono (by omega)), ?_⟩
    rw [Nr]
    convert h2.mono (show b + k + 1 + (n + 1) ≤ b + (k + n + 2) by omega) using 1
    ring

end One

/-! ### Cyclic cubic extensions -/

section Cyc

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- `σ` generates the Galois group of the cubic extension `K/F`. -/
structure Cyc3 (σ : K ≃ₐ[F] K) : Prop where
  rank : Module.finrank F K = 3
  ne : σ ≠ 1
  gal : IsGalois F K

variable {σ : K ≃ₐ[F] K}

theorem Cyc3.card (h : Cyc3 σ) : Nat.card (K ≃ₐ[F] K) = 3 := by
  have := h.gal; rw [IsGalois.card_aut_eq_finrank, h.rank]

theorem Cyc3.cube (h : Cyc3 σ) (x : K) : σ (σ (σ x)) = x := by
  have : σ ^ 3 = 1 := by rw [← h.card]; exact pow_card_eq_one'
  exact congrArg (fun τ : K ≃ₐ[F] K ↦ τ x) this

theorem Cyc3.ne2 (h : Cyc3 σ) : σ * σ ≠ 1 := fun h2 ↦ h.ne <| by
  have : σ ^ 3 = 1 := by rw [← h.card]; exact pow_card_eq_one'
  rwa [pow_succ, sq, h2, one_mul] at this

theorem Cyc3.ne12 (h : Cyc3 σ) : σ ≠ σ * σ := fun h2 ↦ h.ne <| by
  simpa using h2

theorem Cyc3.univ [DecidableEq (K ≃ₐ[F] K)] (h : Cyc3 σ) :
    (Finset.univ : Finset (K ≃ₐ[F] K)) = {1, σ, σ * σ} := by
  symm
  apply Finset.eq_univ_of_card
  rw [← Nat.card_eq_fintype_card, h.card, Finset.card_eq_three]
  exact ⟨_, _, _, h.ne.symm, h.ne2.symm, h.ne12, rfl⟩

theorem Cyc3.norm (h : Cyc3 σ) (x : K) :
    algebraMap F K (Algebra.norm F x) = x * σ x * σ (σ x) := by
  classical
  have := h.gal
  rw [Algebra.norm_eq_prod_automorphisms, h.univ, Finset.prod_insert (by simp [h.ne.symm, h.ne2.symm]),
    Finset.prod_pair h.ne12]
  simp [mul_assoc]

theorem Cyc3.exists_moved (h : Cyc3 σ) : ∃ θ : K, σ θ ≠ θ := by
  by_contra hc
  push Not at hc
  exact h.ne (AlgEquiv.ext hc)

theorem Cyc3.fixed (h : Cyc3 σ) {x : K} (hx : σ x = x) : ∃ y : F, algebraMap F K y = x := by
  classical
  have := h.gal
  refine (IsGalois.mem_range_algebraMap_iff_fixed x).2 fun τ ↦ ?_
  have : τ ∈ ({1, σ, σ * σ} : Finset (K ≃ₐ[F] K)) := h.univ ▸ Finset.mem_univ τ
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl <;> simp [hx]

/-- The Hilbert 90 resolvent. -/
def res (σ : K ≃ₐ[F] K) (t s : K) : K := s + t * σ s + t * σ t * σ (σ s)

theorem res_eq (σ : K ≃ₐ[F] K) (h : Cyc3 σ) (t s : K) :
    t * σ (res σ t s) - res σ t s = (t * σ t * σ (σ t) - 1) * s := by
  simp only [res, map_add, map_mul, h.cube]; ring

theorem res_add (σ : K ≃ₐ[F] K) (t s s' : K) : res σ t (s + s') = res σ t s + res σ t s' := by
  simp only [res, map_add]; ring

theorem res_smul (σ : K ≃ₐ[F] K) (t s : K) (a : F) :
    res σ t (algebraMap F K a * s) = algebraMap F K a * res σ t s := by
  simp only [res, map_mul, AlgEquiv.commutes]; ring

theorem res_sum {ι : Type} (σ : K ≃ₐ[F] K) (t : K) (S : Finset ι) (f : ι → K) :
    res σ t (∑ i ∈ S, f i) = ∑ i ∈ S, res σ t (f i) := by
  simp only [res, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

variable {m : ℕ}

/-- `σ` preserves the valuations above `m`. -/
def Inv (m : ℕ) (σ : K ≃ₐ[F] K) : Prop := ∀ w : Pl K, Abv m w → ∀ x, vl w (σ x) = vl w x

theorem Inv.sm {k : ℕ} (hi : Inv m σ) {x : K} (hx : Sm m k x) : Sm m k (σ x) :=
  fun w hw ↦ by rw [hi w hw]; exact hx w hw

theorem Inv.nr {k : ℕ} (hi : Inv m σ) {x : K} (hx : Nr m k x) : Nr m k (σ x) := by
  rw [Nr, ← map_one σ, ← map_sub]; exact hi.sm hx

theorem Inv.nr_norm {k : ℕ} (h : Cyc3 σ) (hi : Inv m σ) {x : K} (hx : Nr m k x) :
    Nr m k (Algebra.norm F x) := by
  rw [← nr_algebraMap_iff (L := K), h.norm]; exact (hx.mul (hi.nr hx)).mul (hi.nr (hi.nr hx))

theorem Inv.unit (h : Cyc3 σ) (hi : Inv m σ) {t : K} {k : ℕ} (hk : k ≠ 0)
    (ht : Nr m k (Algebra.norm F t)) : Sm m 0 t := fun w hw ↦ by
  have := ((nr_algebraMap_iff (L := K)).2 ht).unit hk hw
  rw [h.norm, map_mul, map_mul, hi w hw, hi w hw, hi w hw] at this
  rw [pow_zero]
  by_contra hc
  have h1 : 1 < vl w t := not_le.1 hc
  have h2 : 1 < vl w t * vl w t * vl w t :=
    one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le h1 h1.le) h1.le
  exact h2.ne' this

theorem Inv.res (hi : Inv m σ) {t s : K} (ht : Sm m 0 t) (hs : Sm m 0 s) : Sm m 0 (res σ t s) :=
  (hs.add (ht.mul (hi.sm hs))).add ((ht.mul (hi.sm ht)).mul (hi.sm (hi.sm hs)))

theorem vl_add_eq_left {w : Pl K} {x y : K} (h : vl w y < vl w x) : vl w (x + y) = vl w x :=
  Valuation.map_add_eq_of_lt_left _ h

/-- A choice of `s` for which the resolvent is not too small anywhere above `m`. -/
theorem exists_res (hm : m ≠ 0) (h : Cyc3 σ) (hi : Inv m σ)
    (huniq : ∀ w w' : Pl K, Abv m w → Abv m w' → w.under (𝓞 F) = w'.under (𝓞 F) → w = w') :
    ∃ l : ℕ, ∀ t : K, Sm m 0 t → ∃ s : K, Sm m 0 s ∧
      ∀ w : Pl K, Abv m w → vl w (m : K) ^ l ≤ vl w (res σ t s) := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := h.exists_moved
  obtain ⟨j, hj⟩ := exists_sm_mul hm θ₀
  set θ := (m : K) ^ j * θ₀ with hθ
  have hθ1 : σ θ ≠ θ := by
    rw [hθ, map_mul, map_pow, map_natCast]
    exact fun e ↦ hθ₀ (mul_left_cancel₀ (natCast_pow_ne_zero hm j) e)
  have hθ2 : σ (σ θ) ≠ θ := fun e ↦ hθ1 (by have := congrArg σ e; rwa [h.cube, eq_comm] at this)
  have hθ3 : σ (σ θ) ≠ σ θ := fun e ↦ hθ1 (σ.injective e)
  set Δ := (θ - σ θ) * (θ - σ (σ θ)) with hΔ
  have hΔ0 : Δ ≠ 0 := mul_ne_zero (sub_ne_zero.2 hθ1.symm) (sub_ne_zero.2 hθ2.symm)
  obtain ⟨l, hl⟩ := exists_depth (K := K) hm (fun w ↦ vl w Δ) fun w _ ↦ vl_ne_zero w hΔ0
  have hj1 := hi.sm hj
  have hj2 := hi.sm hj1
  refine ⟨l, fun t ht ↦ ?_⟩
  have hloc : ∀ w : Pl K, Abv m w → ∃ i : ℕ, vl w (m : K) ^ l ≤ vl w (res σ t (θ ^ i)) := by
    intro w hw
    by_contra hc
    push Not at hc
    have e : Δ = res σ t (θ ^ 2) + (-(σ θ + σ (σ θ))) * res σ t (θ ^ 1) +
        (σ θ * σ (σ θ)) * res σ t (θ ^ 0) := by
      simp only [hΔ, res, map_pow]; ring
    have key : ∀ (c : K) (i : ℕ), Sm m 0 c → vl w (c * res σ t (θ ^ i)) < vl w (m : K) ^ l :=
      fun c i hc' ↦ by
        rw [map_mul]; exact (mul_le_of_le_one_left' (hc'.le_one hw)).trans_lt (hc i)
    have : vl w Δ < vl w (m : K) ^ l := by
      rw [e]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hc 2) (key _ _ (hj1.add hj2).neg))
        (key _ _ (hj1.mul hj2))
    exact this.not_ge (hl w hw)
  choose! i hiw using hloc
  -- approximate idempotents in `F`
  let S := abvSet F m
  have hidem : ∀ v : Pl F, ∃ e : F, ∀ v' ∈ S,
      vl v' (e - if v' = v then 1 else 0) < vl v' (m : F) ^ (l + 1) := fun v ↦
    exists_approx S (fun v' ↦ if v' = v then 1 else 0) _ fun v' _ ↦
      pow_ne_zero _ (vl_natCast_ne_zero v' hm)
  choose e he using hidem
  have hab : ∀ v : Pl F, ∃ w : Pl K, w.asIdeal.LiesOver v.asIdeal := exists_above K
  choose up hup using hab
  refine ⟨∑ v ∈ S, algebraMap F K (e v) * θ ^ i (up v), ?_⟩
  have hS : ∀ w : Pl K, Abv m w → w.under (𝓞 F) ∈ S := fun w hw ↦
    (mem_abvSet hm).2 ((abv_under w).2 hw)
  have hew : ∀ (v : Pl F) (w : Pl K), Abv m w →
      vl w (algebraMap F K (e v) - if w.under (𝓞 F) = v then 1 else 0) < vl w (m : K) ^ (l + 1) := by
    intro v w hw
    have := he v _ (hS w hw)
    have h2 : vl w (algebraMap F K (e v - if w.under (𝓞 F) = v then 1 else 0)) <
        vl w (algebraMap F K ((m : F) ^ (l + 1))) := by
      rw [← not_le, vl_algebraMap_le_iff (w.under (𝓞 F)) w, not_le, map_pow]; exact this
    rw [map_sub, map_pow, map_pow, map_natCast] at h2
    split_ifs at h2 ⊢ <;> simpa using h2
  have hlt : ∀ w : Pl K, Abv m w → vl w (m : K) ^ (l + 1) < vl w (m : K) ^ l := fun w hw ↦ by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 (pow_ne_zero _ (vl_natCast_ne_zero w hm))) hw
  have hsmall : ∀ (v : Pl F) (w : Pl K), Abv m w → w.under (𝓞 F) ≠ v →
      vl w (algebraMap F K (e v)) < vl w (m : K) ^ l := fun v w hw hne ↦ by
    have := hew v w hw
    rw [if_neg hne, sub_zero] at this
    exact this.trans (hlt w hw)
  have hbig : ∀ w : Pl K, Abv m w →
      vl w (algebraMap F K (e (w.under (𝓞 F))) - 1) < vl w (m : K) ^ l := fun w hw ↦ by
    have := hew (w.under (𝓞 F)) w hw
    rw [if_pos rfl] at this
    exact this.trans (hlt w hw)
  have hmul : ∀ (w : Pl K) (c x : K), Abv m w → Sm m 0 x → vl w (c * x) ≤ vl w c :=
    fun w c x hw hx ↦ by rw [map_mul]; exact mul_le_of_le_one_right' (hx.le_one hw)
  have hrest : ∀ (w : Pl K) (g : ℕ → K), Abv m w → (∀ n, Sm m 0 (g n)) →
      vl w ((∑ v ∈ S, algebraMap F K (e v) * g (i (up v))) - g (i w)) < vl w (m : K) ^ l := by
    intro w g hw hg
    have hw' : up (w.under (𝓞 F)) = w := huniq _ _ (by
      have := hup (w.under (𝓞 F)); exact (abv_liesOver (w.under (𝓞 F)) _).2 ((abv_under w).2 hw))
      hw (under_eq_iff_liesOver.2 (hup _))
    rw [← Finset.add_sum_erase S _ (hS w hw), hw', add_sub_right_comm, ← sub_one_mul]
    refine Valuation.map_add_lt _ ((hmul w _ _ hw (hg _)).trans_lt (hbig w hw)) ?_
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (vl_natCast_ne_zero w hm)) fun v hv ↦ ?_
    exact (hmul w _ _ hw (hg _)).trans_lt (hsmall v w hw (Finset.ne_of_mem_erase hv).symm)
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have := hrest w (fun n ↦ θ ^ n) hw fun n ↦ hj.pow n
    rw [← sub_add_cancel (∑ v ∈ S, algebraMap F K (e v) * θ ^ i (up v)) (θ ^ i w)]
    exact Valuation.map_add_le _ (this.le.trans (by simpa using pow_vl_le_one w m l))
      (hj.pow _ w hw)
  · have := hrest w (fun n ↦ res σ t (θ ^ n)) hw fun n ↦ hi.res ht (hj.pow n)
    rw [res_sum]
    simp only [res_smul]
    rw [← add_sub_cancel (res σ t (θ ^ i w)) (∑ v ∈ S, algebraMap F K (e v) *
      res σ t (θ ^ i (up v))), vl_add_eq_left (this.trans_le (hiw w hw))]
    exact hiw w hw

/-- **Adjustment.** -/
theorem adjust (hm : m ≠ 0) (h : Cyc3 σ) (hi : Inv m σ)
    (huniq : ∀ w w' : Pl K, Abv m w → Abv m w' → w.under (𝓞 F) = w'.under (𝓞 F) → w = w')
    {b : ℕ} (hb : Sm m 0 ((m : F) ^ b * (1 / 27)))
    (k : ℕ) (α : K) (d : F) (hα : Algebra.norm F α = d) (hd : Nr m (b + (k + 1) + 1) d) :
      ∃ α' : K, Algebra.norm F α' = d ∧ Nr m k α' := by
  by_cases hne : ∃ v : Pl F, Abv m v
  swap
  · exact ⟨α, hα, fun w hw ↦ absurd ⟨_, (abv_under w).2 hw⟩ hne⟩
  obtain ⟨l, hl⟩ := exists_res hm h hi huniq
  obtain ⟨q, hq, hdq⟩ := exists_deepen hm hb (Nat.succ_ne_zero k) hd l
  have hq0 : q ≠ 0 := nr_ne_zero hq (Nat.succ_ne_zero k) hne
  set Q := algebraMap F K q with hQ
  have hQ0 : Q ≠ 0 := (map_ne_zero _).2 hq0
  have hN : Algebra.norm F (α * Q) = d * q ^ 3 := by
    rw [map_mul, hα, hQ, Algebra.norm_algebraMap, h.rank]
  have hdq' : Nr m (k + 1 + l) (Algebra.norm F (α * Q)) := by rw [hN]; exact hdq.mono (by omega)
  have ht := hi.unit h (by omega) hdq'
  obtain ⟨s, hs, hu⟩ := hl _ ht
  set u := res σ (α * Q) s with hu'
  have hne' : ∃ w : Pl K, Abv m w := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨w, _⟩ := exists_above K v
    exact ⟨w, (abv_liesOver v w).2 hv⟩
  have hu0 : u ≠ 0 := by
    obtain ⟨w, hw⟩ := hne'
    rintro e
    have := hu w hw
    rw [e, map_zero, nonpos_iff_eq_zero] at this
    exact pow_ne_zero _ (vl_natCast_ne_zero w hm) this
  have h1 : Nr m (k + 1) (α * Q * σ u / u) := fun w hw ↦ by
    have e : α * Q * σ u / u - 1 = (algebraMap F K (Algebra.norm F (α * Q)) - 1) * s / u := by
      rw [h.norm, ← res_eq σ h, ← hu']; field_simp
    rw [e, map_div₀, div_le_iff₀ (lt_of_lt_of_le
      (zero_lt_iff.2 (pow_ne_zero _ (vl_natCast_ne_zero w hm))) (hu w hw)), map_mul]
    have := (sm_algebraMap_iff (L := K)).2 hdq' w hw
    rw [map_sub, map_one, pow_add] at this
    exact ((mul_le_of_le_one_right' (hs.le_one hw)).trans this).trans
      (mul_le_mul' le_rfl (hu w hw))
  have h2 : Nr m (k + 1) Q := (nr_algebraMap_iff).2 hq
  refine ⟨α * Q * σ u / u / Q, ?_, (h1.div h2 (by omega)).mono (Nat.le_succ k)⟩
  have hNu : Algebra.norm F u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
  have hNQ : Algebra.norm F Q ≠ 0 := Algebra.norm_ne_zero_iff.2 hQ0
  simp only [div_eq_mul_inv, map_mul, Algebra.norm_inv, Algebra.norm_eq_of_algEquiv, hα]
  field_simp

end Cyc

end

end LatticeDecay.Ei.BN
end
