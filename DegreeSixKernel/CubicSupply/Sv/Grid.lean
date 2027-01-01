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
public import DegreeSixKernel.CubicSupply.Sv.Cls
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Sifting a product set of members of a class -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sv

open Finset Real CubicSupply.Box CubicSupply.Pr

/-- A product set: `a = a₁ + M i` for `0 < i ≤ I`, `n ∈ (lo, hi]`, `m ∈ (lo', hi']`. -/
structure Grid where
  a₁ : ℕ
  I : ℕ
  lo : ℕ
  hi : ℕ
  lo' : ℕ
  hi' : ℕ

/-- The statement of `Pr.upper` at threshold `L₀`. -/
def Upper (L₀ : ℕ) : Prop := ∀ q a lo hi : ℕ, 0 < q → L₀ ≤ hi - lo → q ^ 2 ≤ hi - lo →
    ∀ T : Finset ℕ, (∀ n ∈ T, lo < n ∧ n ≤ hi ∧ n.Prime ∧ n ≡ a [MOD q]) →
      (#T : ℝ) ≤ 64 * ((hi : ℝ) - lo + q) / (q.totient * log ((hi : ℝ) - lo))

/-- Union bound over a range of primes. -/
theorem card_le_sum {α : Type*} (T : Finset α) (R : Finset ℕ) (P : ℕ → α → Prop)
    (hT : ∀ t ∈ T, ∃ p ∈ R, P p t) (b : ℕ → ℝ)
    (hb : ∀ p ∈ R, ∀ U ⊆ T, (∀ t ∈ U, P p t) → (#U : ℝ) ≤ b p) : (#T : ℝ) ≤ ∑ p ∈ R, b p := by
  classical
  have hsub : T ⊆ R.biUnion fun p => T.filter (P p) := fun t ht => by
    obtain ⟨p, hp, h⟩ := hT t ht
    exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨ht, h⟩⟩
  calc (#T : ℝ) ≤ ∑ p ∈ R, ((#(T.filter (P p)) : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ _ := sum_le_sum fun p hp => hb p hp _ (filter_subset _ _) fun t ht => (mem_filter.1 ht).2

theorem small_num {p L q φ l l' c : ℝ} (hp : 2 ≤ p) (hL : 0 < L) (hq : q ≤ L) (hφ : 0 < φ)
    (hl : 0 < l) (hll : l' ≤ 2 * l) (hl' : 0 < l') (hc : L / (2 * φ * l') ≤ c) :
    64 * (L + q) / (p * (p - 1) * φ * l) ≤ 1024 * c / p ^ 2 := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  calc 64 * (L + q) / (p * (p - 1) * φ * l) ≤ 64 * (L + L) / (p * (p / 2) * φ * (l' / 2)) := by
        gcongr <;> linarith
    _ = 1024 * (L / (2 * φ * l')) / p ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem small_num' {p I N c : ℝ} (hp : 0 < p) (hpI : p ≤ I) (hN : 0 ≤ N) (hc : 0 ≤ c) :
    N * (p * ((I / p + 1) * (1024 * c / p ^ 2))) ≤ 2048 * (I * N * c) * (1 / p ^ 2) := by
  have : I / p + 1 ≤ 2 * (I / p) := by
    have : 1 ≤ I / p := (one_le_div hp).2 hpI
    linarith
  calc _ ≤ N * (p * ((2 * (I / p)) * (1024 * c / p ^ 2))) := by gcongr
    _ = _ := by field_simp; ring

namespace Grid

variable (G : Grid) (F : Cls)

def Ns : Finset ℕ := primesAP F.qw F.n0 G.lo G.hi
def Ms : Finset ℕ := primesAP F.qh F.m0 G.lo' G.hi'
def set : Finset (ℕ × ℕ × ℕ) := Ioc 0 G.I ×ˢ G.Ns F ×ˢ G.Ms F

/-- From index coordinates to member coordinates. -/
def pt (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (G.a₁ + F.M * t.1, t.2)

variable {G F}

theorem mem_set {t : ℕ × ℕ × ℕ} :
    t ∈ G.set F ↔ (0 < t.1 ∧ t.1 ≤ G.I) ∧ t.2.1 ∈ G.Ns F ∧ t.2.2 ∈ G.Ms F := by
  simp [set]

theorem card_set : #(G.set F) = G.I * #(G.Ns F) * #(G.Ms F) := by
  simp [set, mul_assoc]

theorem pt_inj : Function.Injective (G.pt F) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  simp only [pt, Prod.mk.injEq, add_right_inj] at h
  rw [Nat.eq_of_mul_eq_mul_left F.pos h.1, h.2]

theorem mem_pt (h : G.a₁ ≡ F.a0 [MOD F.M]) {t : ℕ × ℕ × ℕ} (ht : t ∈ G.set F) :
    F.Mem (G.pt F t) := by
  obtain ⟨-, h1, h2⟩ := mem_set.1 ht
  refine ⟨?_, (mem_primesAP.1 h1).2.1, (mem_primesAP.1 h1).2.2, (mem_primesAP.1 h2).2⟩
  change (G.a₁ + F.M * t.1) % F.M = F.a0 % F.M
  rw [Nat.add_mul_mod_self_left]; exact h

/-- Deficiency at some prime outside `M` in `[K, K')`. -/
def Bad (G : Grid) (F : Cls) (K K' : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  ∃ p, p.Prime ∧ ¬ p ∣ F.M ∧ K ≤ p ∧ p < K' ∧ ∃ r, F.D p (G.pt F t) r

/-- The small range. -/
theorem card_small {L₀ K K' : ℕ} (hup : Upper L₀) (hK : 2 ≤ K) (hKK : K ≤ K') (hKI : K' ≤ G.I)
    (hL : L₀ ≤ G.hi' - G.lo') (hq : (K' ^ 2 * F.qh) ^ 2 ≤ G.hi' - G.lo')
    (hl : 0 < log ((G.hi' : ℝ) - G.lo')) (hl' : 0 < log G.hi')
    (hll : log G.hi' ≤ 2 * log ((G.hi' : ℝ) - G.lo'))
    (hc : ((G.hi' : ℝ) - G.lo') / (2 * F.qh.totient * log G.hi') ≤ #(G.Ms F))
    (T : Finset (ℕ × ℕ × ℕ)) (hT : T ⊆ G.set F) (hbad : ∀ t ∈ T, G.Bad F K K' t) :
    (#T : ℝ) ≤ 2048 * #(G.set F) * (1 / ((K : ℝ) - 1)) := by
  classical
  have hqh := F.qh_pos
  have hKpos : 0 < K' := by omega
  have hLpos : 0 < G.hi' - G.lo' := lt_of_lt_of_le (by positivity) hq
  refine (card_le_sum T (Ico K K') (fun p t => p.Prime ∧ ¬ p ∣ F.M ∧ ∃ r, F.D p (G.pt F t) r)
    (fun t ht => ?_) (fun p => 2048 * #(G.set F) * (1 / (p : ℝ) ^ 2)) fun p hp U hU hP => ?_).trans ?_
  · obtain ⟨p, h1, h2, h3, h4, h5⟩ := hbad t ht
    exact ⟨p, mem_Ico.2 ⟨h3, h4⟩, h1, h2, h5⟩
  · obtain ⟨hpK, hpK'⟩ := mem_Ico.1 hp
    rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp; positivity
    obtain ⟨hpr, hout, -⟩ := hP u hu
    have hqp : (p ^ 2 * F.qh) ^ 2 ≤ G.hi' - G.lo' := le_trans (by gcongr) hq
    have hle : G.lo' ≤ G.hi' := by omega
    have hUS : ∀ t ∈ U, t ∈ G.set F := fun t ht => hT (hU ht)
    choose! r hr using fun t ht => (hP t ht).2.2
    have key := Cls.card_small_one hpr hout G.a₁ U r
      (fun t ht => ⟨hr t ht, (mem_primesAP.1 (mem_set.1 (hUS t ht)).2.1).2.1⟩) (G.Ns F)
      (fun t ht => (mem_set.1 (hUS t ht)).2.1) (fun t ht => (mem_set.1 (hUS t ht)).1)
      (1024 * #(G.Ms F) / (p : ℝ) ^ 2) (by positivity) fun W hW hWc => ?_
    · rw [Nat.sub_zero] at key
      refine key.trans ((small_num' (by exact_mod_cast hpr.pos)
        (by exact_mod_cast hpK'.le.trans hKI) (by positivity) (by positivity)).trans (le_of_eq ?_))
      rw [card_set]; push_cast; ring
    · have hWs : W ⊆ primesAP F.qh F.m0 G.lo' G.hi' := fun m hm => by
        obtain ⟨t, ht, rfl⟩ := hW m hm
        exact (mem_set.1 (hUS t ht)).2.2
      refine (Cls.card_m_le hup hpr hout hL hqp W hWs hWc).trans ?_
      have e : ((p ^ (2 - 1) * (p - 1) * F.qh.totient : ℕ) : ℝ) = p * (p - 1) * F.qh.totient := by
        push_cast [Nat.cast_sub hpr.one_le]; ring
      rw [e]
      refine small_num (by exact_mod_cast hpr.two_le) (sub_pos.2 (by exact_mod_cast (by omega : G.lo' < G.hi')))
        ?_ (by exact_mod_cast Nat.totient_pos.2 hqh) hl hll hl' hc
      rw [← Nat.cast_sub hle]
      exact_mod_cast (Nat.le_self_pow two_ne_zero _).trans hqp
  · rw [← mul_sum]
    gcongr
    exact sum_inv_sq_le hK K'

/-- The middle range. -/
theorem card_mid {K K' : ℕ} (hK : 2 ≤ K) (T : Finset (ℕ × ℕ × ℕ)) (hT : T ⊆ G.set F)
    (hbad : ∀ t ∈ T, G.Bad F K K' t) :
    (#T : ℝ) ≤ G.I * ((G.hi - G.lo : ℕ) * (G.hi' - G.lo' : ℕ) * (1 / ((K : ℝ) - 1)) +
      K' * ((G.hi - G.lo : ℕ) + (G.hi' - G.lo' : ℕ) / K + K')) := by
  classical
  set L : ℝ := ((G.hi - G.lo : ℕ) : ℝ)
  set L' : ℝ := ((G.hi' - G.lo' : ℕ) : ℝ)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hL0' : 0 ≤ L' := Nat.cast_nonneg _
  refine (card_le_sum T (Ico K K') (fun p t => p.Prime ∧ ¬ p ∣ F.M ∧ ∃ r, F.D p (G.pt F t) r)
    (fun t ht => ?_) (fun p => G.I * (L * L') * (1 / (p : ℝ) ^ 2) + G.I * (L + L' / K + K'))
    fun p hp U hU hP => ?_).trans ?_
  · obtain ⟨p, h1, h2, h3, h4, h5⟩ := hbad t ht
    exact ⟨p, mem_Ico.2 ⟨h3, h4⟩, h1, h2, h5⟩
  · obtain ⟨hpK, hpK'⟩ := mem_Ico.1 hp
    rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp; positivity
    obtain ⟨hpr, hout, -⟩ := hP u hu
    have hUS : ∀ t ∈ U, t ∈ G.set F := fun t ht => hT (hU ht)
    choose! r hr using fun t ht => (hP t ht).2.2
    let r' : ℕ × ℕ × ℕ → ℤ := fun s => r ((s.1 - G.a₁) / F.M, s.2)
    have hr' : ∀ t, r' (G.pt F t) = r t := fun t => by
      simp only [r', pt, Nat.add_sub_cancel_left]
      rw [Nat.mul_div_cancel_left _ (show 0 < F.M from F.pos)]
    have key := Cls.card_mid_one hpr hout (U.image (G.pt F)) r' ?_
      ((Ioc 0 G.I).image fun i => G.a₁ + F.M * i) ?_ (lo := G.lo) (hi := G.hi) ?_
      (lo' := G.lo') (hi' := G.hi') ?_
    · rw [card_image_of_injective _ pt_inj] at key
      have hX : ((#((Ioc 0 G.I).image fun i => G.a₁ + F.M * i) : ℕ) : ℝ) ≤ G.I := by
        exact_mod_cast card_image_le.trans (by simp)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      calc (#U : ℝ) ≤ _ := key
        _ ≤ G.I * (p * ((L / p + 1) * (L' / (p : ℝ) ^ 2 + 1))) := by gcongr
        _ = G.I * (L * L') * (1 / (p : ℝ) ^ 2) + G.I * (L + L' / p + p) := by field_simp; ring
        _ ≤ _ := by gcongr
    all_goals
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    · rw [hr']; exact ⟨hr t ht, (mem_primesAP.1 (mem_set.1 (hUS t ht)).2.1).2.1⟩
    · exact mem_image_of_mem (fun i => G.a₁ + F.M * i) (mem_Ioc.2 (mem_set.1 (hUS t ht)).1)
    · exact (mem_primesAP.1 (mem_set.1 (hUS t ht)).2.1).1
    · exact (mem_primesAP.1 (mem_set.1 (hUS t ht)).2.2).1
  · rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have h1 := sum_inv_sq_le hK K'
    have h2 : ((#(Ico K K') : ℕ) : ℝ) ≤ K' := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
    calc _ ≤ G.I * (L * L') * (1 / ((K : ℝ) - 1)) + K' * (G.I * (L + L' / K + K')) := by gcongr
      _ = _ := by ring

end Grid

end CubicSupply.Sv
end
