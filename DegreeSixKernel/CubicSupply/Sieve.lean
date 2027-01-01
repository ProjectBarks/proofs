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
public import DegreeSixKernel.CubicSupply.Ar.Mk
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Contract `Sieve` -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply

open NumberField Module Finset Filter KernelCore CubicSupply.Sv CubicSupply.Ar

namespace Ar

theorem noRoot_of_irr {t : ℤ × ℤ × ℤ} (h : Irreducible ((toCub t).poly ℚ)) :
    NoRoot (-t.1) t.2.1 (-t.2.2) :=
  noRoot_of_irreducible (poly_eq_pol (toCub t) ▸ h)

theorem rt_of {L : Type} [Field L] [NumberField L] {t : ℤ × ℤ × ℤ} {w : 𝓞 L}
    (h : IsField L (toCub t) w) : cub ((-t.1 : ℤ) : 𝓞 L) t.2.1 ((-t.2.2 : ℤ) : 𝓞 L) w = 0 :=
  (aeval_poly (toCub t) w).symm.trans h.2

theorem rt_to {L : Type} [Field L] [NumberField L] {t : ℤ × ℤ × ℤ} {w : 𝓞 L}
    (h : cub ((-t.1 : ℤ) : 𝓞 L) t.2.1 ((-t.2.2 : ℤ) : 𝓞 L) w = 0) :
    Polynomial.aeval w ((toCub t).poly ℤ) = 0 :=
  (aeval_poly (toCub t) w).trans h

theorem def_of_def {p : ℕ} {A B C : ℤ} (h : Ar.Def p (-A) B (-C)) : Sv.Def p A B C := by
  obtain ⟨r, h1, h2⟩ := h
  rw [cub_neg] at h1
  exact ⟨r, h1, by rwa [show dcub A B r = 3 * r ^ 2 + 2 * -A * r + B by unfold dcub; ring]⟩

/-- Some field over `t` has an index divisible by a prime `p ≥ P` outside `M`. -/
def Tail (M P : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (u : 𝓞 L) (p : ℕ),
    finrank ℚ L = 3 ∧ Rt t u ∧ p ∈ (ord u).index.primeFactors ∧ ¬ p ∣ M ∧ P ≤ p

theorem tail_num {k : ℕ} (hk : 10 ^ 16 ≤ k) :
    (2 * (100 * k ^ 16)) ^ 2 * (25 * 49 * 33 * (20000 * k ^ 9) ^ 5) ≤ k ^ 79 := by
  have h : (40000 * 40425 * 20000 ^ 5 : ℕ) ≤ k ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hk 2)
  calc _ = (40000 * 40425 * 20000 ^ 5) * k ^ 77 := by ring
    _ ≤ k ^ 2 * k ^ 77 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem disc_num {H D k : ℝ} (hH0 : 0 ≤ H) (hH : H ≤ 400 * k ^ 16) (hk : 0 < k)
    (h : (k ^ 30) ^ 2 * D ≤ 32 * H ^ 6) : D ≤ (20000 * k ^ 9) ^ 4 := by
  refine le_of_mul_le_mul_left (h.trans ?_) (show 0 < (k ^ 30) ^ 2 by positivity)
  calc 32 * H ^ 6 ≤ 32 * (400 * k ^ 16) ^ 6 := by gcongr
    _ = (32 * 400 ^ 6) * k ^ 96 := by ring
    _ ≤ 20000 ^ 4 * k ^ 96 := by gcongr; norm_num
    _ = _ := by ring

theorem Tail.small {H : ℝ} (hH : 1000 ≤ H) {M k : ℕ} (hk : 0 < k) (hHk : H ≤ 400 * k ^ 16)
    {t : ℤ × ℤ × ℤ} (hb : Box.InBox H t.1 t.2.1 t.2.2) (h : Tail M (k ^ 30) t) :
    Small H (20000 * k ^ 9) t := by
  obtain ⟨L, _, _, u, p, h3, hu, hp, -, hpk⟩ := h
  refine ⟨hb, L, inferInstance, inferInstance, u, h3, hu, ?_⟩
  have h1 := (Emb.any h3).discr_le_of_wit hu.1 hu.2 (crit_of_dvd (Emb.any h3) hu.1 hu.2 hp).2
  have h1' : (p : ℝ) ^ 2 * |(discr L : ℝ)| ≤ ((|dsc (-t.1) t.2.1 (-t.2.2)| : ℤ) : ℝ) := by
    exact_mod_cast h1
  have hpk' : (k : ℝ) ^ 30 ≤ p := by exact_mod_cast hpk
  push_cast
  refine disc_num (by linarith) hHk (by exact_mod_cast hk) (le_trans ?_ (h1'.trans
    (disc_bounds hH hb).2.1))
  gcongr

/-- A sifted cubic outside the tail is a member. -/
theorem member_of {R : Req} {F : Cls} (hw : F.Dw = R.Dw) (hh : F.Dh = R.Dh)
    (hM : ∀ p, p.Prime → (p ∣ F.M ↔ p ∣ R.Mf * Nof R))
    (hF : ∀ s, F.Mem s → (toCub (F.coef s)).Cong R.Mf R.res ∧
      ∀ p ∈ extra R, ¬ Ar.Def p (-(F.coef s).1) (F.coef s).2.1 (-(F.coef s).2.2))
    {X : ℝ} (hH : 1000 ≤ X ^ 2) {P : ℕ} {t : ℤ × ℤ × ℤ} (hg : F.Good (X ^ 2) t)
    (hcl : F.Clean P t) (ht : ¬ Tail F.M P t) : Member R (Nof R) X (toCub t) := by
  obtain ⟨s, hs, rfl, hb⟩ := hg
  obtain ⟨hcong, hext⟩ := hF s hs
  have hno := noRoot_of_irr (R.irr _ hcong)
  have hnd : ∀ {n n0 q : ℕ}, n.Prime → n ≡ n0 [MOD q] → n0.Coprime q →
      (∀ p, p.Prime → p ∣ F.M → p ∣ q) → ¬ n ∣ R.Mf * Nof R := fun hn hmod hc hq hd =>
    hn.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (show Nat.Coprime _ _ from hmod.gcd_eq.trans hc) (hq _ hn ((hM _ hn).2 hd)))
  refine ⟨hb, hcong, ⟨s.2.2, s.2.1, hs.2.2.2.1, hs.2.1,
    hnd hs.2.2.2.1 hs.2.2.2.2 F.copm fun p hp h => (F.supp p hp h).2, hnd hs.2.1 hs.2.2.1 F.copn fun p hp h => (F.supp p hp h).1,
    ?_, ?_⟩, ?_, fun L _ _ w hw' => ?_⟩
  · rw [← hh, ← Nat.cast_mul]; exact F.nh _ _ _
  · rw [← hw, ← Nat.cast_mul]; exact neg_neg _
  · obtain ⟨r, -, -, hr⟩ := (hb.bds hH).exists_real_root
    obtain ⟨L, _, _, u, h3, hu⟩ := exists_field hno (neg_of_cub hr)
    exact ⟨L, inferInstance, inferInstance, u, h3, rt_to (t := F.coef s) hu⟩
  · have hu : Rt (F.coef s) w := ⟨hno, rt_of hw'⟩
    let E := Emb.any hw'.1
    have hidx : ∀ p ∈ (idx w).primeFactors, p ∣ R.Mf := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hd := (crit_of_dvd E hu.1 hu.2 hp).1
      by_cases hin : p ∣ F.M
      · refine ((Nat.Prime.dvd_mul hpp).1 ((hM p hpp).1 hin)).resolve_right fun hN => ?_
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime (fun q : ℕ => q)).1 (show p ∣ ∏ q ∈ extra R, q from hN)
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hpp (mem_extra.1 hq).2.1).1 hpq
        exact hext p hq hd
      · rcases lt_or_ge p P with hlt | hge
        · exact absurd (def_of_def hd) (hcl p hpp hin hlt)
        · exact absurd ⟨L, inferInstance, inferInstance, w, p, hw'.1, hu, hp, hin, hge⟩ ht
    have hdual := R.dual _ hcong L w hw' hidx
    exact ⟨E.isCC hu.1 hu.2 (disc_bounds hH hb).2.2, hidx, E.idx_le hu.1 hu.2 R.pos.2.2.2 hdual,
      hdual⟩

theorem scale_num {k k₀ : ℕ} {X : ℝ} (h0 : (1000 : ℝ) ≤ k₀) (hX : 400 * (k₀ : ℝ) ^ 16 ≤ X)
    (hk1 : X ^ 2 ≤ 400 * (k : ℝ) ^ 16) : 1000 ≤ X ^ 2 ∧ k₀ ≤ k := by
  have h1 : (k₀ : ℝ) ≤ (k₀ : ℝ) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
  have h2 : X ≤ X ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  exact ⟨by linarith, by
    exact_mod_cast le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg k)
      (le_of_mul_le_mul_left (hX.trans (h2.trans hk1)) (by norm_num))⟩

end Ar

theorem sieve : KernelCore.Contract.Sieve := by
  refine ⟨2, fun R => ?_⟩
  obtain ⟨F, hw, hh, hM, hF⟩ := exists_cls R
  obtain ⟨c, hc, hsift⟩ := sift F fun p hp hlt => (hM p hp).2 (by
    by_cases h : p ∣ R.Mf
    · exact h.mul_right _
    · exact (show p ∣ Nof R from dvd_prod_of_mem (fun q : ℕ => q) (mem_extra.2 ⟨hlt, hp, h⟩)).mul_left _)
  refine ⟨Nof R, c / 4, (Nof_pos R).ne', by positivity, ?_⟩
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually hsift,
    eventually_ge_atTop (400 * ((10 ^ 16 : ℕ) : ℝ) ^ 16)] with X ⟨k, hk, hk1, hk2, hU⟩ hX
  obtain ⟨hH, hk'⟩ := scale_num (by norm_num) hX hk2
  obtain ⟨S, hS, hS'⟩ := hU (Tail F.M (k ^ 30)) fun T hT =>
    (card_small_le (M := 100 * k ^ 16) hH (Nat.mul_pos (by norm_num) (pow_pos (by omega) _))
      (by push_cast; linarith) T fun t ht =>
        (hT t ht).2.small hH (by omega) hk2 (hT t ht).1.choose_spec.2.2).trans (tail_num hk')
  refine ⟨S.image toCub, ?_, fun f hf => ?_⟩
  · rw [card_image_of_injective _ fun t t' h => by
      simp only [toCub, Cub.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)]
    refine le_trans (le_of_eq ?_) hS
    rw [Real.log_pow]; push_cast; ring
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hf
    exact member_of hw hh hM hF hH (hS' t ht).1 (hS' t ht).2.1 (hS' t ht).2.2

end CubicSupply
end
