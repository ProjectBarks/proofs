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
public import CubicKernel.Supply.Good
public import CubicKernel.Supply.Crit

@[expose] public section

/-! # Assembly of the supply of good elements -/

set_option linter.all false

namespace CubicKernel.Arith.Sup

open NumberField Module Finset Real Filter CubicKernel.Defs CubicKernel.Core CubicKernel.Arith

noncomputable section

/-! ## Numerics -/

/-- From the class bound to a bound in terms of `X`. -/
theorem hR_lower {c X N D W : ℝ} {k : ℕ} (hc : 0 < c) (hN : 1 ≤ N) (hX : 100 * N ≤ X)
    (h1 : X ^ 6 ≤ N ^ 6 * D) (h2 : N ^ 6 * D ≤ 100 * X ^ 6)
    (hW : c * √D / log D ^ k ≤ W) : c / (N ^ 3 * 7 ^ k) * X ^ 3 / log X ^ k ≤ W := by
  have hN0 : 0 < N := by linarith
  have hX100 : 100 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hN6 : 1 ≤ N ^ 6 := one_le_pow₀ hN
  have hD1 : (X / N) ^ 6 ≤ D := by rw [div_pow, div_le_iff₀' (by positivity)]; exact h1
  have hXN : 100 ≤ X / N := by rw [le_div_iff₀ hN0]; exact hX
  have hD100 : 100 ≤ D := (hXN.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hD1
  have hD0 : 0 < D := by linarith
  have hD2 : D ≤ X ^ 7 := by
    calc D ≤ N ^ 6 * D := le_mul_of_one_le_left hD0.le hN6
      _ ≤ 100 * X ^ 6 := h2
      _ ≤ X * X ^ 6 := by gcongr
      _ = X ^ 7 := by ring
  have hlD : 0 < log D := log_pos (by linarith)
  have hlX : 0 < log X := log_pos (by linarith)
  have hl : log D ≤ 7 * log X := by
    have := log_le_log hD0 hD2
    rwa [log_pow] at this
  have hs : X ^ 3 / N ^ 3 ≤ √D := by
    rw [le_sqrt (by positivity) hD0.le, ← div_pow, ← pow_mul]; exact hD1
  calc c / (N ^ 3 * 7 ^ k) * X ^ 3 / log X ^ k = c * (X ^ 3 / N ^ 3) / (7 * log X) ^ k := by
        rw [mul_pow]; ring
    _ ≤ c * √D / log D ^ k := by gcongr
    _ ≤ W := hW

/-! ## The request -/

variable {Z : Setup}

theorem coprime_of_not_dvd {v : Place} {m : ℕ} (h : ¬ v.prime ∣ m) : Nat.Coprime v.prime m :=
  (prime_prime v).coprime_iff_not_dvd.2 h

/-- The request attached to a datum. -/
def req (d : Datum Z) (hram : {v | Z.Ram v}.Finite) (m₀ : ℕ) (hm₀ : m₀ ≠ 0)
    (hcop : ∀ v ∈ d.Qv, ¬ v.prime ∣ m₀) : Req where
  inert := hram.toFinset.image Place.prime ∪ m₀.primeFactors
  Qv := d.primes
  k0 := d.k0
  mfix := m₀ * d.mfix
  inert_prime p hp := by
    rcases mem_union.1 hp with h | h
    · obtain ⟨v, -, rfl⟩ := mem_image.1 h; exact prime_prime v
    · exact Nat.prime_of_mem_primeFactors h
  adm p hp := by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
    refine ⟨prime_prime v, (d.adm v hv).1, fun h => ?_⟩
    rcases mem_union.1 h with h | h
    · obtain ⟨w, hw, e⟩ := mem_image.1 h
      obtain rfl := prime_injective e
      exact (d.adm w hv).2 (hram.mem_toFinset.1 hw)
    · exact hcop v hv (Nat.dvd_of_mem_primeFactors h)
  k0_pos := d.k0_pos
  mfix_pos := mul_ne_zero hm₀ d.mfix_pos
  coprime p hp h := by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
    exact ((prime_prime v).dvd_mul.1 h).elim (hcop v hv) (d.coprime v hv)

theorem dvd_of_fits {d : Datum Z} {R : Req} {m₀ N : ℕ} (hQ : R.Qv = d.primes) (hk : R.k0 = d.k0)
    (hm : R.mfix = m₀ * d.mfix) (hF : R.Fits N) : m₀ * d.level ∣ N := by
  have hcop : ∀ v ∈ d.Qv, Nat.Coprime v.prime (m₀ * d.mfix) := fun v hv =>
    coprime_of_not_dvd (hm ▸ R.coprime _ (hQ ▸ mem_image_of_mem _ hv))
  rw [Datum.level, ← mul_assoc]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hm ▸ hF.2.1) ?_
  · exact Nat.Coprime.prod_right fun v hv => ((hcop v hv).pow_left _).symm
  · refine Finset.prod_dvd_of_isRelPrime (fun v _ w _ hvw => ?_) fun v hv => ?_
    · exact Nat.coprime_iff_isRelPrime.1
        (((Nat.coprime_primes (prime_prime v) (prime_prime w)).2 (fun e => hvw (prime_injective e))).pow _ _)
    · refine ((prime_prime v).pow_dvd_iff_le_factorization hF.1).2 ?_
      rw [hF.2.2.2 _ (hQ ▸ mem_image_of_mem _ hv), hk]

/-! ## Conjugacy classes -/

/-- The conjugacy class of `g`. -/
def cls {Γ : Type} [Group Γ] (g : Γ) : Set Γ := {h | ∃ k : Γ, k * g * k⁻¹ = h}

section Abstract

variable {Γ ι κ : Type} [Group Γ] {μ : Γ →₀ ℝ}

theorem cls_meet {g g' h : Γ} (h1 : h ∈ cls g) (h2 : h ∈ cls g') :
    ∃ k : Γ, k * g * k⁻¹ = g' := by
  obtain ⟨k, rfl⟩ := h1
  obtain ⟨k', e⟩ := h2
  refine ⟨k'⁻¹ * k, ?_⟩
  rw [show k'⁻¹ * k * g * (k'⁻¹ * k)⁻¹ = k'⁻¹ * (k * g * k⁻¹) * k' by group, ← e]; group

theorem mass_union_le (hμ : ∀ g, 0 ≤ μ g) (s : Finset κ) (A : κ → Set Γ) :
    mass μ {h | ∃ v ∈ s, h ∈ A v} ≤ ∑ v ∈ s, mass μ (A v) := by
  classical
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  by_cases h : ∃ v ∈ s, g ∈ A v
  · have h' : g ∈ {h | ∃ v ∈ s, h ∈ A v} := h
    obtain ⟨v, hv, hg⟩ := h
    rw [if_pos h']
    refine le_trans ?_ (single_le_sum (f := fun v => if g ∈ A v then μ g else 0)
      (fun w _ => by split_ifs; exacts [hμ g, le_rfl]) hv)
    simp [hg]
  · rw [if_neg (show g ∉ {h | ∃ v ∈ s, h ∈ A v} from h)]
    exact sum_nonneg fun w _ => by split_ifs; exacts [hμ g, le_rfl]

theorem sum_cls_le (hμ : ∀ g, 0 ≤ μ g) (F : Finset ι) (T : ι → Finset Γ) (s : Finset κ)
    (A : κ → Set Γ) (hconj : ∀ v ∈ s, ∀ t ∈ A v, ∀ k : Γ, k * t * k⁻¹ ∈ A v)
    (hmem : ∀ i ∈ F, ∀ t ∈ T i, ∃ v ∈ s, t ∈ A v)
    (hdisj : ∀ i ∈ F, ∀ t ∈ T i, ∀ j ∈ F, ∀ t' ∈ T j, ∀ k : Γ, k * t * k⁻¹ = t' → i = j ∧ t = t') :
    ∑ i ∈ F, ∑ t ∈ T i, mass μ (cls t) ≤ ∑ v ∈ s, mass μ (A v) := by
  have h1 : ∀ i ∈ F, ∑ t ∈ T i, mass μ (cls t) ≤ mass μ {h | ∃ t ∈ T i, h ∈ cls t} :=
    fun i hi => sum_mass_le hμ (T i) cls (fun t ht h hh => ⟨t, ht, hh⟩) fun t ht t' ht' h a b =>
      let ⟨k, e⟩ := cls_meet a b; (hdisj i hi t ht i hi t' ht' k e).2
  refine (sum_le_sum h1).trans ((sum_mass_le hμ F (fun i => {h | ∃ t ∈ T i, h ∈ cls t})
    (B := {h | ∃ v ∈ s, h ∈ A v}) ?_ ?_).trans (mass_union_le hμ s A))
  · rintro i hi _ ⟨t, ht, k, rfl⟩
    obtain ⟨v, hv, h⟩ := hmem i hi t ht
    exact ⟨v, hv, hconj v hv t h k⟩
  · rintro i hi j hj h ⟨t, ht, a⟩ ⟨t', ht', b⟩
    obtain ⟨k, e⟩ := cls_meet a b
    exact (hdisj i hi t ht j hj t' ht' k e).1

end Abstract

theorem pq_inj {N : ℕ} (hN : N ≠ 0) {P Q P' Q' : ℤ} (h1 : fB N P = fB N P')
    (h2 : fC N P Q = fC N P' Q') : P = P' ∧ Q = Q' := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  obtain rfl : P = P' := mul_left_cancel₀ (pow_ne_zero 2 hN') (add_left_cancel h1)
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hN') (add_left_cancel h2)⟩

theorem char_f_unique {N : ℕ} (hN : N ≠ 0) {P Q P' Q' : ℤ} {t t' k : Z.Gamma}
    (h : Z.HasChar (Z.elt t) (fB N P) (fC N P Q) (-1))
    (h' : Z.HasChar (Z.elt t') (fB N P') (fC N P' Q') (-1)) (e : k * t * k⁻¹ = t') :
    P = P' ∧ Q = Q' := by
  subst e
  rw [elt_conj] at h'
  obtain ⟨h1, h2, -⟩ := hasChar_unique (cj_char k h) h'
  exact pq_inj hN (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- `T` is a set of pairwise nonconjugate good elements with characteristic polynomial `f`. -/
structure Reps (d : Datum Z) (N : ℕ) (P Q : ℤ) (T : Finset Z.Gamma) : Prop where
  disj : ∀ t ∈ T, ∀ t' ∈ T, ∀ g : Z.Gamma, g * t * g⁻¹ = t' → t = t'
  char : ∀ t ∈ T, Z.HasChar (Z.elt t) (fB N P) (fC N P Q) (-1)
  good : ∀ t ∈ T, ∃ v ∈ d.Qv, t ∈ d.Good v

theorem sum_reps_le {d : Datum Z} {N : ℕ} (hN : N ≠ 0) {μ : Z.Gamma →₀ ℝ} (hμ : ∀ g, 0 ≤ μ g)
    (F : Finset (ℤ × ℤ)) (T : ℤ × ℤ → Finset Z.Gamma) (hT : ∀ pq ∈ F, Reps d N pq.1 pq.2 (T pq)) :
    ∑ pq ∈ F, ∑ t ∈ T pq, mass μ (cls t) ≤ ∑ v ∈ d.Qv, mass μ (d.Good v) :=
  sum_cls_le hμ F T d.Qv d.Good (fun _ _ _ h k => good_conj k h) (fun pq h => (hT pq h).good)
    fun pq h t ht pq' h' t' ht' k e => by
      obtain rfl : pq = pq' := Prod.ext_iff.2
        (char_f_unique hN ((hT pq h).char t ht) ((hT pq' h').char t' ht') e)
      exact ⟨rfl, (hT pq h).disj t ht t' ht' k e⟩

/-! ## One member -/

/-- The conclusion of `Shell` at a fixed `X`. -/
def ShellAt (μ : Z.Gamma →₀ ℝ) (c X : ℝ) : Prop :=
  ∀ (g : Z.Gamma) (b c' : ℤ), InRegion X b c' → Z.HasChar (Z.elt g) b c' (-1) →
    ∀ (L : Type) [Field L] [NumberField L] (t : L), finrank ℚ L = 3 →
      cub (b : L) c' (-1) t = 0 → c * Units.regulator L / X ^ 6 ≤ mass μ (cls g)

/-- The conclusion of `Orbits` for a fixed request. -/
def OrbitsAt (d : Datum Z) (R : Req) (N e : ℕ) (κ : ℝ) : Prop :=
  ∀ (X : ℝ) (P Q : ℤ), Member R N X P Q →
    ∀ (L : Type) [Field L] [NumberField L] (u : 𝓞 L), IsField N P Q L u →
    ∀ s : (𝓞 L)ˣ, Algebra.norm ℚ ((s : 𝓞 L) : L) = 1 →
    ∃ T : Finset Z.Gamma, κ * classNumber L ≤ T.card ∧
      (∀ t ∈ T, ∀ t' ∈ T, ∀ g : Z.Gamma, g * t * g⁻¹ = t' → t = t') ∧
      ∀ t ∈ T, Z.HasChar (Z.elt t) (fB N P) (fC N P Q) (-1) ∧
        Z.InNO d.level (Z.elt t - 1) ∧
        ∃ (s' : Z.Gamma) (a b c : ℚ), Commute t s' ∧ Z.HasChar (Z.elt s') a b c ∧
          (Algebra.lmul ℚ L (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L)).charpoly = cubPoly a b c

/-- The conclusion of `ClassBound`. -/
def ClassAt (c : ℝ) (k : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = 3 → IsTotallyReal L → ¬ IsGalois ℚ L →
    c * √(discr L : ℝ) / log (discr L) ^ k ≤ classNumber L * Units.regulator L

theorem exists_reps {d : Datum Z} {R : Req} {N e k : ℕ} {κ c₀ c₁ X : ℝ} {μ : Z.Gamma →₀ ℝ}
    {P Q : ℤ} (hQ : R.Qv = d.primes) (hk : R.k0 = d.k0) (hF : R.Fits N) (he : Odd e)
    (hκ : 0 < κ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hcl : ClassAt c₀ k) (horb : OrbitsAt d R N e κ)
    (hsh : ShellAt μ c₁ X) (hX : 100 * (N : ℝ) ≤ X) (hM : Member R N X P Q)
    (hD : Detected R N P Q) :
    ∃ T, Reps d N P Q T ∧
      κ * c₁ * (c₀ / ((N : ℝ) ^ 3 * 7 ^ k)) / (X ^ 3 * log X ^ k) ≤ ∑ t ∈ T, mass μ (cls t) := by
  obtain ⟨L, _, _, u, hu⟩ := hM.field
  obtain ⟨hreal, hgal, hspan⟩ := hM.props L u hu
  obtain ⟨s, hnorm, p, hp, ρ, hρ⟩ := hD L u hu
  obtain ⟨T, hcard, hdisj, hT⟩ := horb X P Q hM L u hu s hnorm
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hF.1
  have hp' := hp
  rw [hQ] at hp'
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hp'
  refine ⟨T, ⟨hdisj, fun t ht => (hT t ht).1, fun t ht => ⟨v, hv, ?_⟩⟩, ?_⟩
  · obtain ⟨h1, h2, s', a, b, c, h3, h4, h5⟩ := hT t ht
    exact mem_good hv hF.1 ((hF.2.2.2 _ hp).trans hk) he (hM.split _ hp) ρ hρ h1 h2 h3 h4 h5
  have hdisc : (N : ℝ) ^ 6 * (discr L : ℝ) = disc3 (fB N P : ℝ) (fC N P Q) (-1) := by
    have := disc_f N P Q
    rw [← discr_eq hu.1 hu.2 hspan] at this
    have h := congrArg (Int.cast : ℤ → ℝ) this
    simp only [disc3] at h ⊢
    push_cast at h
    linarith
  obtain ⟨d1, d2⟩ := disc_bounds (by linarith) hM.region
  rw [← hdisc] at d1 d2
  have hW := hR_lower hc₀ hN1 hX d1 d2 (hcl L hu.1 hreal hgal)
  have hroot : cub ((fB N P : ℤ) : L) (fC N P Q) (-1) (1 + N * u) = 0 := by
    rw [cub_f, cub_coe hu.2, mul_zero]
  have hreg := Units.regulator_pos L
  have hX0 : 0 < X := by linarith
  have hsum : T.card * (c₁ * Units.regulator L / X ^ 6) ≤ ∑ t ∈ T, mass μ (cls t) := by
    simpa using card_nsmul_le_sum T (fun t => mass μ (cls t)) _ fun t ht =>
      hsh t _ _ hM.region (hT t ht).1 L _ hu.1 hroot
  calc _ = κ * c₁ / X ^ 6 * (c₀ / ((N : ℝ) ^ 3 * 7 ^ k) * X ^ 3 / log X ^ k) := by
        field_simp
    _ ≤ κ * c₁ / X ^ 6 * (classNumber L * Units.regulator L) := by gcongr
    _ = κ * classNumber L * (c₁ * Units.regulator L / X ^ 6) := by ring
    _ ≤ _ := by gcongr
    _ ≤ _ := hsum

theorem exists_mass_bound {d : Datum Z} {R : Req} {N e k : ℕ} {κ c₀ c₁ c₂ : ℝ}
    {μ : ℝ → Z.Gamma →₀ ℝ} (hQ : R.Qv = d.primes) (hk : R.k0 = d.k0) (hF : R.Fits N) (he : Odd e)
    (hκ : 0 < κ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcl : ClassAt c₀ k)
    (horb : OrbitsAt d R N e κ) (hμ : ∀ X g, 0 ≤ μ X g) (hsh : ∀ᶠ X in atTop, ShellAt (μ X) c₁ X)
    (hcnt : ∀ᶠ X in atTop, ∃ F : Finset (ℤ × ℤ), c₂ * X ^ 3 ≤ F.card ∧
      ∀ pq ∈ F, Member R N X pq.1 pq.2 ∧ Detected R N pq.1 pq.2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c / log X ^ k ≤ ∑ v ∈ d.Qv, mass (μ X) (d.Good v) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hF.1
  set A := κ * c₁ * (c₀ / ((N : ℝ) ^ 3 * 7 ^ k)) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨c₂ * A, by positivity, ?_⟩
  filter_upwards [hsh, hcnt, eventually_ge_atTop (100 * (N : ℝ))] with X hsh ⟨F, hcard, hmem⟩ hX
  have hX0 : 0 < X := by linarith
  have hlX : 0 < log X := log_pos (by linarith)
  have key : ∀ pq : ℤ × ℤ, ∃ T, pq ∈ F → Reps d N pq.1 pq.2 T ∧
      A / (X ^ 3 * log X ^ k) ≤ ∑ t ∈ T, mass (μ X) (cls t) := fun pq => by
    by_cases h : pq ∈ F
    · obtain ⟨T, hT⟩ := exists_reps hQ hk hF he hκ hc₀ hc₁ hcl horb hsh hX (hmem pq h).1
        (hmem pq h).2
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose T hT using key
  calc c₂ * A / log X ^ k = c₂ * X ^ 3 * (A / (X ^ 3 * log X ^ k)) := by field_simp
    _ ≤ F.card * (A / (X ^ 3 * log X ^ k)) := by gcongr
    _ ≤ ∑ pq ∈ F, ∑ t ∈ T pq, mass (μ X) (cls t) := by
        simpa using card_nsmul_le_sum F (fun pq => ∑ t ∈ T pq, mass (μ X) (cls t)) _
          fun pq h => (hT pq h).2
    _ ≤ _ := sum_reps_le hF.1 (hμ X) F T fun pq h => (hT pq h).1

end

end CubicKernel.Arith.Sup
