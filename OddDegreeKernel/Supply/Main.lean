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

public import OddDegreeKernel.Supply.Good
public import OddDegreeKernel.Supply.Crit
import all OddDegreeKernel.Supply.Good

/-! # Assembly of the supply of good elements -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sup

noncomputable section

open NumberField Module Finset Filter Polynomial OddDegreeKernel Inputs LayerPart.Ord

open LayerPart.Gen Real

/-! ## Numerics -/

/-- The constant in `hR_lower`. -/
def cst (c a : ℝ) (k P : ℕ) : ℝ := c * a ^ P / (4 * P + 1) ^ k

/-- From the class bound to a bound in terms of `X`. -/
theorem hR_lower {c X a b D I W : ℝ} {k P : ℕ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    (hX : b ≤ X) (hlX : 1 ≤ log X) (hI : 1 ≤ I) (hD : 1 ≤ D)
    (h1 : (a * X) ^ P ≤ I * √D) (h2 : I * √D ≤ (b * X) ^ P)
    (hW : c * √D / (1 + log D) ^ k ≤ W) : cst c a k P * X ^ P / log X ^ k ≤ I * W := by
  have hX0 : 0 < X := hb.trans_le hX
  have hD0 : 0 < D := by linarith
  have hlD : 0 ≤ log D := log_nonneg hD
  have hD2 : D ≤ X ^ (4 * P) := by
    calc D = √D ^ 2 := (sq_sqrt hD0.le).symm
      _ ≤ (I * √D) ^ 2 := by gcongr; exact le_mul_of_one_le_left (sqrt_nonneg _) hI
      _ ≤ ((b * X) ^ P) ^ 2 := by gcongr
      _ ≤ ((X * X) ^ P) ^ 2 := by gcongr
      _ = X ^ (4 * P) := by rw [← sq, ← pow_mul, ← pow_mul]; congr 1; ring
  have hl : 1 + log D ≤ (4 * P + 1) * log X := by
    have := log_le_log hD0 hD2
    rw [log_pow] at this
    push_cast at this
    linarith
  have hlX0 : 0 < log X := by linarith
  calc cst c a k P * X ^ P / log X ^ k = c * (a * X) ^ P / ((4 * P + 1) * log X) ^ k := by
        rw [cst, mul_pow, mul_pow]; ring
    _ ≤ c * (I * √D) / (1 + log D) ^ k := by gcongr
    _ = I * (c * √D / (1 + log D) ^ k) := by ring
    _ ≤ I * W := by gcongr

/-! ## The request -/

variable {Z : Setup}

theorem coprime_of_not_dvd {v : Place} {m : ℕ} (h : ¬ v.prime ∣ m) : Nat.Coprime v.prime m :=
  (prime_prime v).coprime_iff_not_dvd.2 h

/-- The request attached to a datum. -/
def req (d : Datum Z) (hram : {v | Z.Ram v}.Finite) (m₀ : ℕ) (hm₀ : m₀ ≠ 0)
    (hcop : ∀ v ∈ d.Qv, ¬ v.prime ∣ m₀) : Req Z.n where
  inert := insert 2 (hram.toFinset.image Place.prime ∪ m₀.primeFactors)
  Qv := d.primes
  k0 := d.k0
  mfix := m₀ * d.mfix
  inert_prime p hp := by
    rcases mem_insert.1 hp with rfl | hp
    · exact Nat.prime_two
    rcases mem_union.1 hp with h | h
    · obtain ⟨v, -, rfl⟩ := mem_image.1 h; exact prime_prime v
    · exact Nat.prime_of_mem_primeFactors h
  adm p hp := by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
    refine ⟨prime_prime v, (d.adm v hv).1, fun h => ?_⟩
    rcases mem_insert.1 h with h | h
    · have := (d.adm v hv).1; have := Z.five_le; omega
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

theorem dvd_of_fits {d : Datum Z} {R : Req Z.n} {m₀ N : ℕ} (hQ : R.Qv = d.primes) (hk : R.k0 = d.k0)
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

theorem irr_of_mem {R : Req Z.n} {η X : ℝ} {N : ℕ} {g : ℤ[X]} (h2 : 2 ∈ R.inert)
    (hF : R.Fits N) (hg : Member R η N X g) : Irreducible g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact hg.monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) g
    (hg.inert 2 (Nat.mem_primeFactors.2 ⟨Nat.prime_two, hF.2.2.1 2 h2, hF.1⟩)
      fun h => (R.adm 2 h).2.2 h2)

/-! ## Representatives -/

/-- `T` is a set of pairwise nonconjugate good elements with characteristic polynomial `f`. -/
structure Reps (d : Datum Z) (f : ℤ[X]) (T : Finset Z.Gamma) : Prop where
  disj : ∀ t ∈ T, ∀ t' ∈ T, ∀ g : Z.Gamma, g * t * g⁻¹ = t' → t = t'
  char : ∀ t ∈ T, chr (Z.elt t) = castP ℚ f
  good : ∀ t ∈ T, ∃ v ∈ d.Qv, t ∈ d.Good v

theorem sum_reps_le {d : Datum Z} {N : ℕ} (hN : N ≠ 0) {μ : Z.Gamma →₀ ℝ} (hμ : ∀ g, 0 ≤ μ g)
    (F : Finset ℤ[X]) (T : ℤ[X] → Finset Z.Gamma) (hd : ∀ g ∈ F, g.natDegree = Z.n)
    (hT : ∀ g ∈ F, Reps d (fPoly N g) (T g)) :
    ∑ g ∈ F, ∑ t ∈ T g, mass μ (cls t) ≤ ∑ v ∈ d.Qv, mass μ (d.Good v) :=
  sum_cls_le hμ F T d.Qv d.Good (fun _ _ _ h k => good_conj k h) (fun g h => (hT g h).good)
    fun g h t ht g' h' t' ht' k e => by
      have h1 := (hT g h).char t ht
      rw [← chr_conj k, e, (hT g' h').char t' ht'] at h1
      obtain rfl := fPoly_inj hN (hd g' h') (hd g h) (castP_inj h1)
      exact ⟨rfl, (hT g' h).disj t ht t' ht' k e⟩

/-! ## One member -/

/-- The conclusion of `Shell` at a fixed `X`. -/
def ShellAt (μ : Z.Gamma →₀ ℝ) (η c X : ℝ) : Prop :=
  ∀ f : ℤ[X], InRegion Z.n η X f → Irreducible (castP ℚ f) →
    ∀ (L : Type) [Field L] [NumberField L] (t : L), finrank ℚ L = Z.n → aeval t f = 0 →
    ∀ (ψ : L →ₐ[ℚ] Z.D) (g : Z.Gamma), Z.elt g = ψ t →
      c * centIdx Z ψ * Units.regulator L / X ^ (2 * pairs Z.n) ≤ mass μ (cls g)

/-- The conclusion of `Orbits` at a fixed `X`. -/
def OrbitsAt (d : Datum Z) (R : Req Z.n) (η : ℝ) (N e : ℕ) (κ X : ℝ) : Prop :=
  ∀ g : ℤ[X], Member R η N X g →
    ∀ (L : Type) [Field L] [NumberField L] (u : 𝓞 L), IsField L Z.n g u →
    ∀ s : (𝓞 L)ˣ, NormOne s → InZu u s →
    ∃ T : Finset (L →ₐ[ℚ] Z.D),
      κ * classNumber L * idx u ≤ ∑ ψ ∈ T, (centIdx Z ψ : ℝ) ∧
      (∀ ψ ∈ T, ∀ ψ' ∈ T, ∀ k : Z.Gamma,
        Z.elt k * ψ (tOf N u) * Z.elt k⁻¹ = ψ' (tOf N u) → ψ = ψ') ∧
      ∀ ψ ∈ T, ∃ t s' : Z.Gamma, Z.elt t = ψ (tOf N u) ∧ Z.InNO d.level (Z.elt t - 1) ∧
        Z.elt s' = ψ (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L)

/-- The conclusion of `ClassBound`. -/
def ClassAt (n : ℕ) (c : ℝ) (k : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = n → IsTotallyReal L →
    c * √(discr L : ℝ) / (1 + log (discr L)) ^ k ≤ classNumber L * Units.regulator L

/-- The constant attached to one member. -/
def cstA (n N k : ℕ) (κ c₀ c₁ : ℝ) : ℝ := κ * c₁ * cst c₀ (1 / (2 * N)) k (pairs n)

theorem exists_reps {d : Datum Z} {R : Req Z.n} {N e k : ℕ} {η η₁ κ c₀ c₁ X : ℝ}
    {μ : Z.Gamma →₀ ℝ} {g : ℤ[X]} (hQ : R.Qv = d.primes) (hk : R.k0 = d.k0) (h2 : 2 ∈ R.inert)
    (hF : R.Fits N) (he : Odd e) (hη : η ≤ η₁)
    (hκ : 0 < κ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hcl : ClassAt Z.n c₀ k)
    (horb : OrbitsAt d R η N e κ X) (hsh : ShellAt μ η₁ c₁ X) (hX : 2 * (Z.n : ℝ) ≤ X)
    (hlX : 1 ≤ log X) (hM : Member R η N X g) (hD : Detected R g) {r : Fin Z.n → ℝ}
    (hr : BB.Roots (1 / 4) X r)
    (hf : castP ℝ (fPoly N g) = ∏ i, (Polynomial.X - C (r i))) :
    ∃ T, Reps d (fPoly N g) T ∧
      cstA Z.n N k κ c₀ c₁ / (X ^ pairs Z.n * log X ^ k) ≤ ∑ t ∈ T, mass μ (cls t) := by
  classical
  obtain ⟨L, _, _, u, hu⟩ := hM.field
  obtain ⟨hreal, -⟩ := hM.props L u hu
  obtain ⟨s, hnorm, hzu, p, hp, ρ, hρ⟩ := hD L u hu
  obtain ⟨T, hcard, hdisj, hT⟩ := horb g hM L u hu s hnorm hzu
  let E : Fld Z.n g L := ⟨u, hM.monic, hM.deg, irr_of_mem h2 hF hM, hu.1, hu.2⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hF.1
  have hn5 : (5 : ℝ) ≤ Z.n := by exact_mod_cast Z.five_le
  have hX0 : 0 < X := by linarith
  have hp' := hp
  rw [hQ] at hp'
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hp'
  have key : ∀ ψ : L →ₐ[ℚ] Z.D, ∃ t : Z.Gamma, ψ ∈ T → Z.elt t = ψ (tOf N u) ∧ t ∈ d.Good v :=
    fun ψ => by
      by_cases h : ψ ∈ T
      · obtain ⟨t, s', h1, h3, h4⟩ := hT ψ h
        exact ⟨t, fun _ => ⟨h1, mem_good hv hF.1 ((hF.2.2.2 _ hp).trans hk) he (hM.split _ hp) E
          hnorm ρ hρ h1 h3 h4⟩⟩
      · exact ⟨1, fun h' => absurd h' h⟩
  choose t ht using key
  have hdj : ∀ ψ ∈ T, ∀ ψ' ∈ T, ∀ k : Z.Gamma, k * t ψ * k⁻¹ = t ψ' → ψ = ψ' :=
    fun ψ h ψ' h' k e => hdisj ψ h ψ' h' k (by
      rw [elt_inv, ← (ht ψ h).1, ← (ht ψ' h').1, ← e, elt_conj])
  refine ⟨T.image t, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [mem_image]
    rintro _ ⟨ψ, h, rfl⟩ _ ⟨ψ', h', rfl⟩ k e
    rw [hdj ψ h ψ' h' k e]
  · simp only [mem_image]
    rintro _ ⟨ψ, h, rfl⟩
    rw [elt_tOf (ht ψ h).1]
    exact chr_fPoly E.monic (chr_gen E ψ) hF.1
  · simp only [mem_image]
    rintro _ ⟨ψ, h, rfl⟩
    exact ⟨v, hv, (ht ψ h).2⟩
  rw [sum_image fun ψ h ψ' h' e => hdj ψ h ψ' h' 1 (by rw [e]; group)]
  obtain ⟨d1, d2, d3⟩ := disc_bounds E hF.1 (by have := Z.five_le; omega) hX0 hr hf
  have hD1 : (1 : ℝ) ≤ discr L := by
    have : (0 : ℤ) < discr L := by exact_mod_cast d3
    exact_mod_cast this
  have hI1 : (1 : ℝ) ≤ idx u := by exact_mod_cast idx_pos E
  have hW := hR_lower (a := 1 / (2 * N)) hc₀ (by positivity) (by positivity) hX hlX hI1 hD1
    (by rwa [one_div_mul_eq_div]) d2 (hcl L hu.1 hreal)
  have hroot : aeval (tOf N u) (fPoly N g) = 0 := by
    rw [tOf, aeval_fPoly', show aeval (u : L) g = 0 from E.rootQ, mul_zero]
  have hreg : InRegion Z.n η₁ X (fPoly N g) := ⟨hM.region.1, hM.region.2.1, hM.region.2.2.1,
    fun i a b => (hM.region.2.2.2 i a b).trans (by gcongr)⟩
  have hR := Units.regulator_pos L
  have hsum : (∑ ψ ∈ T, (centIdx Z ψ : ℝ)) * (c₁ * Units.regulator L / (X ^ pairs Z.n) ^ 2) ≤
      ∑ ψ ∈ T, mass μ (cls (t ψ)) := by
    rw [sum_mul]
    refine sum_le_sum fun ψ h => le_trans (le_of_eq ?_)
      (hsh _ hreg (irr_fPoly E hF.1) L _ hu.1 hroot ψ _ (ht ψ h).1)
    ring
  calc _ = κ * c₁ / (X ^ pairs Z.n) ^ 2 *
        (cst c₀ (1 / (2 * N)) k (pairs Z.n) * X ^ pairs Z.n / log X ^ k) := by
        rw [cstA]; field_simp
    _ ≤ κ * c₁ / (X ^ pairs Z.n) ^ 2 * (idx u * (classNumber L * Units.regulator L)) := by gcongr
    _ = κ * classNumber L * idx u * (c₁ * Units.regulator L / (X ^ pairs Z.n) ^ 2) := by ring
    _ ≤ _ := by gcongr
    _ ≤ _ := hsum

theorem exists_mass_bound {d : Datum Z} {R : Req Z.n} {N e k : ℕ} {η η₁ κ c₀ c₁ c₂ : ℝ}
    {μ : ℝ → Z.Gamma →₀ ℝ} (hQ : R.Qv = d.primes) (hk : R.k0 = d.k0) (h2 : 2 ∈ R.inert)
    (hF : R.Fits N) (he : Odd e) (hη : η ≤ η₁)
    (hκ : 0 < κ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcl : ClassAt Z.n c₀ k)
    (horb : ∀ᶠ X in atTop, OrbitsAt d R η N e κ X) (hμ : ∀ X g, 0 ≤ μ X g)
    (hsh : ∀ᶠ X in atTop, ShellAt (μ X) η₁ c₁ X)
    (hrt : ∀ᶠ X in atTop, ∀ f, InRegion Z.n η X f →
      ∃ r : Fin Z.n → ℝ, BB.Roots (1 / 4) X r ∧
        castP ℝ f = ∏ i, (Polynomial.X - C (r i)) ∧ ∏ i, r i = 1)
    (hcnt : ∀ᶠ X in atTop, ∃ F : Finset ℤ[X], c₂ * X ^ pairs Z.n ≤ F.card ∧
      ∀ g ∈ F, Member R η N X g ∧ Detected R g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c / log X ^ k ≤ ∑ v ∈ d.Qv, mass (μ X) (d.Good v) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hF.1
  set A := cstA Z.n N k κ c₀ c₁ with hA
  have hA0 : 0 < A := by rw [hA, cstA, cst]; positivity
  refine ⟨c₂ * A, by positivity, ?_⟩
  filter_upwards [hsh, hcnt, horb, hrt, eventually_ge_atTop (2 * (Z.n : ℝ)),
    tendsto_log_atTop.eventually_ge_atTop 1] with X hsh ⟨F, hcard, hmem⟩ horb hrt hX hlX
  have hn5 : (5 : ℝ) ≤ Z.n := by exact_mod_cast Z.five_le
  have hX0 : 0 < X := by linarith
  have key : ∀ g : ℤ[X], ∃ T, g ∈ F → Reps d (fPoly N g) T ∧
      A / (X ^ pairs Z.n * log X ^ k) ≤ ∑ t ∈ T, mass (μ X) (cls t) := fun g => by
    by_cases h : g ∈ F
    · obtain ⟨r, hr, hf, -⟩ := hrt _ (hmem g h).1.region
      obtain ⟨T, hT⟩ := exists_reps hQ hk h2 hF he hη hκ hc₀ hc₁ hcl horb hsh hX hlX (hmem g h).1
        (hmem g h).2 hr hf
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose T hT using key
  calc c₂ * A / log X ^ k = c₂ * X ^ pairs Z.n * (A / (X ^ pairs Z.n * log X ^ k)) := by
        field_simp
    _ ≤ F.card * (A / (X ^ pairs Z.n * log X ^ k)) := by gcongr
    _ ≤ ∑ g ∈ F, ∑ t ∈ T g, mass (μ X) (cls t) := by
        simpa using card_nsmul_le_sum F (fun g => ∑ t ∈ T g, mass (μ X) (cls t)) _
          fun g h => (hT g h).2
    _ ≤ _ := sum_reps_le hF.1 (hμ X) F T (fun g h => (hmem g h).1.deg) fun g h => (hT g h).1

theorem supply (Z : Setup) (hcnt : Count Z.n) (hcl : ClassBound Z.n) (hapi : OrderApi Z)
    (horb : Orbits Z) (hsh : Shell Z) : Supply Z := by
  obtain ⟨c₀, k, hc₀, hcl⟩ := hcl
  obtain ⟨η₁, μ, c₁, hη₁, hc₁, hμ, heq, hsh⟩ := hsh
  obtain ⟨η₀, hη₀, hrt⟩ := BB.exists_roots Z.odd Z.five_le (τ := 1 / 4) (by norm_num) le_rfl
  obtain ⟨η, m, -, hη, hm, hcnt⟩ := hcnt _ (lt_min hη₁ hη₀)
  refine ⟨m, hm, fun d hd => ?_⟩
  obtain ⟨m₀, e, κ, hm₀, hcop, he, hκ, horb⟩ := horb d
  let R := req d hapi.finite_ram m₀ hm₀ hcop
  obtain ⟨N, c₂, hF, hc₂, hcnt⟩ := hcnt R
    ((Finset.card_image_of_injective _ prime_injective).trans hd)
  have ho := horb R η N rfl rfl
    (fun v hv => mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _
      (hapi.finite_ram.mem_toFinset.2 hv))))
    (fun p hp => mem_insert_of_mem (mem_union_right _ hp)) hF (dvd_of_fits rfl rfl rfl hF)
  obtain ⟨c, hc, hmass⟩ := exists_mass_bound (d := d) (R := R) rfl rfl (mem_insert_self _ _) hF he
    (hη.trans (min_le_left _ _)) hκ hc₀ hc₁ hc₂ hcl ho hμ hsh
    (hrt η (hη.trans (min_le_right _ _))) hcnt
  exact noCover_of_mass (Finset.card_pos.1 (by omega)) hμ heq hc hmass

end

end LayerPart.Sup
