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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Detect.Quad

@[expose] public section

set_option linter.all false

/-!
# Chebotarev for multiquadratic extensions

Every consistent Frobenius class of a multiquadratic extension `K(√b₁, …, √b_r)/K` contains
infinitely many primes, even of degree one.
-/

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace GapTheory.QF.Detect

open NumberField Ideal IsDedekindDomain Filter Topology

noncomputable section

open Classical

variable {K : Type} [Field K] [NumberField K]

/-! ### Primes of degree at least two -/

theorem exists_prime_mem (v : Prime' K) {n : ℕ} (hn : n ≠ 0) (h : (n : 𝓞 K) ∈ v.asIdeal) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h)) v.isPrime.ne_top
  | prime p hp => exact ⟨p, hp, h⟩
  | mul a b iha ihb =>
    rw [Nat.cast_mul] at h
    rcases v.isPrime.mem_or_mem h with h | h
    · exact iha (left_ne_zero_of_mul hn) h
    · exact ihb (right_ne_zero_of_mul hn) h

/-- The residue characteristic of `v`. -/
def rchar (v : Prime' K) : ℕ := (absNorm v.asIdeal).minFac

theorem rchar_prime (v : Prime' K) : (rchar v).Prime :=
  Nat.minFac_prime (by have := two_le_absNorm v; omega)

theorem rchar_mem (v : Prime' K) : (rchar v : 𝓞 K) ∈ v.asIdeal ∧
    ∃ f, absNorm v.asIdeal = rchar v ^ f := by
  have hN := two_le_absNorm v
  obtain ⟨p, hp, hpv⟩ := exists_prime_mem v (by omega) (absNorm_mem v.asIdeal)
  have hd : absNorm v.asIdeal ∣ p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← absNorm_span_natCast (S := 𝓞 K)]
    exact absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hpv)
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).1 hd
  have hf0 : f ≠ 0 := by rintro rfl; rw [hf] at hN; simp at hN
  rw [rchar, hf, hp.pow_minFac hf0]
  exact ⟨hpv, f, rfl⟩

theorem prodP_dvd {A : Finset (Prime' K)} {I : Ideal (𝓞 K)} (h : ∀ v ∈ A, v.asIdeal ∣ I) :
    prodP A ∣ I := by
  induction A using Finset.induction_on generalizing I with
  | empty => simp [prodP]
  | insert v A hv ih =>
    obtain ⟨J, rfl⟩ := h v (Finset.mem_insert_self _ _)
    rw [prodP, Finset.prod_insert hv]
    refine mul_dvd_mul_left _ (ih fun w hw => ?_)
    refine ((Prime.dvd_mul w.prime).1 (h w (Finset.mem_insert_of_mem hw))).resolve_left
      fun hd => hv ?_
    rwa [← HeightOneSpectrum.ext (associated_iff_eq.1
      (w.irreducible.associated_of_dvd v.irreducible hd))]

theorem card_rchar_le (F : Finset (Prime' K)) {p : ℕ} (hp : p.Prime) :
    (F.filter fun v => rchar v = p).card ≤ Module.finrank ℤ (𝓞 K) := by
  have hd : prodP (F.filter fun v => rchar v = p) ∣ Ideal.span {(p : 𝓞 K)} := by
    refine prodP_dvd fun w hw => ?_
    rw [Ideal.dvd_span_singleton, ← (Finset.mem_filter.1 hw).2]
    exact (rchar_mem w).1
  have h1 := map_dvd absNorm hd
  rw [absNorm_span_natCast, prodP, map_prod] at h1
  refine (Nat.pow_le_pow_iff_right hp.one_lt).1 (le_trans ?_
    (Nat.le_of_dvd (pow_pos hp.pos _) h1))
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod fun w hw => ?_
  rw [← (Finset.mem_filter.1 hw).2]
  exact Nat.minFac_le (by have := two_le_absNorm w; omega)

/-- The sum of weights over primes of degree at least two is bounded. -/
theorem sum_deg_two_le : ∃ C : ℝ, ∀ s, 1 ≤ s → ∀ F : Finset (Prime' K),
    ∑ v ∈ F, (if (absNorm v.asIdeal).Prime then 0 else 1) * wt s v.asIdeal ≤ C := by
  set n := Module.finrank ℤ (𝓞 K)
  set g : ℕ → ℝ := fun m => ((m : ℝ) ^ 2)⁻¹
  have hg : Summable g := Real.summable_nat_pow_inv.2 one_lt_two
  refine ⟨n * ∑' m, g m, fun s hs F => ?_⟩
  calc _ ≤ ∑ v ∈ F, g (rchar v) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with h
        · simp only [zero_mul, g]; positivity
        obtain ⟨-, f, hf⟩ := rchar_mem v
        have hN := two_le_absNorm v
        have hf2 : 2 ≤ f := by
          by_contra h'
          interval_cases f
          · rw [hf] at hN; simp at hN
          · rw [pow_one] at hf; exact h (hf ▸ rchar_prime v)
        have h2 : (rchar v) ^ 2 ≤ absNorm v.asIdeal :=
          hf ▸ Nat.pow_le_pow_right (rchar_prime v).pos hf2
        rw [one_mul]
        refine (wt_anti one_pos hs _).trans ?_
        rw [wt, Real.rpow_neg_one]
        exact inv_anti₀ (by have := (rchar_prime v).pos; positivity) (by exact_mod_cast h2)
    _ = ∑ p ∈ F.image rchar, ((F.filter (fun v => rchar v = p)).card : ℝ) * g p := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := rchar) (t := F.image rchar)
          fun v hv => Finset.mem_image_of_mem _ hv]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2]
    _ ≤ ∑ p ∈ F.image rchar, (n : ℝ) * g p := Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_rchar_le F (p := p) (by obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hp; exact rchar_prime v)) (by simp only [g]; positivity)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        exact hg.sum_le_tsum _ fun _ _ => by simp only [g]; positivity

/-! ### Frobenius classes -/

variable {ι : Type} [Fintype ι]

/-- The primes `v ∤ 2 ∏ b i` at which `b i` is a square modulo `v` exactly when `ε i`. -/
def FrobClass (b : ι → 𝓞 K) (ε : ι → Bool) : Set (Prime' K) :=
  {v | (2 : 𝓞 K) ∉ v.asIdeal ∧ ∀ i, b i ∉ v.asIdeal ∧ (ResSq v (b i) ↔ ε i = true)}

/-- The signs `ε` respect every relation among the `b i` modulo squares. -/
def Consistent (b : ι → 𝓞 K) (ε : ι → Bool) : Prop :=
  (∀ i, b i ≠ 0) ∧ ∀ T : Finset ι, IsSquare ((∏ i ∈ T, b i : 𝓞 K) : K) →
    Even (T.filter fun i => ε i = false).card

/-- `±1`. -/
def sgn (e : Bool) : ℝ := if e then 1 else -1

theorem prod_sgn (T : Finset ι) (ε : ι → Bool) :
    ∏ i ∈ T, sgn (ε i) = if Even (T.filter fun i => ε i = false).card then 1 else -1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, ih, Finset.filter_insert]
    cases ε i
    · simp only [ite_true, Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.1 h).1),
        Nat.even_add_one]
      split_ifs <;> simp [sgn]
    · simp [sgn]

theorem prod_one_add_chi (b : ι → 𝓞 K) (ε : ι → Bool) (v : Prime' K) :
    ∏ i, (1 + sgn (ε i) * chi v (b i)) =
      if ∀ i, (ResSq v (b i) ↔ ε i = true) then 2 ^ Fintype.card ι else 0 := by
  split_ifs with h
  · rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)) fun i _ => ?_]
    · simp
    · have := h i
      unfold sgn chi
      cases hε : ε i <;> simp_all <;> norm_num
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold sgn chi
    cases hε : ε i <;> simp_all

/-- Every consistent Frobenius class contains infinitely many primes of degree one. -/
theorem frobClass_deg_one_infinite {b : ι → 𝓞 K} {ε : ι → Bool} (hc : Consistent b ε) :
    {v ∈ FrobClass b ε | (absNorm v.asIdeal).Prime}.Infinite := by
  intro hfin
  set r := Fintype.card ι
  -- the expansion
  let c : Finset ι → ℝ := fun T => ∏ i ∈ T, sgn (ε i)
  let main : Finset ι → ℝ := fun T => if IsSquare ((∏ i ∈ T, b i : 𝓞 K) : K) then 1 else 0
  let err : Finset ι → Prime' K → ℝ := fun T v =>
    if IsSquare ((∏ i ∈ T, b i : 𝓞 K) : K) then 0 else c T * chi v (∏ i ∈ T, b i)
  have herr : Bounded fun v => ∑ T, err T v := Bounded.sum _ _ fun T _ => by
    by_cases h : IsSquare ((∏ i ∈ T, b i : 𝓞 K) : K)
    · exact bounded_of_finite Set.finite_empty fun v _ => by simp only [err, ite_eq_left h]
    · exact ((bounded_chi h).smul (c T)).mono fun v => by simp only [err, ite_eq_right h]
  have hmain : (1 : ℝ) ≤ ∑ T, main T := by
    have := Finset.single_le_sum (f := main) (s := Finset.univ)
      (fun T _ => by simp only [main]; split_ifs <;> norm_num) (Finset.mem_univ ∅)
    simpa [main] using this
  have hexp : ∀ v : Prime' K, (∀ i, b i ∉ v.asIdeal) →
      ∏ i, (1 + sgn (ε i) * chi v (b i)) = ∑ T, main T + ∑ T, err T v := by
    intro v hv
    rw [Finset.prod_one_add, ← Finset.sum_add_distrib, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, ← (chi_prod T b fun i _ => hv i).2]
    by_cases h : IsSquare ((∏ i ∈ T, b i : 𝓞 K) : K)
    · simp only [main, err, ite_eq_left h, prod_sgn, ite_eq_left (hc.2 T h), chi,
        ite_eq_left (resSq_of_isSquare h)]; norm_num
    · simp only [main, err, ite_eq_right h, c, zero_add]
  -- bad primes
  have hbad : {v : Prime' K | ¬ ((2 : 𝓞 K) ∉ v.asIdeal ∧ ∀ i, b i ∉ v.asIdeal)}.Finite := by
    refine ((finite_mem (two_ne_zero : (2 : 𝓞 K) ≠ 0)).union
      (Set.finite_iUnion fun i => finite_mem (hc.1 i))).subset fun v hv => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists] at h
    exact hv h
  obtain ⟨C, hC⟩ := herr
  obtain ⟨M, hM, hK⟩ := prime_sum_bounds K
  obtain ⟨D, hD⟩ := sum_deg_two_le (K := K)
  obtain ⟨A₁, hA₁⟩ : ∃ A : Finset (Prime' K), ∀ v, v ∈ A ↔ v ∈ FrobClass b ε ∧ (absNorm v.asIdeal).Prime := ⟨hfin.toFinset, fun v => hfin.mem_toFinset⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A : Finset (Prime' K), ∀ v, v ∈ A ↔ ¬ ((2 : 𝓞 K) ∉ v.asIdeal ∧ ∀ i, b i ∉ v.asIdeal) := ⟨hbad.toFinset, fun v => hbad.mem_toFinset⟩
  set E : ℝ := 2 ^ r * (A₁.card + A₂.card)
  have hE : 0 ≤ E := by positivity
  -- for every `s` and large `F`, the prime sum is bounded
  obtain ⟨s, ⟨F₀, hs⟩, ⟨_, _, F₁, hF₁⟩, (hs1 : 1 < s), hbig⟩ :=
    (hC.and (hK.and ((eventually_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)) (a := 1)).and
      (tendsto_lam.eventually_gt_atTop
      (M + C + E + 2 ^ r * D + (∑ T, main T) * (A₂.card)))))).exists
  set F := F₀ ∪ F₁
  have h1 := (abs_le.1 (hs F Finset.subset_union_left)).1
  have h2 : lam s - M ≤ ∑ v ∈ F, wt s v.asIdeal :=
    hF₁.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      fun _ _ _ => wt_nonneg _ _)
  set m := ∑ T, main T
  have key : ∀ v : Prime' K, m * wt s v.asIdeal + (∑ T, err T v) * wt s v.asIdeal ≤
      (if v ∈ A₁ ∪ A₂ then 2 ^ r else 0) +
      (if v ∈ A₂ then m else 0) +
      2 ^ r * ((if (absNorm v.asIdeal).Prime then 0 else 1) * wt s v.asIdeal) := by
    intro v
    have w0 := wt_nonneg s v.asIdeal
    have w1 : wt s v.asIdeal ≤ 1 := by linarith [wt_le_half hs1.le v]
    have p0 : (0 : ℝ) ≤ 2 ^ r := by positivity
    have d0 : 0 ≤ (2 : ℝ) ^ r * ((if (absNorm v.asIdeal).Prime then 0 else 1) *
        wt s v.asIdeal) := by split_ifs <;> positivity
    rw [← add_mul]
    by_cases hv : v ∈ A₂
    · rw [ite_eq_left (Finset.mem_union_right _ hv), ite_eq_left hv]
      have : m + ∑ T, err T v ≤ m + 2 ^ r := by
        rw [add_le_add_iff_left]
        calc ∑ T, err T v ≤ ∑ _T : Finset ι, (1 : ℝ) := Finset.sum_le_sum fun T _ => by
              simp only [err, c]
              split_ifs
              · norm_num
              · rw [prod_sgn]; unfold chi; split_ifs <;> norm_num
          _ = 2 ^ r := by simp [r]
      nlinarith
    · have hg : (2 : 𝓞 K) ∉ v.asIdeal ∧ ∀ i, b i ∉ v.asIdeal := not_not.1 fun h => hv ((hA₂ v).2 h)
      rw [ite_eq_right hv, ← hexp v hg.2, prod_one_add_chi]
      by_cases hf : v ∈ A₁
      · rw [ite_eq_left (Finset.mem_union_left _ hf)]
        split_ifs <;> nlinarith
      · rw [ite_eq_right (show v ∉ A₁ ∪ A₂ by simp [hf, hv])]
        by_cases hcl : ∀ i, (ResSq v (b i) ↔ ε i = true)
        · have hnp : ¬ (absNorm v.asIdeal).Prime := fun hp =>
            hf ((hA₁ v).2 ⟨⟨hg.1, fun i => ⟨hg.2 i, hcl i⟩⟩, hp⟩)
          rw [ite_eq_left hcl, ite_eq_right hnp]; simp [r]
        · rw [ite_eq_right hcl, zero_mul, zero_add, zero_add]; exact d0
  have h3 := Finset.sum_le_sum (s := F) fun v _ => key v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at h3
  have aux : ∀ (A : Finset (Prime' K)) (x : ℝ), 0 ≤ x →
      ∑ v ∈ F, (if v ∈ A then x else 0) ≤ x * A.card := fun A x hx => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact fun v hv => (Finset.mem_filter.1 hv).2
  have h4 := aux (A₁ ∪ A₂) (2 ^ r) (by positivity)
  have h4' : (2 : ℝ) ^ r * (A₁ ∪ A₂).card ≤ E := by
    simp only [E]; gcongr; exact_mod_cast Finset.card_union_le _ _
  have h5 := aux A₂ m (by linarith)
  have h6 : (2 : ℝ) ^ r * ∑ v ∈ F, (if (absNorm v.asIdeal).Prime then 0 else 1) *
      wt s v.asIdeal ≤ 2 ^ r * D := mul_le_mul_of_nonneg_left (hD s hs1.le F) (by positivity)
  have h7 : 0 ≤ ∑ v ∈ F, wt s v.asIdeal := Finset.sum_nonneg fun _ _ => wt_nonneg _ _
  have h8 : ∑ v ∈ F, wt s v.asIdeal ≤ m * ∑ v ∈ F, wt s v.asIdeal :=
    le_mul_of_one_le_left h7 hmain
  linarith

/-- Every consistent Frobenius class is infinite. -/
theorem frobClass_infinite {b : ι → 𝓞 K} {ε : ι → Bool} (hc : Consistent b ε) :
    (FrobClass b ε).Infinite :=
  Set.Infinite.mono (fun _ h => (h : _ ∈ FrobClass b ε ∧ _).1) (frobClass_deg_one_infinite hc)

/-- A nonsquare of `K` is a nonsquare modulo infinitely many odd primes. -/
theorem infinite_not_resSq {b : 𝓞 K} (hb : ¬ IsSquare (b : K)) :
    {v : Prime' K | Good v b ∧ ¬ ResSq v b}.Infinite := by
  have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  have hc : Consistent (fun _ : Unit => b) (fun _ => false) := by
    refine ⟨fun _ => hb0, fun T hT => ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain rfl : T = {()} := Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨hne, fun _ _ => rfl⟩
      exact absurd (by simpa using hT) hb
  refine Set.Infinite.mono (fun v hv => ?_) (frobClass_infinite hc)
  exact ⟨⟨hv.1, (hv.2 ()).1⟩, fun h => by simpa using (hv.2 ()).2.1 h⟩

end

end GapTheory.QF.Detect
