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

public import QuaternionKernel.Zeta.Det

/-!
# Nodes for the determinant and the resulting bound for a quadratic extension
-/

@[expose] public section

set_option autoImplicit false
set_option linter.all false

namespace QuaternionKernel.Zeta

open NumberField Module Finset Ideal Real

variable {k L : Type*} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

/-- Index of an integral basis. -/
abbrev Idx (k : Type*) [Field k] [NumberField k] := Free.ChooseBasisIndex ℤ (𝓞 k)

/-- The element of `𝓞 k` with coordinates `a`. -/
noncomputable def co {T : ℕ} (a : Idx k → Fin T) : 𝓞 k :=
  comb (RingOfIntegers.basis k) fun i => a i

theorem co_inj {T : ℕ} : Function.Injective (co (k := k) (T := T)) := fun a b h => by
  funext i
  have h1 := repr_comb (integralBasis k) (integralBasis_apply k) (fun i => (a i : ℕ)) i
  have h2 := repr_comb (integralBasis k) (integralBasis_apply k) (fun i => (b i : ℕ)) i
  rw [co, co] at h
  rw [h, h2] at h1
  exact Fin.ext (by exact_mod_cast h1.symm)

variable (k) in
/-- A bound for the size of `co` per unit of `T`. -/
noncomputable def coB : ℝ := Fintype.card (Idx k) * ∑ i, ∑ w, ab w (RingOfIntegers.basis k i)

theorem coB_nonneg : 0 ≤ coB k :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ab_nonneg _ _)

theorem ab_co_le {T : ℕ} (a : Idx k → Fin T) (v : InfinitePlace L) :
    ab v (up (co a)) ≤ T * coB k := by
  change ab (v.comap (algebraMap k L)) (co a) ≤ _
  refine ab_comb_le (fun i w => ?_) (mem_box.2 fun i => (a i).isLt) _
  exact (single_le_sum (f := fun w => ab w (RingOfIntegers.basis k i))
    (fun _ _ => ab_nonneg _ _) (mem_univ w)).trans
    (single_le_sum (f := fun i => ∑ w, ab w (RingOfIntegers.basis k i))
      (fun _ _ => sum_nonneg fun _ _ => ab_nonneg _ _) (mem_univ i))

/-- The least `T` with `R ≤ T ^ n`. -/
theorem exists_side {n R : ℕ} (hn : 0 < n) (hR : 1 ≤ R) :
    ∃ T : ℕ, 1 ≤ T ∧ R ≤ T ^ n ∧ T ^ n ≤ 2 ^ n * R := by
  have hex : ∃ T : ℕ, R ≤ T ^ n := ⟨R, Nat.le_self_pow hn.ne' R⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega, zero_pow hn.ne'] at this; omega
  · rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · exact (Nat.pow_le_pow_left (by omega) n).trans (Nat.le_mul_of_pos_right _ hR)
    · have h1 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      calc _ ≤ (2 * (Nat.find hex - 1)) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (not_le.1 h1).le

namespace Gen

variable (g : Gen k L)

theorem elt_inj {a b a' b' : 𝓞 k} (h : g.elt a b = g.elt a' b') : a = a' ∧ b = b' := by
  have h' := congrArg g.σ h
  rw [σ_elt, σ_elt] at h'
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 L)
  have ha : a = a' := hinj (mul_left_cancel₀ (two_ne_zero (α := 𝓞 L)) (by
    unfold elt at h; change 2 * up a = 2 * up a'; linear_combination h + h'))
  subst ha
  exact ⟨rfl, hinj (mul_right_cancel₀ g.ne (add_left_cancel h))⟩

/-- `q` is inert for the purposes of the determinant. -/
def Inert (q : Ideal (𝓞 k)) : Prop :=
  (absNorm q).Prime ∧ Prime (ext' (L := L) q) ∧ (absNorm q : 𝓞 L) ∈ ext' q ∧
    ∀ a b : 𝓞 k, g.elt a b ^ absNorm q - g.σ (g.elt a b) ∈ ext' q

theorem finrank_eq' (g : Gen k L) : finrank ℚ L = finrank ℚ k * 2 := by
  rw [← finrank_mul_finrank ℚ k L, g.deg]

end Gen

/-- The factor in the size of the nodes. -/
noncomputable def nodeV (k : Type*) [Field k] [NumberField k] (W : ℝ) : ℝ := (coB k + 1) * (W + 1)

/-- The additive term in the inert mass bound. -/
noncomputable def inertC (k : Type*) [Field k] [NumberField k] (W : ℝ) : ℝ :=
  (finrank ℚ k * 2 : ℕ) * log (2 * nodeV k W) + detC (finrank ℚ k) (finrank ℚ k * 2)

/-- The threshold above which the determinant method applies. -/
noncomputable def inertR (k : Type*) [Field k] [NumberField k] (W : ℝ) : ℝ :=
  3200 * (finrank ℚ k * 2 : ℕ) + (4 * nodeV k W) ^ (finrank ℚ k * 2)

theorem one_le_nodeV {W : ℝ} (hW : 0 ≤ W) : 1 ≤ nodeV k W :=
  one_le_mul_of_one_le_of_one_le (by linarith [coB_nonneg (k := k)]) (by linarith)

/-- **Inert mass bound for `L / k`.** -/
theorem Gen.inert_le (g : Gen k L) {W : ℝ} (hW0 : 0 ≤ W) (hW : ∀ v, ab v g.ω ≤ W)
    {q₀ : Ideal (𝓞 k)} (hq₀ : Prime q₀) (hi₀ : g.Inert q₀)
    (hR : inertR k W ≤ absNorm q₀) (P : Finset (Ideal (𝓞 k)))
    (hP : ∀ q ∈ P, Prime q ∧ absNorm q ≤ absNorm q₀ ∧ g.Inert q) :
    mass k P ≤ 13 / 20 * log (absNorm q₀) + inertC k W := by
  have hn := g.finrank_eq'
  have hV := one_le_nodeV (k := k) hW0
  unfold inertR at hR
  unfold inertC
  rw [← hn] at hR ⊢
  obtain ⟨hp₀, hQ₀, hm₀, hf₀⟩ := hi₀
  have hNQ : N (ext' (L := L) q₀) = (absNorm q₀ : ℝ) ^ 2 := by rw [N, g.absNorm_ext]; simp
  generalize absNorm q₀ = R at *
  generalize hV' : nodeV k W = V at *
  set n := finrank ℚ L with hn'
  have hn0 : 0 < n := finrank_pos
  have hpow0 : (0 : ℝ) ≤ (4 * V) ^ n := by positivity
  have hR1 : 3200 * n ≤ R := by exact_mod_cast (show (3200 * n : ℝ) ≤ R by linarith)
  have hR2 : (4 * V) ^ n < R := by
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    linarith
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_side hn0 hp₀.pos
  let x : (Idx k → Fin T) × (Idx k → Fin T) → 𝓞 L := fun i => g.elt (co i.1) (co i.2)
  let w : (Idx k → Fin T) × (Idx k → Fin T) → 𝓞 L := fun i => g.σ (x i)
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hU1 : (1 : ℝ) ≤ T * V := one_le_mul_of_one_le_of_one_le hT1' hV
  have hbd : ∀ i : (Idx k → Fin T) × (Idx k → Fin T), ∀ v,
      ab v (up (co i.1)) + ab v (up (co i.2) * g.ω) ≤ T * V := fun i v => by
    rw [ab_mul, ← hV', nodeV]
    have a1 := ab_co_le i.1 v
    have a2 := mul_le_mul (ab_co_le i.2 v) (hW v) (ab_nonneg _ _)
      (mul_nonneg (Nat.cast_nonneg _) coB_nonneg)
    have a3 : (T : ℝ) * coB k + T * coB k * W ≤ T * ((coB k + 1) * (W + 1)) := by
      have : coB k * (W + 1) ≤ (coB k + 1) * (W + 1) := by nlinarith
      nlinarith
    linarith
  have hx : ∀ i v, ab v (x i) ≤ T * V := fun i v => (ab_add_le v _ _).trans (hbd i v)
  have hw : ∀ i v, ab v (w i) ≤ T * V := fun i v => by
    simp only [w, x, Gen.σ_elt]; exact (ab_sub_le v _ _).trans (hbd i v)
  have hcard : R ≤ Fintype.card ((Idx k → Fin T) × (Idx k → Fin T)) := by
    have : Fintype.card (Idx k) = finrank ℚ k := by
      rw [← RingOfIntegers.rank, finrank_eq_card_chooseBasisIndex]
    simpa [this, hn, pow_mul, sq] using hT2
  have hUn : ((T : ℝ) * V) ^ n ≤ (2 * V) ^ n * R := by
    have : (T : ℝ) ^ n ≤ 2 ^ n * R := by exact_mod_cast hT3
    rw [mul_pow, mul_pow, mul_right_comm]
    gcongr
  have hSR : Sof n R ≤ R := Nat.div_le_self _ _
  obtain ⟨f, hf⟩ := exists_minor_ne_zero (x := x) (w := w) hp₀ hSR hcard hQ₀ hm₀
    (fun i => hf₀ _ _) fun i j hij => by
      by_contra hne
      have hne' : x i - x j ≠ 0 := fun h => hne (by
        obtain ⟨e1, e2⟩ := g.elt_inj (sub_eq_zero.1 h)
        exact Prod.ext (co_inj e1) (co_inj e2))
      have h1 : N (ext' (L := L) q₀) ≤ nm (x i - x j) :=
        N_le_of_dvd (by simpa using hne') (dvd_span_singleton.2 hij)
      have h2 : nm (x i - x j) ≤ (2 * (T * V)) ^ n := nm_le_pow fun v =>
        (ab_sub_le v _ _).trans (by linarith [hx i v, hx j v])
      rw [hNQ] at h1
      have h3 : (2 * ((T : ℝ) * V)) ^ n ≤ (4 * V) ^ n * R := by
        rw [mul_pow, show (4 : ℝ) * V = 2 * (2 * V) by ring, mul_pow (2 : ℝ), mul_assoc]
        gcongr
      have hR0 : (0 : ℝ) < R := by exact_mod_cast hp₀.pos
      nlinarith
  have := inert_mass_le g hU1 hx hw hR1 hf P fun q hq =>
    ⟨(hP q hq).1, (hP q hq).2.1, (hP q hq).2.2.2.1, (hP q hq).2.2.2.2.1, fun _ => (hP q hq).2.2.2.2.2 _ _⟩
  have hlog : (n : ℝ) * log (T * V) ≤ n * log (2 * V) + log R := by
    rw [← log_pow, ← log_pow, ← log_mul (by positivity) (by exact_mod_cast hp₀.ne_zero)]
    exact log_le_log (by positivity) hUn
  have : 0 ≤ (n : ℝ) * log (2 * V) := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith))
  linarith

open Classical in
/-- Primes of `k` that are not inert give primes of `L` of the same norm, up to bounded mass. -/
theorem Gen.exists_split (g : Gen k L) (P : Finset (Ideal (𝓞 k))) (hP : ∀ q ∈ P, Prime q) :
    ∃ Sp : Finset (Ideal (𝓞 L)), (∀ Q ∈ Sp, Prime Q ∧ ∃ q ∈ P, ¬ g.Inert q ∧ N Q = N q) ∧
      mass k P ≤ mass L Sp + mass k (P.filter g.Inert) + finrank ℚ k +
        log (nm (2 * g.ω)) := by
  let P' := P.filter fun q => ¬ g.Inert q ∧ (absNorm q).Prime
  have hP' : ∀ q ∈ P', q ∈ P ∧ ¬ g.Inert q ∧ (absNorm q).Prime := fun q hq => mem_filter.1 hq
  choose! Q hQ using fun q (hq : q ∈ P') => g.split_or_inert (hP q (hP' q hq).1) (hP' q hq).2.2
  have hinj : Set.InjOn Q P' := fun a ha b hb hab => by
    have := isMaximal_of_prime (hP a (hP' a ha).1)
    have := isMaximal_of_prime (hP b (hP' b hb).1)
    have hne := (isPrime_of_prime (hQ a ha).1).ne_top
    have l1 : (Q a).LiesOver a := (liesOver_iff_dvd_map hne).2 (hQ a ha).2.1
    have l2 : (Q a).LiesOver b := (liesOver_iff_dvd_map hne).2 (hab ▸ (hQ b hb).2.1)
    exact (over_def (Q a) a).trans (over_def (Q a) b).symm
  let B := P'.filter fun q => 2 * g.ω ∈ Q q
  let G := P'.filter fun q => ¬ 2 * g.ω ∈ Q q
  have hG : ∀ q ∈ G, absNorm (Q q) = absNorm q := fun q hq => by
    obtain ⟨hq, h2⟩ := mem_filter.1 hq
    rcases (hQ q hq).2.2 with h | h | ⟨e, h⟩
    · exact absurd h h2
    · exact h
    · exact absurd ⟨(hP' q hq).2.2, e ▸ (hQ q hq).1, e ▸ h⟩ (hP' q hq).2.1
  refine ⟨G.image Q, fun R hR => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hR
    have hq' := (mem_filter.1 hq).1
    exact ⟨(hQ q hq').1, q, (hP' q hq').1, (hP' q hq').2.1, by rw [N, N, hG q hq]⟩
  have e1 : mass L (G.image Q) = mass k G := by
    rw [mass, sum_image (hinj.mono (filter_subset _ _))]
    exact sum_congr rfl fun q hq => by rw [N, N, hG q hq]
  have hI : span {2 * g.ω} ≠ ⊥ := by simpa using g.two_mul_ne
  have e2 : mass k B ≤ log (nm (2 * g.ω)) := by
    refine le_trans (sum_le_sum fun q hq => ?_) (sum_log_le_of_pow_dvd B Q (fun _ => 1) hI
      (hinj.mono (filter_subset _ _)) fun q hq => ⟨(hQ q (mem_filter.1 hq).1).1, by
        rw [pow_one]; exact dvd_span_singleton.2 (mem_filter.1 hq).2⟩)
    obtain ⟨hq, -⟩ := mem_filter.1 hq
    have hq' := hP q (hP' q hq).1
    have hle : N q ≤ N (Q q) := by
      have hp := (hP' q hq).2.2
      obtain ⟨f, -, he⟩ := (Nat.dvd_prime_pow hp).1
        (g.absNorm_ext q ▸ map_dvd absNorm (hQ q hq).2.1)
      have h2 := two_le_N (hQ q hq).1
      unfold N at h2 ⊢
      rw [he] at h2 ⊢
      rcases Nat.eq_zero_or_pos f with rfl | hf0
      · norm_num at h2
      · exact_mod_cast Nat.le_self_pow hf0.ne' _
    rw [Nat.cast_one, one_mul]
    exact (div_le_self (log_N_nonneg q) (one_le_N hq'.ne_zero)).trans
      (log_le_log (N_pos hq'.ne_zero) hle)
  have e3 : mass k (P.filter fun q => ¬ (absNorm q).Prime) ≤ finrank ℚ k :=
    mass_nonprime_le fun q hq => ⟨hP q (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩
  have e4 : mass k P ≤ mass k G + mass k (P.filter g.Inert) +
      mass k (P.filter fun q => ¬ (absNorm q).Prime) + mass k B := by
    simp only [mass, G, B, P', sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have : 0 ≤ log (N q) / N q := div_nonneg (log_N_nonneg q) (N_nonneg q)
    split_ifs <;> simp_all
  linarith

end QuaternionKernel.Zeta
