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

public import QuaternionKernel.Trees.Place
public import QuaternionKernel.Defs.Completion

/-!
# Arithmetic at a finite set of places

Additive valuations, simultaneous approximation by global integers, integers of prescribed
valuations, and generators of principal products of prime powers.
-/

@[expose] public section

namespace QuaternionKernel.Trees

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] (v : Place k)

/-! ### Additive valuations -/

theorem valuation_ne {x : k} (hx : x ≠ 0) : v.valuation k x ≠ 0 := (Valuation.ne_zero_iff _).2 hx

theorem valuation_eq {x : k} (hx : x ≠ 0) : v.valuation k x = WithZero.exp (-ordv v x) := by
  rw [ordv, neg_neg, WithZero.exp_log (valuation_ne v hx)]

theorem ordv_of_valuation {x : k} {n : ℤ} (h : v.valuation k x = WithZero.exp n) :
    x ≠ 0 ∧ ordv v x = -n := by
  refine ⟨?_, by rw [ordv, h, WithZero.log_exp]⟩
  rintro rfl
  rw [map_zero] at h; exact WithZero.exp_ne_zero h.symm

theorem ordv_mul {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) : ordv v (x * y) = ordv v x + ordv v y := by
  rw [ordv, ordv, ordv, map_mul, WithZero.log_mul (valuation_ne v hx) (valuation_ne v hy)]; ring

theorem ordv_inv (x : k) : ordv v x⁻¹ = -ordv v x := by simp [ordv]

theorem ordv_div {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) : ordv v (x / y) = ordv v x - ordv v y := by
  rw [div_eq_mul_inv, ordv_mul v hx (inv_ne_zero hy), ordv_inv]; ring

theorem ordv_pow (x : k) (n : ℕ) : ordv v (x ^ n) = n * ordv v x := by simp [ordv]

theorem ordv_zpow (x : k) (n : ℤ) : ordv v (x ^ n) = n * ordv v x := by simp [ordv]

@[simp] theorem ordv_one : ordv v (1 : k) = 0 := by simp [ordv]

theorem valuation_le_iff {x : k} (hx : x ≠ 0) (n : ℤ) :
    v.valuation k x ≤ WithZero.exp n ↔ -n ≤ ordv v x := by
  rw [valuation_eq v hx, WithZero.exp_le_exp]; omega

theorem valuation_le_one_iff (x : k) : v.valuation k x ≤ 1 ↔ 0 ≤ ordv v x := by
  by_cases hx : x = 0
  · simp [hx, ordv]
  · rw [← WithZero.exp_zero, valuation_le_iff v hx, neg_zero]

theorem bd_emb (n : ℤ) (x : k) : Bd n (emb v x) ↔ v.valuation k x ≤ WithZero.exp n := by
  rw [Bd, val_completion, valued_emb]

theorem coe_ne {r : 𝓞 k} (hr : r ≠ 0) : (r : k) ≠ 0 := by exact_mod_cast hr

theorem ordv_nonneg (r : 𝓞 k) : 0 ≤ ordv v (r : k) :=
  (valuation_le_one_iff v _).1 (v.valuation_le_one r)

theorem ordv_eq_zero_iff {r : 𝓞 k} (hr : r ≠ 0) : ordv v (r : k) = 0 ↔ r ∉ v.asIdeal := by
  rw [← v.valuation_eq_one_iff_notMem (K := k), valuation_eq v (coe_ne hr),
    WithZero.exp_eq_one, neg_eq_zero]

theorem le_ordv_iff {r : 𝓞 k} (hr : r ≠ 0) (n : ℕ) :
    (n : ℤ) ≤ ordv v (r : k) ↔ r ∈ v.asIdeal ^ n := by
  rw [← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := k),
    valuation_le_iff v (coe_ne hr), neg_neg]

theorem bd_emb_int (r : 𝓞 k) : Bd 0 (emb v (r : k)) :=
  bd_zero_iff.2 (by rw [val_completion, valued_emb_int]; exact v.intValuation_le_one r)

theorem bd_of_mem_pow {r : 𝓞 k} {n : ℕ} (h : r ∈ v.asIdeal ^ n) : Bd (-n) (emb v (r : k)) := by
  rw [Bd, val_completion, valued_emb_int]; exact (intValuation_le_pow_iff_mem v r n).2 h

theorem mem_pow_of_bd {r : 𝓞 k} {n : ℕ} (h : Bd (-n) (emb v (r : k))) : r ∈ v.asIdeal ^ n := by
  rw [Bd, val_completion, valued_emb_int] at h; exact (intValuation_le_pow_iff_mem v r n).1 h

theorem ordv_unifInt : ordv v (unifInt v : k) = 1 :=
  (ordv_of_valuation v (n := -1) (by rw [valuation_of_algebraMap, intValuation_unifInt])).2

/-! ### Simultaneous approximation -/

variable (W : Finset (Place k))

theorem exists_crt (e : Place k → ℕ) (x : W → 𝓞 k) :
    ∃ y : 𝓞 k, ∀ i : W, y - x i ∈ i.1.asIdeal ^ e i :=
  let ⟨y, hy⟩ := exists_forall_sub_mem_ideal (s := W) (·.asIdeal) e (fun v _ => v.prime)
    (fun _ _ _ _ h h' => h (HeightOneSpectrum.ext h')) x
  ⟨y, fun i => hy i i.2⟩

/-- One global integer approximates given local integers at all places of `W`. -/
theorem exists_int_approx (x : ∀ i : W, Kv i.1) (hx : ∀ i, Bd 0 (x i)) (n : W → ℤ) :
    ∃ y : 𝓞 k, ∀ i : W, Bd (n i) (emb i.1 (y : k) - x i) := by
  classical
  choose a ha using fun i : W => exists_int_close i.1 (bd_zero_iff.1 (hx i)) (n i)
  obtain ⟨y, hy⟩ := exists_crt W (fun v => if h : v ∈ W then (-n ⟨v, h⟩).toNat else 0) a
  refine ⟨y, fun i => ?_⟩
  have h1 := bd_of_mem_pow i.1 (hy i)
  rw [dite_eq_left i.2] at h1
  simp only [map_sub] at h1
  rw [← sub_add_sub_cancel _ (emb i.1 (a i : k))]
  exact (h1.mono (neg_le.2 (Int.self_le_toNat (-n i)))).add (ha i)

/-- A global integer with prescribed valuations at the places of `W`. -/
theorem exists_int_ordv (m : W → ℕ) : ∃ y : 𝓞 k, y ≠ 0 ∧ ∀ i : W, ordv i.1 (y : k) = m i := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨⟨v₀, hv₀⟩⟩
  · exact ⟨1, one_ne_zero, fun i => absurd i.2 (Finset.notMem_empty _)⟩
  obtain ⟨y, hy⟩ := exists_int_approx W (fun i => unif (Kv i.1) ^ m i)
    (fun i => (bd_iff (pow_ne_zero _ unif_ne)).2 (by rw [ex_pow, ex_unif]; omega))
    fun i => -(m i : ℤ) - 1
  have key : ∀ i : W, (y : k) ≠ 0 ∧ ordv i.1 (y : k) = m i := fun i => by
    have hc : unif (Kv i.1) ^ m i ≠ 0 := pow_ne_zero _ unif_ne
    have hlt : val (emb i.1 (y : k) - unif (Kv i.1) ^ m i) < val (unif (Kv i.1) ^ m i) := by
      refine lt_of_le_of_lt (hy i) ?_
      rw [val_eq_ex hc, ex_pow, ex_unif, WithZero.exp_lt_exp]; omega
    have := Valuation.map_eq_of_sub_lt _ hlt
    rw [val_completion, valued_emb, val_eq_ex hc, ex_pow, ex_unif] at this
    obtain ⟨h0, h1⟩ := ordv_of_valuation i.1 this
    exact ⟨h0, by rw [h1]; ring⟩
  exact ⟨y, fun h => (key ⟨v₀, hv₀⟩).1 (by simp [h]), fun i => (key i).2⟩

/-! ### Principal prime powers -/

theorem exists_gen : ∃ s : 𝓞 k, Ideal.span {s} = v.asIdeal ^ classNumber k := by
  have hm : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 k)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have : ClassGroup.mk0 (⟨_, hm⟩ ^ classNumber k : nonZeroDivisors (Ideal (𝓞 k))) = 1 := by
    rw [map_pow, classNumber, pow_card_eq_one]
  obtain ⟨s, hs⟩ := (ClassGroup.mk0_eq_one_iff _).1 this
  exact ⟨s, hs.symm⟩

/-- A generator of `v ^ |Cl(k)|`. -/
def gen : 𝓞 k := (exists_gen v).choose

theorem span_gen : Ideal.span {gen v} = v.asIdeal ^ classNumber k := (exists_gen v).choose_spec

theorem classNumber_ne : classNumber k ≠ 0 := (classNumber_pos k).ne'

theorem gen_ne : gen v ≠ 0 := fun h =>
  pow_ne_zero (classNumber k) v.ne_bot (by rw [← span_gen, h]; simp)

theorem ordv_gen : ordv v (gen v : k) = classNumber k := by
  have h1 : (classNumber k : ℤ) ≤ ordv v (gen v : k) :=
    (le_ordv_iff v (gen_ne v) _).2 (by rw [← span_gen]; exact Ideal.mem_span_singleton_self _)
  have h2 : ¬ ((classNumber k + 1 : ℕ) : ℤ) ≤ ordv v (gen v : k) := by
    rw [le_ordv_iff v (gen_ne v), ← Ideal.dvd_span_singleton, span_gen, pow_succ]
    intro hd
    rw [← mul_one (v.asIdeal ^ classNumber k), mul_assoc, one_mul,
      mul_dvd_mul_iff_left (pow_ne_zero _ v.ne_bot)] at hd
    exact v.prime.not_dvd_one hd
  omega

theorem ordv_gen_ne {w : Place k} (h : w ≠ v) : ordv w (gen v : k) = 0 := by
  refine (ordv_eq_zero_iff w (gen_ne v)).2 fun hw => h ?_
  have : v.asIdeal ^ classNumber k ≤ w.asIdeal :=
    span_gen v ▸ (Ideal.span_singleton_le_iff_mem _).2 hw
  exact (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (w.isPrime.le_of_pow_le this))).symm

theorem supp_gen {W : Set (Place k)} (hv : v ∈ W) : Supp W (gen v) :=
  ⟨gen_ne v, fun w hw => by
    by_contra h
    exact (ordv_eq_zero_iff w (gen_ne v)).1 (ordv_gen_ne v fun e : w = v => h (e ▸ hv)) hw⟩

theorem supp_pow' {W : Set (Place k)} {s : 𝓞 k} (hs : Supp W s) (n : ℕ) : Supp W (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact supp_one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

/-- `∏_{v ∈ W} gen v ^ e v`. -/
def gens (e : W → ℕ) : 𝓞 k := ∏ i : W, gen i.1 ^ e i

theorem supp_gens (e : W → ℕ) : Supp (W : Set (Place k)) (gens W e) :=
  Finset.prod_induction _ (Supp _) (fun _ _ => Supp.mul) supp_one
    fun i _ => supp_pow' (supp_gen i.1 i.2) _

theorem ordv_prod {ι : Type} (s : Finset ι) (f : ι → k) (hf : ∀ i ∈ s, f i ≠ 0) :
    ordv v (∏ i ∈ s, f i) = ∑ i ∈ s, ordv v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      ordv_mul v (hf i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.2 hs), ih hs]

theorem coe_gens (e : W → ℕ) : (gens W e : k) = ∏ i : W, (gen i.1 : k) ^ e i := by
  simp [gens]

theorem ordv_gens (e : W → ℕ) (i : W) : ordv i.1 (gens W e : k) = classNumber k * e i := by
  rw [coe_gens, ordv_prod _ _ _ fun j _ => pow_ne_zero _ (coe_ne (gen_ne _)),
    Finset.sum_eq_single i]
  · rw [ordv_pow, ordv_gen, mul_comm]
  · intro j _ hj
    rw [ordv_pow, ordv_gen_ne j.1 fun h => hj (Subtype.ext h.symm), mul_zero]
  · simp

/-- `∏_{v ∈ W} v ^ e v`. -/
def ppow (e : W → ℕ) : Ideal (𝓞 k) := ∏ i : W, i.1.asIdeal ^ e i

theorem span_gens (e : W → ℕ) :
    Ideal.span {gens W e} = ppow W fun i => classNumber k * e i := by
  rw [gens, ppow, ← Ideal.prod_span_singleton]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Ideal.span_singleton_pow, span_gen, pow_mul]

theorem absNorm_ppow (e : W → ℕ) :
    Ideal.absNorm (ppow W e) = ∏ i : W, Ideal.absNorm i.1.asIdeal ^ e i := by
  simp [ppow, map_prod]

/-- A generator of `∏ v ^ e v` when every exponent is a multiple of the class number. -/
theorem exists_supp_ordv (e : W → ℕ) (he : ∀ i, classNumber k ∣ e i) :
    ∃ A : 𝓞 k, Supp (W : Set (Place k)) A ∧ Ideal.span {A} = ppow W e ∧
      ∀ i : W, ordv i.1 (A : k) = e i := by
  have h : ∀ i, classNumber k * (e i / classNumber k) = e i := fun i => Nat.mul_div_cancel' (he i)
  refine ⟨gens W fun i => e i / classNumber k, supp_gens W _, ?_, fun i => ?_⟩
  · rw [span_gens]; simp only [h]
  · rw [ordv_gens]; exact_mod_cast h i

/-- An integer supported on `W` with valuations at least `m`. -/
theorem exists_supp_ge (m : W → ℤ) :
    ∃ s : 𝓞 k, Supp (W : Set (Place k)) s ∧ ∀ i : W, m i ≤ ordv i.1 (s : k) := by
  refine ⟨gens W fun i => (m i).toNat, supp_gens W _, fun i => ?_⟩
  rw [ordv_gens]
  have h1 : (1 : ℤ) ≤ classNumber k := by exact_mod_cast classNumber_pos k
  have := le_mul_of_one_le_left (Int.natCast_nonneg (m i).toNat) h1
  omega

theorem valuation_supp {W : Set (Place k)} {s : 𝓞 k} (hs : Supp W s) (hv : v ∉ W) :
    v.valuation k (s : k) = 1 :=
  (v.valuation_eq_one_iff_notMem (K := k)).2 fun h => hv (hs.2 v h)

/-- `c` is an `S`-unit for `S = W`. -/
def UnitOff (c : k) : Prop := c ≠ 0 ∧ ∀ v : Place k, v ∉ W → v.valuation k c = 1

theorem UnitOff_gens (e : W → ℕ) : UnitOff W (gens W e : k) :=
  ⟨coe_ne (supp_gens W e).1, fun v hv => valuation_supp v (supp_gens W e) hv⟩

/-- An `S`-unit whose valuations at the places of `W` lie in `[m i, m i + |Cl|)`. -/
theorem exists_unitOff (m : W → ℤ) :
    ∃ c : k, UnitOff W c ∧ ∀ i : W, m i ≤ ordv i.1 c ∧ ordv i.1 c < m i + classNumber k := by
  have hh : (0 : ℤ) < classNumber k := by exact_mod_cast classNumber_pos k
  let t : W → ℤ := fun i => -((-m i) / classNumber k)
  let e₁ : W → ℕ := fun i => (t i).toNat
  let e₂ : W → ℕ := fun i => (-t i).toNat
  have h1 := UnitOff_gens W e₁
  have h2 := UnitOff_gens W e₂
  refine ⟨(gens W e₁ : k) / gens W e₂, ⟨div_ne_zero h1.1 h2.1, fun v hv => ?_⟩, fun i => ?_⟩
  · rw [map_div₀, h1.2 v hv, h2.2 v hv, div_one]
  · rw [ordv_div _ h1.1 h2.1, ordv_gens, ordv_gens, ← mul_sub]
    have ht : (e₁ i : ℤ) - e₂ i = t i := by simp only [e₁, e₂]; omega
    rw [ht]
    have a1 := Int.mul_ediv_add_emod (-m i) (classNumber k)
    have a2 := Int.emod_nonneg (-m i) hh.ne'
    have a3 := Int.emod_lt_of_pos (-m i) hh
    simp only [t, mul_neg]
    omega

end

end QuaternionKernel.Trees
