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

public import OddDegreeKernel.Metaplectic.Kill
public import OddDegreeKernel.Orders.Diag
public import OddDegreeKernel.Sieve.Roots
public import TauCeti.NumberTheory.LocalField.Teichmuller
import all OddDegreeKernel.Metaplectic.Kill
import all OddDegreeKernel.Orders.Diag

/-!
# Polynomials with prescribed local behaviour

A monic `f ∈ ℤ[X]` of degree `n`, irreducible modulo the primes in `I`, with `n` distinct roots
in `ℚ_v` for `v ∈ T` and `n` distinct real roots. It is `∏ (X - λ i)` plus a bounded
perturbation divisible by a high power of the primes in `T`; the local roots come from
Hensel's lemma after rescaling.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace CoverPart

open Polynomial Finset WithZero
open OddDegreeKernel Inputs LayerPart.Ord
open LayerPart.Dg (prodX monic_prodX natDegree_prodX eval_prodX map_prodX prodX_eq)

variable {n : ℕ}

/-! ### Basic facts -/

/-- `f` has `n` distinct roots in `F`. -/
def HasRoots (n : ℕ) (F : Type) [CommRing F] (f : ℤ[X]) : Prop :=
  ∃ r : Fin n → F, Function.Injective r ∧ castP F f = prodX univ r

theorem HasRoots.splits {F : Type} [Field F] {f : ℤ[X]} (h : HasRoots n F f) :
    (castP F f).Splits := by
  obtain ⟨r, -, e⟩ := h
  rw [e]; exact Splits.prod fun _ _ => Splits.X_sub_C _

theorem eq_prodX {F : Type} [Field F] {f : F[X]} (hm : f.Monic) (hd : f.natDegree = n)
    {r : Fin n → F} (hr : Function.Injective r) (h : ∀ i, f.eval (r i) = 0) :
    f = prodX univ r :=
  eq_of_monic_of_dvd_of_natDegree_le (monic_prodX univ r) hm
    (prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hr).set_pairwise _)
      fun i _ => dvd_iff_isRoot.2 (h i))
    (by rw [natDegree_prodX, hd, card_univ, Fintype.card_fin])

theorem castQ_castP' {R : Type} [CommRing R] [Algebra ℚ R] (f : ℤ[X]) :
    castQ R (castP ℚ f) = castP R f := LayerPart.Dg.castQ_castP f

theorem deg_castP {R : Type} [CommRing R] [Nontrivial R] {f : ℤ[X]} (hf : f.Monic) :
    (castP R f).natDegree = f.natDegree := hf.natDegree_map _

theorem irrQ {g : ℤ[X]} (hg : g.Monic) {p : ℕ} [Fact p.Prime] (h : InertMod p g) :
    Irreducible (castP ℚ g) := by
  rw [castP, ← algebraMap_int_eq, ← hg.irreducible_iff_irreducible_map_fraction_map]
  exact hg.irreducible_of_irreducible_map _ _ h

/-- A monic polynomial irreducible modulo `v` is irreducible over `K_v`. -/
theorem irr_loc {v : Place} {g : ℤ[X]} (hg : g.Monic) (h : InertMod v.prime g) :
    Irreducible (castQ (Kv v) (castP ℚ g)) := by
  have := Fact.mk (prime_prime v)
  let φ := ZMod.castHom (ringChar.dvd (LayerPart.Dg.prime_res v))
    (IsLocalRing.ResidueField (Zv v))
  have hs : Function.Surjective φ := fun a ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨z, hz⟩ := exists_zint_near (vdeep_coe a) 1
    refine ⟨z, ?_⟩
    rw [map_intCast, ← map_intCast (IsLocalRing.residue (Zv v)), eq_comm, ← sub_eq_zero,
      ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maxIdeal_Zv]
    simpa using hz
  let e := Polynomial.mapEquiv (RingEquiv.ofBijective φ ⟨φ.injective, hs⟩)
  have h1 : Irreducible (e (castP (ZMod v.prime) g)) := (MulEquiv.irreducible_iff e).2 h
  have h2 : e (castP (ZMod v.prime) g) =
      (g.map (Int.castRingHom (Zv v))).map (IsLocalRing.residue (Zv v)) := by
    change (g.map _).map φ = _
    rw [Polynomial.map_map, Polynomial.map_map, RingHom.ext_int (φ.comp _)]
  rw [h2] at h1
  have hm := hg.map (Int.castRingHom (Zv v))
  have h3 := (hm.irreducible_iff_irreducible_map_fraction_map (K := Kv v)).1
    (hm.irreducible_of_irreducible_map _ _ h1)
  rw [Polynomial.map_map] at h3
  rw [castQ, castP, Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ (Kv v)).comp _)]
  exact h3

/-- A monic irreducible polynomial of degree `n` over `𝔽_p`, lifted to `ℤ`. -/
theorem exists_inertZ (hn : n ≠ 0) (p : ℕ) [Fact p.Prime] :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = n ∧ InertMod p f := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod p) (GaloisField p n)
  have hi : IsIntegral (ZMod p) α := .of_finite _ _
  have hd : (minpoly (ZMod p) α).natDegree = n := by
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 hα, GaloisField.finrank p hn]
  obtain ⟨G, hG, hGd, hGm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) _)
    (minpoly.monic hi)
  exact ⟨G, hGm, hGd.trans hd, by rw [InertMod, castP, hG]; exact minpoly.irreducible hi⟩

/-! ### Roots of unity -/

theorem exists_mu {v : Place} {q : ℕ} (hd : q ∣ v.prime - 1) : ∃ ζ : Kv v, IsPrimitiveRoot ζ q := by
  obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_natCard_residueField_sub_one (Kv v)
  rw [IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm,
    asIdeal_eq, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank,
    Module.finrank_self, pow_one] at hζ
  have hn := Nat.sub_pos_of_lt (prime_prime v).one_lt
  obtain ⟨d, e⟩ := hd
  exact ⟨_, hζ.pow hn (e.trans (mul_comm q d))⟩

/-! ### Local roots by rescaling -/

/-- The derivative of `∏ (X - c j)` at `c i`. -/
def dd (c : Fin n → ℤ) (i : Fin n) : ℤ := ∏ j ∈ univ.erase i, (c i - c j)

/-- The rescaled polynomial around `c i`. -/
theorem exists_resc (c : Fin n → ℤ) (i : Fin n) {δ u w : ℤ} (g : ℤ[X]) (hd : dd c i = δ * u) :
    ∃ Q : ℤ[X], (prodX univ c + C (δ ^ 2 * w) * g).comp (C (c i) + C δ * X) = C (δ ^ 2) * Q ∧
      w ∣ Q.eval 0 ∧ w ∣ Q.derivative.eval 0 - u := by
  let R : ℤ[X] := ∏ j ∈ univ.erase i, (X + C (c i - c j))
  have hR : R.coeff 0 = δ * u := by
    rw [coeff_zero_eq_eval_zero, ← hd, dd]; simp [R, eval_prod]
  let s : ℤ[X] := C (c i) + C δ * X
  let G := g.comp s
  let H := R.divX.comp (C δ * X)
  have hP : (prodX univ c).comp s = C δ * X * (C δ * X * H + C (δ * u)) := by
    have : (prodX (univ.erase i) c).comp s = R.comp (C δ * X) := by
      simp only [prodX, R, Polynomial.prod_comp, sub_comp, X_comp, C_comp, add_comp, s]
      refine prod_congr rfl fun j _ => ?_
      rw [C_sub]; ring
    rw [prodX_eq c i, mul_comp, this]
    conv_lhs => rw [← X_mul_divX_add R, hR]
    simp only [add_comp, mul_comp, X_comp, C_comp, s, H, sub_comp]
    ring
  refine ⟨C w * G + C u * X + X ^ 2 * H, ?_, ⟨G.eval 0, by simp⟩, ⟨G.derivative.eval 0, by simp⟩⟩
  rw [add_comp, hP, mul_comp, C_comp]
  simp only [G, s, C_mul, C_pow]
  ring

theorem exists_ppow {p : ℕ} (hp : p.Prime) {d : ℤ} (hd : d ≠ 0) :
    ∃ (k : ℕ) (u : ℤ), ¬ (p : ℤ) ∣ u ∧ d = (p : ℤ) ^ k * u := by
  obtain ⟨k, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hd) p hp.ne_one
  have hm' : ¬ (p : ℤ) ∣ (m : ℤ) := fun h => hm (Int.natCast_dvd_natCast.1 h)
  rcases Int.natAbs_eq d with h | h
  · exact ⟨k, m, hm', by rw [h, e]; push_cast; rfl⟩
  · exact ⟨k, -m, by rwa [dvd_neg], by rw [h, e]; push_cast; ring⟩

/-- A root of `∏ (X - c j) + p^(2k+1) g` near `c i`. -/
theorem exists_root_near {v : Place} (c : Fin n → ℤ) (i : Fin n) {k : ℕ} {u : ℤ}
    (hu : ¬ (v.prime : ℤ) ∣ u) (hd : dd c i = (v.prime : ℤ) ^ k * u) (g : ℤ[X]) :
    ∃ y : Kv v, VDeep v (k + 1 : ℕ) y ∧
      (castP (Kv v) (prodX univ c + C ((v.prime : ℤ) ^ (2 * k + 1)) * g)).eval (c i + y) = 0 := by
  obtain ⟨Q, hQ, h0, h1⟩ := exists_resc c i (w := v.prime) g hd
  rw [show ((v.prime : ℤ) ^ k) ^ 2 * v.prime = (v.prime : ℤ) ^ (2 * k + 1) by ring] at hQ
  have hmem : ∀ z : ℤ, (z : Zv v) ∈ IsLocalRing.maximalIdeal (Zv v) ↔ (v.prime : ℤ) ∣ z :=
    fun z => by rw [mem_maxIdeal_Zv]; simpa using vdeep_int_one (v := v) (z := z)
  have hev : ∀ (F : ℤ[X]), (F.map (Int.castRingHom (Zv v))).eval 0 = ((F.eval 0 : ℤ) : Zv v) :=
    fun F => by simpa using eval_map_apply (p := F) (Int.castRingHom (Zv v)) 0
  obtain ⟨y, hy, hy'⟩ := Polynomial.exists_isRoot_sub_mem
    (J := IsLocalRing.maximalIdeal (Zv v)) (Q.map (Int.castRingHom (Zv v))) (a₀ := 0)
    (by rw [hev]; exact (hmem _).2 h0)
    (by
      rw [derivative_map, hev]
      refine IsUnit.map _ (IsLocalRing.notMem_maximalIdeal.1 fun h => hu ?_)
      have := dvd_sub ((hmem _).1 h) h1
      simpa using this)
  rw [sub_zero, mem_maxIdeal_Zv] at hy'
  refine ⟨(v.prime : Kv v) ^ k * y, by
    have := (vdeep_pow_mul (m := k) (n := 1)).2 (by exact_mod_cast hy'); exact this, ?_⟩
  have hy0 : (castP (Kv v) Q).eval (y : Kv v) = 0 := by
    have e' := congrArg (Ov v).subtype hy.eq_zero
    rwa [← eval_map_apply, Polynomial.map_map, RingHom.ext_int ((Ov v).subtype.comp _)
      (Int.castRingHom (Kv v)), map_zero] at e'
  have e := congrArg (fun F : ℤ[X] => (castP (Kv v) F).eval (y : Kv v)) hQ
  simp only [castP, map_comp, eval_comp] at e
  simpa [castP, show ((Q.map (Int.castRingHom (Kv v))).eval (y : Kv v)) = 0 from hy0] using e

/-- Distinctness of nearby roots. -/
theorem not_vdeep_dd {v : Place} {c : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j) {k : ℕ} {u : ℤ}
    (hu : ¬ (v.prime : ℤ) ∣ u) (hd : dd c i = (v.prime : ℤ) ^ k * u) :
    ¬ VDeep v (k + 1 : ℕ) ((c i - c j : ℤ) : Kv v) := fun h => by
  have h1 : c i - c j ∣ dd c i := dvd_prod_of_mem (fun j => c i - c j)
    (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  have h2 := ((vdeep_intCast_iff _ _).1 h).trans h1
  rw [hd, pow_succ] at h2
  exact hu ((mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast (prime_prime v).ne_zero))).1 h2)

/-- A polynomial close to `∏ (X - c j)` at `v` splits at `v`. -/
theorem hasRoots_of_near {v : Place} (c : Fin n → ℤ) (E : ℕ)
    (hc : ∀ i, ∃ (k : ℕ) (u : ℤ), k ≤ E ∧ ¬ (v.prime : ℤ) ∣ u ∧ dd c i = (v.prime : ℤ) ^ k * u)
    (g : ℤ[X]) (hm : (prodX univ c + C ((v.prime : ℤ) ^ (2 * E + 1)) * g).Monic)
    (hd : (prodX univ c + C ((v.prime : ℤ) ^ (2 * E + 1)) * g).natDegree = n) :
    HasRoots n (Kv v) (prodX univ c + C ((v.prime : ℤ) ^ (2 * E + 1)) * g) := by
  choose k u hk hu hdd using hc
  have : ∀ i, ∃ y : Kv v, VDeep v (k i + 1 : ℕ) y ∧
      (castP (Kv v) (prodX univ c + C ((v.prime : ℤ) ^ (2 * E + 1)) * g)).eval (c i + y) = 0 :=
    fun i => by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 * k i + 1 ≤ 2 * E + 1 by
        have := hk i; omega)
      rw [hm, pow_add, C_mul, mul_assoc]
      exact exists_root_near c i (hu i) (hdd i) _
  choose y hy hy' using this
  have key : ∀ i j, i ≠ j → k i ≤ k j → (c i : Kv v) + y i ≠ c j + y j := fun i j hij hle e => by
    refine not_vdeep_dd hij (hu i) (hdd i) ?_
    rw [show ((c i - c j : ℤ) : Kv v) = y j - y i by push_cast; linear_combination e]
    exact vd_sub (vd_mono (hy j) (by omega)) (hy i)
  have hinj : Function.Injective fun i => (c i : Kv v) + y i := fun i j e => by
    by_contra hij
    rcases le_total (k i) (k j) with h | h
    · exact key i j hij h e
    · exact key j i (Ne.symm hij) h e.symm
  exact ⟨_, hinj, eq_prodX (hm.map _) ((deg_castP hm).trans hd) hinj hy'⟩

/-! ### Real roots -/

/-- The perturbation `∑_{k < n} g k X^k`. -/
def pert (n : ℕ) (g : ℕ → ℤ) : ℤ[X] := ∑ k ∈ range n, C (g k) * X ^ k

theorem coeff_pert (g : ℕ → ℤ) (k : ℕ) : (pert n g).coeff k = if k < n then g k else 0 := by
  rw [pert, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  simp

theorem eval_pert {R : Type} [CommRing R] (g : ℕ → ℤ) (x : R) :
    (castP R (pert n g)).eval x = ∑ k ∈ range n, (g k : R) * x ^ k := by
  simp [pert, castP, Polynomial.map_sum, eval_finsetSum]

theorem pert_add (hn : n ≠ 0) {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = n) (g : ℕ → ℤ) :
    (f + pert n g).Monic ∧ (f + pert n g).natDegree = n := by
  have hlt : (pert n g).degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero, hd, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_pert, if_neg (by omega)]
  refine ⟨hf.add_of_left hlt, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt hlt, hd]

/-- The centres `l i`. -/
def ctr (n l : ℕ) (i : Fin n) : ℤ := l * i

theorem abs_pert_le {G : ℕ} {g : ℕ → ℤ} (hg : ∀ k, |g k| ≤ G) {x B : ℝ} (hB : 1 ≤ B)
    (hx : |x| ≤ B) : |(castP ℝ (pert n g)).eval x| ≤ n * (G * B ^ (n - 1)) := by
  rw [eval_pert]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ range n, |(g k : ℝ) * x ^ k| ≤ G * B ^ (n - 1) := fun k hk => by
    rw [abs_mul, abs_pow]
    refine mul_le_mul (by exact_mod_cast hg k) ?_ (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (abs_nonneg _) hx k).trans
      (pow_le_pow_right₀ hB (Nat.le_sub_one_of_lt (mem_range.1 hk)))
  simpa using sum_le_sum this

open CountPart.Sv in
theorem hasRoots_real (hn : n ≠ 0) {l G : ℕ} {g : ℕ → ℤ} (hg : ∀ k, |g k| ≤ G)
    (hl : 4 ^ n * (n * (G * (n + 1) ^ (n - 1))) < l) :
    HasRoots n ℝ (prodX univ (ctr n l) + pert n g) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.zero_lt_of_lt hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.zero_lt_of_lt hl
  let c : Fin n → ℝ := fun i => l * (i : ℕ)
  have hc : ∀ i, ((ctr n l i : ℤ) : ℝ) = c i := fun i => by simp [ctr, c]
  have hτ : (0 : ℝ) < l / 4 := by positivity
  have hsep : ∀ i j, i < j → c i + 2 * (l / 4) < c j := fun i j h => by
    have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    simp only [c]; nlinarith
  have hbound : (n : ℝ) * (G * (l * (n + 1)) ^ (n - 1)) ≤ (l / 4) ^ n := by
    have h1 : (4 : ℝ) ^ n * (n * (G * (n + 1) ^ (n - 1))) ≤ l := by exact_mod_cast hl.le
    have h2 : (l : ℝ) ^ n = l * l ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    rw [div_pow, le_div_iff₀ (by positivity), h2, mul_pow]
    calc _ = (4 : ℝ) ^ n * (n * (G * (n + 1) ^ (n - 1))) * l ^ (n - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hclose : ∀ i : Fin n, ∀ x, |x - c i| ≤ l / 4 → (∀ j, l / 4 ≤ |x - c j|) →
      |(castP ℝ (prodX univ (ctr n l) + pert n g)).eval x - ∏ j, (x - c j)| ≤
        |∏ j, (x - c j)| := fun i x hx hj => by
    have e : (castP ℝ (prodX univ (ctr n l) + pert n g)).eval x - ∏ j, (x - c j) =
        (castP ℝ (pert n g)).eval x := by
      rw [castP, Polynomial.map_add, eval_add, map_prodX, eval_prodX]
      simp [hc, castP]
    rw [e]
    refine (abs_pert_le hg (B := l * (n + 1)) ?_ ?_).trans (hbound.trans (abs_prod_ge hτ.le hj))
    · nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      obtain ⟨a, b⟩ := abs_le.1 hx
      simp only [c] at a b
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  obtain ⟨r, hr⟩ := exists_roots_near
    (g := fun x => (castP ℝ (prodX univ (ctr n l) + pert n g)).eval x) (by fun_prop) hτ hsep
    fun i => mul_nonpos_of_close (prod_sign_near hτ hsep i)
      (hclose i _ (by simp [abs_of_pos hτ]) fun j => (gap_near hτ hsep i j).1)
      (hclose i _ (by simp [abs_of_pos hτ]) fun j => (gap_near hτ hsep i j).2)
  have hinj : Function.Injective r := fun i j e => by
    by_contra hij
    obtain ⟨a, b⟩ := abs_le.1 (hr i).1
    obtain ⟨a', b'⟩ := abs_le.1 (hr j).1
    rw [e] at a b
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [hsep i j h]
    · linarith [hsep j i h]
  obtain ⟨hm, hd⟩ := pert_add hn (monic_prodX univ (ctr n l))
    (by rw [natDegree_prodX, card_univ, Fintype.card_fin]) g
  exact ⟨r, hinj, eq_prodX (hm.map _) ((deg_castP hm).trans hd) hinj fun i => (hr i).2⟩

/-! ### The construction -/

theorem dd_ctr (l : ℕ) (i : Fin n) : dd (ctr n l) i = (l : ℤ) ^ (n - 1) * dd (ctr n 1) i := by
  have : n - 1 = (univ.erase i).card := by simp
  rw [dd, dd, this, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by simp only [ctr]; push_cast; ring

theorem dd_ne (i : Fin n) : dd (ctr n 1) i ≠ 0 :=
  prod_ne_zero_iff.2 fun j hj => by
    have : (i : ℕ) ≠ j := fun e => ne_of_mem_erase hj (Fin.ext e.symm)
    simp only [ctr]; omega

/-- A bound for the exponents. -/
def expo (n : ℕ) : ℕ := ∑ i : Fin n, (dd (ctr n 1) i).natAbs

theorem exists_crt2 {K R : ℕ} (hK : K ≠ 0) (hR : R ≠ 0) (hc : K.Coprime R) (a : ℤ) :
    ∃ x : ℤ, |x| ≤ (K * R : ℕ) ∧ (K : ℤ) ∣ x ∧ (R : ℤ) ∣ x - a := by
  have hR0 : (0 : ℤ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  obtain ⟨k, hk, hk'⟩ := Nat.chineseRemainder hc 0 (a % R).toNat
  have hM : 0 < K * R := Nat.mul_pos (Nat.pos_of_ne_zero hK) (Nat.pos_of_ne_zero hR)
  have h1 : k % (K * R) ≡ k [MOD K * R] := Nat.mod_modEq _ _
  refine ⟨(k % (K * R) : ℕ), ?_, ?_, ?_⟩
  · rw [Nat.abs_cast]; exact_mod_cast (Nat.mod_lt k hM).le
  · exact Int.natCast_dvd_natCast.2 (Nat.modEq_zero_iff_dvd.1 ((h1.of_mul_right R).trans hk))
  · have h2 : (R : ℤ) ∣ ((k % (K * R) : ℕ) : ℤ) - (a % R).toNat :=
      Nat.modEq_iff_dvd.1 ((h1.of_mul_left K).trans hk').symm
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hR0.ne')] at h2
    simpa using dvd_add h2 (Int.mod_modEq a R).symm.dvd

theorem exists_crtN (I : Finset Place) (a : Place → ℤ) :
    ∃ x : ℤ, ∀ v ∈ I, (v.prime : ℤ) ∣ x - a v := by
  let b : Place → ℕ := fun v => (a v % v.prime).toNat
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset b Place.prime I
    (fun v _ => (prime_prime v).ne_zero)
    (fun v _ w _ h => (Nat.coprime_primes (prime_prime v) (prime_prime w)).2
      (prime_injective.ne h))
  refine ⟨k, fun v hv => ?_⟩
  have h0 : (0 : ℤ) < v.prime := by exact_mod_cast (prime_prime v).pos
  have h1 : (v.prime : ℤ) ∣ (k : ℤ) - b v := Nat.modEq_iff_dvd.1 (hk v hv).symm
  simp only [b] at h1
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')] at h1
  simpa using dvd_add h1 (Int.mod_modEq (a v) v.prime).symm.dvd

theorem dvd_modOf {T : Finset Place} {v : Place} (h : v ∈ T) : v.prime ∣ modOf T :=
  abv_iff_dvd.1 (abv_modOf.2 h)

/-- A polynomial irreducible modulo the places in `I`, split at the places in `T` and over
`ℝ`. -/
theorem exists_poly (hn : n ≠ 0) (I T : Finset Place) (hI : I.Nonempty)
    (hIT : ∀ v ∈ T, v ∉ I) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = n ∧ Irreducible (castP ℚ f) ∧
      (∀ v ∈ I, InertMod v.prime f) ∧ (∀ v ∈ T, HasRoots n (Kv v) f) ∧ HasRoots n ℝ f := by
  set B := modOf T
  set E := expo n
  set K := B ^ (2 * E + 1) with hKdef
  set R := modOf I
  have hK : K ≠ 0 := pow_ne_zero _ (modOf_ne T)
  have hR : R ≠ 0 := modOf_ne I
  have hcop : K.Coprime R := Nat.Coprime.pow_left _ (Nat.Coprime.prod_left fun v hv =>
    Nat.Coprime.prod_right fun w hw => (Nat.coprime_primes (prime_prime v) (prime_prime w)).2
      fun e => hIT v hv (prime_injective e ▸ hw))
  set m := 4 ^ n * (n * (K * R * (n + 1) ^ (n - 1))) + 1 with hm
  set l := K * m + 1 with hl
  have hml : m ≤ l := by
    have := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hK); omega
  have hF : ∀ v : Place, ∃ f : ℤ[X], f.Monic ∧ f.natDegree = n ∧ InertMod v.prime f := fun v =>
    have := Fact.mk (prime_prime v); exists_inertZ hn v.prime
  choose F hFm hFd hFi using hF
  set P := prodX univ (ctr n l) with hP
  choose a ha using fun k => exists_crtN I fun v => (F v).coeff k - P.coeff k
  choose g hg hgK hgR using fun k => exists_crt2 hK hR hcop (a k)
  obtain ⟨hmon, hdeg⟩ := pert_add hn (monic_prodX univ (ctr n l))
    (by rw [natDegree_prodX, card_univ, Fintype.card_fin]) g
  have hinert : ∀ v ∈ I, InertMod v.prime (P + pert n g) := fun v hv => by
    have e : castP (ZMod v.prime) (P + pert n g) = castP (ZMod v.prime) (F v) := by
      ext k
      simp only [castP, coeff_map, coeff_add, coeff_pert, eq_intCast]
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      split_ifs with hk
      · have h1 := (Int.natCast_dvd_natCast.2 (dvd_modOf hv)).trans (hgR k)
        have := dvd_neg.2 (dvd_add h1 (ha k v hv))
        convert this using 1; ring
      · have : P.coeff k = (F v).coeff k := by
          rcases eq_or_lt_of_le (not_lt.1 hk) with e | e
          · subst e
            have h1 := (monic_prodX univ (ctr n l)).coeff_natDegree
            have h2 := (hFm v).coeff_natDegree
            rw [natDegree_prodX, card_univ, Fintype.card_fin] at h1
            rw [hFd] at h2
            rw [hP, h1, h2]
          · rw [coeff_eq_zero_of_natDegree_lt (p := F v) (by rwa [hFd]),
              coeff_eq_zero_of_natDegree_lt (p := P)
              (by rwa [hP, natDegree_prodX, card_univ, Fintype.card_fin])]
        simp [this]
    rw [InertMod, e]; exact hFi v
  obtain ⟨v₀, hv₀⟩ := hI
  have := Fact.mk (prime_prime v₀)
  refine ⟨_, hmon, hdeg, irrQ hmon (hinert v₀ hv₀), hinert, fun v hv => ?_,
    hasRoots_real hn hg (by omega)⟩
  have hp := prime_prime v
  have hpK : v.prime ^ (2 * E + 1) ∣ K := pow_dvd_pow_of_dvd (dvd_modOf hv) _
  have hlu : ¬ (v.prime : ℤ) ∣ (l : ℤ) := fun h => by
    have h1 : v.prime ∣ K := (dvd_pow_self _ (Nat.succ_ne_zero _)).trans hpK
    have := (Nat.dvd_add_right (h1.mul_right m)).1 (Int.natCast_dvd_natCast.1 h)
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hdiv : C ((v.prime : ℤ) ^ (2 * E + 1)) ∣ pert n g := by
    rw [C_dvd_iff_dvd_coeff]
    intro k
    rw [coeff_pert]
    split_ifs
    · exact (show (v.prime : ℤ) ^ (2 * E + 1) ∣ K by exact_mod_cast hpK).trans (hgK k)
    · exact dvd_zero _
  obtain ⟨g', hg'⟩ := hdiv
  have := hasRoots_of_near (v := v) (ctr n l) E (fun i => ?_) g'
    (by rwa [← hg']) (by rwa [← hg'])
  · rwa [← hg'] at this
  obtain ⟨k, u, hu, e⟩ := exists_ppow hp (dd_ne i)
  refine ⟨k, (l : ℤ) ^ (n - 1) * u, ?_, fun h => ?_, by rw [dd_ctr, e]; ring⟩
  · have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
    have h1 : k < v.prime ^ k := Nat.lt_pow_self hp.one_lt
    have h2 : v.prime ^ k ≤ (dd (ctr n 1) i).natAbs := by
      rw [e, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hu0)
    have h3 : (dd (ctr n 1) i).natAbs ≤ E :=
      single_le_sum (f := fun i => (dd (ctr n 1) i).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
    omega
  · have hpz := Nat.prime_iff_prime_int.1 hp
    exact (hpz.dvd_or_dvd h).elim (fun h => hlu (hpz.dvd_of_dvd_pow h)) hu

end CoverPart

end
