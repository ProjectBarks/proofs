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

public import Mathlib
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Card
public import TauCeti.RingTheory.DedekindDomain.SelmerGroup
public import TauCeti.RingTheory.DedekindDomain.SInteger.Rank
public import TauCeti.RingTheory.DedekindDomain.SInteger.Power
public import ThinPart.LieArith.Kummer
public import ThinPart.LieArith.ClassNumber

@[expose] public section

set_option linter.all false

/-!
# Quantitative bounds for Selmer classes

For a number field `E`, an exponent `n ≥ 1` and a nonzero modulus `a ∈ 𝓞 E`, the classes in
`Eˣ / Eˣⁿ` of elements whose valuations outside `a` are divisible by `n` number at most
`n ^ ([E : ℚ] + #S + 1) h_E`, where `S` is the set of primes dividing `a`. The logarithm of
this number is at most `C ([E : ℚ] + log |N a| + log |disc E|)`.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Sel

open NumberField IsDedekindDomain Finset Module Real
open LieArith (Kum KumRoot Den)

noncomputable section

variable {E : Type} [Field E] [NumberField E]

/-! ### The condition -/

/-- The valuations of `x` at the primes not dividing `a` are divisible by `n`. -/
def Off (n : ℕ) (a : 𝓞 E) (x : Eˣ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 E), a ∉ v.asIdeal →
    (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero x)

/-- The classes `Eˣ / Eˣⁿ`. -/
abbrev Cls (E : Type) [Field E] (n : ℕ) : Type := Eˣ ⧸ (powMonoidHom n : Eˣ →* Eˣ).range

/-- The class of `x`. -/
abbrev cls (n : ℕ) (x : Eˣ) : Cls E n := QuotientGroup.mk x

/-- The Selmer group of the primes dividing `a`. -/
abbrev grp (n : ℕ) (a : 𝓞 E) : Subgroup (Cls E n) :=
  selmerGroup (R := 𝓞 E) (K := E) (S := {v | a ∈ v.asIdeal}) (n := n)

variable {n : ℕ} {a : 𝓞 E} {x y : Eˣ}

theorem off_iff : Off n a x ↔ cls n x ∈ grp n a :=
  forall₂_congr fun v _ => (v.valuationOfNeZeroMod_mk_eq_one_iff n x).symm

/-- `Off` holds when at every prime outside `a` the valuation is an `n`-th power. -/
theorem Off.of_val (h : ∀ v : HeightOneSpectrum (𝓞 E), a ∉ v.asIdeal →
    ∃ z : Eˣ, v.valuation E (x : E) = v.valuation E (z : E) ^ n) : Off n a x := fun v hv =>
  let ⟨_, e⟩ := h v hv; v.dvd_toAdd_valuationOfNeZero e

theorem Off.of_kum {d : ℕ} (hn : 0 < n) (h : Kum n d (x : E)) : Off n (d : 𝓞 E) x :=
  off_iff.2 (h.mem_selmer hn)

theorem Off.mul (hx : Off n a x) (hy : Off n a y) : Off n a (x * y) :=
  off_iff.2 ((grp n a).mul_mem (off_iff.1 hx) (off_iff.1 hy))

theorem Off.inv (hx : Off n a x) : Off n a x⁻¹ := off_iff.2 ((grp n a).inv_mem (off_iff.1 hx))

theorem cls_eq_iff : cls n x = cls n y ↔ ∃ b : Eˣ, y = x * b ^ n := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, by rw [powMonoidHom_apply] at hb; rw [hb, mul_inv_cancel_left]⟩
  · rintro ⟨b, rfl⟩; exact ⟨b, by simp⟩

theorem cls_eq_one_iff : cls n x = 1 ↔ ∃ b : Eˣ, x = b ^ n := by
  rw [QuotientGroup.eq_one_iff]
  exact exists_congr fun b => eq_comm

/-! ### The bound -/

theorem finite_primes (ha : a ≠ 0) : {v : HeightOneSpectrum (𝓞 E) | a ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {a}) (by simpa using ha)).subset
    fun _ hv => Ideal.dvd_span_singleton.2 hv

theorem finite_grp (hn : 0 < n) (ha : a ≠ 0) : Finite (grp n a) :=
  have : NeZero n := ⟨hn.ne'⟩
  finite_selmerGroup_of_numberField E _ n (finite_primes ha)

/-- The order of the Selmer group of a finite set of primes. -/
theorem card_grp_le (hn : 0 < n) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    Nat.card (selmerGroup (R := 𝓞 E) (K := E) (S := (S : Set _)) (n := n)) ≤
      n ^ (finrank ℚ E + S.card + 1) * classNumber E := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [selmerGroup.card_eq E, pow_succ]
  refine Nat.mul_le_mul ?_ ?_
  · rw [← Set.range_powMonoidHom_subgroupOf_unit]
    change (powMonoidHom n : Eˣ →* Eˣ).range.relIndex _ ≤ _
    rw [TauCeti.relIndex_range_powMonoidHom_sUnits, NumberField.Units.finrank_eq,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
    refine Nat.mul_le_mul (Nat.pow_le_pow_right hn (Nat.add_le_add_right ?_ _))
      (card_rootsOfUnity E n)
    have := InfinitePlace.card_add_two_mul_card_eq_rank E
    have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces E
    unfold NumberField.Units.rank; omega
  · refine (Subgroup.card_le_card_group _).trans ?_
    rw [classNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ (integer_extendedHom_surjective E _)

/-- `|N a|`. -/
def nrmA (a : 𝓞 E) : ℕ := Ideal.absNorm (Ideal.span {a})

theorem nrmA_pos (ha : a ≠ 0) : 0 < nrmA a :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (by simpa using ha))

theorem nrmA_eq (a : 𝓞 E) : (nrmA a : ℝ) = |(Algebra.norm ℚ (a : E) : ℝ)| := by
  rw [nrmA, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← Algebra.coe_norm_int]
  simp

theorem nrmA_natCast (d : ℕ) : nrmA (d : 𝓞 E) = d ^ finrank ℚ E := by
  rw [nrmA, Ideal.absNorm_span_singleton]
  have : Algebra.norm ℤ (d : 𝓞 E) = (d : ℤ) ^ finrank ℤ (𝓞 E) := by
    simpa using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 E) (d : ℤ)
  rw [this, RingOfIntegers.rank]; simp

theorem two_pow_card_le (ha : a ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (hS : ∀ v ∈ S, a ∈ v.asIdeal) : 2 ^ S.card ≤ nrmA a := by
  classical
  have hp : ∀ q ∈ S.image HeightOneSpectrum.asIdeal, Prime q ∧ q ∣ Ideal.span {a} := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hq
    exact ⟨v.prime, Ideal.dvd_span_singleton.2 (hS v hv)⟩
  have hd := map_dvd Ideal.absNorm (prod_primes_dvd _ (fun q hq => (hp q hq).1)
    fun q hq => (hp q hq).2)
  rw [map_prod] at hd
  refine le_trans ?_ (Nat.le_of_dvd (nrmA_pos ha) hd)
  rw [← card_image_of_injective S (f := HeightOneSpectrum.asIdeal)
    fun _ _ => HeightOneSpectrum.ext]
  exact pow_card_le_prod _ _ _ fun q hq => LieArith.two_le_absNorm (hp q hq).1

/-- The explicit bound `n ^ ([E : ℚ] + 1) |N a| ^ n h_E`. -/
def bnd (n : ℕ) (a : 𝓞 E) : ℕ := n ^ (finrank ℚ E + 1) * nrmA a ^ n * classNumber E

theorem bnd_pos (hn : 0 < n) (ha : a ≠ 0) : 0 < bnd n a :=
  Nat.mul_pos (Nat.mul_pos (pow_pos hn _) (pow_pos (nrmA_pos ha) _)) (classNumber_pos E)

theorem card_le_bnd (hn : 0 < n) (ha : a ≠ 0) : Nat.card (grp n a) ≤ bnd n a := by
  have hS := finite_primes ha
  have h1 := card_grp_le hn hS.toFinset
  rw [hS.coe_toFinset] at h1
  have h2 := two_pow_card_le ha hS.toFinset fun v hv => hS.mem_toFinset.1 hv
  refine h1.trans (Nat.mul_le_mul_right _ ?_)
  rw [add_right_comm, pow_add]
  refine Nat.mul_le_mul_left _ ?_
  calc n ^ hS.toFinset.card ≤ (2 ^ n) ^ hS.toFinset.card :=
        Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = (2 ^ hS.toFinset.card) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left h2 _

/-- The size `[E : ℚ] + log |N a| + log |disc E|`. -/
def size (a : 𝓞 E) : ℝ := finrank ℚ E + log (nrmA a) + log |(discr E : ℝ)|

theorem log_arith {N K d ln n lA lD lK lh : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K) (hd : 1 ≤ d)
    (ln0 : 0 ≤ ln) (hln : ln ≤ N) (hnN : n ≤ N) (lA0 : 0 ≤ lA) (lD0 : 0 ≤ lD) (hlK : lK ≤ K)
    (hlh : lh ≤ d * lK + lD) :
    (d + 1) * ln + n * lA + lh ≤ (2 * N + K + 1) * (d + lA + lD) := by
  have e1 : (d + 1) * ln ≤ (2 * d) * N := mul_le_mul (by linarith) hln ln0 (by linarith)
  have e2 : n * lA ≤ (2 * N + K + 1) * lA := mul_le_mul_of_nonneg_right (by linarith) lA0
  have e3 : lD ≤ (2 * N + K + 1) * lD := le_mul_of_one_le_left lD0 (by linarith)
  have e4 : d * lK ≤ d * K := mul_le_mul_of_nonneg_left hlK (by linarith)
  linarith

/-- **Logarithmic bound**, uniform for all exponents `n ≤ N`. -/
theorem exists_log_bnd_le (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E]
    (n : ℕ) (a : 𝓞 E), 0 < n → n ≤ N → a ≠ 0 → log (bnd n a) ≤ C * size a := by
  obtain ⟨K, hK, hh⟩ := LieArith.classNumber_le (ε := 1 / 2) (by norm_num)
  refine ⟨2 * N + K + 1, by positivity, fun E _ _ n a hn hN ha => ?_⟩
  have hd : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast finrank_pos
  have hA : (1 : ℝ) ≤ nrmA a := by exact_mod_cast nrmA_pos ha
  have hD : (1 : ℝ) ≤ |(discr E : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero E)
  have hh1 : (1 : ℝ) ≤ classNumber E := by exact_mod_cast classNumber_pos E
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hN
  have lh : log (classNumber E) ≤ finrank ℚ E * log K + log |(discr E : ℝ)| := by
    have := hh E
    rw [add_halves, rpow_one] at this
    refine (log_le_log (by linarith) this).trans (le_of_eq ?_)
    rw [log_mul (by positivity) (by linarith), log_pow]
  rw [bnd]; push_cast
  rw [log_mul (by positivity) (by linarith), log_mul (by positivity) (by positivity), log_pow,
    log_pow, size]
  push_cast
  exact log_arith (Nat.cast_nonneg _) hK.le hd (log_nonneg hn1)
    ((log_le_self (by linarith)).trans hnN) hnN (log_nonneg hA) (log_nonneg hD)
    (log_le_self hK.le) lh

/-! ### Representatives -/

/-- **Representatives of the classes** of the elements satisfying `Off n a`. -/
theorem exists_reps (hn : 0 < n) (ha : a ≠ 0) : ∃ R : Finset Eˣ, R.card ≤ bnd n a ∧
    ∀ x : Eˣ, Off n a x → ∃ c ∈ R, ∃ b : Eˣ, x = c * b ^ n := by
  classical
  have := finite_grp hn ha
  have := Fintype.ofFinite (grp n a)
  refine ⟨univ.image fun g : grp n a => g.1.out, ?_, fun x hx =>
    ⟨_, mem_image_of_mem _ (mem_univ (⟨_, off_iff.1 hx⟩ : grp n a)),
      cls_eq_iff.1 (QuotientGroup.out_eq' (cls n x))⟩⟩
  refine card_image_le.trans ?_
  rw [card_univ, ← Nat.card_eq_fintype_card]; exact card_le_bnd hn ha

/-- The same in logarithmic form. -/
theorem exists_reps_log (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E]
    (n : ℕ) (a : 𝓞 E), 0 < n → n ≤ N → a ≠ 0 → ∃ R : Finset Eˣ, log R.card ≤ C * size a ∧
      ∀ x : Eˣ, Off n a x → ∃ c ∈ R, ∃ b : Eˣ, x = c * b ^ n := by
  obtain ⟨C, hC, h⟩ := exists_log_bnd_le N
  refine ⟨C, hC, fun E _ _ n a hn hN ha => ?_⟩
  obtain ⟨R, hR, hR'⟩ := exists_reps hn ha
  refine ⟨R, le_trans ?_ (h E n a hn hN ha), hR'⟩
  rcases Nat.eq_zero_or_pos R.card with e | e
  · rw [e]; simpa using log_natCast_nonneg (bnd n a)
  · exact log_le_log (by exact_mod_cast e) (by exact_mod_cast hR)

/-- Representatives for `LieArith.Kum`. -/
theorem exists_kum_reps {d : ℕ} (hn : 0 < n) (hd : 0 < d) : ∃ R : Finset Eˣ,
    R.card ≤ bnd n (d : 𝓞 E) ∧ ∀ x : Eˣ, Kum n d (x : E) → ∃ c ∈ R, ∃ b : Eˣ, x = c * b ^ n :=
  let ⟨R, hR, h⟩ := exists_reps hn (Nat.cast_ne_zero.2 hd.ne')
  ⟨R, hR, fun x hx => h x (Off.of_kum hn hx)⟩

/-! ### Roots in an extension -/

section Ext

variable {F : Type} [Field F] [Algebra E F]

theorem exists_kum_of_root {d : ℕ} {z : F} (h : KumRoot E n d z) :
    ∃ x : Eˣ, algebraMap E F x = z ^ n ∧ Kum n d (x : E) := by
  obtain ⟨x, hx, hz, ι, u, w, hs, huw⟩ := h
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact pow_ne_zero n hz hx.symm
  refine ⟨Units.mk0 x hx0, hx, Fin ι, _, u, w, hs, fun j => ?_⟩
  change Den d (x * u j ^ n) ∧ Den d (x⁻¹ * w j ^ n)
  rw [← LieArith.den_algebraMap_iff (E := E) (F := F) (x := x * _),
    ← LieArith.den_algebraMap_iff (E := E) (F := F)]
  simp only [map_mul, map_pow, map_inv₀, hx]
  have := huw j
  rwa [mul_pow, div_pow, div_eq_inv_mul] at this

/-- Two roots whose `n`-th powers lie in one class differ by an element of `E` and a root
of unity. -/
theorem exists_ratio (hn : 0 < n) {z w : F} (hw : w ≠ 0) (hx : algebraMap E F x = z ^ n)
    (hy : algebraMap E F y = w ^ n) (h : cls n y = cls n x) :
    ∃ (b : Eˣ) (ζ : rootsOfUnity n F), z = algebraMap E F b * (ζ : Fˣ) * w := by
  obtain ⟨b, rfl⟩ := cls_eq_iff.1 h
  have hb : algebraMap E F b ≠ 0 := by simp
  have e : (z / (algebraMap E F b * w)) ^ n = 1 := by
    rw [div_pow, mul_pow, ← hx, ← hy, ← map_pow, ← map_mul, mul_comm (b ^ n : E)]
    exact div_self (by simp)
  have hz : z / (algebraMap E F b * w) ≠ 0 := fun h0 => by
    rw [h0, zero_pow hn.ne'] at e; exact zero_ne_one e
  refine ⟨b, ⟨Units.mk0 _ hz, Units.ext (by simpa using e)⟩, ?_⟩
  simp only [Units.val_mk0]; field_simp

/-- Representatives for `LieArith.KumRoot` up to factors in `E`. -/
theorem exists_root_reps {d : ℕ} (hn : 0 < n) (hd : 0 < d) : ∃ Y : Finset F,
    Y.card ≤ n * bnd n (d : 𝓞 E) ∧ ∀ z : F, KumRoot E n d z →
      ∃ y ∈ Y, ∃ b : E, b ≠ 0 ∧ z = algebraMap E F b * y := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have ha : (d : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have := finite_grp hn ha
  have := Fintype.ofFinite (grp n (d : 𝓞 E))
  have := Fintype.ofFinite (rootsOfUnity n F)
  have key : ∀ z : F, ∃ c : grp n (d : 𝓞 E), KumRoot E n d z →
      ∃ x : Eˣ, algebraMap E F x = z ^ n ∧ cls n x = c := fun z => by
    by_cases h : KumRoot E n d z
    · obtain ⟨x, hx, hk⟩ := exists_kum_of_root h
      exact ⟨⟨_, hk.mem_selmer hn⟩, fun _ => ⟨x, hx, rfl⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose c hc using key
  let w : grp n (d : 𝓞 E) → F := fun g =>
    Classical.epsilon fun w => KumRoot E n d w ∧ c w = g
  refine ⟨univ.image fun p : grp n (d : 𝓞 E) × rootsOfUnity n F => ((p.2 : Fˣ) : F) * w p.1,
    card_image_le.trans ?_, fun z hz => ?_⟩
  · rw [card_univ, Fintype.card_prod, mul_comm, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul (card_rootsOfUnity F n) (card_le_bnd hn ha)
  · obtain ⟨hw, e⟩ : KumRoot E n d (w (c z)) ∧ c (w (c z)) = c z :=
      Classical.epsilon_spec (p := fun w => KumRoot E n d w ∧ c w = c z) ⟨z, hz, rfl⟩
    obtain ⟨x, hx, ex⟩ := hc z hz
    obtain ⟨y, hy, ey⟩ := hc _ hw
    obtain ⟨b, ζ, eb⟩ := exists_ratio hn hw.choose_spec.2.1 hx hy (by rw [ex, ey, e])
    exact ⟨_, mem_image_of_mem _ (mem_univ (c z, ζ)), b, b.ne_zero, eb.trans (mul_assoc _ _ _)⟩

end Ext

/-! ### Counting cosets -/

section Cosets

variable {G : Type*} [Group G]

/-- The index of a subgroup is at most the size of a finite set of labels separating its
cosets. -/
theorem index_le_of_label (H : Subgroup G) {Q : Type*} [Finite Q] (f : G → Q)
    (h : ∀ g g', f g = f g' → g⁻¹ * g' ∈ H) : H.index ≠ 0 ∧ H.index ≤ Nat.card Q := by
  have hinj : Function.Injective fun q : G ⧸ H => f q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (h _ _ e)
  have := Finite.of_injective _ hinj
  rw [Subgroup.index_eq_card]
  exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective _ hinj⟩

variable {ι : Type} [Fintype ι]

/-- **Cosets from tuples of classes**, with an exponent and a modulus for each coordinate:
if two elements whose tuples agree up to powers lie in one coset of `H`, the index of `H`
is at most the product of the bounds. -/
theorem index_le_of_cls (H : Subgroup G) (n : ι → ℕ) (a : ι → 𝓞 E) (hn : ∀ i, 0 < n i)
    (ha : ∀ i, a i ≠ 0) (f : G → ι → Eˣ) (hf : ∀ g i, Off (n i) (a i) (f g i))
    (h : ∀ g g', (∀ i, ∃ b : Eˣ, f g' i = f g i * b ^ n i) → g⁻¹ * g' ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ ∏ i, bnd (n i) (a i) := by
  have := fun i => finite_grp (hn i) (ha i)
  obtain ⟨h0, h1⟩ := index_le_of_label H (Q := ∀ i, grp (n i) (a i))
    (fun g i => ⟨_, off_iff.1 (hf g i)⟩) fun g g' e =>
      h g g' fun i => cls_eq_iff.1 (congrArg Subtype.val (congrFun e i))
  rw [Nat.card_pi] at h1
  exact ⟨h0, h1.trans (prod_le_prod' fun i _ => card_le_bnd (hn i) (ha i))⟩

/-- **Cosets from multiplicative tuples of classes.** -/
theorem index_le_of_mul (H : Subgroup G) (n : ι → ℕ) (a : ι → 𝓞 E) (hn : ∀ i, 0 < n i)
    (ha : ∀ i, a i ≠ 0) (f : G → ι → Eˣ) (hf : ∀ g i, Off (n i) (a i) (f g i))
    (hmul : ∀ g g' i, ∃ b : Eˣ, f (g * g') i = f g i * f g' i * b ^ n i)
    (h : ∀ g, (∀ i, ∃ b : Eˣ, f g i = b ^ n i) → g ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ ∏ i, bnd (n i) (a i) := by
  refine index_le_of_cls H n a hn ha f hf fun g g' e => h _ fun i => ?_
  obtain ⟨b, hb⟩ := hmul g (g⁻¹ * g') i
  obtain ⟨b', hb'⟩ := e i
  rw [mul_inv_cancel_left, hb', mul_assoc] at hb
  exact ⟨b' / b, by rw [div_pow, eq_div_iff_mul_eq', mul_left_cancel hb]⟩

/-- The uniform case `r` coordinates with one exponent and one modulus. -/
theorem index_le_of_mul' (H : Subgroup G) {r : ℕ} (hn : 0 < n) (ha : a ≠ 0)
    (f : G → Fin r → Eˣ) (hf : ∀ g i, Off n a (f g i))
    (hmul : ∀ g g' i, ∃ b : Eˣ, f (g * g') i = f g i * f g' i * b ^ n)
    (h : ∀ g, (∀ i, ∃ b : Eˣ, f g i = b ^ n) → g ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ bnd n a ^ r := by
  simpa using index_le_of_mul H (fun _ => n) (fun _ => a) (fun _ => hn) (fun _ => ha) f hf
    hmul h

/-- **Cosets from tuples of roots** satisfying `KumRoot`: if two elements whose roots differ
coordinatewise by factors in `E` lie in one coset of `H`, the index is bounded. -/
theorem index_le_of_roots {F : Type} [Field F] [Algebra E F] (H : Subgroup G) (n d : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hd : ∀ i, 0 < d i) (f : G → ι → F)
    (hf : ∀ g i, KumRoot E (n i) (d i) (f g i))
    (h : ∀ g g', (∀ i, ∃ b : E, b ≠ 0 ∧ f g' i = algebraMap E F b * f g i) → g⁻¹ * g' ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ ∏ i, n i * bnd (n i) (d i : 𝓞 E) := by
  choose Y hY hY' using fun i => exists_root_reps (E := E) (F := F) (hn i) (hd i)
  choose y hy b hb e using fun g i => hY' i (f g i) (hf g i)
  obtain ⟨h0, h1⟩ := index_le_of_label H (Q := ∀ i, Y i) (fun g i => ⟨y g i, hy g i⟩)
    fun g g' eq => h g g' fun i => by
      have eq' : y g i = y g' i := congrArg Subtype.val (congrFun eq i)
      refine ⟨b g' i / b g i, div_ne_zero (hb _ _) (hb _ _), ?_⟩
      have : algebraMap E F (b g i) ≠ 0 := by simpa using hb g i
      rw [e g i, e g' i, eq', map_div₀]; field_simp
  rw [Nat.card_pi] at h1
  exact ⟨h0, h1.trans (prod_le_prod' fun i _ => by simpa using hY i)⟩

/-- Logarithmic form of a product of bounds. -/
theorem log_le_of_le_prod {N : ℕ} {C : ℝ} (hC : ∀ (E : Type) [Field E] [NumberField E]
    (n : ℕ) (a : 𝓞 E), 0 < n → n ≤ N → a ≠ 0 → log (bnd n a) ≤ C * size a)
    (n : ι → ℕ) (a : ι → 𝓞 E) (hn : ∀ i, 0 < n i) (hN : ∀ i, n i ≤ N) (ha : ∀ i, a i ≠ 0)
    {m : ℕ} (hm0 : m ≠ 0) (hm : m ≤ ∏ i, bnd (n i) (a i)) :
    log m ≤ C * ∑ i, size (a i) := by
  rw [mul_sum]
  refine (log_le_log (by positivity) (Nat.cast_le.2 hm)).trans ?_
  push_cast
  rw [log_prod fun i _ => by exact_mod_cast (bnd_pos (hn i) (ha i)).ne']
  exact sum_le_sum fun i _ => hC E _ _ (hn i) (hN i) (ha i)

end Cosets

end

end GapTheory.Sel
