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

public import TernaryKernel.Moving.Tor
public import TernaryKernel.Moving.Cont
public import TernaryKernel.Ray.Supp

/-! # Almost strong approximation in a torus -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Mv

noncomputable section

open TernaryKernel CoreLib OrbitLib TorusLib.Ray NumberField IsDedekindDomain WithZero Polynomial
open Classical
open scoped Matrix

/-! ### Places above a rational prime -/

section Above

variable (L : Type) [Field L] [NumberField L]

/-- The places of `L` above `v`. -/
def above (v : Place) : Finset (Plc L) :=
  (Ideal.finite_factors (I := v.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 L)))
    (fun h => v.ne_bot ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 L))).1 h))).toFinset

variable {L}

theorem mem_above {v : Place} {w : Plc L} : w ∈ above L v ↔ w.under (𝓞 ℚ) = v := by
  rw [above, Set.Finite.mem_toFinset]
  change w.asIdeal ∣ _ ↔ _
  rw [← Ideal.liesOver_iff_dvd_map w.isPrime.ne_top, Ideal.liesOver_iff,
    HeightOneSpectrum.ext_iff, eq_comm]
  rfl

/-- `x` is integral at every place above `v`. -/
def IntAb (v : Place) (x : L) : Prop := ∀ w ∈ above L v, w.valuation L x ≤ 1

theorem IntAb.exists_den {v : Place} {x : L} (hx : IntAb v x) :
    ∃ z : ℤ, Valued.v (z : Kv v) = 1 ∧ IsIntegral ℤ ((z : L) * x) := by
  let I : Ideal (𝓞 L) :=
    { carrier := {b | ∃ a : 𝓞 L, (b : L) * x = a}
      add_mem' := by
        rintro b c ⟨a, ha⟩ ⟨a', ha'⟩
        exact ⟨a + a', by push_cast; rw [add_mul, ha, ha']⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c b ⟨a, ha⟩
        exact ⟨c * a, by push_cast [smul_eq_mul]; rw [mul_assoc, ha]⟩ }
  have hI : ¬ I.under (𝓞 ℚ) ≤ v.asIdeal := fun hle => by
    obtain ⟨Q, hQ, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal I hle
    have : Q.LiesOver v.asIdeal := ⟨hQu.symm⟩
    let w : Plc L := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
    obtain ⟨a, d, hd⟩ := w.exists_primeCompl_mul_eq_of_integer x
      (hx w (mem_above.2 (HeightOneSpectrum.ext hQu)))
    exact d.2 (hQ ⟨a, by rw [mul_comm]; exact hd⟩)
  obtain ⟨d, hd, hdv⟩ := SetLike.not_le_iff_exists.1 hI
  obtain ⟨z, rfl⟩ := exists_int_eq d
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 L, ((algebraMap (𝓞 ℚ) (𝓞 L) z : 𝓞 L) : L) * x = a := hd
  refine ⟨z, by rw [valued_intCast]; exact v.intValuation_eq_one_iff.2 hdv, ?_⟩
  simp only [map_intCast] at ha
  rw [ha]; exact a.2

theorem intAb_of_isIntegral {v : Place} {x : L} (h : IsIntegral ℤ x) : IntAb v x :=
  fun w _ ↦ w.valuation_le_one (K := L) (⟨x, h⟩ : 𝓞 L)

theorem intAb_of_mul {v : Place} {x : L} {z : ℤ} (hz : Valued.v (z : Kv v) = 1)
    (h : IsIntegral ℤ ((z : L) * x)) : IntAb v x := fun w hw ↦ by
  have hz' : w.valuation L z = 1 := by
    have : (z : 𝓞 L) ∉ w.asIdeal := fun hm ↦ by
      have : (z : 𝓞 ℚ) ∈ v.asIdeal := by
        rw [← mem_above.1 hw]; change algebraMap (𝓞 ℚ) (𝓞 L) z ∈ w.asIdeal; simpa using hm
      rw [valued_intCast] at hz
      exact v.intValuation_eq_one_iff.1 hz this
    simpa using (w.valuation_eq_one_iff_notMem (K := L)).2 this
  have := intAb_of_isIntegral h w hw
  rwa [map_mul, hz', one_mul] at this

theorem IntAb.map {v : Place} {x : L} (hx : IntAb v x) (f : L →+* L) : IntAb v (f x) :=
  let ⟨z, hz, h⟩ := hx.exists_den
  intAb_of_mul hz (by simpa using h.map f.toIntAlgHom)

theorem IntAb.mul {v : Place} {x y : L} (hx : IntAb v x) (hy : IntAb v y) : IntAb v (x * y) :=
  fun w hw ↦ by rw [map_mul]; exact mul_le_one' (hx w hw) (hy w hw)

theorem IntAb.pow {v : Place} {x : L} (hx : IntAb v x) (n : ℕ) : IntAb v (x ^ n) :=
  fun w hw ↦ by rw [map_pow]; exact pow_le_one' (hx w hw) n

/-- Deep elements above `v` are divisible by a given nonzero integer. -/
theorem exists_intAb_div (v : Place) {a : ℕ} (ha : a ≠ 0) : ∃ m : ℕ, ∀ x : L,
    (∀ w ∈ above L v, w.valuation L x ≤ exp (-(m : ℤ))) → IntAb v ((a : L)⁻¹ * x) := by
  have ha' : (a : L) ≠ 0 := Nat.cast_ne_zero.2 ha
  refine ⟨(above L v).sup fun w ↦ (-log (w.valuation L a)).toNat, fun x hx w hw ↦ ?_⟩
  have h0 : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha'
  rw [map_mul, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 h0), ← exp_log h0]
  refine (hx w hw).trans (exp_le_exp.2 ?_)
  have := Finset.le_sup (f := fun w : Plc L ↦ (-log (w.valuation L a)).toNat) hw
  omega

/-- A place of prime norm above a good place forces the latter to split `K`. -/
theorem splits_of_prime {δ : ℕ} {v : Place} (h2 : v.prime ≠ 2) (hδ : ¬ v.prime ∣ δ)
    {w : Plc L} (hw : w.under (𝓞 ℚ) = v) (hp : (Ideal.absNorm w.asIdeal).Prime)
    {θ : L} (hθ : θ * θ = -(δ : L)) : SplitsQ δ v := by
  have hθi : IsIntegral ℤ θ := IsIntegral.of_pow two_pos (by
    rw [sq, hθ]; exact (isIntegral_natCast δ).neg)
  let θ' : 𝓞 L := ⟨θ, hθi⟩
  have hθ' : θ' * θ' = -(δ : 𝓞 L) := RingOfIntegers.ext (by
    change θ * θ = ((-(δ : 𝓞 L) : 𝓞 L) : L); rw [hθ]; simp)
  have hmem : ∀ z : ℤ, (z : 𝓞 L) ∈ w.asIdeal ↔ (z : 𝓞 ℚ) ∈ v.asIdeal := fun z ↦ by
    rw [← hw]; change _ ↔ algebraMap (𝓞 ℚ) (𝓞 L) z ∈ w.asIdeal; simp
  have hcard : Nat.card (𝓞 L ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have := Fact.mk hp
  have := w.isMaximal
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1
    (mem_zmultiples_of_prime_card hcard (g := 1)
      (g' := Ideal.Quotient.mk w.asIdeal θ') one_ne_zero)
  have hz' : θ' - z ∈ w.asIdeal := Ideal.Quotient.eq.1 (by simpa using hz.symm)
  have hd : ((z * z + δ : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    convert w.asIdeal.mul_mem_left (-(θ' + z)) hz' using 1
    push_cast; linear_combination hθ'
  have hdv : VDeep v 1 (((z * z + δ : ℤ)) : Kv v) := by
    rw [vdeep_one_iff, valued_intCast]; exact (v.intValuation_lt_one_iff_mem _).2 ((hmem _).1 hd)
  push_cast at hdv
  have ht : Valued.v (z : Kv v) = 1 := valued_eq_one (vdeep_intCast z) fun h ↦
    not_vdeep_one (valued_natCast_of_not_dvd hδ) (by
      simpa using VDeep.sub hdv (VDeep.mul0' h (vdeep_intCast z)))
  obtain ⟨s, hs, -⟩ := exists_sqrt (v := v) (t := z) (VDeep.neg (vdeep_natCast δ))
    (vdeep_intCast z) (by rwa [sub_neg_eq_add]) (by rw [map_mul, valued_two h2, ht, one_mul])
  exact ⟨s, hs⟩

end Above

/-! ### Scaling -/

variable {Z : Setup} {v : Place}

/-- Scaling a matrix by a rational. -/
def sc (q : ℚ) (A : M3 Z.K) : M3 Z.K := (q : Z.K) • A

theorem re_ratCast (q : ℚ) : (q : Z.K).re = q := by
  rw [← eq_ratCast (algebraMap ℚ Z.K)]; rfl

theorem im_ratCast (q : ℚ) : (q : Z.K).im = 0 := by
  rw [← eq_ratCast (algebraMap ℚ Z.K)]; rfl

theorem gd_sc_iff {k n : ℤ} {q : ℚ} (hq : Valued.v (q : Kv v) = exp (-k)) {A : M3 Z.K} :
    GD v (k + n) (sc q A) ↔ GD v n A := by
  have : ∀ x : Z.K, KD v (k + n) ((q : Z.K) * x) ↔ KD v n x := fun x ↦ by
    rw [kd_iff, kd_iff, qa_re_mul, qa_im_mul, re_ratCast, im_ratCast]
    simp only [zero_mul, mul_zero, sub_zero, add_zero, Rat.cast_mul, vdeep_mul_of_eq hq]
  exact forall₂_congr fun i j ↦ this _

theorem gd_sc_nat {c : ℕ} (hc : c ≠ 0) {n : ℤ} {A : M3 Z.K} :
    GD v (c.factorization v.prime + n) (sc c A) ↔ GD v n A :=
  gd_sc_iff (by rw [Rat.cast_natCast]; exact valued_natCast hc)

theorem gd_sc_int {z : ℤ} (hz : Valued.v (z : Kv v) = 1) {n : ℤ} {A : M3 Z.K} :
    GD v n (sc z A) ↔ GD v n A := by
  simpa using gd_sc_iff (v := v) (k := 0) (n := n) (q := z) (A := A) (by simpa using hz)

theorem gd_sc_mul {n : ℤ} {q : ℚ} (hq : VDeep v n (q : Kv v)) {A : M3 Z.K} (h : GD v 0 A) :
    GD v n (sc q A) := by
  have : KD v n (q : Z.K) := kd_iff.2 ⟨by rwa [re_ratCast], by rw [im_ratCast]; simpa using vdeep_zero n⟩
  simpa [sc] using GD.smul this h

theorem sc_sc (q r : ℚ) (A : M3 Z.K) : sc q (sc r A) = sc (q * r) A := by
  rw [sc, sc, sc, smul_smul, Rat.cast_mul]

theorem sc_add (q : ℚ) (A B : M3 Z.K) : sc q (A + B) = sc q A + sc q B := smul_add _ _ _

theorem sc_zero (q : ℚ) : sc q (0 : M3 Z.K) = 0 := smul_zero _

/-- Every matrix has a denominator. -/
theorem exists_den_gd (A : M3 Z.K) : ∃ c : ℕ, c ≠ 0 ∧ ∀ v, GD v 0 (sc c A) := by
  let c := ∏ p : Fin 3 × Fin 3, (A p.1 p.2).re.den * (A p.1 p.2).im.den
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ ↦ mul_ne_zero (Rat.den_nz _) (Rat.den_nz _)
  refine ⟨c, hc, fun v ↦ ?_⟩
  have key : ∀ q : ℚ, q.den ∣ c → VDeep v 0 ((c * q : ℚ) : Kv v) := fun q ⟨e, he⟩ ↦ by
    have : (c : ℚ) * q = ((e * q.num : ℤ) : ℚ) := by
      rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]
    rw [this, Rat.cast_intCast]; exact vdeep_intCast _
  intro i j
  have hd : (A i j).re.den * (A i j).im.den ∣ c :=
    Finset.dvd_prod_of_mem (fun p : Fin 3 × Fin 3 ↦ (A p.1 p.2).re.den * (A p.1 p.2).im.den)
      (Finset.mem_univ (i, j))
  change KD v 0 (((c : ℚ) : Z.K) * A i j)
  rw [kd_iff, qa_re_mul, qa_im_mul, re_ratCast, im_ratCast]
  simp only [zero_mul, mul_zero, sub_zero, add_zero]
  exact ⟨key _ (dvd_of_mul_right_dvd hd), key _ (dvd_of_mul_left_dvd hd)⟩

namespace Tor

variable (T : Tor Z)

theorem ψ_mul_rat (q : ℚ) (x : T.L) : T.ψ ((q : T.L) * x) = sc q (T.ψ x) := by
  rw [sc, ← map_smul, Algebra.smul_def, map_ratCast]

/-- A common denominator for the image of the integers. -/
theorem exists_cond : ∃ c : ℕ, c ≠ 0 ∧ ∀ x : T.L, IsIntegral ℤ x → ∀ v, GD v 0 (sc c (T.ψ x)) := by
  let b := RingOfIntegers.basis T.L
  let φ : 𝓞 T.L →+ M3 Z.K := T.ψ.toAddMonoidHom.comp (algebraMap (𝓞 T.L) T.L).toAddMonoidHom
  choose c hc hc' using fun i ↦ exists_den_gd (φ (b i))
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.2 fun i _ ↦ hc i, fun x hx v ↦ ?_⟩
  let H : AddSubgroup (𝓞 T.L) :=
    { carrier := {y | GD v 0 (sc (∏ i, c i : ℕ) (φ y))}
      add_mem' := fun {y z} hy hz ↦ by
        change GD v 0 (sc _ (φ (y + z))); rw [map_add, sc_add]; exact (depG Z v).add hy hz
      zero_mem' := by
        change GD v 0 (sc _ (φ 0)); rw [map_zero, sc_zero]; exact (depG Z v).zero 0
      neg_mem' := fun {y} hy ↦ by
        change GD v 0 (sc _ (φ (-y))); rw [map_neg, sc, smul_neg]; exact (depG Z v).neg hy }
  have hb : ∀ i, b i ∈ H := fun i ↦ by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
    change GD v 0 (sc _ (φ (b i)))
    rw [he, Nat.cast_mul, mul_comm, ← sc_sc]
    exact gd_sc_mul (by rw [Rat.cast_natCast]; exact vdeep_natCast e) (hc' i v)
  have : (⟨x, hx⟩ : 𝓞 T.L) ∈ H := by
    rw [← b.sum_repr (⟨x, hx⟩ : 𝓞 T.L)]
    exact sum_mem fun i _ ↦ zsmul_mem (hb i) _
  exact this

/-- A common denominator. -/
def cond : ℕ := T.exists_cond.choose

theorem cond_ne : T.cond ≠ 0 := T.exists_cond.choose_spec.1

variable {T}

theorem gd_of_intAb {x : T.L} (hx : IntAb v x) : GD v 0 (sc T.cond (T.ψ x)) := by
  obtain ⟨z, hz, h⟩ := hx.exists_den
  have := T.exists_cond.choose_spec.2 _ h v
  rwa [show ((z : T.L)) = ((z : ℚ) : T.L) by simp, ψ_mul_rat, sc_sc, mul_comm, ← sc_sc,
    gd_sc_int hz] at this

theorem exists_near (v : Place) (m : ℕ) : ∃ m' : ℕ, ∀ x : T.L,
    (∀ w ∈ above T.L v, w.valuation T.L x ≤ exp (-(m' : ℤ))) → GD v m (T.ψ x) := by
  set k := m + T.cond.factorization v.prime
  set a := v.prime ^ k
  have ha : a ≠ 0 := pow_ne_zero _ (prime_prime v).ne_zero
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 ha
  obtain ⟨m', hm'⟩ := exists_intAb_div (L := T.L) v ha
  refine ⟨m', fun x hx ↦ (gd_sc_nat T.cond_ne).1 ?_⟩
  have h := gd_of_intAb (hm' x hx)
  rw [show (a : T.L)⁻¹ = (((a : ℚ)⁻¹ : ℚ) : T.L) by simp, ψ_mul_rat, sc_sc, mul_comm, ← sc_sc] at h
  have h2 := (gd_sc_nat (v := v) ha).2 h
  rw [sc_sc, mul_inv_cancel₀ ha', sc, Rat.cast_one, one_smul, add_zero] at h2
  simp only [a, Nat.Prime.factorization_pow (prime_prime v), Finsupp.single_eq_same] at h2
  exact LDp.mono h2 (by simp only [k]; omega)

theorem phiM_one : phiM (1 : M3 Z.K) = 1 := by
  have : mi (1 : M3 Z.K) = 1 := mi_eq (one_mul _)
  simp [phiM, adj_one, this, dt3_eq]

theorem exists_el_near (hv : v ≠ Z.p) (m : ℕ) : ∃ m' : ℕ, ∀ x : T.Lˣ,
    (∀ w ∈ above T.L v, w.valuation T.L ((x : T.L) - 1) ≤ exp (-(m' : ℤ))) →
      Z.toLoc v (T.el x) ∈ Ksub v Z m := by
  obtain ⟨m₁, h₁⟩ := ev_phi (Z := Z) (v := v) (Cn.id' (x₀ := 1)) (by simp) m
  obtain ⟨m₂, h₂⟩ := exists_near (T := T) v m₁
  refine ⟨m₂, fun x hx ↦ (mem_Ksub_toLoc hv).2 ?_⟩
  have := (h₁ (T.ψ x) (by
    change GD v m₁ (T.ψ x - 1); rw [← map_one T.ψ, ← map_sub]; exact h₂ _ hx)).2
  rwa [phiM_one, ← T.ψ_phi x.ne_zero] at this

theorem gd_of_intAb' (hc : ¬ v.prime ∣ T.cond) {x : T.L} (hx : IntAb v x) : GD v 0 (T.ψ x) := by
  have := gd_of_intAb hx
  rw [← zero_add (0 : ℤ)] at this
  have h := gd_sc_nat (v := v) (n := 0) (A := T.ψ x) T.cond_ne
  rw [Nat.factorization_eq_zero_of_not_dvd hc] at h
  exact h.1 this

theorem gd_adj (hv : Z.GoodPl v) {A : M3 Z.K} (h : GD v 0 A) : GD v 0 (adj A) := by
  obtain ⟨-, -, g1, g2⟩ := good_facts hv
  have hn : ∀ m : ℕ, KD v 0 (m : Z.K) := fun m ↦ by rw [KD, map_natCast]; exact qdp_natCast m
  have hi : ∀ m : ℕ, ¬ v.prime ∣ m → KD v 0 (m : Z.K)⁻¹ := fun m hm ↦ by
    rw [show (m : Z.K)⁻¹ = (((m : ℚ)⁻¹ : ℚ) : Z.K) by simp, kd_iff, re_ratCast, im_ratCast,
      Rat.cast_inv,
      Rat.cast_natCast, Rat.cast_zero]
    exact ⟨vdeep_inv (valued_natCast_of_not_dvd hm), vdeep_zero _⟩
  have hd : ∀ a b c : Z.K, KD v 0 a → KD v 0 b → KD v 0 c → GD v 0 (Matrix.diagonal ![a, b, c]) :=
    fun a b c ha hb hc i j ↦ by
      change KD v 0 (Matrix.diagonal ![a, b, c] i j)
      rw [Matrix.diagonal_apply]; split_ifs
      · fin_cases i
        exacts [ha, hb, hc]
      · exact (depK Z v).zero 0
  have h1 : KD v 0 (1 : Z.K) := by simpa using hn 1
  have hA : GD v 0 (A.map cjQ)ᵀ := fun i j ↦ KD.cj (x := A j i) (h j i)
  exact GD.mul' (GD.mul' (hd _ _ _ h1 (hi _ g1) (hi _ g2)) hA) (hd _ _ _ h1 (hn _) (hn _))

theorem mem_Ksub0_el (hv : Z.GoodPl v) (hc : ¬ v.prime ∣ T.cond) {x : T.Lˣ}
    (hx : ∀ w ∈ above T.L v, w.valuation T.L x = 1) : Z.toLoc v (T.el x) ∈ Ksub v Z 0 := by
  have h1 := gd_of_intAb' hc (x := x) fun w hw ↦ (hx w hw).le
  have h2 := gd_of_intAb' hc (x := (x : T.L)⁻¹) fun w hw ↦ by rw [map_inv₀, hx w hw, inv_one]
  have h3 : GD v 0 (T.ψ (x * (T.σ x)⁻¹)) := by
    rw [map_mul, ← map_inv₀, ψ_σ]; exact h1.mul' (gd_adj hv h2)
  have h4 : GD v 0 (T.ψ (x * (T.σ x)⁻¹)⁻¹) := by
    rw [mul_inv, inv_inv, map_mul, ψ_σ]; exact h2.mul' (gd_adj hv h1)
  rw [mem_Ksub0, show mat (Z.toLoc v (T.el x)) = _ from lval_toLoc hv.1 _, mat_el, phi,
    map_smul, map_pow, show (T.N (x * (T.σ x)⁻¹))⁻¹ = T.N (x * (T.σ x)⁻¹)⁻¹ from
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ (by simp), map_one]) |>.symm]
  have := GD.smul h4.det (h3.pow 3)
  rwa [add_zero] at this

theorem splits (hv : Z.GoodPl v) {w : Plc T.L} (hw : w.under (𝓞 ℚ) = v)
    (hp : (Ideal.absNorm w.asIdeal).Prime) : Z.Spl v :=
  splits_of_prime (good_facts hv).1 (good_facts hv).2.1 hw hp
    (θ := algebraMap Z.K T.L ⟨0, 1⟩) (by
      rw [← map_mul, show (⟨0, 1⟩ * ⟨0, 1⟩ : Z.K) = -(Z.δ : Z.K) by ext <;> simp]; simp)

/-- **Almost strong approximation in the torus.** -/
theorem exists_approx {W : Set Place} {B : Finset Place} (hW : ∀ w ∉ B, Z.Adm w → w ∈ W)
    (hv : v ≠ Z.p) (α : T.Lˣ) {n : ℕ} (hn : n ≠ 0) :
    ∃ β : T.Lˣ, (Z.toLoc v (T.el α))⁻¹ * Z.toLoc v (T.el β) ∈
        Ksub v Z (n.factorization v.prime) ∧
      ∀ w, w ≠ v → w ∉ W → Z.toLoc w (T.el β) ∈ Ksub w Z (n.factorization w.prime) := by
  set S : Finset Place := insert v (((finite_bad' Z).union (finite_dvd T.cond_ne)).union
    (finite_dvd hn)).toFinset
  have hnear : ∀ w : Place, ∃ m' : ℕ, ∀ x : T.Lˣ,
      (∀ w' ∈ above T.L w, w'.valuation T.L ((x : T.L) - 1) ≤ exp (-(m' : ℤ))) →
        Z.toLoc w (T.el x) ∈ Ksub w Z (n.factorization w.prime) := fun w ↦ by
    by_cases hw : w = Z.p
    · subst hw; exact ⟨0, fun x _ ↦ inK_p _ _⟩
    · exact exists_el_near hw _
  choose m' hm' using hnear
  set TL := S.biUnion (above T.L)
  obtain ⟨β, hβ, hβ'⟩ := exists_approx_good B TL (S.sup m')
    fun w' ↦ if w'.under (𝓞 ℚ) = v then α else 1
  have key : ∀ w ∈ S, Z.toLoc w (T.el ((if w = v then α else 1)⁻¹ * β)) ∈ Ksub w Z (n.factorization w.prime) :=
    fun w hw ↦ hm' w _ fun w' hw' ↦ by
      have := hβ w' (Finset.mem_biUnion.2 ⟨w, hw, hw'⟩)
      rw [mem_above.1 hw'] at this
      rw [← div_eq_inv_mul, Units.val_div_eq_div_val]
      exact this.trans (exp_le_exp.2 (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup (f := m') hw))))
  refine ⟨β, ?_, fun w hwv hwW ↦ ?_⟩
  · have := key v (Finset.mem_insert_self _ _)
    rwa [ite_eq_left rfl, el_inv_mul, map_mul, map_inv] at this
  · by_cases hw : w ∈ S
    · have := key w hw
      rwa [ite_eq_right hwv, inv_one, one_mul] at this
    · simp only [S, Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_union,
        Set.mem_ofPred_eq, not_or, not_not] at hw
      obtain ⟨-, ⟨hg, hc⟩, hd⟩ := hw
      rw [Nat.factorization_eq_zero_of_not_dvd hd]
      refine mem_Ksub0_el hg hc (x := β) fun w' hw' ↦ hβ' w' (fun h ↦ ?_) fun h ↦ ?_
      · obtain ⟨u, hu, h⟩ := Finset.mem_biUnion.1 h
        obtain rfl := (mem_above.1 h).symm.trans (mem_above.1 hw')
        simp [S, hwv, hg, hc, hd] at hu
      · have hu := mem_above.1 hw'
        exact hwW (hW w (hu ▸ h.2.2) ⟨hg, splits hg hu h.1⟩)

end Tor

end

end TorusLib.Mv
