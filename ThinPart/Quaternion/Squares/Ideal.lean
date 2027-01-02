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

public import ThinPart.Quaternion.Squares.Ord

@[expose] public section

set_option linter.all false

/-!
# Valuations of ideals and the part of an ideal outside a finite set
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapTheory.QF.Squares

open IsDedekindDomain NumberField Ideal UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K] {I J : Ideal (𝓞 K)}

/-- The exponent of `v` in `I`. -/
noncomputable def ex (v : Pl K) (I : Ideal (𝓞 K)) : ℕ := multiplicity v.asIdeal I

theorem fin_mult (v : Pl K) (hI : I ≠ 0) : FiniteMultiplicity v.asIdeal I :=
  .of_prime_left v.prime hI

theorem ex_mul (v : Pl K) (hI : I ≠ 0) (hJ : J ≠ 0) : ex v (I * J) = ex v I + ex v J :=
  multiplicity_mul v.prime (fin_mult v (mul_ne_zero hI hJ))

theorem ex_eq_zero (v : Pl K) (hI : I ≠ 0) : ex v I = 0 ↔ ¬ v.asIdeal ∣ I :=
  multiplicity_eq_zero (fin_mult v hI)

theorem ex_one (v : Pl K) : ex v 1 = 0 := (ex_eq_zero v one_ne_zero).2 v.prime.not_dvd_one
@[simp] theorem ex_top (v : Pl K) : ex v ⊤ = 0 := by rw [← one_eq_top, ex_one]

theorem ex_pow (v : Pl K) (hI : I ≠ 0) (n : ℕ) : ex v (I ^ n) = n * ex v I := by
  induction n with
  | zero => simp [ex_one]
  | succ n ih => rw [pow_succ, ex_mul v (pow_ne_zero _ hI) hI, ih]; ring

theorem dvd_iff_ex (hI : I ≠ 0) (hJ : J ≠ 0) : I ∣ J ↔ ∀ v, ex v I ≤ ex v J := by
  rw [dvd_iff_multiplicity_le hI hJ]
  exact ⟨fun h v => h _ v.prime, fun h p hp => h (HeightOneSpectrum.ofPrime hp)⟩

theorem eq_of_ex (hI : I ≠ 0) (hJ : J ≠ 0) (h : ∀ v, ex v I = ex v J) : I = J :=
  le_antisymm (le_of_dvd ((dvd_iff_ex hJ hI).2 fun v => (h v).ge))
    (le_of_dvd ((dvd_iff_ex hI hJ).2 fun v => (h v).le))

theorem span_ne {a : 𝓞 K} (ha : a ≠ 0) : (span {a} : Ideal (𝓞 K)) ≠ 0 := by simpa using ha

theorem ord_eq_ex (v : Pl K) {a : 𝓞 K} (ha : a ≠ 0) : ord v (up a) = ex v (span {a}) :=
  ord_coe_eq_multiplicity v ha

/-- The prime factors of `I`. -/
noncomputable def fac (I : Ideal (𝓞 K)) : Finset (Pl K) :=
  open scoped Classical in if h : I = 0 then ∅ else (Ideal.finite_factors h).toFinset

theorem mem_fac {v : Pl K} (hI : I ≠ 0) : v ∈ fac I ↔ v.asIdeal ∣ I := by
  rw [fac, dite_eq_right hI]; simp

theorem ex_eq_zero_of_notMem {v : Pl K} (hI : I ≠ 0) (h : v ∉ fac I) : ex v I = 0 :=
  (ex_eq_zero v hI).2 ((mem_fac hI).not.1 h)

theorem ex_pos_of_mem {v : Pl K} (hI : I ≠ 0) (h : v ∈ fac I) : 0 < ex v I :=
  Nat.pos_of_ne_zero fun e => (ex_eq_zero v hI).1 e ((mem_fac hI).1 h)

/-- `∏_{v ∈ s} v ^ e v`. -/
noncomputable def pp (s : Finset (Pl K)) (e : Pl K → ℕ) : Ideal (𝓞 K) := ∏ v ∈ s, v.asIdeal ^ e v

theorem pp_ne (s : Finset (Pl K)) (e : Pl K → ℕ) : pp s e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot

theorem ex_pl [DecidableEq (Pl K)] (v w : Pl K) : ex v w.asIdeal = if w = v then 1 else 0 := by
  split_ifs with h
  · subst h; simpa [ex] using multiplicity_pow_self_of_prime w.prime 1
  · exact (ex_eq_zero v w.ne_bot).2 fun hd => h (HeightOneSpectrum.ext
      (w.isMaximal.eq_of_le v.isPrime.ne_top (le_of_dvd hd)))

open scoped Classical in
theorem ex_pp (s : Finset (Pl K)) (e : Pl K → ℕ) (v : Pl K) :
    ex v (pp s e) = if v ∈ s then e v else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [pp, ex_one]
  | insert w s hw ih =>
    rw [show pp (insert w s) e = w.asIdeal ^ e w * pp s e from Finset.prod_insert hw,
      ex_mul v (pow_ne_zero _ w.ne_bot) (pp_ne s e), ex_pow v w.ne_bot, ex_pl, ih]
    by_cases h : w = v
    · subst h; simp [hw]
    · simp [h, Ne.symm h]

theorem fac_pp {s : Finset (Pl K)} {e : Pl K → ℕ} {v : Pl K} :
    v ∈ fac (pp s e) ↔ v ∈ s ∧ e v ≠ 0 := by
  rw [mem_fac (pp_ne s e), ← multiplicity_ne_zero (fin_mult v (pp_ne s e))]
  change ex v _ ≠ 0 ↔ _
  rw [ex_pp]; split_ifs <;> simp [*]

/-- The product of the places of `s`. -/
noncomputable def rad (s : Finset (Pl K)) : Ideal (𝓞 K) := pp s fun _ => 1

theorem rad_ne (s : Finset (Pl K)) : rad s ≠ 0 := pp_ne _ _

theorem mem_fac_rad {s : Finset (Pl K)} {v : Pl K} : v ∈ fac (rad s) ↔ v ∈ s := by
  simp [rad, fac_pp]

theorem dvd_rad {s : Finset (Pl K)} {v : Pl K} : v.asIdeal ∣ rad s ↔ v ∈ s := by
  rw [← mem_fac (rad_ne s), mem_fac_rad]

theorem ex_rad [DecidableEq (Pl K)] (s : Finset (Pl K)) (v : Pl K) :
    ex v (rad s) = if v ∈ s then 1 else 0 := by
  rw [rad, ex_pp]; congr

/-! ### The part outside `T` -/

open scoped Classical in
/-- The part of `I` supported outside `T`. -/
noncomputable def outI (T : Finset (Pl K)) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) := pp (fac I \ T) (ex · I)

/-- `[b]`: the part of `(b)` supported outside `T`. -/
noncomputable def out (T : Finset (Pl K)) (b : 𝓞 K) : Ideal (𝓞 K) := outI T (span {b})

variable (T : Finset (Pl K))

theorem outI_ne (I : Ideal (𝓞 K)) : outI T I ≠ 0 := pp_ne _ _

theorem out_ne (b : 𝓞 K) : out T b ≠ 0 := pp_ne _ _

theorem ex_outI_of_mem {v : Pl K} (hv : v ∈ T) (I : Ideal (𝓞 K)) : ex v (outI T I) = 0 := by
  classical
  rw [outI, ex_pp, ite_eq_right (by simp [hv])]

theorem ex_outI_of_notMem {v : Pl K} (hv : v ∉ T) (hI : I ≠ 0) : ex v (outI T I) = ex v I := by
  classical
  rw [outI, ex_pp]
  split_ifs with h
  · rfl
  · exact (ex_eq_zero_of_notMem hI (by simpa [hv] using h)).symm

theorem ord_out {v : Pl K} (hv : v ∉ T) {b : 𝓞 K} (hb : b ≠ 0) :
    (ex v (out T b) : ℤ) = ord v (up b) := by rw [out, ex_outI_of_notMem T hv (span_ne hb), ord_eq_ex v hb]

theorem outI_dvd (hI : I ≠ 0) : outI T I ∣ I := by
  rw [dvd_iff_ex (outI_ne T I) hI]
  intro v
  by_cases hv : v ∈ T
  · rw [ex_outI_of_mem T hv]; exact Nat.zero_le _
  · rw [ex_outI_of_notMem T hv hI]

theorem outI_mul (hI : I ≠ 0) (hJ : J ≠ 0) : outI T (I * J) = outI T I * outI T J := by
  refine eq_of_ex (outI_ne _ _) (mul_ne_zero (outI_ne _ _) (outI_ne _ _)) fun v => ?_
  rw [ex_mul v (outI_ne _ _) (outI_ne _ _)]
  by_cases hv : v ∈ T
  · simp [ex_outI_of_mem T hv]
  · rw [ex_outI_of_notMem T hv hI, ex_outI_of_notMem T hv hJ,
      ex_outI_of_notMem T hv (mul_ne_zero hI hJ), ex_mul v hI hJ]

theorem out_mul {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) : out T (a * b) = out T a * out T b := by
  rw [out, ← span_singleton_mul_span_singleton, outI_mul T (span_ne ha) (span_ne hb)]; rfl

/-- `I` is a nonzero ideal prime to `T`. -/
def Prime' (T : Finset (Pl K)) (I : Ideal (𝓞 K)) : Prop := I ≠ 0 ∧ ∀ v ∈ T, ex v I = 0

theorem prime_outI (I : Ideal (𝓞 K)) : Prime' T (outI T I) :=
  ⟨outI_ne T I, fun _ hv => ex_outI_of_mem T hv I⟩

theorem Prime'.outI_eq {T : Finset (Pl K)} (h : Prime' T I) : outI T I = I :=
  eq_of_ex (outI_ne _ _) h.1 fun v => by
    by_cases hv : v ∈ T
    · rw [ex_outI_of_mem T hv, h.2 v hv]
    · rw [ex_outI_of_notMem T hv h.1]

theorem Prime'.mul {T : Finset (Pl K)} (h : Prime' T I) (h' : Prime' T J) : Prime' T (I * J) :=
  ⟨mul_ne_zero h.1 h'.1, fun v hv => by rw [ex_mul v h.1 h'.1, h.2 v hv, h'.2 v hv]⟩

theorem Prime'.of_dvd {T : Finset (Pl K)} (h : Prime' T J) (hd : I ∣ J) : Prime' T I :=
  have hI := ne_zero_of_dvd_ne_zero h.1 hd
  ⟨hI, fun v hv => Nat.le_zero.1 ((dvd_iff_ex hI h.1).1 hd v |>.trans (h.2 v hv).le)⟩

theorem prime_iff_disj : Prime' T I ↔ I ≠ 0 ∧ ∀ q, Prime q → q ∣ I → ¬ q ∣ rad T := by
  constructor
  · rintro ⟨hI, h⟩
    refine ⟨hI, fun q hq hd hd' => ?_⟩
    exact (ex_eq_zero _ hI).1 (h (HeightOneSpectrum.ofPrime hq) (dvd_rad.1 hd')) hd
  · rintro ⟨hI, h⟩
    exact ⟨hI, fun v hv => (ex_eq_zero v hI).2 fun hd => h _ v.prime hd (dvd_rad.2 hv)⟩

theorem outI_split (hI : I ≠ 0) : I = pp T (ex · I) * outI T I := by
  refine eq_of_ex hI (mul_ne_zero (pp_ne _ _) (outI_ne _ _)) fun v => ?_
  rw [ex_mul v (pp_ne _ _) (outI_ne _ _), ex_pp]
  by_cases hv : v ∈ T
  · simp [hv, ex_outI_of_mem T hv]
  · simp [hv, ex_outI_of_notMem T hv hI]

/-! ### Class group -/

/-- The places of `T` generate the class group. -/
def GenCl (T : Finset (Pl K)) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ 0 → ∃ (r : Ideal (𝓞 K)) (b : 𝓞 K), r ≠ 0 ∧ b ≠ 0 ∧
    (∀ v ∈ fac r, v ∈ T) ∧ I * r = span {b}

theorem exists_genCl (A : Finset (Pl K)) : ∃ T : Finset (Pl K), Disjoint T A ∧ GenCl T := by
  classical
  choose r hr hcop using fun C : ClassGroup (𝓞 K) =>
    ClassGroup.exists_mk0_eq_and_isCoprime C (rad_ne A)
  have hr0 : ∀ C, (r C : Ideal (𝓞 K)) ≠ 0 := fun C => nonZeroDivisors.coe_ne_zero (r C)
  refine ⟨Finset.univ.biUnion fun C => fac (r C : Ideal (𝓞 K)), ?_, fun I hI => ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hvA
    obtain ⟨C, -, hC⟩ := Finset.mem_biUnion.1 hv
    exact v.isPrime.ne_top (top_le_iff.1 ((isCoprime_iff_sup_eq.1 (hcop C)).symm.le.trans
      (sup_le (le_of_dvd ((mem_fac (hr0 C)).1 hC)) (le_of_dvd (dvd_rad.2 hvA)))))
  · let I' : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
    obtain ⟨b, hb, e⟩ := ClassGroup.mk0_eq_mk0_inv_iff.1 (hr (ClassGroup.mk0 I')⁻¹)
    exact ⟨r _, b, hr0 _, hb, fun v hv => Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hv⟩,
      (mul_comm _ _).trans e⟩

variable {T}

theorem GenCl.mono {T' : Finset (Pl K)} (h : GenCl T) (hT : T ⊆ T') : GenCl T' := fun I hI => by
  obtain ⟨r, b, hr, hb, hs, e⟩ := h I hI
  exact ⟨r, b, hr, hb, fun v hv => hT (hs v hv), e⟩

/-- Every ideal has an integral generator outside `T`. -/
theorem GenCl.exists_gen (h : GenCl T) (hI : I ≠ 0) :
    ∃ b : 𝓞 K, b ≠ 0 ∧ out T b = outI T I := by
  obtain ⟨r, b, hr, hb, hs, e⟩ := h I hI
  refine ⟨b, hb, ?_⟩
  rw [out, ← e, outI_mul T hI hr]
  conv_rhs => rw [← mul_one (outI T I)]
  congr 1
  refine eq_of_ex (outI_ne _ _) one_ne_zero fun v => ?_
  rw [ex_one]
  by_cases hv : v ∈ T
  · exact ex_outI_of_mem T hv r
  · rw [ex_outI_of_notMem T hv hr]; exact ex_eq_zero_of_notMem hr fun h => hv (hs v h)

theorem GenCl.exists_gen' (h : GenCl T) (hI : I ≠ 0) :
    ∃ b : 𝓞 K, b ≠ 0 ∧ ∀ v ∉ T, ord v (up b) = ex v I := by
  obtain ⟨b, hb, e⟩ := h.exists_gen hI
  exact ⟨b, hb, fun v hv => by rw [← ord_out T hv hb, e, ex_outI_of_notMem T hv hI]⟩

end GapTheory.QF.Squares
