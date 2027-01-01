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

public import QuaternionKernel.Clean.Fam

/-!
# Sieve estimates for the family
-/

@[expose] public section

namespace QuaternionKernel.Clean

open Finset Real Filter
open scoped Finset
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

open NumberField Ideal IsDedekindDomain
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

/-- The sifting primes below `w`. -/
def primes (M : Ideal (𝓞 K)) (w : ℕ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  {q ∈ Boxes.primesBelow K w | 5 ≤ absNorm q.asIdeal ∧ ¬ q.asIdeal ∣ M}

lemma mem_primes {M : Ideal (𝓞 K)} {w : ℕ} {q : HeightOneSpectrum (𝓞 K)} :
    q ∈ primes M w ↔ absNorm q.asIdeal < w ∧ 5 ≤ absNorm q.asIdeal ∧ ¬ q.asIdeal ∣ M := by
  simp [primes]

lemma primes_mono (M : Ideal (𝓞 K)) {v w : ℕ} (h : v ≤ w) : primes M v ⊆ primes M w :=
  fun q hq => by
    rw [mem_primes] at hq ⊢; exact ⟨hq.1.trans_le h, hq.2⟩

lemma pnorm_primes {M : Ideal (𝓞 K)} {w : ℕ} :
    ∀ q ∈ primes M w, 5 ≤ absNm q.asIdeal ∧ absNm q.asIdeal < w := fun q hq => by
  obtain ⟨h1, h2, -⟩ := mem_primes.1 hq
  exact ⟨by unfold absNm; exact_mod_cast h2, by unfold absNm; exact_mod_cast h1⟩

/-- Density of the excluded residues. -/
def gq (A c : 𝓞 K) (q : HeightOneSpectrum (𝓞 K)) : ℝ := ((roots q.asIdeal A c).card : ℝ) / absNm q.asIdeal

lemma gq_bounds (A c : 𝓞 K) (q : HeightOneSpectrum (𝓞 K)) :
    0 ≤ gq A c q ∧ gq A c q ≤ ((2 : ℕ) : ℝ) / (absNorm q.asIdeal : ℝ) :=
  ⟨div_nonneg (by positivity) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (by exact_mod_cast card_roots_le _ _ _) (Nat.cast_nonneg _)⟩

/-- Density of survivors. -/
def dens (M : Ideal (𝓞 K)) (A c : 𝓞 K) (w : ℕ) : ℝ := ∏ q ∈ primes M w, (1 - gq A c q)

variable {cm : ℝ} (hm : Mertens K cm)
include hm

lemma mertens (A c : 𝓞 K) {y y' : ℕ} (hy : 5 ≤ y) (hyy : y ≤ y')
    (P : Finset (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ q ∈ P, y ≤ absNorm q.asIdeal ∧ absNorm q.asIdeal ≤ y') :
    cm * (log y / log y') ^ (2 * Module.finrank ℚ K) ≤ ∏ q ∈ P, (1 - gq A c q) :=
  hm.2 y y' (by exact_mod_cast hy) (by exact_mod_cast hyy) P (gq A c)
    (fun q hq => ⟨Nat.cast_le.2 (hP q hq).1, Nat.cast_le.2 (hP q hq).2⟩)
    fun q _ => gq_bounds A c q

lemma dens_ge (M : Ideal (𝓞 K)) (A c : 𝓞 K) {w : ℕ} (hw : 5 ≤ w) :
    cm / log w ^ (2 * Module.finrank ℚ K) ≤ dens M A c w := by
  refine le_trans ?_ (mertens hm A c le_rfl hw (primes M w) fun q hq =>
    ⟨(mem_primes.1 hq).2.1, (mem_primes.1 hq).1.le⟩)
  have h5 := one_le_log (le_refl 5)
  have := one_le_log hw
  have := hm.1
  rw [div_eq_mul_one_div, ← one_div_pow]
  gcongr

omit hm in
lemma dens_nonneg (M : Ideal (𝓞 K)) (A c : 𝓞 K) (w : ℕ) : 0 ≤ dens M A c w :=
  prod_nonneg fun q hq => by
    have := Boxes.le_half_of_le_div le_rfl (pnorm_primes q hq).1 (gq_bounds A c q).2
    linarith

lemma dens_ratio (M : Ideal (𝓞 K)) (A c : 𝓞 K) {v w : ℕ} (hv : 5 ≤ v) (hvw : v ≤ w) :
    cm * (log v / log w) ^ (2 * Module.finrank ℚ K) * dens M A c v ≤ dens M A c w := by
  rw [show dens M A c w = (∏ q ∈ primes M w \ primes M v, (1 - gq A c q)) * dens M A c v from
    (prod_sdiff (primes_mono M hvw)).symm]
  refine mul_le_mul_of_nonneg_right (mertens hm A c hv hvw _ fun q hq => ?_) (dens_nonneg M A c v)
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hq
  rw [mem_primes] at h1 h2
  exact ⟨by by_contra h; exact h2 ⟨by omega, h1.2⟩, h1.1.le⟩

omit hm

/-- One instance of the family. -/
structure Inst (K β : Type) [Field K] [NumberField K] where
  M : Ideal (𝓞 K)
  out : 𝓞 K → Ideal (𝓞 K)
  A : 𝓞 K
  c : 𝓞 K
  z₀ : 𝓞 K
  B : β

namespace Inst

variable {β : Type} (Rg : Regions K β) (I : Inst K β)

/-- The second form. -/
def h (z : 𝓞 K) : 𝓞 K := I.A + I.c ^ 2 * z

/-- The points. -/
def Ξ : Finset (𝓞 K) := Rg.pts I.B I.M I.z₀

/-- The abstract family. -/
def fam : Family (Idl K) (𝓞 K) :=
  ⟨Rg.size I.B I.M, I.Ξ Rg, fun z => Idl.of (I.out z), fun z => Idl.of (I.out (I.h z))⟩

/-- `n` is the part of `(x)` prime to `M`. -/
def IsPart (M n : Ideal (𝓞 K)) (x : 𝓞 K) : Prop :=
  n ≠ 0 ∧ Disj n M ∧ ∀ a, a ≠ 0 → Disj a M → (a ∣ n ↔ x ∈ a)

lemma IsPart.mem {M n q : Ideal (𝓞 K)} {x : 𝓞 K} (h : IsPart M n x) (hq : Prime q)
    (hqM : ¬ q ∣ M) : q ∣ n ↔ x ∈ q := h.2.2 q hq.ne_zero (disj_prime hq hqM)

lemma IsPart.mem_of {M n a : Ideal (𝓞 K)} {x : 𝓞 K} (h : IsPart M n x) (ha : a ≠ 0)
    (haM : Disj a M) (hd : a ∣ n) : x ∈ a := (h.2.2 a ha haM).1 hd

/-- Hypotheses on an instance. -/
structure Hyp : Prop where
  M_ne : I.M ≠ 0
  small : ∀ q : Ideal (𝓞 K), Prime q → absNorm q < 5 → q ∣ I.M
  supp : SuppM I.M I.A
  part_z : ∀ z ∈ I.Ξ Rg, IsPart I.M (I.out z) z
  part_h : ∀ z ∈ I.Ξ Rg, IsPart I.M (I.out (I.h z)) (I.h z)

variable {Rg I}

lemma Hyp.fz (H : I.Hyp Rg) {z : 𝓞 K} (hz : z ∈ I.Ξ Rg) :
    ((I.fam Rg).z z : Ideal (𝓞 K)) = I.out z := Idl.coe_of (H.part_z z hz).1

lemma Hyp.fh (H : I.Hyp Rg) {z : 𝓞 K} (hz : z ∈ I.Ξ Rg) :
    ((I.fam Rg).h z : Ideal (𝓞 K)) = I.out (I.h z) := Idl.coe_of (H.part_h z hz).1

lemma Hyp.dz (H : I.Hyp Rg) {z : 𝓞 K} (hz : z ∈ I.Ξ Rg) {a : Idl K} (ha : Disj a I.M) :
    a ∣ (I.fam Rg).z z ↔ z ∈ (a : Ideal (𝓞 K)) := by
  rw [Idl.dvd_iff, H.fz hz]; exact (H.part_z z hz).2.2 a (Idl.ne a) ha

lemma Hyp.dh (H : I.Hyp Rg) {z : 𝓞 K} (hz : z ∈ I.Ξ Rg) {a : Idl K} (ha : Disj a I.M) :
    a ∣ (I.fam Rg).h z ↔ I.h z ∈ (a : Ideal (𝓞 K)) := by
  rw [Idl.dvd_iff, H.fh hz]; exact (H.part_h z hz).2.2 a (Idl.ne a) ha

lemma Hyp.cop (H : I.Hyp Rg) {z : 𝓞 K} (hz : z ∈ I.Ξ Rg) :
    Disj (I.out z) (I.out (I.h z)) := fun q hq h1 h2 =>
  have hqM := (H.part_z z hz).2.1 q hq h1
  not_both H.supp hq hqM (((H.part_z z hz).mem hq hqM).1 h1) (((H.part_h z hz).mem hq hqM).1 h2)

lemma Hyp.coset (H : I.Hyp Rg) {z : 𝓞 K} (hz : z ∈ I.Ξ Rg) :
    z - I.z₀ ∈ I.M ∧ z ∈ Rg.pts I.B ⊤ 0 := (Rg.mem _ _ _ _ H.M_ne).1 hz

/-- The survivors of the sieve on `u + J`. -/
def surv (Rg : Regions K β) (I : Inst K β) (J : Ideal (𝓞 K)) (u : 𝓞 K) (w : ℕ) :
    Finset (𝓞 K) :=
  (Rg.pts I.B J u).filter fun z => ∀ q ∈ primes I.M w, ∀ r ∈ roots q.asIdeal I.A I.c,
    z - r ∉ q.asIdeal

lemma Hyp.sieve {κ : ℕ} (hκ : Rg.Sieve κ) (H : I.Hyp Rg) {J : Ideal (𝓞 K)} (u : 𝓞 K) {w : ℕ}
    (hJ : J ≠ 0) (hw : 5 ≤ w) (hcop : ∀ q ∈ primes I.M w, ¬ q.asIdeal ∣ J) :
    |((I.surv Rg J u w).card : ℝ) - Rg.size I.B J * dens I.M I.A I.c w| ≤
      Rg.size I.B J * dens I.M I.A I.c w / 2 +
        (bd (Module.finrank ℚ K) (Rg.size I.B J) + 1) * (w : ℝ) ^ κ :=
  hκ I.B J u w (primes I.M w) (fun q => roots q.asIdeal I.A I.c) hJ (by exact_mod_cast hw)
    pnorm_primes fun q hq => ⟨(disj_prime q.prime (hcop q hq)).coprime q.ne_bot,
      card_roots_le _ _ _, roots_inj H.supp q.prime (mem_primes.1 hq).2.2⟩

lemma Hyp.rough_of (H : I.Hyp Rg) {n : Ideal (𝓞 K)} {x : 𝓞 K} {w : ℕ} (hn : IsPart I.M n x)
    (h : ∀ q ∈ primes I.M w, x ∉ q.asIdeal) : RoughIdl w n := by
  refine ⟨hn.1, fun q hq hd => ?_⟩
  have hqM := hn.2.1 q hq hd
  unfold absNm
  refine Nat.cast_le.2 (not_lt.1 fun hlt => ?_)
  have h5 : 5 ≤ absNorm q := not_lt.1 fun h5 => hqM (H.small q hq h5)
  exact h (HeightOneSpectrum.ofPrime hq) (mem_primes.2 ⟨hlt, h5, hqM⟩) ((hn.mem hq hqM).1 hd)

lemma Hyp.surv_sub (H : I.Hyp Rg) (w : ℕ) : I.surv Rg I.M I.z₀ w ⊆ (I.fam Rg).U (arith K) w := by
  intro z hz
  obtain ⟨hz, hs⟩ := mem_filter.1 hz
  have hs' : ∀ q ∈ primes I.M w, ¬ (z ∈ q.asIdeal ∨ I.h z ∈ q.asIdeal) := fun q hq hb => by
    obtain ⟨r, hr, hzr⟩ := (roots_iff H.supp q.prime (mem_primes.1 hq).2.2).2 hb
    exact hs q hq r hr hzr
  refine Family.mem_U.2 ⟨hz, rough_iff.2 ?_, rough_iff.2 ?_⟩
  · rw [H.fz hz]; exact H.rough_of (H.part_z z hz) fun q hq => fun h => hs' q hq (Or.inl h)
  · rw [H.fh hz]; exact H.rough_of (H.part_h z hz) fun q hq => fun h => hs' q hq (Or.inr h)


lemma Hyp.not_root (H : I.Hyp Rg) {w v : ℕ} (hvw : v ≤ w) {z : 𝓞 K}
    (hz : z ∈ (I.fam Rg).U (arith K) w) :
    ∀ q ∈ primes I.M v, ∀ r ∈ roots q.asIdeal I.A I.c, z - r ∉ q.asIdeal := by
  obtain ⟨hz, rz, rh⟩ := Family.mem_U.1 hz
  intro q hq r hr hzr
  obtain ⟨hlt, -, hqM⟩ := mem_primes.1 hq
  have hlt' : ¬ (w : ℝ) ≤ absNm q.asIdeal := by
    unfold absNm; exact_mod_cast not_le.2 (hlt.trans_le hvw)
  rw [rough_iff, H.fz hz] at rz
  rw [rough_iff, H.fh hz] at rh
  rcases (roots_iff H.supp q.prime hqM).1 ⟨r, hr, hzr⟩ with h | h
  · exact hlt' (rz.2 _ q.prime (((H.part_z z hz).mem q.prime hqM).2 h))
  · exact hlt' (rh.2 _ q.prime (((H.part_h z hz).mem q.prime hqM).2 h))

/-- A subcoset lies in one coset of `a b M`. -/
lemma Hyp.sub_sub (H : I.Hyp Rg) {w : ℕ} {a b : Idl K} (oa : Disj a I.M) (ob : Disj b I.M)
    {u : 𝓞 K} (hu : u ∈ (I.fam Rg).sub (arith K) w a b) :
    (I.fam Rg).sub (arith K) w a b ⊆ Rg.pts I.B ((a : Ideal (𝓞 K)) * b * I.M) u := by
  obtain ⟨hu, ua, ub⟩ := Family.mem_sub.1 hu
  have hu' := (Family.mem_U.1 hu).1
  have hab : Disj (a : Ideal (𝓞 K)) b := ((H.cop hu').left (H.fz hu' ▸ Idl.dvd_iff.1 ua)).right
    (H.fh hu' ▸ Idl.dvd_iff.1 ub)
  have hJ : (a : Ideal (𝓞 K)) * b * I.M ≠ 0 := mul_ne_zero (mul_ne_zero (Idl.ne a) (Idl.ne b))
    H.M_ne
  intro z hz
  obtain ⟨hz, za, zb⟩ := Family.mem_sub.1 hz
  have hz' := (Family.mem_U.1 hz).1
  refine (Rg.mem _ _ _ _ hJ).2 ⟨mem_mul_of ((oa.mul ob).coprime (mul_ne_zero (Idl.ne a)
    (Idl.ne b))) (mem_mul_of (hab.coprime (Idl.ne a)) ?_ ?_) ?_, (H.coset hz').2⟩
  · exact sub_mem ((H.dz hz' oa).1 za) ((H.dz hu' oa).1 ua)
  · exact sub_mem_of_h H.supp (Idl.ne b) ob ((H.dh hz' ob).1 zb) ((H.dh hu' ob).1 ub)
  · rw [← sub_sub_sub_cancel_right z u I.z₀]; exact sub_mem (H.coset hz').1 (H.coset hu').1

lemma Hyp.size_sub (H : I.Hyp Rg) (a b : Idl K) :
    Rg.size I.B ((a : Ideal (𝓞 K)) * b * I.M) = (I.fam Rg).X / (arith K).N (a * b) :=
  Rg.size_mul _ _ _ (mul_ne_zero (Idl.ne a) (Idl.ne b)) H.M_ne

lemma err_ge {C : Consts} {κ : ℕ} (hCe : 1 ≤ C.Ce) (hκ : κ ≤ C.κ) {Y : ℝ} (hY : 0 ≤ Y)
    {w : ℕ} (hw : 5 ≤ w) : (bd C.d Y + 1) * (w : ℝ) ^ κ ≤ C.err Y w := by
  have := bd_nonneg C.d hY
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  unfold Consts.err
  exact mul_le_mul (le_mul_of_one_le_left (by positivity) hCe) (pow_le_pow_right₀ hw1 hκ)
    (by positivity) (by have := C.Ce_nonneg; positivity)

lemma err_nonneg (C : Consts) {Y : ℝ} (hY : 0 ≤ Y) (w : ℕ) : 0 ≤ C.err Y w := by
  have := bd_nonneg C.d hY
  have := C.Ce_nonneg
  unfold Consts.err; positivity

variable {G : Type} [AddCommGroup G] {D : Det (Idl K) G}

lemma Hyp.lower (H : I.Hyp Rg) {C : Consts} {κ : ℕ} (hκ : Rg.Sieve κ)
    (hd : C.d = Module.finrank ℚ K) (hCe : 1 ≤ C.Ce) (hκC : κ ≤ C.κ) {w : ℕ} (hw : 5 ≤ w) :
    (I.fam Rg).X * dens I.M I.A I.c w / 2 - C.err (I.fam Rg).X w ≤
      #((I.fam Rg).U (arith K) w) := by
  have h1 := (abs_le.1 (H.sieve hκ I.z₀ H.M_ne hw fun q hq => (mem_primes.1 hq).2.2)).1
  have h2 := err_ge hCe hκC (Rg.size_nonneg I.B I.M H.M_ne) hw
  have h3 := Nat.cast_le (α := ℝ).2 (card_le_card (H.surv_sub w))
  rw [hd] at h2
  change Rg.size I.B I.M * _ / 2 - C.err (Rg.size I.B I.M) w ≤ _
  linarith

lemma Hyp.upper (H : I.Hyp Rg) {C : Consts} {κ : ℕ} (hκ : Rg.Sieve κ)
    (hd : C.d = Module.finrank ℚ K) (hCe : 1 ≤ C.Ce) (hκC : κ ≤ C.κ) {v w : ℕ} (hv : 5 ≤ v)
    (hvw : v ≤ w) {a b : Idl K} (ra : (arith K).Rough w a) (rb : (arith K).Rough w b)
    (oa : Disj a I.M) (ob : Disj b I.M) :
    (#((I.fam Rg).sub (arith K) w a b) : ℝ) ≤
      2 * dens I.M I.A I.c v * (I.fam Rg).X * (1 / ((arith K).N (a * b) : ℝ)) +
        C.err ((I.fam Rg).X / (arith K).N (a * b)) v := by
  have hX0 : 0 ≤ (I.fam Rg).X := Rg.size_nonneg I.B I.M H.M_ne
  have hY0 : 0 ≤ (I.fam Rg).X / (arith K).N (a * b) := by positivity
  have hV0 := dens_nonneg I.M I.A I.c v
  have hE0 := err_nonneg C hY0 v
  have e : 2 * dens I.M I.A I.c v * (I.fam Rg).X * (1 / ((arith K).N (a * b) : ℝ)) =
      2 * ((I.fam Rg).X / (arith K).N (a * b) * dens I.M I.A I.c v) := by ring
  rw [e]
  have hYV : 0 ≤ (I.fam Rg).X / (arith K).N (a * b) * dens I.M I.A I.c v := by positivity
  rcases ((I.fam Rg).sub (arith K) w a b).eq_empty_or_nonempty with h0 | ⟨u, hu⟩
  · rw [h0, card_empty, Nat.cast_zero]; positivity
  have hJ : (a : Ideal (𝓞 K)) * b * I.M ≠ 0 := mul_ne_zero (mul_ne_zero (Idl.ne a) (Idl.ne b))
    H.M_ne
  have hcop : ∀ q ∈ primes I.M v, ¬ q.asIdeal ∣ (a : Ideal (𝓞 K)) * b * I.M := fun q hq hdq => by
    obtain ⟨hlt, -, hqM⟩ := mem_primes.1 hq
    rcases q.prime.dvd_or_dvd hdq with h | h
    · have := (rough_iff.1 (ra.mul rb)).2 _ q.prime h
      unfold absNm at this
      exact absurd (Nat.cast_le.1 this) (not_le.2 (hlt.trans_le hvw))
    · exact hqM h
  have h1 := (abs_le.1 (H.sieve hκ u hJ hv hcop)).2
  have h2 := err_ge hCe hκC hY0 hv
  have h3 : #((I.fam Rg).sub (arith K) w a b) ≤ #(I.surv Rg ((a : Ideal (𝓞 K)) * b * I.M) u v) :=
    card_le_card fun z hz => mem_filter.2 ⟨H.sub_sub oa ob hu hz,
      H.not_root hvw (Family.mem_sub.1 hz).1⟩
  have h4 := Nat.cast_le (α := ℝ).2 h3
  rw [hd] at h2
  rw [H.size_sub] at h1
  linarith

lemma Hyp.sq_one (H : I.Hyp Rg) {w : ℕ} {a b : Idl K} (oa : Disj a I.M) (ob : Disj b I.M) :
    (#((I.fam Rg).sub (arith K) w a b) : ℝ) ≤ (I.fam Rg).X / (arith K).N (a * b) +
      Rg.C * (bd (Module.finrank ℚ K) ((I.fam Rg).X / (arith K).N (a * b)) + 1) := by
  have hX0 : 0 ≤ (I.fam Rg).X := Rg.size_nonneg I.B I.M H.M_ne
  have hY0 : 0 ≤ (I.fam Rg).X / (arith K).N (a * b) := by positivity
  have := bd_nonneg (Module.finrank ℚ K) hY0
  have := Rg.C_nonneg
  rcases ((I.fam Rg).sub (arith K) w a b).eq_empty_or_nonempty with h0 | ⟨u, hu⟩
  · rw [h0, card_empty, Nat.cast_zero]; positivity
  have hJ : (a : Ideal (𝓞 K)) * b * I.M ≠ 0 := mul_ne_zero (mul_ne_zero (Idl.ne a) (Idl.ne b))
    H.M_ne
  have h1 := (abs_le.1 (Rg.count I.B _ u hJ)).2
  have h2 := Nat.cast_le (α := ℝ).2 (card_le_card (H.sub_sub oa ob hu))
  rw [H.size_sub] at h1
  unfold bd; linarith

lemma sq_arith {Y F C Ce : ℝ} (hY : 0 ≤ Y) (hF : 0 ≤ F) (hC0 : 0 ≤ C) (hC : 2 * (C + 1) ≤ Ce) :
    2 * (Y + C * (F + 1)) ≤ Ce * (Y + F + 1) := by
  have h1 : 2 * (C + 1) * (Y + F + 1) ≤ Ce * (Y + F + 1) :=
    mul_le_mul_of_nonneg_right hC (by positivity)
  nlinarith

/-- The sieve estimates for an instance. -/
lemma Hyp.sifted (H : I.Hyp Rg) {C : Consts} {κ : ℕ} (hκ : Rg.Sieve κ)
    (hd : C.d = Module.finrank ℚ K) (he : C.e = 2 * Module.finrank ℚ K) (hm : Mertens K C.c)
    (hCe : 2 * (Rg.C + 1) ≤ C.Ce) (hκC : κ ≤ C.κ) (hD : ∀ a, D.ok a → Disj a I.M) :
    Sifted C (arith K) D (I.fam Rg) (dens I.M I.A I.c) := by
  have hC0 := Rg.C_nonneg
  have hCe1 : 1 ≤ C.Ce := by linarith
  refine ⟨fun w hw => ?_, fun v w hv hvw => ?_, fun w hw => H.lower hκ hd hCe1 hκC hw,
    fun v w a b hv hvw ra rb oa ob => H.upper hκ hd hCe1 hκC hv hvw ra rb (hD a oa) (hD b ob),
    fun w q _ oq => ?_⟩
  · rw [he]; exact dens_ge hm _ _ _ hw
  · rw [he]; exact dens_ratio hm _ _ _ hv hvw
  · have oq' : Disj ((q * q : Idl K) : Ideal (𝓞 K)) I.M := (hD q oq).mul (hD q oq)
    have h1 := H.sq_one (w := w) (b := 1) oq' (disj_one _)
    have h2 := H.sq_one (w := w) (a := 1) (disj_one _) oq'
    have e1 : (((arith K).N (q * q * 1) : ℕ) : ℝ) = (arith K).N q * (arith K).N q := by
      rw [mul_one, (arith K).N_mul, Nat.cast_mul]
    have e2 : (((arith K).N (1 * (q * q)) : ℕ) : ℝ) = (arith K).N q * (arith K).N q := by
      rw [one_mul, (arith K).N_mul, Nat.cast_mul]
    rw [e1] at h1
    rw [e2] at h2
    rw [hd]
    have hX0 : 0 ≤ (I.fam Rg).X := Rg.size_nonneg I.B I.M H.M_ne
    have hY0 : 0 ≤ (I.fam Rg).X / ((arith K).N q * (arith K).N q) := by positivity
    have := sq_arith hY0 (bd_nonneg (Module.finrank ℚ K) hY0) hC0 hCe
    linarith

end Inst

end

end QuaternionKernel.Clean
