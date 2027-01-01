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

public import QuaternionKernel.Ideals.Euler
public import QuaternionKernel.Ideals.Selberg
public import QuaternionKernel.Ideals.Lattice

/-!
# The sieve for unions of residue classes in a cube
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped Finset Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- `a` and `b` share no prime factor. -/
def Cop (a b : Ideal (𝓞 K)) : Prop := ∀ q, Prime q → q ∣ a → ¬ q ∣ b

lemma Cop.symm {a b : Ideal (𝓞 K)} (h : Cop a b) : Cop b a := fun q hq h1 h2 => h q hq h2 h1

lemma Cop.of_dvd_left {a b c : Ideal (𝓞 K)} (h : Cop a b) (hc : c ∣ a) : Cop c b :=
  fun q hq h1 => h q hq (h1.trans hc)

lemma cop_mul_left {a b c : Ideal (𝓞 K)} : Cop (a * b) c ↔ Cop a c ∧ Cop b c :=
  ⟨fun h => ⟨h.of_dvd_left (dvd_mul_right _ _), h.of_dvd_left (dvd_mul_left _ _)⟩,
    fun h q hq hd => (hq.dvd_or_dvd hd).elim (h.1 q hq) (h.2 q hq)⟩

lemma cop_one_left (b : Ideal (𝓞 K)) : Cop 1 b := fun _ hq hd => absurd hd hq.not_dvd_one

lemma Cop.isCoprime {a b : Ideal (𝓞 K)} (ha : a ≠ 0) (h : Cop a b) : IsCoprime a b := by
  rw [isCoprime_iff_sup_eq]
  by_contra hne
  have h0 : a ⊔ b ≠ 0 := fun e => ha (sup_eq_bot_iff.1 e).1
  obtain ⟨q, hq, hd⟩ := exists_prime_dvd (n := a ⊔ b) h0 (by rwa [one_eq_top])
  exact h q hq (hd.trans (dvd_iff_le.2 le_sup_left)) (hd.trans (dvd_iff_le.2 le_sup_right))

/-- The product of a finite set of primes. -/
def pr (J : Finset (Ideal (𝓞 K))) : Ideal (𝓞 K) := ∏ q ∈ J, q

lemma pr_ne_zero {J : Finset (Ideal (𝓞 K))} (hJ : ∀ q ∈ J, Prime q) : pr J ≠ 0 :=
  prod_ne_zero_iff.2 fun q hq => (hJ q hq).ne_zero

lemma mem_of_dvd_pr {J : Finset (Ideal (𝓞 K))} (hJ : ∀ q ∈ J, Prime q) {q : Ideal (𝓞 K)}
    (hq : Prime q) (h : q ∣ pr J) : q ∈ J := by
  obtain ⟨r, hr, hqr⟩ := hq.exists_mem_finset_dvd h
  rwa [associated_iff_eq.1 (hq.associated_of_dvd (hJ r hr) hqr)]

lemma pr_dvd_iff {J : Finset (Ideal (𝓞 K))} (hJ : ∀ q ∈ J, Prime q) {n : Ideal (𝓞 K)} :
    pr J ∣ n ↔ ∀ q ∈ J, q ∣ n := by
  refine ⟨fun h q hq => (dvd_prod_of_mem _ hq).trans h, fun h => ?_⟩
  induction J using Finset.induction_on with
  | empty => simp [pr]
  | insert q J hqJ ih =>
    have hq := hJ q (mem_insert_self _ _)
    have hJ' : ∀ r ∈ J, Prime r := fun r hr => hJ r (mem_insert_of_mem hr)
    obtain ⟨c, rfl⟩ := h q (mem_insert_self _ _)
    rw [pr, prod_insert hqJ]
    refine mul_dvd_mul_left q (dvd_of_dvd_mul_of_disj (pr_ne_zero hJ') (fun t ht h1 h2 => ?_)
      (ih hJ' fun r hr => h r (mem_insert_of_mem hr)))
    rw [associated_iff_eq.1 (ht.associated_of_dvd hq h2)] at h1
    exact hqJ (mem_of_dvd_pr hJ' hq h1)

lemma mem_pr {J : Finset (Ideal (𝓞 K))} (hJ : ∀ q ∈ J, Prime q) {a : 𝓞 K} :
    a ∈ pr J ↔ ∀ q ∈ J, a ∈ q := by
  simp only [← dvd_span_singleton]; exact pr_dvd_iff hJ

lemma pf_pr {J : Finset (Ideal (𝓞 K))} (hJ : ∀ q ∈ J, Prime q) : pf (pr J) = J :=
  ext fun q => by
    rw [mem_pf]
    exact ⟨fun h => mem_of_dvd_pr hJ h.1 h.2.1, fun h => ⟨hJ q h, dvd_prod_of_mem _ h,
      pr_ne_zero hJ⟩⟩

/-! ### Chinese remaindering -/

/-- Intersecting a union of classes modulo `I` with a coprime ideal `J`. -/
lemma exists_crt {I J : Ideal (𝓞 K)} (hI : I ≠ 0) (hc : Cop I J) {R : Finset (𝓞 K)}
    (hR : Sep I R) : ∃ R' : Finset (𝓞 K), Sep (I * J) R' ∧ #R' = #R ∧
      ∀ a, InCos (I * J) R' a ↔ InCos I R a ∧ a ∈ J := by
  have hcop := hc.isCoprime hI
  obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 hcop
  have hmul : I * J = I ⊓ J := mul_eq_inf_of_isCoprime hcop
  have h1 : ∀ r, j * r - r ∈ I := fun r => by
    rw [show j * r - r = -(r * i) by linear_combination r * hij]
    exact I.neg_mem_iff.2 (I.mul_mem_left _ hi)
  have h2 : ∀ r, j * r ∈ J := fun r => J.mul_mem_right _ hj
  have h3 : ∀ a r, a - j * r ∈ I ↔ a - r ∈ I := fun a r => by
    rw [show a - r = a - j * r + (j * r - r) by ring, I.add_mem_iff_left (h1 r)]
  have hinj : Set.InjOn (j * ·) R := fun r hr r' hr' e => hR r hr r' hr' (by
    have e' : j * r = j * r' := e
    have := I.sub_mem (h1 r') (h1 r)
    rwa [e', sub_sub_sub_cancel_left] at this)
  refine ⟨R.image (j * ·), ?_, card_image_of_injOn hinj, fun a => ?_⟩
  · intro u hu v hv huv
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hu
    obtain ⟨r', hr', rfl⟩ := mem_image.1 hv
    rw [hmul] at huv
    have := I.sub_mem ((h3 _ _).1 huv.1) (h1 r)
    rw [sub_sub_sub_cancel_left] at this
    rw [hR r hr r' hr' this]
  · simp only [InCos, mem_image, hmul, Submodule.mem_inf]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, ha, hb⟩
      exact ⟨⟨r, hr, (h3 _ _).1 ha⟩, (J.sub_mem_iff_left (h2 r)).1 hb⟩
    · rintro ⟨⟨r, hr, ha⟩, hb⟩
      exact ⟨_, ⟨r, hr, rfl⟩, (h3 _ _).2 ha, J.sub_mem hb (h2 r)⟩

lemma card_inCos_real {I : Ideal (𝓞 K)} (hI : I ≠ 0) {R : Finset (𝓞 K)} (hR : Sep I R)
    (o : Fin (deg K) → ℤ) :
    (#{x ∈ cube K (absNorm I) | InCos I R (pt o x)} : ℝ) =
      #R / nm I * (absNorm I : ℝ) ^ deg K := by
  rw [div_mul_eq_mul_div, eq_div_iff (nm_pos hI).ne']
  unfold nm; exact_mod_cast card_inCos hI hR o

/-! ### Density of units -/

/-- The density `1 / N q`. -/
def gq (q : Ideal (𝓞 K)) : ℝ := 1 / nm q

lemma gq_bounds {q : Ideal (𝓞 K)} (hq : Prime q) : 0 < gq q ∧ gq q ≤ 1 / 2 :=
  ⟨one_div_pos.2 (nm_pos hq.ne_zero), one_div_le_one_div_of_le two_pos (two_le_nm hq)⟩

lemma hw_gq {q : Ideal (𝓞 K)} (hq : Prime q) : hw gq q = 1 / (nm q - 1) := by
  have := two_le_nm hq
  have : nm q ≠ 0 := by linarith
  unfold hw gq; field_simp

/-- The Euler factor `∏_{q ∈ W} (1 - 1/N q)⁻¹`. -/
def eu (W : Finset (Ideal (𝓞 K))) : ℝ := ∏ q ∈ W, (1 - 1 / nm q)⁻¹

lemma one_sub_pos {q : Ideal (𝓞 K)} (hq : Prime q) : 0 < 1 - 1 / nm q := by
  have := (gq_bounds hq).2; unfold gq at this; linarith

lemma one_le_eu {W : Finset (Ideal (𝓞 K))} (hW : ∀ q ∈ W, Prime q) : 1 ≤ eu W :=
  one_le_prod₀ fun q hq => (one_le_inv₀ (one_sub_pos (hW q hq))).2
    (by have := (gq_bounds (hW q hq)).1; unfold gq at this; linarith)

lemma eu_pos {W : Finset (Ideal (𝓞 K))} (hW : ∀ q ∈ W, Prime q) : 0 < eu W :=
  lt_of_lt_of_le one_pos (one_le_eu hW)

lemma eu_mono {W W' : Finset (Ideal (𝓞 K))} (h : W ⊆ W') (hW : ∀ q ∈ W', Prime q) :
    eu W ≤ eu W' := by
  rw [eu, eu, ← prod_sdiff h]
  exact le_mul_of_one_le_left (eu_pos fun q hq => hW q (h hq)).le
    (one_le_eu fun q hq => hW q (mem_sdiff.1 hq).1)

lemma prime_of_mem_pf {q n : Ideal (𝓞 K)} (h : q ∈ pf n) : Prime q := (mem_pf.1 h).1

lemma cop_span_iff {a : 𝓞 K} {V : Ideal (𝓞 K)} (hV : V ≠ 0) :
    Cop (span {a}) V ↔ ∀ q ∈ pf V, a ∉ q := by
  simp only [mem_pf, ← dvd_span_singleton]
  exact ⟨fun h q hq ha => h q hq.1 ha hq.2.1, fun h q hq ha hV' => h q ⟨hq, hV', hV⟩ ha⟩

lemma per_mem {I J : Ideal (𝓞 K)} (h : I ≤ J) : Per I (· ∈ J) := fun a b hab => by
  have := h hab
  change a ∈ J ↔ b ∈ J
  conv_lhs => rw [← sub_add_cancel a b]
  exact J.add_mem_iff_right this

lemma per_coset (J : Ideal (𝓞 K)) (r : 𝓞 K) : Per J (· - r ∈ J) := fun a b hab => by
  change a - r ∈ J ↔ b - r ∈ J
  rw [show a - r = a - b + (b - r) by ring, J.add_mem_iff_right hab]

/-- Exact count of one class modulo `J` in a cube whose side is a multiple of `N J`. -/
lemma card_exact {J : Ideal (𝓞 K)} (hJ : J ≠ 0) {M : ℕ} (hM : absNorm J ∣ M) :
    (#{x ∈ cube K M | pt 0 x ∈ J} : ℝ) * nm J = (M : ℝ) ^ deg K := by
  obtain ⟨k, rfl⟩ := hM
  have h1 := card_cube_mul hJ (per_coset J 0) 0 k
  have h2 := card_coset hJ 0 0
  have : #{x ∈ cube K (absNorm J * k) | pt 0 x ∈ J} * absNorm J = (absNorm J * k) ^ deg K := by
    simp only [sub_zero] at h1 h2
    rw [h1, mul_assoc, h2, mul_pow, mul_comm]
  unfold nm; exact_mod_cast this

/-- At most `N V ∏_{q ∣ V} (1 - 1/N q)` classes modulo `V` are prime to `V`. -/
lemma card_units_le {V : Ideal (𝓞 K)} (hV : V ≠ 0) {R : Finset (𝓞 K)} (hR : Sep V R)
    (hu : ∀ r ∈ R, Cop (span {r}) V) : (#R : ℝ) * eu (pf V) ≤ nm V := by
  have hP : ∀ q ∈ pf V, Prime q := fun q hq => prime_of_mem_pf hq
  have hpos : (0 : ℝ) < (absNorm V : ℝ) ^ deg K := by have := absNorm_pos hV; positivity
  have hex := expand_le (cube K (absNorm V)) (fun q x => pt 0 x ∈ q) gq
    ((absNorm V : ℝ) ^ deg K) 0 (fun _ => 1) (fun _ => -1) (pf V) ∅ (disjoint_empty_right _)
    fun J hJ => by
      rw [union_empty] at hJ
      have hJ' : ∀ q ∈ J, Prime q := fun q hq => hP q (hJ hq)
      have hd : pr J ∣ V := (pr_dvd_iff hJ').2 fun q hq => (mem_pf.1 (hJ hq)).2.1
      have h1 := card_exact (pr_ne_zero hJ') (map_dvd absNorm hd)
      have e : cnt (cube K (absNorm V)) (fun q x => pt 0 x ∈ q) J =
          #{x ∈ cube K (absNorm V) | pt 0 x ∈ pr J} := by
        unfold cnt; congr 2; ext x; simp only [mem_filter, mem_pr hJ']
      rw [e, ← h1, show ∏ q ∈ J, gq q = 1 / nm (pr J) by simp [gq, pr, nm_prod],
        mul_assoc, mul_one_div_cancel (nm_pos (pr_ne_zero hJ')).ne']
      simp
  simp only [notMem_empty, false_implies, implies_true, filter_true, prod_empty, mul_one,
    zero_mul, abs_nonpos_iff, sub_eq_zero, neg_one_mul, ← sub_eq_add_neg] at hex
  have hind : ∑ x ∈ cube K (absNorm V), ∏ q ∈ pf V, (1 - ind (fun q x => pt 0 x ∈ q) q x) =
      #{x ∈ cube K (absNorm V) | Cop (span {pt 0 x}) V} := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [cop_span_iff hV]
    split_ifs with h
    · exact prod_eq_one fun q hq => by simp [ind, h q hq]
    · push Not at h
      obtain ⟨q, hq, h⟩ := h
      exact prod_eq_zero hq (by simp [ind, h])
  rw [hind] at hex
  have hle : (#{x ∈ cube K (absNorm V) | InCos V R (pt 0 x)} : ℝ) ≤
      #{x ∈ cube K (absNorm V) | Cop (span {pt 0 x}) V} := by
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    rw [mem_filter] at hx ⊢
    obtain ⟨r, hr, hxr⟩ := hx.2
    exact ⟨hx.1, (cop_span_iff hV).2 fun q hq h => (cop_span_iff hV).1 (hu r hr) q hq
      ((per_mem (le_of_dvd (mem_pf.1 hq).2.1) _ _ hxr).1 h)⟩
  rw [card_inCos_real hV hR, hex] at hle
  have h2 := le_of_mul_le_mul_right (hle.trans_eq (mul_comm _ _)) hpos
  rw [div_le_iff₀ (nm_pos hV)] at h2
  have h3 : (∏ q ∈ pf V, (1 - gq q)) * eu (pf V) = 1 := by
    rw [eu, ← prod_mul_distrib]
    exact prod_eq_one fun q hq => mul_inv_cancel₀ (one_sub_pos (hP q hq)).ne'
  calc (#R : ℝ) * eu (pf V) ≤ (∏ q ∈ pf V, (1 - gq q)) * nm V * eu (pf V) :=
        mul_le_mul_of_nonneg_right h2 (eu_pos hP).le
    _ = nm V * ((∏ q ∈ pf V, (1 - gq q)) * eu (pf V)) := by ring
    _ = nm V := by rw [h3, mul_one]

/-! ### The sieve sum -/

/-- The support of the sieve: sets of primes outside `W` with product of norm at most `z`. -/
def supp (W : Finset (Ideal (𝓞 K))) (z : ℕ) : Finset (Finset (Ideal (𝓞 K))) :=
  ({q ∈ idealsLE K z | Prime q ∧ q ∉ W}).powerset.filter fun L => absNorm (pr L) ≤ z

lemma mem_supp {W L : Finset (Ideal (𝓞 K))} {z : ℕ} :
    L ∈ supp W z ↔ (∀ q ∈ L, Prime q ∧ q ∉ W) ∧ absNorm (pr L) ≤ z := by
  simp only [supp, mem_filter, mem_powerset, subset_iff, mem_idealsLE]
  refine ⟨fun h => ⟨fun q hq => (h.1 hq).2, h.2⟩, fun h => ⟨fun q hq => ?_, h.2⟩⟩
  have hL : ∀ r ∈ L, Prime r := fun r hr => (h.1 r hr).1
  exact ⟨⟨(hL q hq).ne_zero, (Nat.le_of_dvd (absNorm_pos (pr_ne_zero hL))
    (map_dvd absNorm (dvd_prod_of_mem id hq))).trans h.2⟩, h.1 q hq⟩

lemma empty_mem_supp (W : Finset (Ideal (𝓞 K))) {z : ℕ} (hz : 1 ≤ z) : ∅ ∈ supp W z :=
  mem_supp.2 ⟨by simp, by simpa [pr] using hz⟩

/-- `G(z)`. -/
def gsum (W : Finset (Ideal (𝓞 K))) (z : ℕ) : ℝ := ∑ L ∈ supp W z, ∏ q ∈ L, hw gq q

lemma gsum_pos (W : Finset (Ideal (𝓞 K))) {z : ℕ} (hz : 1 ≤ z) : 0 < gsum W z := by
  have := single_le_sum (f := fun L => ∏ q ∈ L, hw gq q) (fun L hL => prod_nonneg fun q hq => by
    have := gq_bounds ((mem_supp.1 hL).1 q hq).1
    exact div_nonneg this.1.le (by linarith)) (empty_mem_supp W hz)
  simp only [prod_empty] at this
  exact lt_of_lt_of_le one_pos this

lemma rsum_le_eu_mul_gsum {W : Finset (Ideal (𝓞 K))} (hW : ∀ q ∈ W, Prime q) (z : ℕ) :
    rsum (idealsLE K z) ≤ eu W * gsum W z := by
  set A := {a ∈ idealsLE K z | pf a ⊆ W}
  set B := {a ∈ idealsLE K z | Disjoint (pf a) W}
  have h1 : rsum (idealsLE K z) ≤ rsum A * rsum B := rsum_le_mul fun n hn => by
    obtain ⟨hn0, hnz⟩ := mem_idealsLE.1 hn
    obtain ⟨a, b, rfl, ha, hb⟩ := exists_split (· ∈ W) hn0
    have hle : ∀ c, c ∣ a * b → c ∈ idealsLE K z := fun c hc => mem_idealsLE.2
      ⟨ne_zero_of_dvd_ne_zero hn0 hc, (Nat.le_of_dvd (absNorm_pos hn0)
        (map_dvd absNorm hc)).trans hnz⟩
    exact ⟨a, mem_filter.2 ⟨hle a (dvd_mul_right _ _), fun q hq =>
      ha q (mem_pf.1 hq).1 (mem_pf.1 hq).2.1⟩, b, mem_filter.2 ⟨hle b (dvd_mul_left _ _),
      disjoint_left.2 fun q hq => hb q (mem_pf.1 hq).1 (mem_pf.1 hq).2.1⟩, rfl⟩
  have h2 : rsum A ≤ eu W := rsum_supp_le W hW A fun a ha => by
    rw [mem_filter] at ha; exact ⟨(mem_idealsLE.1 ha.1).1, ha.2⟩
  have h3 : rsum B ≤ gsum W z := by
    have hmap : ∀ b ∈ B, pf b ∈ supp W z := fun b hb => by
      rw [mem_filter, mem_idealsLE] at hb
      have hP : ∀ q ∈ pf b, Prime q := fun q hq => prime_of_mem_pf hq
      exact mem_supp.2 ⟨fun q hq => ⟨hP q hq, disjoint_left.1 hb.2 hq⟩, (Nat.le_of_dvd (absNorm_pos hb.1.1)
        (map_dvd absNorm ((pr_dvd_iff hP).2 fun q hq => (mem_pf.1 hq).2.1))).trans hb.1.2⟩
    rw [rsum, ← sum_fiberwise_of_maps_to hmap]
    refine sum_le_sum fun L hL => ?_
    have hP : ∀ q ∈ L, Prime q := fun q hq => ((mem_supp.1 hL).1 q hq).1
    rw [prod_congr rfl fun q hq => hw_gq (hP q hq)]
    exact rsum_exact_le L hP _ fun b hb => by
      rw [mem_filter] at hb
      exact ⟨(mem_idealsLE.1 (mem_filter.1 hb.1).1).1, hb.2⟩
  exact h1.trans (mul_le_mul h2 h3 (rsum_nonneg _) (eu_pos hW).le)

end

end QuaternionKernel.Ideals
