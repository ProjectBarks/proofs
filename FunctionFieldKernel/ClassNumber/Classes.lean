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

public import FunctionFieldKernel.ClassNumber.Box
public import FunctionFieldKernel.ClassNumber.Weil

/-! Many classes of ideals of `k[X][√F]` modulo multiplication by elements of `k(X)(√F)`
that are balanced at infinity. This is the elementary form of the lower bound for
`|Pic⁰|` (equivalently class number times regulator) of a real quadratic function field. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace ClassNumber

open Polynomial Finset
open scoped QuadraticAlgebra

noncomputable section

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

/-! ### Equivalence of ideals -/

/-- `(α / β) I = I'`. Only the two generators of `I` are required to land in `I'`. -/
def Carries {F : k[X]} (I I' : k[X] × k[X]) (α β : QR F) : Prop :=
  β ≠ 0 ∧ (∀ u, u = I.1 • 1 ∨ u = ⟨I.2, 1⟩ → ∃ v, Mem I' v ∧ α * u = β * v) ∧
    ∀ v, Mem I' v → ∃ u, Mem I u ∧ α * u = β * v

/-- `I' = l I` for some `l ∈ k(X)(√F)` of size at most `c` at infinity, that is
`-ord(l) ≤ c` at both places above infinity. When `c = 0` and `I`, `I'` have the same
degree, `l` is a unit at both places above infinity. -/
def Near (F : k[X]) (c : ℕ) (I I' : k[X] × k[X]) : Prop :=
  ∃ α β : QR F, Carries I I' α β ∧ Bd ((nm β).natDegree + c : ℕ) (α * star β)

variable {F : k[X]}

theorem mul_star_nm (w : QR F) : w * star w = nm w • (1 : QR F) := by
  rw [mul_star_self]; apply QuadraticAlgebra.ext <;> simp

theorem cancel_smul {a : k[X]} (ha : a ≠ 0) {u v : QR F} (h : a • u = a • v) : u = v := by
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul] at h1 h2
  exact QuadraticAlgebra.ext (mul_left_cancel₀ ha h1) (mul_left_cancel₀ ha h2)

theorem cancel_nm (hF : ∀ g : k[X], g ^ 2 ≠ F) {β u v : QR F} (hβ : β ≠ 0) (h : β * u = β * v) :
    u = v := by
  refine cancel_smul (nm_ne_zero hF hβ) ?_
  rw [← smul_one_mul (nm β) u, ← smul_one_mul (nm β) v, ← mul_star_nm]
  linear_combination star β * h

theorem mem_fst (I : k[X] × k[X]) : Mem I (I.1 • (1 : QR F)) := by simp [Mem]
theorem mem_snd (I : k[X] × k[X]) : Mem I (⟨I.2, 1⟩ : QR F) := by simp [Mem]

theorem eq_of_mem_iff {I I' : k[X] × k[X]} (hI : IsIdl F I) (hI' : IsIdl F I')
    (h : ∀ z : QR F, Mem I z ↔ Mem I' z) : I = I' := by
  have h1 : I'.1 ∣ I.1 := by simpa [Mem] using (h _).1 (mem_fst I)
  have h2 : I.1 ∣ I'.1 := by simpa [Mem] using (h _).2 (mem_fst I')
  have e : I.1 = I'.1 := eq_of_monic_of_associated hI.monic hI'.monic (associated_of_dvd_dvd h2 h1)
  have h3 : I.1 ∣ I'.2 - I.2 := by simpa [Mem] using (h _).2 (mem_snd I')
  have h4 : I'.2 - I.2 = 0 := eq_zero_of_dvd_of_degree_lt h3
    ((degree_sub_le _ _).trans_lt (by
      rw [degree_eq_natDegree hI.monic.ne_zero]
      exact max_lt (e ▸ hI'.lt) hI.lt))
  exact Prod.ext e (sub_eq_zero.1 h4).symm

/-- Normal form of a carrier. -/
theorem Near.normal (hF : ∀ g : k[X], g ^ 2 ≠ F) {c : ℕ} {I I' : k[X] × k[X]} (hI : IsIdl F I)
    (h : Near F c I I') : ∃ w : QR F, Mem (I.1, -I.2) w ∧ Bd (I.1.natDegree + c) w ∧
      ∀ z, Mem I' z ↔ ∃ u, Mem I u ∧ w * u = I.1 • z := by
  obtain ⟨α, β, ⟨hβ, h1, h2⟩, hc⟩ := h
  obtain ⟨w, hw', hw⟩ := h1 _ (Or.inl rfl)
  have ha := hI.monic.ne_zero
  have key : ∀ u z, α * u = β * z ↔ w * u = I.1 • z := by
    intro u z
    have e : β * (w * u) = I.1 • (α * u) := by
      rw [← mul_assoc, ← hw, mul_smul_comm, mul_one, smul_mul_assoc]
    constructor
    · intro e'; apply cancel_nm hF hβ; rw [e, e', mul_smul_comm]
    · intro e'; apply cancel_smul ha; rw [← e, e', mul_smul_comm]
  refine ⟨w, ?_, ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨v, -, hv⟩ := h1 _ (Or.inr rfl)
    refine ⟨v.im, ?_⟩
    have := congrArg QuadraticAlgebra.im ((key _ _).1 hv)
    simp at this; simp only; linear_combination this
  · have hN := nm_ne_zero hF hβ
    have e : nm β • w = I.1 • (α * star β) := by
      rw [← smul_one_mul, ← mul_star_nm, ← smul_mul_assoc, mul_right_comm, ← hw, mul_smul_comm,
        mul_one]
    by_cases h0 : w = 0
    · subst h0; exact ⟨Dl.zero, Dl.zero⟩
    have h0' : α * star β ≠ 0 := fun h' => h0 (cancel_smul hN (by rw [e, h', smul_zero, smul_zero]))
    have hc := sz_le h0' hc
    have := congrArg sz e
    rw [sz_smul hN h0, sz_smul ha h0'] at this
    exact (bd_iff h0).2 (by omega)
  · obtain ⟨u, hu, e⟩ := h2 z hz; exact ⟨u, hu, (key _ _).1 e⟩
  · rintro ⟨u, hu, e⟩
    obtain ⟨v, hv, e'⟩ := h1 _ (Or.inr rfl)
    obtain ⟨t, ht⟩ := hu
    have e2 : z = t • w + u.im • v := by
      apply cancel_smul ha
      have eu : u = t • I.1 • 1 + u.im • (⟨I.2, 1⟩ : QR F) := by
        apply QuadraticAlgebra.ext
        · simp; linear_combination ht
        · simp
      rw [← e, smul_add, smul_comm I.1 u.im, ← (key _ _).1 e']
      conv_lhs => rw [eu]
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one, smul_comm t]
    rw [e2]
    unfold Mem at *
    convert dvd_add (hw'.mul_left t) (hv.mul_left u.im) using 1
    simp; ring

theorem IsIdl.neg {I : k[X] × k[X]} (hI : IsIdl F I) : IsIdl F (I.1, -I.2) :=
  ⟨hI.monic, by simpa using hI.lt, by simpa using hI.dvd⟩

open Classical in
theorem card_near_le (hF : ∀ g : k[X], g ^ 2 ≠ F) {c : ℕ} {I : k[X] × k[X]} (hI : IsIdl F I)
    (hn : 2 * hf2 F ≤ I.1.natDegree) (S : Finset (k[X] × k[X]))
    (hS : ∀ I' ∈ S, IsIdl F I' ∧ Near F c I I') :
    S.card ≤ Fintype.card k ^ (I.1.natDegree + 2 * c - hf2 F + 2) := by
  choose! w hw using fun I' h => (hS I' h).2.normal hF hI
  have hinj : Set.InjOn w S := fun I1 h1 I2 h2 e =>
    eq_of_mem_iff (hS I1 h1).1 (hS I2 h2).1 fun z => by rw [(hw I1 h1).2.2, (hw I2 h2).2.2, e]
  rw [← card_image_of_injOn hinj]
  refine (card_box_le hF hI.neg (A := I.1.natDegree + c) (Nat.le_add_right _ _)
    (by simp only; omega) _ fun v hv => ?_).trans_eq ?_
  · obtain ⟨I', h, rfl⟩ := mem_image.1 hv
    exact ⟨(hw I' h).1, by exact_mod_cast (hw I' h).2.1⟩
  · simp only; congr 1; omega

/-! ### Split primes -/

section Primes

variable [OddChar k] {Ω : Type} [Field Ω] [DecidableEq Ω] [Algebra k Ω] [IsAlgClosed Ω]

theorem NonSq.base (hF : NonSq Ω F) (g : k[X]) : g ^ 2 ≠ F := fun h => hF (g.map (algebraMap k Ω)) (by
  rw [← Polynomial.map_pow, h])

/-- A polynomial with a simple irreducible factor is not a square over `Ω`. -/
theorem nonSq_of_simple {p : k[X]} (hp : Irreducible p) (h1 : p ∣ F) (h2 : ¬ p ^ 2 ∣ F) :
    NonSq Ω F := by
  intro g hg
  obtain ⟨G, rfl⟩ := h1
  have hG : ¬ p ∣ G := fun h => h2 (by rw [sq]; exact mul_dvd_mul_left p h)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p (degree_pos_of_irreducible hp).ne'
  have hsep : (p.map (algebraMap k Ω)).Separable := (PerfectField.separable_of_irreducible hp).map
  have hF0 : p * G ≠ 0 := mul_ne_zero hp.ne_zero fun h => hG (h ▸ dvd_zero p)
  have c1 : ((p * G).aroots Ω).count x = 1 := by
    rw [aroots_mul hF0, Multiset.count_add,
      Multiset.count_eq_one_of_mem (nodup_roots hsep) (mem_aroots.2 ⟨hp.ne_zero, hx⟩),
      Multiset.count_eq_zero.2 fun h => hG ((hp.dvd_iff_not_isCoprime).2 fun hc => ?_)]
    obtain ⟨u, v, huv⟩ := hc
    have := congrArg (aeval x) huv
    simp [hx, (mem_aroots.1 h).2] at this
  rw [aroots_def, ← hg, sq, roots_mul (by rw [← sq, hg]; simpa using hF0), Multiset.count_add] at c1
  omega

/-- Every element fixed by the `q^n`-Frobenius is a polynomial in a generator `x`. -/
theorem exists_aeval_eq {x y : Ω} {n : ℕ} (hn : n ≠ 0) (hx : x ∈ pts k Ω n)
    (hd : (minpoly k x).natDegree = n) (hy : y ∈ pts k Ω n) :
    ∃ b ∈ low k n, aeval x b = y := by
  have hxi := isInt hn hx
  have hinj : Set.InjOn (fun b : k[X] => aeval x b) (low k n) := by
    intro b hb b' hb' e
    rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt (minpoly.dvd k x (by simpa [sub_eq_zero] using e)) ?_
    rw [degree_eq_natDegree (minpoly.ne_zero hxi), hd]
    exact (degree_sub_le _ _).trans_lt (max_lt (mem_low.1 hb) (mem_low.1 hb'))
  have : (low k n).image (fun b : k[X] => aeval x b) = pts k Ω n := by
    refine eq_of_subset_of_card_le (image_subset_iff.2 fun b _ => ?_) ?_
    · rw [mem_pts hn, ← ev_pow, (mem_pts hn).1 hx]
    · rw [card_image_of_injOn hinj, card_low, card_pts hn]
  rw [← this] at hy
  exact mem_image.1 hy

open Classical in
/-- At least `q^n / (4n)` split primes of degree `n`, each with a chosen root of `F`. -/
theorem exists_split (hF : NonSq Ω F) {n : ℕ} (hn : n ≠ 0)
    (hW : 4 * (weilK F.natDegree + 2) ≤ √((qq k : ℝ) ^ n)) :
    ∃ S : Finset (k[X] × k[X]), (qq k : ℝ) ^ n ≤ 4 * n * S.card ∧
      ∀ I ∈ S, IsIdl F I ∧ Irreducible I.1 ∧ I.1.natDegree = n ∧ ¬ I.1 ∣ F := by
  set P := (pts k Ω n).filter fun x => sgn (qq k ^ n) (aeval x F) = 1 with hP
  set M := (pts k Ω n).filter fun x => sgn (qq k ^ n) (aeval x F) = -1 with hM
  have hsum : csum Ω F n = (P.card : ℝ) - M.card := by
    have : csum Ω F n = ∑ x ∈ pts k Ω n, ((if sgn (qq k ^ n) (aeval x F) = 1 then (1 : ℝ) else 0) -
        if sgn (qq k ^ n) (aeval x F) = -1 then 1 else 0) := by
      refine sum_congr rfl fun x _ => ?_
      rcases sgn_cases (qq k ^ n) (aeval x F) with h | h | h <;> simp [h]
    rw [this, sum_sub_distrib]; simp [P, M]
  have htot : qq k ^ n ≤ P.card + M.card + F.natDegree := by
    rw [← card_pts (Ω := Ω) hn]
    have h2 : ((pts k Ω n).filter fun x => aeval x F = 0).card ≤ F.natDegree :=
      (card_le_card fun x hx => Multiset.mem_toFinset.2
        (mem_aroots.2 ⟨hF.ne_zero, (mem_filter.1 hx).2⟩)).trans
        ((Multiset.toFinset_card_le _).trans (card_rts F).le)
    refine le_trans ?_ (Nat.add_le_add_left h2 _)
    simp only [P, M, card_filter, ← sum_add_distrib]
    rw [card_eq_sum_ones]
    refine sum_le_sum fun x _ => ?_
    by_cases h0 : aeval x F = 0
    · simp [h0, sgn]
    · rcases sgn_cases (qq k ^ n) (aeval x F) with h | h | h
      · exact absurd (sgn_eq_zero.1 h) h0
      all_goals simp [h, h0]
  let B := (Icc 1 (n / 2)).biUnion fun j => pts k Ω j
  have hB : B.card ≤ 2 * qq k ^ (n / 2) := by
    refine card_biUnion_le.trans ?_
    have : ∀ t, ∑ j ∈ Icc 1 t, (pts k Ω j).card ≤ 2 * qq k ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [sum_Icc_succ_top (by omega), card_pts t.succ_ne_zero, pow_succ]
        have := Nat.mul_le_mul_left (qq k ^ t) (show 2 ≤ qq k from one_lt_q)
        omega
    exact this _
  let G := P.filter fun x => (minpoly k x).natDegree = n
  have hG : P.card ≤ G.card + B.card := by
    refine (card_le_card fun x hx => ?_).trans (card_union_le G B)
    obtain ⟨hx1, -⟩ := mem_filter.1 hx
    have hxi := isInt hn hx1
    have hd := (mem_pts_iff hxi hn).1 hx1
    rw [mem_union]
    by_cases e : (minpoly k x).natDegree = n
    · exact Or.inl (mem_filter.2 ⟨hx, e⟩)
    · right
      have hpos := minpoly.natDegree_pos hxi
      refine mem_biUnion.2 ⟨_, mem_Icc.2 ⟨hpos, ?_⟩, (mem_pts hpos.ne').2 (fix_deg hxi)⟩
      obtain ⟨t, ht⟩ := hd
      have : 2 ≤ t := by
        rcases t with _ | _ | t
        · omega
        · omega
        · omega
      rw [Nat.le_div_iff_mul_le two_pos, ht]; exact Nat.mul_le_mul_left _ this
  -- a root modulo each prime
  have hroot : ∀ p ∈ G.image (minpoly k), ∃ b, IsIdl F (p, b) ∧ Irreducible p ∧ p.natDegree = n ∧
      ¬ p ∣ F := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨hxP, hd⟩ := mem_filter.1 hx
    obtain ⟨hx1, hs⟩ := mem_filter.1 hxP
    have hxi := isInt hn hx1
    have hfix := (mem_pts hn).1 hx1
    have h0 : aeval x F ≠ 0 := fun h => by simp [h, sgn] at hs
    have hpow : aeval x F ^ (qq k ^ n / 2) = 1 := by
      rw [← cast_sgn odd_q.pow (one_lt_qn hn) (by rw [← ev_pow, hfix]), hs]; simp
    have hy : rt (aeval x F) ∈ pts k Ω n := by
      rw [mem_pts hn, ← Nat.sub_add_cancel (one_lt_qn (k := k) hn).le, pow_succ,
        ← half_spec odd_q.pow, pow_mul, rt_sq, hpow, one_mul]
    obtain ⟨b, hb, e⟩ := exists_aeval_eq hn hx1 hd hy
    exact ⟨b, ⟨minpoly.monic hxi, by rw [hd]; exact mem_low.1 hb,
      minpoly.dvd k x (by simp [e, rt_sq])⟩, minpoly.irreducible hxi, hd,
      fun h => h0 (minpoly.dvd_iff.1 h)⟩
  choose! b hb using hroot
  refine ⟨(G.image (minpoly k)).image fun p => (p, b p), ?_, fun I hI => ?_⟩
  swap
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hI; exact hb p hp
  rw [card_image_of_injective _ fun _ _ e => congrArg Prod.fst e]
  have hcard : G.card ≤ n * (G.image (minpoly k)).card := by
    refine card_le_mul_card_image G n fun p hp => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    have hd := (hb _ hp).2.2.1
    refine (card_le_card (t := ((minpoly k x).aroots Ω).toFinset) fun y hy => ?_).trans
      ((Multiset.toFinset_card_le _).trans (by rw [card_rts, hd]))
    obtain ⟨hy1, e⟩ := mem_filter.1 hy
    rw [← e]
    exact Multiset.mem_toFinset.2 (mem_aroots.2
      ⟨minpoly.ne_zero (isInt hn (mem_filter.1 (mem_filter.1 hy1).1).1), minpoly.aeval _ _⟩)
  have hW' := (abs_le.1 (abs_csum_le_weil hF hn)).1
  set r := √((qq k : ℝ) ^ n)
  have hr : r * r = (qq k : ℝ) ^ n := Real.mul_self_sqrt (by positivity)
  have hq1 : (1 : ℝ) ≤ qq k := by exact_mod_cast (one_lt_q (k := k)).le
  have hhalf : (qq k : ℝ) ^ (n / 2) ≤ r := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
    exact pow_le_pow_right₀ hq1 (Nat.div_mul_le_self n 2)
  have htot' : (qq k : ℝ) ^ n ≤ P.card + M.card + F.natDegree := by exact_mod_cast htot
  have hB' : (B.card : ℝ) ≤ 2 * (qq k : ℝ) ^ (n / 2) := by exact_mod_cast hB
  have hG' : (P.card : ℝ) ≤ G.card + B.card := by exact_mod_cast hG
  have hc' : (G.card : ℝ) ≤ n * (G.image (minpoly k)).card := by exact_mod_cast hcard
  have hr1 : 1 ≤ r := (one_le_pow₀ hq1).trans hhalf
  have hd : (F.natDegree : ℝ) ≤ F.natDegree * r := le_mul_of_one_le_right (by positivity) hr1
  have hK : (F.natDegree : ℝ) ≤ weilK F.natDegree := by
    unfold weilK; nlinarith [(Nat.cast_nonneg F.natDegree : (0 : ℝ) ≤ F.natDegree)]
  have h3 := mul_le_mul_of_nonneg_right hW (zero_le_one.trans hr1)
  have h4 := mul_le_mul_of_nonneg_right hK (zero_le_one.trans hr1)
  rw [hr] at h3
  linarith

theorem sq_le_three_pow (d : ℕ) : (d + 1) ^ 2 ≤ 2 * 3 ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ 3]
    rcases d with _ | d
    · norm_num
    · generalize 3 ^ (d + 1) = f at *
      have h : (d + 1 + 1 + 1) ^ 2 ≤ 3 * (d + 1 + 1) ^ 2 := by ring_nf; omega
      omega

theorem weil_small (d e : ℕ) :
    4 * (weilK d + 2) ≤ √((qq k : ℝ) ^ (2 * (d + 20 + e))) := by
  have hq : 3 ≤ qq k := by
    have h1 := one_lt_q (k := k); obtain ⟨t, ht⟩ := odd_q (k := k); omega
  rw [pow_mul', Real.sqrt_sq (by positivity)]
  have : 4 * (2000 * (d + 1) ^ 2 + 2) ≤ qq k ^ (d + 20 + e) := by
    refine le_trans ?_ ((Nat.pow_le_pow_left hq (d + 20)).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ e)))
    have := sq_le_three_pow d
    have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_add]; generalize (d + 1) ^ 2 = e at *; generalize 3 ^ d = f at *
    norm_num; omega
  unfold weilK; exact_mod_cast this

open Classical in
/-- **Many ideal classes.** Let `F ∈ k[X]` not be a square over the algebraic closure, for
instance (`nonSq_of_simple`) let some irreducible divide `F` exactly once. There are a
degree `n = 2 (deg F + 20 + e)`, where the caller chooses `e`, and a set `S` of prime ideals of `k[X][√F]` of degree `n`, prime to
`F`, with the following property. Whenever every member of `T ⊆ S` is `Near c` to some
member of `R ⊆ S`, one has `q^(deg F / 2) |T| ≤ C n q^(2c) |R| |S|`. -/
theorem many_classes (hF : NonSq Ω F) (e : ℕ) :
    ∃ (n : ℕ) (S : Finset (k[X] × k[X])), n = 2 * (F.natDegree + 20 + e) ∧ S.Nonempty ∧
      (∀ I ∈ S, IsIdl F I ∧ Irreducible I.1 ∧ I.1.natDegree = n ∧ ¬ I.1 ∣ F) ∧
      ∀ (c : ℕ) (T R : Finset (k[X] × k[X])), T ⊆ S → R ⊆ S →
        (∀ I ∈ T, ∃ I₀ ∈ R, Near F c I₀ I) →
        (qq k : ℝ) ^ hf2 F * T.card ≤
          8 * qq k ^ (2 * c + 2) * (F.natDegree + 20 + e) * R.card * S.card := by
  set n := 2 * (F.natDegree + 20 + e) with hn
  obtain ⟨S, hS, hSi⟩ := exists_split hF (n := n) (by omega) (weil_small _ e)
  have hq0 : (0 : ℝ) < qq k := by exact_mod_cast Fintype.card_pos (α := k)
  refine ⟨n, S, rfl, ?_, hSi, fun c T R hT hR hcov => ?_⟩
  · rw [← card_pos]; by_contra h
    rw [not_lt, Nat.le_zero] at h; rw [h] at hS; simp at hS
    exact absurd hS (not_le.2 (pow_pos hq0 _))
  have hm : 2 * hf2 F ≤ n := by unfold hf2; omega
  have hcov' : T.card ≤ R.card * qq k ^ (n + 2 * c - hf2 F + 2) := by
    refine (card_le_card (t := R.biUnion fun I₀ => T.filter (Near F c I₀)) fun I hI => ?_).trans
      (card_biUnion_le_card_mul _ _ _ fun I₀ h0 => ?_)
    · obtain ⟨I₀, h0, h⟩ := hcov I hI
      exact mem_biUnion.2 ⟨I₀, h0, mem_filter.2 ⟨hI, h⟩⟩
    · obtain ⟨h1, -, h2, -⟩ := hSi I₀ (hR h0)
      have := card_near_le hF.base (c := c) h1 (h2 ▸ hm) (T.filter (Near F c I₀)) fun I hI =>
        ⟨(hSi I (hT (mem_filter.1 hI).1)).1, (mem_filter.1 hI).2⟩
      rwa [h2] at this
  have hnat : qq k ^ hf2 F * T.card ≤ qq k ^ (2 * c + 2) * R.card * qq k ^ n := by
    calc _ ≤ qq k ^ hf2 F * (R.card * qq k ^ (n + 2 * c - hf2 F + 2)) := Nat.mul_le_mul_left _ hcov'
      _ = R.card * qq k ^ (hf2 F + (n + 2 * c - hf2 F + 2)) := by rw [pow_add]; ring
      _ = _ := by
        rw [show hf2 F + (n + 2 * c - hf2 F + 2) = 2 * c + 2 + n by omega, pow_add]; ring
  have h' : (qq k : ℝ) ^ hf2 F * T.card ≤ qq k ^ (2 * c + 2) * R.card * qq k ^ n := by
    exact_mod_cast hnat
  have hn' : (n : ℝ) = 2 * (F.natDegree + 20 + e) := by rw [hn]; push_cast; ring
  rw [hn'] at hS
  calc _ ≤ _ := h'
    _ ≤ qq k ^ (2 * c + 2) * R.card * (4 * (2 * (F.natDegree + 20 + e)) * S.card) := by gcongr
    _ = _ := by ring

end Primes

end

end ClassNumber
