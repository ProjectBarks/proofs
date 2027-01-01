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

public import FunctionFieldKernel.Poly.Count

/-!
# Mertens-type bounds for monic irreducible polynomials
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Polys

open Finset Real Polynomial CleanPairs Mon
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-- Reciprocal norm. -/
def rn (a : Mon F) : ℝ := 1 / (qq F : ℝ) ^ a.deg

lemma rn_pos (a : Mon F) : 0 < rn a := by have := qq_pos (F := F); unfold rn; positivity

lemma rn_mul (a b : Mon F) : rn (a * b) = rn a * rn b := by
  rw [rn, deg_mul, pow_add, rn, rn, one_div_mul_one_div]

lemma rn_le_half {p : Mon F} (hp : p.IsP) : rn p ≤ 1 / 2 := by
  refine one_div_le_one_div_of_le two_pos ?_
  have h : (2 : ℝ) ≤ qq F := by exact_mod_cast two_le_qq (F := F)
  exact h.trans (le_self_pow₀ (by linarith) hp.deg_pos.ne')

lemma rsum_rn (S : Finset (Mon F)) : (arith F).rsum S = ∑ a ∈ S, rn a := rsum_eq S

/-- Primes of degree less than `D`. -/
def pr (D : ℕ) : Finset (Mon F) := {p ∈ lt D | p.IsP}

lemma mem_pr {D : ℕ} {p : Mon F} : p ∈ pr D ↔ p.deg < D ∧ p.IsP := by rw [pr, mem_filter, mem_lt]

lemma card_dvd_ofDeg {m : ℕ} {p : Mon F} (hp : p.deg ≤ m) :
    #({f ∈ ofDeg m | p ∣ f}) = qq F ^ (m - p.deg) := by
  rw [← card_ofDeg (F := F)]
  symm
  refine card_nbij (fun t => p * t) (fun t ht => ?_) (fun t _ t' _ h => ?_) (fun f hf => ?_)
  · exact mem_filter.2 ⟨mem_ofDeg.2 (by rw [deg_mul, mem_ofDeg.1 ht]; omega), dvd_mul_right _ _⟩
  · exact ext' (mul_left_cancel₀ p.ne (congrArg Subtype.val h))
  · obtain ⟨hf, t, rfl⟩ := mem_filter.1 hf
    rw [mem_ofDeg, deg_mul] at hf
    exact ⟨t, mem_ofDeg.2 (by omega), rfl⟩

/-- Chebyshev's upper bound. -/
lemma cheb (m : ℕ) (P : Finset (Mon F)) (hP : ∀ p ∈ P, p.IsP ∧ p.deg ≤ m) :
    ∑ p ∈ P, (p.deg : ℝ) * rn p ≤ m := by
  have hq := qq_pos (F := F)
  have h1 : ∑ p ∈ P, p.deg * qq F ^ (m - p.deg) ≤ m * qq F ^ m := by
    calc _ = ∑ p ∈ P, ∑ f ∈ ofDeg m, if p ∣ f then p.deg else 0 :=
          sum_congr rfl fun p hp => by rw [← sum_filter, sum_const, card_dvd_ofDeg (hP p hp).2,
            smul_eq_mul, mul_comm]
      _ = ∑ f ∈ ofDeg m, ∑ p ∈ P.filter (· ∣ f), p.deg := by
          rw [sum_comm]; simp only [sum_filter]
      _ ≤ ∑ f ∈ ofDeg (F := F) m, m := sum_le_sum fun f hf => by
          rw [← deg_prod, ← mem_ofDeg.1 hf]
          exact deg_le (dvd_iff.2 (prod_dvd (fun p hp => (hP p (mem_filter.1 hp).1).1)
            fun p hp => dvd_iff.1 (mem_filter.1 hp).2))
      _ = _ := by rw [sum_const, card_ofDeg, smul_eq_mul, mul_comm]
  have h2 : ∑ p ∈ P, (p.deg : ℝ) * (qq F : ℝ) ^ (m - p.deg) ≤ m * (qq F : ℝ) ^ m := by
    exact_mod_cast h1
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (qq F : ℝ) ^ m by positivity)
  rw [sum_mul]
  refine le_trans (le_of_eq (sum_congr rfl fun p hp => ?_)) h2
  have := sz_eq (hP p hp).2
  rw [← this, sz, rn]; ring

/-- Mass in a block of degrees `[a, 2a)`. -/
lemma block_le {a : ℕ} (ha : 1 ≤ a) (P : Finset (Mon F))
    (hP : ∀ p ∈ P, p.IsP ∧ a ≤ p.deg ∧ p.deg < 2 * a) : ∑ p ∈ P, rn p ≤ 2 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h := cheb (2 * a) P fun p hp => ⟨(hP p hp).1, (hP p hp).2.2.le⟩
  push_cast at h
  refine le_of_mul_le_mul_left ?_ ha'
  rw [mul_sum, mul_comm (a : ℝ)]
  exact (sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
    (by exact_mod_cast (hP p hp).2.1) (rn_pos p).le).trans h

lemma block_real {y : ℝ} (hy : 5 ≤ y) (P : Finset (Mon F))
    (hP : ∀ p ∈ P, p.IsP ∧ y ≤ p.N ∧ (p.N : ℝ) < y ^ 2) : ∑ p ∈ P, 1 / (p.N : ℝ) ≤ 2 := by
  simp only [N_cast] at hP ⊢
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨p₀, hp₀, hmin⟩ := exists_min_image P deg hne
  refine block_le (hP p₀ hp₀).1.deg_pos P fun p hp => ⟨(hP p hp).1, hmin p hp, ?_⟩
  have h1 : (qq F : ℝ) ^ p.deg < (qq F : ℝ) ^ (2 * p₀.deg) := by
    rw [mul_comm, pow_mul]
    exact (hP p hp).2.2.trans_le (pow_le_pow_left₀ (by linarith) (hP p₀ hp₀).2.1 2)
  exact (pow_lt_pow_iff_right₀ (by exact_mod_cast two_le_qq (F := F))).1 h1

lemma surv_nonneg {P : Finset (Mon F)} {g : Mon F → ℝ} (hg : ∀ p ∈ P, g p ≤ 1) :
    0 ≤ ∏ p ∈ P, (1 - g p) := prod_nonneg fun p hp => sub_nonneg.2 (hg p hp)

/-- Lower bound for Euler products over a range of degrees. -/
lemma mertens_deg (g : Mon F → ℝ) (n : ℕ) : ∀ (a b : ℕ) (P : Finset (Mon F)), 1 ≤ a → b ≤ a + n →
    (∀ p ∈ P, p.IsP ∧ a ≤ p.deg ∧ p.deg < b ∧ 0 ≤ g p ∧ g p ≤ 2 * rn p ∧ g p ≤ 1 / 2) →
    exp (-8) * ((a : ℝ) / max (a : ℝ) (b : ℝ)) ^ 12 ≤ ∏ p ∈ P, (1 - g p) := by
  induction n with
  | zero =>
    intro a b P ha hb hP
    rw [prod_eq_one fun p hp => absurd (hP p hp).2.1 (by have := (hP p hp).2.2.1; omega)]
    have : (0 : ℝ) < a := by exact_mod_cast ha
    rw [max_eq_left (by exact_mod_cast (by omega : b ≤ a)), div_self this.ne', one_pow, mul_one]
    exact exp_le_one_iff.2 (by norm_num)
  | succ n ih =>
    intro a b P ha hb hP
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    rw [← prod_filter_mul_prod_filter_not P fun p => p.deg < 2 * a]
    set P₁ := P.filter fun p => p.deg < 2 * a
    set P₂ := P.filter fun p => ¬ p.deg < 2 * a
    have m1 := block_le ha P₁ fun p hp => ⟨(hP p (mem_filter.1 hp).1).1,
      (hP p (mem_filter.1 hp).1).2.1, (mem_filter.1 hp).2⟩
    have s1 : exp (-8) ≤ ∏ p ∈ P₁, (1 - g p) := by
      refine le_trans (exp_le_exp.2 ?_) (BrunSieve.exp_le_surv P₁ g fun p hp =>
        ⟨(hP p (mem_filter.1 hp).1).2.2.2.1, (hP p (mem_filter.1 hp).1).2.2.2.2.2⟩)
      have : ∑ p ∈ P₁, g p ≤ ∑ p ∈ P₁, 2 * rn p :=
        sum_le_sum fun p hp => (hP p (mem_filter.1 hp).1).2.2.2.2.1
      rw [← mul_sum] at this
      linarith
    have hmax : (a : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_max_left _ _
    have hmax0 : (0 : ℝ) < max (a : ℝ) (b : ℝ) := ha'.trans_le hmax
    refine mul_le_mul s1 ?_ (by positivity) ((exp_pos _).le.trans s1)
    rcases le_or_gt b (2 * a) with hb2 | hb2
    · rw [prod_eq_one (s := P₂) fun p hp => absurd (mem_filter.1 hp).2
        (not_not.2 ((hP p (mem_filter.1 hp).1).2.2.1.trans_le hb2))]
      exact pow_le_one₀ (by positivity) ((div_le_one hmax0).2 hmax)
    · have s2 := ih (2 * a) b P₂ (by omega) (by omega) fun p hp => by
        obtain ⟨h1, -, h3⟩ := hP p (mem_filter.1 hp).1
        exact ⟨h1, not_lt.1 (mem_filter.1 hp).2, h3⟩
      have hb2' : ((2 * a : ℕ) : ℝ) ≤ b := by exact_mod_cast hb2.le
      have hab : (a : ℝ) ≤ b := by exact_mod_cast (by omega : a ≤ b)
      rw [max_eq_right hb2'] at s2
      rw [max_eq_right hab]
      refine le_trans ?_ s2
      have hc : (1 : ℝ) ≤ exp (-8) * 2 ^ 12 := by
        rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _), one_mul]
        have : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
        rw [this]
        calc exp 1 ^ 8 ≤ (2.8 : ℝ) ^ 8 := pow_le_pow_left₀ (exp_pos _).le
              (by linarith [exp_one_lt_d9]) 8
          _ ≤ _ := by norm_num
      have : (((2 * a : ℕ) : ℝ) / b) ^ 12 = 2 ^ 12 * ((a : ℝ) / b) ^ 12 := by
        push_cast; ring
      rw [this, ← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hc

variable (F) in
/-- The constant in Mertens' bound. -/
def cm : ℝ := exp (-8) / (1 + log (qq F)) ^ 12

lemma cm_pos : 0 < cm F := by have := log_qq_pos (F := F); unfold cm; positivity

lemma cm_le_one : cm F ≤ 1 := by
  have := log_qq_pos (F := F)
  rw [cm, div_le_one (by positivity)]
  exact (exp_le_one_iff.2 (by norm_num)).trans (one_le_pow₀ (by linarith))

lemma lvl_ratio {v w : ℕ} (hv : 5 ≤ v) (hvw : v ≤ w) :
    log v / log w / (1 + log (qq F)) ≤ (lvl F v : ℝ) / max (lvl F v : ℝ) (lvl F w) := by
  have hL := log_qq_pos (F := F)
  have lv := one_le_log hv
  have lw : log v ≤ log w := log_le_log (by positivity) (by exact_mod_cast hvw)
  have hw : 5 ≤ w := hv.trans hvw
  rw [max_eq_right (by exact_mod_cast lvl_mono hvw)]
  have a1 := log_le_lvl (F := F) v
  have b1 := lvl_le_log (F := F) (lvl_pos (w := w) (by omega))
  have hb : (0 : ℝ) < lvl F w := by exact_mod_cast lvl_pos (F := F) (w := w) (by omega)
  have : (0:ℝ) < log w := by linarith
  rw [div_div, div_le_div_iff₀ (by positivity) hb]
  have : (lvl F w : ℝ) * log (qq F) ≤ log w * (1 + log (qq F)) := by nlinarith
  calc log v * lvl F w ≤ lvl F v * log (qq F) * lvl F w := by gcongr
    _ = lvl F v * (lvl F w * log (qq F)) := by ring
    _ ≤ _ := by gcongr

/-- Mertens' lower bound over a range of norms. -/
lemma mertens {v w : ℕ} (hv : 5 ≤ v) (hvw : v ≤ w) (P : Finset (Mon F)) (g : Mon F → ℝ)
    (hP : ∀ p ∈ P, p.IsP ∧ v ≤ p.N ∧ p.N < w ∧ 0 ≤ g p ∧ g p ≤ 2 * rn p) :
    cm F * (log v / log w) ^ 12 ≤ ∏ p ∈ P, (1 - g p) := by
  have hL := log_qq_pos (F := F)
  have lv := one_le_log hv
  have lw := one_le_log (hv.trans hvw)
  refine le_trans ?_ (mertens_deg g (lvl F w) (lvl F v) (lvl F w) P (lvl_pos (by omega))
    (Nat.le_add_left _ _) fun p hp => ?_)
  · rw [cm, div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (lvl_ratio hv hvw) _) (exp_pos _).le
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hP p hp
    refine ⟨h1, le_N_iff.1 h2, N_lt_iff.1 h3, h4, h5, h5.trans ?_⟩
    have : (5 : ℝ) ≤ (qq F : ℝ) ^ p.deg := by rw [← N_cast]; exact_mod_cast hv.trans h2
    rw [rn, mul_one_div, div_le_iff₀ (by linarith)]; linarith

/-! ### The upper bound for Euler products -/

/-- Euler product bound for divisor-closed sets. -/
lemma euler_le (P : Finset (Mon F)) (hP : ∀ p ∈ P, p.IsP) : ∀ S : Finset (Mon F),
    (∀ a ∈ S, ∀ b, b ∣ a → b ∈ S) → (∀ a ∈ S, ∀ p, p.IsP → p ∣ a → p ∈ P) →
    (∑ a ∈ S, rn a) * ∏ p ∈ P, (1 - rn p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty =>
    intro S _ hS
    rw [prod_empty, mul_one]
    have : S ⊆ {1} := fun a ha => mem_singleton.2 (by
      by_contra h
      obtain ⟨p, hp, hd⟩ := exists_p h
      exact notMem_empty p (hS a ha p hp hd))
    refine (sum_le_sum_of_subset_of_nonneg this fun a _ _ => (rn_pos a).le).trans ?_
    simp [rn, deg_one]
  | insert p P hp ih =>
    intro S hcl hS
    have hpp := hP p (mem_insert_self _ _)
    have h1 := ih (fun q hq => hP q (mem_insert_of_mem hq)) (S.filter fun a => ¬ p ∣ a)
      (fun a ha b hb => mem_filter.2 ⟨hcl a (mem_filter.1 ha).1 b hb,
        fun h => (mem_filter.1 ha).2 (h.trans hb)⟩)
      fun a ha q hq hd => (mem_insert.1 (hS a (mem_filter.1 ha).1 q hq hd)).resolve_left
        fun e => (mem_filter.1 ha).2 (e ▸ hd)
    have h2 : ∑ a ∈ S.filter (p ∣ ·), rn a ≤ rn p * ∑ a ∈ S, rn a := by
      rw [mul_sum]
      have hinj : Function.Injective fun b : Mon F => p * b := fun b c h =>
        ext' (mul_left_cancel₀ p.ne (congrArg Subtype.val h))
      calc _ ≤ ∑ a ∈ S.image (p * ·), rn a := by
            refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => (rn_pos a).le
            obtain ⟨ha, b, rfl⟩ := mem_filter.1 ha
            exact mem_image_of_mem _ (hcl _ ha b (dvd_mul_left _ _))
        _ = _ := by rw [sum_image hinj.injOn]; simp only [rn_mul]
    have h3 := sum_filter_add_sum_filter_not S (p ∣ ·) rn
    have h4 : 0 ≤ ∏ q ∈ P, (1 - rn q) := surv_nonneg fun q hq => by
      linarith [rn_le_half (hP q (mem_insert_of_mem hq))]
    rw [prod_insert hp, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by linarith) h4).trans h1

lemma sum_rn_ofDeg (d : ℕ) : ∑ a ∈ ofDeg (F := F) d, rn a = 1 := by
  have := qq_pos (F := F)
  rw [sum_congr rfl fun a ha => show rn a = 1 / (qq F : ℝ) ^ d by rw [rn, mem_ofDeg.1 ha],
    sum_const, card_ofDeg, nsmul_eq_mul, Nat.cast_pow]
  field_simp

lemma sum_rn_Ico (a b : ℕ) : ∑ x ∈ (Ico a b).biUnion (ofDeg (F := F)), rn x = (b - a : ℕ) := by
  rw [sum_biUnion fun i _ j _ hij => disjoint_left.2 fun x hi hj =>
    hij ((mem_ofDeg.1 hi).symm.trans (mem_ofDeg.1 hj))]
  simp [sum_rn_ofDeg]

lemma sum_rn_lt (D : ℕ) : ∑ x ∈ lt (F := F) D, rn x = D := by
  simpa [lt] using sum_rn_Ico (F := F) 0 D

/-- The Euler product over all primes of degree less than `D`. -/
lemma euler_upper (D : ℕ) : (D : ℝ) * ∏ p ∈ pr (F := F) D, (1 - rn p) ≤ 1 := by
  have := euler_le (pr (F := F) D) (fun p hp => (mem_pr.1 hp).2) (lt D)
    (fun a ha b hb => mem_lt.2 ((deg_le hb).trans_lt (mem_lt.1 ha)))
    fun a ha p hp hd => mem_pr.2 ⟨(deg_le hd).trans_lt (mem_lt.1 ha), hp⟩
  rwa [sum_rn_lt] at this

lemma euler_pos {P : Finset (Mon F)} (hP : ∀ p ∈ P, p.IsP) : 0 < ∏ p ∈ P, (1 - rn p) :=
  prod_pos fun p hp => by linarith [rn_le_half (hP p hp)]

variable (F) in
/-- The Euler product over primes of norm less than `5`. -/
def small : ℝ := ∏ p ∈ pr (F := F) (lvl F 5), (1 - rn p)

lemma small_pos : 0 < small F := euler_pos fun _ hp => (mem_pr.1 hp).2

/-- Sifting primes of norm in `[5, w)`. -/
def sp (w : ℕ) : Finset (Mon F) := {p ∈ pr (lvl F w) | 5 ≤ p.N}

lemma mem_sp {w : ℕ} {p : Mon F} : p ∈ sp w ↔ p.N < w ∧ p.IsP ∧ 5 ≤ p.N := by
  rw [sp, mem_filter, mem_pr, N_lt_iff, and_assoc]

lemma sp_mono {v w : ℕ} (h : v ≤ w) : sp (F := F) v ⊆ sp w := fun p hp => by
  rw [mem_sp] at hp ⊢; exact ⟨hp.1.trans_le h, hp.2⟩

lemma euler_split {v : ℕ} (hv : 5 ≤ v) :
    ∏ p ∈ pr (F := F) (lvl F v), (1 - rn p) = (∏ p ∈ sp (F := F) v, (1 - rn p)) * small F := by
  rw [sp, small, ← prod_filter_mul_prod_filter_not (pr (lvl F v)) fun p => 5 ≤ p.N]
  congr 2
  ext p
  simp only [mem_filter, mem_pr, ← N_lt_iff]
  exact ⟨fun h => ⟨not_le.1 h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans_le hv, h.2⟩, not_le.2 h.1⟩⟩

/-- Upper bound for the Euler product over the sifting primes. -/
lemma euler_sp {v : ℕ} (hv : 5 ≤ v) :
    ∏ p ∈ sp (F := F) v, (1 - rn p) ≤ log (qq F) / small F / log v := by
  have hL := log_qq_pos (F := F)
  have hs := small_pos (F := F)
  have lv := one_le_log hv
  have h := euler_upper (F := F) (lvl F v)
  rw [euler_split hv] at h
  have h0 := euler_pos (P := sp (F := F) v) fun _ hp => (mem_sp.1 hp).2.1
  rw [div_div, le_div_iff₀ (by positivity)]
  calc _ ≤ (∏ p ∈ sp (F := F) v, (1 - rn p)) * (small F * (lvl F v * log (qq F))) := by
        gcongr; exact log_le_lvl v
    _ = (lvl F v * ((∏ p ∈ sp (F := F) v, (1 - rn p)) * small F)) * log (qq F) := by ring
    _ ≤ 1 * log (qq F) := by gcongr
    _ = _ := one_mul _

/-! ### The sieve -/

/-- Brun's sieve on a residue class. -/
def Sieve (F : Type) [Field F] [Finite F] (κ : ℕ) : Prop :=
  ∀ (n : ℕ) (B : Mon F) (r : F[X]) (w : ℕ) (P : Finset (Mon F)) (R : Mon F → Finset F[X]),
    5 ≤ w → P ⊆ sp w → Sys B P R → (∀ p ∈ P, #(R p) ≤ 2) →
    |((#{u ∈ cls n B r | ∀ p ∈ P, u %ₘ (p : F[X]) ∉ R p} : ℕ) : ℝ) -
        sz n B * ∏ p ∈ P, (1 - gd R p)| ≤
      sz n B * (∏ p ∈ P, (1 - gd R p)) / 2 + (w : ℝ) ^ κ

lemma exists_sieve : ∃ κ : ℕ, 1 ≤ κ ∧ Sieve F κ := by
  obtain ⟨κ, hκ, H⟩ := BrunSieve.brun_sieve 2
  refine ⟨κ, hκ, fun n B r w P R hw hP S hR => ?_⟩
  have hN : ∀ p ∈ P, (5 : ℝ) ≤ p.N ∧ (p.N : ℝ) < w := fun p hp =>
    ⟨by exact_mod_cast (mem_sp.1 (hP hp)).2.2, by exact_mod_cast (mem_sp.1 (hP hp)).1⟩
  have := H (fun p : Mon F => (p.N : ℝ)) w (cls n B r) (sz n B) 1 P
    (fun p u => u %ₘ (p : F[X]) ∈ R p) (gd R) (by exact_mod_cast hw) (sz_nonneg _ _) zero_le_one
    hN (fun p hp => ⟨by unfold gd; positivity, by
      rw [gd, N_cast]; gcongr; exact_mod_cast hR p hp⟩)
    (fun y hy => block_real hy _ fun p hp =>
      ⟨(mem_sp.1 (hP (mem_filter.1 hp).1)).2.1, (mem_filter.1 hp).2⟩)
    fun J hJ => by
      rw [one_mul]
      refine (count_approx n r ⟨fun p hp => S.cop p (hJ hp),
        fun p hp q hq => S.pair p (hJ hp) q (hJ hq), fun p hp => S.res p (hJ hp)⟩).trans ?_
      refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have : (#(R p) : ℝ) ≤ 2 := by exact_mod_cast hR p (hJ hp)
      linarith [hN p (hJ hp)]
  rwa [one_mul] at this

end

end Polys
