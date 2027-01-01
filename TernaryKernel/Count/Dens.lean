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

public import TernaryKernel.Count.Box
public import TernaryKernel.Sieve.Count

/-!
# Local densities of `x² + D y² = b` and the count (6.1)
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib.Conic

open Finset

/-- Reduction of an integer point into `[0, L)²`. -/
def red (L : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := (z.1 % L, z.2 % L)

/-- The square `[0, L)²`. -/
def grid (L : ℕ) : Finset (ℤ × ℤ) := box (0, 0) L

lemma mem_grid {L : ℕ} {z : ℤ × ℤ} : z ∈ grid L ↔ (0 ≤ z.1 ∧ z.1 < L) ∧ (0 ≤ z.2 ∧ z.2 < L) := by
  simp [grid, mem_box]

lemma red_mem {L : ℕ} (hL : 0 < L) (z : ℤ × ℤ) : red L z ∈ grid L := by
  have : (0 : ℤ) < L := by exact_mod_cast hL
  exact mem_grid.2 ⟨⟨Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this⟩,
    Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this⟩

lemma red_of_mem {L : ℕ} {z : ℤ × ℤ} (h : z ∈ grid L) : red L z = z := by
  rw [mem_grid] at h
  exact Prod.ext (Int.emod_eq_of_lt h.1.1 h.1.2) (Int.emod_eq_of_lt h.2.1 h.2.2)

lemma red_eq_iff {L : ℕ} {z w : ℤ × ℤ} :
    red L z = red L w ↔ (L : ℤ) ∣ z.1 - w.1 ∧ (L : ℤ) ∣ z.2 - w.2 := by
  simp only [red, Prod.mk.injEq, ← Int.modEq_iff_dvd, Int.ModEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

lemma red_red {L M : ℕ} (h : L ∣ M) (z : ℤ × ℤ) : red L (red M z) = red L z := by
  have h' : (L : ℤ) ∣ M := Int.natCast_dvd_natCast.2 h
  exact Prod.ext (Int.emod_emod_of_dvd _ h') (Int.emod_emod_of_dvd _ h')

lemma red_self (L : ℕ) (z : ℤ × ℤ) : red L (red L z) = red L z := red_red dvd_rfl z

lemma dvd_val_red (D : ℤ) (L : ℕ) (b : ℤ) (z : ℤ × ℤ) :
    (L : ℤ) ∣ val D (red L z) - b ↔ (L : ℤ) ∣ val D z - b := by
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := red_eq_iff.1 (red_self L z)
  have : val D (red L z) - b = (val D z - b) +
      L * (s * ((red L z).1 + z.1) + D * t * ((red L z).2 + z.2)) := by
    simp only [val]; linear_combination ((red L z).1 + z.1) * hs + D * ((red L z).2 + z.2) * ht
  rw [this, dvd_add_left (dvd_mul_right _ _)]

/-- Solutions of `x² + D y² ≡ b (mod L)`. -/
def sols (D : ℤ) (L : ℕ) (b : ℤ) : Finset (ℤ × ℤ) := (grid L).filter fun z => (L : ℤ) ∣ val D z - b

def rho (D : ℤ) (L : ℕ) (b : ℤ) : ℕ := (sols D L b).card

lemma mem_sols {D b : ℤ} {L : ℕ} {z : ℤ × ℤ} :
    z ∈ sols D L b ↔ z ∈ grid L ∧ (L : ℤ) ∣ val D z - b := mem_filter

lemma red_mem_sols {D b : ℤ} {L : ℕ} (hL : 0 < L) {z : ℤ × ℤ} :
    red L z ∈ sols D L b ↔ (L : ℤ) ∣ val D z - b := by
  rw [mem_sols, dvd_val_red]; exact and_iff_right (red_mem hL z)

lemma rho_congr {D b b' : ℤ} {L : ℕ} (h : (L : ℤ) ∣ b - b') : rho D L b = rho D L b' := by
  unfold rho sols; congr 1
  refine filter_congr fun z _ => ?_
  rw [show val D z - b' = (val D z - b) + (b - b') by ring, dvd_add_left h]

lemma rho_one (D b : ℤ) : rho D 1 b = 1 := by
  unfold rho sols
  rw [card_eq_one]; refine ⟨(0, 0), ?_⟩
  ext z; simp only [mem_filter, mem_grid, mem_singleton, Nat.cast_one, one_dvd, and_true,
    Prod.ext_iff]; omega

lemma dvd_mul_cop {m n : ℕ} (h : m.Coprime n) {x : ℤ} :
    ((m * n : ℕ) : ℤ) ∣ x ↔ (m : ℤ) ∣ x ∧ (n : ℤ) ∣ x := by
  push_cast
  exact ⟨fun h' => ⟨(dvd_mul_right _ _).trans h', (dvd_mul_left _ _).trans h'⟩,
    fun h' => (Nat.isCoprime_iff_coprime.2 h).mul_dvd h'.1 h'.2⟩

lemma exists_crt {m n : ℕ} (h : m.Coprime n) (a b : ℤ) :
    ∃ x : ℤ, (m : ℤ) ∣ x - a ∧ (n : ℤ) ∣ x - b := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h
  exact ⟨a * v * n + b * u * m, ⟨u * (b - a), by linear_combination a * huv⟩,
    ⟨v * (a - b), by linear_combination b * huv⟩⟩

lemma rho_mul (D b : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    rho D (m * n) b = rho D m b * rho D n b := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  unfold rho
  rw [← card_product]
  refine card_nbij (fun z => (red m z, red n z)) ?_ ?_ ?_
  · intro z hz
    have := (dvd_mul_cop h).1 (mem_sols.1 hz).2
    exact mem_product.2 ⟨(red_mem_sols hm).2 this.1, (red_mem_sols hn).2 this.2⟩
  · intro z hz w hw e
    simp only [Prod.mk.injEq] at e
    have e1 := red_eq_iff.1 e.1
    have e2 := red_eq_iff.1 e.2
    have : red (m * n) z = red (m * n) w :=
      red_eq_iff.2 ⟨(dvd_mul_cop h).2 ⟨e1.1, e2.1⟩, (dvd_mul_cop h).2 ⟨e1.2, e2.2⟩⟩
    rwa [red_of_mem (mem_sols.1 hz).1, red_of_mem (mem_sols.1 hw).1] at this
  · rintro ⟨z, w⟩ hzw
    obtain ⟨hz, hw⟩ := mem_product.1 (mem_coe.1 hzw)
    dsimp only at hz hw
    obtain ⟨hz1, hz2⟩ := mem_sols.1 hz
    obtain ⟨hw1, hw2⟩ := mem_sols.1 hw
    obtain ⟨x, hx1, hx2⟩ := exists_crt h z.1 w.1
    obtain ⟨y, hy1, hy2⟩ := exists_crt h z.2 w.2
    have e1 : red m (red (m * n) (x, y)) = z := by
      rw [red_red (dvd_mul_right _ _), ← red_of_mem hz1]; exact red_eq_iff.2 ⟨hx1, hy1⟩
    have e2 : red n (red (m * n) (x, y)) = w := by
      rw [red_red (dvd_mul_left _ _), ← red_of_mem hw1]; exact red_eq_iff.2 ⟨hx2, hy2⟩
    refine ⟨red (m * n) (x, y), mem_sols.2 ⟨red_mem hmn _, (dvd_mul_cop h).2 ⟨?_, ?_⟩⟩,
      Prod.ext e1 e2⟩
    · rw [← red_mem_sols hm, e1]; exact mem_sols.2 ⟨hz1, hz2⟩
    · rw [← red_mem_sols hn, e2]; exact mem_sols.2 ⟨hw1, hw2⟩

/-! ### Comparison with `ZMod` -/

lemma card_grid_filter {L : ℕ} [NeZero L] (P : ZMod L × ZMod L → Prop) [DecidablePred P]
    (Q : ℤ × ℤ → Prop) [DecidablePred Q] (h : ∀ z, Q z ↔ P ((z.1 : ZMod L), (z.2 : ZMod L))) :
    ((grid L).filter Q).card = (univ.filter P).card := by
  have hL : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have key : ∀ x : ℤ, 0 ≤ x → x < L → (((x : ZMod L).val : ℕ) : ℤ) = x := fun x h0 h1 => by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]
  refine card_nbij' (fun z => ((z.1 : ZMod L), (z.2 : ZMod L)))
    (fun w => (((w.1.val : ℕ) : ℤ), ((w.2.val : ℕ) : ℤ))) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_filter.2 ⟨mem_univ _, (h z).1 (mem_filter.1 hz).2⟩
  · intro w hw
    refine mem_filter.2 ⟨mem_grid.2 ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩, (h _).2 ?_⟩
    · simp only; exact_mod_cast ZMod.val_lt w.1
    · simp only; exact_mod_cast ZMod.val_lt w.2
    · simpa using (mem_filter.1 hw).2
  · intro z hz
    have := mem_grid.1 (mem_filter.1 hz).1
    exact Prod.ext (key _ this.1.1 this.1.2) (key _ this.2.1 this.2.2)
  · intro w _; simp

lemma cast_ne_zero {l : ℕ} {x : ℤ} : (x : ZMod l) ≠ 0 ↔ ¬ (l : ℤ) ∣ x :=
  not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd x l)

/-- `l` is an odd prime dividing neither `D` nor `b`. -/
def Good (D b : ℤ) (l : ℕ) : Prop := l.Prime ∧ l ≠ 2 ∧ ¬ (l : ℤ) ∣ D ∧ ¬ (l : ℤ) ∣ b

lemma two_ne_zero' {l : ℕ} (hl : l.Prime) (h2 : l ≠ 2) : (2 : ZMod l) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 this)

lemma rho_prime (D b : ℤ) {l : ℕ} [Fact l.Prime] : rho D l b = (con (D : ZMod l) b).card := by
  refine card_grid_filter _ _ fun z => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sub_eq_zero (a := nrm _ _)]
  simp [val, nrm]

section prime
variable {q : ℕ} [hq : Fact q.Prime] {D : ZMod q}

lemma card_con_eq (b : ZMod q) {z : ZMod q × ZMod q} (hz : nrm D z = b) (hb : b ≠ 0) :
    (con D b).card = (con D 1).card := by
  have hn : nrm D z ≠ 0 := hz ▸ hb
  symm
  refine card_nbij (mul D z) ?_ (mul_inj hn).injOn ?_
  · intro g hg
    rw [mem_coe, mem_con] at hg ⊢; rw [nrm_mul, hg, hz, mul_one]
  · intro w hw
    rw [mem_coe, mem_con] at hw
    obtain ⟨g, rfl⟩ := Finite.injective_iff_surjective.1 (mul_inj hn) w
    refine ⟨g, mem_con.2 ?_, rfl⟩
    rw [nrm_mul, hz] at hw
    exact mul_left_cancel₀ hb (hw.trans (mul_one b).symm)

/-- The rational parametrization of the conic of norm one. -/
def par (D t : ZMod q) : ZMod q × ZMod q :=
  ((1 - D * t ^ 2) / (1 + D * t ^ 2), 2 * t / (1 + D * t ^ 2))

lemma par_nrm {t : ZMod q} (ht : 1 + D * t ^ 2 ≠ 0) : nrm D (par D t) = 1 := by
  simp only [par, nrm]; field_simp; ring

lemma par_fst {t : ZMod q} (ht : 1 + D * t ^ 2 ≠ 0) :
    1 + (par D t).1 = 2 / (1 + D * t ^ 2) := by
  simp only [par]; field_simp; ring

lemma par_inv (h2 : (2 : ZMod q) ≠ 0) {t : ZMod q} (ht : 1 + D * t ^ 2 ≠ 0) :
    (par D t).2 / (1 + (par D t).1) = t := by
  rw [par_fst ht]; simp only [par]; field_simp
  rw [mul_div_assoc, div_self (fun h => ht (by linear_combination h)), mul_one]

lemma card_con_one (hD : D ≠ 0) (h2 : (2 : ZMod q) ≠ 0) :
    q ≤ (con D 1).card + 2 ∧ (con D 1).card ≤ q + 1 := by
  set T := univ.filter fun t : ZMod q => 1 + D * t ^ 2 ≠ 0
  have hT : ∀ t ∈ T, 1 + D * t ^ 2 ≠ 0 := fun t ht => (mem_filter.1 ht).2
  constructor
  · have h1 : T.card ≤ (con D 1).card :=
      card_le_card_of_injOn (par D) (fun t ht => mem_con.2 (par_nrm (hT t ht)))
        fun s hs t ht e => by rw [← par_inv h2 (hT s hs), e, par_inv h2 (hT t ht)]
    have h3 : (univ.filter fun t : ZMod q => ¬ 1 + D * t ^ 2 ≠ 0).card ≤ 2 := by
      refine card_le_two _ fun x hx y hy z hz => ?_
      simp only [mem_filter, mem_univ, true_and, not_not] at hx hy hz
      exact sq_three (mul_left_cancel₀ hD (by linear_combination hx - hy))
        (mul_left_cancel₀ hD (by linear_combination hx - hz))
    have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod q)))
      fun t => 1 + D * t ^ 2 ≠ 0
    rw [card_univ, ZMod.card] at this
    change T.card + _ = q at this
    omega
  · have : con D 1 ⊆ insert (-1, 0) (univ.image (par D)) := by
      rintro ⟨x, y⟩ hg
      rw [mem_con] at hg
      simp only [nrm] at hg
      by_cases hx : 1 + x = 0
      · have hx' : x = -1 := by linear_combination hx
        subst hx'
        have : D * y ^ 2 = 0 := by linear_combination hg
        have : y = 0 := by simpa [hD] using this
        simp [this]
      · refine mem_insert_of_mem (mem_image.2 ⟨y / (1 + x), mem_univ _, ?_⟩)
        have e : 1 + D * (y / (1 + x)) ^ 2 = 2 / (1 + x) := by
          field_simp; linear_combination hg
        simp only [par, e, Prod.mk.injEq]
        constructor
        · field_simp; linear_combination -hg
        · field_simp
    refine (card_le_card this).trans ((card_insert_le _ _).trans ?_)
    have := card_image_le (s := (univ : Finset (ZMod q))) (f := par D)
    rw [card_univ, ZMod.card] at this
    omega

lemma con_nonempty (hD : D ≠ 0) (hodd : q % 2 = 1) (b : ZMod q) : ∃ z, nrm D z = b := by
  open Polynomial in
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic (R := ZMod q) (f := X ^ 2)
    (g := C D * X ^ 2 - C b) (by compute_degree!)
    (by compute_degree!)
    (by rwa [ZMod.card])
  refine ⟨(x, y), ?_⟩
  simp at h
  simp only [nrm]; linear_combination h

/-- A nontrivial linear equation in two variables has `q` solutions. -/
lemma card_lin {α β : ZMod q} (h : α ≠ 0 ∨ β ≠ 0) (γ : ZMod q) :
    (univ.filter fun w : ZMod q × ZMod q => α * w.1 + β * w.2 = γ).card = q := by
  have aux : ∀ {α : ZMod q} (β γ : ZMod q), α ≠ 0 →
      (univ.filter fun w : ZMod q × ZMod q => α * w.1 + β * w.2 = γ).card = q := by
    intro α β γ hα
    refine Eq.trans ?_ ((card_univ (α := ZMod q)).trans (ZMod.card q))
    refine card_nbij' (fun w => w.2) (fun t => ((γ - β * t) / α, t)) (fun _ _ => mem_univ _)
      ?_ ?_ (fun _ _ => rfl)
    · intro t _
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only; field_simp; ring
    · intro w hw
      have := (mem_filter.1 hw).2
      refine Prod.ext ?_ rfl
      simp only; field_simp; linear_combination -this
  rcases h with h | h
  · exact aux β γ h
  · refine Eq.trans ?_ (aux α γ h)
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) <;>
      intro w hw <;> have := (mem_filter.1 hw).2 <;>
      exact mem_filter.2 ⟨mem_univ _, by simp only [Prod.fst_swap, Prod.snd_swap]; linear_combination this⟩

end prime

lemma rho_prime_bounds {D b : ℤ} {l : ℕ} (h : Good D b l) : l ≤ rho D l b + 2 ∧ rho D l b ≤ l + 1 := by
  obtain ⟨hl, h2, hD, hb⟩ := h
  have := Fact.mk hl
  rw [rho_prime]
  rw [← cast_ne_zero] at hD hb
  obtain ⟨z, hz⟩ := con_nonempty hD (hl.eq_two_or_odd.resolve_left h2) (b : ZMod l)
  rw [card_con_eq _ hz hb]
  exact card_con_one hD (two_ne_zero' hl h2)

/-! ### Hensel lifting -/

lemma rho_lift {D b : ℤ} {l N : ℕ} (h : Good D b l) (hlN : l ∣ N) (hN : 0 < N) :
    rho D (N * l) b = l * rho D N b := by
  obtain ⟨hl, h2, hD, hb⟩ := h
  have := Fact.mk hl
  have hl0 := hl.pos
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hlN' : (l : ℤ) ∣ N := Int.natCast_dvd_natCast.2 hlN
  unfold rho
  rw [card_eq_sum_card_fiberwise (f := red N) (t := sols D N b) fun z hz =>
    (red_mem_sols hN).2 ((Int.natCast_dvd_natCast.2 (dvd_mul_right N l)).trans (mem_sols.1 hz).2)]
  rw [show l * (sols D N b).card = ∑ _z ∈ sols D N b, l by rw [sum_const, smul_eq_mul, mul_comm]]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hzg, c, hc⟩ := mem_sols.1 hz
  rw [mem_grid] at hzg
  have hred : ∀ w ∈ grid l, red N (z.1 + N * w.1, z.2 + N * w.2) = z := fun w _ => by
    exact (red_eq_iff.2 ⟨⟨w.1, by simp⟩, ⟨w.2, by simp⟩⟩).trans (red_of_mem (mem_grid.2 hzg))
  have hgrid : ∀ w ∈ grid l, ((z.1 + N * w.1, z.2 + N * w.2) : ℤ × ℤ) ∈ grid (N * l) := by
    intro w hw
    rw [mem_grid] at hw ⊢
    push_cast
    have a1 : (N : ℤ) * (w.1 + 1) ≤ N * l := mul_le_mul_of_nonneg_left (by omega) hN'.le
    have a2 : (N : ℤ) * (w.2 + 1) ≤ N * l := mul_le_mul_of_nonneg_left (by omega) hN'.le
    have a3 := mul_nonneg hN'.le hw.1.1
    have a4 := mul_nonneg hN'.le hw.2.1
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hdvd : ∀ w : ℤ × ℤ, ((N * l : ℕ) : ℤ) ∣ val D (z.1 + N * w.1, z.2 + N * w.2) - b ↔
      (2 * z.1 : ZMod l) * w.1 + (2 * D * z.2 : ZMod l) * w.2 = -c := by
    intro w
    have e : val D (z.1 + N * w.1, z.2 + N * w.2) - b =
        N * ((c + (2 * z.1 * w.1 + 2 * D * z.2 * w.2)) + N * (w.1 ^ 2 + D * w.2 ^ 2)) := by
      simp only [val] at hc ⊢; linear_combination hc
    rw [e, Nat.cast_mul, mul_dvd_mul_iff_left hN'.ne', dvd_add_left (hlN'.mul_right _),
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    constructor <;> intro h <;> linear_combination h
  have hne : (2 * z.1 : ZMod l) ≠ 0 ∨ (2 * D * z.2 : ZMod l) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have t2 := two_ne_zero' hl h2
    have x0 : (z.1 : ZMod l) = 0 := (mul_eq_zero.1 hcon.1).resolve_left t2
    have y0 : (z.2 : ZMod l) = 0 := (mul_eq_zero.1 hcon.2).resolve_left
      (mul_ne_zero t2 (cast_ne_zero.2 hD))
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 (hlN'.trans ⟨c, hc⟩)
    simp [val, x0, y0] at this
    exact cast_ne_zero.2 hb this
  refine Eq.trans ?_ ((card_grid_filter _
    (fun w : ℤ × ℤ => ((N * l : ℕ) : ℤ) ∣ val D (z.1 + N * w.1, z.2 + N * w.2) - b) hdvd).trans
    (card_lin hne (-c)))
  symm
  refine card_nbij (fun w => (z.1 + N * w.1, z.2 + N * w.2)) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨mem_sols.2 ⟨hgrid w hw1, hw2⟩, hred w hw1⟩
  · intro w _ w' _ e
    simp only [Prod.mk.injEq, add_right_inj] at e
    exact Prod.ext (mul_left_cancel₀ hN'.ne' e.1) (mul_left_cancel₀ hN'.ne' e.2)
  · intro u hu
    obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    obtain ⟨hug, hud⟩ := mem_sols.1 hu1
    rw [mem_grid] at hug
    push_cast at hug
    have e1 : u.1 = z.1 + N * (u.1 / N) := by
      rw [← hu2]; exact (Int.emod_add_mul_ediv _ _).symm
    have e2 : u.2 = z.2 + N * (u.2 / N) := by
      rw [← hu2]; exact (Int.emod_add_mul_ediv _ _).symm
    have eu : ((z.1 + N * (u.1 / N), z.2 + N * (u.2 / N)) : ℤ × ℤ) = u := Prod.ext e1.symm e2.symm
    refine ⟨(u.1 / N, u.2 / N), mem_filter.2 ⟨mem_grid.2 ⟨⟨Int.ediv_nonneg hug.1.1 hN'.le, ?_⟩,
      Int.ediv_nonneg hug.2.1 hN'.le, ?_⟩, ?_⟩, eu⟩
    · exact Int.ediv_lt_of_lt_mul hN' (by rw [mul_comm]; exact hug.1.2)
    · exact Int.ediv_lt_of_lt_mul hN' (by rw [mul_comm]; exact hug.2.2)
    · exact (congrArg (fun u => ((N * l : ℕ) : ℤ) ∣ val D u - b) eu).mpr hud

lemma rho_pow {D b : ℤ} {l : ℕ} (h : Good D b l) (k : ℕ) :
    rho D (l ^ (k + 1)) b = l ^ k * rho D l b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rho_lift h (dvd_pow_self _ k.succ_ne_zero) (pow_pos h.1.pos _), ih]; ring

/-- All prime factors of `L` are good. -/
def Adm (D b : ℤ) (L : ℕ) : Prop := 0 < L ∧ ∀ l, l.Prime → l ∣ L → Good D b l

lemma Adm.of_dvd {D b : ℤ} {L M : ℕ} (h : Adm D b L) (hM : M ∣ L) : Adm D b M :=
  ⟨Nat.pos_of_dvd_of_pos hM h.1, fun l hl hd => h.2 l hl (hd.trans hM)⟩

/-- Multiplying the modulus by a prime already dividing it. -/
lemma rho_mul_of_dvd {D b : ℤ} {l L : ℕ} (h : Adm D b L) (hl : l.Prime) (hd : l ∣ L) :
    rho D (L * l) b = l * rho D L b := by
  obtain ⟨k, a, ha, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.1.ne' l hl.ne_one
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | k
    · simp at hd; exact absurd hd ha
    · exact ⟨k, rfl⟩
  have hg := h.2 l hl hd
  have ha0 : 0 < a := Nat.pos_of_mul_pos_left h.1
  have hc : (l ^ (k + 1)).Coprime a := (hl.coprime_iff_not_dvd.2 ha).pow_left _
  have hc' : (l ^ (k + 1 + 1)).Coprime a := (hl.coprime_iff_not_dvd.2 ha).pow_left _
  rw [show l ^ (k + 1) * a * l = l ^ (k + 1 + 1) * a by ring,
    rho_mul D b (pow_pos hl.pos _) ha0 hc, rho_mul D b (pow_pos hl.pos _) ha0 hc',
    rho_pow hg, rho_pow hg]
  ring

/-- The weight `∏_{l ∣ L} (1 + 1/l)`. -/
noncomputable def wt (L : ℕ) : ℝ := ∏ l ∈ L.primeFactors, (1 + 1 / (l : ℝ))

lemma rho_le {D b : ℤ} (L : ℕ) (h : Adm D b L) : (rho D L b : ℝ) ≤ L * wt L := by
  induction L using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd h.1 (lt_irrefl 0)
  | one => simp [rho_one, wt]
  | prime_pow l k hl hk =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hg := h.2 l hl (dvd_pow_self _ k.succ_ne_zero)
    rw [rho_pow hg, wt, Nat.primeFactors_prime_pow k.succ_ne_zero hl, prod_singleton]
    have : (rho D l b : ℝ) ≤ l + 1 := by exact_mod_cast (rho_prime_bounds hg).2
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.pos
    calc ((l ^ k * rho D l b : ℕ) : ℝ) ≤ (l : ℝ) ^ k * (l + 1) := by push_cast; gcongr
      _ = _ := by push_cast; field_simp; simp only [Nat.succ_eq_add_one]; ring
  | coprime m n hm hn hc ihm ihn =>
    rw [rho_mul D b (by omega) (by omega) hc, wt, Nat.Coprime.primeFactors_mul hc,
      prod_union hc.disjoint_primeFactors]
    have h1 := ihm (h.of_dvd (dvd_mul_right _ _))
    have h2 := ihn (h.of_dvd (dvd_mul_left _ _))
    unfold wt at h1 h2
    push_cast
    calc (rho D m b : ℝ) * rho D n b ≤ _ := mul_le_mul h1 h2 (by positivity)
          ((Nat.cast_nonneg _).trans h1)
      _ = _ := by ring

/-! ### Counting in a box -/

lemma card_class (a : ℤ) (R : ℕ) {L : ℕ} (hL : 0 < L) {r : ℤ} (hr : 0 ≤ r ∧ r < L) :
    |(((Ico a (a + R)).filter fun x => x % L = r).card : ℝ) - R / L| ≤ 1 := by
  have := Sv.abs_card_Ico_modEq_sub_le (a := a) (b := a + R) (M := L) (by omega)
    (by exact_mod_cast hL) r
  have e : ((Ico a (a + R)).filter fun x => x % L = r) =
      (Ico a (a + R)).filter fun x => x ≡ r [ZMOD L] :=
    filter_congr fun x _ => by rw [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2]
  rw [e]
  simpa using this

/-- The count (6.1) for an arbitrary set of classes. -/
lemma card_box_classes (a : ℤ × ℤ) (R : ℕ) {L : ℕ} (hL : 0 < L) (C : Finset (ℤ × ℤ))
    (hC : C ⊆ grid L) :
    |(((box a R).filter fun z => red L z ∈ C).card : ℝ) - C.card * ((R : ℝ) / L) ^ 2| ≤
      C.card * (2 * (R / L) + 1) := by
  rw [card_eq_sum_card_fiberwise (s := (box a R).filter fun z => red L z ∈ C) (f := red L) (t := C)
    fun z hz => (mem_filter.1 (mem_coe.1 hz)).2]
  push_cast
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hrg := mem_grid.1 (hC hr)
  have e : ((box a R).filter fun z => red L z ∈ C).filter (fun z => red L z = r) =
      ((Ico a.1 (a.1 + R)).filter fun x => x % L = r.1) ×ˢ
        ((Ico a.2 (a.2 + R)).filter fun x => x % L = r.2) := by
    ext z
    simp only [mem_filter, mem_product, box]
    constructor
    · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨⟨h1.1, rfl⟩, h1.2, rfl⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      obtain rfl : red L z = r := Prod.ext h2 h4
      exact ⟨⟨⟨h1, h3⟩, hr⟩, rfl⟩
  rw [e, card_product]
  push_cast
  have h1 := abs_le.1 (card_class a.1 R hL hrg.1)
  have h2 := abs_le.1 (card_class a.2 R hL hrg.2)
  set u : ℝ := (((Ico a.1 (a.1 + R)).filter fun x => x % L = r.1).card : ℝ)
  set v : ℝ := (((Ico a.2 (a.2 + R)).filter fun x => x % L = r.2).card : ℝ)
  set t : ℝ := R / L
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have ht : 0 ≤ t := by positivity
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- The count (6.1). -/
theorem card_box_approx (D b : ℤ) (a : ℤ × ℤ) (R : ℕ) {L : ℕ} (hL : 0 < L) :
    |(((box a R).filter fun z => (L : ℤ) ∣ val D z - b).card : ℝ) -
      rho D L b * ((R : ℝ) / L) ^ 2| ≤ rho D L b * (2 * (R / L) + 1) := by
  have := card_box_classes a R hL (sols D L b) (filter_subset _ _)
  simpa only [red_mem_sols hL, rho] using this

end PlaneLib.Conic
