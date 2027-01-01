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

public import OddDegreeKernel.Sieve.Mem
public import OddDegreeKernel.Sieve.Mid
import all OddDegreeKernel.Sieve.Mem
import all OddDegreeKernel.Sieve.Mid

/-! The sieve lower bound. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Polynomial Finset Inputs Module NumberField Filter

noncomputable section

variable {n : ℕ}

theorem ev_le {e f : ℝ} (c : ℝ) {d : ℝ} (h : e < f) (hd : 0 < d) :
    ∀ᶠ X in atTop, c * X ^ e ≤ d * X ^ f := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop (c / d),
    eventually_gt_atTop 0] with X h1 hX
  rw [div_le_iff₀' hd] at h1
  calc c * X ^ e ≤ d * X ^ (f - e) * X ^ e := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hX, sub_add_cancel]

/-- The exponent of the discriminant bound in the tail. -/
def bexp (n : ℕ) : ℝ := (n : ℝ) - 1 + rk n / 5

/-- The constant in the discriminant bound. -/
def cD (n : ℕ) : ℝ := (4 * n : ℝ) ^ (n * (n - 1))

theorem nums (hn : Deg n) : n = 2 * rk n + 1 ∧ pairs n = n * rk n ∧ 2 ≤ rk n := by
  obtain ⟨⟨r, rfl⟩, h5⟩ := hn
  have hrk : rk (2 * r + 1) = r := by unfold rk; omega
  rw [hrk]
  refine ⟨rfl, ?_, by omega⟩
  unfold pairs
  rw [Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]

theorem one_le_bexp (hn : Deg n) : 1 ≤ bexp n := by
  have : (5 : ℝ) ≤ n := by exact_mod_cast hn.2
  have : (0 : ℝ) ≤ rk n := by positivity
  unfold bexp; linarith

theorem one_le_cD (hn : Deg n) : 1 ≤ cD n := by
  have : (5 : ℝ) ≤ n := by exact_mod_cast hn.2
  exact one_le_pow₀ (by linarith)

theorem scale_eq (hn : Deg n) {X : ℝ} (hX : 0 < X) :
    (4 * n : ℝ) ^ (n * (n - 1)) * X ^ (n * (n - 1)) ≤
      (thr n X ^ rk n) ^ 2 * (cD n * X ^ bexp n) := by
  obtain ⟨e, -, -⟩ := nums hn
  have h1 : ((n * (n - 1) : ℕ) : ℝ) = n * (n - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : (n : ℝ) = 2 * rk n + 1 := by exact_mod_cast e
  rw [mul_left_comm, thr, ← pow_mul, ← Real.rpow_natCast (X ^ _),
    ← Real.rpow_mul hX.le, ← Real.rpow_add hX, ← Real.rpow_natCast X, h1, cD]
  refine le_of_eq (congrArg (fun t : ℝ => (4 * n : ℝ) ^ (n * (n - 1)) * X ^ t) ?_)
  unfold bexp; push_cast; rw [h2]; ring

/-- Distinct points of the box give distinct polynomials. -/
theorem Grid.injOn {m : ℕ} (G : Grid m) (hs : ∀ j, G.step j ≠ 0) {v w : ℕ → ℕ}
    (hv : v ∈ ibox m G.I) (hw : w ∈ ibox m G.I) (h : ∀ j < m, G.val v j = G.val w j) :
    v = w := by
  have key : ∀ k ≤ m, ∀ i, m - k ≤ i → i < m → v i = w i := fun k => by
    induction k with
    | zero => intro _ i a b; omega
    | succ k ih =>
      intro hk i a b
      by_cases c : m - k ≤ i
      · exact ih (by omega) i c b
      obtain rfl : i = m - (k + 1) := by omega
      have := G.lin v w (m - (k + 1)) b fun i a b => ih (by omega) i (by omega) b
      rw [h _ b, sub_self] at this
      have := (mul_eq_zero.1 this.symm).resolve_left (hs _)
      omega
  funext i
  by_cases hi : i < m
  · exact key m le_rfl i (by omega) hi
  · rw [(mem_ibox.1 hv).2 i (by omega), (mem_ibox.1 hw).2 i (by omega)]

theorem coprime_stp {N q : ℕ} (hq : q.Prime) (hN : ¬ q ∣ N) (j : ℕ) :
    IsCoprime (q : ℤ) (stp n N j) := by
  have : Nat.Coprime q (N ^ (n - j) * rad N) := (hq.coprime_iff_not_dvd).2 fun h => by
    rcases hq.dvd_mul.1 h with h | h
    · exact hN (hq.dvd_of_dvd_pow h)
    · exact hN (h.trans (Nat.prod_primeFactors_dvd _))
  unfold stp; exact_mod_cast Nat.isCoprime_iff_coprime.2 this

theorem vol_pos {R : Req n} (F : Fam R) : 0 < F.vol := by
  have := Nat.pos_of_ne_zero F.fits.1
  have := rad_pos F.N
  unfold Fam.vol; unfold rad at this; positivity

/-- The lower bound at one scale. -/
theorem sieve_at (hn : Deg n) {R : Req n} (F : Fam R) {c₀ : ℕ → ℤ} {K : ℕ}
    (hK : ∀ p, p.Prime → p < K → p ∣ F.N)
    (hc₀ : ∀ c : ℕ → ℤ, (∀ j, (rad F.N : ℤ) ∣ c j - c₀ j) → F.Mem (gOf n F.N c))
    {η X Y B Tm U : ℝ} (hη : 0 < η) (hX : 1 ≤ X)
    (hroots : ∀ f, InRegion n η X f → ∃ r : Fin n → ℝ, Roots (1 / 4) X r ∧
      castP ℝ f = ∏ i, (Polynomial.X - C (r i)) ∧ ∏ i, r i = 1)
    (hY : (4 * n : ℝ) ^ (n * (n - 1)) * X ^ (n * (n - 1)) ≤ (thr n X ^ rk n) ^ 2 * Y)
    (hB : B = ∏ j ∈ range (n - 1), (side n F.N η X j : ℝ))
    (hmid : ∀ T ⊆ ibox (n - 1) (side n F.N η X),
      (∀ v ∈ T, ∃ q d, q.Prime ∧ K ≤ q ∧ (q : ℝ) ≤ thr n X ∧
        (∀ j < n - 1, IsCoprime (q : ℤ) (stp n F.N j)) ∧ 1 ≤ d ∧ d + d ≤ n ∧
        Def q d (fPoly F.N (gOf n F.N (fill n F.N c₀ X v (n - 1))))) → (T.card : ℝ) ≤ Tm)
    (htail : ∀ T : Finset ℤ[X], (∀ g ∈ T, Small n F.N X Y g) → (T.card : ℝ) ≤ U)
    (hsum : Tm + U ≤ B / 2) :
    ∃ S : Finset ℤ[X], B / 2 ≤ S.card ∧ ∀ g ∈ S, F.Mem g ∧ Member R η F.N X g := by
  classical
  have hN := F.fits.1
  have h5 := hn.2
  have hX0 : 0 < X := by linarith
  let g : (ℕ → ℕ) → ℤ[X] := fun v => gOf n F.N (fill n F.N c₀ X v (n - 1))
  let G := ibox (n - 1) (side n F.N η X)
  have hmem : ∀ v, F.Mem (g v) := fun v => hc₀ _ (fill_dvd c₀ X v _)
  have hinj : ∀ T ⊆ G, Set.InjOn g T := fun T hT v hv w hw e =>
    (grid (by omega) F.N c₀ η X).injOn (fun j => (stp_pos hN j).ne') (hT hv) (hT hw)
      fun j _ => congrArg (fun p => (fPoly F.N p).coeff (j + 1)) e
  let mid : (ℕ → ℕ) → Prop := fun v => ∃ q d, q.Prime ∧ ¬ q ∣ F.N ∧ (q : ℝ) ≤ thr n X ∧
    1 ≤ d ∧ d + d ≤ n ∧ Def q d (fPoly F.N (g v))
  let S := G.filter fun v => Member R η F.N X (g v)
  let T := G.filter mid
  let V := G.filter fun v => Small n F.N X Y (g v)
  have hcov : G ⊆ S ∪ T ∪ V := fun v hv => by
    have hreg := inRegion_fill hn hN c₀ hη.le hX0.le hv
    obtain ⟨r, h1, h2, h3⟩ := hroots _ hreg
    rcases member_or F hn hX (hmem v) hreg ⟨r, h1, h2, h3⟩ hY with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hv, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hv, h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hv, h⟩)
  have hcard : B ≤ S.card + T.card + V.card := by
    have := (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_ibox] at this
    rw [hB]; exact_mod_cast this
  have hT := hmid T (filter_subset _ _) fun v hv => by
    obtain ⟨q, d, hq, hqN, hqt, h1, h2, h3⟩ := (mem_filter.1 hv).2
    exact ⟨q, d, hq, not_lt.1 fun h => hqN (hK q hq h), hqt, fun j _ => coprime_stp hq hqN j, h1, h2, h3⟩
  have hV := htail (V.image g) fun x hx => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx; exact (mem_filter.1 hv).2
  rw [card_image_of_injOn (hinj V (filter_subset _ _))] at hV
  refine ⟨S.image g, ?_, fun x hx => ?_⟩
  · rw [card_image_of_injOn (hinj S (filter_subset _ _))]; linarith
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    exact ⟨hmem v, (mem_filter.1 hv).2⟩

/-- A nonnegative exponent in the field count. -/
theorem fieldCount' (hn : Deg n) (h : FieldCount n) :
    ∃ a K : ℝ, 0 ≤ a ∧ 0 ≤ K ∧ bexp n * a < pairs n ∧
      ∀ Y : ℝ, 1 ≤ Y → ∀ S : Finset (IntermediateField ℚ ℂ),
      (∀ L ∈ S, finrank ℚ L = n ∧ ∃ _ : NumberField L, IsTotallyReal L ∧ (discr L : ℝ) ≤ Y) →
      S.card ≤ K * Y ^ a := by
  obtain ⟨a, K, ha, hK⟩ := h
  obtain ⟨e, hp, hr⟩ := nums hn
  have hb := one_le_bexp hn
  have hP : (0 : ℝ) < pairs n := by
    rw [hp]; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  refine ⟨max a 0, max K 0, le_max_right _ _, le_max_right _ _, ?_, fun Y hY S hS => ?_⟩
  · rcases le_total a 0 with h | h
    · rw [max_eq_right h, mul_zero]; exact hP
    · rw [max_eq_left h, mul_comm]; exact ha
  · have hY0 : 0 ≤ Y ^ a := Real.rpow_nonneg (by linarith) _
    exact (hK Y hY S hS).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hY (le_max_left _ _)) hY0 (le_max_right _ _))

theorem sieve_main (hn : Deg n) (hF : FieldCount n) : Sieve n := by
  have h5 := hn.2
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast h5
  obtain ⟨η₀, hη₀, hroots⟩ := exists_roots hn.1 h5 (τ := 1 / 4) (by norm_num) le_rfl
  obtain ⟨A, q₀, hA, hmid⟩ := exists_mid_le n (by omega)
  obtain ⟨a, Kf, ha0, hKf, ha, hcount⟩ := fieldCount' hn hF
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = q₀ + ⌈8 * A⌉₊ + 2 := ⟨_, rfl⟩
  have hKA : A * (1 / ((K : ℝ) - 1)) ≤ 1 / 8 := by
    have : (q₀ : ℝ) + 8 * A + 2 ≤ K := by
      rw [hKdef]; push_cast; linarith [Nat.le_ceil (8 * A)]
    have : (0 : ℝ) ≤ q₀ := by positivity
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  refine ⟨η₀, hη₀, fun η hη hηle => ⟨(η / 2) ^ (n - 1) / 2, by positivity, fun R => ?_⟩⟩
  obtain ⟨F, c₀, hK, hc₀⟩ := exists_fam hn R K
  refine ⟨F, ?_⟩
  have hN := F.fits.1
  have hv := vol_pos F
  obtain ⟨cJ, hcJ⟩ : ∃ cJ : ℝ, cJ = η / (2 * stp n F.N 0) := ⟨_, rfl⟩
  have hs : ∀ j, (0 : ℝ) < stp n F.N j := fun j => by exact_mod_cast stp_pos (n := n) hN j
  have hcJ0 : 0 < cJ := by have := hs 0; rw [hcJ]; positivity
  have hcD := one_le_cD hn
  have hb := one_le_bexp hn
  filter_upwards [hroots η hηle, side_spec hn hN hη, eventually_ge_atTop 1,
    ev_le (e := 0) (f := ((n - 1 : ℕ) : ℝ)) 1 (by
      exact_mod_cast (show 0 < n - 1 by omega)) hcJ0,
    ev_le (e := (n : ℝ) - 11 / 10) (f := ((n - 1 : ℕ) : ℝ)) (16 * A)
      (by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith) hcJ0,
    ev_le (f := (pairs n : ℝ)) (4 * (perField n * Kf * cD n ^ a)) ha
      (show 0 < (η / 2) ^ (n - 1) * F.vol by positivity)] with X hr ⟨hside, hbox⟩ hX hXJ hM hU
  have hX0 : 0 < X := by linarith
  rw [Real.rpow_natCast] at hM
  rw [Real.rpow_natCast, Real.rpow_zero, one_mul] at hXJ
  rw [Real.rpow_natCast] at hU
  set B : ℝ := ∏ j ∈ range (n - 1), (side n F.N η X j : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hbox' : (η / 2) ^ (n - 1) * X ^ pairs n * F.vol ≤ B := hbox
  have hJ0 : cJ * X ^ (n - 1) ≤ side n F.N η X 0 := by
    rw [hcJ]; exact (hside 0 (by omega)).1
  have hI : ∀ j < n - 1, (1 : ℝ) ≤ side n F.N η X j := fun j hj => by
    exact_mod_cast (hside j hj).2
  have ht1 : 1 ≤ thr n X := Real.one_le_rpow hX (by linarith)
  have hMle : ((⌊thr n X⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * thr n X := by
    push_cast; linarith [Nat.floor_le (show 0 ≤ thr n X by linarith)]
  have hY1 : 1 ≤ cD n * X ^ bexp n :=
    one_le_mul_of_one_le_of_one_le hcD (Real.one_le_rpow hX (by linarith))
  refine (sieve_at hn F (c₀ := c₀) hK hc₀ hη hX hr (scale_eq hn hX0) hB
    (Tm := B / 4) (U := B / 4) (fun T hT hdef => ?_) (fun T hT => ?_) (by linarith)).imp
    fun S hS => ⟨by linarith [hS.1], hS.2⟩
  · refine (hmid (grid (by omega) F.N c₀ η X)
      (fun v => fPoly F.N (gOf n F.N (fill n F.N c₀ X v (n - 1)))) K (⌊thr n X⌋₊ + 1) (cJ * X ^ (n - 1))
      (by omega) (by omega) hXJ hJ0 hI (fun _ _ _ => rfl)
      (fun v => ⟨fPoly_monic _ (hc₀ _ (fill_dvd c₀ X v _)).1,
        (fPoly_deg _ _).trans (hc₀ _ (fill_dvd c₀ X v _)).2.1,
        (hc₀ _ (fill_dvd c₀ X v _)).2.2.1⟩) T hT fun v hv => ?_).trans ?_
    · obtain ⟨q, d, hq, h1, h2, h3⟩ := hdef v hv
      exact ⟨q, d, hq, h1, Nat.lt_succ_of_le (Nat.le_floor h2), h3⟩
    · change A * B * _ ≤ _
      have : A * (((⌊thr n X⌋₊ + 1 : ℕ) : ℝ) / (cJ * X ^ (n - 1))) ≤ 1 / 8 := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        have : A * ((⌊thr n X⌋₊ + 1 : ℕ) : ℝ) ≤ A * (2 * thr n X) := by gcongr
        unfold thr at this ⊢; linarith
      calc A * B * _ = B * (A * (1 / ((K : ℝ) - 1)) +
            A * (((⌊thr n X⌋₊ + 1 : ℕ) : ℝ) / (cJ * X ^ (n - 1)))) := by ring
        _ ≤ B * (1 / 8 + 1 / 8) := by gcongr
        _ = _ := by ring
  · refine (card_small_le (by omega) hN hX0 (hcount _ hY1) T hT).trans ?_
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hX0.le]
    linarith

end

end CountPart.Sv
