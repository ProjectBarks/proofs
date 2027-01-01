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

public import SparseCorners.Linear
public import SparseCorners.ExponentialSums

/-!
# Control of the averages along `⌊n ^ c⌋`

Differencing on separated scales. Numbered lemmas and propositions refer to `PROOF.md`.
-/

@[expose] public section

section
/-! Transfer of bounds on trigonometric polynomials to correlations of a shifted function. -/

namespace SparseCorners.Control

open Finset Real Complex SparseCorners.Core

noncomputable section

/-- Correlation sequence of `f` along `a`. -/
def corr (S : Sys) (a : G) (f : S.X → ℝ) (h : ℤ) : ℝ := ip S f (sh S (h • a) f)

variable {S : Sys} {a : G} {f : S.X → ℝ}

lemma corr_neg (hf : Bdd f) (h : ℤ) : corr S a f (-h) = corr S a f h := by
  unfold corr; rw [ip_comm, ip_sh_left _ hf hf, neg_smul, neg_neg]

lemma abs_corr_le (hf : Bdd1 f) (h : ℤ) : |corr S a f h| ≤ 1 := by
  have h1 := ip_sq_le_of_bdd1 hf (hf.bdd.sh (h • a))
  rw [nsq_sh _ hf.bdd] at h1
  exact (sq_le_one_iff_abs_le_one _).1 (h1.trans (nsq_le_one hf))

lemma corr_zero : corr S a f 0 = nsq S f := by simp [corr, sh_zero, nsq_eq_ip]

/-- The squared norm of a weighted sum of shifts. -/
lemma nsq_wsum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (m : ι → ℤ) (hf : Bdd f) :
    nsq S (fun x => ∑ i ∈ s, w i * sh S (m i • a) f x) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * corr S a f (m i - m j) := by
  rw [nsq_sum s fun i _ => (hf.sh _).cmul _]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ip_cmul_left, ip_cmul_right, ip_comm, ip_sh_sh a _ _ hf hf, corr, mul_assoc]

lemma density_nonneg (hf : Bdd f) (L : ℕ) (θ : ℝ) :
    0 ≤ ∑ k ∈ range L, ∑ l ∈ range L, corr S a f ((k : ℤ) - l) * (ex (((k : ℤ) - l : ℤ) * θ)).re := by
  have h1 := nsq_nonneg (S := S) (fun x => ∑ i ∈ range L, (ex (i * θ)).re * sh S ((i : ℤ) • a) f x)
  have h2 := nsq_nonneg (S := S) (fun x => ∑ i ∈ range L, (ex (i * θ)).im * sh S ((i : ℤ) • a) f x)
  rw [nsq_wsum _ _ (fun i : ℕ => (i : ℤ)) hf] at h1 h2
  have := add_nonneg h1 h2
  simp only [← sum_add_distrib] at this
  refine this.trans_eq (sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_)
  simp only [ex_re, ex_im]; push_cast
  rw [show 2 * π * ((k - l) * θ) = 2 * π * (k * θ) - 2 * π * (l * θ) by ring, Real.cos_sub]
  ring

/-- Number of pairs in the window with difference `h`. -/
def wcount (L : ℕ) (h : ℤ) : ℝ :=
  ∑ k ∈ range L, ∑ l ∈ range L, if (k : ℤ) - l = h then 1 else 0

lemma wcount_bounds (L : ℕ) (h : ℤ) : (L : ℝ) - |(h : ℝ)| ≤ wcount L h ∧ wcount L h ≤ L := by
  have inner : ∀ k ∈ range L, (∑ l ∈ range L, if (k : ℤ) - l = h then (1 : ℝ) else 0) =
      if 0 ≤ (k : ℤ) - h ∧ (k : ℤ) - h < L then 1 else 0 := by
    intro k _
    split_ifs with hk
    · rw [sum_eq_single_of_mem ((k : ℤ) - h).toNat (mem_range.2 (by omega))]
      · rw [ite_eq_left (by omega)]
      · intro l _ hl; rw [ite_eq_right (by omega)]
    · exact sum_eq_zero fun l hl => ite_eq_right (by rw [mem_range] at hl; omega)
  unfold wcount; rw [sum_congr rfl inner]
  have habs : |(h : ℝ)| = (h.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  constructor
  · have : ∑ k ∈ range L, (1 - (if (if 0 ≤ h then k < h.natAbs else L ≤ k + h.natAbs)
        then (1 : ℝ) else 0)) ≤ ∑ k ∈ range L,
        (if 0 ≤ (k : ℤ) - h ∧ (k : ℤ) - h < L then (1 : ℝ) else 0) := by
      refine sum_le_sum fun k hk => ?_
      rw [mem_range] at hk
      split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    rw [sum_sub_distrib, ← sum_filter] at this
    simp only [sum_const, nsmul_eq_mul, mul_one, card_range] at this
    rw [habs]
    refine le_trans ?_ this
    gcongr
    norm_cast
    split_ifs with h0
    · exact (card_le_card (t := range h.natAbs) fun k hk => by simp_all).trans (by simp)
    · refine (card_le_card (t := Ico (L - h.natAbs) L) fun k hk => ?_).trans (by simp; omega)
      simp only [mem_filter, mem_range, mem_Ico] at hk ⊢; omega
  · calc _ ≤ ∑ k ∈ range L, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> simp
      _ = L := by simp

/-- A trigonometric form: a finite list of (coefficient, frequency). -/
def form (F : List (ℝ × ℤ)) (g : ℤ → ℝ) : ℝ := (F.map fun p => p.1 * g p.2).sum

lemma form_append (F F' : List (ℝ × ℤ)) (g : ℤ → ℝ) : form (F ++ F') g = form F g + form F' g := by
  simp [form]

lemma form_flatMap {ι : Type*} (l : List ι) (F : ι → List (ℝ × ℤ)) (g : ℤ → ℝ) :
    form (l.flatMap F) g = (l.map fun i => form (F i) g).sum := by
  induction l with
  | nil => simp [form]
  | cons i l ih => rw [List.flatMap_cons, form_append, ih]; simp

def pairs {ι : Type*} (s : Finset ι) (c : ι → ι → ℝ) (h : ι → ι → ℤ) : List (ℝ × ℤ) :=
  s.toList.flatMap fun i => s.toList.map fun j => (c i j, h i j)

lemma form_pairs {ι : Type*} (s : Finset ι) (c : ι → ι → ℝ) (h : ι → ι → ℤ) (g : ℤ → ℝ) :
    form (pairs s c h) g = ∑ i ∈ s, ∑ j ∈ s, c i j * g (h i j) := by
  rw [pairs, form_flatMap, sum_map_toList]
  refine sum_congr rfl fun i _ => ?_
  rw [form, List.map_map, ← sum_map_toList]; rfl

/-- Real part of the character with integer frequency. -/
def cs (h : ℤ) (θ : ℝ) : ℝ := (ex (h * θ)).re

lemma grid_re {D : ℕ} (hD : 0 < D) {h : ℤ} (hh : |h| < D) :
    ∑ t ∈ range D, cs h (t / D) = if h = 0 then (D : ℝ) else 0 := by
  have := congrArg Complex.re (sum_grid D hD h hh)
  rw [re_sum] at this
  unfold cs; rw [this]; split_ifs <;> simp

lemma grid_mul {D : ℕ} (hD : 0 < D) {h g : ℤ} (h1 : |h - g| < D) (h2 : |h + g| < D) :
    ∑ t ∈ range D, cs h (t / D) * cs g (t / D) =
      ((if h - g = 0 then (D : ℝ) else 0) + if h + g = 0 then (D : ℝ) else 0) / 2 := by
  rw [← grid_re hD h1, ← grid_re hD h2, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun t _ => ?_
  simp only [cs, ex_re]; push_cast
  rw [show 2 * π * ((h - g) * (t / D)) = 2 * π * (h * (t / D)) - 2 * π * (g * (t / D)) by ring,
    show 2 * π * ((h + g) * (t / D)) = 2 * π * (h * (t / D)) + 2 * π * (g * (t / D)) by ring,
    Real.cos_sub, Real.cos_add]
  ring

def dens (S : Sys) (a : G) (f : S.X → ℝ) (L : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range L, ∑ l ∈ range L, corr S a f ((k : ℤ) - l) * cs ((k : ℤ) - l) θ

lemma wcount_neg (L : ℕ) (h : ℤ) : wcount L (-h) = wcount L h := by
  unfold wcount; rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  congr 1; apply propext; omega

lemma window_key (hf : Bdd f) {L D : ℕ} (hD : 0 < D) {h : ℤ} (hh : h.natAbs + L < D) :
    ∑ t ∈ range D, cs h (t / D) * dens S a f L (t / D) = D * (wcount L h * corr S a f h) := by
  have e1 : ∑ t ∈ range D, cs h (t / D) * dens S a f L (t / D) =
      ∑ k ∈ range L, ∑ l ∈ range L, corr S a f ((k : ℤ) - l) *
        ∑ t ∈ range D, cs h (t / D) * cs ((k : ℤ) - l) (t / D) := by
    simp only [dens, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => by ring
  have e2 : (D : ℝ) * (wcount L h * corr S a f h) =
      ∑ k ∈ range L, ∑ l ∈ range L, ((if (k : ℤ) - l = h then (D : ℝ) else 0) +
        if (k : ℤ) - l = -h then (D : ℝ) else 0) / 2 * corr S a f h := by
    have : (D : ℝ) * (wcount L h * corr S a f h) =
        D * ((wcount L h + wcount L (-h)) / 2 * corr S a f h) := by rw [wcount_neg]; ring
    rw [this]; unfold wcount
    rw [← sum_add_distrib, sum_div, sum_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib, sum_div, sum_mul, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [e1, e2]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  rw [mem_range] at hk hl
  rw [grid_mul hD (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)]
  by_cases c1 : (k : ℤ) - l = h
  · rw [c1]; simp only [sub_self, ite_true]
    by_cases c2 : h = -h
    · rw [ite_eq_left (by omega), ite_eq_left c2]; ring
    · rw [ite_eq_right (by omega), ite_eq_right c2]; ring
  · rw [ite_eq_right (by omega), ite_eq_right c1]
    by_cases c2 : (k : ℤ) - l = -h
    · rw [ite_eq_left (by omega), ite_eq_left c2, c2, corr_neg hf]; ring
    · rw [ite_eq_right (by omega), ite_eq_right c2]; ring

lemma window_nonneg (hf : Bdd f) (F : List (ℝ × ℤ))
    (hF : ∀ θ : ℝ, 0 ≤ form F fun h => cs h θ) (L : ℕ) :
    0 ≤ form F fun h => wcount L h * corr S a f h := by
  set B : ℕ := (F.map fun p => p.2.natAbs).sum with hB
  have hFB : ∀ p ∈ F, p.2.natAbs ≤ B := fun p hp =>
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : ℝ × ℤ => p.2.natAbs) hp)
  set D : ℕ := B + L + 1 with hD
  have hD0 : 0 < D := by omega
  have hsum : ∀ F : List (ℝ × ℤ), (∀ p ∈ F, p.2.natAbs ≤ B) →
      ∑ t ∈ range D, form F (fun h => cs h (t / D)) * dens S a f L (t / D) =
        D * form F fun h => wcount L h * corr S a f h := by
    intro F
    induction F with
    | nil => simp [form]
    | cons p F ih =>
      intro hp
      have h1 := window_key (a := a) (L := L) hf hD0 (h := p.2) (by have := hp p (by simp); omega)
      have h2 := ih fun q hq => hp q (by simp [hq])
      simp only [form, List.map_cons, List.sum_cons] at h2 ⊢
      simp only [add_mul, sum_add_distrib, h2, mul_add, mul_assoc, ← mul_sum, h1]
      ring
  have := sum_nonneg fun t (_ : t ∈ range D) =>
    mul_nonneg (hF (t / D)) (show 0 ≤ dens S a f L (t / D) from density_nonneg hf L _)
  rw [hsum F hFB] at this
  exact nonneg_of_mul_nonneg_right this (by exact_mod_cast hD0)

/-- **Positivity transfer.** A nonnegative trigonometric polynomial stays nonnegative when
its characters are replaced by correlations. -/
lemma form_nonneg (hf : Bdd1 f) (F : List (ℝ × ℤ))
    (hF : ∀ θ : ℝ, 0 ≤ form F fun h => cs h θ) : 0 ≤ form F (corr S a f) := by
  set C : ℝ := (F.map fun p => |p.1| * |(p.2 : ℝ)|).sum
  have herr : ∀ (L : ℕ) (F : List (ℝ × ℤ)),
      form F (fun h => wcount L h * corr S a f h) ≤
        L * form F (corr S a f) + (F.map fun p => |p.1| * |(p.2 : ℝ)|).sum := by
    intro L F
    induction F with
    | nil => simp [form]
    | cons p F ih =>
      simp only [form, List.map_cons, List.sum_cons] at ih ⊢
      obtain ⟨w1, w2⟩ := wcount_bounds L p.2
      have h1 : |p.1 * ((wcount L p.2 - L) * corr S a f p.2)| ≤ |p.1| * |(p.2 : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_nonpos (sub_nonpos.2 w2)]
        gcongr
        calc _ ≤ |(p.2 : ℝ)| * 1 :=
              mul_le_mul (by linarith) (abs_corr_le hf _) (abs_nonneg _) (abs_nonneg _)
          _ = _ := mul_one _
      have := le_abs_self (p.1 * ((wcount L p.2 - L) * corr S a f p.2))
      linarith
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨L, hL⟩ := exists_nat_gt (C / -form F (corr S a f))
  rw [div_lt_iff₀ (by linarith)] at hL
  have := (window_nonneg (a := a) hf.bdd F hF L).trans (herr L F)
  linarith

lemma re_normSq_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (m : ι → ℤ) (θ : ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * cs (m i - m j) θ =
      ‖∑ i ∈ s, (w i : ℂ) * ex (m i * θ)‖ ^ 2 := by
  have := congrArg Complex.re (normSq_sum_ex s w fun i => m i * θ)
  rw [ofReal_re] at this
  rw [this]
  simp only [re_sum, re_ofReal_mul, cs]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 3; push_cast; ring

lemma fejer_re (M : ℕ) (θ : ℝ) : fejer M (fun h => cs h θ) = fej M θ := by
  have := re_normSq_sum (range M) (fun _ => 1) (fun i => i) θ
  simp only [one_mul, ofReal_one, Int.cast_natCast] at this
  rw [fejer, this, fej, div_eq_inv_mul]

/-- **Lemma 2.4.** -/
lemma transfer {ι : Type*} (s : Finset ι) (w : ι → ℝ) (m : ι → ℤ) (hf : Bdd1 f) {M : ℕ}
    (hM : 1 ≤ M) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h1 : ∀ θ : ℝ, ‖∑ i ∈ s, (w i : ℂ) * ex (m i * θ)‖ ≤ 1)
    (h2 : ∀ θ : ℝ, 1 ≤ 32 * M * dst θ → ‖∑ i ∈ s, (w i : ℂ) * ex (m i * θ)‖ ≤ ε) :
    nsq S (fun x => ∑ i ∈ s, w i * sh S (m i • a) f x) ≤ ε + 2 * fejer M (corr S a f) := by
  let F := [(ε, (0 : ℤ))] ++ pairs (range M) (fun _ _ => 2 * ((M : ℝ) ^ 2)⁻¹)
      (fun i j => (i : ℤ) - j) ++ pairs s (fun i j => -(w i * w j)) (fun i j => m i - m j)
  have ev : ∀ g : ℤ → ℝ, form F g =
      ε * g 0 + 2 * fejer M g - ∑ i ∈ s, ∑ j ∈ s, w i * w j * g (m i - m j) := by
    intro g
    simp only [F]
    rw [form_append, form_append, form_pairs, form_pairs]
    simp only [form, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fejer,
      neg_mul, sum_neg_distrib, ← mul_sum]
    ring
  have := form_nonneg (a := a) hf F fun θ => by
    rw [ev, fejer_re, re_normSq_sum]
    simp only [cs, Int.cast_zero, zero_mul, ex_zero, one_re, mul_one]
    have hn := norm_nonneg (∑ i ∈ s, (w i : ℂ) * ex (m i * θ))
    have hfj := fej_nonneg M θ
    rcases le_total (32 * M * dst θ) 1 with h | h
    · have := half_le_fej hM h
      nlinarith [h1 θ]
    · nlinarith [h2 θ h]
  rw [ev, corr_zero] at this
  rw [nsq_wsum s w m hf.bdd]
  nlinarith [nsq_le_one hf]

end

end SparseCorners.Control
end


section
/-! One level of the tree estimate (Lemma 4.3) and the van der Corput inequality. -/

namespace SparseCorners.Control

open Finset Real Complex SparseCorners.Core

noncomputable section

variable {S : Sys}

lemma dif_comm (g h : G) (f : S.X → ℝ) : dif S g (dif S h f) = dif S h (dif S g f) := by
  funext x; simp only [dif, act_act, add_comm g]; ring

lemma box_cons (a : G) (M : ℕ) (l : List (G × ℕ)) (f : S.X → ℝ) :
    SparseCorners.Core.box S ((a, M) :: l) f = fejer M fun h => SparseCorners.Core.box S l (dif S (h • a) f) := rfl

lemma fejer_swap (M M' : ℕ) (F : ℤ → ℤ → ℝ) :
    fejer M (fun k => fejer M' (F k)) = fejer M' fun h => fejer M fun k => F k h := by
  have : ∀ k, fejer M' (F k) = ∑ i ∈ range M', ∑ j ∈ range M',
      ((M' : ℝ) ^ 2)⁻¹ * F k ((i : ℤ) - j) := fun k => by simp [fejer, mul_sum]
  simp only [this, fejer_sum, fejer_cmul]
  simp [fejer, mul_sum]

lemma interval_transfer {a : G} {f : S.X → ℝ} (hf : Bdd1 f) {M Λ : ℕ} (hM : 1 ≤ M) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hΛ : 16 * (M : ℝ) ≤ ε * Λ) (E0 : ℤ) :
    nsq S (fun x => ∑ i ∈ range Λ, (Λ : ℝ)⁻¹ * sh S ((E0 + i) • a) f x) ≤
      ε + 2 * fejer M (corr S a f) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hΛ' : (0 : ℝ) < Λ := by
    by_contra h; rw [not_lt] at h; nlinarith
  have e : ∀ θ : ℝ, ‖∑ i ∈ range Λ, (((Λ : ℝ)⁻¹ : ℝ) : ℂ) * ex (((E0 + i : ℤ) : ℝ) * θ)‖ =
      (Λ : ℝ)⁻¹ * ‖∑ i ∈ range Λ, ex (i * θ)‖ := by
    intro θ
    have : ∀ i : ℕ, (((Λ : ℝ)⁻¹ : ℝ) : ℂ) * ex (((E0 + i : ℤ) : ℝ) * θ) =
        (((Λ : ℝ)⁻¹ : ℝ) : ℂ) * ex (E0 * θ) * ex (i * θ) := by
      intro i; rw [mul_assoc, ← ex_add]; congr 2; push_cast; ring
    simp only [this, ← mul_sum, norm_mul, norm_ex, mul_one, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hΛ'.le)]
  refine transfer (range Λ) (fun _ => (Λ : ℝ)⁻¹) (fun i => E0 + i) hf hM hε.le hε1
    (fun θ => ?_) (fun θ hθ => ?_)
  · rw [e, inv_mul_le_iff₀ hΛ', mul_one]
    exact (norm_sum_le _ _).trans (by simp)
  · rw [e, inv_mul_le_iff₀ hΛ']
    have h1 := norm_geom_le θ Λ
    have h2 := norm_nonneg (∑ i ∈ range Λ, ex (i * θ))
    nlinarith [mul_le_mul_of_nonneg_right hθ h2, mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ M)]

/-- **Lemma 4.3**, one level, in linearized form. -/
lemma tree_aux (l : List (G × ℕ)) (hl : ∀ p ∈ l, 1 ≤ p.2) {b : G} {f : S.X → ℝ} (hf : Bdd1 f)
    {M Λ : ℕ} (hM : 1 ≤ M) {ε v : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hv : 0 < v)
    (hΛ : 16 * (M : ℝ) ≤ ε * Λ) (E0 : ℤ) :
    ∑ i ∈ range Λ, (Λ : ℝ)⁻¹ * SparseCorners.Core.box S l (dif S ((E0 + i) • b) f) ≤
      v + v⁻¹ * (ε + 2 * fejer M fun k => SparseCorners.Core.box S l (dif S (k • b) f)) := by
  induction l generalizing f with
  | nil =>
    change ∑ i ∈ range Λ, (Λ : ℝ)⁻¹ * ip S f (sh S ((E0 + i) • b) f) ≤
      v + v⁻¹ * (ε + 2 * fejer M (corr S b f))
    have hg : ∀ i ∈ range Λ, Bdd fun x => (Λ : ℝ)⁻¹ * sh S ((E0 + i) • b) f x :=
      fun _ _ => (hf.bdd.sh _).cmul _
    have := ip_le_young hf.bdd (Bdd.sum _ hg) (u := 2 * v) (by positivity)
    rw [ip_sum_right _ hf.bdd hg] at this
    simp only [ip_cmul_right] at this
    have h1 := interval_transfer (a := b) hf hM hε hε1 hΛ E0
    set q := nsq S (fun x => ∑ i ∈ range Λ, (Λ : ℝ)⁻¹ * sh S ((E0 + i) • b) f x)
    have h0 : 0 ≤ q := nsq_nonneg _
    have h2 : q / (2 * v) / 2 ≤ v⁻¹ * (ε + 2 * fejer M (corr S b f)) := by
      rw [show q / (2 * v) / 2 = v⁻¹ * (q / 4) by field_simp; ring]
      gcongr; linarith
    nlinarith [nsq_le_one hf]
  | cons p l ih =>
    obtain ⟨a, M'⟩ := p
    have hM' : 1 ≤ M' := hl (a, M') (by simp)
    let F : ℤ → ℤ → ℝ := fun k h => SparseCorners.Core.box S l (dif S (k • b) (dif S (h • a) f))
    have eF : ∀ k, SparseCorners.Core.box S ((a, M') :: l) (dif S (k • b) f) = fejer M' (F k) := by
      intro k; rw [box_cons]; simp only [F, dif_comm (k • b)]
    simp only [eF]
    have e1 : ∑ i ∈ range Λ, (Λ : ℝ)⁻¹ * fejer M' (F (E0 + i)) =
        fejer M' fun h => ∑ i ∈ range Λ, (Λ : ℝ)⁻¹ * F (E0 + i) h := by
      rw [fejer_sum]; simp only [fejer_cmul]
    have e2 : v + v⁻¹ * (ε + 2 * fejer M fun k => fejer M' (F k)) =
        fejer M' fun h => v + v⁻¹ * (ε + 2 * fejer M fun k => F k h) := by
      rw [fejer_swap, fejer_add, fejer_const hM', fejer_cmul, fejer_add, fejer_const hM',
        fejer_cmul]
    rw [e1, e2]
    exact fejer_mono _ fun h => ih (fun q hq => hl q (by simp [hq])) (hf.dif _)

end

end SparseCorners.Control
end


section
/-! The van der Corput inequality with spaced shifts. -/

namespace SparseCorners.Control

open Finset SparseCorners.Core

noncomputable section

variable {S : Sys}

/-- Shifting the summation window over a sequence supported in `[W, W + len)`. -/
lemma sum_window {W len s : ℕ} (hs : s ≤ W) (g : ℕ → ℝ)
    (hg : ∀ m, (m < W ∨ W + len ≤ m) → g m = 0) :
    ∑ m ∈ range (len + W), g (m + s) = ∑ n ∈ range len, g (W + n) := by
  have h1 : ∑ m ∈ range (len + W), g (m + s) = ∑ m ∈ range (len + 2 * W), g m := by
    have := sum_range_add g s (len + W + (W - s))
    rw [show s + (len + W + (W - s)) = len + 2 * W by omega] at this
    rw [this, sum_range_add (fun m => g (s + m)) (len + W) (W - s),
      sum_eq_zero (s := range s) fun m hm => hg m (Or.inl (by rw [mem_range] at hm; omega)),
      sum_eq_zero (s := range (W - s)) fun m _ => hg _ (Or.inr (by omega))]
    simp [add_comm]
  rw [h1, show len + 2 * W = W + (len + W) by ring, sum_range_add, sum_range_add,
    sum_eq_zero (s := range W) fun m hm => hg m (Or.inl (mem_range.1 hm)),
    sum_eq_zero (s := range W) (f := fun m => g (W + (len + m))) fun m _ => hg _ (Or.inr (by omega))]
  simp

lemma ip_zero_left (g : S.X → ℝ) : ip S (fun _ => 0) g = 0 := by simp [ip]
lemma ip_zero_right (g : S.X → ℝ) : ip S g (fun _ => 0) = 0 := by simp [ip]

/-- **Van der Corput inequality.** `z` is supported in `range len`. -/
lemma vdc (z : ℕ → S.X → ℝ) (hz : ∀ n, Bdd1 (z n)) {len R σ : ℕ} (hR : 1 ≤ R)
    (hsupp : ∀ n, len ≤ n → z n = fun _ => 0) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ r, 1 ≤ r → r < R → ∑ n ∈ range len, ip S (z n) (z (n + r * σ)) ≤ β) :
    nsq S (fun x => ∑ n ∈ range len, z n x) ≤ ((len + R * σ : ℕ) : ℝ) * (len / R + β) := by
  set W := R * σ with hW
  let zp : ℕ → S.X → ℝ := fun m => if W ≤ m then z (m - W) else fun _ => 0
  have hzp : ∀ m, Bdd (zp m) := fun m => by
    simp only [zp]; split_ifs
    · exact (hz _).bdd
    · exact Bdd.const 0
  have hzp0 : ∀ m, (m < W ∨ W + len ≤ m) → zp m = fun _ => 0 := by
    intro m hm; simp only [zp]; split_ifs
    · exact hsupp _ (by omega)
    · rfl
  have hzpW : ∀ n, zp (W + n) = z n := fun n => by simp [zp]
  have hrW : ∀ r ∈ range R, r * σ ≤ W := fun r hr =>
    Nat.mul_le_mul_right _ (mem_range.1 hr).le
  let y : ℕ → S.X → ℝ := fun m x => ∑ r ∈ range R, zp (m + r * σ) x
  have hy : ∀ m ∈ range (len + W), Bdd (y m) := fun m _ => Bdd.sum _ fun _ _ => hzp _
  have hsum : (fun x => ∑ m ∈ range (len + W), y m x) =
      fun x => (R : ℝ) * ∑ n ∈ range len, z n x := by
    funext x; simp only [y]; rw [sum_comm]
    rw [sum_congr rfl fun r hr => sum_window (len := len) (hrW r hr) (fun m => zp m x)
      fun m hm => by simp [hzp0 m hm]]
    simp [hzpW]
  have hcs := nsq_sum_le _ hy
  rw [hsum, nsq_cmul, card_range] at hcs
  -- pair correlations
  have hpair : ∀ r s, r ≤ s → s < R → ∑ m ∈ range (len + W), ip S (zp (m + r * σ)) (zp (m + s * σ)) =
      ∑ n ∈ range len, ip S (z n) (z (n + (s - r) * σ)) := by
    intro r s hrs hs
    have e : ∀ m, m + s * σ = m + r * σ + (s - r) * σ := fun m => by
      rw [add_assoc, ← add_mul, Nat.add_sub_cancel' hrs]
    simp only [e]
    rw [sum_window (len := len) (hrW r (mem_range.2 (by omega)))
      (fun m => ip S (zp m) (zp (m + (s - r) * σ))) fun m hm => by simp [hzp0 m hm, ip_zero_left]]
    simp only [add_assoc, hzpW]
  have hdiag : ∑ n ∈ range len, ip S (z n) (z n) ≤ len := by
    calc _ ≤ ∑ n ∈ range len, (1 : ℝ) := sum_le_sum fun n _ => by
          rw [← nsq_eq_ip]; exact nsq_le_one (hz n)
      _ = len := by simp
  have hbound : ∀ r ∈ range R, ∀ s ∈ range R,
      ∑ m ∈ range (len + W), ip S (zp (m + r * σ)) (zp (m + s * σ)) ≤
        if r = s then (len : ℝ) else β := by
    intro r hr s hs
    rw [mem_range] at hr hs
    rcases lt_trichotomy r s with h | rfl | h
    · rw [ite_eq_right h.ne, hpair r s h.le hs]; exact hβ _ (by omega) (by omega)
    · rw [ite_eq_left rfl, hpair r r le_rfl hs]; simpa using hdiag
    · rw [ite_eq_right h.ne']
      simp only [ip_comm (zp (_ + r * σ))]
      rw [hpair s r h.le hr]; exact hβ _ (by omega) (by omega)
  have htot : ∑ m ∈ range (len + W), nsq S (y m) ≤ R * len + R * (R - 1) * β := by
    have : ∀ m, nsq S (y m) = ∑ r ∈ range R, ∑ s ∈ range R,
        ip S (zp (m + r * σ)) (zp (m + s * σ)) := fun m => nsq_sum _ fun _ _ => hzp _
    simp only [this]; rw [sum_comm]
    calc _ ≤ ∑ r ∈ range R, ∑ s ∈ range R, if r = s then (len : ℝ) else β := by
          refine sum_le_sum fun r hr => ?_
          rw [sum_comm]; exact sum_le_sum (hbound r hr)
      _ = ∑ r ∈ range R, ((len : ℝ) + (R - 1) * β) := by
          refine sum_congr rfl fun r hr => ?_
          have : ∀ s, (if r = s then (len : ℝ) else β) = β + if r = s then len - β else 0 := by
            intro s; split_ifs <;> ring
          simp only [this, sum_add_distrib, sum_ite_eq, hr]; simp; ring
      _ = _ := by simp; ring
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  push_cast at hcs
  have : (R : ℝ) ^ 2 * nsq S (fun x => ∑ n ∈ range len, z n x) ≤
      R ^ 2 * ((len + W) * (len / R + β)) := by
    refine hcs.trans ?_
    have h3 : (R : ℝ) * len + R * (R - 1) * β ≤ R ^ 2 * (len / R + β) := by
      rw [show (R : ℝ) ^ 2 * (len / R + β) = R * len + R * R * β by field_simp]
      nlinarith
    calc _ ≤ ((len : ℝ) + W) * (R ^ 2 * (len / R + β)) :=
          mul_le_mul_of_nonneg_left (htot.trans h3) (by positivity)
      _ = _ := by ring
  push_cast
  exact le_of_mul_le_mul_left (a := (R : ℝ) ^ 2) this (pow_pos (lt_of_lt_of_le one_pos hR') 2)

end

end SparseCorners.Control
end


section
/-! Nodes of the differencing tree and the estimate at the leaves. -/

namespace SparseCorners.Control

open Finset Real Complex Filter SparseCorners.Core

noncomputable section

/-- The sequence `n ^ c`. -/
def pw (c : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ c

/-- Real lag. -/
def rl (c : ℝ) (o n : ℕ) : ℝ := pw c (n + o) - pw c n

/-- Integer lags at `n`, masked outside `os`. -/
def lg (c : ℝ) (os : Finset ℕ) (n : ℕ) : ℕ → ℤ := lagv os (fun o => rl c o n) (pw c n)

lemma lg_apply (c : ℝ) (os : Finset ℕ) (n o : ℕ) :
    lg c os n o = if o ∈ os then fl c (n + o) - fl c n else 0 := by
  simp [lg, lagv, rl, fl, pw]

/-- A node: an interval `[lo, lo+len)`, a normalizer `P` and a selection rule. -/
structure Node where
  lo : ℕ
  len : ℕ
  P : ℝ
  os : Finset ℕ
  χ : (ℕ → ℤ) → Bool

/-- Whether index `n` is selected. -/
def Node.sel (c : ℝ) (nd : Node) (n : ℕ) : Bool := nd.χ (lg c nd.os n)

/-- Admissible nodes in the block starting at `N`. -/
structure Valid (c : ℝ) (q : ℕ) (μ V : ℝ) (N : ℕ) (nd : Node) : Prop where
  lo_ge : N ≤ nd.lo
  hi_le : nd.lo + nd.len ≤ 2 * N
  len_le : (nd.len : ℝ) ≤ nd.P
  card_le : nd.os.card ≤ q
  scale : μ ≤ lam c N * nd.P
  var_le : ∀ o ∈ nd.os, (o : ℝ) * (lam c N * nd.P) ≤ V

/-- The `i`-th term of a node. -/
def nz (c : ℝ) (S : Sys) (rest : List (G × (S.X → ℝ))) (t : G) (f : S.X → ℝ) (nd : Node)
    (i : ℕ) : S.X → ℝ :=
  if i < nd.len ∧ nd.sel c (nd.lo + i) then term S rest t f (fl c (nd.lo + i)) else fun _ => 0

/-- The sum over a node. -/
def nsum (c : ℝ) (S : Sys) (rest : List (G × (S.X → ℝ))) (t : G) (f : S.X → ℝ) (nd : Node) :
    S.X → ℝ := fun x => ∑ i ∈ range nd.len, nz c S rest t f nd i x

/-- The box quantity attached to a node. -/
def nbox (S : Sys) (rest : List (G × (S.X → ℝ))) (t : G) (Ms : List ℕ) (f : S.X → ℝ) : ℝ :=
  SparseCorners.Core.box S ((dirs (rest.map Prod.fst) t).zip Ms) f

lemma dirs_length (ss : List G) (t : G) : (dirs ss t).length = ss.length + 1 := by
  cases ss <;> simp [dirs]

lemma dirs_ne (ss : List G) (t : G) : dirs ss t ≠ [] := by cases ss <;> simp [dirs]

lemma nbox_nonneg {S : Sys} {rest : List (G × (S.X → ℝ))} {t : G} {Ms : List ℕ} {f : S.X → ℝ}
    (hM : Ms ≠ []) (hf : Bdd f) : 0 ≤ nbox S rest t Ms f := by
  unfold nbox
  apply box_nonneg _ hf
  intro h
  rw [List.zip_eq_nil_iff] at h
  exact h.elim (dirs_ne _ _) hM

lemma bdd1_nz {c : ℝ} {S : Sys} {rest : List (G × (S.X → ℝ))} (t : G) {f : S.X → ℝ}
    (hr : ∀ p ∈ rest, Bdd1 p.2) (hf : Bdd1 f) (nd : Node) (i : ℕ) :
    Bdd1 (nz c S rest t f nd i) := by
  unfold nz; split_ifs
  · exact bdd1_term t hr hf _
  · exact Bdd1.zero

/-- Control of all admissible nodes of depth `d`. -/
def NodeCtl (c : ℝ) (d : ℕ) (η B : ℝ) : Prop :=
  ∀ Ms : List ℕ, Ms.length = d + 1 → (∀ M ∈ Ms, 1 ≤ M) →
  ∀ (q : ℕ) (μ V : ℝ), 0 < μ → 0 ≤ V →
  ∀ᶠ N in atTop, ∀ (S : Sys) (rest : List (G × (S.X → ℝ))) (t : G) (f : S.X → ℝ) (nd : Node),
    rest.length = d → (∀ p ∈ rest, Bdd1 p.2) → Bdd1 f → Valid c q μ V N nd →
    nsq S (nsum c S rest t f nd) ≤
      nd.P ^ 2 * (η + B * nbox S rest t Ms f)

lemma Valid.P_pos {c μ V : ℝ} {q N : ℕ} {nd : Node} (hc : 1 < c) (hN : 1 ≤ N) (hμ : 0 < μ)
    (h : Valid c q μ V N nd) : 0 < nd.P := by
  have := hμ.trans_le h.scale
  exact pos_of_mul_pos_right this (lam_pos hc hN).le

lemma Valid.off_le {c μ V : ℝ} {q N : ℕ} {nd : Node}
    (h : Valid c q μ V N nd) {o : ℕ} (ho : o ∈ nd.os) : (o : ℝ) * μ ≤ V :=
  (mul_le_mul_of_nonneg_left h.scale (Nat.cast_nonneg _)).trans (h.var_le o ho)

/-- Growth of a real lag inside the block. -/
lemma rl_growth {c : ℝ} (hc : 1 < c) (hc2 : c < 2) {N n m o : ℕ} (hN : 2 ≤ N) (hn : N ≤ n)
    (hm : n + m + o ≤ 3 * N) :
    o * lam c N * m ≤ rl c o (n + m) - rl c o n ∧
      rl c o (n + m) - rl c o n ≤ o * (4 * lam c N) * m :=
  lag_growth o n m ((curvOn_rpow hc hc2 hN).mono hn hm)

lemma ex_int_mul_sub (m k : ℤ) (θ : ℝ) : ex (m * (θ - k)) = ex (m * θ) := by
  rw [show (m : ℝ) * (θ - k) = m * θ + ((-(m * k) : ℤ) : ℝ) by push_cast; ring, ex_add_int]

lemma lam_tendsto {c : ℝ} (hc2 : c < 2) : Tendsto (lam c) atTop (nhds 0) := by
  have := ((tendsto_rpow_neg_atTop (y := 2 - c) (by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul (c * (c - 1) / 4)
  rw [mul_zero] at this
  refine this.congr fun N => ?_
  simp only [lam, Function.comp, neg_sub]; ring

/-- The exponential sum error is eventually small relative to the normalizer. -/
lemma err_small {c η0 C μ ε : ℝ} (hc : 1 < c) (hc2 : c < 2) (K : ℕ) (hη0 : 0 < η0)
    (hC : 0 ≤ C) (hμ : 0 < μ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (len : ℕ) (P : ℝ), (len : ℝ) ≤ P → μ ≤ lam c N * P →
      C * sbound (lam c N) η0 K len ≤ ε * P := by
  -- ratio bound `C * 20 * (4 K + 2/μ) * (√l / √η0 + l)`
  let r : ℝ → ℝ := fun l => C * (20 * ((4 * K + 2 / μ) * (√l / √η0 + l)))
  have hr : Tendsto (fun N => r (lam c N)) atTop (nhds (r 0)) := by
    have : Continuous r := by simp only [r]; fun_prop
    exact (this.tendsto 0).comp (lam_tendsto hc2)
  have hr0 : r 0 < ε := by simpa [r] using hε
  filter_upwards [hr.eventually (ge_mem_nhds hr0), eventually_ge_atTop 1] with N hN hN1
  intro len P hlen hP
  set l := lam c N
  have hl : 0 < l := lam_pos hc hN1
  have hP0 : 0 < P := pos_of_mul_pos_right (hμ.trans_le hP) hl.le
  have hs : 0 < √l := sqrt_pos.2 hl
  have hs0 : 0 < √η0 := sqrt_pos.2 hη0
  have e : l * (1 / √(η0 * l) + 1) = √l / √η0 + l := by
    rw [sqrt_mul hη0.le]
    have : l * (1 / (√η0 * √l)) = √l / √η0 := by
      rw [mul_one_div, div_eq_div_iff (by positivity) hs0.ne']
      linear_combination (-√η0) * mul_self_sqrt hl.le
    rw [mul_add, this, mul_one]
  have h2 : 4 * K * l * len + 2 ≤ (4 * K + 2 / μ) * (l * P) := by
    have : 2 ≤ 2 / μ * (l * P) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
    have : 4 * K * l * len ≤ 4 * K * l * P := by gcongr
    nlinarith
  calc C * sbound l η0 K len ≤ C * (20 * ((4 * K + 2 / μ) * (l * P)) * (1 / √(η0 * l) + 1)) := by
        unfold sbound; gcongr
    _ = r l * P := by simp only [r]; rw [← e]; ring
    _ ≤ ε * P := by gcongr

lemma eventually_off {μ V : ℝ} (hμ : 0 < μ) : ∀ᶠ N : ℕ in atTop, ∀ o : ℕ, (o : ℝ) * μ ≤ V → o ≤ N := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (V / μ)] with N hN o ho
  exact_mod_cast ((le_div_iff₀ hμ).2 ho).trans hN

/-- The leaf estimate. -/
lemma leaf_ctl {c η : ℝ} (hc : 1 < c) (hc2 : c < 2) (hη : 0 < η) : NodeCtl c 0 η 2 := by
  intro Ms hMs hM1 q μ V hμ hV
  obtain ⟨M, rfl⟩ := List.length_eq_one_iff.1 hMs
  have hM : 1 ≤ M := hM1 M (by simp)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set ε := min η 1 with hεdef
  have hε : 0 < ε := lt_min hη one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨K, C, hC, hsel⟩ := selected_sum q (V := 4 * V) (ε := ε / 2) (by positivity) (by positivity)
  set η0 : ℝ := 1 / (32 * M) with hη0def
  have hη0 : 0 < η0 := by positivity
  have hη01 : η0 ≤ 1 := by rw [hη0def, div_le_one (by positivity)]; linarith
  filter_upwards [err_small hc hc2 K hη0 hC hμ (half_pos hε), eventually_off (V := V) hμ,
    eventually_ge_atTop 2] with N herr hoff hN
  intro S rest t f nd hrest _ hf hv
  obtain rfl := List.length_eq_zero_iff.1 hrest
  have hl := lam_pos hc (by omega : 1 ≤ N)
  have hP := hv.P_pos hc (by omega) hμ
  set w : ℕ → ℝ := fun i => if nd.sel c (nd.lo + i) then nd.P⁻¹ else 0 with hw
  have hsum : nsum c S [] t f nd = fun x => nd.P *
      ∑ i ∈ range nd.len, w i * sh S (fl c (nd.lo + i) • t) f x := by
    funext x; rw [nsum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [nz, hw, mem_range.1 hi, true_and]
    split_ifs
    · simp only [term, sh, List.map_nil, List.prod_nil]; field_simp
    · simp
  have hW : ∀ θ : ℝ, ∑ i ∈ range nd.len, (w i : ℂ) * ex (fl c (nd.lo + i) * θ) =
      ((nd.P⁻¹ : ℝ) : ℂ) * ∑ i ∈ range nd.len,
        if nd.χ (lagv nd.os (fun o => rl c o (nd.lo + i)) (pw c (nd.lo + i))) then
          ex (⌊pw c (nd.lo + i)⌋ * θ) else 0 := by
    intro θ; rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change (((if nd.χ (lagv nd.os (fun o => rl c o (nd.lo + i)) (pw c (nd.lo + i))) then
      nd.P⁻¹ else 0 : ℝ)) : ℂ) * ex (⌊pw c (nd.lo + i)⌋ * θ) = _
    split_ifs <;> simp
  have hnorm : ∀ θ : ℝ, ‖∑ i ∈ range nd.len, (w i : ℂ) * ex (fl c (nd.lo + i) * θ)‖ =
      ‖∑ i ∈ range nd.len,
        if nd.χ (lagv nd.os (fun o => rl c o (nd.lo + i)) (pw c (nd.lo + i))) then
          ex (⌊pw c (nd.lo + i)⌋ * θ) else 0‖ / nd.P := by
    intro θ
    rw [hW, norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hP.le), inv_mul_eq_div]
  have htr := transfer (a := t) (range nd.len) w (fun i => fl c (nd.lo + i)) hf hM hε.le hε1
    (fun θ => by
      rw [hnorm, div_le_one hP]
      refine (norm_sum_le _ _).trans (le_trans ?_ hv.len_le)
      calc _ ≤ ∑ i ∈ range nd.len, (1 : ℝ) := sum_le_sum fun i _ => by split_ifs <;> simp
        _ = _ := by simp)
    (fun θ hθ => by
      rw [hnorm, div_le_iff₀ hP]
      have hθ1 : η0 ≤ |θ - round θ| := by
        rw [hη0def, div_le_iff₀ (by positivity)]; unfold dst at hθ; linarith
      simp only [← ex_int_mul_sub _ (round θ) θ]
      have hcurv : CurvOn (pw c) nd.lo (nd.lo + nd.len) (lam c N) :=
        (curvOn_rpow hc hc2 hN).mono hv.lo_ge (by have := hv.hi_le; omega)
      refine (hsel nd.len (fun i => pw c (nd.lo + i)) nd.os (fun o i => rl c o (nd.lo + i)) nd.χ
        (θ - round θ) _ hv.card_le (abs_sub_round θ) (sbound_nonneg hl.le K nd.len) ?_
        (sumBound_curve hl hη0 hη01 hθ1 (abs_sub_round θ) hcurv)).trans ?_
      · intro o ho m n hmn hn
        have ho' := hoff o (hv.off_le ho)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
        have := rl_growth (o := o) (m := j) hc hc2 hN (n := nd.lo + m)
          (by have := hv.lo_ge; omega) (by have := hv.hi_le; omega)
        simp only [← add_assoc]
        have hj : (j : ℝ) ≤ nd.P := le_trans (by exact_mod_cast (by omega : j ≤ nd.len)) hv.len_le
        have h0 : (0 : ℝ) ≤ o * lam c N * j := by positivity
        have h4 : o * (4 * lam c N) * j ≤ o * (4 * lam c N) * nd.P := by gcongr
        constructor <;> linarith [hv.var_le o ho]
      · have := herr nd.len nd.P hv.len_le hv.scale
        nlinarith [hv.len_le])
  rw [hsum, nsq_cmul]
  refine mul_le_mul_of_nonneg_left (htr.trans ?_) (sq_nonneg _)
  have : nbox S [] t [M] f = fejer M (corr S t f) := rfl
  rw [this]
  have : ε ≤ η := min_le_left _ _
  linarith

end

end SparseCorners.Control
end


section
/-! Children of a node: the indices where the lag at shift `k` equals `E`. -/

namespace SparseCorners.Control

open Finset Real Complex Filter SparseCorners.Core

set_option linter.unusedVariables false

noncomputable section

/-- The integer lag. -/
def lag (c : ℝ) (k n : ℕ) : ℤ := fl c (n + k) - fl c n

lemma lag_near (c : ℝ) (k n : ℕ) :
    (lag c k n : ℝ) - 1 < rl c k n ∧ rl c k n < lag c k n + 1 := by
  have h1 := Int.floor_le (pw c (n + k))
  have h2 := Int.lt_floor_add_one (pw c (n + k))
  have h3 := Int.floor_le (pw c n)
  have h4 := Int.lt_floor_add_one (pw c n)
  change ((⌊pw c (n + k)⌋ - ⌊pw c n⌋ : ℤ) : ℝ) - 1 < _ ∧ _ < ((⌊pw c (n + k)⌋ - ⌊pw c n⌋ : ℤ) : ℝ) + 1
  unfold rl; push_cast
  constructor <;> linarith

/-- Offsets of a child. -/
def cos' (os : Finset ℕ) (k : ℕ) : Finset ℕ := insert k (os ∪ os.image (· + k))

lemma card_cos' (os : Finset ℕ) (k : ℕ) : (cos' os k).card ≤ 2 * os.card + 1 := by
  unfold cos'
  have h1 := card_insert_le k (os ∪ os.image (· + k))
  have h2 := card_union_le os (os.image (· + k))
  have h3 : (os.image (· + k)).card ≤ os.card := card_image_le
  omega

lemma mem_cos' {os : Finset ℕ} {k o : ℕ} (h : o ∈ cos' os k) :
    o = k ∨ ∃ o' ∈ os, o ≤ o' + k := by
  simp only [cos', mem_insert, mem_union, mem_image] at h
  rcases h with h | h | ⟨o', h, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨o, h, by omega⟩
  · exact Or.inr ⟨o', h, le_rfl⟩

/-- Selection rule of a child. -/
def csel (os : Finset ℕ) (χ : (ℕ → ℤ) → Bool) (k : ℕ) (E : ℤ) (v : ℕ → ℤ) : Bool :=
  χ (fun o => if o ∈ os then v o else 0) &&
    χ (fun o => if o ∈ os then v (o + k) - v k else 0) && decide (v k = E)

lemma csel_iff (c : ℝ) (nd : Node) (k : ℕ) (E : ℤ) (n : ℕ) :
    csel nd.os nd.χ k E (lg c (cos' nd.os k) n) = true ↔
      nd.sel c n = true ∧ nd.sel c (n + k) = true ∧ lag c k n = E := by
  have hk : lg c (cos' nd.os k) n k = lag c k n := by
    rw [lg_apply, ite_eq_left (show k ∈ cos' nd.os k from mem_insert_self _ _)]; rfl
  have e1 : (fun o => if o ∈ nd.os then lg c (cos' nd.os k) n o else 0) = lg c nd.os n := by
    funext o
    by_cases ho : o ∈ nd.os
    · simp [lg_apply, ho, cos']
    · simp [lg_apply, ho]
  have e2 : (fun o => if o ∈ nd.os then lg c (cos' nd.os k) n (o + k) -
      lg c (cos' nd.os k) n k else 0) = lg c nd.os (n + k) := by
    funext o
    by_cases ho : o ∈ nd.os
    · rw [hk]
      have : o + k ∈ cos' nd.os k := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ ho))
      rw [ite_eq_left ho, lg_apply, lg_apply, ite_eq_left this, ite_eq_left ho, lag,
        show n + (o + k) = n + k + o by omega]
      ring
    · simp [lg_apply, ho]
  unfold csel
  rw [e1, e2, hk]
  simp [Node.sel, and_assoc]

/-- A subinterval of `range L` where a monotone sequence lies in `(a, b)`. -/
lemma exists_window (d : ℕ → ℝ) (L : ℕ) (a b : ℝ)
    (hd : ∀ i j, i ≤ j → j < L → d i ≤ d j) :
    ∃ s m, s + m ≤ L ∧ ∀ i < L, (s ≤ i ∧ i < s + m) ↔ (a < d i ∧ d i < b) := by
  classical
  let J := (range L).filter fun i => a < d i ∧ d i < b
  have hJ : Convex' L J := by
    refine ⟨filter_subset _ _, fun i hi j hj k hik hkj => ?_⟩
    simp only [J, mem_filter, mem_range] at hi hj ⊢
    exact ⟨by omega, hi.2.1.trans_le (hd i k hik (by omega)),
      (hd k j hkj hj.1).trans_lt hj.2.2⟩
  obtain ⟨s, m, hsm, he⟩ := hJ.eq_Ico
  refine ⟨s, m, hsm, fun i hi => ?_⟩
  have := congrArg (i ∈ ·) he
  simpa [J, hi] using this.symm

/-- Growth of the lag at shift `k` on the indices of a node. -/
structure Grows (c l : ℝ) (k : ℕ) (nd : Node) : Prop where
  grow : ∀ i j, i ≤ j → j + k < nd.len →
    k * l * (j - i : ℕ) ≤ rl c k (nd.lo + j) - rl c k (nd.lo + i) ∧
      rl c k (nd.lo + j) - rl c k (nd.lo + i) ≤ k * (4 * l) * (j - i : ℕ)

lemma grows_of_valid {c μ V : ℝ} {q N k : ℕ} {nd : Node} (hc : 1 < c) (hc2 : c < 2)
    (hN : 2 ≤ N) (hv : Valid c q μ V N nd) : Grows c (lam c N) k nd := by
  refine ⟨fun i j hij hj => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  have := rl_growth (o := k) (m := m) hc hc2 hN (n := nd.lo + i)
    (by have := hv.lo_ge; omega) (by have := hv.hi_le; omega)
  simpa [add_assoc] using this

/-- The child of `nd` for shift `k` and lag `E`. -/
lemma exists_child {c l : ℝ} {k : ℕ} {nd : Node} (hg : Grows c l k nd) (hkl : 0 < k * l)
    (hkl1 : k * l ≤ 1) (E : ℤ) :
    ∃ ch : Node, nd.lo ≤ ch.lo ∧ ch.lo + ch.len ≤ nd.lo + nd.len ∧
      (ch.len : ℝ) ≤ 4 / (k * l) ∧ ch.P = 4 / (k * l) ∧ ch.os = cos' nd.os k ∧
      ∀ {X : Type} (F : ℕ → X → ℝ) (x : X),
        ∑ i ∈ range ch.len, (if ch.sel c (ch.lo + i) then F (ch.lo + i) x else 0) =
        ∑ i ∈ range nd.len, if i + k < nd.len ∧ nd.sel c (nd.lo + i) = true ∧
          nd.sel c (nd.lo + i + k) = true ∧ lag c k (nd.lo + i) = E then F (nd.lo + i) x else 0 := by
  obtain ⟨s, m, hsm, hw⟩ := exists_window (fun i => rl c k (nd.lo + i)) (nd.len - k)
    (E - 1) (E + 1) fun i j hij hj => by
      have := (hg.grow i j hij (by omega)).1
      have : (0 : ℝ) ≤ k * l * (j - i : ℕ) := by positivity
      linarith
  refine ⟨⟨nd.lo + s, m, 4 / (k * l), cos' nd.os k, csel nd.os nd.χ k E⟩,
    by simp, by simp; omega, ?_, rfl, rfl, ?_⟩
  · simp only
    rw [le_div_iff₀ hkl]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have h1 := (hw s (by omega)).1 ⟨le_rfl, by omega⟩
    have h2 := (hw (s + m - 1) (by omega)).1 ⟨by omega, by omega⟩
    have h3 := (hg.grow s (s + m - 1) (by omega) (by omega)).1
    have h4 : ((s + m - 1 - s : ℕ) : ℝ) = m - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [h4] at h3
    linarith
  · intro X F x
    simp only
    let G' : ℕ → ℝ := fun i => if i + k < nd.len ∧ nd.sel c (nd.lo + i) = true ∧
          nd.sel c (nd.lo + i + k) = true ∧ lag c k (nd.lo + i) = E then F (nd.lo + i) x else 0
    have out : ∀ i, ¬ (s ≤ i ∧ i < s + m) → G' i = 0 := by
      intro i hi
      simp only [G']
      rw [ite_eq_right]
      rintro ⟨h1, -, -, h4⟩
      have := lag_near c k (nd.lo + i)
      rw [h4] at this
      exact hi ((hw i (by omega)).2 this)
    change _ = ∑ i ∈ range nd.len, G' i
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show s + m ≤ nd.len by omega)
    rw [hr, sum_range_add, sum_range_add,
      sum_eq_zero (s := range s) fun i hi => out i (by rw [mem_range] at hi; omega),
      sum_eq_zero (s := range r) (f := fun i => G' (s + m + i)) fun i _ => out _ (by omega),
      zero_add, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [G', add_assoc nd.lo, show s + i + k < nd.len by omega, true_and]
    simp only [Node.sel, csel_iff, add_assoc]

/-- Decomposition of the correlations at shift `k` over the children. -/
lemma sum_ip_children {c l : ℝ} {k : ℕ} {nd : Node} (hg : Grows c l k nd) (hkl : 0 < k * l)
    (hlen : (nd.len : ℝ) ≤ nd.P) {S : Sys} (s t : G) {g f : S.X → ℝ} {rest : Fac S}
    (hg1 : Bdd1 g) (hr : ∀ p ∈ rest, Bdd1 p.2) (hf : Bdd1 f) (Λ : ℕ)
    (hΛ : 4 * (k * l) * nd.P + 3 ≤ Λ) :
    ∑ i ∈ range nd.len, ip S (nz c S ((s, g) :: rest) t f nd i)
        (nz c S ((s, g) :: rest) t f nd (i + k)) =
      ∑ j ∈ range Λ, ∑ i ∈ range nd.len, if i + k < nd.len ∧ nd.sel c (nd.lo + i) = true ∧
          nd.sel c (nd.lo + i + k) = true ∧ lag c k (nd.lo + i) = ⌊rl c k nd.lo⌋ + j then
        ip S (dif S ((⌊rl c k nd.lo⌋ + j) • s) g)
          (term S (next S s (⌊rl c k nd.lo⌋ + j) rest) (t - s)
            (dif S ((⌊rl c k nd.lo⌋ + j) • t) f) (fl c (nd.lo + i))) else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  by_cases h : i + k < nd.len ∧ nd.sel c (nd.lo + i) = true ∧ nd.sel c (nd.lo + i + k) = true
  · obtain ⟨h1, h2, h3⟩ := h
    simp only [h1, h2, h3, true_and]
    rw [nz, nz, ite_eq_left ⟨hi, h2⟩, ite_eq_left ⟨h1, by rwa [← add_assoc]⟩, ← add_assoc]
    set E := lag c k (nd.lo + i) with hE
    have e : fl c (nd.lo + i + k) = fl c (nd.lo + i) + E := by rw [hE, lag]; ring
    rw [e, ip_term s t hg1.bdd (fun p hp => (hr p hp).bdd) hf.bdd]
    have hgr := hg.grow 0 i (Nat.zero_le _) h1
    simp only [add_zero, Nat.sub_zero] at hgr
    have hnear := lag_near c k (nd.lo + i)
    rw [← hE] at hnear
    have f1 := Int.floor_le (rl c k nd.lo)
    have f2 := Int.lt_floor_add_one (rl c k nd.lo)
    have hi' : (i : ℝ) ≤ nd.P := le_trans (by exact_mod_cast hi.le) hlen
    have h0 : (0 : ℝ) ≤ k * l * i := by positivity
    have h4 : k * (4 * l) * i ≤ 4 * (k * l) * nd.P := by
      rw [show (k : ℝ) * (4 * l) * i = 4 * (k * l) * i by ring]; gcongr
    set E0 := ⌊rl c k nd.lo⌋
    have lo : E0 ≤ E := by
      have : E0 - 1 < E := by exact_mod_cast (show (E0 : ℝ) - 1 < E by linarith)
      omega
    have up : E < E0 + Λ := by
      exact_mod_cast (show (E : ℝ) < E0 + Λ by linarith)
    obtain ⟨j0, hj0⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 lo)
    rw [sum_eq_single j0]
    · rw [ite_eq_left (by omega), show E0 + j0 = E by omega]
    · intro j _ hj; rw [ite_eq_right (by omega)]
    · intro hj; exact absurd (mem_range.2 (by omega)) hj
  · rw [sum_eq_zero fun j _ => ite_eq_right fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩]
    by_cases h1 : i + k < nd.len ∧ nd.sel c (nd.lo + (i + k)) = true
    · rw [show nz c S ((s, g) :: rest) t f nd i = fun _ => 0 from
        ite_eq_right fun h' => h ⟨h1.1, h'.2, by rw [add_assoc]; exact h1.2⟩, ip_zero_left]
    · rw [show nz c S ((s, g) :: rest) t f nd (i + k) = fun _ => 0 from ite_eq_right h1,
        ip_zero_right]

end

end SparseCorners.Control
end


section
/-! Bound on the correlations of a node at one shift. -/

namespace SparseCorners.Control

open Finset Real Complex Filter SparseCorners.Core

set_option linter.unusedVariables false

noncomputable section

/-- `NodeCtl` specialized to fixed parameters and one block. -/
def CtlAt (c : ℝ) (d : ℕ) (η B : ℝ) (Ms : List ℕ) (q : ℕ) (μ V : ℝ) (N : ℕ) : Prop :=
  ∀ (S : Sys) (rest : List (G × (S.X → ℝ))) (t : G) (f : S.X → ℝ) (nd : Node),
    rest.length = d → (∀ p ∈ rest, Bdd1 p.2) → Bdd1 f → Valid c q μ V N nd →
    nsq S (nsum c S rest t f nd) ≤ nd.P ^ 2 * (η + B * nbox S rest t Ms f)

lemma ip_le_scaled {S : Sys} {g h : S.X → ℝ} (hg : Bdd1 g) (hh : Bdd h) {u P A : ℝ}
    (hu : 0 < u) (hP : 0 < P) (hA : nsq S h ≤ P ^ 2 * A) :
    ip S g h ≤ P / 2 * (u + A / u) := by
  refine (ip_le_young hg.bdd hh (mul_pos hu hP)).trans ?_
  have h1 : u * P * nsq S g ≤ u * P := mul_le_of_le_one_right (by positivity) (nsq_le_one hg)
  have h2 : nsq S h / (u * P) ≤ P ^ 2 * A / (u * P) := by gcongr
  have : P / 2 * (u + A / u) = (u * P + P ^ 2 * A / (u * P)) / 2 := by field_simp
  rw [this]; linarith

/-- The correlations at one shift. -/
lemma shift_bound {c η B μ V μ' : ℝ} {d q N M k : ℕ} {Ms : List ℕ}
    (hc : 1 < c) (hc2 : c < 2) (hN : 2 ≤ N) (hctl : CtlAt c d η B Ms (2 * q + 1) μ' (4 * (V + 1)) N)
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hM : 1 ≤ M) (hMs : ∀ M ∈ Ms, 1 ≤ M) (hV : 0 ≤ V)
    {u v ε : ℝ} (hu : 0 < u) (hv : 0 < v) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {S : Sys} (s t : G) {g f : S.X → ℝ} {rest : Fac S} {nd : Node}
    (hd : rest.length = d) (hg : Bdd1 g) (hr : ∀ p ∈ rest, Bdd1 p.2) (hf : Bdd1 f)
    (hval : Valid c q μ V N nd) (hP : 0 < nd.P)
    (hk1 : 1 ≤ k) (hkl1 : k * lam c N ≤ 1) (hμ' : μ' ≤ 4 / k)
    (hQ : 1 ≤ k * (lam c N * nd.P)) (hQM : 16 * (M : ℝ) ≤ ε * (k * (lam c N * nd.P))) :
    ∑ i ∈ range nd.len, ip S (nz c S ((s, g) :: rest) t f nd i)
        (nz c S ((s, g) :: rest) t f nd (i + k)) ≤
      18 * nd.P * (u + η / u + B / u *
        (v + v⁻¹ * (ε + 2 * nbox S ((s, g) :: rest) t (M :: Ms) f))) := by
  set l := lam c N with hldef
  have hl : 0 < l := lam_pos hc (by omega)
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkl : 0 < k * l := by positivity
  set Q := k * (l * nd.P) with hQdef
  have hgrow : Grows c l k nd := grows_of_valid hc hc2 hN hval
  set P' := 4 / (k * l) with hP'def
  have hP' : 0 < P' := by positivity
  have hQP' : Q * P' = 4 * nd.P := by rw [hQdef, hP'def]; field_simp
  have hklP' : k * (l * P') = 4 := by rw [hP'def]; field_simp
  set Λ := ⌈4 * (k * l) * nd.P⌉₊ + 4 with hΛdef
  have h4 : 4 * (k * l) * nd.P = 4 * Q := by rw [hQdef]; ring
  have hΛ1 : 4 * Q + 4 ≤ Λ := by
    rw [hΛdef, h4]; push_cast; linarith [Nat.le_ceil (4 * Q)]
  have hΛ2 : (Λ : ℝ) ≤ 9 * Q := by
    rw [hΛdef, h4]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * Q by linarith)]
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  set E0 := ⌊rl c k nd.lo⌋ with hE0
  let L := (dirs ((rest.map Prod.fst).map (· - s)) (t - s)).zip Ms
  let Y : ℕ → ℝ := fun j => SparseCorners.Core.box S L (dif S ((E0 + j) • t) f)
  have hY : ∀ j : ℕ, nbox S (next S s (E0 + j) rest) (t - s) Ms (dif S ((E0 + j) • t) f) = Y j := by
    intro j; simp only [nbox, next_fst, Y, L]
  have hX : nbox S ((s, g) :: rest) t (M :: Ms) f =
      fejer M fun k => SparseCorners.Core.box S L (dif S (k • t) f) := by
    simp only [nbox, List.map_cons, dirs_cons, List.zip_cons_cons, L]; rfl
  have hchild : ∀ j : ℕ, (∑ i ∈ range nd.len, if i + k < nd.len ∧ nd.sel c (nd.lo + i) = true ∧
          nd.sel c (nd.lo + i + k) = true ∧ lag c k (nd.lo + i) = E0 + j then
        ip S (dif S ((E0 + j) • s) g)
          (term S (next S s (E0 + j) rest) (t - s)
            (dif S ((E0 + j) • t) f) (fl c (nd.lo + i))) else 0) ≤
      P' / 2 * (u + η / u) + P' / 2 * (B / u) * Y j := by
    intro j
    obtain ⟨ch, c1, c2, c3, c4, c5, c6⟩ := exists_child hgrow hkl hkl1 (E0 + j)
    rw [← hP'def] at c3 c4
    have hcv : Valid c (2 * q + 1) μ' (4 * (V + 1)) N ch := by
      refine ⟨hval.lo_ge.trans c1, c2.trans hval.hi_le, c4 ▸ c3, ?_, ?_, ?_⟩
      · rw [c5]; have := card_cos' nd.os k; have := hval.card_le; omega
      · rw [c4]; refine hμ'.trans_eq ?_
        rw [hP'def]; change 4 / (k : ℝ) = l * (4 / (k * l)); field_simp
      · intro o ho
        rw [c5] at ho; rw [c4]; change (o : ℝ) * (l * P') ≤ _
        rcases mem_cos' ho with rfl | ⟨o', ho', hle⟩
        · linarith
        · have h1 : (o : ℝ) ≤ o' + k := by exact_mod_cast hle
          have h2 : (o' : ℝ) ≤ V * k := by
            have h3 : (o' : ℝ) * (l * nd.P) ≤ V * k * (l * nd.P) := by
              rw [mul_assoc V]; exact (hval.var_le o' ho').trans (le_mul_of_one_le_right hV hQ)
            exact le_of_mul_le_mul_right h3 (pos_of_mul_pos_right (by linarith : 0 < Q) hk.le)
          have hlP : 0 ≤ l * P' := by positivity
          calc (o : ℝ) * (l * P') ≤ (V * k + k) * (l * P') := by gcongr; linarith
            _ = _ := by linear_combination (V + 1) * hklP'
    set E : ℤ := E0 + j
    have hfE : Bdd1 (dif S (E • t) f) := hf.dif _
    have hrE := bdd1_next s E hr
    have hbd := hctl S _ (t - s) _ ch (by simp [next, hd]) hrE hfE hcv
    rw [c4, hY] at hbd
    have hz : ∀ i ∈ range ch.len, Bdd (nz c S (next S s E rest) (t - s) (dif S (E • t) f) ch i) :=
      fun i _ => (bdd1_nz _ hrE hfE ch i).bdd
    have hgE : Bdd1 (dif S (E • s) g) := hg.dif _
    have key := ip_le_scaled hgE (Bdd.sum _ hz) hu hP' hbd
    rw [ip_sum_right _ hgE.bdd hz] at key
    have e := c6 (X := Unit) (fun n _ => ip S (dif S (E • s) g)
      (term S (next S s E rest) (t - s) (dif S (E • t) f) (fl c n))) ()
    rw [← e]
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (key.trans_eq (by ring))
    simp only [nz, mem_range.1 hi, true_and]
    split_ifs <;> simp [ip_zero_right]
  rw [sum_ip_children hgrow hkl hval.len_le s t hg hr hf Λ (by rw [h4]; linarith)]
  have hL : ∀ p ∈ L, 1 ≤ p.2 := fun p hp => hMs _ (List.of_mem_zip hp).2
  have hΛM : 16 * (M : ℝ) ≤ ε * Λ := hQM.trans (by gcongr; linarith)
  have htree := tree_aux L hL (b := t) hf hM hε hε1 hv hΛM E0
  rw [← hX] at htree
  change ∑ j ∈ range Λ, (Λ : ℝ)⁻¹ * Y j ≤ _ at htree
  rw [← mul_sum, inv_mul_le_iff₀ hΛ0] at htree
  set Z := v + v⁻¹ * (ε + 2 * nbox S ((s, g) :: rest) t (M :: Ms) f)
  have hX0 : 0 ≤ nbox S ((s, g) :: rest) t (M :: Ms) f := nbox_nonneg (by simp) hf.bdd
  have hZ : 0 ≤ Z := by positivity
  calc _ ≤ ∑ j ∈ range Λ, (P' / 2 * (u + η / u) + P' / 2 * (B / u) * Y j) :=
        sum_le_sum fun j _ => hchild j
    _ = Λ * (P' / 2 * (u + η / u)) + P' / 2 * (B / u) * ∑ j ∈ range Λ, Y j := by
        rw [sum_add_distrib, mul_sum _ _ (P' / 2 * (B / u)), sum_const, card_range, nsmul_eq_mul]
    _ ≤ Λ * (P' / 2 * (u + η / u)) + P' / 2 * (B / u) * (Λ * Z) := by gcongr
    _ = Λ * P' / 2 * (u + η / u + B / u * Z) := by ring
    _ ≤ 9 * Q * P' / 2 * (u + η / u + B / u * Z) := by gcongr
    _ = _ := by rw [mul_assoc 9, hQP']; ring

end

end SparseCorners.Control
end


section
/-! Induction over the depth of the differencing tree. -/

namespace SparseCorners.Control

open Finset Real Complex Filter SparseCorners.Core

set_option linter.unusedVariables false

noncomputable section

/-- One van der Corput step at a fixed node. -/
lemma node_step {c η B μ V Q : ℝ} {d q N M R : ℕ} {Ms : List ℕ}
    (hc : 1 < c) (hc2 : c < 2) (hN : 2 ≤ N) (hR : 1 ≤ R) (hQ : 1 ≤ Q) (hμ : 0 < μ)
    (hctl : CtlAt c d η B Ms (2 * q + 1) (4 / (R * (Q / μ + 1))) (4 * (V + 1)) N)
    (hsmall : R * (Q / μ + 1) * lam c N ≤ min 1 μ)
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hM : 1 ≤ M) (hMs : ∀ M ∈ Ms, 1 ≤ M) (hV : 0 ≤ V)
    {u v ε : ℝ} (hu : 0 < u) (hv : 0 < v) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hQM : 16 * (M : ℝ) ≤ ε * Q)
    {S : Sys} (s t : G) {g f : S.X → ℝ} {rest : Fac S} {nd : Node}
    (hd : rest.length = d) (hg : Bdd1 g) (hr : ∀ p ∈ rest, Bdd1 p.2) (hf : Bdd1 f)
    (hval : Valid c q μ V N nd) :
    nsq S (nsum c S ((s, g) :: rest) t f nd) ≤ nd.P ^ 2 * (2 / R + 36 * (u + η / u + B / u *
        (v + v⁻¹ * (ε + 2 * nbox S ((s, g) :: rest) t (M :: Ms) f)))) := by
  have hl : 0 < lam c N := lam_pos hc (by omega)
  have hP := hval.P_pos hc (by omega) hμ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  set Kmax := R * (Q / μ + 1) with hKdef
  have hQ0 : 0 < Q := by linarith
  set A := lam c N * nd.P with hAdef
  have hA : 0 < A := by positivity
  set σ := ⌈Q / A⌉₊ with hσdef
  have hσ1 : Q ≤ σ * A := (div_le_iff₀ hA).1 (Nat.le_ceil _)
  have hσ0 : 1 ≤ σ := Nat.ceil_pos.2 (by positivity)
  have hσK : (R : ℝ) * σ ≤ Kmax := by
    rw [hKdef]; gcongr
    have : (σ : ℝ) < Q / A + 1 := Nat.ceil_lt_add_one (by positivity)
    have : Q / A ≤ Q / μ := by gcongr; exact hval.scale
    linarith
  have hK1 : Kmax * lam c N ≤ 1 := hsmall.trans (min_le_left _ _)
  have hKP : Kmax ≤ nd.P := by
    have : Kmax * lam c N ≤ nd.P * lam c N := by
      rw [mul_comm nd.P]; exact (hsmall.trans (min_le_right _ _)).trans hval.scale
    exact le_of_mul_le_mul_right this hl
  set X := nbox S ((s, g) :: rest) t (M :: Ms) f
  have hX0 : 0 ≤ X := nbox_nonneg (by simp) hf.bdd
  set γ := u + η / u + B / u * (v + v⁻¹ * (ε + 2 * X)) with hγdef
  have hγ : 0 ≤ γ := by positivity
  have hall : ∀ p ∈ (s, g) :: rest, Bdd1 p.2 := List.forall_mem_cons.2 ⟨hg, hr⟩
  have hvdc := vdc (nz c S ((s, g) :: rest) t f nd) (bdd1_nz t hall hf nd) (len := nd.len)
    (σ := σ) hR (fun n hn => ite_eq_right fun h => absurd h.1 (not_lt.2 hn))
    (β := 18 * nd.P * γ) (by positivity) fun r hr1 hr2 => by
      have hk1 : 1 ≤ r * σ := Nat.mul_pos hr1 hσ0
      have hk0 : (0 : ℝ) < (r * σ : ℕ) := by exact_mod_cast hk1
      have hkK : ((r * σ : ℕ) : ℝ) ≤ Kmax :=
        le_trans (by exact_mod_cast Nat.mul_le_mul_right σ hr2.le) hσK
      have hkQ : Q ≤ ((r * σ : ℕ) : ℝ) * A :=
        hσ1.trans (by gcongr; exact_mod_cast Nat.le_mul_of_pos_left σ hr1)
      exact shift_bound hc hc2 hN hctl hB hη hM hMs hV hu hv hε hε1 s t hd hg hr hf hval hP hk1
        ((mul_le_mul_of_nonneg_right hkK hl.le).trans hK1) (by gcongr) (hQ.trans hkQ)
        (hQM.trans (by gcongr))
  refine hvdc.trans ?_
  have hlen := hval.len_le
  calc _ ≤ (nd.P + nd.P) * (nd.P / R + 18 * nd.P * γ) := by
        gcongr
        push_cast; linarith
    _ = _ := by ring

/-- Choice of the parameters of one step. -/
lemma step_ctl {c : ℝ} (hc : 1 < c) (hc2 : c < 2) {d : ℕ}
    (ih : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 ≤ B ∧ NodeCtl c d η B) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ NodeCtl c (d + 1) η B := by
  set T := η / 4 with hTdef
  have hT : 0 < T := by positivity
  set R := ⌈2 / T⌉₊ + 1 with hRdef
  have hR : 1 ≤ R := Nat.le_add_left _ _
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hRT : 2 / (R : ℝ) ≤ T := by
    rw [div_le_iff₀ hR', mul_comm, ← div_le_iff₀ hT, hRdef]; push_cast
    linarith [Nat.le_ceil (2 / T)]
  set u := T / 36 with hudef
  have hu : 0 < u := by positivity
  set η' := u * u with hη'def
  have hη' : 0 < η' := by positivity
  obtain ⟨B', hB', hctl⟩ := ih η' hη'
  set w := 36 * B' / u with hwdef
  have hw : 0 ≤ w := by positivity
  set v := T / (2 * (w + 1)) with hvdef
  have hv : 0 < v := by positivity
  set ε := min 1 (v * v) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have harith : ∀ X : ℝ, 2 / R + 36 * (u + η' / u + B' / u * (v + v⁻¹ * (ε + 2 * X))) ≤
      η + 2 * w / v * X := by
    intro X
    have e : 36 * (u + η' / u + B' / u * (v + v⁻¹ * (ε + 2 * X))) =
        2 * T + w * v + w * (ε / v) + 2 * w / v * X := by
      rw [hwdef, hη'def, hudef]; field_simp; ring
    have h1 : w * v ≤ T / 2 := by
      rw [hvdef, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have h2 : ε / v ≤ v := (div_le_iff₀ hv).2 (min_le_right _ _)
    have h3 : w * (ε / v) ≤ w * v := by gcongr
    rw [e]; linarith
  refine ⟨2 * w / v, by positivity, ?_⟩
  intro Ms hMs hM1 q μ V hμ hV
  obtain ⟨M, Ms, rfl⟩ := List.exists_cons_of_length_eq_add_one hMs
  have hM : 1 ≤ M := hM1 M (by simp)
  have hMs1 : ∀ M ∈ Ms, 1 ≤ M := fun M h => hM1 M (by simp [h])
  set Q := max 1 (16 * (M : ℝ) / ε) with hQdef
  have hQ : 1 ≤ Q := le_max_left _ _
  have hQM : 16 * (M : ℝ) ≤ ε * Q := by
    exact (div_le_iff₀' hε).1 (le_max_right _ _)
  have hK : (0 : ℝ) < R * (Q / μ + 1) := by positivity
  filter_upwards [hctl Ms (by simpa using hMs) hMs1 (2 * q + 1) (4 / (R * (Q / μ + 1)))
    (4 * (V + 1)) (by positivity) (by positivity),
    lam_small hc hc2 (ε := min 1 μ / (R * (Q / μ + 1))) (by positivity),
    eventually_ge_atTop 2] with N hN hsmall hN2
  intro S rest t f nd hd hr hf hval
  obtain ⟨⟨s, g⟩, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one hd
  obtain ⟨hg, hr⟩ := List.forall_mem_cons.1 hr
  refine (node_step hc hc2 hN2 hR hQ hμ hN ((le_div_iff₀' hK).1 hsmall) hB' hη'.le hM hMs1 hV
    hu hv hε hε1 hQM s t (by simpa using hd) hg hr hf hval).trans ?_
  exact mul_le_mul_of_nonneg_left (harith _) (sq_nonneg _)

/-- Control of nodes of every depth. -/
lemma node_ctl {c : ℝ} (hc : 1 < c) (hc2 : c < 2) (d : ℕ) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 ≤ B ∧ NodeCtl c d η B := by
  induction d with
  | zero => exact fun η hη => ⟨2, by norm_num, leaf_ctl hc hc2 hη⟩
  | succ d ih => exact fun η hη => step_ctl hc hc2 ih hη

end

end SparseCorners.Control
end


section
/-! From blocks to full averages: `SparseC`. -/

namespace SparseCorners.Control

open Finset Real Complex Filter SparseCorners.Core

set_option linter.unusedVariables false

noncomputable section

variable {S : Sys}

lemma nsq_add_le_sq {f g : S.X → ℝ} (hf : Bdd f) (hg : Bdd g) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h1 : nsq S f ≤ a ^ 2) (h2 : nsq S g ≤ b ^ 2) :
    nsq S (fun x => f x + g x) ≤ (a + b) ^ 2 := by
  have h3 : ip S f g ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow]
    exact (ip_sq_le hf hg).trans (mul_le_mul h1 h2 (nsq_nonneg _) (sq_nonneg _))
  have h4 : ip S f g ≤ a * b := (abs_le_of_sq_le_sq' h3 (by positivity)).2
  rw [nsq_add hf hg]; linarith

/-- The partial sum over `[1, M]`. -/
def psum (z : ℕ → S.X → ℝ) (M : ℕ) : S.X → ℝ := fun x => ∑ i ∈ range M, z (i + 1) x

lemma bdd_psum {z : ℕ → S.X → ℝ} (hz : ∀ n, Bdd1 (z n)) (M : ℕ) : Bdd (psum z M) :=
  Bdd.sum _ fun _ _ => (hz _).bdd

lemma psum_bound {z : ℕ → S.X → ℝ} (hz : ∀ n, Bdd1 (z n)) {N0 : ℕ} (hN0 : 2 ≤ N0) {a : ℝ}
    (ha : 0 ≤ a)
    (hblk : ∀ N len, N0 ≤ N → len ≤ N →
      nsq S (fun x => ∑ i ∈ range len, z (N + i) x) ≤ (a * N) ^ 2) (M : ℕ) :
    nsq S (psum z M) ≤ (2 * a * M + 2 * N0) ^ 2 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases hM : M < 2 * N0
    · have h := nsq_sum_le (S := S) (range M) (F := fun i => z (i + 1)) fun _ _ => (hz _).bdd
      rw [card_range] at h
      have h2 : ∑ i ∈ range M, nsq S (z (i + 1)) ≤ M := by
        simpa using sum_le_sum fun i (_ : i ∈ range M) => nsq_le_one (S := S) (hz (i + 1))
      have h3 : (M : ℝ) ≤ 2 * N0 := by exact_mod_cast hM.le
      have h4 : (0 : ℝ) ≤ 2 * a * M := by positivity
      refine h.trans ?_
      calc (M : ℝ) * _ ≤ M * M := by gcongr
        _ ≤ _ := by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    · obtain ⟨m, hm⟩ : ∃ m, m = M / 2 := ⟨_, rfl⟩
      obtain ⟨len, hlen⟩ : ∃ len, M = m + len := ⟨M - m, by omega⟩
      have h1 := ih m (by omega)
      have h2 := hblk (m + 1) len (by omega) (by omega)
      have e : psum z M = fun x => psum z m x + ∑ i ∈ range len, z (m + 1 + i) x := by
        funext x; simp only [psum, hlen, sum_range_add, add_right_comm]
      rw [e]
      refine (nsq_add_le_sq (bdd_psum hz m) (Bdd.sum _ fun _ _ => (hz _).bdd)
        (by positivity) (by positivity) h1 h2).trans ?_
      have h5 : ((m + 1 : ℕ) : ℝ) ≤ 2 * len := by exact_mod_cast (by omega : m + 1 ≤ 2 * len)
      have h6 : (M : ℝ) = m + len := by exact_mod_cast hlen
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [h6]; nlinarith [mul_le_mul_of_nonneg_left h5 ha]

lemma avg_eq_psum (rest : Fac S) (t : G) (f : S.X → ℝ) (a : ℕ → ℤ) (N : ℕ) :
    avg S rest t f a N = fun x => (N : ℝ)⁻¹ * psum (fun n => term S rest t f (a n)) N x := by
  funext x
  simp only [avg, psum]
  congr 1
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

lemma root_nsum (c : ℝ) (rest : Fac S) (t : G) (f : S.X → ℝ) (N len : ℕ) :
    nsum c S rest t f ⟨N, len, N, ∅, fun _ => true⟩ =
      fun x => ∑ i ∈ range len, term S rest t f (fl c (N + i)) x := by
  funext x
  refine sum_congr rfl fun i hi => ?_
  simp [nz, Node.sel, mem_range.1 hi]

/-- **Proposition 5.3 and Lemma 5.2.** -/
theorem sparse : SparseCorners.Core.SparseC := by
  intro c hc hc2
  refine controlC_of_affine fun d η hη => ?_
  obtain ⟨B, hB, hctl⟩ := node_ctl hc hc2 d (η / 16) (by positivity)
  refine ⟨8 * B, by positivity, fun S rest t f Ms hd hr hf hM => ?_⟩
  have hMs : Ms.length = d + 1 := by rw [hM.1, dirs_length, List.length_map, hd]
  have hev := (hctl Ms hMs hM.2 0 1 0 one_pos le_rfl).and
    ((lam_mul_large hc 1).and (eventually_ge_atTop 2))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  obtain ⟨N1, hN1⟩ : ∃ N1, N1 = max N0 2 := ⟨_, rfl⟩
  set X := nbox S rest t Ms f with hXdef
  have hX : 0 ≤ X := nbox_nonneg (by rintro rfl; simp at hMs) hf.bdd
  set A := η / 16 + B * X with hAdef
  have hA : 0 ≤ A := by positivity
  have hbound := psum_bound (S := S) (z := fun n => term S rest t f (fl c n))
    (fun n => bdd1_term t hr hf _) (N0 := N1) (by omega) (sqrt_nonneg A) fun N len hN hlen => by
      obtain ⟨h1, h2, -⟩ := hN0 N (by omega)
      have := h1 S rest t f ⟨N, len, N, ∅, fun _ => true⟩ hd hr hf
        ⟨le_rfl, by simp; omega, by simp [hlen], by simp, by simpa [mul_comm] using h2, by simp⟩
      rw [root_nsum] at this
      rw [mul_pow, sq_sqrt hA, mul_comm]; exact this
  filter_upwards [eventually_smooth_le N1 (half_pos hη)] with N ⟨hN, hsm⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [avg_eq_psum, nsq_cmul]
  change _ ≤ η + 8 * B * X
  calc (N : ℝ)⁻¹ ^ 2 * _ ≤ (N : ℝ)⁻¹ ^ 2 * (2 * √A * N + 2 * N1) ^ 2 := by
        gcongr; exact hbound N
    _ = (2 * √A + 2 * N1 / N) ^ 2 := by field_simp
    _ ≤ 8 * √A ^ 2 + 2 * (2 * N1 / N) ^ 2 := by nlinarith [sq_nonneg (2 * √A - 2 * N1 / N)]
    _ ≤ _ := by rw [sq_sqrt hA, hAdef]; linarith

end

end SparseCorners.Control
end

end
