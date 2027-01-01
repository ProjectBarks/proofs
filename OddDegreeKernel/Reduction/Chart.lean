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

public import OddDegreeKernel.Reduction.Vol
import all OddDegreeKernel.Reduction.Vol

/-! Volume of the forms with eigenframe near the identity. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

open MeasureTheory

/-- Radius of a chart. -/
def rad (n : ℕ) : ℝ := 1 / (4 * (n + 1))

lemma rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

lemma rad_le (n : ℕ) : rad n ≤ 1 := by
  unfold rad; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma iso_expand {ε : Fin n → Bool} {g : Mat n ℝ} (hg : pb g (diagonal (sgn ε)) = diagonal (sgn ε)) :
    diagonal (sgn ε) * (g - 1) + (g - 1)ᵀ * diagonal (sgn ε) =
      -((g - 1)ᵀ * diagonal (sgn ε) * (g - 1)) := by
  unfold pb at hg
  simp only [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, hg]
  abel

lemma bd_sgn (ε : Fin n → Bool) : Bd 1 (diagonal (sgn ε)) :=
  bd_diagonal zero_le_one fun i => (abs_sgn ε i).le

lemma bd_mul_diag {d : Fin n → ℝ} {c e : ℝ} {M : Mat n ℝ} (hd : ∀ i, |d i| ≤ c) (h : Bd e M) :
    Bd (e * c) (M * diagonal d) := fun i j => by rw [mul_diagonal]; exact abs_mul_le (h i j) (hd j)

lemma bd_diag_mul' {d : Fin n → ℝ} {c e : ℝ} {M : Mat n ℝ} (hd : ∀ i, |d i| ≤ c) (h : Bd e M) :
    Bd (c * e) (diagonal d * M) := fun i j => by rw [diagonal_mul]; exact abs_mul_le (hd i) (h i j)

/-- Near the identity an isometry is controlled by its upper entries. -/
lemma iso_lip {ε : Fin n → Bool} {g g' : Mat n ℝ}
    (hg : pb g (diagonal (sgn ε)) = diagonal (sgn ε))
    (hg' : pb g' (diagonal (sgn ε)) = diagonal (sgn ε))
    (h1 : Bd (rad n) (g - 1)) (h2 : Bd (rad n) (g' - 1)) {a : ℝ} (ha : 0 ≤ a)
    (hup : ∀ i j, i < j → |(g - g') i j| ≤ a) : Bd (2 * a) (g - g') := by
  set S := diagonal (sgn ε) with hS
  have key : S * (g - g') + (g - g')ᵀ * S =
      -((g - g')ᵀ * S * (g - 1) + (g' - 1)ᵀ * S * (g - g')) := by
    have e1 := iso_expand hg; have e2 := iso_expand hg'
    rw [← hS] at e1 e2
    have : S * (g - g') + (g - g')ᵀ * S =
        (S * (g - 1) + (g - 1)ᵀ * S) - (S * (g' - 1) + (g' - 1)ᵀ * S) := by
      simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [this, e1, e2]
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rcases isEmpty_or_nonempty (Fin n × Fin n) with hE | hE
  · exact fun i j => hE.elim (i, j)
  obtain ⟨⟨i, j⟩, -, hmax⟩ := exists_max_image univ (fun p : Fin n × Fin n => |(g - g') p.1 p.2|)
    univ_nonempty
  set m := |(g - g') i j| with hm
  have hm0 : 0 ≤ m := abs_nonneg _
  have hD : Bd m (g - g') := fun k l => hmax (k, l) (mem_univ _)
  have hr := (rad_pos n).le
  have b1 := (bd_mul_diag (fun i => (abs_sgn ε i).le) hD.tr).mul h1
  have b2 := (bd_mul_diag (fun i => (abs_sgn ε i).le) h2.tr).mul hD
  have b3 : Bd (m / 2) (S * (g - g') + (g - g')ᵀ * S) := fun k l => by
    rw [key, Matrix.neg_apply, abs_neg]
    refine ((b1.add b2) k l).trans ?_
    have : (n : ℝ) * rad n ≤ 1 / 4 := by
      unfold rad; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    nlinarith
  have ent : ∀ k l, |sgn ε k * (g - g') k l + (g - g') l k * sgn ε l| ≤ m / 2 := fun k l => by
    have := b3 k l; rwa [Matrix.add_apply, hS, diagonal_mul, mul_diagonal] at this
  have hfin : m ≤ a + m / 2 := by
    have := ent i j
    rcases lt_trichotomy i j with l | rfl | l
    · linarith [hup i j l]
    · rw [mul_comm ((g - g') i i), ← two_mul, abs_mul, abs_mul, abs_sgn] at this
      rw [abs_two, one_mul] at this; linarith
    · have c := abs_sub_abs_le_abs_sub (sgn ε i * (g - g') i j) (-((g - g') j i * sgn ε j))
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, mul_one] at c
      linarith [hup j i l]
  exact hD.mono (by linarith)

/-- The form with parameters `g`, `l`. -/
def form (ε : Fin n → Bool) (g : Mat n ℝ) (l : Fin n → ℝ) : Mat n ℝ :=
  pb g (diagonal fun i => sgn ε i * l i)

lemma bd_sdiag (ε : Fin n → Bool) {l : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |l i| ≤ c) :
    Bd c (diagonal fun i => sgn ε i * l i) :=
  bd_diagonal hc fun i => by rw [abs_mul, abs_sgn, one_mul]; exact h i

lemma bd_two {g : Mat n ℝ} (h : Bd (rad n) (g - 1)) : Bd 2 g := by
  have := (h.mono (rad_le n)).add bd_one
  rw [sub_add_cancel] at this; norm_num at this; exact this

lemma pb_diff (g g' D D' : Mat n ℝ) :
    pb g D - pb g' D' = (g - g')ᵀ * D * g + g'ᵀ * (D - D') * g + g'ᵀ * D' * (g - g') := by
  simp only [pb, transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel

/-- Lipschitz constant of `form`. -/
def lipC (n : ℕ) : ℝ := n * n * (8 * n + 4)

lemma form_lip (ε : Fin n → Bool) {g g' : Mat n ℝ} {l l' : Fin n → ℝ} {X η : ℝ} (hX : 0 < X)
    (hη : 0 ≤ η) (h1 : Bd 2 g) (h2 : Bd 2 g') (hl : ∀ i, |l i| ≤ n * X) (hl' : ∀ i, |l' i| ≤ n * X)
    (hg : Bd (2 * (η / X)) (g - g')) (hd : ∀ i, |l i - l' i| ≤ η) :
    Bd (lipC n * η) (form ε g l - form ε g' l') := by
  unfold form
  rw [pb_diff, diagonal_sub]
  have d1 := bd_sdiag ε (by positivity) hl
  have d2 := bd_sdiag ε (by positivity) hl'
  have d3 : Bd η (diagonal fun i => sgn ε i * l i - sgn ε i * l' i) :=
    bd_diagonal hη fun i => by rw [← mul_sub, abs_mul, abs_sgn, one_mul]; exact hd i
  refine ((((hg.tr.mul d1).mul h1).add ((h2.tr.mul d3).mul h1)).add ((h2.tr.mul d2).mul hg)).mono
    (le_of_eq ?_)
  unfold lipC; field_simp; ring

/-- `g` is an isometry near the identity. -/
def NearIso (ε : Fin n → Bool) (g : Mat n ℝ) : Prop :=
  pb g (diagonal (sgn ε)) = diagonal (sgn ε) ∧ Bd (rad n) (g - 1)

/-- Half-widths of the box of eigenvalues. -/
def wid (X : ℝ) (i : Fin n) : ℝ := if i.1 = 2 then 2 ^ (n - 1) / X ^ (n - 1) else n * X

lemma wid_pos (hn : 1 ≤ n) {X : ℝ} (hX : 0 < X) (i : Fin n) : 0 < wid X i := by
  unfold wid; split_ifs <;> positivity

lemma prod_wid (hn : 5 ≤ n) {X : ℝ} (hX : 0 < X) :
    ∏ i : Fin n, wid X i = (2 * n) ^ (n - 1) := by
  let i : Fin n := ⟨2, by omega⟩
  have e : ∏ j ∈ univ.erase i, wid X j = ∏ _j ∈ univ.erase i, (n : ℝ) * X :=
    prod_congr rfl fun j hj => if_neg fun e => ne_of_mem_erase hj (Fin.ext e)
  rw [← mul_prod_erase _ _ (mem_univ i), e]
  rw [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, wid, if_pos rfl,
    mul_pow, mul_pow]
  field_simp

lemma prod_symIdx (f : Fin n → ℝ) (c : ℝ) :
    ∏ p : SymIdx n, (if p.1.1 = p.1.2 then f p.1.1 else c) = (∏ i, f i) * c ^ pairs n := by
  rw [prod_ite, prod_const]
  congr 1
  · refine prod_nbij (fun p => p.1.1) (by simp) ?_ (fun i _ => ⟨⟨(i, i), le_rfl⟩, by simp, rfl⟩)
      (by simp)
    rintro ⟨⟨i, j⟩, h⟩ hi ⟨⟨k, l⟩, h'⟩ hk e
    simp at hi hk e; subst hi hk e; rfl
  · congr 1
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (SymIdx n)))
      fun p => p.1.1 = p.1.2
    have h2 : (univ.filter fun p : SymIdx n => p.1.1 = p.1.2).card = n := by
      refine (card_nbij (fun p => p.1.1) (t := univ) (by simp) ?_ fun i _ =>
        ⟨⟨(i, i), le_rfl⟩, by simp, rfl⟩).trans (by simp)
      rintro ⟨⟨i, j⟩, h⟩ hi ⟨⟨k, l⟩, h'⟩ hk e
      simp at hi hk e; subst hi hk e; rfl
    rw [h2, card_univ, TauCeti.card_upperTriangle] at h1
    have : n * (n + 1) = n * (n - 1) + 2 * n := by
      cases n with
      | zero => rfl
      | succ n => simp; ring
    rw [this, Nat.add_mul_div_left _ _ two_pos] at h1
    unfold pairs; omega

/-- The forms in one chart, in diagonal coordinates. -/
def chart (ε : Fin n → Bool) (X : ℝ) : Set (Mat n ℝ) :=
  {M | ∃ g r, NearIso ε g ∧ Roots (1 / 4) X r ∧ ∏ i, r i = 1 ∧ M = form ε g r}

lemma det_form (ε : Fin n → Bool) {g : Mat n ℝ} (hg : NearIso ε g) (l : Fin n → ℝ) :
    (form ε g l).det = (diagonal (sgn ε)).det * ∏ i, l i := by
  have := congrArg det hg.1
  rw [det_pb] at this
  rw [form, det_pb, det_diagonal, prod_mul_distrib, ← mul_assoc, ← det_diagonal, this]

lemma scale_of_cone (hn : 1 ≤ n) {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * d ^ (-(1 / (n : ℝ))) = 1 := by
  refine ⟨d ^ (1 / (n : ℝ)), by positivity, Real.rpow_le_one h0.le h1 (by positivity), ?_⟩
  rw [← Real.rpow_add h0]; simp

/-- The volume of one chart. -/
theorem volume_chart (hn : 5 ≤ n) (ε : Fin n → Bool) {X : ℝ} (hX : 2 ≤ X) :
    volume (cone (chart ε X)) ≤ ENNReal.ofReal
      ((3 * (2 * lipC n)) ^ Fintype.card (SymIdx n) * (2 * n) ^ (n - 1) * X ^ pairs n) := by
  have hX0 : 0 < X := by linarith
  set η : ℝ := 2 ^ (n - 1) / X ^ (n - 1) with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := (div_le_one (by positivity)).2 (by gcongr)
  have hηw : ∀ i : Fin n, η ≤ wid X i := fun i => by
    unfold wid; split_ifs
    · rfl
    · have : (5 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  let w : SymIdx n → ℝ := fun p => if p.1.1 = p.1.2 then wid X p.1.1 else 1
  let h : SymIdx n → ℝ := fun p => if p.1.1 = p.1.2 then η else η / X
  let rel : (SymIdx n → ℝ) → (SymIdx n → ℝ) → Prop := fun p c => ∃ g l, NearIso ε g ∧
    (∀ i, |l i| ≤ n * X) ∧ symOf c = form ε g l ∧
    ∀ q : SymIdx n, p q = if q.1.1 = q.1.2 then l q.1.1 else g q.1.1 q.1.2
  have hw : ∀ p, 0 ≤ w p := fun p => by
    simp only [w]; split_ifs; exacts [(wid_pos (by omega) hX0 _).le, zero_le_one]
  have hh : ∀ p, 0 < h p := fun p => by simp only [h]; split_ifs <;> positivity
  have hL : 0 ≤ lipC n := by unfold lipC; positivity
  refine (volume_le_of_cover _ rel w h (R := lipC n * η) hw hh (by positivity)
    ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rintro c ⟨d0, d1, g, r, hg, hr, hp, e⟩
    obtain ⟨t, t0, t1, ht⟩ := scale_of_cone (n := n) (by omega) d0 d1
    refine ⟨fun q => if q.1.1 = q.1.2 then t * r q.1.1 else g q.1.1 q.1.2,
      ⟨g, fun i => t * r i, hg, fun i => ?_, ?_, fun q => rfl⟩, fun q => ?_⟩
    · rw [abs_mul, abs_of_pos t0]
      exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans (hr.le hX0.le (by norm_num) (by omega) i)
    · have : form ε g (fun i => t * r i) = t • form ε g r := by
        rw [form, form, ← pb_smul, ← diagonal_smul]; congr 2; ext i; simp; ring
      rw [this, ← e, smul_smul, ht, one_smul]
    · simp only [w]
      split_ifs with hq
      · rw [abs_mul, abs_of_pos t0]
        refine (mul_le_of_le_one_left (abs_nonneg _) t1).trans ?_
        unfold wid; split_ifs with h2
        · rw [le_div_iff₀ (by positivity)]; exact hr.small hX0 (by norm_num) hp h2
        · exact hr.le hX0.le (by norm_num) (by omega) _
      · have := hg.2 q.1.1 q.1.2
        rw [Matrix.sub_apply, one_apply_ne hq, sub_zero] at this
        exact this.trans (rad_le n)
  · rintro p c p' c' ⟨g, l, hg, hl, ec, ep⟩ ⟨g', l', hg', hl', ec', ep'⟩ hcl q
    have hgl : Bd (2 * (η / X)) (g - g') := iso_lip hg.1 hg'.1 hg.2 hg'.2 (by positivity)
      fun i j hij => by
        have := hcl ⟨(i, j), hij.le⟩
        simpa [ep, ep', h, hij.ne] using this
    have hll : ∀ i, |l i - l' i| ≤ η := fun i => by
      have := hcl ⟨(i, i), le_rfl⟩
      simpa [ep, ep', h] using this
    have := form_lip ε hX0 hη.le (bd_two hg.2) (bd_two hg'.2) hl hl' hgl hll q.1.1 q.1.2
    rw [← ec, ← ec', Matrix.sub_apply] at this
    rwa [← coord_symOf c, ← coord_symOf c']
  · have hprod : ∏ q, (2 * w q / h q + 1) ≤
        ∏ q : SymIdx n, 3 * ((if q.1.1 = q.1.2 then wid X q.1.1 else X) / η) := by
      refine prod_le_prod₀ (fun q _ => by have := hw q; have := hh q; positivity) fun q _ => ?_
      simp only [w, h]
      split_ifs
      · have : 1 ≤ wid X q.1.1 / η := (one_le_div hη).2 (hηw _)
        rw [mul_div_assoc]; linarith
      · have : 1 ≤ X / η := (one_le_div hη).2 (by linarith)
        rw [show 2 * 1 / (η / X) = 2 * (X / η) by field_simp]; linarith
    rw [prod_mul_distrib, prod_div_distrib, prod_symIdx (wid X) X, prod_wid hn hX0, prod_const,
      prod_const, card_univ] at hprod
    refine (mul_le_mul_of_nonneg_right hprod (by positivity)).trans (le_of_eq ?_)
    simp only [mul_pow]; field_simp

end
end Inputs.BB
