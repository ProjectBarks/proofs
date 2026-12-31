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

public import Fried.Invariance.Tiles
public import Fried.Growth.Matrix
public import Fried.Core.Perron

/-! Weights on the core curves that a product of shears multiplies by its spectral radius. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Matrix Finset
open Fried.Growth (Ed crs tw cnt toR gen1)

noncomputable section

section Mat
variable {V : Type} [Fintype V] [DecidableEq V]

/-- `j` is reachable from `i` in the support of `M`. -/
def Linked (M : Matrix V V ℕ) (i j : V) : Prop := ∃ k : ℕ, 0 < (M ^ k) i j

lemma mul_pos_of {M N : Matrix V V ℕ} {i j k : V} (h : 0 < M i j) (h' : 0 < N j k) :
    0 < (M * N) i k :=
  lt_of_lt_of_le (Nat.mul_pos h h') (single_le_sum (f := fun s => M i s * N s k)
    (fun _ _ => Nat.zero_le _) (mem_univ j))

lemma Linked.refl (M : Matrix V V ℕ) (i : V) : Linked M i i := ⟨0, by simp⟩
lemma Linked.one {M : Matrix V V ℕ} {i j : V} (h : 0 < M i j) : Linked M i j := ⟨1, by simpa⟩
lemma Linked.trans {M : Matrix V V ℕ} {i j k : V} (h : Linked M i j) (h' : Linked M j k) :
    Linked M i k := by
  obtain ⟨m, hm⟩ := h; obtain ⟨n, hn⟩ := h'
  exact ⟨m + n, by rw [pow_add]; exact mul_pos_of hm hn⟩

lemma exists_pow_pos {M : Matrix V V ℕ} (hd : ∀ i, 0 < M i i) (h : ∀ i j, Linked M i j) :
    ∃ k : ℕ, ∀ i j, 0 < (M ^ k) i j := by
  have mono : ∀ i j m n, m ≤ n → 0 < (M ^ m) i j → 0 < (M ^ n) i j := fun i j m n hmn hm => by
    induction hmn with
    | refl => exact hm
    | step _ ih => rw [pow_succ]; exact mul_pos_of ih (hd j)
  choose k hk using h
  exact ⟨univ.sup fun i => univ.sup (k i), fun i j => mono i j _ _
    ((le_sup (f := k i) (mem_univ j)).trans (le_sup (f := fun i => univ.sup (k i)) (mem_univ i)))
    (hk i j)⟩

lemma toR_nonneg (M : Matrix V V ℕ) (i j : V) : 0 ≤ toR M i j := Nat.cast_nonneg _

lemma exists_perron_penner [Nonempty V] {Ω : Matrix V V ℕ} {w : List V} (hw : ∀ v, v ∈ w)
    {k : ℕ} (hk : ∀ i j, 0 < ((1 + Ω) ^ k) i j) :
    ∃ (ρ : ℝ) (p : V → ℝ), 0 < ρ ∧ (∀ i, 0 < p i) ∧ toR (penner Ω w) *ᵥ p = ρ • p := by
  refine Growth.exists_perron (toR_nonneg _) k.succ_pos fun i j => ?_
  rw [← Growth.toR_pow, Growth.toR_apply, Nat.cast_pos, pow_succ]
  exact mul_pos_of ((hk i j).trans_le (Growth.pow_mono' (fun i j => Growth.penner_ge Ω w i j (hw i))
    k i j)) (Growth.one_le_penner Ω w j)

/-- A positive vector that `penner Ω w.reverse` multiplies by the spectral radius of
`penner Ω w`. -/
lemma exists_weight [Nonempty V] {Ω : Matrix V V ℕ} (hs : ∀ i j, Ω i j = Ω j i)
    (hnb : ∀ v, ∃ t, 0 < Ω v t) {k : ℕ} (hk : ∀ i j, 0 < ((1 + Ω) ^ k) i j)
    {w : List V} (hw : ∀ v, v ∈ w) {ρ : ℝ} (hρ : IsSpectralRadius (toR (penner Ω w)) ρ) :
    ∃ q : V → ℝ, (∀ i, 0 < q i) ∧ toR (penner Ω w.reverse) *ᵥ q = ρ • q := by
  obtain ⟨σ, p, -, hp, hσ⟩ := exists_perron_penner hw hk
  obtain rfl := Core.isSpectralRadius_unique hρ
    (Growth.isSpectralRadius_of_pos (toR_nonneg _) hp hσ)
  obtain ⟨τ, q, -, hq, hτ⟩ := exists_perron_penner (w := w.reverse) (by simpa using hw) hk
  obtain ⟨hr, hr'⟩ := Growth.fathi_eig hs hnb hq hτ
  rw [Growth.fathi, List.reverse_reverse] at hr'
  have hT : toR (penner Ω w)ᵀ = (toR (penner Ω w))ᵀ := rfl
  rw [hT, mulVec_transpose] at hr'
  have e := dotProduct_mulVec (toR Ω *ᵥ q) (toR (penner Ω w)) p
  rw [hσ, hr', dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at e
  have hpos : 0 < (toR Ω *ᵥ q) ⬝ᵥ p :=
    sum_pos (fun i _ => mul_pos (hr i) (hp i)) univ_nonempty
  obtain rfl := mul_right_cancel₀ hpos.ne' e
  exact ⟨q, hq, hτ⟩

end Mat

variable {A B Q : Type} (G : HalfGluing A B Q)

lemma inter_pos (q : Q) : 0 < G.inter (G.row q) (G.col q) := by
  have := G.finite
  have : Nonempty {r // G.row r = G.row q ∧ G.col r = G.col q} := ⟨⟨q, rfl, rfl⟩⟩
  exact Nat.card_pos

lemma exists_nb' (v : A ⊕ B) : ∃ t, 0 < bipartiteAdj G.inter v t := by
  cases v with
  | inl a => obtain ⟨q, rfl⟩ := G.row_surj a; exact ⟨.inr _, inter_pos G q⟩
  | inr b => obtain ⟨q, rfl⟩ := G.col_surj b; exact ⟨.inl _, inter_pos G q⟩

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma graphConnected : GraphConnected G.inter := by
  set M : Matrix (A ⊕ B) (A ⊕ B) ℕ := 1 + bipartiteAdj G.inter
  have hd : ∀ i, 0 < M i i := fun i => by simp [M]
  have rc : ∀ q, Linked M (.inl (G.row q)) (.inr (G.col q)) := fun q =>
    .one (lt_of_lt_of_le (inter_pos G q) (Nat.le_add_left _ _))
  have cr : ∀ q, Linked M (.inr (G.col q)) (.inl (G.row q)) := fun q =>
    .one (lt_of_lt_of_le (inter_pos G q) (Nat.le_add_left _ _))
  have rr : ∀ q r, Linked M (.inl (G.row q)) (.inl (G.row r)) ∧
      Linked M (.inl (G.row r)) (.inl (G.row q)) := fun q r => by
    have hr : ∀ x : Q × Bool, G.row (G.right x).1 = G.row x.1 := fun x =>
      Sum.inl_injective (Growth.lab_fwd (G := G) false x)
    have hu : ∀ x : Q × Bool, G.col (G.up x).1 = G.col x.1 := fun x =>
      Sum.inr_injective (Growth.lab_fwd (G := G) true x)
    have same : ∀ q r, G.row q = G.row r ∨ G.col q = G.col r →
        Linked M (.inl (G.row q)) (.inl (G.row r)) := by
      rintro q r (h | h)
      · rw [h]; exact .refl _ _
      · exact (rc q).trans (h ▸ cr r)
    induction G.connected q r with
    | rel q r h =>
      have : G.row q = G.row r ∨ G.col q = G.col r := by
        rcases h with rfl | rfl | rfl | rfl
        exacts [.inl (hr (q, false)).symm, .inl (hr (q, true)).symm, .inr (hu (q, false)).symm,
          .inr (hu (q, true)).symm]
      exact ⟨same _ _ this, same _ _ (this.imp Eq.symm Eq.symm)⟩
    | refl => exact ⟨.refl _ _, .refl _ _⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩
  have cell : ∀ v : A ⊕ B, ∃ q, Linked M v (.inl (G.row q)) ∧ Linked M (.inl (G.row q)) v := by
    rintro (a | b)
    · obtain ⟨q, rfl⟩ := G.row_surj a; exact ⟨q, .refl _ _, .refl _ _⟩
    · obtain ⟨q, rfl⟩ := G.col_surj b; exact ⟨q, cr q, rc q⟩
  refine exists_pow_pos hd fun i j => ?_
  obtain ⟨q, hq, -⟩ := cell i
  obtain ⟨r, -, hr⟩ := cell j
  exact (hq.trans (rr q r).1).trans hr

/-! ### Costs under twisting -/

lemma cost_eq_dot (w : A ⊕ B → ℝ) (l : List (Ed Q)) :
    cost G w l = (fun v => (cnt G l v : ℝ)) ⬝ᵥ w := by
  induction l with
  | nil => simp [cnt, dotProduct]
  | cons e l ih =>
    rw [cost_cons, ih, show e :: l = [e] ++ l from rfl]
    simp only [Growth.cnt_append, Nat.cast_add]
    change _ = ((fun v => (cnt G [e] v : ℝ)) + fun v => (cnt G l v : ℝ)) ⬝ᵥ w
    rw [add_dotProduct]
    congr 1
    simp [cnt, dotProduct, apply_ite (Nat.cast : ℕ → ℝ)]

lemma cost_tw (w : A ⊕ B → ℝ) (v : A ⊕ B) (l : List (Ed Q)) :
    cost G w (l.flatMap (tw G v)) = cost G (toR (gen1 (bipartiteAdj G.inter) v) *ᵥ w) l := by
  rw [cost_eq_dot, cost_eq_dot, dotProduct_mulVec]
  congr 1
  funext u
  rw [Growth.cnt_flatMap_tw]
  have := congrFun (Growth.vecMul_gen1 (bipartiteAdj G.inter) v (cnt G l)) u
  erw [← this]
  simp [vecMul, dotProduct, Growth.toR_apply]

/-- The action of a word of shears on walks, the first letter acting first. -/
def tws (w : List (A ⊕ B)) (l : List (Ed Q)) : List (Ed Q) :=
  w.foldl (fun l v => l.flatMap (tw G v)) l

lemma cost_tws (q : A ⊕ B → ℝ) (w : List (A ⊕ B)) (l : List (Ed Q)) :
    cost G q (tws G w l) = cost G (toR (penner (bipartiteAdj G.inter) w.reverse) *ᵥ q) l := by
  induction w generalizing l with
  | nil =>
    have : toR (1 : Matrix (A ⊕ B) (A ⊕ B) ℕ) = 1 := Matrix.map_one _ Nat.cast_zero Nat.cast_one
    simp [tws, Growth.penner_nil, this]
  | cons v w ih =>
    have : penner (bipartiteAdj G.inter) [v] = gen1 (bipartiteAdj G.inter) v := by
      simp [Growth.penner_cons, Growth.penner_nil]
    rw [List.reverse_cons, Growth.penner_append, this, Growth.toR_mul, ← mulVec_mulVec, ← cost_tw,
      ← ih]
    rfl

lemma cost_smul (c : ℝ) (w : A ⊕ B → ℝ) (l : List (Ed Q)) : cost G (c • w) l = c * cost G w l := by
  rw [cost_eq_dot, cost_eq_dot, dotProduct_smul, smul_eq_mul]

/-- Weights that the word `w` multiplies by `ρ`. -/
lemma exists_tws_weight {w : List (A ⊕ B)} (hw : ∀ v, v ∈ w) {ρ : ℝ}
    (hρ : PennerRadius G.inter w ρ) :
    ∃ q : A ⊕ B → ℝ, (∀ i, 0 < q i) ∧ ∀ l, cost G q (tws G w l) = ρ * cost G q l := by
  obtain ⟨k, hk⟩ := graphConnected G
  have : Nonempty (A ⊕ B) := ⟨.inl (G.row G.nonempty.some)⟩
  obtain ⟨q, hq, h⟩ := exists_weight (Growth.bipartiteAdj_symm G.inter) (exists_nb' G) hk hw hρ
  exact ⟨q, hq, fun l => by rw [cost_tws, h, cost_smul]⟩

end
end Fried.Invariance
