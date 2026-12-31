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

public import RankedDistances.Basic

/-!
# The induction step

If every `n × n` order is good, then every `(n + 1) × (n + 1)` order is good (`good_succ`).
-/

@[expose] public section

namespace RankedDistances.Proof

open Finset

open Filter Topology

/-- A strictly monotone function on a finite set of reals extends to all reals. -/
lemma exists_strictMono_ext (S : Finset ℝ) (f : ℝ → ℝ) (hf : StrictMonoOn f S) :
    ∃ g : ℝ → ℝ, StrictMono g ∧ ∀ s ∈ S, g s = f s := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert m S hm ih =>
    obtain ⟨g, hg, hgS⟩ := ih (hf.mono (by simp))
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun x => x + (f m - m), fun x y h => by simpa using h, by simp⟩
    obtain ⟨m₀, h₀, hmax⟩ : ∃ m₀ ∈ S, ∀ s ∈ S, s ≤ m₀ := ⟨S.max' hne, S.max'_mem hne, fun s hs => S.le_max' s hs⟩
    have h1 : m₀ < m := hm _ h₀
    have h2 : f m₀ < f m := hf (by simp [h₀]) (by simp) h1
    have k0 : 0 < (f m - f m₀) / (m - m₀) := div_pos (by linarith) (by linarith)
    obtain ⟨k, hk⟩ : ∃ k, k = (f m - f m₀) / (m - m₀) := ⟨_, rfl⟩
    rw [← hk] at k0
    have km : k * (m - m₀) = f m - f m₀ := by rw [hk]; field_simp [show m - m₀ ≠ 0 by linarith]
    have g0 := hgS m₀ h₀
    refine ⟨fun x => if x ≤ m₀ then g x else f m₀ + k * (x - m₀), fun x y h => ?_, fun s hs => ?_⟩
    · simp only
      split_ifs with hx hy hy
      · exact hg h
      · have := hg.monotone hx
        have := mul_pos k0 (show 0 < y - m₀ by linarith)
        linarith
      · linarith
      · nlinarith
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · simp only [not_le.2 h1, ite_false]; linarith
      · simp only [hmax s hs, ite_true]; exact hgS s hs

/-- Finitely many strict inequalities survive small changes. -/
lemma eventually_sameOrd {α β : Type*} [Finite α] {L : Filter β} {m : α → ℝ} (hm : Function.Injective m) {F : β → α → ℝ}
    (hF : ∀ x, Tendsto (fun b => F b x) L (𝓝 (m x))) : ∀ᶠ b in L, ∀ x y, m x < m y ↔ F b x < F b y := by
  have key : ∀ x y, m x < m y → ∀ᶠ b in L, F b x < F b y := fun x y h => (hF x).eventually_lt (hF y) h
  have : ∀ᶠ b in L, ∀ x y, m x < m y → F b x < F b y := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
    by_cases h : m x < m y
    · exact (key x y h).mono fun _ hb _ => hb
    · exact .of_forall fun _ h' => absurd h' h
  refine this.mono fun b hb x y => ⟨hb x y, fun h => ?_⟩
  rcases lt_trichotomy (m x) (m y) with h1 | h1 | h1
  · exact h1
  · rw [hm h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd (hb y x h1) h.not_gt

/-- The matrix with old part `N`, new row `A`, new column `B` and corner `z`. -/
def glue {n k : ℕ} (a : Fin (n + 1)) (b : Fin (k + 1)) (N : Fin n → Fin k → ℝ) (A : Fin k → ℝ) (B : Fin n → ℝ) (z : ℝ) :
    Fin (n + 1) → Fin (k + 1) → ℝ :=
  a.insertNth (α := fun _ => Fin (k + 1) → ℝ) (b.insertNth (α := fun _ => ℝ) z A)
    fun i => b.insertNth (α := fun _ => ℝ) (B i) (N i)

section glue
variable {n k : ℕ} (a : Fin (n + 1)) (b : Fin (k + 1)) (N : Fin n → Fin k → ℝ) (A : Fin k → ℝ) (B : Fin n → ℝ) (z : ℝ)
@[simp] lemma glue_ab : glue a b N A B z a b = z := by simp [glue]
@[simp] lemma glue_a (j) : glue a b N A B z a (b.succAbove j) = A j := by simp [glue]
@[simp] lemma glue_b (i) : glue a b N A B z (a.succAbove i) b = B i := by simp [glue]
@[simp] lemma glue_old (i j) : glue a b N A B z (a.succAbove i) (b.succAbove j) = N i j := by simp [glue]
end glue

/-- The cells other than the corner. -/
abbrev Rest (n k : ℕ) := (Fin n × Fin k) ⊕ Fin k ⊕ Fin n

def rest {n k : ℕ} (N : Fin n → Fin k → ℝ) (A : Fin k → ℝ) (B : Fin n → ℝ) : Rest n k → ℝ :=
  Sum.elim (fun x => N x.1 x.2) (Sum.elim A B)

/-- The order of a matrix whose corner is the smallest entry is given by the other cells. -/
lemma sameOrd_glue {n k : ℕ} (a : Fin (n + 1)) (b : Fin (k + 1)) {N N' : Fin n → Fin k → ℝ} {A A' : Fin k → ℝ}
    {B B' : Fin n → ℝ} {z z' : ℝ} (h : ∀ x y, rest N A B x < rest N A B y ↔ rest N' A' B' x < rest N' A' B' y)
    (hz : ∀ x, z < rest N A B x) (hz' : ∀ x, z' < rest N' A' B' x) :
    SameOrd (glue a b N A B z) (glue a b N' A' B' z') := by
  have cell (i : Fin (n + 1)) (j : Fin (k + 1)) :
      (glue a b N A B z i j = z ∧ glue a b N' A' B' z' i j = z') ∨
        ∃ x, glue a b N A B z i j = rest N A B x ∧ glue a b N' A' B' z' i j = rest N' A' B' x := by
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove b j with rfl | ⟨j, rfl⟩
    · left; simp
    · right; exact ⟨.inr (.inl j), by simp [rest]⟩
    · right; exact ⟨.inr (.inr i), by simp [rest]⟩
    · right; exact ⟨.inl (i, j), by simp [rest]⟩
  intro i j i' j'
  rcases cell i j with ⟨e1, e2⟩ | ⟨x, e1, e2⟩ <;> rcases cell i' j' with ⟨e3, e4⟩ | ⟨y, e3, e4⟩ <;> rw [e1, e2, e3, e4]
  · simp
  · simp [hz, hz']
  · simp [(hz x).not_gt, (hz' x).not_gt]
  · exact h x y

lemma SameOrd.trans {ι κ : Type*} {M N K : ι → κ → ℝ} (h : SameOrd M N) (h' : SameOrd N K) : SameOrd M K :=
  fun i j k l => (h i j k l).trans (h' i j k l)

lemma SameOrd.tr {ι κ : Type*} {M N : ι → κ → ℝ} (h : SameOrd M N) : SameOrd (tr M) (tr N) :=
  fun i j k l => h j i l k

/-- The step for the rows: `l` is given, the matrix is adjusted. -/
lemma step {n k : ℕ} (a : Fin (n + 1)) (b : Fin (k + 1)) (N : Fin n → Fin k → ℝ) (A : Fin k → ℝ) (B : Fin n → ℝ)
    (hinj : Function.Injective (rest N A B)) (h : G2 N) :
    ∃ N' A' B' z', (∀ x y, rest N A B x < rest N A B y ↔ rest N' A' B' x < rest N' A' B' y) ∧
      (∀ x, z' < rest N' A' B' x) ∧ G2 (glue a b N' A' B' z') := by
  classical
  obtain ⟨l, w, c, l0, lne, ⟨i0, i1, h01, p0, p1⟩, ⟨i2, i3, h23, p2, p3⟩, hl⟩ := h
  -- the new column can be changed a little so that the corner entry is forced to infinity
  obtain ⟨B₁, hB, hν⟩ : ∃ B₁, (∀ x y, rest N A B x < rest N A B y ↔ rest N A B₁ x < rest N A B₁ y) ∧
      c true - ∑ i, l i * B₁ i ≠ 0 := by
    by_cases hν : c true - ∑ i, l i * B i = 0
    · have T : ∀ x, Tendsto (fun d : ℝ => rest N A (fun i => B i + if i = i0 then d else 0) x) (𝓝[≠] 0)
          (𝓝 (rest N A B x)) := by
        rintro (x | x | x)
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · have : Continuous fun d : ℝ => B x + if x = i0 then d else 0 := by split_ifs <;> fun_prop
          have := this.tendsto 0
          simp only [ite_self, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨d, hd, hd0⟩ := ((eventually_sameOrd hinj T).and self_mem_nhdsWithin).exists
      refine ⟨_, hd, ?_⟩
      have : ∑ i, l i * (B i + if i = i0 then d else 0) = ∑ i, l i * B i + l i0 * d := by
        simp [mul_add, Finset.sum_add_distrib]
      rw [this]
      have := mul_ne_zero p0.ne' hd0
      intro h; apply this; linarith
    · exact ⟨B, fun _ _ => Iff.rfl, hν⟩
  have hinj₁ : Function.Injective (rest N A B₁) := fun x y e => by
    by_contra hne
    rcases lt_or_gt_of_ne (hinj.ne hne) with h | h
    · exact ((hB _ _).1 h).ne e
    · exact ((hB _ _).1 h).ne' e
  obtain ⟨ν, hν'⟩ : ∃ ν, ν = c true - ∑ i, l i * B₁ i := ⟨_, rfl⟩
  rw [← hν'] at hν
  -- the data for the small number `e = -ν x`
  let e : ℝ → ℝ := fun x => -(ν * x)
  let L : ℝ → Fin n → ℝ := fun x i => l i - if i = i1 then e x else 0
  let N₁ : ℝ → Fin n → Fin k → ℝ := fun x i j => N i j - if i = i0 then e x * (A j - N i1 j) / l i0 else 0
  let z : ℝ → ℝ := fun x => (c true - ∑ i, L x i * B₁ i) / e x
  have zx (x : ℝ) : z x = -(1 - B₁ i1 * x) * x⁻¹ := by
    have : ∑ i, L x i * B₁ i = ∑ i, l i * B₁ i - e x * B₁ i1 := by simp [L, sub_mul, Finset.sum_sub_distrib]
    simp only [z, this]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [e]
    · simp only [e]; field_simp; rw [hν']; ring
  have e0 : Continuous e := by fun_prop
  have T : ∀ y, Tendsto (fun x : ℝ => rest (N₁ x) A B₁ y) (𝓝[>] 0) (𝓝 (rest N A B₁ y)) := by
    rintro (⟨i, j⟩ | y | y)
    · have : Continuous fun x : ℝ => N₁ x i j := by simp only [N₁]; split_ifs <;> fun_prop
      have := this.tendsto 0
      simp only [N₁, e, mul_zero, neg_zero, zero_mul, zero_div, ite_self, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have TL : ∀ i, Tendsto (fun x : ℝ => L x i) (𝓝[>] 0) (𝓝 (l i)) := by
    intro i
    have : Continuous fun x : ℝ => L x i := by simp only [L]; split_ifs <;> fun_prop
    have := this.tendsto 0
    simp only [L, e, mul_zero, neg_zero, ite_self, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have Tz : Tendsto z (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun x : ℝ => -(1 - B₁ i1 * x)) (𝓝[>] 0) (𝓝 (-1)) := by
      have : Continuous fun x : ℝ => -(1 - B₁ i1 * x) := by fun_prop
      have := this.tendsto 0
      simp only [mul_zero, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (h1.neg_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).congr fun x => (zx x).symm
  have Ez : ∀ᶠ x in 𝓝[>] 0, ∀ y, z x < rest (N₁ x) A B₁ y := by
    refine eventually_all.2 fun y => ?_
    filter_upwards [Tz.eventually_lt_atBot (rest N A B₁ y - 1), (T y).eventually_const_lt (show rest N A B₁ y - 1 < _ by linarith)]
      with x h1 h2 using h1.trans h2
  have Ep : ∀ᶠ x in 𝓝[>] 0, ∀ i, (0 < l i → 0 < L x i) ∧ (l i < 0 → L x i < 0) := by
    refine eventually_all.2 fun i => ?_
    rcases lt_or_gt_of_ne (lne i) with h | h
    · filter_upwards [(TL i).eventually_lt_const h] with x hx using ⟨fun h' => absurd h h'.not_gt, fun _ => hx⟩
    · filter_upwards [(TL i).eventually_const_lt h] with x hx using ⟨fun _ => hx, fun h' => absurd h h'.not_gt⟩
  obtain ⟨x, hx1, hx2, hx3, hx0⟩ := ((eventually_sameOrd hinj₁ T).and (Ez.and (Ep.and self_mem_nhdsWithin))).exists
  have hx0 : (0 : ℝ) < x := hx0
  have ex : e x ≠ 0 := by simp only [e]; exact neg_ne_zero.2 (mul_ne_zero hν hx0.ne')
  refine ⟨N₁ x, A, B₁, z x, fun y y' => (hB y y').trans (hx1 y y'), hx2,
    a.insertNth (α := fun _ => ℝ) (e x) (L x), b.insertNth (α := fun _ => Bool) true w, c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_succAbove _ a]
    simp [L, Finset.sum_sub_distrib, l0]
  · intro i
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨i, rfl⟩
    · simpa using ex
    · simp only [Fin.insertNth_apply_succAbove]
      rcases lt_or_gt_of_ne (lne i) with h | h
      · exact ((hx3 i).2 h).ne
      · exact ((hx3 i).1 h).ne'
  · exact ⟨a.succAbove i0, a.succAbove i1, by simpa using h01, by simpa using (hx3 i0).1 p0, by simpa using (hx3 i1).1 p1⟩
  · exact ⟨a.succAbove i2, a.succAbove i3, by simpa using h23, by simpa using (hx3 i2).2 p2, by simpa using (hx3 i3).2 p3⟩
  · intro j
    rw [Fin.sum_univ_succAbove _ a]
    rcases Fin.eq_self_or_eq_succAbove b j with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, glue_ab, glue_b, z]
      field_simp; ring
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, glue_a, glue_old]
      have : ∀ i, L x i * N₁ x i j = l i * N i j - (if i = i1 then e x * N i1 j else 0) -
          if i = i0 then e x * (A j - N i1 j) else 0 := by
        intro i
        simp only [L, N₁]
        by_cases h1 : i = i1
        · subst h1; simp [h01.symm]; ring
        · by_cases h0 : i = i0
          · subst h0; simp [h01]; field_simp [p0.ne']
          · simp [h1, h0]
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hl]
      ring

/-- The step with `G2` for the rows of the old part. -/
lemma good_step {n k : ℕ} (M : Fin (n + 1) → Fin (k + 1) → ℝ) (hM : Inj M) (a : Fin (n + 1)) (b : Fin (k + 1))
    (hab : ∀ i j, M a b ≤ M i j) (N : Fin n → Fin k → ℝ) (hN : SameOrd (fun i j => M (a.succAbove i) (b.succAbove j)) N)
    (h : G2 N) : ∃ K, SameOrd M K ∧ G2 K := by
  classical
  -- extend `N` to the new row and column
  obtain ⟨g, hg, hgN⟩ : ∃ g : ℝ → ℝ, StrictMono g ∧ ∀ i j, g (M (a.succAbove i) (b.succAbove j)) = N i j := by
    let m : Fin n × Fin k → ℝ := fun x => M (a.succAbove x.1) (b.succAbove x.2)
    have mi : Function.Injective m := fun x y e => by
      have := hM (a₁ := (a.succAbove x.1, b.succAbove x.2)) (a₂ := (a.succAbove y.1, b.succAbove y.2)) e
      simpa [Prod.ext_iff] using this
    let f : ℝ → ℝ := Function.extend m (fun x => N x.1 x.2) 0
    have fm (x) : f (m x) = N x.1 x.2 := mi.extend_apply _ _ _
    obtain ⟨g, hg, h⟩ := exists_strictMono_ext (Finset.univ.image m) f (by
      intro x hx y hy hxy
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
      rw [fm, fm]; exact (hN _ _ _ _).1 hxy)
    exact ⟨g, hg, fun i j => by rw [h _ (by simp [m])]; exact fm (i, j)⟩
  have eM : M = glue a b (fun i j => M (a.succAbove i) (b.succAbove j)) (fun j => M a (b.succAbove j))
      (fun i => M (a.succAbove i) b) (M a b) := by
    ext i j
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove b j with rfl | ⟨j, rfl⟩ <;> simp
  let r : Rest n k → ℝ := rest (fun i j => M (a.succAbove i) (b.succAbove j)) (fun j => M a (b.succAbove j))
    (fun i => M (a.succAbove i) b)
  let pos : Rest n k → Fin (n + 1) × Fin (k + 1) :=
    Sum.elim (fun x => (a.succAbove x.1, b.succAbove x.2)) (Sum.elim (fun j => (a, b.succAbove j)) fun i => (a.succAbove i, b))
  have rp (x) : r x = M (pos x).1 (pos x).2 := by rcases x with x | x | x <;> rfl
  have posi : Function.Injective pos := by
    rintro (x | x | x) (y | y | y) h <;> simp [pos, Prod.ext_iff, Fin.succAbove_ne, (Fin.succAbove_ne _ _).symm] at h ⊢ <;> exact h
  have posn (x) : pos x ≠ (a, b) := by
    rcases x with x | x | x <;> simp [pos, Fin.succAbove_ne]
  have ri : Function.Injective r := fun x y e => posi (hM (by simpa only [rp] using e))
  have e2 (x) : rest N (fun j => g (M a (b.succAbove j))) (fun i => g (M (a.succAbove i) b)) x = g (r x) := by
    rcases x with x | x | x
    · exact (hgN _ _).symm
    · rfl
    · rfl
  obtain ⟨N', A', B', z', h1, h2, h3⟩ := step a b N (fun j => g (M a (b.succAbove j))) (fun i => g (M (a.succAbove i) b))
    (fun x y e => by rw [e2, e2] at e; exact ri (hg.injective e)) h
  refine ⟨_, ?_, h3⟩
  rw [eM]
  refine sameOrd_glue a b (fun x y => ?_) (fun x => ?_) h2
  · rw [← h1, e2, e2]; exact hg.lt_iff_lt.symm
  · change M a b < r x
    rw [rp]
    exact lt_of_le_of_ne (hab _ _) fun e => posn x (hM (a₁ := (a, b)) e).symm

theorem good_succ {n : ℕ} (ih : ∀ M : Fin n → Fin n → ℝ, Inj M → Good M) (M : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hM : Inj M) : Good M := by
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_min fun x : Fin (n + 1) × Fin (n + 1) => M x.1 x.2
  obtain ⟨N, hN, h | h⟩ := ih (fun i j => M (a.succAbove i) (b.succAbove j)) fun x y e => by
    have := hM (a₁ := (a.succAbove x.1, b.succAbove x.2)) (a₂ := (a.succAbove y.1, b.succAbove y.2)) e
    simpa [Prod.ext_iff] using this
  · obtain ⟨K, h1, h2⟩ := good_step M hM a b (fun i j => hab (i, j)) N hN h
    exact ⟨K, h1, .inl h2⟩
  · obtain ⟨K, h1, h2⟩ := good_step (tr M) (fun x y e => by
      have := hM (a₁ := (x.2, x.1)) (a₂ := (y.2, y.1)) e
      simp only [Prod.ext_iff] at this ⊢; exact this.symm) b a (fun i j => hab (j, i)) (tr N) hN.tr h
    exact ⟨tr K, h1.tr, .inr h2⟩

end RankedDistances.Proof
