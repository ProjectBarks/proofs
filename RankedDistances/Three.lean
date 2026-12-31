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
# Three points in each group

Every `3 × 3` order is realizable in the plane (`realizable_three`). A search over initial segments
of the order, evaluated by the kernel, shows that one of two constructions always applies.
-/

@[expose] public section

namespace RankedDistances.Proof

open Finset

namespace Three

/-- The first-order lemma, repeated for this namespace. -/
theorem realizable_of_first_order {ι κ E : Type*} [Finite ι] [Finite κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hE : Module.finrank ℝ E = d) {M : ι → κ → ℝ} (hM : Inj M) (P P' : ι → E)
    (Q Q' : κ → E) (c : ℝ) (h0 : ∀ i j, ‖P i - Q j‖ ^ 2 = c) (h1 : ∀ i j, inner ℝ (P i - Q j) (P' i - Q' j) = M i j) :
    Realizable d M := by
  subst hE
  have key : ∀ (e : ℝ) i j, ‖(P i + e • P' i) - (Q j + e • Q' j)‖ ^ 2
      = c + 2 * e * M i j + e ^ 2 * ‖P' i - Q' j‖ ^ 2 := by
    intro e i j
    have h : (P i + e • P' i) - (Q j + e • Q' j) = (P i - Q j) + e • (P' i - Q' j) := by
      rw [smul_sub]; abel
    rw [h, norm_add_sq_real, inner_smul_right, norm_smul, h0, h1, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have ev : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ (x y : ι × κ), M x.1 x.2 < M y.1 y.2 →
      c + 2 * e * M x.1 x.2 + e ^ 2 * ‖P' x.1 - Q' x.2‖ ^ 2
        < c + 2 * e * M y.1 y.2 + e ^ 2 * ‖P' y.1 - Q' y.2‖ ^ 2 := by
    rw [Filter.eventually_all]; intro x
    rw [Filter.eventually_all]; intro y
    by_cases hxy : M x.1 x.2 < M y.1 y.2
    · have hcont : Continuous (fun e : ℝ => 2 * (M y.1 y.2 - M x.1 x.2)
          + e * (‖P' y.1 - Q' y.2‖ ^ 2 - ‖P' x.1 - Q' x.2‖ ^ 2)) := by fun_prop
      have hpos : ∀ᶠ e in nhds (0 : ℝ), 0 < 2 * (M y.1 y.2 - M x.1 x.2)
          + e * (‖P' y.1 - Q' y.2‖ ^ 2 - ‖P' x.1 - Q' x.2‖ ^ 2) :=
        hcont.continuousAt.eventually (lt_mem_nhds (by simp; linarith))
      filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with e he he0 _
      have he0' : (0 : ℝ) < e := he0
      nlinarith [mul_pos he0' he]
    · exact Filter.Eventually.of_forall fun e h => absurd h hxy
  obtain ⟨e, he⟩ := ev.exists
  let Φ := (stdOrthonormalBasis ℝ E).repr
  have hd : ∀ i j, dist (Φ (P i + e • P' i)) (Φ (Q j + e • Q' j)) ^ 2
      = c + 2 * e * M i j + e ^ 2 * ‖P' i - Q' j‖ ^ 2 := by
    intro i j
    rw [LinearIsometryEquiv.dist_map, dist_eq_norm, key]
  have hlt : ∀ i j k l, M i j < M k l →
      dist (Φ (P i + e • P' i)) (Φ (Q j + e • Q' j)) < dist (Φ (P k + e • P' k)) (Φ (Q l + e • Q' l)) := by
    intro i j k l h
    have h2 := he (i, j) (k, l) h
    rw [← hd, ← hd] at h2
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg h2
  refine ⟨fun i => Φ (P i + e • P' i), fun j => Φ (Q j + e • Q' j), ?_⟩
  intro i j k l
  constructor
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.mp hn) with h' | h'
    · exact lt_asymm h (hlt _ _ _ _ h')
    · have h3 := hM (a₁ := (k, l)) (a₂ := (i, j)) h'
      rw [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact lt_irrefl _ h
  · exact hlt i j k l

/-- A matrix whose order is implied by that of `M`, and injective `M`, give the same order. -/
lemma realizable_of_mono {ι κ : Type*} {d : ℕ} {M N : ι → κ → ℝ} (hM : Inj M)
    (h : ∀ i j k l, M i j < M k l → N i j < N k l) (hN : Realizable d N) : Realizable d M := by
  obtain ⟨p, q, hp⟩ := hN
  refine ⟨p, q, fun i j k l => (hp i j k l).trans ⟨fun hn => ?_, h i j k l⟩⟩
  rcases lt_trichotomy (M i j) (M k l) with g | g | g
  · exact g
  · have := @hM (i, j) (k, l) g
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2] at hn
    exact absurd hn (lt_irrefl _)
  · exact absurd hn (h _ _ _ _ g).not_gt

lemma inj_of_mono {ι κ : Type*} {M N : ι → κ → ℝ} (hM : Inj M) (h : ∀ i j k l, M i j < M k l → N i j < N k l) : Inj N := by
  intro a b hab
  by_contra ne
  rcases lt_or_gt_of_ne (hM.ne ne) with g | g
  · exact (h _ _ _ _ g).ne hab
  · exact (h _ _ _ _ g).ne hab.symm

lemma realizable_tr {ι κ : Type*} {d : ℕ} {M : ι → κ → ℝ} (h : Realizable d fun j i => M i j) : Realizable d M := by
  obtain ⟨p, q, hp⟩ := h
  exact ⟨q, p, fun i j k l => by rw [dist_comm (q i), dist_comm (q k)]; exact hp j i l k⟩

lemma realizable_perm {ι κ : Type*} {d : ℕ} {M : ι → κ → ℝ} (σ : Equiv.Perm ι) (τ : Equiv.Perm κ)
    (h : Realizable d fun i j => M (σ i) (τ j)) : Realizable d M := by
  obtain ⟨p, q, hp⟩ := h
  exact ⟨p ∘ σ.symm, q ∘ τ.symm, fun i j k l => by simpa using hp (σ.symm i) (τ.symm j) (σ.symm k) (τ.symm l)⟩

/-- The construction for a minor with `N 0 0 + N 1 1 = N 0 1 + N 1 0`. -/
lemma realizable_of_minor {N : Fin 3 → Fin 3 → ℝ} (hN : Inj N) (h : N 0 0 + N 1 1 = N 0 1 + N 1 0) : Realizable 2 N := by
  let A : Fin 3 → ℝ := ![N 0 0, N 1 0, 0]
  let B : Fin 3 → ℝ := ![N 0 2, N 1 2, N 2 2]
  let C : Fin 3 → ℝ := ![0, N 0 1 - N 0 0, 0]
  let D : Fin 3 → ℝ := ![N 2 0, N 2 1, 0]
  let u : Fin 3 → ℝ := ![1, 1, -1]
  refine realizable_of_first_order (E := EuclideanSpace ℝ (Fin 2)) (by simp) hN (fun i => !₂[u i, 0])
    (fun i => !₂[u i * ((A i + B i) / 2), (B i - A i) / 2]) (fun j => !₂[0, u j])
    (fun j => !₂[(D j - C j) / 2, u j * ((C j + D j) / 2)]) 2 ?_ ?_
  · intro i j
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;> norm_num [u, Fin.sum_univ_two]
  · intro i j
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    fin_cases i <;> fin_cases j <;> simp [u, A, B, C, D] <;> linarith

/-- The largest and the smallest cell of a minor are opposite. -/
lemma realizable_of_extreme {M : Fin 3 → Fin 3 → ℝ} (hM : Inj M) (h1 : M 0 1 < M 0 0) (h2 : M 1 0 < M 0 0)
    (h3 : M 1 1 < M 0 1) (h4 : M 1 1 < M 1 0) : Realizable 2 M := by
  set b := max (M 0 1) (M 1 0) with hb
  have b0 : b < M 0 0 := max_lt h1 h2
  have b1 : b < M 0 1 + M 1 0 - M 1 1 := max_lt (by linarith) (by linarith)
  let r := (M 0 1 + M 1 0 - M 1 1 - b) / (M 0 0 - b)
  have r0 : 0 < r := div_pos (by linarith) (by linarith)
  let f : ℝ → ℝ := fun x => if x ≤ b then x else b + r * (x - b)
  have f_lt : ∀ x y, x < y → f x < f y := by
    intro x y hxy
    simp only [f]
    split_ifs with g1 g2 g2
    · exact hxy
    · nlinarith [mul_pos r0 (sub_pos.2 (not_le.1 g2))]
    · linarith
    · nlinarith [mul_pos r0 (sub_pos.2 hxy)]
  have mono : ∀ i j k l, M i j < M k l → f (M i j) < f (M k l) := fun _ _ _ _ => f_lt _ _
  refine realizable_of_mono (N := fun i j => f (M i j)) hM mono (realizable_of_minor (inj_of_mono hM mono) ?_)
  have e0 : f (M 0 0) = M 0 1 + M 1 0 - M 1 1 := by
    simp only [f, ite_eq_right (not_le.2 b0), r]
    rw [div_mul_cancel₀ _ (by linarith)]; ring
  have e1 : f (M 0 1) = M 0 1 := ite_eq_left (le_max_left _ _)
  have e2 : f (M 1 0) = M 1 0 := ite_eq_left (le_max_right _ _)
  have e3 : f (M 1 1) = M 1 1 := ite_eq_left (h3.le.trans (le_max_left _ _))
  simp only [e0, e1, e2, e3]; ring

lemma realizable_of_extreme' {M : Fin 3 → Fin 3 → ℝ} (hM : Inj M) (i j k l : Fin 3) (h1 : M i l < M i j)
    (h2 : M k j < M i j) (h3 : M k l < M i l) (h4 : M k l < M k j) : Realizable 2 M := by
  have ex : ∀ i k : Fin 3, i ≠ k → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = k := by decide
  obtain ⟨σ, s0, s1⟩ := ex i k (by rintro rfl; exact absurd h2 (lt_irrefl _))
  obtain ⟨τ, t0, t1⟩ := ex j l (by rintro rfl; exact absurd h1 (lt_irrefl _))
  refine realizable_perm σ τ (realizable_of_extreme ?_ ?_ ?_ ?_ ?_)
  · intro a b hab
    have := @hM (σ a.1, τ a.2) (σ b.1, τ b.2) hab
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2
  all_goals simpa [s0, s1, t0, t1]

/-- The relation between the columns of `N`, up to the common value. -/
def L (N : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(N 1 1 - N 1 0) * (N 2 2 - N 2 0) - (N 2 1 - N 2 0) * (N 1 2 - N 1 0),
    (N 2 1 - N 2 0) * (N 0 2 - N 0 0) - (N 0 1 - N 0 0) * (N 2 2 - N 2 0),
    (N 0 1 - N 0 0) * (N 1 2 - N 1 0) - (N 1 1 - N 1 0) * (N 0 2 - N 0 0)]

/-- The triangle property: each `|L N i|` is less than the sum of the other two. -/
def Tri (N : Fin 3 → Fin 3 → ℝ) : Prop :=
  |L N 0| < |L N 1| + |L N 2| ∧ |L N 1| < |L N 0| + |L N 2| ∧ |L N 2| < |L N 0| + |L N 1|

/-- The triangle construction: unit vectors `p i` of the plane with `∑ l i • p i = 0`, and all `q j` near zero. -/
lemma realizable_of_tri {N : Fin 3 → Fin 3 → ℝ} (hN : Inj N) (h : Tri N) : Realizable 2 N := by
  obtain ⟨h0, h1, h2⟩ := h
  have e0 : L N 0 * N 0 0 + L N 1 * N 1 0 + L N 2 * N 2 0 = L N 0 * N 0 1 + L N 1 * N 1 1 + L N 2 * N 2 1 := by simp [L]; ring
  have e1 : L N 0 * N 0 0 + L N 1 * N 1 0 + L N 2 * N 2 0 = L N 0 * N 0 2 + L N 1 * N 1 2 + L N 2 * N 2 2 := by simp [L]; ring
  generalize L N 0 = a at *
  generalize L N 1 = b at *
  generalize L N 2 = c at *
  have a0 : a ≠ 0 := by rintro rfl; simp at *; linarith
  have b0 : b ≠ 0 := by rintro rfl; simp at *; linarith
  have c0 : c ≠ 0 := by rintro rfl; simp at *; linarith
  set x := (c ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) with hx
  have ex : 2 * a * b * x = c ^ 2 - a ^ 2 - b ^ 2 := by rw [hx]; field_simp
  have x1 : 0 < 1 - x ^ 2 := by
    have her : 0 < 4 * a ^ 2 * b ^ 2 - (c ^ 2 - a ^ 2 - b ^ 2) ^ 2 := by
      have k : 4 * a ^ 2 * b ^ 2 - (c ^ 2 - a ^ 2 - b ^ 2) ^ 2 =
          (|a| + |b| + |c|) * ((|a| + |b| - |c|) * ((|a| + |c| - |b|) * (|b| + |c| - |a|))) := by
        rw [← sq_abs a, ← sq_abs b, ← sq_abs c]; ring
      rw [k]
      have := abs_pos.2 a0
      have := abs_pos.2 b0
      have := abs_pos.2 c0
      exact mul_pos (by linarith) (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))
    have ab : 0 < 4 * a ^ 2 * b ^ 2 := by positivity
    have : (1 - x ^ 2) * (4 * a ^ 2 * b ^ 2) = 4 * a ^ 2 * b ^ 2 - (c ^ 2 - a ^ 2 - b ^ 2) ^ 2 := by rw [← ex]; ring
    by_contra hn
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) ab.le]
  set y := √(1 - x ^ 2) with hy
  have y2 : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt x1.le
  have y0 : y ≠ 0 := (Real.sqrt_pos.2 x1).ne'
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[x, y], !₂[-(a + b * x) / c, -(b * y) / c]]
  let r : Fin 3 → ℝ := ![0, 0, (a * N 0 0 + b * N 1 0 + c * N 2 0) / c]
  refine realizable_of_first_order (E := EuclideanSpace ℝ (Fin 2)) (by simp) hN p (fun i => r i • p i) (fun _ => 0)
    (fun j => !₂[-N 0 j, (x * N 0 j - N 1 j) / y]) 1 ?_ ?_
  · intro i j
    rw [sub_zero, EuclideanSpace.norm_sq_eq]
    fin_cases i
    · simp [p, Fin.sum_univ_two]
    · simp [p, Fin.sum_univ_two, y2]
    · simp only [p, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      field_simp
      linear_combination b ^ 2 * y2 + ex
  · intro i j
    have key : a * N 0 0 + b * N 1 0 + c * N 2 0 = a * N 0 j + b * N 1 j + c * N 2 j := by
      fin_cases j
      · rfl
      · exact e0
      · exact e1
    rw [sub_zero]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    fin_cases i
    · simp [p, r]
    · simp [p, r]; field_simp; ring
    · simp only [p, r, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val]
      rw [key]
      field_simp
      linear_combination (a * N 0 j + b * N 1 j + c * N 2 j) * (b ^ 2 * y2 + ex)

/-- It is enough to have the triangle property for a matrix that is weakly increasing along the order of `M`. -/
lemma realizable_of_weak {M W : Fin 3 → Fin 3 → ℝ} (hM : Inj M) (h : ∀ i j k l, M i j < M k l → W i j ≤ W k l) (t : Tri W) :
    Realizable 2 M := by
  let N : ℝ → Fin 3 → Fin 3 → ℝ := fun e i j => W i j + e * M i j
  have N0 : N 0 = W := by funext i j; simp [N]
  have c (i : Fin 3) : Continuous fun e => |L (N e) i| := by
    fin_cases i <;> simp only [L, N] <;> simp <;> fun_prop
  have ev : ∀ᶠ e in nhds (0 : ℝ), Tri (N e) := by
    rw [← N0] at t
    exact ((c 0).continuousAt.eventually_lt ((c 1).add (c 2)).continuousAt t.1).and
      (((c 1).continuousAt.eventually_lt ((c 0).add (c 2)).continuousAt t.2.1).and
        ((c 2).continuousAt.eventually_lt ((c 0).add (c 1)).continuousAt t.2.2))
  obtain ⟨e, he, e0⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have mono : ∀ i j k l, M i j < M k l → N e i j < N e k l := fun i j k l g =>
    add_lt_add_of_le_of_lt (h i j k l g) (mul_lt_mul_of_pos_left g e0)
  exact realizable_of_mono hM mono (realizable_of_tri (inj_of_mono hM mono) he)

/-- The place of cell `c` in a table of nine hexadecimal digits. The largest cell has place `0`, and so on. Digit `9` means
that the place is not yet known. -/
def pl (t c : ℕ) : ℕ := Nat.land (Nat.shiftRight t (4 * c)) 15

/-- The cells `(i,j), (i,l), (k,j), (k,l)` of all `2 × 2` minors, the cell `(i,j)` is number `3 i + j`. -/
def quads : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 3, 4), (0, 2, 3, 5), (0, 1, 6, 7), (0, 2, 6, 8), (1, 0, 4, 3), (1, 2, 4, 5), (1, 0, 7, 6), (1, 2, 7,
    8), (2, 0, 5, 3), (2, 1, 5, 4), (2, 0, 8, 6), (2, 1, 8, 7), (3, 4, 0, 1), (3, 5, 0, 2), (3, 4, 6, 7), (3, 5,
    6, 8), (4, 3, 1, 0), (4, 5, 1, 2), (4, 3, 7, 6), (4, 5, 7, 8), (5, 3, 2, 0), (5, 4, 2, 1), (5, 3, 8, 6), (5,
    4, 8, 7), (6, 7, 0, 1), (6, 8, 0, 2), (6, 7, 3, 4), (6, 8, 3, 5), (7, 6, 1, 0), (7, 8, 1, 2), (7, 6, 4, 3),
    (7, 8, 4, 5), (8, 6, 2, 0), (8, 7, 2, 1), (8, 6, 5, 3), (8, 7, 5, 4)]

/-- The list decides that the largest and the smallest cell of a minor are opposite. -/
def leafF (R : ℕ → ℕ) : Bool := quads.any fun (x, y, y', z) =>
  Nat.blt (R x) (R y) && (Nat.blt (R x) (R y') && (Nat.blt (R y) (R z) && Nat.blt (R y') (R z)))

def l0 (w : ℕ → ℤ) : ℤ := (w 4 - w 3) * (w 8 - w 6) - (w 7 - w 6) * (w 5 - w 3)
def l1 (w : ℕ → ℤ) : ℤ := (w 7 - w 6) * (w 2 - w 0) - (w 1 - w 0) * (w 8 - w 6)
def l2 (w : ℕ → ℤ) : ℤ := (w 1 - w 0) * (w 5 - w 3) - (w 4 - w 3) * (w 2 - w 0)

def tri (w : ℕ → ℤ) : Bool :=
  Nat.blt (l0 w).natAbs ((l1 w).natAbs + (l2 w).natAbs) && (Nat.blt (l1 w).natAbs ((l0 w).natAbs + (l2 w).natAbs) &&
    Nat.blt (l2 w).natAbs ((l0 w).natAbs + (l1 w).natAbs))

/-- A matrix that is constant on the cells between two places of the list. -/
def wt (R : ℕ → ℕ) (n s : ℕ) (x : ℤ) (c : ℕ) : ℤ := cond (Nat.blt (R c) s) x 0 + cond (Nat.blt (R c) n) 1 0

def leafW (R : ℕ → ℕ) (n : ℕ) : Bool := (List.range n).any fun s => [1, 2].any fun x =>
  tri (wt R n s x) || tri fun c => wt R n s x (3 * (c % 3) + c / 3)

/-- The table with cell `c` put at place `n`. -/
def put (t n c : ℕ) : ℕ := t - (9 - n) * 16 ^ c

/-- The places `0, …, n - 1` are known. Either they decide the case, or every choice of the next cell does. -/
def check : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, n, t => leafF (pl t) || ((Nat.blt 2 n && leafW (pl t) n) || (Nat.blt n 9 &&
      (((List.range 9).any fun a => Nat.beq (pl t a) 9) && (List.range 9).all fun c => Nat.blt (pl t c) 9 || (((List.range 9).all fun a =>
        Nat.beq (pl (put t n c) a) (cond (Nat.beq a c) n (pl t a))) && check f (n + 1) (put t n c)))))

theorem check_all : check 8 1 0x999999990 = true := by decide +kernel

/-- The entry with number `c`. -/
def ent (M : Fin 3 → Fin 3 → ℝ) (c : ℕ) : ℝ := M (Fin.ofNat 3 (c / 3)) (Fin.ofNat 3 c)

/-- The table `R` is correct for `M`: a cell with a smaller place has a larger entry. -/
def Ok (M : Fin 3 → Fin 3 → ℝ) (R : ℕ → ℕ) : Prop := ∀ a < 9, ∀ b < 9, R b < R a → ent M a < ent M b

lemma ent_cell (M : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ent M (3 * i + j) = M i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma leafF_sound {M : Fin 3 → Fin 3 → ℝ} (hM : Inj M) {R : ℕ → ℕ} (hR : Ok M R) (h : leafF R = true) : Realizable 2 M := by
  obtain ⟨⟨x, y, y', z⟩, hq, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  have all : ∀ q ∈ quads, ∃ i j k l : Fin 3, q = (3 * i.1 + j.1, 3 * i.1 + l.1, 3 * k.1 + j.1, 3 * k.1 + l.1) := by decide +kernel
  obtain ⟨i, j, k, l, e⟩ := all _ hq
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine realizable_of_extreme' hM i j k l ?_ ?_ ?_ ?_
  · simpa only [ent_cell] using hR _ (by omega) _ (by omega) h1
  · simpa only [ent_cell] using hR _ (by omega) _ (by omega) h2
  · simpa only [ent_cell] using hR _ (by omega) _ (by omega) h3
  · simpa only [ent_cell] using hR _ (by omega) _ (by omega) h4

lemma tri_sound {w : ℕ → ℤ} (h : tri w = true) : Tri fun i j => (w (3 * i.1 + j.1) : ℝ) := by
  simp only [tri, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have c (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have e0 : L (fun i j => (w (3 * i.1 + j.1) : ℝ)) 0 = ((l0 w : ℤ) : ℝ) := by simp [L, l0]
  have e1 : L (fun i j => (w (3 * i.1 + j.1) : ℝ)) 1 = ((l1 w : ℤ) : ℝ) := by simp [L, l1]
  have e2 : L (fun i j => (w (3 * i.1 + j.1) : ℝ)) 2 = ((l2 w : ℤ) : ℝ) := by simp [L, l2]
  rw [Tri, e0, e1, e2, c, c, c]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma tri_sound' {w : ℕ → ℤ} (h : tri w = true) {W : Fin 3 → Fin 3 → ℝ} (e : ∀ i j, W i j = (w (3 * i.1 + j.1) : ℝ)) : Tri W := by
  have : W = fun i j => (w (3 * i.1 + j.1) : ℝ) := by funext i j; exact e i j
  rw [this]; exact tri_sound h

lemma beq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases g : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true g) h

lemma wt_mono {M : Fin 3 → Fin 3 → ℝ} {R : ℕ → ℕ} (hR : Ok M R) (n s : ℕ) {x : ℤ} (hx : 0 ≤ x) (i j k l : Fin 3)
    (h : M i j < M k l) : wt R n s x (3 * i.1 + j.1) ≤ wt R n s x (3 * k.1 + l.1) := by
  have le : R (3 * k.1 + l.1) ≤ R (3 * i.1 + j.1) := by
    by_contra hn
    have := hR _ (by omega) _ (by omega) (not_le.1 hn)
    rw [ent_cell, ent_cell] at this
    exact absurd h this.not_gt
  have one {m : ℕ} {y : ℤ} (hy : 0 ≤ y) : cond (Nat.blt (R (3 * i.1 + j.1)) m) y 0 ≤ cond (Nat.blt (R (3 * k.1 + l.1)) m) y 0 := by
    cases h1 : Nat.blt (R (3 * i.1 + j.1)) m
    · cases Nat.blt (R (3 * k.1 + l.1)) m <;> simp [hy]
    · rw [Nat.blt_eq] at h1
      have h2 : Nat.blt (R (3 * k.1 + l.1)) m = true := by rw [Nat.blt_eq]; exact le.trans_lt h1
      rw [h2]
  exact add_le_add (one hx) (one (by norm_num))

lemma leafW_sound {M : Fin 3 → Fin 3 → ℝ} (hM : Inj M) {R : ℕ → ℕ} (hR : Ok M R) {n : ℕ} (h : leafW R n = true) :
    Realizable 2 M := by
  obtain ⟨s, -, h⟩ := List.any_eq_true.1 h
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  have x0 : 0 ≤ x := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · refine realizable_of_weak (W := fun i j => ((wt R n s x (3 * i.1 + j.1) : ℤ) : ℝ)) hM (fun i j k l g => ?_) (tri_sound h)
    exact Int.cast_le.2 (wt_mono hR n s x0 i j k l g)
  · refine realizable_tr (realizable_of_weak (W := fun i j => ((wt R n s x (3 * j.1 + i.1) : ℤ) : ℝ)) ?_
      (fun i j k l g => Int.cast_le.2 (wt_mono hR n s x0 j i l k g)) ?_)
    · intro a b hab
      have := @hM (a.2, a.1) (b.2, b.1) hab
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.2 this.1
    · refine tri_sound' (w := fun c => wt R n s x (3 * (c % 3) + c / 3)) h fun i j => ?_
      have : 3 * ((3 * i.1 + j.1) % 3) + (3 * i.1 + j.1) / 3 = 3 * j.1 + i.1 := by omega
      simp only [this]

lemma check_sound {M : Fin 3 → Fin 3 → ℝ} (hM : Inj M) : ∀ (f n t : ℕ), Ok M (pl t) → (∀ a < 9, pl t a < n ∨ pl t a = 9) →
    check f n t = true → Realizable 2 M := by
  intro f
  induction f with
  | zero => intro n t _ _ h; simp [check] at h
  | succ f ih =>
    intro n t hR hn h
    simp only [check, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.any_eq_true, List.mem_range] at h
    rcases h with h | ⟨-, h⟩ | ⟨n9, hf, h⟩
    · exact leafF_sound hM hR h
    · exact leafW_sound hM hR h
    · obtain ⟨c, hc, mx⟩ := ((Finset.range 9).filter fun a => pl t a = 9).exists_max_image (ent M) (by
        obtain ⟨a, ha, h9⟩ := hf
        exact ⟨a, by simp [ha, Nat.eq_of_beq_eq_true h9]⟩)
      simp only [Finset.mem_filter, Finset.mem_range] at hc mx
      rcases h c hc.1 with h | ⟨hp', h⟩
      · omega
      have hp : ∀ a < 9, pl (put t n c) a = cond (Nat.beq a c) n (pl t a) := fun a ha => Nat.eq_of_beq_eq_true (hp' a ha)
      have ne {a b : ℕ} (ha : a < 9) (hb : b < 9) (hab : a ≠ b) : ent M a ≠ ent M b := by
        intro e
        have := @hM (Fin.ofNat 3 (a / 3), Fin.ofNat 3 a) (Fin.ofNat 3 (b / 3), Fin.ofNat 3 b) e
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at this
        omega
      have ok : Ok M (pl (put t n c)) := by
        intro a ha b hb hab
        rw [hp a ha, hp b hb] at hab
        by_cases ac : a = c
        · subst ac
          by_cases bc : b = a
          · subst bc; simp at hab
          · have e1 : Nat.beq a a = true := by simp
            have e2 : Nat.beq b a = false := beq_ne bc
            simp only [e1, e2, Bool.cond_true, Bool.cond_false] at hab
            exact hR a ha b hb (by omega)
        · have e1 : Nat.beq a c = false := beq_ne ac
          by_cases bc : b = c
          · subst bc
            have e2 : Nat.beq b b = true := by simp
            simp only [e1, e2, Bool.cond_true, Bool.cond_false] at hab
            have a9 : pl t a = 9 := by rcases hn a ha with g | g <;> omega
            exact lt_of_le_of_ne (mx a ⟨ha, a9⟩) (ne ha hb ac)
          · have e2 : Nat.beq b c = false := beq_ne bc
            simp only [e1, e2, Bool.cond_false] at hab
            exact hR a ha b hb hab
      refine ih (n + 1) _ ok ?_ h
      intro a ha
      rw [hp a ha]
      cases Nat.beq a c
      · rcases hn a ha with g | g
        · left; simp only [Bool.cond_false]; omega
        · right; simpa using g
      · left; simp

theorem realizable_three_aux (M : Fin 3 → Fin 3 → ℝ) (hM : Inj M) : Realizable 2 M := by
  obtain ⟨⟨i, j⟩, -, mx⟩ := (Finset.univ : Finset (Fin 3 × Fin 3)).exists_max_image (fun x => M x.1 x.2) Finset.univ_nonempty
  refine realizable_perm (Equiv.swap 0 i) (Equiv.swap 0 j) ?_
  have inj : Inj fun a b => M (Equiv.swap 0 i a) (Equiv.swap 0 j b) := by
    intro a b hab
    have := @hM (Equiv.swap 0 i a.1, Equiv.swap 0 j a.2) (Equiv.swap 0 i b.1, Equiv.swap 0 j b.2) hab
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2
  have pl0 : ∀ a < 9, pl 0x999999990 a = if a = 0 then 0 else 9 := by decide +kernel
  refine check_sound inj 8 1 0x999999990 ?_ ?_ check_all
  · intro a ha b hb hab
    rw [pl0 a ha, pl0 b hb] at hab
    have b0 : b = 0 := by by_contra g; rw [ite_eq_right g] at hab; split_ifs at hab <;> omega
    have a0 : a ≠ 0 := by rintro rfl; simp at hab
    subst b0
    refine lt_of_le_of_ne ?_ fun e => ?_
    · simpa [ent] using mx (Equiv.swap 0 i (Fin.ofNat 3 (a / 3)), Equiv.swap 0 j (Fin.ofNat 3 a)) (Finset.mem_univ _)
    · have := @inj (Fin.ofNat 3 (a / 3), Fin.ofNat 3 a) (Fin.ofNat 3 (0 / 3), Fin.ofNat 3 0) e
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at this
      omega
  · intro a ha
    rw [pl0 a ha]
    split_ifs <;> simp

end Three

/-- Three points and three points in the plane. -/
theorem realizable_three (M : Fin 3 → Fin 3 → ℝ) (hM : Inj M) : Realizable 2 M := Three.realizable_three_aux M hM

end RankedDistances.Proof
