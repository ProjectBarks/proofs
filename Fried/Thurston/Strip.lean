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

public import Mathlib

/-! A family of closed strips (cylinders) covering a space, each cut into rectangles laid out
along the strip, and the shear of every strip by one full turn. The construction is
independent of the way the space is glued. -/

@[expose] public section

namespace Fried.Thurston

open Set Function

/-- Strips covering `X`. Rectangle `q` occupies `[o q, o q + L q] × [0, T q]` of the strip
`lab q`, whose circumference is `C q`. -/
structure Strips (Q A X : Type) [TopologicalSpace X] where
  lab : Q → A
  o : Q → ℝ
  L : Q → ℝ
  T : Q → ℝ
  C : Q → ℝ
  f : Q → ℝ × ℝ → X
  L_pos : ∀ q, 0 < L q
  T_pos : ∀ q, 0 < T q
  o_nonneg : ∀ q, 0 ≤ o q
  le_C : ∀ q, o q + L q ≤ C q
  T_eq : ∀ q p, lab q = lab p → T q = T p
  C_eq : ∀ q p, lab q = lab p → C q = C p
  cover : ∀ q t, 0 ≤ t → t ≤ C q → ∃ p, lab p = lab q ∧ o p ≤ t ∧ t ≤ o p + L p
  agree : ∀ q p s t y, lab q = lab p → s ∈ Icc 0 (L q) → t ∈ Icc 0 (L p) → y ∈ Icc 0 (T q) →
    (o q + s = o p + t ∨ o q + s = o p + t + C q) → f q (s, y) = f p (t, y)
  cont : ∀ q, ContinuousOn (f q) (Icc 0 (L q) ×ˢ Icc 0 (T q))

namespace Strips

variable {Q A X : Type} [TopologicalSpace X] (S : Strips Q A X)

theorem C_pos (q : Q) : 0 < S.C q := by linarith [S.L_pos q, S.o_nonneg q, S.le_C q]

/-- `t` in strip coordinates is the point `s` of rectangle `p`. -/
def At (a : A) (t : ℝ) (p : Q) (s : ℝ) : Prop :=
  S.lab p = a ∧ s ∈ Icc 0 (S.L p) ∧ ∃ n : ℤ, t = S.o p + s + n * S.C p

theorem exists_at (q : Q) (t : ℝ) : ∃ ps : Q × ℝ, S.At (S.lab q) t ps.1 ps.2 := by
  have hC := S.C_pos q
  obtain ⟨p, hp, h1, h2⟩ := S.cover q (toIcoMod hC 0 t) (left_le_toIcoMod hC 0 t)
    (by simpa using (toIcoMod_lt_right hC 0 t).le)
  refine ⟨(p, toIcoMod hC 0 t - S.o p), hp, ⟨by simp; linarith, by simp; linarith⟩,
    toIcoDiv hC 0 t, ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul hC 0 t
  rw [zsmul_eq_mul] at this
  simp only [S.C_eq p q hp]
  linarith

/-- The developing map of the strip `a`. -/
noncomputable def dev (q : Q) (z : ℝ × ℝ) : X :=
  S.f (S.exists_at q z.1).choose.1 ((S.exists_at q z.1).choose.2, z.2)

theorem f_eq_of_at {a : A} {t : ℝ} {p p' : Q} {s s' y : ℝ} (h : S.At a t p s)
    (h' : S.At a t p' s') (hy : y ∈ Icc 0 (S.T p)) : S.f p (s, y) = S.f p' (s', y) := by
  obtain ⟨hl, hs, n, hn⟩ := h
  obtain ⟨hl', hs', n', hn'⟩ := h'
  have hlab : S.lab p = S.lab p' := hl.trans hl'.symm
  rw [← S.C_eq p p' hlab] at hn'
  have hC := S.C_pos p
  have a1 := S.o_nonneg p
  have a2 := S.le_C p
  have a3 := S.o_nonneg p'
  have a4 := S.le_C p'
  rw [← S.C_eq p p' hlab] at a4
  have key : S.o p + s - (S.o p' + s') = ((n' - n : ℤ) : ℝ) * S.C p := by
    push_cast; linarith
  have b1 : ((n' - n : ℤ) : ℝ) ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hC; linarith [hs.2, hs'.1]
  have b2 : -1 ≤ ((n' - n : ℤ) : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hC; linarith [hs.1, hs'.2]
  have c1 : n' - n ≤ 1 := by exact_mod_cast b1
  have c2 : -1 ≤ n' - n := by exact_mod_cast b2
  generalize n' - n = m at key c1 c2
  interval_cases m
  · exact (S.agree p' p s' s y hlab.symm hs' hs (S.T_eq p p' hlab ▸ hy)
      (Or.inr (by rw [← S.C_eq p p' hlab]; push_cast at key; linarith))).symm
  · exact S.agree p p' s s' y hlab hs hs' hy (Or.inl (by push_cast at key; linarith))
  · exact S.agree p p' s s' y hlab hs hs' hy (Or.inr (by push_cast at key; linarith))

theorem dev_eq {q p : Q} {t s y : ℝ} (h : S.At (S.lab q) t p s) (hy : y ∈ Icc 0 (S.T q)) :
    S.dev q (t, y) = S.f p (s, y) :=
  S.f_eq_of_at (S.exists_at q t).choose_spec h
    (S.T_eq q _ (S.exists_at q t).choose_spec.1.symm ▸ hy)

theorem dev_add (q : Q) {s y : ℝ} (n : ℤ) (hs : s ∈ Icc 0 (S.L q)) (hy : y ∈ Icc 0 (S.T q)) :
    S.dev q (S.o q + s + n * S.C q, y) = S.f q (s, y) :=
  S.dev_eq ⟨rfl, hs, n, rfl⟩ hy

theorem dev_self (q : Q) {s y : ℝ} (hs : s ∈ Icc 0 (S.L q)) (hy : y ∈ Icc 0 (S.T q)) :
    S.dev q (S.o q + s, y) = S.f q (s, y) :=
  S.dev_eq ⟨rfl, hs, 0, by simp⟩ hy

theorem dev_congr {q p : Q} (h : S.lab q = S.lab p) {t y : ℝ} (hy : y ∈ Icc 0 (S.T q)) :
    S.dev q (t, y) = S.dev p (t, y) :=
  S.f_eq_of_at (S.exists_at q t).choose_spec (Eq.mp (congrArg (fun a => S.At a t _ _) h.symm) (S.exists_at p t).choose_spec)
    (S.T_eq q _ (S.exists_at q t).choose_spec.1.symm ▸ hy)

theorem dev_period (q : Q) {t y : ℝ} (n : ℤ) (hy : y ∈ Icc 0 (S.T q)) :
    S.dev q (t + n * S.C q, y) = S.dev q (t, y) := by
  obtain ⟨hl, hs, m, hm⟩ := (S.exists_at q t).choose_spec
  refine S.dev_eq ⟨hl, hs, m + n, ?_⟩ hy
  rw [S.C_eq _ q hl] at hm ⊢
  push_cast; linarith

/-- The slab of the developed strip covered by the `n`-th copy of `p`. -/
def slab (p : Q) (n : ℤ) : Set (ℝ × ℝ) :=
  Icc (S.o p + n * S.C p) (S.o p + n * S.C p + S.L p) ×ˢ Icc 0 (S.T p)

theorem isClosed_slab (p : Q) (n : ℤ) : IsClosed (S.slab p n) :=
  isClosed_Icc.prod isClosed_Icc

theorem at_of_slab {q p : Q} {n : ℤ} (hl : S.lab p = S.lab q) {z : ℝ × ℝ}
    (hz : z ∈ S.slab p n) : S.At (S.lab q) z.1 p (z.1 - (S.o p + n * S.C p)) :=
  ⟨hl, ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, n, by ring⟩

theorem dev_slab {q p : Q} {n : ℤ} (hl : S.lab p = S.lab q) {z : ℝ × ℝ}
    (hz : z ∈ S.slab p n) : S.dev q z = S.f p (z.1 - (S.o p + n * S.C p), z.2) :=
  S.dev_eq (S.at_of_slab hl hz) (S.T_eq p q hl ▸ hz.2)

theorem cont_slab {q p : Q} {n : ℤ} (hl : S.lab p = S.lab q) :
    ContinuousOn (S.dev q) (S.slab p n) := by
  refine ((S.cont p).comp (f := fun z : ℝ × ℝ => (z.1 - (S.o p + n * S.C p), z.2))
    (by fun_prop) fun z hz => ⟨(S.at_of_slab hl hz).2.1, hz.2⟩).congr fun z hz => ?_
  exact S.dev_slab hl hz

/-- Continuity of the developing map on a bounded window. -/
theorem cont_dev [Finite Q] (q : Q) (N : ℕ) :
    ContinuousOn (S.dev q) (Icc (-(N : ℝ) * S.C q) (N * S.C q) ×ˢ Icc 0 (S.T q)) := by
  classical
  have := Fintype.ofFinite Q
  let I : Finset (Q × ℤ) :=
    (Finset.univ.filter fun p => S.lab p = S.lab q) ×ˢ Finset.Icc (-(N : ℤ)) N
  have hI : ∀ i ∈ I, S.lab i.1 = S.lab q := fun i hi => by simpa [I] using (Finset.mem_product.1 hi).1
  have hc : ContinuousOn (S.dev q) (⋃ i ∈ I, S.slab i.1 i.2) := by
    have : ∀ J : Finset (Q × ℤ), J ⊆ I → ContinuousOn (S.dev q) (⋃ i ∈ J, S.slab i.1 i.2) := by
      intro J
      induction J using Finset.induction_on with
      | empty => simp
      | insert i J _ ih =>
        intro hJ
        rw [Finset.set_biUnion_insert]
        exact (S.cont_slab (hI i (hJ (Finset.mem_insert_self _ _)))).union_of_isClosed
          (ih ((Finset.subset_insert _ _).trans hJ)) (S.isClosed_slab _ _)
          (isClosed_biUnion_finset fun i _ => S.isClosed_slab _ _)
    exact this I subset_rfl
  refine hc.mono fun z hz => ?_
  obtain ⟨⟨p, s⟩, hl, hs, n, hn⟩ := S.exists_at q z.1
  have hC := S.C_pos q
  have hn' := hn
  rw [S.C_eq p q hl] at hn'
  have a1 := S.o_nonneg p
  have a2 := S.le_C p
  rw [S.C_eq p q hl] at a2
  have b1 : (n : ℝ) ≤ N := le_of_mul_le_mul_right (by linarith [hz.1.2, hs.1]) hC
  have b2 : (-(N : ℝ) - 1) ≤ n := le_of_mul_le_mul_right (by linarith [hz.1.1, hs.2]) hC
  have c1 : n ≤ N := by exact_mod_cast b1
  have c2 : -(N : ℤ) - 1 ≤ n := by exact_mod_cast b2
  -- handle the boundary case n = -N-1 by shifting
  by_cases hlt : n < -(N : ℤ)
  · have hn1 : n = -(N : ℤ) - 1 := by omega
    have hz1 : z.1 = -(N : ℝ) * S.C q := by
      rw [hn1] at hn'; push_cast at hn'; linarith [hz.1.1, hs.2]
    obtain ⟨p', hp', d1, d2⟩ := S.cover q 0 le_rfl hC.le
    refine mem_iUnion₂.2 ⟨(p', -(N : ℤ)), ?_, ?_⟩
    · simp [I, hp']
    · refine ⟨⟨?_, ?_⟩, S.T_eq q p' hp'.symm ▸ hz.2⟩ <;> simp only [S.C_eq p' q hp'] <;>
        push_cast <;> linarith
  · refine mem_iUnion₂.2 ⟨(p, n), ?_, ?_⟩
    · simp only [I, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc]
      exact ⟨hl, by omega, c1⟩
    · exact ⟨⟨by simp only; linarith [hs.1], by simp only; linarith [hs.2]⟩,
        S.T_eq q p hl.symm ▸ hz.2⟩

/-- The shear of each strip by `k` full turns. -/
noncomputable def shear (k : ℤ) (q : Q) (z : ℝ × ℝ) : X :=
  S.dev q (S.o q + z.1 + k * S.C q * (z.2 / S.T q), z.2)

theorem cont_shear [Finite Q] (k : ℤ) (q : Q) :
    ContinuousOn (S.shear k q) (Icc 0 (S.L q) ×ˢ Icc 0 (S.T q)) := by
  refine (S.cont_dev q (k.natAbs + 1)).comp
    (f := fun z : ℝ × ℝ => (S.o q + z.1 + k * S.C q * (z.2 / S.T q), z.2)) (by fun_prop) ?_
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  have hC := S.C_pos q
  have h0 : 0 ≤ y / S.T q := div_nonneg hy.1 (S.T_pos q).le
  have h1 : y / S.T q ≤ 1 := (div_le_one (S.T_pos q)).2 hy.2
  have hk : |(k : ℝ)| = k.natAbs := by simp
  have hk1 : |(k : ℝ) * (y / S.T q)| ≤ k.natAbs := by
    rw [abs_mul, abs_of_nonneg h0, hk]
    exact mul_le_of_le_one_right (by positivity) h1
  obtain ⟨e1, e2⟩ := abs_le.1 hk1
  refine ⟨⟨?_, ?_⟩, hy⟩ <;> simp only <;> push_cast
  · nlinarith [S.o_nonneg q, hs.1]
  · nlinarith [S.le_C q, hs.2]

theorem shear_zero_side (k : ℤ) (q : Q) {s : ℝ} (hs : s ∈ Icc 0 (S.L q)) :
    S.shear k q (s, 0) = S.f q (s, 0) := by
  simpa [shear] using S.dev_self q hs ⟨le_rfl, (S.T_pos q).le⟩

theorem shear_top_side (k : ℤ) (q : Q) {s : ℝ} (hs : s ∈ Icc 0 (S.L q)) :
    S.shear k q (s, S.T q) = S.f q (s, S.T q) := by
  simpa [shear, (S.T_pos q).ne'] using S.dev_add q k hs ⟨(S.T_pos q).le, le_rfl⟩

/-- The shear respects identifications along the strip. -/
theorem shear_agree (k : ℤ) {q p : Q} {s t y : ℝ} (hl : S.lab q = S.lab p) (n : ℤ)
    (hn : S.o q + s = S.o p + t + n * S.C q) (hy : y ∈ Icc 0 (S.T q)) :
    S.shear k q (s, y) = S.shear k p (t, y) := by
  unfold shear
  rw [S.dev_congr hl hy, ← S.C_eq q p hl, ← S.T_eq q p hl, hn,
    ← S.dev_period p n (t := S.o p + t + k * S.C q * (y / S.T q)) (S.T_eq q p hl ▸ hy),
    ← S.C_eq q p hl]
  congr 2; ring

/-- A map of `X` induced by the shear by `k` acts on the developed strip by translation. -/
theorem map_dev {k : ℤ} {g : X → X}
    (hg : ∀ q z, z ∈ Icc 0 (S.L q) ×ˢ Icc 0 (S.T q) → g (S.f q z) = S.shear k q z)
    (q : Q) {t y : ℝ} (hy : y ∈ Icc 0 (S.T q)) :
    g (S.dev q (t, y)) = S.dev q (t + k * S.C q * (y / S.T q), y) := by
  obtain ⟨hl, hs, n, hn⟩ := (S.exists_at q t).choose_spec
  have hy' : y ∈ Icc 0 (S.T (S.exists_at q t).choose.1) := S.T_eq q _ hl.symm ▸ hy
  rw [S.dev_eq ⟨hl, hs, n, hn⟩ hy, hg _ (_, y) ⟨hs, hy'⟩]
  unfold shear
  rw [S.dev_congr hl hy', ← S.T_eq q _ hl.symm, S.C_eq _ q hl,
    ← S.dev_period q n (t := S.o _ + _ + k * S.C q * (y / S.T q)) hy]
  rw [S.C_eq _ q hl] at hn
  congr 2
  simp only
  linarith

end Strips

end Fried.Thurston
