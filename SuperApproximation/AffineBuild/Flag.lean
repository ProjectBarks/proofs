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

public import SuperApproximation.Perfect.Lattices
public import TauCeti.LinearAlgebra.Trace.Nilpotent

/-!
# Semisimplification of a perfect Lie algebra of matrices

A composition series of `ℚ^d` under a Lie algebra `L` gives a linear map `δ`, multiplicative
on the algebra `T` of matrices preserving the series, whose kernel is nilpotent. If `L` is
perfect, `δ L` has no nonzero abelian ideal.
-/

@[expose] public section

set_option linter.all false

open Module Shared Finset Matrix
open ModelSetup.PO

namespace ModelSetup.AB

noncomputable section

variable {d : ℕ}

/-! ### Nilpotency -/

theorem nil_of_trace {x : QMat d} (h : ∀ k : ℕ, (x ^ k * x).trace = 0) : IsNilpotent x := by
  have : IsNilpotent (Matrix.toLinAlgEquiv' x) :=
    LinearMap.isNilpotent_iff_forall_trace_pow_eq_zero.2 fun k hk => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [← map_pow, pow_succ]
      exact (Matrix.trace_toLin'_eq _).trans (h k)
  obtain ⟨k, hk⟩ := this
  refine ⟨k, Matrix.toLinAlgEquiv'.injective ?_⟩
  rw [map_pow, map_zero, hk]

/-- `tr (c [x, y]) = 0` if `c` commutes with `x`. -/
theorem trace_mul_bq {c x : QMat d} (y : QMat d) (h : c * x = x * c) : (c * bq x y).trace = 0 := by
  rw [mul_sub, trace_sub, ← mul_assoc, h, mul_assoc, trace_mul_comm x, mul_assoc, sub_self]

/-- Jacobson's lemma: `[x, y]` is nilpotent if it commutes with `x`. -/
theorem nil_bq {x y : QMat d} (h : bq x y * x = x * bq x y) : IsNilpotent (bq x y) :=
  nil_of_trace fun k => trace_mul_bq y ((Commute.pow_left h k).eq)

/-! ### Minimal subspaces -/

theorem exists_min {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : Submodule ℚ V → Prop} (h : ∃ W, P W) : ∃ W, P W ∧ ∀ U, P U → U ≤ W → U = W := by
  obtain ⟨W, hW, hm⟩ := (wellFounded_lt (α := Submodule ℚ V)).has_min {W | P W} h
  exact ⟨W, hW, fun U hU hle => by_contra fun hn => hm U hU (lt_of_le_of_ne hle hn)⟩

/-! ### Corners -/

/-- The range of a matrix. -/
def rg (e : QMat d) : Submodule ℚ (QVec d) := LinearMap.range e.mulVecLin

theorem mem_rg {e : QMat d} (he : e * e = e) {v : QVec d} : v ∈ rg e ↔ e *ᵥ v = v :=
  ⟨by rintro ⟨w, rfl⟩; change e *ᵥ e *ᵥ w = e *ᵥ w; rw [mulVec_mulVec, he], fun h => ⟨v, h⟩⟩

theorem mv_mem_rg (e : QMat d) (v : QVec d) : e *ᵥ v ∈ rg e := ⟨v, rfl⟩

theorem mat_ext' {a b : QMat d} (h : ∀ v, a *ᵥ v = b *ᵥ v) : a = b :=
  Matrix.toLin'.injective (LinearMap.ext h)

/-- `U` is stable under `e x` for `x ∈ L`. -/
def Stb (L : Set (QMat d)) (e : QMat d) (U : Submodule ℚ (QVec d)) : Prop :=
  ∀ x ∈ L, ∀ v ∈ U, (e * x) *ᵥ v ∈ U

/-- The corner `e` is irreducible under `L`. -/
def IrrC (L : Set (QMat d)) (e : QMat d) : Prop :=
  ∀ U ≤ rg e, Stb L e U → U = ⊥ ∨ U = rg e

/-- Two complementary idempotents. -/
structure Spl (e s : QMat d) : Prop where
  ee : e * e = e
  ss : s * s = s
  es : e * s = 0
  se : s * e = 0

namespace Spl
variable {e s : QMat d} (h : Spl e s)
include h

theorem tot : (e + s) * (e + s) = e + s := by
  rw [add_mul, mul_add, mul_add, h.ee, h.es, h.se, h.ss, add_zero, zero_add]
theorem e_tot : e * (e + s) = e := by rw [mul_add, h.ee, h.es, add_zero]
theorem s_tot : s * (e + s) = s := by rw [mul_add, h.se, h.ss, zero_add]
theorem tot_e : (e + s) * e = e := by rw [add_mul, h.ee, h.se, add_zero]
theorem tot_s : (e + s) * s = s := by rw [add_mul, h.es, h.ss, zero_add]

/-- `s` is the lower block: `a` maps its range into itself. -/
theorem low {a : QMat d} (ha : e * a * s = 0) : (e + s) * a * s = s * a * s := by
  rw [add_mul, add_mul, ha, zero_add]

theorem high {a : QMat d} (ha : e * a * s = 0) : e * a * (e + s) = e * a * e := by
  rw [mul_add, ha, add_zero]

omit h in
theorem pres' {a f : QMat d} (hf : (e + s) * f = f)
    (hp : (e + s) * (a * (e + s)) = a * (e + s)) : (e + s) * (a * f) = a * f := by
  have := congrArg (· * f) hp
  simpa only [mul_assoc, hf] using this

theorem pres {a : QMat d} (ha : e * a * s = 0) (hp : (e + s) * (a * (e + s)) = a * (e + s)) :
    s * (a * s) = a * s := by
  rw [← mul_assoc, ← h.low ha, mul_assoc, pres' h.tot_s hp]

theorem mul_e {a b : QMat d} (ha : e * a * s = 0) (hp : (e + s) * (b * (e + s)) = b * (e + s)) :
    e * (a * b) * e = e * a * e * (e * b * e) := by
  have : b * e = (e + s) * (b * e) := (pres' h.tot_e hp).symm
  calc e * (a * b) * e = e * a * (b * e) := by simp only [mul_assoc]
    _ = e * a * (e + s) * (b * e) := by rw [mul_assoc _ (e + s), ← this]
    _ = e * a * (e * e) * (b * e) := by rw [h.high ha, h.ee]
    _ = _ := by simp only [mul_assoc]

theorem mul_s {a b : QMat d} (hb : e * b * s = 0) (hp : (e + s) * (b * (e + s)) = b * (e + s)) :
    s * (a * b) * s = s * a * s * (s * b * s) := by
  calc s * (a * b) * s = s * a * (b * s) := by simp only [mul_assoc]
    _ = s * a * (s * s * (b * s)) := by rw [h.ss, h.pres hb hp]
    _ = _ := by simp only [mul_assoc]

theorem mul_low {a b : QMat d} (ha : e * a * s = 0) (hb : e * b * s = 0)
    (hp : (e + s) * (b * (e + s)) = b * (e + s)) : e * (a * b) * s = 0 := by
  calc e * (a * b) * s = e * a * (b * s) := by simp only [mul_assoc]
    _ = e * a * s * (b * s) := by rw [mul_assoc _ s, h.pres hb hp]
    _ = 0 := by rw [ha, zero_mul]

theorem down {a : QMat d} (ha : e * a * s = 0) (h0 : e * a * e = 0)
    (hp : (e + s) * (a * (e + s)) = a * (e + s)) : s * (a * (e + s)) = a * (e + s) := by
  have : e * a * (e + s) = 0 := by rw [h.high ha, h0]
  conv_rhs => rw [← hp, ← mul_assoc, add_mul, add_mul, this, zero_add]
  rw [mul_assoc]

end Spl

/-! ### Flags -/

/-- The sum of the idempotents of a flag. -/
def tot : List (QMat d) → QMat d
  | [] => 0
  | e :: es => e + tot es

/-- A flag of irreducible corners, the highest first. -/
def Wf (L : Set (QMat d)) : List (QMat d) → Prop
  | [] => True
  | e :: es => Spl e (tot es) ∧ IrrC L e ∧ Wf L es

/-- `a` preserves the flag. -/
def Tri : List (QMat d) → QMat d → Prop
  | [], _ => True
  | e :: es, a => e * a * tot es = 0 ∧ Tri es a

/-- The diagonal blocks. -/
def dg : List (QMat d) → QMat d → QMat d
  | [], _ => 0
  | e :: es, a => e * a * e + dg es a

variable {L : Set (QMat d)}

theorem Wf.idem {es : List (QMat d)} (h : Wf L es) : tot es * tot es = tot es := by
  cases es with
  | nil => simp [tot]
  | cons e es => exact h.1.tot

theorem dg_lr {es : List (QMat d)} (h : Wf L es) (a : QMat d) :
    tot es * dg es a = dg es a ∧ dg es a * tot es = dg es a := by
  induction es with
  | nil => simp [dg]
  | cons e es ih =>
    obtain ⟨i1, i2⟩ := ih h.2.2
    simp only [tot, dg]
    constructor
    · rw [mul_add, ← mul_assoc, ← mul_assoc, h.1.tot_e, ← i1, ← mul_assoc, h.1.tot_s]
    · rw [add_mul, mul_assoc (e * a), h.1.e_tot, ← i2, mul_assoc (dg es a), h.1.s_tot]

theorem dg_e {e : QMat d} {es : List (QMat d)} (h : Wf L (e :: es)) (a : QMat d) :
    e * dg (e :: es) a = e * a * e ∧ dg (e :: es) a * e = e * a * e := by
  constructor
  · rw [dg, mul_add, ← mul_assoc, ← mul_assoc, h.1.ee, ← (dg_lr h.2.2 a).1, ← mul_assoc, h.1.es,
      zero_mul, add_zero]
  · rw [dg, add_mul, mul_assoc (e * a), h.1.ee, ← (dg_lr h.2.2 a).2, mul_assoc (dg es a), h.1.se,
      mul_zero, add_zero]

theorem dg_s {e : QMat d} {es : List (QMat d)} (h : Wf L (e :: es)) (a : QMat d) :
    tot es * dg (e :: es) a = dg es a ∧ dg (e :: es) a * tot es = dg es a := by
  constructor
  · rw [dg, mul_add, ← mul_assoc, ← mul_assoc, h.1.se, zero_mul, zero_mul, zero_add,
      (dg_lr h.2.2 a).1]
  · rw [dg, add_mul, mul_assoc (e * a), h.1.es, mul_zero, zero_add, (dg_lr h.2.2 a).2]

theorem dg_one {es : List (QMat d)} (h : Wf L es) : dg es 1 = tot es ∧ Tri es 1 := by
  induction es with
  | nil => exact ⟨rfl, trivial⟩
  | cons e es ih =>
    obtain ⟨i1, i2⟩ := ih h.2.2
    exact ⟨by rw [dg, i1, mul_one, h.1.ee, tot], by rw [mul_one, h.1.es], i2⟩

theorem tri_mul {es : List (QMat d)} (h : Wf L es) {a b : QMat d} (ha : Tri es a)
    (hb : Tri es b) (hp : tot es * (b * tot es) = b * tot es) :
    Tri es (a * b) ∧ dg es (a * b) = dg es a * dg es b := by
  induction es with
  | nil => exact ⟨trivial, (mul_zero _).symm⟩
  | cons e es ih =>
    obtain ⟨i1, i2⟩ := ih h.2.2 ha.2 hb.2 (h.1.pres hb.1 hp)
    refine ⟨⟨h.1.mul_low ha.1 hb.1 hp, i1⟩, ?_⟩
    rw [dg, i2, h.1.mul_e ha.1 hp]
    change _ = dg (e :: es) a * (e * b * e + dg es b)
    rw [mul_add]
    congr 1
    · rw [← (dg_e h a).2, mul_assoc, ← mul_assoc e, ← mul_assoc e, h.1.ee]
    · conv_rhs => rw [← (dg_lr h.2.2 b).1, ← mul_assoc, (dg_s h a).2]

/-- Long products of elements without diagonal blocks vanish. -/
theorem prod_eq_zero {es : List (QMat d)} (h : Wf L es) (l : List (QMat d))
    (hl : es.length ≤ l.length) (hx : ∀ x ∈ l, Tri es x ∧ dg es x = 0)
    (hp : ∀ x ∈ l, tot es * (x * tot es) = x * tot es) : l.prod * tot es = 0 := by
  induction es generalizing l with
  | nil => simp [tot]
  | cons e es ih =>
    obtain ⟨l, x, rfl⟩ : ∃ l' x, l = l' ++ [x] := by
      rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩
      · simp at hl
      · exact ⟨l', x, List.concat_eq_append⟩
    obtain ⟨t, z⟩ := hx x (by simp)
    have hx' : ∀ x ∈ l, Tri es x ∧ dg es x = 0 := fun y hy =>
      ⟨(hx y (by simp [hy])).1.2, by rw [← (dg_s h y).1, (hx y (by simp [hy])).2, mul_zero]⟩
    have hp' : ∀ y ∈ l, tot es * (y * tot es) = y * tot es := fun y hy =>
      h.1.pres (hx y (by simp [hy])).1.1 (hp y (by simp [hy]))
    have h0 : e * x * e = 0 := by rw [← (dg_e h x).1, z, mul_zero]
    rw [tot, List.prod_append, List.prod_singleton, mul_assoc,
      ← h.1.down t.1 h0 (hp x (by simp)), ← mul_assoc,
      ih h.2.2 l (by simpa using hl) hx' hp', zero_mul]

theorem tri_lin {es : List (QMat d)} : Tri es 0 ∧ (∀ a b, Tri es a → Tri es b → Tri es (a + b)) ∧
    (∀ (c : ℚ) a, Tri es a → Tri es (c • a)) ∧ (∀ a b, dg es (a + b) = dg es a + dg es b) ∧
    ∀ (c : ℚ) a, dg es (c • a) = c • dg es a := by
  induction es with
  | nil => simp [Tri, dg]
  | cons e es ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    exact ⟨⟨by simp, i1⟩, fun a b ha hb => ⟨by rw [mul_add, add_mul, ha.1, hb.1, add_zero],
      i2 a b ha.2 hb.2⟩, fun c a ha => ⟨by rw [mul_smul_comm, smul_mul_assoc, ha.1, smul_zero],
      i3 c a ha.2⟩, fun a b => by rw [dg, dg, dg, i4, mul_add, add_mul]; abel,
      fun c a => by rw [dg, dg, i5, mul_smul_comm, smul_mul_assoc, smul_add]⟩

/-! ### Construction of a flag -/

theorem exists_max {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : Submodule ℚ V → Prop} (h : ∃ W, P W) : ∃ W, P W ∧ ∀ U, P U → W ≤ U → U = W := by
  obtain ⟨W, hW, hm⟩ := (wellFounded_gt (α := Submodule ℚ V)).has_min {W | P W} h
  exact ⟨W, hW, fun U hU hle => by_contra fun hn => hm U hU (lt_of_le_of_ne hle (Ne.symm hn))⟩

/-- A splitting of the corner `S` along a subspace of its range. -/
theorem exists_spl {S : QMat d} (hS : S * S = S) {U : Submodule ℚ (QVec d)} (hU : U ≤ rg S) :
    ∃ e s, Spl e s ∧ e + s = S ∧ rg s = U := by
  obtain ⟨π, h1, h2⟩ := exists_proj U
  let s : QMat d := LinearMap.toMatrix' (π ∘ₗ S.mulVecLin)
  have hs : ∀ v, s *ᵥ v = π (S *ᵥ v) := fun v => LinearMap.toMatrix'_mulVec _ _
  have hmem : ∀ v, s *ᵥ v ∈ U := fun v => hs v ▸ h1 _
  have hfix : ∀ v ∈ U, s *ᵥ v = v := fun v hv => by rw [hs, (mem_rg hS).1 (hU hv), h2 v hv]
  have a1 : s * s = s := mat_ext' fun v => by rw [← mulVec_mulVec, hfix _ (hmem v)]
  have a2 : S * s = s := mat_ext' fun v => by rw [← mulVec_mulVec, (mem_rg hS).1 (hU (hmem v))]
  have a3 : s * S = s := mat_ext' fun v => by
    rw [← mulVec_mulVec, hs, hs, mulVec_mulVec, hS]
  exact ⟨S - s, s, ⟨by rw [sub_mul, mul_sub, mul_sub, hS, a1, a2, a3]; abel, a1,
    by rw [sub_mul, a1, a2, sub_self], by rw [mul_sub, a1, a3, sub_self]⟩, sub_add_cancel _ _,
    le_antisymm (by rintro _ ⟨v, rfl⟩; exact hmem v) fun v hv => ⟨v, hfix v hv⟩⟩

theorem exists_flag (L : Set (QMat d)) (n : ℕ) : ∀ S : QMat d, S * S = S → finrank ℚ (rg S) ≤ n →
    ∃ es, Wf L es ∧ tot es = S ∧ ∀ x ∈ L, Tri es x := by
  induction n with
  | zero =>
    intro S hS hn
    refine ⟨[], trivial, ?_, fun _ _ => trivial⟩
    have : rg S = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hn)
    exact (mat_ext' fun v => by
      rw [tot, zero_mulVec]; exact (Submodule.mem_bot _).1 (this.le (mv_mem_rg S v))).symm
  | succ n ih =>
    intro S hS hn
    by_cases h0 : rg S = ⊥
    · exact ih S hS (by rw [h0, finrank_bot]; exact Nat.zero_le _)
    obtain ⟨U, ⟨hU, hst⟩, hmax⟩ := exists_max (P := fun U => U < rg S ∧ Stb L S U)
      ⟨⊥, bot_lt_iff_ne_bot.2 h0, fun _ _ v hv => by
        rw [(Submodule.mem_bot _).1 hv, mulVec_zero]; exact zero_mem _⟩
    obtain ⟨e, s, sp, rfl, rfl⟩ := exists_spl hS hU.le
    have hlow : ∀ x ∈ L, e * x * s = 0 := fun x hx => mat_ext' fun v => by
      have := (mem_rg sp.ss).1 (hst x hx _ (mv_mem_rg s v))
      rw [zero_mulVec, ← sp.e_tot]
      calc (e * (e + s) * x * s) *ᵥ v = e *ᵥ (s *ᵥ ((e + s) * x) *ᵥ s *ᵥ v) := by
            rw [this, mulVec_mulVec, mulVec_mulVec]; simp only [mul_assoc]
        _ = 0 := by rw [mulVec_mulVec, sp.es, zero_mulVec]
    have hlt := Submodule.finrank_lt_finrank_of_lt hU
    obtain ⟨es, w, rfl, t⟩ := ih s sp.ss (by omega)
    refine ⟨e :: es, ⟨sp, fun V hV hV' => ?_, w⟩, rfl, fun x hx => ⟨hlow x hx, t x hx⟩⟩
    have hV0 : ∀ v ∈ V, tot es *ᵥ v = 0 := fun v hv => by
      rw [← (mem_rg sp.ee).1 (hV hv), mulVec_mulVec, sp.se, zero_mulVec]
    have he0 : ∀ v ∈ rg (tot es), e *ᵥ v = 0 := fun v hv => by
      rw [← (mem_rg sp.ss).1 hv, mulVec_mulVec, sp.es, zero_mulVec]
    have hle : rg (tot es) ⊔ V ≤ rg (e + tot es) := sup_le hU.le fun v hv => by
      rw [mem_rg hS, add_mulVec, hV0 v hv, (mem_rg sp.ee).1 (hV hv), add_zero]
    have hst' : Stb L (e + tot es) (rg (tot es) ⊔ V) := fun x hx v hv => by
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
      rw [mulVec_add]
      refine add_mem (Submodule.mem_sup_left (hst x hx u hu)) ?_
      rw [add_mul, add_mulVec]
      exact add_mem (Submodule.mem_sup_right (hV' x hx w hw))
        (Submodule.mem_sup_left (by rw [← mulVec_mulVec]; exact mv_mem_rg _ _))
    by_cases heq : rg (tot es) ⊔ V = rg (e + tot es)
    · refine .inr (le_antisymm hV fun v hv => ?_)
      have hv' : v ∈ rg (tot es) ⊔ V := by
        rw [heq, mem_rg hS, ← (mem_rg sp.ee).1 hv, mulVec_mulVec, sp.tot_e]
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hv'
      rw [← (mem_rg sp.ee).1 hv, mulVec_add, he0 u hu, (mem_rg sp.ee).1 (hV hw), zero_add]
      exact hw
    · have := hmax _ ⟨lt_of_le_of_ne hle heq, hst'⟩ le_sup_left
      refine .inl ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
      rw [← hV0 v hv, (mem_rg sp.ss).1 (this.le (Submodule.mem_sup_right hv))]

/-! ### Commuting nilpotent families -/

/-- The vectors of `rg e` killed by all elements of `J`. -/
def ck (e : QMat d) (J : Set (QMat d)) : Submodule ℚ (QVec d) where
  carrier := {v | v ∈ rg e ∧ ∀ c ∈ J, c *ᵥ v = 0}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun c hc => by rw [mulVec_add, ha.2 c hc, hb.2 c hc,
    add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun c _ => mulVec_zero c⟩
  smul_mem' r v hv := ⟨Submodule.smul_mem _ r hv.1, fun c hc => by
    rw [mulVec_smul, hv.2 c hc, smul_zero]⟩

theorem exists_ker_ne {c : QMat d} (hc : IsNilpotent c) {M : Submodule ℚ (QVec d)} (hM : M ≠ ⊥)
    (hs : ∀ v ∈ M, c *ᵥ v ∈ M) : M ⊓ LinearMap.ker c.mulVecLin ≠ ⊥ := by
  obtain ⟨k, hk⟩ := hc
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hM
  have key : ∀ k : ℕ, ∀ v ∈ M, v ≠ 0 → (c ^ k) *ᵥ v = 0 →
      ∃ w ∈ M ⊓ LinearMap.ker c.mulVecLin, w ≠ 0 := fun k => by
    induction k with
    | zero => intro v _ hv0 h; rw [pow_zero, one_mulVec] at h; exact absurd h hv0
    | succ k ih =>
      intro v hv hv0 h
      by_cases h' : c *ᵥ v = 0
      · exact ⟨v, ⟨hv, h'⟩, hv0⟩
      · exact ih _ (hs v hv) h' (by rwa [mulVec_mulVec, ← pow_succ])
  exact (Submodule.ne_bot_iff _).2 (key k v hv hv0 (by rw [hk, zero_mulVec]))

/-- A commuting family of nilpotent matrices has a common kernel vector in any nonzero
stable subspace. -/
theorem exists_ck {J : Set (QMat d)} (hn : ∀ c ∈ J, IsNilpotent c)
    (hc : ∀ c ∈ J, ∀ c' ∈ J, c * c' = c' * c) {W : Submodule ℚ (QVec d)} (hW : W ≠ ⊥)
    (hs : ∀ c ∈ J, ∀ v ∈ W, c *ᵥ v ∈ W) : ∃ v ∈ W, v ≠ 0 ∧ ∀ c ∈ J, c *ᵥ v = 0 := by
  obtain ⟨M, ⟨hM, hMW, hMs⟩, hmin⟩ := exists_min
    (P := fun M => M ≠ ⊥ ∧ M ≤ W ∧ ∀ c ∈ J, ∀ v ∈ M, c *ᵥ v ∈ M) ⟨W, hW, le_rfl, hs⟩
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hM
  refine ⟨v, hMW hv, hv0, fun c hcJ => ?_⟩
  have := hmin _ ⟨exists_ker_ne (hn c hcJ) hM (hMs c hcJ), inf_le_left.trans hMW,
    fun c' hc' w hw => ⟨hMs c' hc' w hw.1, by
      change c *ᵥ c' *ᵥ w = 0
      rw [mulVec_mulVec, hc c hcJ c' hc', ← mulVec_mulVec,
        show c *ᵥ w = 0 from hw.2, mulVec_zero]⟩⟩ inf_le_left
  exact (this.ge hv).2

/-- The images under `δ` of the elements of `J` form a commuting family of nilpotent
matrices, and `J` is stable under brackets with `L`. -/
structure Red (L : Set (QMat d)) (δ : QMat d → QMat d) (J : Set (QMat d)) : Prop where
  sub : J ⊆ L
  nil : ∀ x ∈ J, IsNilpotent (δ x)
  comm : ∀ x ∈ J, ∀ y ∈ J, δ x * δ y = δ y * δ x
  stab : ∀ z ∈ L, ∀ x ∈ J, bq z x ∈ J

theorem Red.cut {f : QMat d} {δ δ' : QMat d → QMat d} {J : Set (QMat d)} (h : Red L δ J)
    (hδ : ∀ x, f * δ x = δ' x ∧ δ x * f = δ' x) : Red L δ' J where
  sub := h.sub
  nil x hx := (hδ x).1 ▸ Commute.isNilpotent_mul_left ((hδ x).1.trans (hδ x).2.symm) (h.nil x hx)
  comm x hx y hy := by
    have k : ∀ x y, δ' x * δ' y = f * (δ x * δ y) * f := fun x y => by
      rw [← (hδ x).1, ← (hδ y).2]; simp only [mul_assoc]
    rw [k, k, h.comm x hx y hy]
  stab := h.stab

theorem IrrC.red {e : QMat d} (he : e * e = e) (hi : IrrC L e) {J : Set (QMat d)}
    (h : Red L (fun x => e * x * e) J) (hb : ∀ z ∈ L, ∀ x ∈ L, bq (e * z * e) (e * x * e) =
      e * bq z x * e) : ∀ x ∈ J, e * x * e = 0 := by
  intro x hx
  let c : QMat d → QMat d := fun x => e * x * e
  have hmem : ∀ x v, c x *ᵥ v ∈ rg e := fun x v => by
    simp only [c, mul_assoc, ← mulVec_mulVec]; exact mv_mem_rg _ _
  have hst : Stb L e (ck e (c '' J)) := fun z hz v ⟨hv, hk⟩ => by
    have ev : ∀ x, ∀ v ∈ rg e, (e * x) *ᵥ v = c x *ᵥ v := fun x v hv => by
      simp only [c]; rw [← mulVec_mulVec _ (e * x) e, (mem_rg he).1 hv]
    rw [ev z v hv]
    refine ⟨hmem z v, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 : c (bq z y) *ᵥ v = 0 := hk _ ⟨_, h.stab z hz y hy, rfl⟩
    simp only [c] at h1
    have h2 : (e * y * e) *ᵥ v = 0 := hk _ ⟨y, hy, rfl⟩
    rw [← hb z hz y (h.sub hy), sub_mulVec, ← mulVec_mulVec _ (e * z * e),
      ← mulVec_mulVec _ (e * y * e), h2, mulVec_zero, zero_sub, neg_eq_zero] at h1
    exact h1
  have hall : ck e (c '' J) = rg e := by
    rcases hi (ck e (c '' J)) (fun v hv => hv.1) hst with h0 | h0
    · by_contra hne
      obtain ⟨v, hv, hv0, hk⟩ := exists_ck (J := c '' J) (by rintro _ ⟨y, hy, rfl⟩; exact h.nil y hy)
        (by rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩; exact h.comm y hy y' hy')
        (fun h' => hne (h0.trans h'.symm)) (by rintro _ ⟨y, -, rfl⟩ v _; exact hmem y v)
      exact hv0 ((Submodule.mem_bot _).1 (h0.le (show v ∈ ck e (c '' J) from ⟨hv, hk⟩)))
    · exact h0
  refine mat_ext' fun v => ?_
  have := (hall.ge (mv_mem_rg e v)).2 _ ⟨x, hx, rfl⟩
  rwa [mulVec_mulVec, show c x * e = c x by simp only [c, mul_assoc, he], ← zero_mulVec v] at this

theorem cut_bq {f : QMat d} (hf : f * f = f) {δ δ' : QMat d → QMat d}
    (hδ : ∀ x, f * δ x = δ' x ∧ δ x * f = δ' x) {z x : QMat d}
    (hb : δ (bq z x) = bq (δ z) (δ x)) : δ' (bq z x) = bq (δ' z) (δ' x) := by
  have k : ∀ x y, δ' x * δ' y = f * (δ x * δ y) * f := fun x y => by
    rw [← (hδ x).1, ← (hδ y).2]; simp only [mul_assoc]
  have e : bq (δ' z) (δ' x) = f * bq (δ z) (δ x) * f := by
    simp only [bq]; rw [k, k, mul_sub, sub_mul]
  rw [e, ← hb, (hδ _).1, ← (hδ _).2, mul_assoc, hf]

theorem red_eq_zero {es : List (QMat d)} (h : Wf L es) {J : Set (QMat d)} (hJ : Red L (dg es) J)
    (hb : ∀ z ∈ L, ∀ x ∈ L, dg es (bq z x) = bq (dg es z) (dg es x)) : ∀ x ∈ J, dg es x = 0 := by
  induction es with
  | nil => exact fun _ _ => rfl
  | cons e es ih =>
    intro x hx
    rw [dg, h.2.1.red h.1.ee (hJ.cut (dg_e h))
      (fun z hz x hx => (cut_bq h.1.ee (dg_e h) (hb z hz x hx)).symm) x hx,
      ih h.2.2 (hJ.cut (dg_s h)) (fun z hz x hx => cut_bq h.1.ss (dg_s h) (hb z hz x hx)) x hx,
      add_zero]

/-! ### The semisimplification -/

/-- A semisimplification of the Lie algebra `L`. -/
structure Semi (L : Submodule ℚ (QMat d)) where
  /-- The matrices preserving the flag. -/
  T : Submodule ℚ (QMat d)
  one : (1 : QMat d) ∈ T
  mul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T
  le : L ≤ T
  /-- The diagonal blocks. -/
  δ : QMat d →ₗ[ℚ] QMat d
  δ_one : δ 1 = 1
  δ_mul : ∀ a ∈ T, ∀ b ∈ T, δ (a * b) = δ a * δ b
  nil : ∃ r : ℕ, ∀ l : List (QMat d), r ≤ l.length → (∀ x ∈ l, x ∈ T ∧ δ x = 0) → l.prod = 0
  /-- `δ L` has no nonzero abelian ideal. -/
  ss : ∀ I ≤ L.map δ, (∀ x ∈ L.map δ, ∀ y ∈ I, bq x y ∈ I) → (∀ x ∈ I, ∀ y ∈ I, x * y = y * x) →
    I = ⊥

/-- A perfect Lie algebra of matrices on which commuting nilpotent stable families vanish has
no nonzero abelian ideal. -/
theorem eq_bot_of_red {L I : Submodule ℚ (QMat d)} (hp : L ≤ brSpan L)
    (hr : ∀ J, Red (L : Set (QMat d)) id J → ∀ x ∈ J, x = 0) (hI : I ≤ L)
    (hid : ∀ x ∈ L, ∀ y ∈ I, bq x y ∈ I) (hab : ∀ x ∈ I, ∀ y ∈ I, x * y = y * x) : I = ⊥ := by
  have hbr : ∀ z ∈ L, ∀ x ∈ I, bq x z ∈ I ∧ IsNilpotent (bq x z) := fun z hz x hx => by
    have : bq x z ∈ I := by rw [bq_skew]; exact neg_mem (hid z hz x hx)
    exact ⟨this, nil_bq (hab _ this x hx)⟩
  have hJ : ∀ c, c ∈ I ∧ IsNilpotent c → c = 0 := hr {c | c ∈ I ∧ IsNilpotent c}
    ⟨fun c hc => hI hc.1, fun c hc => hc.2, fun c hc c' hc' => hab c hc.1 c' hc'.1,
      fun w hw c hc => by
        rw [bq_skew]; exact ⟨neg_mem (hbr w hw c hc.1).1, (hbr w hw c hc.1).2.neg⟩⟩
  refine (Submodule.eq_bot_iff _).2 fun z hz => hJ z ⟨hz, nil_of_trace fun k => ?_⟩
  have hzc : ∀ x ∈ L, z * x = x * z := fun x hx => sub_eq_zero.1 (hJ _ (hbr x hx z hz))
  have : brSpan L ≤ LinearMap.ker (Matrix.traceLinearMap (Fin d) ℚ ℚ ∘ₗ
      LinearMap.mulLeft ℚ (z ^ k)) := brSpan_le fun x hx y _ =>
    trace_mul_bq y (Commute.pow_left (hzc x hx) k).eq
  exact this (hp (hI hz))

theorem nonempty_semi {L : Submodule ℚ (QMat d)} (hL : ∀ x ∈ L, ∀ y ∈ L, bq x y ∈ L)
    (hp : L ≤ brSpan L) : Nonempty (Semi L) := by
  obtain ⟨es, w, ht, htr⟩ := exists_flag (L : Set (QMat d)) _ 1 (mul_one 1) le_rfl
  obtain ⟨i1, i2, i3, i4, i5⟩ := tri_lin (es := es)
  let δ : QMat d →ₗ[ℚ] QMat d := ⟨⟨dg es, i4⟩, i5⟩
  have hδ : ∀ a, δ a = dg es a := fun _ => rfl
  have hpres : ∀ b, tot es * (b * tot es) = b * tot es := fun b => by rw [ht, one_mul]
  have hmul : ∀ a b, Tri es a → Tri es b → Tri es (a * b) ∧ δ (a * b) = δ a * δ b :=
    fun a b ha hb => tri_mul w ha hb (hpres b)
  have hb : ∀ z ∈ L, ∀ x ∈ L, δ (bq z x) = bq (δ z) (δ x) := fun z hz x hx => by
    rw [map_sub, (hmul _ _ (htr z hz) (htr x hx)).2, (hmul _ _ (htr x hx) (htr z hz)).2]
  refine ⟨⟨⟨⟨⟨{a | Tri es a}, fun ha hb => i2 _ _ ha hb⟩, i1⟩, fun c a ha => i3 c a ha⟩,
    (dg_one w).2, fun a ha b hb => (hmul a b ha hb).1, fun x hx => htr x hx, δ,
    (dg_one w).1.trans ht, fun a ha b hb => (hmul a b ha hb).2,
    ⟨es.length, fun l hl hx => by
      simpa [ht] using prod_eq_zero w l hl hx fun x _ => hpres x⟩, fun I hI hid hab => ?_⟩⟩
  refine eq_bot_of_red (L := L.map δ) ?_ (fun J hJ => ?_) hI hid hab
  · rintro _ ⟨x, hx, rfl⟩
    have : brSpan L ≤ (brSpan (L.map δ)).comap δ := brSpan_le fun y hy z hz => by
      change δ (bq y z) ∈ brSpan _
      rw [hb y hy z hz]; exact mem_brSpan ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact this (hp hx)
  · rintro _ hc
    obtain ⟨x, hx, rfl⟩ := hJ.sub hc
    exact red_eq_zero w (J := {x | x ∈ L ∧ δ x ∈ J}) ⟨fun _ h => h.1, fun _ h => hJ.nil _ h.2,
      fun _ h _ h' => hJ.comm _ h.2 _ h'.2, fun z hz y hy => ⟨hL z hz y hy.1, by
        rw [hb z hz y hy.1]; exact hJ.stab _ ⟨z, hz, rfl⟩ _ hy.2⟩⟩ hb x ⟨hx, hc⟩

end

end ModelSetup.AB
