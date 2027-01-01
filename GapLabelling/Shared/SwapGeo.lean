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

public import GapLabelling.Shared.Ops

@[expose] public section

section
/-!
# Geometry of the swap strip
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

lemma inSlab_congr {i : Fin 9} {w w' : Lam} (h : |eta i w| = |eta i w'|) :
    InSlab i w = InSlab i w' := by
  funext p g; simp [InSlab, h]

lemma InSlab.congr_eta {i : Fin 9} {w : Lam} {p : Pl} {g g' : Lam} (h : InSlab i w p g)
    (e : eta i g' = eta i g) : InSlab i w p g' := by
  unfold InSlab at *; rwa [e]

/-- `w` or `-w`, whichever has positive height. -/
def posv (i : Fin 9) (w : Lam) : Lam := if 0 < eta i w then w else -w

lemma eta_posv {i : Fin 9} {w : Lam} (h : eta i w ≠ 0) : 0 < eta i (posv i w) := by
  unfold posv; split_ifs with h'
  · exact h'
  · rw [eta_neg]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h') h)

lemma abs_posv (i : Fin 9) (w : Lam) : |eta i (posv i w)| = |eta i w| := by
  unfold posv; split_ifs <;> simp

lemma inSlab_posv (i : Fin 9) (w : Lam) : InSlab i (posv i w) = InSlab i w :=
  inSlab_congr (abs_posv i w)

lemma exists_zs_posv (i : Fin 9) (w : Lam) (n : ℤ) : ∃ n', zs n (posv i w) = zs n' w := by
  unfold posv; split_ifs
  · exact ⟨n, rfl⟩
  · exact ⟨-n, by simp⟩

lemma exists_zs_posv' (i : Fin 9) (w : Lam) (n : ℤ) : ∃ n', zs n w = zs n' (posv i w) := by
  unfold posv; split_ifs
  · exact ⟨n, rfl⟩
  · exact ⟨-n, by simp⟩

lemma Base.rp_shift_posv (B : Base) (p : Pl) (g : Lam) (n : ℤ) :
    B.rp p (g + zs n (posv B.i B.c)) = B.rp p g := by
  obtain ⟨n', e⟩ := exists_zs_posv B.i B.c n
  simpa [e] using Base.rp_shift (B := B) p g 0 n'

lemma Base.rp_slabRep (B : Base) (p : Pl) (g : Lam) :
    B.rp p (slabRep B.i (posv B.i B.c) p g) = B.rp p g := B.rp_shift_posv p g _

lemma Base.eta_rp (B : Base) (p : Pl) (g : Lam) :
    ∃ n : ℤ, eta B.i (B.rp p g) = eta B.i g + n * eta B.i (posv B.i B.c) := by
  obtain ⟨m, n, e⟩ := Base.exists_rp (B := B) p g
  obtain ⟨n', e'⟩ := exists_zs_posv' B.i B.c n
  exact ⟨n', by rw [e, e']; simp [B.eta_x]⟩

namespace Swap

/-- Two bases `(x, u)` and `(x, v)`. -/
structure Par where
  A : Base
  B : Base
  hi : B.i = A.i
  hx : B.x = A.x
  h1 : ¬ Dep A.x A.c B.c
  h2 : ¬ Dep A.x B.c A.c

namespace Par
variable (q : Par)

abbrev i : Fin 9 := q.A.i
def u : Lam := posv q.A.i q.A.c
def v : Lam := posv q.A.i q.B.c
def α : ℝ := eta q.i q.u
def β : ℝ := eta q.i q.v

lemma hu : eta q.i q.A.c ≠ 0 := q.A.eta_c
lemma hv : eta q.i q.B.c ≠ 0 := by have := q.B.eta_c; rwa [q.hi] at this
lemma α_pos : 0 < q.α := eta_posv q.hu
lemma β_pos : 0 < q.β := eta_posv q.hv
lemma hu' : eta q.i q.u ≠ 0 := q.α_pos.ne'
lemma hv' : eta q.i q.v ≠ 0 := q.β_pos.ne'

@[simp] lemma eta_u : eta q.i q.u = q.α := rfl
@[simp] lemma eta_v : eta q.i q.v = q.β := rfl

lemma eta_x : eta q.i q.A.x = 0 := q.A.eta_x

lemma ndA : ¬ Dep q.A.x q.A.c q.v := by
  unfold v posv; split_ifs
  exacts [q.h1, not_dep_neg q.h1]
lemma ndB : ¬ Dep q.B.x q.B.c q.u := by
  rw [q.hx]; unfold u posv; split_ifs
  exacts [q.h2, not_dep_neg q.h2]

/-- Ascending step on `A`. -/
def upA (p : Pl) (g : Lam) : Lam := q.A.rp p (g + q.v)
def dnA (p : Pl) (g : Lam) : Lam := q.A.rp p (g - q.v)
/-- Ascending step on `B`. -/
def upB (p : Pl) (h : Lam) : Lam := q.B.rp p (h - q.u)
def dnB (p : Pl) (h : Lam) : Lam := q.B.rp p (h + q.u)

lemma inSlabA {p : Pl} {g : Lam} : InSlab q.i q.u p g ↔
    0 ≤ ht q.i p - eta q.i g ∧ ht q.i p - eta q.i g < q.α := by
  rw [InSlab, eta_u, abs_of_pos q.α_pos]
lemma inSlabB {p : Pl} {g : Lam} : InSlab q.i q.v p g ↔
    0 ≤ ht q.i p - eta q.i g ∧ ht q.i p - eta q.i g < q.β := by
  rw [InSlab, eta_v, abs_of_pos q.β_pos]

/-! ### The meeting point -/

/-- `c` lies in `g + ⟨x, u⟩` and in `h + ⟨x, v⟩`. -/
def IsMeet (g h c : Lam) : Prop :=
  (∃ k m : ℤ, c = g + zs k q.A.x + zs m q.u) ∧ (∃ k n : ℤ, c = h + zs k q.A.x + zs n q.v)

/-- `g` and `h` lie in one coset of `⟨x, u, v⟩`. -/
def Rel (g h : Lam) : Prop := ∃ c, q.IsMeet g h c

def meet (g h : Lam) : Lam := Classical.epsilon (q.IsMeet g h)

/-- Height of `p` above the meeting point. -/
def E (p : Pl) (g h : Lam) : ℝ := ht q.i p - eta q.i (q.meet g h)

variable {q}

lemma rel_self (g : Lam) : q.Rel g g := ⟨g, ⟨0, 0, by simp⟩, ⟨0, 0, by simp⟩⟩

lemma indep {k m n : ℤ} (e : zs k q.A.x + zs m q.u = zs n q.v) : m = 0 ∧ n = 0 := by
  obtain ⟨m', em⟩ := exists_zs_posv q.A.i q.A.c m
  obtain ⟨n', en⟩ := exists_zs_posv q.A.i q.B.c n
  change zs m q.u = _ at em
  change zs n q.v = _ at en
  have hn : n' = 0 := by
    by_contra hn
    exact q.h1 ⟨n', k, m', hn, by change zs n' _ = zs k _ + zs m' _; rw [← en, ← em, e]⟩
  subst hn
  have := congrArg (eta q.i) (e.trans en)
  simp only [eta_add, eta_zs, q.eta_x, eta_u, zs_zero, eta_zero, mul_zero, zero_add] at this
  have hm : m = 0 := by exact_mod_cast (mul_eq_zero.1 this).resolve_right q.hu'
  subst hm
  have : eta q.i (zs n q.v) = 0 := by rw [en]; simp
  rw [eta_zs] at this
  exact ⟨rfl, by exact_mod_cast (mul_eq_zero.1 this).resolve_right q.hv'⟩

lemma IsMeet.eta_eq {g h c c' : Lam} (H : q.IsMeet g h c) (H' : q.IsMeet g h c') :
    eta q.i c = eta q.i c' := by
  obtain ⟨⟨k, m, rfl⟩, ⟨k1, n, e1⟩⟩ := H
  obtain ⟨⟨k', m', rfl⟩, ⟨k1', n', e1'⟩⟩ := H'
  have : zs (k - k' - k1 + k1') q.A.x + zs (m - m') q.u = zs (n - n') q.v := by
    simp only [zs_add, zs_sub]
    have e3 : zs k q.A.x - zs k' q.A.x - zs k1 q.A.x + zs k1' q.A.x + (zs m q.u - zs m' q.u) -
        (zs n q.v - zs n' q.v) = (g + zs k q.A.x + zs m q.u - (h + zs k1 q.A.x + zs n q.v)) -
      (g + zs k' q.A.x + zs m' q.u - (h + zs k1' q.A.x + zs n' q.v)) := by abel
    rw [← sub_eq_zero, e3, ← e1, ← e1']
    simp
  obtain rfl : m = m' := sub_eq_zero.1 (indep this).1
  simp [q.eta_x]

lemma isMeet_meet {g h : Lam} (H : q.Rel g h) : q.IsMeet g h (q.meet g h) :=
  Classical.epsilon_spec H

lemma E_eq {p : Pl} {g h c : Lam} (H : q.IsMeet g h c) : q.E p g h = ht q.i p - eta q.i c := by
  rw [E, (isMeet_meet ⟨c, H⟩).eta_eq H]

/-- Moving the two arguments. -/
lemma IsMeet.shift {g h c : Lam} (H : q.IsMeet g h c) (k m k' n : ℤ) :
    q.IsMeet (g + zs k q.A.x + zs m q.u) (h + zs k' q.A.x + zs n q.v) c := by
  obtain ⟨⟨k0, m0, rfl⟩, ⟨k1, n0, e⟩⟩ := H
  refine ⟨⟨k0 - k, m0 - m, ?_⟩, ⟨k1 - k', n0 - n, ?_⟩⟩
  · simp only [zs_sub]; abel
  · rw [e]; simp only [zs_sub]; abel

lemma IsMeet.moveA {g h c : Lam} (H : q.IsMeet g h c) (n : ℤ) :
    q.IsMeet (g + zs n q.v) h (c + zs n q.v) := by
  obtain ⟨⟨k0, m0, rfl⟩, ⟨k1, n0, e⟩⟩ := H
  exact ⟨⟨k0, m0, by abel⟩, ⟨k1, n0 + n, by rw [e, zs_add]; abel⟩⟩

lemma IsMeet.moveB {g h c : Lam} (H : q.IsMeet g h c) (m : ℤ) :
    q.IsMeet g (h + zs m q.u) (c + zs m q.u) := by
  obtain ⟨⟨k0, m0, rfl⟩, ⟨k1, n0, e⟩⟩ := H
  exact ⟨⟨k0, m0 + m, by rw [zs_add]; abel⟩, ⟨k1, n0, by rw [e]; abel⟩⟩

lemma existsA (p : Pl) (g : Lam) : ∃ k m : ℤ, q.A.rp p g = g + zs k q.A.x + zs m q.u := by
  obtain ⟨k, m, e⟩ := Base.exists_rp (B := q.A) p g
  obtain ⟨m', e'⟩ := exists_zs_posv' q.A.i q.A.c m
  exact ⟨k, m', by rw [e, e']; rfl⟩

lemma existsB (p : Pl) (g : Lam) : ∃ k n : ℤ, q.B.rp p g = g + zs k q.A.x + zs n q.v := by
  obtain ⟨k, n, e⟩ := Base.exists_rp (B := q.B) p g
  obtain ⟨n', e'⟩ := exists_zs_posv' q.A.i q.B.c n
  rw [q.hx] at e
  exact ⟨k, n', by rw [e, e']; rfl⟩

lemma rpA_shift (p : Pl) (g : Lam) (k m : ℤ) :
    q.A.rp p (g + zs k q.A.x + zs m q.u) = q.A.rp p g := by
  obtain ⟨m', e⟩ := exists_zs_posv q.A.i q.A.c m
  rw [u, e, Base.rp_shift]

lemma rpB_shift (p : Pl) (g : Lam) (k n : ℤ) :
    q.B.rp p (g + zs k q.A.x + zs n q.v) = q.B.rp p g := by
  obtain ⟨n', e⟩ := exists_zs_posv q.A.i q.B.c n
  rw [v, e, ← q.hx, Base.rp_shift]

/-- A transformation of both arguments that moves the meeting point by `w`. -/
def Moves (q : Par) (g h g' h' w : Lam) : Prop :=
  ∀ c, q.IsMeet g h c → q.IsMeet g' h' (c + w)

lemma Moves.rel {g h g' h' w : Lam} (M : q.Moves g h g' h' w) (H : q.Rel g h) : q.Rel g' h' :=
  let ⟨c, hc⟩ := H; ⟨_, M c hc⟩

lemma Moves.E {g h g' h' w : Lam} (M : q.Moves g h g' h' w) (H : q.Rel g h) (p : Pl) :
    q.E p g' h' = q.E p g h - eta q.i w := by
  obtain ⟨c, hc⟩ := H
  rw [E_eq hc, E_eq (M c hc), eta_add]; ring

lemma moves_rpA (p : Pl) (g h : Lam) : q.Moves g h (q.A.rp p g) h 0 := fun c hc => by
  obtain ⟨k, m, e⟩ := existsA (q := q) p g
  simpa [e] using hc.shift k m 0 0

lemma moves_rpB (p : Pl) (g h : Lam) : q.Moves g h g (q.B.rp p h) 0 := fun c hc => by
  obtain ⟨k, n, e⟩ := existsB (q := q) p h
  simpa [e] using hc.shift 0 0 k n

lemma moves_A (g h : Lam) (n : ℤ) : q.Moves g h (g + zs n q.v) h (zs n q.v) :=
  fun c hc => hc.moveA n
lemma moves_B (g h : Lam) (m : ℤ) : q.Moves g h g (h + zs m q.u) (zs m q.u) :=
  fun c hc => hc.moveB m

lemma Moves.trans {g h g' h' g'' h'' w w' : Lam} (M : q.Moves g h g' h' w)
    (M' : q.Moves g' h' g'' h'' w') : q.Moves g h g'' h'' (w + w') := fun c hc => by
  rw [← add_assoc]; exact M' _ (M c hc)

lemma moves_upA (p : Pl) (g h : Lam) : q.Moves g h (q.upA p g) h q.v := by
  simpa [upA] using (moves_A (q := q) g h 1).trans (moves_rpA p _ h)
lemma moves_dnA (p : Pl) (g h : Lam) : q.Moves g h (q.dnA p g) h (-q.v) := by
  simpa [dnA, sub_eq_add_neg] using (moves_A (q := q) g h (-1)).trans (moves_rpA p _ h)
lemma moves_upB (p : Pl) (g h : Lam) : q.Moves g h g (q.upB p h) (-q.u) := by
  simpa [upB, sub_eq_add_neg] using (moves_B (q := q) g h (-1)).trans (moves_rpB p g _)
lemma moves_dnB (p : Pl) (g h : Lam) : q.Moves g h g (q.dnB p h) q.u := by
  simpa [dnB] using (moves_B (q := q) g h 1).trans (moves_rpB p g _)

lemma E_upA {g h : Lam} (H : q.Rel g h) (p : Pl) : q.E p (q.upA p g) h = q.E p g h - q.β :=
  (moves_upA p g h).E H p
lemma E_dnA {g h : Lam} (H : q.Rel g h) (p : Pl) : q.E p (q.dnA p g) h = q.E p g h + q.β := by
  rw [(moves_dnA p g h).E H p, eta_neg, eta_v, sub_neg_eq_add]
lemma E_upB {g h : Lam} (H : q.Rel g h) (p : Pl) : q.E p g (q.upB p h) = q.E p g h + q.α := by
  rw [(moves_upB p g h).E H p, eta_neg, eta_u, sub_neg_eq_add]
lemma E_dnB {g h : Lam} (H : q.Rel g h) (p : Pl) : q.E p g (q.dnB p h) = q.E p g h - q.α :=
  (moves_dnB p g h).E H p

/-! ### Uniqueness of partners -/

lemma uniqB {p : Pl} {g h h' : Lam} (hh : q.B.Pres p h) (hh' : q.B.Pres p h')
    (H : q.Rel g h) (H' : q.Rel g h') (hlt : |q.E p g h - q.E p g h'| < q.α) : h = h' := by
  obtain ⟨c, hc⟩ := H
  obtain ⟨c', hc'⟩ := H'
  rw [E_eq hc, E_eq hc'] at hlt
  obtain ⟨⟨k, m, rfl⟩, ⟨k1, n, e1⟩⟩ := hc
  obtain ⟨⟨k', m', rfl⟩, ⟨k1', n', e1'⟩⟩ := hc'
  simp only [eta_add, eta_zs, q.eta_x, eta_u, mul_zero, add_zero] at hlt
  have : |((m' - m : ℤ) : ℝ)| * q.α < 1 * q.α := by
    rw [one_mul, ← abs_of_pos q.α_pos, ← abs_mul, abs_of_pos q.α_pos]
    convert hlt using 2; push_cast; ring
  have hm : m' = m := by
    have := lt_of_mul_lt_mul_right this q.α_pos.le
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
  subst hm
  rw [← Base.rp_self hh, ← Base.rp_self hh', ← rpB_shift (q := q) p h k1 n, ← e1,
    ← rpB_shift (q := q) p h' k1' n', ← e1']
  have a1 := rpB_shift (q := q) p (g + zs m' q.u) k 0
  have a2 := rpB_shift (q := q) p (g + zs m' q.u) k' 0
  simp only [zs_zero, add_zero] at a1 a2
  rw [add_right_comm, a1, add_right_comm, a2]

lemma uniqA {p : Pl} {g g' h : Lam} (hg : q.A.Pres p g) (hg' : q.A.Pres p g')
    (H : q.Rel g h) (H' : q.Rel g' h) (hlt : |q.E p g h - q.E p g' h| < q.β) : g = g' := by
  obtain ⟨c, hc⟩ := H
  obtain ⟨c', hc'⟩ := H'
  rw [E_eq hc, E_eq hc'] at hlt
  obtain ⟨⟨k1, m, e1⟩, ⟨k, n, rfl⟩⟩ := hc
  obtain ⟨⟨k1', m', e1'⟩, ⟨k', n', rfl⟩⟩ := hc'
  simp only [eta_add, eta_zs, q.eta_x, eta_v, mul_zero, add_zero] at hlt
  have : |((n' - n : ℤ) : ℝ)| * q.β < 1 * q.β := by
    rw [one_mul, ← abs_of_pos q.β_pos, ← abs_mul, abs_of_pos q.β_pos]
    convert hlt using 2; push_cast; ring
  have hn : n' = n := by
    have := lt_of_mul_lt_mul_right this q.β_pos.le
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
  subst hn
  rw [← Base.rp_self hg, ← Base.rp_self hg', ← rpA_shift (q := q) p g k1 m, ← e1,
    ← rpA_shift (q := q) p g' k1' m', ← e1']
  have a1 := rpA_shift (q := q) p (h + zs n' q.v) k 0
  have a2 := rpA_shift (q := q) p (h + zs n' q.v) k' 0
  simp only [zs_zero, add_zero] at a1 a2
  rw [add_right_comm, a1, add_right_comm, a2]

/-! ### Steps -/

lemma dnA_upA {p : Pl} {g : Lam} (hg : q.A.Pres p g) : q.dnA p (q.upA p g) = g := by
  rw [dnA, upA, Base.rp_rp_sub, add_sub_cancel_right, Base.rp_self hg]
lemma upA_dnA {p : Pl} {g : Lam} (hg : q.A.Pres p g) : q.upA p (q.dnA p g) = g := by
  rw [dnA, upA, Base.rp_rp_add, sub_add_cancel, Base.rp_self hg]
lemma dnB_upB {p : Pl} {h : Lam} (hh : q.B.Pres p h) : q.dnB p (q.upB p h) = h := by
  rw [dnB, upB, Base.rp_rp_add, sub_add_cancel, Base.rp_self hh]
lemma upB_dnB {p : Pl} {h : Lam} (hh : q.B.Pres p h) : q.upB p (q.dnB p h) = h := by
  rw [dnB, upB, Base.rp_rp_sub, add_sub_cancel_right, Base.rp_self hh]

variable (q)

/-- The partner of the `A`-triangle at `g`: `-α ≤ E (upA g) _ < 0`. -/
def pB (p : Pl) (g : Lam) : Lam := q.B.rp p (slabRep q.i q.u p (g + q.v) + q.u)

/-- The partner of the `B`-triangle at `h`: `0 ≤ E _ (upB h) < β`. -/
def pA (p : Pl) (h : Lam) : Lam := q.A.rp p (slabRep q.i q.v p (h - q.u))

variable {q}

lemma pB_spec (p : Pl) (g : Lam) : q.Rel g (q.pB p g) ∧
    -q.α ≤ q.E p (q.upA p g) (q.pB p g) ∧ q.E p (q.upA p g) (q.pB p g) < 0 := by
  set c := slabRep q.i q.u p (g + q.v) with hc
  have hs := q.inSlabA.1 (inSlab_slabRep q.hu' p (g + q.v))
  rw [← hc] at hs
  have M : q.IsMeet (g + q.v) (c + q.u) (c + q.u) :=
    ⟨⟨0, slabIdx q.i q.u p (g + q.v) + 1, by simp [hc, slabRep, zs_add, add_assoc]⟩,
      ⟨0, 0, by simp⟩⟩
  have M1 : q.IsMeet (q.upA p g) (q.pB p g) (c + q.u) := by
    simpa [upA, pB, hc] using ((moves_rpA p (g + q.v) (c + q.u)).trans (moves_rpB p _ _)) _ M
  refine ⟨?_, ?_⟩
  · have := (moves_A (q := q) (g + q.v) (q.pB p g) (-1)).rel
      ⟨_, by simpa [pB, hc] using moves_rpB p _ _ _ M⟩
    simpa using this
  · rw [E_eq M1, eta_add, eta_u]; constructor <;> linarith [hs.1, hs.2]

lemma pA_spec (p : Pl) (h : Lam) : q.Rel (q.pA p h) h ∧
    0 ≤ q.E p (q.pA p h) (q.upB p h) ∧ q.E p (q.pA p h) (q.upB p h) < q.β := by
  set c := slabRep q.i q.v p (h - q.u) with hc
  have hs := q.inSlabB.1 (inSlab_slabRep q.hv' p (h - q.u))
  rw [← hc] at hs
  have M : q.IsMeet c (h - q.u) c :=
    ⟨⟨0, 0, by simp⟩, ⟨0, slabIdx q.i q.v p (h - q.u), by simp [hc, slabRep]⟩⟩
  have M1 : q.IsMeet (q.pA p h) (q.upB p h) c := by
    simpa [upB, pA, hc] using ((moves_rpA p c (h - q.u)).trans (moves_rpB p _ _)) _ M
  refine ⟨?_, by rw [E_eq M1]; exact hs⟩
  have := (moves_B (q := q) (q.pA p h) (h - q.u) 1).rel
    ⟨_, by simpa [pA, hc] using moves_rpA p _ _ _ M⟩
  simpa using this

/-! ### Equivariance and locality -/

lemma IsMeet.mv {g h c : Lam} (H : q.IsMeet g h c) (w : Lam) :
    q.IsMeet (g + w) (h + w) (c + w) := by
  obtain ⟨⟨k, m, rfl⟩, ⟨k1, n, e⟩⟩ := H
  exact ⟨⟨k, m, by abel⟩, ⟨k1, n, by rw [e]; abel⟩⟩

lemma E_mv {g h : Lam} (H : q.Rel g h) (w : Lam) (p : Pl) :
    q.E (p + proj w) (g + w) (h + w) = q.E p g h := by
  obtain ⟨c, hc⟩ := H
  rw [E_eq hc, E_eq (hc.mv w), ht_add, eta_add]; ring

lemma loc_E (g h w : Lam) : Loc fun p => eta q.i w ≤ q.E p g h :=
  (loc_le q.i (q.meet g h + w)).congr fun p => by
    apply propext; rw [E, eta_add]; constructor <;> intro h <;> linarith

lemma upA_mv (w : Lam) (p : Pl) (g : Lam) : q.upA (p + proj w) (g + w) = q.upA p g + w := by
  rw [upA, upA, add_right_comm, Base.rp_add]
lemma dnA_mv (w : Lam) (p : Pl) (g : Lam) : q.dnA (p + proj w) (g + w) = q.dnA p g + w := by
  rw [dnA, dnA, add_sub_right_comm, Base.rp_add]
lemma upB_mv (w : Lam) (p : Pl) (g : Lam) : q.upB (p + proj w) (g + w) = q.upB p g + w := by
  rw [upB, upB, add_sub_right_comm, Base.rp_add]
lemma dnB_mv (w : Lam) (p : Pl) (g : Lam) : q.dnB (p + proj w) (g + w) = q.dnB p g + w := by
  rw [dnB, dnB, add_right_comm, Base.rp_add]

lemma pB_mv (w : Lam) (p : Pl) (g : Lam) : q.pB (p + proj w) (g + w) = q.pB p g + w := by
  rw [pB, pB, add_right_comm g w, slabRep_add q.hu', add_right_comm, Base.rp_add]
lemma pA_mv (w : Lam) (p : Pl) (g : Lam) : q.pA (p + proj w) (g + w) = q.pA p g + w := by
  rw [pA, pA, add_sub_right_comm, slabRep_add q.hv', Base.rp_add]

variable {P : Pl → Prop} (hP : Loc P) (hb : Bdd P)
include hP hb

lemma loc_pB (g : Lam) : LocOn P fun p => q.pB p g :=
  (locOn_slabRep q.hu' hP hb (g + q.v)).bind hP (F := fun c p => q.B.rp p (c + q.u))
    fun c _ => locOn_rp _ hP hb _
lemma loc_pA (g : Lam) : LocOn P fun p => q.pA p g :=
  (locOn_slabRep q.hv' hP hb (g - q.u)).bind hP (F := fun c p => q.A.rp p c)
    fun c _ => locOn_rp _ hP hb _

end Par
end Swap
end GapLabelling.Shared
end
end
