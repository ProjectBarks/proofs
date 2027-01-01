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

public import GapLabelling.Shared.Glue
public import GapLabelling.Shared.Pants

@[expose] public section

section
/-!
# Construction of the cobordism group
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- Boundary and charge of a piece. -/
def AnyPiece.cls (A : AnyPiece) : Cyc × ZMod 2 := (A.P.cyc, (A.P.z : ZMod 2))

lemma zmod2_neg (a : ZMod 2) : -a = a := by revert a; decide

/-- The classes of all pieces form a subgroup. -/
def rels : AddSubgroup (Cyc × ZMod 2) where
  carrier := range AnyPiece.cls
  zero_mem' := ⟨AnyPiece.sum (I := Empty) Empty.elim, by
    simp [AnyPiece.cls, AnyPiece.sum_cyc, AnyPiece.sum_z]⟩
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    refine ⟨AnyPiece.sum fun b : Bool => cond b A B, ?_⟩
    simp [AnyPiece.cls, AnyPiece.sum_cyc, AnyPiece.sum_z]
    exact ⟨rfl, rfl⟩
  neg_mem' := by
    rintro _ ⟨A, rfl⟩
    exact ⟨A.rev, by simp [AnyPiece.cls, AnyPiece.rev_cyc, AnyPiece.rev_z, zmod2_neg]⟩

/-- The cobordism group. -/
abbrev CobQ : Type := (Cyc × ZMod 2) ⧸ rels

/-- The quotient map. -/
def cobq : Cyc × ZMod 2 →+ CobQ := QuotientAddGroup.mk' rels

lemma cobq_eq_zero {c : Cyc} {z : ℤ} (h : Realizes c z) : cobq (c, (z : ZMod 2)) = 0 := by
  obtain ⟨A, hc, hz⟩ := h
  have hA : A.cls ∈ rels := ⟨A, rfl⟩
  have hz' : (A.P.z : ZMod 2) = z := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_eq_zero_iff_even]; exact hz
  refine (QuotientAddGroup.eq_zero_iff _).2 ?_
  rw [← hz']
  rcases hc with hc | hc
  · rw [← hc]; exact hA
  · have := rels.neg_mem hA
    rwa [AnyPiece.cls, hc, Prod.neg_mk, neg_neg, zmod2_neg] at this

/-- The class of a formal combination. -/
def cobc : Cyc →+ CobQ := cobq.comp (AddMonoidHom.inl _ _)

/-- The odd class. -/
def cobe : CobQ := cobq (0, 1)

lemma cobe_add_self : cobe + cobe = 0 := by
  rw [cobe, ← map_add, Prod.mk_add_mk, add_zero, show (1 + 1 : ZMod 2) = 0 from rfl]
  exact map_zero _

/-- The charge homomorphism. -/
def cobz : ℤ →+ CobQ := cobq.comp ((AddMonoidHom.inr _ _).comp (Int.castAddHom (ZMod 2)))

lemma cobz_eq (z : ℤ) : z • cobe = cobz z := by
  have : cobz 1 = cobe := rfl
  rw [← this, ← map_zsmul, smul_eq_mul, mul_one]

lemma cobq_eq (c : Cyc) (z : ℤ) : cobq (c, (z : ZMod 2)) = cobc c + cobz z := by
  change _ = cobq (c, 0) + cobq (0, (z : ZMod 2))
  rw [← map_add]; simp

lemma zsmul_cobe_add_self (z : ℤ) : cobz z + cobz z = 0 := by
  change cobq (0, (z : ZMod 2)) + cobq (0, (z : ZMod 2)) = 0
  rw [← map_add, Prod.mk_add_mk, add_zero, show ∀ a : ZMod 2, a + a = 0 from by decide]
  exact map_zero _

lemma cobc_eq {c : Cyc} {z : ℤ} (h : Realizes c z) : cobc c = cobz z := by
  have := cobq_eq_zero h
  rw [cobq_eq] at this
  rw [eq_neg_of_add_eq_zero_left this, neg_eq_of_add_eq_zero_left (zsmul_cobe_add_self z)]

lemma cobc_zero {c : Cyc} (h : Realizes c 0) : cobc c = 0 := by
  rw [cobc_eq h, map_zero]

lemma cobe_sound (h : cobe = 0) : OddSurface := by
  obtain ⟨A, hA⟩ : ((0, 1) : Cyc × ZMod 2) ∈ rels := (QuotientAddGroup.eq_zero_iff _).1 h
  simp only [AnyPiece.cls, Prod.mk.injEq] at hA
  obtain ⟨S, hS⟩ := A.glue hA.1
  refine ⟨S, _, hS, Int.not_even_iff_odd.1 fun he => ?_⟩
  rw [ZMod.intCast_eq_zero_iff_even.2 he] at hA
  exact absurd hA.2 (by decide)

/-! ### Laws in the free group -/

lemma tcyc_eq_ite {x c y : Lam} (h : IsPath x c y) :
    tcyc x c y = if 0 < dt x c then gen (Trail.raw (Base.mk' x c h.1) y h.2).graph
      else -gen (Trail.raw (Base.mk' x c h.1) y h.2).graph := tcyc_raw h h.2

lemma tcyc_shift {x c y : Lam} (m n : ℤ) (h : IsPath x c y) :
    tcyc x c (y + m • x + n • c) = tcyc x c y := by
  have h' : IsPath x c (y + m • x + n • c) := ⟨h.1, not_dep_add h.2 m n⟩
  rw [tcyc_eq_ite h, tcyc_eq_ite h']
  have : (Trail.raw (Base.mk' x c h.1) _ h'.2).graph = (Trail.raw (Base.mk' x c h.1) y h.2).graph := by
    funext p g k
    change (_ ∧ k = (Base.mk' x c h.1).rp p (g + (y + zs m x + zs n c))) = (_ ∧ _)
    have := Base.rp_shift (B := Base.mk' x c h.1) p (g + y) m n
    simp only [Base.mk'_x, Base.mk'_c] at this
    rw [← add_assoc, ← add_assoc, this]; rfl
  rw [this]

lemma tcyc_neg {x c y : Lam} (h : IsPath x c y) : tcyc x c (-y) = -tcyc x c y := by
  have h' : IsPath x c (-y) := ⟨h.1, not_dep_neg h.2⟩
  rw [tcyc_eq_ite h, tcyc_eq_ite h']
  have : gen (Trail.raw (Base.mk' x c h.1) (-y) h'.2).graph =
      -gen (Trail.raw (Base.mk' x c h.1) y h.2).graph := Trail.cyc_rev ⟨_, y, h.2⟩
  rw [this]; split_ifs <;> simp

lemma tcyc_exch {x c y : Lam} (h : IsPath x c y) (hc : IsBase c x) :
    tcyc c x y = -tcyc x c y := by
  have h' : IsPath c x y := ⟨hc, mt dep_comm.1 h.2⟩
  rw [tcyc_eq_ite h, tcyc_eq_ite h']
  have : (Trail.raw (Base.mk' c x hc) y h'.2).graph = (Trail.raw (Base.mk' x c h.1) y h.2).graph := by
    funext p g k
    apply propext
    change (_ ∧ k = (Base.mk' c x hc).rp p (g + y)) ↔ (_ ∧ _)
    rw [Base.rp_exch h.1 hc]
    exact and_congr_left' (Base.pres_exch h.1 hc p g)
  rw [this, dt_swap x c]
  have hne : dt x c ≠ 0 := mt dt_eq_zero.1 h.1.1
  rcases hne.lt_or_gt with hs | hs
  · rw [if_pos (neg_pos.2 hs), if_neg (not_lt.2 hs.le), neg_neg]
  · rw [if_neg (not_lt.2 (neg_lt_zero.2 hs).le), if_pos hs]

/-- The cobordism group of path systems. -/
def cob (hl : LadderExist) (hs : SwapExist) : Cob where
  Q := CobQ
  eps := cobe
  T x c y := cobc (tcyc x c y)
  eps_add_self := cobe_add_self
  sound := cobe_sound
  shift x c y m n h := congrArg cobc (tcyc_shift m n h)
  neg x c y h := by rw [tcyc_neg h, map_neg]
  exch x c y h hc := by rw [tcyc_exch h hc, map_neg]
  pants x c a b ha hb hab := by
    have := cobc_eq (pantsExist x c a b ha hb hab)
    rw [map_sub, map_add, sub_eq_iff_eq_add] at this
    rw [cobz_eq, this, add_right_comm, zsmul_cobe_add_self, zero_add]
  ladder i x y a b hx hy hxy := by
    have := cobc_zero (hl i x y a b hx hy hxy)
    have e : ∀ v, (if ell i v = 0 then 0 else cobc (tcyc x v y)) = cobc (lcyc i x y v) :=
      fun v => by unfold lcyc; split_ifs <;> simp
    simp only [e]
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at this
    exact this
  swap x u v h h' := by rw [← map_add]; exact cobc_zero (hs x u v h h')

theorem cobExists_of (h : StripsExist) : CobExists := ⟨cob h.1 h.2⟩

end GapLabelling.Shared
end
end
