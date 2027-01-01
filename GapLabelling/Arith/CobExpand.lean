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

public import GapLabelling.Arith.CobFrame

@[expose] public section

section
/-!
# The relation attached to three source vectors

`rel C g r s t` expands `0 = T (src g s) (src g r) (src g t)` in the frame and obtains a
relation between the classes `sym C h o i j` of triples of frame vectors and a multiple of
`C.eps`.
-/

noncomputable section

namespace GapLabelling.Arith.CobAlg

open GapLabelling.Shared Finset

variable (C : Cob)

/-- The class of `fr (h, o)`, `fr (!h, i)`, `fr (!h, j)`. -/
def sym (h : Bool) (o i j : Fin 6) : C.Q :=
  if i = j then 0 else C.T (fr (h, o)) (fr (!h, i)) (fr (!h, j))

/-- The alternating class of three frame vectors, zero when all lie in one half. -/
def tri (k l m : Ix) : C.Q :=
  if k.1 = l.1 then (if k.1 = m.1 then 0 else sym C m.1 m.2 k.2 l.2)
  else if k.1 = m.1 then sym C l.1 l.2 m.2 k.2 else sym C k.1 k.2 l.2 m.2

variable {C}

lemma isPath_sym (h : Bool) (o : Fin 6) {i j : Fin 6} (hij : i ≠ j) :
    IsPath (fr (h, o)) (fr (!h, i)) (fr (!h, j)) :=
  ⟨isBase_fr (by simp), not_dep_fr (by simp) (by simpa using hij)⟩

lemma sym_swap (h : Bool) (o i j : Fin 6) : sym C h o j i = -sym C h o i j := by
  unfold sym
  by_cases e : i = j
  · simp [e]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    exact T_swap (isPath_sym h o (Ne.symm e)) (isPath_sym h o e)

lemma sym_self (h : Bool) (o i : Fin 6) : sym C h o i i = 0 := ite_eq_left rfl

/-- `T (fr (h, a)) (fr (!h, c)) (fr (h, b)) = -sym C (!h) c a b`. -/
lemma T_exch_swap {h : Bool} {a b c : Fin 6} (hh : h ≠ !h) (hab : a ≠ b) :
    C.T (fr (h, a)) (fr (!h, c)) (fr (h, b)) = -sym C (!h) c a b := by
  have p1 : IsPath (fr (!h, c)) (fr (h, a)) (fr (h, b)) := by
    simpa using isPath_sym (!h) c hab
  rw [C.exch _ _ _ p1 (isBase_fr (k := (h, a)) (l := (!h, c)) hh), sym, ite_eq_right hab,
    Bool.not_not]

/-! ### Expansion in the frame -/

/-- `stepHom` of a vector expanded in the frame; the frame vectors satisfying `P` are killed. -/
lemma stepHom_fr {x c : Lam} (hb : IsBase x c) (v : Lam) (P : Ix → Prop) [DecidablePred P]
    (hP : ∀ l, P l → stepHom C x c (fr l) = 0) (hN : ∀ l, ¬ P l → ¬ Dep x c (fr l)) :
    stepHom C x c v = ∑ l, (if P l then 0 else crd v l) • C.T x c (fr l) -
      chg C ((∑ l, if P l then 0 else crd v l) * u0 x c) := by
  conv_lhs => rw [eq_sum_fr v]
  rw [map_sum, sum_mul, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [map_zm]
  split_ifs with h
  · simp [hP l h]
  · rw [stepHom_apply hb (hN l h), smul_sub, baseChg, ← map_zsmul, smul_eq_mul]

/-- Sum of the coordinates. -/
def tot (A : Ix → ℤ) : ℤ := ∑ k, A k

/-- Coefficient of `sym C h o i j` in the relation of the vectors with coordinates
`A`, `B`, `D`. -/
def coef (A B D : Ix → ℤ) (h : Bool) (o i j : Fin 6) : ℤ :=
  A (h, o) * (D (!h, i) * B (!h, j)) + A (!h, j) * (D (h, o) * B (!h, i)) +
    A (!h, i) * (D (!h, j) * B (h, o))

/-- Charge of the relation. -/
def chi (A B D : Ix → ℤ) : ℤ :=
  ∑ k, A k * ((1 - tot D + D k) * B (partner k) +
    D (partner k) * (1 - tot B + B k + B (partner k)))

lemma partner_ne (k : Ix) : partner k ≠ k := by
  obtain ⟨_ | _, r⟩ := k <;> simp [partner]

lemma sum_ite_ne (k : Ix) (D : Ix → ℤ) : ∑ l, (if l = k then 0 else D l) = tot D - D k := by
  rw [eq_sub_iff_add_eq, tot, ← add_sum_erase _ _ (mem_univ k), add_comm,
    ← add_sum_erase _ _ (mem_univ k), ite_eq_left rfl, zero_add]
  congr 1
  exact sum_congr rfl fun l hl => ite_eq_right (ne_of_mem_erase hl)

lemma sum_ite_ne₂ {k l : Ix} (hkl : k ≠ l) (B : Ix → ℤ) :
    ∑ m, (if m = k ∨ m = l then 0 else B m) = tot B - B k - B l := by
  have : ∀ m, (if m = k ∨ m = l then 0 else B m) =
      (if m = k then 0 else B m) - if m = l then B m else 0 := fun m => by
    by_cases h1 : m = k
    · subst h1; simp [hkl]
    · by_cases h2 : m = l
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [this, sum_sub_distrib, sum_ite_ne, sum_ite_eq', mem_univ, ite_true]

variable (g : Fin 7)

/-- Inner expansion: `T (fr k) (src g s) (fr l)`. -/
lemma inner (s : Fin 6) {k l : Ix} (hkl : k ≠ l) :
    C.T (fr k) (src g s) (fr l) = -(∑ m, co g s m • tri C k l m) +
      chg C (if l = partner k then 1 - tot (co g s) + co g s k + co g s l else 0) := by
  obtain ⟨h, a⟩ := k
  obtain ⟨h', b⟩ := l
  by_cases hh : h = h'
  · subst hh
    have hp : ((h, b) : Ix) ≠ partner (h, a) := by cases h <;> simp [partner]
    have hx := ell_fr (h, a)
    have hy := ell_fr_same (k := (h, a)) (l := (h, b)) rfl
    have hi' := indep_fr hkl
    rw [ite_eq_right hp, map_zero, add_zero, ← lad_of_ne hx hy hi' (ell_fr_src g s (h, a))]
    conv_lhs => rw [eq_sum_fr (src g s)]
    rw [map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [map_zm, crd_src, ← smul_neg]
    congr 1
    obtain ⟨h'', c⟩ := m
    by_cases hm : h = h''
    · subst hm
      rw [lad_of_eq hx hy hi' (ell_fr_same (k := (h, a)) (l := (h, c)) rfl)]
      simp [tri]
    · obtain rfl : h'' = !h := by cases h <;> cases h'' <;> simp_all
      rw [lad_of_ne hx hy hi' (ell_fr_opp (k := (h, a)) (l := (!h, c)) hm)]
      have hab : a ≠ b := fun e => hkl (by rw [e])
      have : tri C (h, a) (h, b) (!h, c) = sym C (!h) c a b := by cases h <;> simp [tri]
      rw [this, T_exch_swap hm hab]
  · obtain rfl : h' = !h := by cases h <;> cases h' <;> simp_all
    have hb : IsBase (fr (h, a)) (fr (!h, b)) := isBase_fr hh
    have nd : ∀ m : Ix, ¬ (m = (h, a) ∨ m = (!h, b)) → ¬ Dep (fr (h, a)) (fr (!h, b)) (fr m) :=
      fun m hm => not_dep_fr (fun e => hm (Or.inl e.symm)) (fun e => hm (Or.inr e.symm))
    have nds : ¬ Dep (fr (h, a)) (fr (!h, b)) (src g s) := fun e => by
      obtain ⟨j, hjk, hjl, hj⟩ := exists_co_ne g s (h, a) (!h, b)
      exact not_dep_of_crd j (by rwa [crd_src]) (by simp [crd_fr, hjk]) (by simp [crd_fr, hjl]) e
    rw [T_swap ⟨isBase_fr_src g s _, not_dep_src g s hkl⟩ ⟨hb, nds⟩, T_eq_stepHom ⟨hb, nds⟩,
      stepHom_fr hb _ (fun m => m = (h, a) ∨ m = (!h, b)) ?_ nd]
    · simp only [crd_src]
      have e1 : chg C (if ((!h, b) : Ix) = partner (h, a) then
            1 - tot (co g s) + co g s (h, a) + co g s (!h, b) else 0) =
          chg C ((∑ m, if m = (h, a) ∨ m = (!h, b) then 0 else co g s m) *
            u0 (fr (h, a)) (fr (!h, b))) - baseChg C (fr (h, a)) (fr (!h, b)) := by
        rw [sum_ite_ne₂ hkl, baseChg, ← map_sub]
        apply chg_congr
        have := u0_fr (h, a) (!h, b)
        split_ifs at this ⊢ <;> push_cast <;> simp only [this, zmod2_sub] <;> ring
      rw [e1]
      have e2 : ∑ m, (if m = (h, a) ∨ m = (!h, b) then 0 else co g s m) •
          C.T (fr (h, a)) (fr (!h, b)) (fr m) = ∑ m, co g s m • tri C (h, a) (!h, b) m := by
        refine sum_congr rfl fun m _ => ?_
        obtain ⟨h'', c⟩ := m
        by_cases hm : h'' = h
        · subst hm
          have : tri C (h'', a) (!h'', b) (h'', c) = sym C (!h'') b c a := by
            cases h'' <;> simp [tri]
          rw [this]
          by_cases hc : c = a
          · subst hc; simp [sym_self]
          · rw [ite_eq_right (by simp [hc]), T_exch_swap hh (Ne.symm hc), sym_swap, neg_neg]
        · obtain rfl : h'' = !h := by cases h <;> cases h'' <;> simp_all
          have : tri C (h, a) (!h, b) (!h, c) = sym C h a b c := by cases h <;> simp [tri]
          rw [this]
          by_cases hc : c = b
          · subst hc; simp [sym_self]
          · rw [ite_eq_right (by simp [hc]), sym, ite_eq_right (Ne.symm hc)]
      rw [e2]; abel
    · rintro m (rfl | rfl)
      · exact stepHom_left hb
      · exact stepHom_right hb

lemma ell_fam_fr : ∀ (g : Fin 7) (k : Ix), ell (fam g) (fr k) ≠ 0 := by decide +kernel

lemma not_dep_src_src {s t : Fin 6} (hst : s ≠ t) (k : Ix) :
    ¬ Dep (fr k) (src g s) (src g t) := fun e =>
  not_dep_of_ell (ell_src g s) (ell_src g t) (indep_src g hst) (ell_fam_fr g k) (dep_swap.1 e)

/-- Outer expansion: `T (fr k) (src g s) (src g t)`. -/
lemma outer {s t : Fin 6} (hst : s ≠ t) (k : Ix) :
    C.T (fr k) (src g s) (src g t) = -(∑ l, ∑ m, (co g t l * co g s m) • tri C k l m) +
      chg C ((1 - tot (co g t) + co g t k) * co g s (partner k) +
        co g t (partner k) * (1 - tot (co g s) + co g s k + co g s (partner k))) := by
  have hb := isBase_fr_src g s k
  rw [T_eq_stepHom ⟨hb, not_dep_src_src g hst k⟩,
    stepHom_fr hb _ (fun l => l = k) (fun l hl => by rw [hl]; exact stepHom_left hb)
      (fun l hl => not_dep_src g s (Ne.symm hl))]
  simp only [crd_src]
  have e1 : ∀ l, (if l = k then 0 else co g t l) • C.T (fr k) (src g s) (fr l) =
      -(∑ m, (co g t l * co g s m) • tri C k l m) +
        chg C (if l = partner k then
          co g t (partner k) * (1 - tot (co g s) + co g s k + co g s (partner k)) else 0) := by
    intro l
    by_cases hl : l = k
    · subst hl
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm (partner_ne l))]
      obtain ⟨h, a⟩ := l
      have : ∀ m, tri C (h, a) (h, a) m = 0 := fun m => by
        simp only [tri, ite_true, sym_self, ite_self]
      simp [this]
    · rw [ite_eq_right hl, inner g s (Ne.symm hl), smul_add, smul_neg, smul_sum, ← map_zsmul]
      simp only [mul_smul, smul_eq_mul]
      congr 2
      split_ifs with hp
      · rw [hp]
      · rw [mul_zero]
  have e2 : chg C ((1 - tot (co g t) + co g t k) * co g s (partner k)) =
      baseChg C (fr k) (src g s) -
        chg C ((∑ l, if l = k then 0 else co g t l) * u0 (fr k) (src g s)) := by
    rw [sum_ite_ne, baseChg, ← map_sub, ← crd_src g s, ← chg_u0_fr]
    congr 1; ring
  simp only [e1, sum_add_distrib, sum_neg_distrib, ← map_sum, sum_ite_eq', mem_univ, ite_true]
  rw [map_add, e2]; abel

/-- Regrouping a triple sum by the index alone in its half. -/
lemma sum_tri (A B D : Ix → ℤ) :
    ∑ k, ∑ l, ∑ m, (A k * (D l * B m)) • tri C k l m =
      ∑ h, ∑ o, ∑ i, ∑ j, coef A B D h o i j • sym C h o i j := by
  have sw : ∀ F : Fin 6 → Fin 6 → Fin 6 → C.Q,
      ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := fun F => by
    rw [sum_congr rfl fun a _ => sum_comm (s := univ) (t := univ) (f := F a), sum_comm]
  have sw' : ∀ F : Fin 6 → Fin 6 → Fin 6 → C.Q,
      ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c := fun F => (sw fun b c a => F a b c).symm
  simp only [sum_ix, tri, coef, add_smul, sum_add_distrib, Fintype.sum_bool]
  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true,
    ite_false, smul_zero, sum_const_zero, add_zero, zero_add]
  rw [sw' fun a b c => (A (false, a) * (D (true, b) * B (false, c))) • sym C true b c a,
    sw fun a b c => (A (false, a) * (D (false, b) * B (true, c))) • sym C true c a b,
    sw' fun a b c => (A (true, a) * (D (false, b) * B (true, c))) • sym C false b c a,
    sw fun a b c => (A (true, a) * (D (true, b) * B (false, c))) • sym C false c a b]
  abel

/-- The relation attached to three distinct source vectors of one family. -/
theorem rel {r s t : Fin 6} (hst : s ≠ t) :
    ∑ h, ∑ o, ∑ i, ∑ j, coef (co g r) (co g s) (co g t) h o i j • sym C h o i j +
      chg C (chi (co g r) (co g s) (co g t)) = 0 := by
  have hx := ell_src g s
  have hy := ell_src g t
  have hxy := indep_src g hst
  have e : lad C hx hy hxy (src g r) = 0 := lad_of_eq hx hy hxy (ell_src g r)
  rw [eq_sum_fr (src g r), map_sum] at e
  have e' : ∀ k, lad C hx hy hxy (zm (crd (src g r) k) (fr k)) =
      ∑ l, ∑ m, (co g r k * (co g t l * co g s m)) • tri C k l m +
      chg C (co g r k * ((1 - tot (co g t) + co g t k) * co g s (partner k) +
        co g t (partner k) * (1 - tot (co g s) + co g s k + co g s (partner k)))) := by
    intro k
    rw [map_zm, lad_of_ne hx hy hxy (ell_fam_fr g k), C.exch _ _ _ ⟨isBase_fr_src g s k,
      not_dep_src_src g hst k⟩ (isBase_src_fr g s k), outer g hst k, crd_src, neg_add,
      neg_neg, neg_chg, smul_add, ← map_zsmul, smul_eq_mul]
    simp only [smul_sum, ← mul_smul]
  rw [sum_congr rfl fun k _ => e' k, sum_add_distrib, ← map_sum, sum_tri] at e
  exact e

end GapLabelling.Arith.CobAlg
end
end
