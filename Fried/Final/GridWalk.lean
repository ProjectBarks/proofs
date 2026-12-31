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

public import Fried.Final.GridGlue

/-! Transports across seams and forward walks through the tiles of the grid. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Final

open Function Finset Fried.Growth

noncomputable section

open Classical

/-! ### Walks inside a patch -/

section
variable {A B Q U : Type} {G : HalfGluing A B Q}

/-- Walk up column `a`. -/
lemma adv_up (P : Patch G) {a : ℕ} (ha : a < P.M) (b : ℕ) (u : Fib G) :
    ∀ k, b + k ≤ P.N → Adv G k (P.ed false a b) (P.T (tree G) a b u) (P.ed false a (b + k))
      (P.T (tree G) a (b + k) u)
  | 0, _ => .refl _ _
  | k + 1, hk => by
    refine (adv_up P ha b u k (by omega)).trans (n := 1) (.up ?_)
    have h : b + k < P.N := by omega
    rw [← add_assoc, P.T_up_aux _ ha, P.ed_of_lt false a h, P.ed_succ false ha h]
    exact .refl _ _

lemma adv_right (P : Patch G) {b : ℕ} (hb : b < P.N) (a : ℕ) (u : Fib G) :
    ∀ k, a + k < P.M → Adv G 0 (P.c a b) (P.T (tree G) a b u) (P.c (a + k) b)
      (P.T (tree G) (a + k) b u)
  | 0, _ => .refl _ _
  | k + 1, hk => by
    refine (adv_right P hb a u k (by omega)).trans (n := 0) (.right ?_)
    rw [← add_assoc, P.T_right _ (by omega) hb.le, P.ed_of_lt false _ hb, P.right (a + k) b hk hb]
    exact .refl _ _

lemma adv_left (P : Patch G) {b : ℕ} (hb : b < P.N) (a : ℕ) (u : Fib G) :
    ∀ k, a + k < P.M → Adv G 0 (P.c (a + k) b) (P.T (tree G) (a + k) b u)
      (P.c a b) (P.T (tree G) a b u)
  | 0, _ => .refl _ _
  | k + 1, hk => by
    refine .left ?_
    rw [← add_assoc, ← P.right (a + k) b hk hb, Equiv.symm_apply_apply,
      P.T_right _ (by omega) hb.le, P.ed_of_lt false _ hb]
    have : leftF G (G.right (P.c (a + k) b))
        ((tree G).mv (false, P.c (a + k) b) (P.T (tree G) (a + k) b u)) =
        P.T (tree G) (a + k) b u := by
      unfold leftF; rw [Equiv.symm_apply_apply]
      exact mvF_rev (false, _) _
    erw [Equiv.Perm.mul_apply, this]
    exact adv_left P hb a u k (by omega)

lemma adv_side (P : Patch G) {a a' b : ℕ} (ha : a < P.M) (ha' : a' < P.M) (hb : b < P.N)
    (u : Fib G) : Adv G 0 (P.c a b) (P.T (tree G) a b u) (P.c a' b) (P.T (tree G) a' b u) := by
  rcases le_total a a' with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact adv_right P hb a u k ha'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact adv_left P hb a' u k ha

end

variable {ι E : Type} [Fintype E] {Z : Seams ι E} [Finite ι]

namespace Wt
variable (W : Wt Z) (hb : Z.NoBigon)

/-- The patch of tile `i`. -/
def patch (i : ι) : Patch (W.G hb) where
  M := W.n i false
  N := W.n i true
  M_pos := W.n_pos _ _
  N_pos := W.n_pos _ _
  c a b := (W.cell (i, a, b), false)
  right _ _ ha hb := W.perm_in false i ha hb
  up _ _ ha hb := W.perm_in true i hb ha

lemma patch_sz (i : ι) (d : Bool) : (W.patch hb i).sz d = W.n i d := by cases d <;> rfl

lemma patch_cd (i : ι) (d : Bool) (a b : ℕ) :
    (W.patch hb i).cd d a b = (W.cell (i, mk2 d a b), false) := by cases d <;> rfl

/-- The vertex index of side `s`. -/
def vs (i : ι) (d s : Bool) : ℕ := if s then W.n i d else 0

lemma vs_le (i : ι) (d s : Bool) : W.vs i d s ≤ W.n i d := by unfold vs; split_ifs <;> omega

/-- The grid vertex at index `k` along the side of `e`. -/
def sv (e : E) (k : ℕ) : ℕ × ℕ :=
  mk2 (Z.side e).2.1 (W.vs (Z.side e).1 (Z.side e).2.1 (Z.side e).2.2) k

/-- The grid vertex at the end `t` of `e`. -/
def ev (e : E) (t : Bool) : ℕ × ℕ := W.sv e (if t then W.off e + W.w e else W.off e)

lemma crossV_end (e : E) (t : Bool) :
    W.crossV e (if t then W.off e + W.w e else W.off e) =
      if xor t (Z.fl e) then W.off (Z.mt e) + W.w (Z.mt e) else W.off (Z.mt e) := by
  unfold crossV; rw [W.mt]; cases t <;> cases Z.fl e <;> simp

variable {U : Type} (C : Sys (W.G hb) U)

/-- Transport from the origin of tile `i` to vertex `v`. -/
def Tv (i : ι) (v : ℕ × ℕ) : Equiv.Perm U := (W.patch hb i).T C v.1 v.2

lemma Tv_mk2 (i : ι) (d : Bool) (a b : ℕ) :
    W.Tv hb C i (mk2 d a b) = (W.patch hb i).Td C d a b := by cases d <;> rfl

lemma Tv_sv (e : E) (k : ℕ) : W.Tv hb C (Z.side e).1 (W.sv e k) =
    (W.patch hb (Z.side e).1).Td C (!(Z.side e).2.1) k
      (W.vs (Z.side e).1 (Z.side e).2.1 (Z.side e).2.2) := by
  rw [sv, Tv_mk2, Patch.Td_swap]

/-- The frame of the edge along the side `s` of tile `i` across axis `d`. -/
lemma ed_side (i : ι) (d s : Bool) {k : ℕ} (hk : k < W.n i (!d)) :
    (W.patch hb i).ed (!d) k (W.vs i d s) =
      if s then W.perm d (W.cell (i, mk2 d (W.n i d - 1) k), false)
      else (W.cell (i, mk2 d 0 k), false) := by
  have hn := W.n_pos i d
  cases s
  · rw [vs, ite_eq_right (by simp), Patch.ed_of_lt _ _ _ (Patch.sz_pos _ _), Patch.cd_swap,
      patch_cd]; rfl
  · rw [vs, ite_eq_left rfl]
    conv_lhs => rw [show W.n i d = W.n i d - 1 + 1 by omega]
    rw [Patch.ed_succ _ _ (by rwa [patch_sz]) (by rw [Bool.not_not, patch_sz]; omega),
      Patch.cd_swap, patch_cd, Bool.not_not, fwd_G]; rfl

/-- The move along the side of `e` at `k`. -/
def smv (e : E) (k : ℕ) : Equiv.Perm U :=
  C.mv (!(Z.side e).2.1, (W.patch hb (Z.side e).1).ed (!(Z.side e).2.1) k
    (W.vs (Z.side e).1 (Z.side e).2.1 (Z.side e).2.2))

lemma Tv_succ (e : E) {k : ℕ} (hk : W.In e k) :
    W.Tv hb C (Z.side e).1 (W.sv e (k + 1)) = W.smv hb C e k * W.Tv hb C (Z.side e).1 (W.sv e k) := by
  rw [Tv_sv, Tv_sv]
  exact Patch.Td_fwd _ _ _ (by rw [patch_sz]; exact hk.2.trans_le (W.off_add_le_n e))
    (by rw [Bool.not_not, patch_sz]; exact W.vs_le _ _ _)

/-- The move along `e` at `k`, read in the outward frame. -/
lemma smv_out (e : E) {k : ℕ} (hk : W.In e k) :
    W.smv hb C e k = if (Z.side e).2.2 then C.mv (!(Z.side e).2.1, W.frIn e k)
      else (C.mv (!(Z.side e).2.1, W.frIn e k))⁻¹ := by
  have hk' := hk.2.trans_le (W.off_add_le_n e)
  rw [smv, W.ed_side hb _ _ _ hk', ← W.perm_out e hk, frOut]
  cases (Z.side e).2.2
  · simp only [near, Bool.not_false, Bool.false_eq_true, ite_false]
    have := mv_turn' C (!(Z.side e).2.1) (W.cell ((Z.side e).1, mk2 (Z.side e).2.1 0 k), false)
    rw [Bool.not_not, fwd_G] at this
    erw [this, inv_inv]
  · simp [near]

lemma frIn_mt (e : E) {k : ℕ} (hk : W.In e k) : W.frIn (Z.mt e) (W.cross e k) = halfTurn (W.frOut e k) := by
  unfold frIn frOut halfTurn
  rw [W.cross_cross hk, Z.fl_mt, Z.mt_ax, Z.mt_mt, Z.mt_hi]
  congr 1
  cases (Z.side e).2.2 <;> cases Z.fl e <;> rfl

lemma smv_mt (e : E) {k : ℕ} (hk : W.In e k) :
    W.smv hb C (Z.mt e) (W.cross e k) =
      if Z.fl e then (W.smv hb C e k)⁻¹ else W.smv hb C e k := by
  rw [W.smv_out hb C _ (W.in_cross hk), W.smv_out hb C _ hk, W.frIn_mt e hk, Z.mt_ax, Z.mt_hi,
    ← W.perm_out e hk]
  have := mv_turn C (!(Z.side e).2.1) (W.frOut e k)
  rw [Bool.not_not, fwd_G] at this
  rw [this]
  cases (Z.side e).2.2 <;> cases Z.fl e <;> simp

/-- Transport from the origin of the tile of `e` to that of its mate. -/
def tau (e : E) : Equiv.Perm U :=
  (W.Tv hb C (Z.side (Z.mt e)).1 (W.sv (Z.mt e) (W.crossV e (W.off e))))⁻¹ *
    W.Tv hb C (Z.side e).1 (W.sv e (W.off e))

lemma tau_eq (e : E) {k : ℕ} (h1 : W.off e ≤ k) (h2 : k ≤ W.off e + W.w e) :
    (W.Tv hb C (Z.side (Z.mt e)).1 (W.sv (Z.mt e) (W.crossV e k)))⁻¹ *
      W.Tv hb C (Z.side e).1 (W.sv e k) = W.tau hb C e := by
  obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le h1
  subst hm'
  refine Patch.const_ratio (n := W.w e)
    (f := fun m => W.Tv hb C (Z.side e).1 (W.sv e (W.off e + m)))
    (g := fun m => W.Tv hb C (Z.side (Z.mt e)).1 (W.sv (Z.mt e) (W.crossV e (W.off e + m))))
    (fun m hm => ?_) m (by omega)
  have hk : W.In e (W.off e + m) := ⟨by omega, by omega⟩
  have hk' := W.in_cross hk
  refine ⟨W.smv hb C e (W.off e + m), W.Tv_succ hb C e hk, ?_⟩
  have h3 := W.smv_mt hb C e hk
  have h4 := W.Tv_succ hb C _ hk'
  rw [h3] at h4
  unfold cross crossV at *
  cases hfl : Z.fl e
  · simp only [hfl, Bool.false_eq_true, ite_false] at h4 ⊢
    rw [show W.off (Z.mt e) + (W.off e + (m + 1) - W.off e) =
      W.off (Z.mt e) + (W.off e + m - W.off e) + 1 by omega, h4]
  · simp only [hfl, ite_true] at h4 ⊢
    rw [show W.off (Z.mt e) + (W.w e - (W.off e + m - W.off e)) =
      W.off (Z.mt e) + (W.w e - 1 - (W.off e + m - W.off e)) + 1 by omega, h4,
      mul_inv_cancel_left, show W.off (Z.mt e) + (W.w e - (W.off e + (m + 1) - W.off e)) =
      W.off (Z.mt e) + (W.w e - 1 - (W.off e + m - W.off e)) by omega]

lemma tau_end (e : E) (t : Bool) :
    (W.Tv hb C (Z.side (Z.mt e)).1 (W.ev (Z.mt e) (xor t (Z.fl e))))⁻¹ *
      W.Tv hb C (Z.side e).1 (W.ev e t) = W.tau hb C e := by
  rw [ev, ev, ← crossV_end]
  exact W.tau_eq hb C e (by split_ifs <;> omega) (by split_ifs <;> omega)

lemma tau_mt (e : E) : W.tau hb C (Z.mt e) = (W.tau hb C e)⁻¹ := by
  rw [← W.tau_end hb C (Z.mt e) (xor false (Z.fl e)), ← W.tau_end hb C e false, Z.mt_mt, Z.fl_mt]
  simp

/-! ### Oriented tiles -/

/-- The patch of tile `i`, turned if `o`. -/
def op (i : ι) (o : Bool) : Patch (W.G hb) := if o then (W.patch hb i).turn else W.patch hb i

/-- Transport from the origin of tile `i` to vertex `(a, b)` of the oriented patch. -/
def oT (i : ι) (o : Bool) (a b : ℕ) : Equiv.Perm U :=
  (W.op hb i o).T C a b * if o then W.Tv hb C i (W.n i false, W.n i true) else 1

lemma op_M (i : ι) (o : Bool) : (W.op hb i o).M = W.n i false := by cases o <;> rfl
lemma op_N (i : ι) (o : Bool) : (W.op hb i o).N = W.n i true := by cases o <;> rfl

lemma patch_sz' (i : ι) (o d : Bool) : (W.op hb i o).sz d = W.n i d := by
  cases o <;> cases d <;> rfl

/-- Column of the oriented patch. -/
def oc (i : ι) (o : Bool) (k : ℕ) : ℕ := if o then W.n i false - 1 - k else k

lemma oc_lt {i : ι} (o : Bool) {k : ℕ} (hk : k < W.n i false) : W.oc i o k < W.n i false := by
  unfold oc; split_ifs <;> omega

lemma op_c (i : ι) (o : Bool) {k b : ℕ} (hk : k < W.n i false) (hb' : b < W.n i true) :
    (W.op hb i o).c (W.oc i o k) b =
      (W.cell (i, k, if o then W.n i true - 1 - b else b), o) := by
  cases o
  · rfl
  · change halfTurn (W.cell (i, W.n i false - 1 - (W.n i false - 1 - k), W.n i true - 1 - b),
      false) = _
    rw [show W.n i false - 1 - (W.n i false - 1 - k) = k by omega]; rfl

lemma oT_eq (i : ι) (o : Bool) {k b : ℕ} (hk : k < W.n i false) (hb' : b ≤ W.n i true) :
    W.oT hb C i o (W.oc i o k) b =
      W.Tv hb C i (if o then (k + 1, W.n i true - b) else (k, b)) := by
  cases o
  · simp [oT, op, oc, Tv]
  · simp only [oT, op, oc, Tv, ite_true]
    rw [Patch.T_turn _ _ (by change _ ≤ W.n i false; omega) hb']
    erw [inv_mul_cancel_right]
    rw [show (W.patch hb i).M - (W.n i false - 1 - k) = k + 1 by
      change W.n i false - _ = _; omega]
    rfl

/-- Crossing tile `i` completely in direction `o` and entering the tile across `e`. -/
lemma adv_cross (e : E) {i : ι} {o : Bool} (he : Z.side e = (i, true, !o))
    (u : Fib (W.G hb)) :
    Adv (W.G hb) (W.n i true) ((W.op hb i o).c 0 0) (W.oT hb (tree _) i o 0 0 u)
      ((W.op hb (Z.side (Z.mt e)).1 (xor o (Z.fl e))).c 0 0)
      (W.oT hb (tree _) (Z.side (Z.mt e)).1 (xor o (Z.fl e)) 0 0 (W.tau hb (tree _) e u)) := by
  have hk := W.in_off e
  have hk' := W.in_cross hk
  have hax : (Z.side (Z.mt e)).2.1 = true := by rw [Z.mt_ax, he]
  have hs' : (Z.side (Z.mt e)).2.2 = xor o (Z.fl e) := by rw [Z.mt_hi, he]; simp
  have h1 : W.off e < W.n i false := by
    have := hk.2.trans_le (W.off_add_le_n e); rwa [he] at this
  have h2 : W.cross e (W.off e) < W.n (Z.side (Z.mt e)).1 false := by
    have := hk'.2.trans_le (W.off_add_le_n _); rwa [hax] at this
  have hN := W.n_pos i true
  have hc := W.oc_lt o h1
  have hc' := W.oc_lt (xor o (Z.fl e)) h2
  have s1 := adv_side (W.op hb i o) (W.op hb i o).M_pos (by rwa [op_M]) (W.op hb i o).N_pos
    ((if o then W.Tv hb (tree _) i (W.n i false, W.n i true) else 1) u)
  have s2 := adv_up (W.op hb i o) (a := W.oc i o (W.off e)) (by rwa [op_M]) 0
    ((if o then W.Tv hb (tree _) i (W.n i false, W.n i true) else 1) u) (W.n i true)
    (by rw [op_N]; omega)
  rw [Patch.ed_of_lt _ _ _ (W.op hb i o).N_pos, zero_add] at s2
  have e1 : (W.op hb i o).ed false (W.oc i o (W.off e)) (W.n i true) = W.frIn e (W.off e) := by
    rw [← W.perm_out e hk, he]
    conv_lhs => rw [show W.n i true = W.n i true - 1 + 1 by omega]
    rw [Patch.ed_succ _ _ (by rw [patch_sz'] ; exact hc) (by change _ < (W.op hb i o).sz true; rw [patch_sz']; omega)]
    change W.perm true ((W.op hb i o).c _ _) = _
    rw [W.op_c hb i o h1 (by omega), frOut, he]
    cases o <;> simp [near, mk2]
  have e2 : W.frIn e (W.off e) = (W.op hb (Z.side (Z.mt e)).1 (xor o (Z.fl e))).c
      (W.oc (Z.side (Z.mt e)).1 (xor o (Z.fl e)) (W.cross e (W.off e))) 0 := by
    rw [W.op_c hb _ _ h2 (W.n_pos _ _), frIn, he, hs']
    simp only [Bool.not_not, mk2, ite_true, near, Nat.sub_zero]
  have e3 : W.oT hb (tree _) i o (W.oc i o (W.off e)) (W.n i true) =
      W.oT hb (tree _) (Z.side (Z.mt e)).1 (xor o (Z.fl e))
        (W.oc (Z.side (Z.mt e)).1 (xor o (Z.fl e)) (W.cross e (W.off e))) 0 * W.tau hb (tree _) e := by
    have hw := W.pos e
    have t2 := W.tau_eq hb (tree _) e (k := if o then W.off e + 1 else W.off e)
      (by split_ifs <;> omega) (by split_ifs <;> omega)
    rw [← t2, W.oT_eq hb _ _ _ h1 le_rfl, W.oT_eq hb _ _ _ h2 (Nat.zero_le _),
      sv, sv, he, hax, hs']
    have t3 : (if xor o (Z.fl e) then (W.cross e (W.off e) + 1, W.n (Z.side (Z.mt e)).1 true - 0)
        else (W.cross e (W.off e), 0)) = mk2 true (W.vs (Z.side (Z.mt e)).1 true (xor o (Z.fl e)))
          (W.crossV e (if o then W.off e + 1 else W.off e)) := by
      unfold cross crossV
      cases o <;> cases Z.fl e <;> simp [vs, mk2] <;> omega
    rw [t3, mul_inv_cancel_left]
    cases o <;> simp [vs, mk2]
  have s3 := adv_side (W.op hb (Z.side (Z.mt e)).1 (xor o (Z.fl e))) (by rwa [op_M])
    (W.op hb (Z.side (Z.mt e)).1 (xor o (Z.fl e))).M_pos (W.op hb (Z.side (Z.mt e)).1 (xor o (Z.fl e))).N_pos
    ((if xor o (Z.fl e) then W.Tv hb (tree _) (Z.side (Z.mt e)).1
      (W.n (Z.side (Z.mt e)).1 false, W.n (Z.side (Z.mt e)).1 true) else 1)
      (W.tau hb (tree _) e u))
  rw [e1, e2] at s2
  have e4 := congrArg (fun σ : Equiv.Perm (Fib (W.G hb)) => σ u) e3
  simp only [oT, Equiv.Perm.mul_apply] at e4 ⊢
  rw [e4] at s2
  simpa using (s1.trans s2).trans s3

end Wt
end
end Fried.Final
