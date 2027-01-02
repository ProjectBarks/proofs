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

public import ThinPart.Shared.Gen.Orb

@[expose] public section

set_option linter.all false

/-!
# Fixed points of a Galois action are products of exponentials of fixed unipotent vectors

`Gal.Cyc.wd`: every fixed point of `P.G0` is a product of at most `8 r + 3` exponentials of
fixed vectors supported on positive or on negative roots. `Gal.Cyc.mem_closure` states the same
for the generated subgroup. The hypotheses `Gal.Cyc` follow from `Gal.cyc_of_fin`,
`Gal.cyc_of_frob'`, `Gal.cyc_of_root`.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Gen

open Module Finset Matrix Function ThinPart LieArith LieArith.Cv LieArith.Cv.Rep
open Shared.Tor (cst ev_cst pr pr_self)

noncomputable section

theorem it_comm {α : Type} (f : α → α) (a b : ℕ) (x : α) : f^[a] (f^[b] x) = f^[a + b] x :=
  (iterate_add_apply f a b x).symm

theorem trc_eq {V : Type} [AddCommGroup V] (f : V →+ V) {n k : ℕ} (hk : k < n) (v : V) :
    trc f n v = f^[k] v + ∑ l ∈ (range n).erase k, f^[l] v :=
  (add_sum_erase _ (fun l => f^[l] v) (mem_range.2 hk)).symm

variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F} {Q : Coef X F}
  {M : Submonoid (Mat X.n F)}

theorem pos_br {x y : Vec X.D F} (hx : Pos x) (hy : Pos y) : Pos (br P.c x y) :=
  (P.upV_br hx hy).mono (by norm_num)

theorem neg_br {x y : Vec X.D F} (hx : Neg x) (hy : Neg y) : Neg (br P.c x y) :=
  (P.upV_br hx hy).mono (by norm_num)

namespace Gal
variable (G : Gal P)

/-! ### Transport along the action -/

theorem f_H (j : Fin X.S.r) : G.f (P.H (hs X j)) = P.H (hs X (G.ps j)) := by
  rw [H_s, H_s]
  refine (G.tr.map_cart_eq P.hc P.hc _).trans (congrArg _ (X.S.ev_inj (funext fun i => ?_)))
  obtain ⟨i, rfl⟩ := G.π.surjective i
  rw [G.aut.ev_act, ev_cst, ← π_s, show (fun j' => G.tr.σ (cst F (X.S.cor (X.S.s j)) j')) =
    cst F (X.S.cor (X.S.s j)) from funext fun _ => map_intCast _ _, ev_cst]
  exact congrArg _ (G.pr_it 1 i _).symm

theorem it_H (k : ℕ) (j : Fin X.S.r) : G.f^[k] (P.H (hs X j)) = P.H (hs X (G.ps^[k] j)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, f_H]

theorem up_it (k : ℕ) {j : Fin X.S.r} {e : Vec X.D F} (h : OnL P (X.S.s j) e) :
    OnL P (X.S.s (G.ps^[k] j)) (G.f^[k] e) := G.it_s k j ▸ G.onL_it k h

theorem dn_it (k : ℕ) {j : Fin X.S.r} {e : Vec X.D F} (h : OnL P (X.S.neg (X.S.s j)) e) :
    OnL P (X.S.neg (X.S.s (G.ps^[k] j))) (G.f^[k] e) := by
  have := G.onL_it k h; rwa [it_neg, it_s] at this

theorem cl_it (k : ℕ) {C C' : Fin X.S.r → Prop} (hC : ∀ l, C l → C' (G.ps^[k] l))
    {x : Vec X.D F} (h : Cl P C x) : Cl P C' (G.f^[k] x) := by
  induction h with
  | zero => rw [iterate_map_zero]; exact .zero
  | up h => exact (G.up_it k (onL_e _)).cl_up (hC _ h)
  | dn h => exact (G.dn_it k (onL_e _)).cl_dn (hC _ h)
  | add _ _ h h' => rw [iterate_map_add]; exact .add h h'
  | smul r _ h => rw [smul_it]; exact .smul _ h
  | brk _ _ h h' => rw [br_it]; exact .brk h h'

variable {G}

theorem t3_it (k : ℕ) {j : Fin X.S.r} {e f : Vec X.D F}
    (t : T3 P (hs X j) e f) : T3 P (hs X (G.ps^[k] j)) (G.f^[k] e) (G.f^[k] f) where
  ef := by rw [← G.br_it, t.ef, it_H]
  he := by rw [← it_H, ← G.br_it, t.he, smul_it, ← pw_apply, map_ofNat]
  hf := by rw [← it_H, ← G.br_it, t.hf, smul_it, ← pw_apply, map_neg, map_ofNat]

theorem fix_s {j : Fin X.S.r} {k : ℕ} (h : G.ps^[k] j = j) : G.π^[k] (X.S.s j) = X.S.s j := by
  rw [it_s, h]

/-- A triple fixed by a power of the action. -/
theorem Cyc.exists_T3 {n : ℕ} (h : G.Cyc n) {j : Fin X.S.r} {k : ℕ} (hj : G.ps^[k] j = j) :
    ∃ e f, OnL P (X.S.s j) e ∧ OnL P (X.S.neg (X.S.s j)) f ∧ T3 P (hs X j) e f ∧
      G.f^[k] e = e ∧ G.f^[k] f = f := by
  obtain ⟨e, he, hfe⟩ := h.exists_fix (fix_s hj)
  obtain ⟨f, hf, t⟩ := Gen.exists_T3 j he
  have t' := t3_it (G := G) k t
  have hf' := G.dn_it k hf
  rw [hj, hfe] at t'
  rw [hj] at hf'
  exact ⟨e, f, he, hf, t, hfe, t'.unique t hf' hf⟩

/-! ### Torus points supported on one orbit -/

variable (G) in
/-- A fixed torus point with value `t` at `j`, trivial off the orbit of `j`, of length `n`. -/
def Stp (j : Fin X.S.r) (n : ℕ) (t : F) : Prop :=
  ∃ z, G.Eqv z ∧ G.Wd n (P.T z) ∧ (z j : F) = t ∧ ∀ l ∉ G.orb j, z l = 1

theorem Stp.mul {j : Fin X.S.r} {n n' : ℕ} {t t' : F} (h : G.Stp j n t) (h' : G.Stp j n' t') :
    G.Stp j (n + n') (t * t') := by
  obtain ⟨z, a, b, c, d⟩ := h
  obtain ⟨z', a', b', c', d'⟩ := h'
  exact ⟨z * z', fun l => by simp [a l, a' l], by rw [map_mul]; exact b.mul b', by simp [c, c'],
    fun l hl => by simp [d l hl, d' l hl]⟩

theorem Stp.mono {j : Fin X.S.r} {n n' : ℕ} {t : F} (h : G.Stp j n t) (hn : n ≤ n') :
    G.Stp j n' t := let ⟨z, a, b, c⟩ := h; ⟨z, a, b.mono hn, c⟩

/-- From a component to the whole orbit. -/
theorem Cmp.stp (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {j : Fin X.S.r} {m : ℕ} (h : G.Cmp j m)
    {x y : Vec X.D F} (hx : Pos x) (hy : Neg y) (cx : Cl P (G.cmp j m) x)
    (cy : Cl P (G.cmp j m) y) (fx : G.f^[m] x = x) (fy : G.f^[m] y = y) {t : F} (ht : t ≠ 0)
    (e : ∀ k, cf Q (P.E (G.f^[k] x) * P.E (G.f^[k] y)) (G.ps^[k] j) = G.σ^[k] t) :
    G.Stp j 4 t := by
  have tx : Pos (trc G.f m x) := upV_sum _ fun l _ => G.pos_it l hx
  have ty : Neg (trc G.f m y) := upV_sum _ fun l _ => G.neg_it l hy
  have hon : ∀ a, cf Q (P.E (trc G.f m x) * P.E (trc G.f m y)) (G.ps^[a] j) = G.σ^[a] t :=
    fun a => by
    obtain ⟨k, c, hk, rfl⟩ : ∃ k c, k < m ∧ a = k + m * c :=
      ⟨_, _, Nat.mod_lt a h.1, (Nat.mod_add_div a m).symm⟩
    have hmem : G.cmk j m k (G.ps^[k + m * c] j) := ⟨_, ⟨c, rfl⟩, it_comm _ _ _ _⟩
    have nr : ¬ G.rst j m k (G.ps^[k + m * c] j) := fun hr => (h.orth hk _ _ hmem hr).1 rfl
    have one : ∀ {w}, Cl P (G.cmp j m) w → Cl P (G.cmk j m k) (G.f^[k] w) :=
      G.cl_it k fun i hi => ⟨i, hi, rfl⟩
    have r : ∀ {w}, Cl P (G.cmp j m) w →
        Cl P (G.rst j m k) (∑ l ∈ (range m).erase k, G.f^[l] w) := fun cw =>
      Cl.sum _ fun l hl => G.cl_it l (fun i hi =>
        ⟨l, mem_range.1 (mem_of_mem_erase hl), ne_of_mem_erase hl, i, hi, rfl⟩) cw
    rw [trc_eq _ hk, trc_eq _ hk, cf_add (G.pos_it k hx) (G.neg_it k hy)
      (upV_sum _ fun l _ => G.pos_it l hx) (upV_sum _ fun l _ => G.neg_it l hy)
      ((one cx).comm hS (h.orth hk) (r cx)) ((one cy).comm hS (h.orth hk) (r cy))
      (by rw [br_swap P.hc, (one cy).comm hS (h.orth hk) (r cx), neg_zero])
      ((r cx).kill hQ nr) ((r cy).kill hQ nr), ← e, iterate_add_apply G.f, iterate_add_apply G.f,
      fix_mul fx (dvd_mul_right m c), fix_mul fy (dvd_mul_right m c)]
  have off : ∀ l ∉ G.orb j, cf Q (P.E (trc G.f m x) * P.E (trc G.f m y)) l = 1 := fun l hl =>
    cf_of_kill hQ tx ty (Cl.kill hQ (C := (· ∈ G.orb j)) hl (Cl.sum _ fun k _ =>
      G.cl_it k (fun i ⟨a, e⟩ => e ▸ (G.it_mem_orb_iff k j _).2 (G.it_mem_orb _ j)) cy))
  obtain ⟨z, hz, hw, hc⟩ := exists_T hQ hS tx ty (trc_fix G.f fx) (trc_fix G.f fy) fun l => by
    by_cases hl : l ∈ G.orb j
    · obtain ⟨k, rfl⟩ := G.mem_orb.1 hl
      rw [hon, ← pw_apply]; exact (map_ne_zero _).2 ht
    · rw [off l hl]; exact one_ne_zero
  exact ⟨z, hz, hw, (hc j).trans (hon 0), fun l hl => Units.ext ((hc l).trans (off l hl))⟩

/-! ### The two kinds of components -/

theorem Cyc.stp_one {n : ℕ} (h : G.Cyc n) (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {j : Fin X.S.r}
    {m : ℕ} (hc : G.Cmp j m) (hj : G.ps^[m] j = j) {t : F} (ht : t ≠ 0) (hft : G.σ^[m] t = t) :
    G.Stp j 4 t := by
  obtain ⟨e, f, he, hf, T, fe, ff⟩ := h.exists_T3 hj
  have ue := he.pos (hgt_s_pos j)
  have uf := hf.neg (hgt_s_pos j)
  refine hc.stp hQ hS (ue.smul (t - 1)) uf ((he.cl_up (G.cmp_self j m)).smul _)
    (hf.cl_dn (G.cmp_self j m)) (by rw [smul_it, fe, iterate_map_sub, iterate_map_one, hft]) ff ht
    fun k => ?_
  rw [smul_it, cf_one hQ (t3_it k T) (G.pos_it k ue) (G.neg_it k uf), iterate_map_sub,
    iterate_map_one]
  ring

/-- An anti-invariant scalar. -/
theorem Cyc.exists_anti {n : ℕ} (h : G.Cyc n) {j : Fin X.S.r} {m : ℕ} (hm : 0 < m)
    (hN : minimalPeriod G.ps j = m + m) : ∃ d : F, d ≠ 0 ∧ G.σ^[m] d = -d := by
  obtain ⟨x, hx, hfx⟩ := h.fix (X.S.s j)
  have h1 := G.it_fix hx hfx
  rw [it_s] at h1
  obtain ⟨q, rfl⟩ : m + m ∣ n := hN ▸ per_dvd.1 (X.S.s_inj h1)
  have hq : 0 < q := Nat.pos_of_mul_pos_left h.ord.1
  obtain ⟨s, hs, hne⟩ := h.ord.2 m hm (lt_of_lt_of_le (Nat.lt_add_of_pos_left hm)
    (Nat.le_mul_of_pos_right _ hq))
  let τ := (pw G.σ (m + m)).toAddMonoidHom
  have hτ : ∀ l a, τ^[l] a = G.σ^[(m + m) * l] a := fun l a => by
    rw [iterate_mul, show (τ : F → F) = G.σ^[m + m] from funext (pw_apply _ _)]
  have : ∃ w, G.σ^[m + m] w = w ∧ G.σ^[m] w ≠ w := by
    by_contra! H
    let c : ℕ → F := fun i => if i % (m + m) = 0 then G.σ^[i] s else
      if i % (m + m) = m then -G.σ^[i] s else 0
    have hsum : ∀ (u : ℕ → F) (b : ℕ), b < m + m →
        ∑ i ∈ range ((m + m) * q), (if i % (m + m) = b then u i else 0) =
          ∑ l ∈ range q, u ((m + m) * l + b) := fun u b hb => by
      rw [← sum_filter, show (range ((m + m) * q)).filter (· % (m + m) = b) =
        (range q).image fun l => (m + m) * l + b from ?_, sum_image fun _ _ _ _ e =>
          Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel e)]
      ext i
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hi, rfl⟩
        exact ⟨i / (m + m), Nat.div_lt_of_lt_mul hi, Nat.div_add_mod i _⟩
      · rintro ⟨l, hl, rfl⟩
        refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
        calc (m + m) * l + b < (m + m) * (l + 1) := by rw [Nat.mul_succ]; omega
          _ ≤ _ := Nat.mul_le_mul_left _ hl
    have := h.ord.ded c (fun a ha => ?_) 0 h.ord.1
    · simp [c] at this
      exact hne (by rw [this, iterate_map_zero])
    have hfix : G.σ^[m + m] (trc τ q (a * s)) = trc τ q (a * s) := by
      rw [← pw_apply]; exact trc_fix τ (by rw [hτ, iterate_map_mul, ha, hs])
    have h0 := sub_eq_zero.2 (H _ hfix).symm
    rw [trc, ← pw_apply, map_sum] at h0
    rw [sum_congr rfl (g := fun i => (if i % (m + m) = 0 then G.σ^[i] (a * s) else 0) -
      if i % (m + m) = m then G.σ^[i] (a * s) else 0) fun i _ => ?_, sum_sub_distrib,
      hsum _ 0 (by omega), hsum _ m (by omega), ← h0]
    · simp only [add_zero, hτ, pw_apply, it_comm, add_comm m]
    · simp only [c, iterate_map_mul]
      split_ifs <;> first | omega | ring
  obtain ⟨w, hw, hne⟩ := this
  refine ⟨w - G.σ^[m] w, sub_ne_zero.2 hne.symm, ?_⟩
  rw [iterate_map_sub, it_comm, hw, neg_sub]

theorem Cyc.stp_two {n : ℕ} (h : G.Cyc n) (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {j : Fin X.S.r}
    {m : ℕ} (hN : minimalPeriod G.ps j = m + m) (hc : G.Cmp j m) (hjl : j ≠ G.ps^[m] j)
    (c1 : X.S.C (G.ps^[m] j) j = -1) (c2 : X.S.C j (G.ps^[m] j) = -1) {t : F} (ht : t ≠ 0)
    (hft : G.σ^[m + m] t = t) : G.Stp j 8 t := by
  have hj : G.ps^[m + m] j = j := hN ▸ per_fix _ j
  obtain ⟨e, f, he, hf, T, fe, ff⟩ := h.exists_T3 hj
  obtain ⟨d, hd, hd'⟩ := h.exists_anti hc.1 hN
  have ue := he.pos (hgt_s_pos j)
  have uf := hf.neg (hgt_s_pos j)
  have cj := G.cmp_self j m
  have cl : G.cmp j m (G.ps^[m] j) := ⟨1, by rw [mul_one]⟩
  have ce := he.cl_up cj
  have cf' := hf.cl_dn cj
  have ce2 := (G.up_it m he).cl_up cl
  have cf2 := (G.dn_it m hf).cl_dn cl
  have stp : ∀ {t : F}, t ≠ 0 → Qd (pw G.σ m) d t → G.Stp j 4 t := by
    rintro t ht ⟨a, c, ha, hc', rfl⟩
    simp only [pw_apply, it_comm] at ha hc' ht ⊢
    have ue2 := G.pos_it m ue
    have uf2 := G.neg_it m uf
    refine hc.stp hQ hS (x := a • e + G.σ^[m] a • G.f^[m] e + c • br P.c e (G.f^[m] e))
      (y := d • br P.c (G.f^[m] f) f) (((ue.smul _).add (ue2.smul _)).add ((pos_br ue ue2).smul _))
      ((neg_br uf2 uf).smul _) ((((ce.smul _).add (ce2.smul _))).add ((ce.brk ce2).smul _))
      ((cf2.brk cf').smul _) ?_ ?_ ht fun k => ?_
    · rw [iterate_map_add, iterate_map_add, smul_it, smul_it, smul_it, br_it, it_comm G.σ, ha,
        it_comm G.f, fe, hc', br_swap P.hc (G.f^[m] e) e, smul_neg, neg_smul, neg_neg,
        add_comm (G.σ^[m] a • G.f^[m] e)]
    · rw [smul_it, br_it, it_comm G.f, ff, hd', br_swap P.hc f, smul_neg, neg_smul, neg_neg]
    · simp only [iterate_map_add, smul_it, br_it]
      rw [it_comm G.f k m, it_comm G.f k m, add_comm k m, ← it_comm G.f m k, ← it_comm G.f m k,
        cf_two hQ hS (l := G.ps^[m] (G.ps^[k] j))
          (by rw [it_comm, add_comm m, ← it_comm]; exact (G.ps.injective.iterate k).ne hjl)
          (by rw [it_comm, add_comm m, ← it_comm, C_it, c1])
          (by rw [it_comm, add_comm m, ← it_comm, C_it, c2])
          (G.up_it k he) (G.dn_it k hf) (G.up_it m (G.up_it k he)) (G.dn_it m (G.dn_it k hf))
          (t3_it k T) (t3_it m (t3_it k T))]
      simp only [← pw_apply G.σ k, map_add, map_one, map_mul, map_div₀, map_ofNat]
  rcases qd_split (τ := pw G.σ m) hd (by rwa [pw_apply]) (t := t)
    (by rwa [pw_apply, pw_apply, it_comm]) with h1 | ⟨s, hs, h1, h2⟩
  · exact (stp ht h1).mono (by norm_num)
  · have := (stp hs h1).mul (stp (div_ne_zero ht hs) h2)
    rwa [mul_div_cancel₀ _ hs] at this

theorem Cyc.stp {n : ℕ} (h : G.Cyc n) (hQ : Coef.Ok P Q M) (hS : Sgn X.S) (j : Fin X.S.r)
    {t : F} (ht : t ≠ 0) (hft : G.σ^[minimalPeriod G.ps j] t = t) : G.Stp j 8 t := by
  rcases G.exists_cmp hS j with ⟨hc, -⟩ | ⟨m, hN, hc, hjl, c1, c2⟩
  · exact (h.stp_one hQ hS hc (per_fix _ j) ht hft).mono (by norm_num)
  · exact h.stp_two hQ hS hN hc hjl c1 c2 ht (hN ▸ hft)

/-! ### The torus -/

theorem Cyc.wd_T_aux {n : ℕ} (h : G.Cyc n) (hQ : Coef.Ok P Q M) (hS : Sgn X.S) (k : ℕ) :
    ∀ (z : Fin X.S.r → Fˣ) (s : Finset (Fin X.S.r)), G.Eqv z → s.card ≤ k →
      (∀ l, z l ≠ 1 → l ∈ s) → G.Wd (8 * k) (P.T z) := by
  induction k with
  | zero =>
    intro z s _ hs hz
    rw [card_eq_zero.1 (Nat.le_zero.1 hs)] at hz
    rw [show z = 1 from funext fun l => by_contra fun h => by simpa using hz l h, map_one]
    exact Wd.one _
  | succ k ih =>
    intro z s he hs hz
    by_cases h1 : z = 1
    · rw [h1, map_one]; exact Wd.one _
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h1
    have hft := he.it (minimalPeriod G.ps j) j
    rw [per_fix] at hft
    obtain ⟨w, hw, ww, wj, wl⟩ := h.stp hQ hS j (z j).ne_zero hft.symm
    have := ih (z * w⁻¹) (s.erase j) (fun l => by simp [he l, hw l])
      (by rw [card_erase_of_mem (hz j hj)]; omega) fun l hl => mem_erase.2 ⟨fun e => hl (by
        subst e; rw [Pi.mul_apply, Pi.inv_apply, Units.ext wj, mul_inv_cancel]),
        by_contra fun h' => hl (by
          have : z l = 1 := by_contra fun h'' => h' (hz l h'')
          rw [Pi.mul_apply, Pi.inv_apply, this, wl l fun ho => ?_, inv_one, mul_one]
          obtain ⟨a, rfl⟩ := G.mem_orb.1 ho
          refine hj (Units.ext ((G.σ.injective.iterate a) ?_))
          rw [← he.it, this, Units.val_one, Pi.one_apply, Units.val_one, iterate_map_one])⟩
    have := ww.mul this
    rw [← map_mul, mul_comm w, inv_mul_cancel_right] at this
    exact this.mono (by omega)

/-- Fixed torus points are bounded products. -/
theorem Cyc.wd_T {n : ℕ} (h : G.Cyc n) (hQ : Coef.Ok P Q M) (hS : Sgn X.S)
    {z : Fin X.S.r → Fˣ} (hz : G.Eqv z) : G.Wd (8 * X.S.r) (P.T z) :=
  h.wd_T_aux hQ hS _ z univ hz (by simp) fun l _ => mem_univ l

/-! ### The main theorem -/

/-- **Generation of fixed points.** Every fixed point of the group is a product of at most
`8 * r + 3` exponentials of fixed vectors, each supported on positive or on negative roots. -/
theorem Cyc.wd {n : ℕ} (h : G.Cyc n) (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {g : Pr X F}
    (hg : g ∈ P.G0) (hf : G.φ g = g) : G.Wd (8 * X.S.r + 3) g := by
  obtain ⟨x, hx, hc⟩ := h.exists_cell hQ hS hg
  obtain ⟨a, b, z, ga, -, gb, -, e, ez⟩ := G.cell_fix hS hc (by
    rw [G.mul _ (E_mem0' hx.2) _ hg, hx.fix, hf])
  have := hx.wd_inv.mul ((ga.wd.mul (h.wd_T hQ hS (eqv_of hQ ez))).mul gb.wd)
  rw [← e, inv_mul_cancel_left] at this
  exact this.mono (by omega)

/-- The same in terms of the generated subgroup. -/
theorem Cyc.mem_closure {n : ℕ} (h : G.Cyc n) (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {g : Pr X F}
    (hg : g ∈ P.G0) (hf : G.φ g = g) :
    g ∈ Subgroup.closure (P.E '' {x | G.f x = x ∧ (Pos x ∨ Neg x)}) := by
  obtain ⟨l, -, hl, rfl⟩ := h.wd hQ hS hg hf
  refine Subgroup.list_prod_mem _ fun u hu => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
  exact Subgroup.subset_closure ⟨x, hl x hx, rfl⟩

variable (G) in
/-- Frobenius-type actions, with the hypotheses for every positive exponent. -/
theorem cyc_of_frob' (ho : ∀ m, 0 < m → Ord G.σ m)
    (hl : ∀ m (c : F), 0 < m → c ≠ 0 → ∃ s : F, s ≠ 0 ∧ c * G.σ^[m] s = s) :
    G.Cyc (orderOf G.π) :=
  G.cyc_of_frob (ho _ (orderOf_pos _)) (fun i => by
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl) fun c => hl _ c (orderOf_pos _)

end Gal

end

end Shared.Gen
