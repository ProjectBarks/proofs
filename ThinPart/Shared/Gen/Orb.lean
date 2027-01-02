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

public import ThinPart.Shared.Gen.Loc

@[expose] public section

set_option linter.all false

/-!
# Orbits of simple roots under a Galois action
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Gen

open Module Finset Matrix Function ThinPart LieArith LieArith.Cv LieArith.Cv.Rep
open Shared.Tor (cst ev_cst pr pr_self ev_sum')

noncomputable section

/-! ### Scalars in a quadratic extension -/

section Quad
variable {F : Type} [Field F] [CharZero F]

/-- `t` is a coefficient of the form `1 + d (c + a τ(a) / 2)` with invariant data. -/
def Qd (τ : F →+* F) (d t : F) : Prop :=
  ∃ a c : F, τ (τ a) = a ∧ τ c = -c ∧ 1 + d * (c + a * τ a / 2) = t

variable {τ : F →+* F} {d : F}

theorem qd_of (hd : d ≠ 0) (hd' : τ d = -d) {t a : F} (ht : τ (τ t) = t) (ha : τ (τ a) = a)
    (h : d * (a * τ a) = t - τ t) : Qd τ d t := by
  refine ⟨a, (t + τ t - 2) / (2 * d), ha, ?_, ?_⟩
  · simp only [map_div₀, map_sub, map_add, map_mul, map_ofNat, ht, hd']; ring
  · have : d * ((t + τ t - 2) / (2 * d)) = (t + τ t - 2) / 2 := by field_simp
    linear_combination this + h / 2

theorem qd_split (hd : d ≠ 0) (hd' : τ d = -d) {t : F} (ht : τ (τ t) = t) :
    Qd τ d t ∨ ∃ s : F, s ≠ 0 ∧ Qd τ d s ∧ Qd τ d (t / s) := by
  by_cases h0 : t = τ t
  · exact .inl (qd_of hd hd' (a := 0) ht (by simp) (by simp [← h0]))
  have h1 : t + 1 ≠ 0 := fun e => h0 (by rw [eq_neg_of_add_eq_zero_left e]; simp)
  have h2 : τ t + 1 ≠ 0 := fun e => h1 (τ.injective (by rw [map_add, map_one, e, map_zero]))
  set q := (t - τ t) / d with hq
  have hq0 : q ≠ 0 := div_ne_zero (sub_ne_zero.2 h0) hd
  have hq' : τ q = q := by rw [hq, map_div₀, map_sub, ht, hd']; ring
  have hqd : d * q = t - τ t := by rw [hq]; field_simp
  clear_value q
  refine .inr ⟨q * (t + 1), mul_ne_zero hq0 h1, qd_of hd hd' (a := q) ?_ ?_ ?_,
    qd_of hd hd' (a := 1 / (t + 1)) ?_ ?_ ?_⟩
  · simp [hq', ht]
  · simp [hq']
  · simp only [map_mul, map_add, map_one, hq']; linear_combination q * hqd
  · simp [hq', ht]
  · simp [ht]
  · simp only [map_div₀, map_mul, map_add, map_one, hq']
    field_simp
    linear_combination hqd

end Quad

/-- Every point of an orbit is reached from every other. -/
theorem exists_shift {α : Type} [Finite α] {f : α → α} (hf : Injective f) (x : α) (a b : ℕ) :
    ∃ c, f^[a + c] x = f^[b] x := by
  obtain ⟨N, hN⟩ : ∃ N, minimalPeriod f x = N + 1 := Nat.exists_eq_succ_of_ne_zero (per_pos hf x).ne'
  refine ⟨N * a + b, ?_⟩
  rw [show a + (N * a + b) = b + (N + 1) * a by ring, iterate_add_apply,
    fix_mul (hN ▸ per_fix f x) (dvd_mul_right _ a)]

theorem mod_eq_of_it {α : Type} [Finite α] {f : α → α} (hf : Injective f) {x : α} {a b m : ℕ}
    (hm : m ∣ minimalPeriod f x) (h : f^[a] x = f^[b] x) : a % m = b % m := by
  have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt a (per_pos hf x))
    (Nat.mod_lt b (per_pos hf x))).1 ((per_mod f x a).trans (h.trans (per_mod f x b).symm))
  rw [← Nat.mod_mod_of_dvd a hm, this, Nat.mod_mod_of_dvd b hm]

variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F} {Q : Coef X F}
  {M : Submonoid (Mat X.n F)}

/-! ### The invariant form -/

include P in
theorem kp_s (i : Fin X.S.r) (w : Fin X.S.r → ℤ) :
    w i * kap X.S (X.S.cor (X.S.s i)) (X.S.cor (X.S.s i)) = 2 * kap X.S (X.S.cor (X.S.s i)) w := by
  rw [← (isRf (P := P) (X.S.s i)).kp, X.S.ev_s]

theorem kap_sum {ι : Type} (s : Finset ι) (w : ι → Fin X.S.r → ℤ) (w' : Fin X.S.r → ℤ) :
    kap X.S (∑ l ∈ s, w l) w' = ∑ l ∈ s, kap X.S (w l) w' := by
  simp only [kap, ev_sum', sum_mul]; exact sum_comm

theorem kap_nonneg (w : Fin X.S.r → ℤ) : 0 ≤ kap X.S w w := sum_nonneg fun _ _ => mul_self_nonneg _

/-! ### Triples -/

theorem H_s (j : Fin X.S.r) : P.H (hs X j) = P.R.cart (cst F (X.S.cor (X.S.s j))) := by
  rw [← H_co, X.S.co_s]

theorem H_s_apply (j : Fin X.S.r) : P.H (hs X j) = P.R.cart fun l => (X.S.C l j : F) := by
  rw [H_s]; congr 1; funext l; simp [X.S.cor_s]

/-- The lower vector of a triple is unique. -/
theorem T3.unique {j : Fin X.S.r} {e f f' : Vec X.D F} (t : T3 P (hs X j) e f)
    (t' : T3 P (hs X j) e f') (p : OnL P (X.S.neg (X.S.s j)) f)
    (p' : OnL P (X.S.neg (X.S.s j)) f') : f = f' := by
  obtain ⟨s, -, rfl⟩ := p
  obtain ⟨s', hs', rfl⟩ := p'
  have h := t.ef
  rw [show s = s / s' * s' by field_simp, ← smul_smul, br_smul_right, t'.ef, H_s_apply,
    ← P.R.cart_smul] at h
  have := congrFun (P.R.cart_injective h) j
  simp only [Pi.smul_apply, smul_eq_mul, C_self] at this
  have : s / s' = 1 := by push_cast at this; linear_combination this / 2
  rw [(div_eq_one_iff_eq hs').1 this]

theorem Cl.mono {C C' : Fin X.S.r → Prop} (hC : ∀ l, C l → C' l) {x : Vec X.D F}
    (h : Cl P C x) : Cl P C' x := by
  induction h with
  | zero => exact .zero
  | up h => exact .up (hC _ h)
  | dn h => exact .dn (hC _ h)
  | add _ _ h h' => exact .add h h'
  | smul r _ h => exact .smul r h
  | brk _ _ h h' => exact .brk h h'

theorem Cl.sum {C : Fin X.S.r → Prop} {ι : Type} (s : Finset ι)
    {x : ι → Vec X.D F} (h : ∀ l ∈ s, Cl P C (x l)) : Cl P C (∑ l ∈ s, x l) :=
  sum_induction x (Cl P C) (fun _ _ => .add) .zero h

theorem upV_sum {μ : Fin X.S.r → ℤ} {ι : Type} (s : Finset ι) {x : ι → Vec X.D F}
    (h : ∀ l ∈ s, UpV (X.dl μ) 1 (x l)) : UpV (X.dl μ) 1 (∑ l ∈ s, x l) :=
  (upS (X.dl μ) 1).sum_mem h

namespace Gal
variable (G : Gal P)

/-! ### Orbits -/

/-- The orbit of a simple root. -/
def orb (j : Fin X.S.r) : Finset (Fin X.S.r) := (range (minimalPeriod G.ps j)).image (G.ps^[·] j)

theorem mem_orb {j l : Fin X.S.r} : l ∈ G.orb j ↔ ∃ k, G.ps^[k] j = l := by
  rw [orb, mem_image]
  exact ⟨fun ⟨k, _, e⟩ => ⟨k, e⟩, fun ⟨k, e⟩ =>
    ⟨_, mem_range.2 (Nat.mod_lt k (per_pos G.ps.injective j)), (per_mod _ j k).trans e⟩⟩

theorem it_mem_orb (k : ℕ) (j : Fin X.S.r) : G.ps^[k] j ∈ G.orb j := G.mem_orb.2 ⟨k, rfl⟩

theorem self_mem_orb (j : Fin X.S.r) : j ∈ G.orb j := G.it_mem_orb 0 j

theorem it_mem_orb_iff (k : ℕ) (j l : Fin X.S.r) : G.ps^[k] l ∈ G.orb j ↔ l ∈ G.orb j := by
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨a, e⟩
    obtain ⟨c, hc⟩ := exists_shift G.ps.injective j k a
    exact ⟨c, G.ps.injective.iterate k (by rw [← iterate_add_apply, hc, e])⟩
  · rintro ⟨a, rfl⟩; exact ⟨k + a, iterate_add_apply _ _ _ _⟩

theorem orb_ne {j : Fin X.S.r} {k : ℕ} (h0 : 0 < k) (hk : k < minimalPeriod G.ps j) :
    j ≠ G.ps^[k] j := fun e => not_isPeriodicPt_of_pos_of_lt_minimalPeriod h0.ne' hk e.symm

theorem kap_it (k : ℕ) (i l : Fin X.S.r) :
    kap X.S (X.S.cor (X.S.s (G.ps^[k] i))) (X.S.cor (X.S.s (G.ps^[k] l))) =
      kap X.S (X.S.cor (X.S.s i)) (X.S.cor (X.S.s l)) :=
  (Fintype.sum_equiv (G.π ^ k) _ _ fun a => by
    rw [Equiv.Perm.coe_pow, ← it_s, ← it_s]
    exact congrArg₂ (· * ·) (G.pr_it k a _).symm (G.pr_it k a _).symm).symm

theorem C_orb (k : ℕ) (j : Fin X.S.r) : X.S.C (G.ps^[k] j) j = X.S.C j (G.ps^[k] j) := by
  have h1 := kp_s (P := P) j (X.S.cor (X.S.s (G.ps^[k] j)))
  have h2 := kp_s (P := P) (G.ps^[k] j) (X.S.cor (X.S.s j))
  rw [G.kap_it, kap_comm (X.S.cor (X.S.s (G.ps^[k] j)))] at h2
  rw [X.S.cor_s] at h1 h2
  exact mul_right_cancel₀ (kap_cor_pos (X.S.s j)).ne' (h2.trans h1.symm)

/-- The sum of the Cartan integers along an orbit is positive. -/
theorem sum_orb_pos (j : Fin X.S.r) : 0 < ∑ l ∈ G.orb j, X.S.C j l := by
  set w : Fin X.S.r → ℤ := ∑ l ∈ G.orb j, X.S.cor (X.S.s l)
  have hw : ∀ i, w i = ∑ l ∈ G.orb j, X.S.C i l := fun i => by simp [w, X.S.cor_s]
  have hs : ∀ k, w (G.ps^[k] j) = w j := fun k => by
    rw [hw, hw]
    exact (sum_equiv (G.ps ^ k) (fun l => by rw [Equiv.Perm.coe_pow, it_mem_orb_iff])
      fun l _ => by rw [Equiv.Perm.coe_pow, C_it]).symm
  set K := kap X.S (X.S.cor (X.S.s j)) (X.S.cor (X.S.s j))
  have hK : 0 < K := kap_cor_pos _
  have hk : ∀ v, 2 * kap X.S w v = K * ∑ l ∈ G.orb j, v l := fun v => by
    rw [show kap X.S w v = ∑ l ∈ G.orb j, kap X.S (X.S.cor (X.S.s l)) v from kap_sum _ _ _,
      mul_sum, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨k, rfl⟩ := G.mem_orb.1 hl
    rw [← kp_s (P := P), G.kap_it, mul_comm]
  have h2 := hk w
  rw [sum_congr rfl (g := fun _ => w j) fun l hl => by
    obtain ⟨k, rfl⟩ := G.mem_orb.1 hl; exact hs k, sum_const, nsmul_eq_mul] at h2
  have hc : (0 : ℤ) < (G.orb j).card := by exact_mod_cast card_pos.2 ⟨j, G.self_mem_orb j⟩
  rw [← hw]
  by_contra! h
  have h3 : kap X.S w w ≤ 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos hK.le (mul_nonpos_of_nonneg_of_nonpos hc.le h)
    omega
  have h0 : w = 0 := X.S.ev_inj (funext fun a => by
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1
      (le_antisymm h3 (kap_nonneg (X := X) w)) a (mem_univ _)
    rw [mul_self_eq_zero.1 this]; simp [RSys.ev_apply])
  have h4 := hk (Pi.single j 1)
  rw [h0, show kap X.S 0 (Pi.single j 1) = 0 by simp [kap, RSys.ev_apply]] at h4
  simp [G.self_mem_orb] at h4
  omega

/-- A simple root has at most one neighbour in its orbit, joined by a single edge. -/
theorem orb_adj (hS : Sgn X.S) {j l : Fin X.S.r} (hl : l ∈ G.orb j) (hne : j ≠ l)
    (h0 : X.S.C j l ≠ 0) :
    X.S.C j l = -1 ∧ ∀ l' ∈ G.orb j, j ≠ l' → l' ≠ l → X.S.C j l' = 0 := by
  have h := G.sum_orb_pos j
  have hl' : l ∈ (G.orb j).erase j := mem_erase.2 ⟨hne.symm, hl⟩
  rw [← add_sum_erase _ _ (G.self_mem_orb j), C_self, ← add_sum_erase _ _ hl'] at h
  have hle : ∀ l' ∈ ((G.orb j).erase j).erase l, X.S.C j l' ≤ 0 := fun l' h' =>
    C_nonpos (P := P) hS (ne_of_mem_erase (mem_of_mem_erase h')).symm
  have h1 := C_nonpos (P := P) hS hne
  have h2 := sum_nonpos hle
  refine ⟨by omega, fun l' hl'' hne' hne'' => ?_⟩
  have hm : l' ∈ ((G.orb j).erase j).erase l := mem_erase.2 ⟨hne'', mem_erase.2 ⟨hne'.symm, hl''⟩⟩
  have := sum_le_sum_of_subset_of_nonneg (f := fun l => -X.S.C j l) (singleton_subset_iff.2 hm)
    fun i hi _ => neg_nonneg.2 (hle i hi)
  rw [sum_singleton, sum_neg_distrib] at this
  have := hle l' hm
  omega

/-! ### Components -/

/-- The component of `j` in its orbit, for a period `m`. -/
def cmp (j : Fin X.S.r) (m : ℕ) (l : Fin X.S.r) : Prop := ∃ k, G.ps^[m * k] j = l

/-- The orbit of `j` splits into `m` mutually orthogonal components. -/
def Cmp (j : Fin X.S.r) (m : ℕ) : Prop :=
  0 < m ∧ ∀ a b, a % m ≠ b % m → X.S.C (G.ps^[a] j) (G.ps^[b] j) = 0

theorem cmp_self (j : Fin X.S.r) (m : ℕ) : G.cmp j m j := ⟨0, by simp⟩

theorem cmp_it {j : Fin X.S.r} {m : ℕ} (hm : 0 < m) (a : ℕ) :
    ∃ l, G.cmp j m l ∧ G.ps^[a % m] l = G.ps^[a] j :=
  ⟨_, ⟨a / m, rfl⟩, by rw [← iterate_add_apply, Nat.mod_add_div]⟩

variable {G}

/-- The `k`-th translate of the component. -/
def cmk (G : Gal P) (j : Fin X.S.r) (m k : ℕ) (l : Fin X.S.r) : Prop :=
  ∃ i, G.cmp j m i ∧ G.ps^[k] i = l

/-- The other translates of the component. -/
def rst (G : Gal P) (j : Fin X.S.r) (m k : ℕ) (l : Fin X.S.r) : Prop :=
  ∃ k' < m, k' ≠ k ∧ G.cmk j m k' l

theorem Cmp.ne {j : Fin X.S.r} {m : ℕ} (h : G.Cmp j m) {a b : ℕ}
    (e : G.ps^[a] j = G.ps^[b] j) : a % m = b % m := by
  by_contra hne
  have := h.2 a b hne
  rw [e, C_self] at this; omega

theorem Cmp.orth {j : Fin X.S.r} {m k : ℕ} (h : G.Cmp j m) (hk : k < m) :
    Orth X (G.cmk j m k) (G.rst j m k) := by
  rintro _ _ ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨k', hk', hne, _, ⟨b, rfl⟩, rfl⟩
  rw [← iterate_add_apply, ← iterate_add_apply]
  have hab : (k + m * a) % m ≠ (k' + m * b) % m := by
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt hk', ne_comm]
  exact ⟨fun e => hab (h.ne e), h.2 _ _ hab, h.2 _ _ hab.symm⟩

variable (G)

theorem C_it_add (j : Fin X.S.r) (a b : ℕ) :
    X.S.C (G.ps^[a] j) (G.ps^[a + b] j) = X.S.C j (G.ps^[b] j) := by
  rw [iterate_add_apply, C_it]

/-- The shape of an orbit. -/
theorem exists_cmp (hS : Sgn X.S) (j : Fin X.S.r) :
    (G.Cmp j (minimalPeriod G.ps j) ∧ ∀ l, G.cmp j (minimalPeriod G.ps j) l → l = j) ∨
    ∃ m, minimalPeriod G.ps j = m + m ∧ G.Cmp j m ∧ j ≠ G.ps^[m] j ∧
      X.S.C (G.ps^[m] j) j = -1 ∧ X.S.C j (G.ps^[m] j) = -1 := by
  set N := minimalPeriod G.ps j with hN
  have hN0 : 0 < N := per_pos G.ps.injective j
  have key : ∀ a b, X.S.C (G.ps^[a] j) (G.ps^[b] j) ≠ 0 →
      ∃ c, G.ps^[a + c] j = G.ps^[b] j ∧ X.S.C j (G.ps^[c % N] j) ≠ 0 := fun a b h => by
    obtain ⟨c, hc⟩ := exists_shift G.ps.injective j a b
    refine ⟨c, hc, ?_⟩
    rwa [hN, per_mod, ← G.C_it_add j a, hc]
  by_cases H : ∀ l ∈ G.orb j, j ≠ l → X.S.C j l = 0
  · refine .inl ⟨⟨hN0, fun a b hab => ?_⟩, ?_⟩
    · by_contra h
      obtain ⟨c, hc, h'⟩ := key a b h
      have hne : j ≠ G.ps^[c % N] j := fun e => hab (mod_eq_of_it G.ps.injective dvd_rfl (by
        rw [hN, per_mod] at e
        rw [← hc, iterate_add_apply, ← e]))
      exact h' (H _ (G.it_mem_orb _ _) hne)
    · rintro _ ⟨k, rfl⟩; exact fix_mul (per_fix _ j) (dvd_mul_right N k)
  push Not at H
  obtain ⟨l, hl, hne, h0⟩ := H
  obtain ⟨h1, h2⟩ := G.orb_adj hS hl hne h0
  obtain ⟨m, hm, rfl⟩ := mem_image.1 hl
  have hm : m < N := mem_range.1 hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => hne (by rw [e]; rfl)
  have hsym : X.S.C j (G.ps^[N - m] j) = X.S.C j (G.ps^[m] j) := by
    rw [← G.C_orb m j, ← G.C_it_add, Nat.add_sub_cancel' hm.le, hN, per_fix]
  have hNm : N = m + m := by
    by_contra hc
    have := h2 _ (G.it_mem_orb (N - m) j) (G.orb_ne (by omega) (by omega))
      fun e => hc (by have := per_inj (by omega) hm e; omega)
    omega
  refine .inr ⟨m, hNm, ⟨hm0, fun a b hab => ?_⟩, hne, (G.C_orb m j).trans h1, h1⟩
  by_contra h
  obtain ⟨c, hc, h'⟩ := key a b h
  have hd : m ∣ N := ⟨2, by omega⟩
  have hmod : c % N % m = 0 → False := fun e => hab (by
    rw [Nat.mod_mod_of_dvd c hd] at e
    rw [← mod_eq_of_it G.ps.injective hd hc, Nat.add_mod, e]; simp)
  have hcN := Nat.mod_lt c hN0
  by_cases e0 : c % N = 0
  · exact hmod (by rw [e0]; simp)
  by_cases em : c % N = m
  · exact hmod (by rw [em]; simp)
  exact h' (h2 _ (G.it_mem_orb _ _) (G.orb_ne (Nat.pos_of_ne_zero e0) hcN)
    fun e => em (per_inj hcN hm e))

end Gal

end

end Shared.Gen
