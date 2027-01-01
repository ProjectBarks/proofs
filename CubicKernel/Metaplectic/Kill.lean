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

public import CubicKernel.Base
public import CubicKernel.Metaplectic.Tor

@[expose] public section

/-!
# Killing the local symbols with the product formula
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CubicKernel.Layers.NC

open WithZero IsDedekindDomain NumberField CubicKernel.Defs CubicKernel.Core CubicKernel.Arith
open CubicKernel.Core.BN (Pl vl Abv Sm Nr Cyc3 Spl)
open Kum (ordv LocPow)
open Classical

variable {q : ℕ} {c : ∀ v : Place, (Kv v)ˣ → (Kv v)ˣ → ZMod q}

theorem sym_zero {F : Type} [Field F] : Sym (fun _ _ : Fˣ => (0 : ZMod q)) :=
  ⟨by simp, by simp, fun _ => rfl, fun _ _ _ => rfl⟩

/-! ### Valuations -/

theorem not_dvd_neg_one (hq : q.Prime) : ¬ (q : ℤ) ∣ -1 := fun h =>
  hq.not_dvd_one (by exact_mod_cast (dvd_neg.1 h))

theorem od_aa3 (v : Place) : od (aa3 ![1, pu v, 1] 0) = -1 := by
  simp [aa3, od_div, od_pow, od_mul, od_one, od_inv, od_pu]

theorem Sp.not_dvd_aa {E : CycF} {v : Place} (s : Sp E v) (hq : q.Prime) {x : E.Lˣ}
    (hx : ∀ i, Cl q (s.u i x) ((![1, pu v, 1] : Fin 3 → (Kv v)ˣ) i)) :
    ¬ (q : ℤ) ∣ ordv (s.w 0) (E.aa x) := by
  rw [s.ordv_w]
  intro h
  have h1 := Pw.dvd_od (Cl.aa hx 0)
  have e : s.u 0 (E.aa x) = aa3 (fun i => s.u i x) 0 := congrFun (s.u_aa x) 0
  rw [e] at h
  rw [od_div, od_aa3] at h1
  exact not_dvd_neg_one hq ((dvd_sub_right h).1 h1)

theorem Sp.not_mem {E : CycF} {v : Place} (s : Sp E v) (i : Fin 3) (ht : ¬ v.prime ∣ q) :
    (q : 𝓞 E.L) ∉ (s.w i).asIdeal := fun h =>
  ht (abv_iff_dvd.1 ((s.abv_w i).1 (BN.abv_iff.2 h)))

theorem ne_of_abv {E : CycF} {v w : Place} (s : Sp E v) (t : Sp E w) (h : v ≠ w)
    (i j : Fin 3) : s.w i ≠ t.w j := fun e => h ((s.und_w i).symm.trans (e ▸ t.und_w j))

/-! ### The sign at a real place -/

theorem neg_of_mixed {a b d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * b < 0 ∨ b * d < 0 ∨ d * a < 0) :
    a ^ 3 / (a * b * d) < 0 ∨ b ^ 3 / (b * d * a) < 0 ∨ d ^ 3 / (d * a * b) < 0 := by
  have key : ∀ a b d : ℝ, a ≠ 0 → b * d < 0 → a ^ 3 / (a * b * d) < 0 := fun a b d ha h => by
    rw [show a ^ 3 / (a * b * d) = a ^ 2 / (b * d) by
      rw [mul_assoc, pow_succ', mul_div_mul_left _ _ ha]]
    exact div_neg_of_pos_of_neg (by positivity) h
  rcases h with h | h | h
  exacts [.inr (.inr (key _ _ _ hd h)), .inl (key _ _ _ ha h), .inr (.inl (key _ _ _ hb h))]

theorem mixed_mul {a b d a' b' : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ¬ (a * b < 0 ∨ b * d < 0 ∨ d * a < 0)) (h' : a' * b' < 0) :
    a * a' * (b * b') < 0 := by
  have : 0 < a * b := (mul_pos_iff.2 (by
    rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
    · exact .inr ⟨ha, hb⟩
    · exact absurd (.inl (mul_neg_of_neg_of_pos ha hb)) h
    · exact absurd (.inl (mul_neg_of_pos_of_neg ha hb)) h
    · exact .inl ⟨ha, hb⟩))
  rw [mul_mul_mul_comm]; exact mul_neg_of_pos_of_neg this h'

/-- For large `N`, the signs of `1 + N (a - c)` and `1 + N (b - c)` differ. -/
theorem exists_cut {a b : ℝ} (h : a ≠ b) : ∃ (c : ℚ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
    (1 + N * (a - c)) * (1 + N * (b - c)) < 0 := by
  have key : ∀ a b : ℝ, a < b → ∃ (c : ℚ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      (1 + N * (a - c)) * (1 + N * (b - c)) < 0 := fun a b h => by
    obtain ⟨c, h1, h2⟩ := exists_rat_btwn h
    obtain ⟨N₀, hN⟩ := exists_nat_gt (1 / (c - a))
    refine ⟨c, N₀, fun N hN' => mul_neg_of_neg_of_pos ?_ ?_⟩
    · have h3 : (N₀ : ℝ) ≤ N := by exact_mod_cast hN'
      have := (div_lt_iff₀ (sub_pos.2 h1)).1 (hN.trans_le h3)
      linarith
    · have : (0 : ℝ) ≤ N := N.cast_nonneg
      nlinarith
  rcases h.lt_or_gt with h | h
  · exact key a b h
  · obtain ⟨c, N₀, H⟩ := key b a h
    exact ⟨c, N₀, fun N hN => by rw [mul_comm]; exact H N hN⟩

namespace CycF

variable (E : CycF)

theorem map_aa (f : E.L →+* ℝ) (x : E.Lˣ) :
    f (E.aa x) = f x ^ 3 / (f x * f (E.σ x) * f (E.σ (E.σ x))) := by
  simp [aa, nm]

theorem map_ne (f : E.L →+* ℝ) (x : E.Lˣ) : f x ≠ 0 := (map_ne_zero f).2 x.ne_zero

/-- The real conjugates of `x` have mixed signs. -/
def Mixed (f : E.L →+* ℝ) (x : E.L) : Prop :=
  f x * f (E.σ x) < 0 ∨ f (E.σ x) * f (E.σ (E.σ x)) < 0 ∨ f (E.σ (E.σ x)) * f x < 0

theorem exists_neg (f : E.L →+* ℝ) {x : E.Lˣ} (h : E.Mixed f x) :
    ∃ g : E.L →+* ℝ, g (E.aa x) < 0 := by
  let g : E.L →+* ℝ := f.comp (E.σ : E.L →+* E.L)
  have hg : ∀ y, g y = f (E.σ y) := fun _ => rfl
  rcases neg_of_mixed (a := f x) (b := f (E.σ x)) (d := f (E.σ (E.σ x))) (E.map_ne f x)
    (E.map_ne f (E.su x)) (E.map_ne f (E.su (E.su x))) h with h | h | h
  · exact ⟨f, by rwa [map_aa]⟩
  · refine ⟨g, ?_⟩
    rw [map_aa]; simp only [hg, E.cyc.cube]; exact h
  · refine ⟨g.comp (E.σ : E.L →+* E.L), ?_⟩
    rw [map_aa]
    change g (E.σ x) ^ 3 / (g (E.σ x) * g (E.σ (E.σ x)) * g (E.σ (E.σ (E.σ x)))) < 0
    simp only [hg, E.cyc.cube]; exact h

/-- An element near `1` whose first two real conjugates have opposite signs. -/
theorem exists_mixed (f : E.L →+* ℝ) {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    ∃ z : E.Lˣ, Nr m k (z : E.L) ∧ f z * f (E.σ z) < 0 := by
  obtain ⟨θ, hθ⟩ := E.cyc.exists_moved
  obtain ⟨c, N₀, hc⟩ := exists_cut (a := f θ) (b := f (E.σ θ)) fun e => hθ (f.injective e).symm
  obtain ⟨j, hj⟩ := BN.exists_sm_mul hm (θ - c)
  let N : ℕ := m ^ (k + j) * (N₀ + 1)
  have hN : N₀ ≤ N := (Nat.le_succ _).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (Nat.pos_of_ne_zero hm) _))
  have hs : Sm m k ((N : E.L) * (θ - c)) := by
    have := (BN.Sm.mul_bd hm (BN.sm_pow_self (K := E.L) m (k + j)) hj).mul_right
      (BN.sm_natCast (N₀ + 1))
    convert this using 1
    simp only [N]; push_cast; ring
  have hsg : f (1 + N * (θ - c)) * f (E.σ (1 + N * (θ - c))) < 0 := by
    simpa using hc N hN
  have h0 : (1 + N * (θ - c) : E.L) ≠ 0 := fun e => by
    rw [e] at hsg; simp at hsg
  exact ⟨Units.mk0 _ h0, by simpa [Nr] using hs, hsg⟩

end CycF

/-! ### Killing one symbol -/

theorem Sp.prin_of_nr {E : CycF} {v : Place} (s : Sp E v) (i : Fin 3) {m : ℕ} {x : E.Lˣ}
    (hv : Abv m v) (h : Nr m 1 (x : E.L)) : VDeep v 1 ((s.u i x : Kv v) - 1) :=
  s.prin_w i ((h _ ((s.abv_w i).2 hv)).trans_lt (pow_lt_one' ((s.abv_w i).2 hv) one_ne_zero))

theorem nr_of_mul {K : Type} [Field K] [NumberField K] {m n k : ℕ} {x : K}
    (h : Nr (m * n) k x) : Nr m k x := fun w hw => by
  have hw' : Abv (m * n) w := by
    rw [Abv, Nat.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' (BN.vl_natCast_le w n)).trans_lt hw
  refine (h w hw').trans (pow_le_pow_left' ?_ k)
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right' (BN.vl_natCast_le w n)

namespace Recip

variable {E : CycF} (R : Recip E q c)

theorem term_of_symZ {v : Place} (s : Sp E v) (h : SymZ (c v)) (x y : E.Lˣ) :
    s.term (c v) x y = 0 := Finset.sum_eq_zero fun _ _ => h _ _

/-- Killing the last symbol. -/
theorem kill_last (hq : q ≠ 0) {v : Place} (hv : Spl ℚ E.L v) (hr : v ∉ R.ram)
    (h0 : ∀ w, w ≠ v → SymZ (c w)) : SymZ (c v) := fun s t => by
  let T := (R.ram ∪ R.bad).erase v
  have hT : ∀ w ∈ ({v} : Finset Place), Spl ℚ E.L w ∧ ¬ Abv (modOf T) w := fun w hw => by
    rw [Finset.mem_singleton] at hw; subst hw
    exact ⟨hv, fun h => Finset.notMem_erase _ _ (abv_modOf.1 h)⟩
  let a : ∀ w, Fin 3 → (Kv w)ˣ := Function.update (fun _ _ => 1) v ![1, s⁻¹, 1]
  let b : ∀ w, Fin 3 → (Kv w)ˣ := Function.update (fun _ _ => 1) v ![t, 1, 1]
  obtain ⟨x, hx, hx'⟩ := exists_approx_sp (modOf_ne T) R.k hq {v} hT a
  obtain ⟨y, hy, hy'⟩ := exists_approx_sp (modOf_ne T) R.k hq {v} hT b
  have hx'' := hx' v (Finset.mem_singleton_self v)
  have hy'' := hy' v (Finset.mem_singleton_self v)
  simp only [a, b, Function.update_self] at hx'' hy''
  have := R.only _ (modOf_ne T) (fun w hw => abv_modOf.2 (Finset.mem_erase.2
    ⟨fun e => hr (e ▸ hw), Finset.mem_union_left _ hw⟩)) x y hx hy v hv
    (hT v (Finset.mem_singleton_self v)).2
    (fun w hw => (_root_.em (w = v)).imp_right fun e =>
      .inl (abv_modOf.2 (Finset.mem_erase.2 ⟨e, Finset.mem_union_right _ hw⟩)))
    fun w hw e _ => term_of_symZ _ (h0 w e) x y
  rwa [(sp hv).term_cl (R.sym v) hx'' hy'', (R.sym v).torus_wild] at this

/-- The modulus used to kill the tame symbol at `v`, keeping `w` free. -/
def modT (hq : q ≠ 0) (v w : Place) : ℕ :=
  modOf (((R.ram ∪ R.bad ∪ (finite_dvd hq).toFinset).erase v).erase w)

theorem modT_ne (hq : q ≠ 0) (v w : Place) : R.modT hq v w ≠ 0 := modOf_ne _

theorem abv_modT (hq : q ≠ 0) {v w u : Place} : Abv (R.modT hq v w) u ↔
    u ≠ v ∧ u ≠ w ∧ (u ∈ R.ram ∨ u ∈ R.bad ∨ Place.prime u ∣ q) := by
  simp [modT, abv_modOf, and_left_comm, or_assoc]

theorem not_abv_left (hq : q ≠ 0) (v w : Place) : ¬ Abv (R.modT hq v w) v := fun h =>
  ((R.abv_modT hq).1 h).1 rfl

theorem not_abv_right (hq : q ≠ 0) (v w : Place) : ¬ Abv (R.modT hq v w) w := fun h =>
  ((R.abv_modT hq).1 h).2.1 rfl

/-- The core of the tame case. -/
theorem kill_core (hq : q.Prime) {v w : Place} (hv : Spl ℚ E.L v) (hw : Spl ℚ E.L w)
    (hr : v ∉ R.ram) (hwr : w ∉ R.ram) (ht : ¬ v.prime ∣ q) (hwt : ¬ w.prime ∣ q)
    (hd : q ∣ v.prime - 1) {x : E.Lˣ}
    (hx : Nr (R.modT hq.ne_zero v w) R.k (x : E.L))
    (ha : ¬ (q : ℤ) ∣ ordv ((sp hv).w 0) (E.aa x))
    (r : Pl E.L ⊕ (E.L →+* ℝ))
    (hr2 : Second q (R.modT hq.ne_zero v w) (E.aa x : E.L) ((sp hv).w 0)
      {(sp hv).w 1, (sp hv).w 2} r)
    (hr0 : ∀ u, r = .inl u → SymZ (c (und ℚ u))) : SymZ (c v) := by
  have hvm := R.not_abv_left hq.ne_zero v w
  have hne : ∀ i : Fin 3, i ≠ 0 → (sp hv).w 0 ≠ (sp hv).w i := fun i hi e =>
    hi ((sp hv).w_inj e).symm
  obtain ⟨y, hy0, hy, hyu, hyn, hyZ, hyo⟩ := descent hq (R.modT_ne _ v w) R.k
    (E.aa x).ne_zero
    (mt ((sp hv).abv_w 0).1 hvm) ((sp hv).not_mem 0 ht) ((sp hv).hasMu 0 (exists_mu hd)) ha
    {(sp hv).w 1, (sp hv).w 2} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne 1 (by decide), hne 2 (by decide)⟩) r hr2
  let Y : E.Lˣ := Units.mk0 y hy0
  have hsum := R.only _ (R.modT_ne _ v w) (fun u hu => (R.abv_modT _).2
    ⟨fun e => hr (e ▸ hu), fun e => hwr (e ▸ hu), .inl hu⟩) x Y hx hy v hv hvm
    (fun u hu => by
      by_cases e : u = v
      · exact .inl e
      by_cases e' : u = w
      · exact .inr (.inr (e' ▸ hw))
      exact .inr (.inl ((R.abv_modT _).2 ⟨e, e', .inr (.inl hu)⟩)))
    fun (u : Place) hu e hum => by
      by_cases hz : SymZ (c u)
      · exact term_of_symZ _ hz x Y
      have hut : ¬ Place.prime u ∣ q := fun h => by
        by_cases e' : u = w
        · exact hwt (e' ▸ h)
        exact hum ((R.abv_modT _).2 ⟨e, e', .inr (.inr h)⟩)
      have hud : q ∣ Place.prime u - 1 := by
        by_contra h; exact hz ((R.sym u).symZ_of_not_dvd hq hut h)
      refine Finset.sum_eq_zero fun i _ => (sp hu).orth (R.sym u) hq hut i
        (hyo _ (ne_of_abv _ _ e _ _) (fun h => hz ?_) (mt ((sp hu).abv_w i).1 hum) ?_
          ((sp hu).not_mem i hut) ((sp hu).hasMu i (exists_mu hud)))
      · have := hr0 _ h; rwa [(sp hu).und_w] at this
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_abv _ _ e _ _, ne_of_abv _ _ e _ _⟩
  have h1 : c v ((sp hv).u 1 (E.aa x)) ((sp hv).u 1 Y) = 0 :=
    (R.sym v).pw_right _ (pw_of_prin ht ((sp hv).prin_w 1 (hyZ _ (by simp))))
  have h2 : c v ((sp hv).u 2 (E.aa x)) ((sp hv).u 2 Y) = 0 :=
    (R.sym v).pw_right _ (pw_of_prin ht ((sp hv).prin_w 2 (hyZ _ (by simp))))
  rw [Sp.term, Fin.sum_univ_three, h1, h2, add_zero, add_zero] at hsum
  rw [(sp hv).ordv_w] at ha
  refine (R.sym v).symZ_of hq ht ha (u := (sp hv).u 0 Y) ?_
    (mt ((sp hv).pw_w hq.ne_zero 0 Y).2 hyn) hsum
  rw [IsU, Sp.coe_u, ← Sp.vl_w]; exact hyu

theorem exists_x (hq : q.Prime) {v w : Place} (hv : Spl ℚ E.L v) (hw : Spl ℚ E.L w) :
    ∃ x : E.Lˣ, Nr (R.modT hq.ne_zero v w) R.k (x : E.L) ∧
      ¬ (q : ℤ) ∣ ordv ((sp hv).w 0) (E.aa x) ∧ ¬ (q : ℤ) ∣ ordv ((sp hw).w 0) (E.aa x) := by
  have hT : ∀ u ∈ ({v, w} : Finset Place), Spl ℚ E.L u ∧ ¬ Abv (R.modT hq.ne_zero v w) u :=
    fun u hu => by
      rcases Finset.mem_insert.1 hu with e | hu
      · subst e; exact ⟨hv, R.not_abv_left _ _ _⟩
      · rw [Finset.mem_singleton] at hu; subst hu; exact ⟨hw, R.not_abv_right _ _ _⟩
  obtain ⟨x, hx, hx'⟩ := exists_approx_sp (R.modT_ne _ v w) R.k hq.ne_zero {v, w} hT
    fun u => ![1, pu u, 1]
  exact ⟨x, hx, (sp hv).not_dvd_aa hq (hx' v (by simp)),
    (sp hw).not_dvd_aa hq (hx' w (by simp))⟩

end Recip

theorem CycF.aa_mul (E : CycF) (x z : E.Lˣ) : E.aa (x * z) = E.aa x * E.aa z := by
  simp only [CycF.aa, CycF.nm, map_mul, mul_pow, div_mul_div_comm]
  congr 1
  ac_rfl

theorem CycF.nr_aa (E : CycF) {m k : ℕ} (hk : k ≠ 0) {x : E.Lˣ} (h : Nr m k (x : E.L)) :
    Nr m k (E.aa x : E.L) := by
  rw [CycF.aa, CycF.nm]
  simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mul, CycF.coe_su]
  exact (h.pow 3).div ((h.mul (h.aut E.σ)).mul ((h.aut E.σ).aut E.σ)) hk

namespace Recip

variable {E : CycF} (R : Recip E q c)

/-- Killing a tame symbol with `q = 2`. -/
theorem kill_two (hq : q.Prime) (hq2 : q = 2) {v : Place} (hv : Spl ℚ E.L v) (hr : v ∉ R.ram)
    (ht : ¬ v.prime ∣ q) (hd : q ∣ v.prime - 1) : SymZ (c v) := by
  have hm := R.modT_ne hq.ne_zero v v
  obtain ⟨x, hx, ha, -⟩ := R.exists_x hq hv hv
  obtain ⟨f⟩ := E.exists_real
  by_cases hmix : E.Mixed f x
  · obtain ⟨g, hg⟩ := E.exists_neg f hmix
    exact R.kill_core hq hv hv hr hr ht ht hd hx ha (.inr g) ⟨hq2, hg⟩ (by simp)
  obtain ⟨z, hz, hz'⟩ := E.exists_mixed f (mul_ne_zero hm (prime_prime v).ne_zero) (R.k + 1)
  obtain ⟨g, hg⟩ := E.exists_neg f (x := x * z) (.inl (by
    simpa using mixed_mul (E.map_ne f x) (E.map_ne f (E.su x)) hmix hz'))
  have hp : Pw q ((sp hv).u 0 (E.aa z)) := pw_of_prin ht ((sp hv).prin_of_nr 0
    (abv_iff_dvd.2 (dvd_mul_left _ _)) (E.nr_aa one_ne_zero (hz.mono (Nat.le_add_left _ _))))
  refine R.kill_core hq hv hv hr hr ht ht hd (x := x * z) ?_ ?_ (.inr g) ⟨hq2, hg⟩ (by simp)
  · rw [Units.val_mul]; exact hx.mul ((nr_of_mul hz).mono (Nat.le_succ _))
  · intro h
    rw [E.aa_mul, (sp hv).ordv_w, map_mul, od_mul] at h
    rw [(sp hv).ordv_w] at ha
    exact ha ((dvd_add_left hp.dvd_od).1 h)

/-- Killing a tame symbol with an auxiliary split place. -/
theorem kill_aux (hq : q.Prime) {v w : Place} (hv : Spl ℚ E.L v) (hw : Spl ℚ E.L w)
    (hr : v ∉ R.ram) (ht : ¬ v.prime ∣ q) (hd : q ∣ v.prime - 1) (hwr : w ∉ R.ram)
    (hwt : ¬ w.prime ∣ q) (hwd : ¬ q ∣ w.prime - 1) : SymZ (c v) := by
  have hvw : w ≠ v := fun e => hwd (e ▸ hd)
  obtain ⟨x, hx, ha, hb⟩ := R.exists_x hq hv hw
  refine R.kill_core hq hv hw hr hwr ht hwt hd hx ha (.inl ((sp hw).w 0))
    ⟨ne_of_abv _ _ hvw _ _, mt ((sp hw).abv_w 0).1 (R.not_abv_right _ _ _), ?_, hb⟩ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_abv _ _ hvw _ _, ne_of_abv _ _ hvw _ _⟩
  · rintro u ⟨⟩
    rw [(sp hw).und_w]; exact (R.sym w).symZ_of_not_dvd hq hwt hwd

end Recip

/-! ### All symbols -/

/-- An auxiliary prime `r ≡ -1 mod q` outside `T`. -/
theorem exists_aux (hq : q.Prime) (hq2 : q ≠ 2) (T : Finset Place) :
    ∃ w : Place, w ∉ T ∧ ¬ w.prime ∣ q ∧ ¬ q ∣ w.prime - 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have := Fact.mk hq
  obtain ⟨p, hp, hpp, hpq⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := q) (a := -1)
    isUnit_one.neg (modOf T + q)
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  refine ⟨placeOf p hpp, ?_⟩
  rw [prime_placeOf]
  refine ⟨fun h => ?_, fun h => by have := Nat.le_of_dvd hq.pos h; omega, fun h => ?_⟩
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero (modOf_ne T)) (abv_iff_dvd.1 (abv_modOf.2 h))
    rw [prime_placeOf] at this; omega
  · have h1 : ((p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_sub hpp.one_le, hpq, Nat.cast_one] at h1
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h1
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
    omega

/-- If the product formula holds on tori split at any prescribed places outside `ram`,
every symbol vanishes. -/
theorem kill_all (hq : q.Prime) (S : ∀ v, Sym (c v)) (ram : Finset Place)
    (hram : ∀ v ∈ ram, SymZ (c v))
    (H : ∀ T : Finset Place, (∀ v ∈ T, v ∉ ram) →
      ∃ E : CycF, (∀ v ∈ T, Spl ℚ E.L v) ∧ ∃ R : Recip E q c, R.ram = ram) (v : Place) :
    SymZ (c v) := by
  have tame : ∀ v : Place, ¬ v.prime ∣ q → SymZ (c v) := fun v ht => by
    by_cases hr : v ∈ ram
    · exact hram v hr
    by_cases hd : q ∣ v.prime - 1
    swap
    · exact (S v).symZ_of_not_dvd hq ht hd
    by_cases hq2 : q = 2
    · obtain ⟨E, hE, R, rfl⟩ := H {v} (by simpa using hr)
      exact R.kill_two hq hq2 (hE v (by simp)) hr ht hd
    obtain ⟨w, hw, hwt, hwd⟩ := exists_aux hq hq2 ram
    obtain ⟨E, hE, R, rfl⟩ := H {v, w} (by simpa using And.intro hr hw)
    exact R.kill_aux hq (hE v (by simp)) (hE w (by simp)) hr ht hd hw hwt hwd
  by_cases ht : v.prime ∣ q
  swap
  · exact tame v ht
  by_cases hr : v ∈ ram
  · exact hram v hr
  obtain ⟨E, hE, R, rfl⟩ := H {v} (by simpa using hr)
  refine R.kill_last hq.ne_zero (hE v (by simp)) hr fun w hw => tame w fun h => hw ?_
  exact prime_injective (((Nat.prime_dvd_prime_iff_eq (prime_prime w) hq).1 h).trans
    ((Nat.prime_dvd_prime_iff_eq (prime_prime v) hq).1 ht).symm)

end CubicKernel.Layers.NC

end
