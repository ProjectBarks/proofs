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

public import FunctionFieldKernel.Squares.Api
public import FunctionFieldKernel.Iface.Weights

/-!
# Arithmetic of a member of the family
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Orbital

open KernelCore
open SquareClasses (Pl up ord IntAt intAt_coe intAt_one intAt_zero intAt_ofNat intAt_of_nonneg
  ord_nonneg coe_ne_zero' exists_coe_of_intAt ord_mul ord_div ord_pow)
open scoped WithZero Classical

noncomputable section

section Gen

variable {K : Type} [Field K] [FFld K] [RatF K]

theorem intAt_of_two (v : Pl K) {x : K} (h : IntAt v (2 * x)) : IntAt v x := by
  by_cases hx : x = 0
  · rw [hx]; exact intAt_zero v
  have := ord_nonneg v h
  rw [ord_mul v (KernelCore.two_ne_zero' K) hx, SquareClasses.ord_two (SquareClasses.two_notMem v), zero_add] at this
  exact intAt_of_nonneg v this

theorem intAt_of_isIntegral (v : Pl K) {x : K} (h : IsIntegral (OInt K) x) : IntAt v x := by
  obtain ⟨a, rfl⟩ := OInt.exists_of_isIntegral h
  exact intAt_coe v a

theorem isIntegral_up (a : OInt K) : IsIntegral (OInt K) (up a) := isIntegral_algebraMap

theorem qInt_up (F x y : OInt K) : QInt (up F) (up x) (up y) :=
  ⟨by have := isIntegral_up (2 * x); rwa [up, map_mul, map_ofNat] at this,
   by have := isIntegral_up (x ^ 2 - F * y ^ 2); rwa [up, map_sub, map_mul, map_pow, map_pow] at this⟩

/-- For `F` squarefree at `v`, integrality of `x + y√F` gives integrality of `y`. -/
theorem intAt_im (v : Pl K) {F : OInt K} (hF : F ≠ 0) (h1 : ord v (up F) ≤ 1) {x y : K}
    (hx : IntAt v x) (hn : IntAt v (x ^ 2 - up F * y ^ 2)) : IntAt v y := by
  by_cases hy : y = 0
  · rw [hy]; exact intAt_zero v
  have h : IntAt v (up F * y ^ 2) := by
    have := ((hx.mul v hx).sub v hn)
    rwa [show x * x - (x ^ 2 - up F * y ^ 2) = up F * y ^ 2 by ring] at this
  have := ord_nonneg v h
  rw [ord_mul v (coe_ne_zero' hF) (pow_ne_zero _ hy), ord_pow] at this
  exact intAt_of_nonneg v (by push_cast at this; omega)

theorem dvd_of_ord {m b : OInt K} (hm : m ≠ 0)
    (h : ∀ v : Pl K, m ∈ v.asIdeal → b = 0 ∨ ord v (up m) ≤ ord v (up b)) : m ∣ b := by
  by_cases hb : b = 0
  · rw [hb]; exact dvd_zero _
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.dvd_iff_le,
    SquareClasses.dvd_iff_ex (SquareClasses.span_ne hm) (SquareClasses.span_ne hb)]
  intro v
  by_cases hv : m ∈ v.asIdeal
  · have := (h v hv).resolve_left hb
    rw [SquareClasses.ord_eq_ex v hm, SquareClasses.ord_eq_ex v hb] at this
    exact_mod_cast this
  · rw [(SquareClasses.ex_eq_zero v (SquareClasses.span_ne hm)).2 (mt Ideal.dvd_span_singleton.1 hv)]
    exact Nat.zero_le _

/-- A power of `A` clears the denominator of an element integral wherever `A` is a unit. -/
theorem exists_clear {A : OInt K} (hA : A ≠ 0) {x : K}
    (h : ∀ v : Pl K, A ∉ v.asIdeal → IntAt v x) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ b : OInt K, up b = up (A ^ m) * x := by
  refine ⟨((SquareClasses.finite_mem hA).toFinset.sup fun v => (-ord v x).toNat), fun m hm => ?_⟩
  refine exists_coe_of_intAt fun v => ?_
  rw [up, map_pow]
  by_cases hv : A ∈ v.asIdeal
  · by_cases hx : x = 0
    · rw [hx, mul_zero]; exact intAt_zero v
    apply intAt_of_nonneg
    have h1 := (SquareClasses.ord_coe_pos v hA).2 hv
    have h2 : (-ord v x).toNat ≤ m := (Finset.le_sup (f := fun v => (-ord v x).toNat)
      ((Set.Finite.mem_toFinset _).2 hv)).trans hm
    rw [ord_mul v (pow_ne_zero _ (coe_ne_zero' hA)) hx, ord_pow]
    have : (m : ℤ) ≤ m * ord v (up A) := le_mul_of_one_le_right (by omega) h1
    omega
  · exact IntAt.mul v (by rw [← map_pow]; exact intAt_coe v _) (h v hv)

/-- The valuation of `2 + 4u` when `u` has a pole. -/
theorem val_tr (w : Valuation K ℤᵐ⁰) (h2 : w 2 = 1) {u : K} (hu : 1 < w u) :
    w (2 + 4 * u) = w u := by
  have h4 : w (4 * u) = w u := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, map_mul, h2, one_mul, one_mul]
  rw [Valuation.map_add_eq_of_lt_right _ (by rwa [h2, h4]), h4]

theorem log_tr (w : Valuation K ℤᵐ⁰) (h2 : w 2 = 1) {u : K} {j : ℕ} (hj : 1 ≤ j)
    (hu : -(w u).log = -(j : ℤ)) : 2 + 4 * u ≠ 0 ∧ -(w (2 + 4 * u)).log = -(j : ℤ) := by
  have h0 : w u ≠ 0 := fun e => by rw [e] at hu; simp at hu; omega
  have hlt : 1 < w u := by
    rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  rw [val_tr w h2 hlt]
  exact ⟨fun e => h0 (by rw [← val_tr w h2 hlt, e, map_zero]), hu⟩

/-- A unit `x + y√F` with `y ≠ 0` has `pdeg x ≥ qreg F`, when `F` is divisible by a place. -/
theorem qreg_le {F x y : OInt K} (hF : F ≠ 0) {v : Pl K} (hv : F ∈ v.asIdeal) (hy : y ≠ 0)
    (h : x ^ 2 - F * y ^ 2 = 1) : 0 < pdeg x ∧ qreg F ≤ pdeg x := by
  have hpos : 0 < pdeg x := by
    by_contra h0
    have e : toPoly x ^ 2 - 1 = toPoly F * toPoly y ^ 2 := by
      have : x ^ 2 - 1 = F * y ^ 2 := by rw [← h]; ring
      have := congrArg (RatF.poly (k := K)).symm this
      simpa [toPoly] using this
    have hd : (toPoly x ^ 2 - 1).natDegree = 0 := by
      apply Nat.le_zero.1
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_one]
      unfold pdeg at h0; simp; omega
    have hne : toPoly F * toPoly y ^ 2 ≠ 0 :=
      mul_ne_zero (toPoly_eq_zero.not.2 hF) (pow_ne_zero _ (toPoly_eq_zero.not.2 hy))
    rw [e] at hd
    have hu : IsUnit (toPoly F * toPoly y ^ 2) :=
      Polynomial.isUnit_iff_degree_eq_zero.2 ((Polynomial.degree_eq_iff_natDegree_eq hne).2 hd)
    have hu' : IsUnit F := by
      have := (isUnit_of_mul_isUnit_left hu).map (RatF.poly (k := K))
      rwa [toPoly, RingEquiv.apply_symm_apply] at this
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hv hu')
  exact ⟨hpos, Nat.sInf_le ⟨hpos, x, y, hy, by rw [h]; exact isUnit_one, rfl⟩⟩

/-- The real part of `t`. -/
def tx (A c z : OInt K) : K := 1 + 2 * (up c ^ 2 * up z / up A)

/-- The coefficient of `√F` in `t`. -/
def ty (A c : OInt K) : K := 2 * up c / up A

theorem up_radF (A c z : OInt K) : up (radF A c z) = up z * (up A + up c ^ 2 * up z) := by
  simp only [radF, famH, up, map_mul, map_add, map_pow]

theorem norm_t {A c z : OInt K} (hA : A ≠ 0) : tx A c z ^ 2 - up (radF A c z) * ty A c ^ 2 = 1 := by
  have := coe_ne_zero' hA
  rw [up_radF, tx, ty]; field_simp; ring

theorem two_tx (A c z : OInt K) : 2 * tx A c z = famTr A c z := by rw [tx, famTr]; ring

theorem famTr_eq (A c z : OInt K) : famTr A c z = 2 + 4 * (up c ^ 2 * up z / up A) := by
  rw [famTr]; ring

theorem ty_ne {A c : OInt K} (hA : A ≠ 0) (hc : c ≠ 0) : ty A c ≠ 0 :=
  div_ne_zero (mul_ne_zero (KernelCore.two_ne_zero' K) (coe_ne_zero' hc)) (coe_ne_zero' hA)

theorem val_two (v : Pl K) : v.valuation K 2 = 1 :=
  (SquareClasses.ord_eq_zero_iff v (KernelCore.two_ne_zero' K)).1 (SquareClasses.ord_two (SquareClasses.two_notMem v))

theorem ordInf_two_mul (x : K) : ordInf (2 * x) = ordInf x := by
  rw [ordInf, ordInf, map_mul, SquareClasses.vinf_two, one_mul]

end Gen

/-! ### Members -/

section Mem

variable {Z : Setup} {B : Fixed Z} {A c z : OInt Z.k}

theorem h_ne (h : B.Member A c z) : famH A c z ≠ 0 := (SquareClasses.notMem_of_span (SquareClasses.primeTo_iff.1 h.shaped.2.2)).1

theorem F_ne (h : B.Member A c z) : radF A c z ≠ 0 := mul_ne_zero h.shaped.1 (h_ne h)

theorem ord_F_T (h : B.Member A c z) {v : Pl Z.k} (hv : v ∈ B.T₀) :
    ord v (up (radF A c z)) = if v ∈ B.q₀ then 1 else 0 := by
  obtain ⟨hz, ez, hh⟩ := h.shaped
  obtain ⟨h0, hhT⟩ := SquareClasses.notMem_of_span (SquareClasses.primeTo_iff.1 hh)
  rw [SquareClasses.cls_eq B hz, SquareClasses.prodV_eq] at ez
  rw [radF, up, map_mul, ord_mul v (coe_ne_zero' hz) (coe_ne_zero' h0),
    (SquareClasses.ord_coe_eq_zero v h0).2 (hhT v hv), SquareClasses.ord_eq_ex v hz, ez,
    SquareClasses.ex_mul v (SquareClasses.rad_ne _) (SquareClasses.out_ne _ _), SquareClasses.ex_rad, SquareClasses.out, SquareClasses.ex_outI_of_mem _ hv]
  split_ifs <;> simp

theorem ord_F_q₀ (h : B.Member A c z) {v : Pl Z.k} (hv : v ∈ B.q₀) :
    ord v (up (radF A c z)) = 1 := by rw [ord_F_T h (B.q₀_sub v hv).1, ite_eq_left hv]

theorem ord_F_le (h : B.Member A c z) (v : Pl Z.k) : ord v (up (radF A c z)) ≤ 1 := by
  by_cases hv : v ∈ B.T₀
  · rw [ord_F_T h hv]; split_ifs <;> simp
  have hs := h.sqfree
  rw [SquareClasses.cls_eq B (F_ne h)] at hs
  rw [← SquareClasses.ord_out _ hv (F_ne h)]
  by_contra! hlt
  refine v.prime.not_isUnit (hs _ ((SquareClasses.dvd_iff_ex (mul_ne_zero v.ne_bot v.ne_bot)
    (SquareClasses.out_ne _ _)).2 fun w => ?_))
  rw [SquareClasses.ex_mul w v.ne_bot v.ne_bot, SquareClasses.ex_pl]
  split_ifs with e
  · subst e; omega
  · exact Nat.zero_le _

theorem exists_dvd_F (h : B.Member A c z) : ∃ v : Pl Z.k, radF A c z ∈ v.asIdeal := by
  by_contra! hn
  apply h.nontriv
  rw [SquareClasses.cls_eq B (F_ne h)]
  refine SquareClasses.eq_of_ex (SquareClasses.out_ne _ _) one_ne_zero fun v => ?_
  have h1 : SquareClasses.ex v (Ideal.span {radF A c z}) = 0 :=
    (SquareClasses.ex_eq_zero v (SquareClasses.span_ne (F_ne h))).2 (mt Ideal.dvd_span_singleton.1 (hn v))
  have := (SquareClasses.dvd_iff_ex (SquareClasses.outI_ne _ _) (SquareClasses.span_ne (F_ne h))).1
    (SquareClasses.outI_dvd B.T₀ (SquareClasses.span_ne (F_ne h))) v
  rw [SquareClasses.ex_one, SquareClasses.out]; omega

theorem fits (h : B.Member A c z) : B.δ.Fits (radF A c z) := fun q hq => by
  have e := ord_F_q₀ h (B.E_sub hq)
  refine ⟨(SquareClasses.ord_coe_pos q (F_ne h)).1 (by omega), fun h2 => ?_⟩
  have := (SquareClasses.le_ord_coe_iff q (F_ne h) 2).2 h2
  omega

theorem embeddable (hZ : Z.Reduced Z.S) (hC : SqCriteria Z.k) (h : B.Member A c z)
    (hF : ¬ IsSquare (up (radF A c z))) : Embeddable Z.toAlg (radF A c z) := by
  refine ⟨hF, fun v hv hl => ?_, fun h' => absurd h' hZ.1⟩
  have := (SquareClasses.sqAt_iff.1 ((hC.sqAt v (SquareClasses.two_notMem v) _).2 ⟨coe_ne_zero' (F_ne h), hl⟩)).even
  rw [ord_F_q₀ h (B.ram_sub v hv)] at this
  exact absurd this (by decide)

theorem ord_A {p : Pl Z.k} (hp : Z.S = {p}) {j : Z.Tv → ℕ} (hA : A ≠ 0) (h : GenAt Z j A)
    (v : {v // v ∈ Z.S}) : ord v.1 (up A) = j (some v) := by
  have key : ∀ u, u ∈ Z.S → u = p := fun u hu => Finset.mem_singleton.1 (hp ▸ hu)
  have hu : (Finset.univ : Finset {v // v ∈ Z.S}) = {v} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun w _ => Subtype.ext
      ((key _ w.2).trans (key _ v.2).symm)⟩
  rw [GenAt, hu, Finset.prod_singleton] at h
  rw [SquareClasses.ord_eq_ex _ hA, h, SquareClasses.ex_pow _ v.1.ne_bot, SquareClasses.ex_pl, ite_eq_left rfl]; simp

theorem mem_A {p : Pl Z.k} (hp : Z.S = {p}) {j : Z.Tv → ℕ} (hA : A ≠ 0) (h : GenAt Z j A)
    (hj : ∀ i, 1 ≤ j i) {v : Pl Z.k} (hv : v ∈ Z.S) : A ∈ v.asIdeal := by
  rw [← SquareClasses.ord_coe_pos v hA, ord_A hp hA h ⟨v, hv⟩]
  have := hj (some ⟨v, hv⟩); omega

/-- Coordinates of an integral unit. -/
theorem exists_coords (h : B.Member A c z) {x y : Z.k}
    (hn : x ^ 2 - up (radF A c z) * y ^ 2 = 1) (hx : IsIntegral (OInt Z.k) (2 * x)) :
    ∃ x' y' : OInt Z.k, up x' = x ∧ up y' = y ∧ x' ^ 2 - radF A c z * y' ^ 2 = 1 := by
  have hx' := fun v => intAt_of_two v (intAt_of_isIntegral v hx)
  obtain ⟨x', rfl⟩ := exists_coe_of_intAt hx'
  obtain ⟨y', rfl⟩ := exists_coe_of_intAt fun v =>
    intAt_im v (F_ne h) (ord_F_le h v) (hx' v) (hn ▸ intAt_one v)
  refine ⟨x', y', rfl, rfl, OInt.coe_injective ?_⟩
  rw [map_sub, map_mul, map_pow, map_pow, map_one]; exact hn

/-- A deep unit, cleared of its denominator, is `x' + m₀ y' √F`. -/
theorem exists_deep (h : B.Member A c z) (hA : ∀ v ∈ Z.S, A ∈ v.asIdeal) {x y : Z.k}
    (hd : B.δ.DeepUnit (radF A c z) x y) :
    ∃ (n : ℕ) (x' y' : OInt Z.k), up x' = up (A ^ n) * x ∧
      up B.δ.m₀ * up y' = up (A ^ n) * y := by
  obtain ⟨⟨hn, hx⟩, hy⟩ := hd
  have hA0 := h.params.1.1
  have hm := B.δ.supp.1
  have hx' : ∀ v : Pl Z.k, A ∉ v.asIdeal → IntAt v x := fun v hv =>
    intAt_of_two v (hx v fun h' => hv (hA v h'))
  obtain ⟨n, hn1⟩ := exists_clear hA0 hx'
  obtain ⟨m, hm1⟩ := exists_clear hA0 fun v hv =>
    intAt_im v (F_ne h) (ord_F_le h v) (hx' v hv) (hn ▸ intAt_one v)
  obtain ⟨x', ex⟩ := hn1 (max n m) (le_max_left _ _)
  obtain ⟨b, eb⟩ := hm1 (max n m) (le_max_right _ _)
  obtain ⟨y', rfl⟩ := dvd_of_ord (b := b) hm fun v hv => by
    by_cases hb : b = 0
    · exact Or.inl hb
    right
    have hb' := coe_ne_zero' hb
    rw [eb] at hb'
    have h1 := hy v (B.δ.supp.2 v hv)
    rw [eb, SquareClasses.ord_le_ord v (coe_ne_zero' hm) hb', SquareClasses.val_eq_exp v (coe_ne_zero' hm), map_mul]
    exact (mul_le_of_le_one_left' (v.valuation_le_one _)).trans h1
  exact ⟨_, x', y', ex, by rw [← eb]; exact (map_mul _ _ _).symm⟩

end Mem

end

end Orbital
