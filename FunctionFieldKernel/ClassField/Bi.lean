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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Frob

/-! The transfer between a cyclic extension of prime degree and a constant extension. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

section Grp
variable {G : Type} [CommGroup G] {s t : G →* G}

theorem comm_iter (h : ∀ x, s (t x) = t (s x)) (i : ℕ) (x : G) : s (t^[i] x) = t^[i] (s x) :=
  Function.Commute.iterate_right (f := s) h i x

theorem comm_cn (h : ∀ x, s (t x) = t (s x)) (n : ℕ) (x : G) : s (cn t n x) = cn t n (s x) :=
  map_cn t s t h n x

theorem iter_comm (h : ∀ x, s (t x) = t (s x)) (i j : ℕ) (x : G) :
    s^[i] (t^[j] x) = t^[j] (s^[i] x) :=
  (Function.Commute.iterate_right (f := s) h j).iterate_left i x

theorem iter_mod {n : ℕ} (h : ∀ x, s^[n] x = x) (i : ℕ) (x : G) : s^[i % n] x = s^[i] x := by
  conv_rhs => rw [← Nat.mod_add_div i n, Function.iterate_add_apply, Function.iterate_mul,
    Function.iterate_fixed (h x)]

/-- The transfer data: `a = N_s x`, `t x / x = s y / y`. -/
structure Tr (s t : G →* G) (l : ℕ) (a x y : G) : Prop where
  nrm : cn s l x = a
  rel : t x / x = s y / y

theorem Tr.rel_iter {l : ℕ} {a x y : G} (T : Tr s t l a x y) (h : ∀ x, s (t x) = t (s x))
    (g : ℕ) : Tr s (it t g) l a x (cn t g y) := by
  refine ⟨T.nrm, ?_⟩
  rw [it_apply, ← cn_diff', T.rel, map_div, comm_cn h]

/-- If `x / c = s z / z` and `t c / c = s d / d`, then `y / d` is fixed up to a coboundary. -/
theorem Tr.fixed {l f : ℕ} {a x y c d z : G} (T : Tr s t l a x y) (h : ∀ x, s (t x) = t (s x))
    (ht : ∀ x, t^[f] x = x) (hz : s z / z = x / c) (hd : t c / c = s d / d) :
    s (y / (t z / z * d)) = y / (t z / z * d) ∧
      cn t f (y / (t z / z * d)) * cn t f d = cn t f y := by
  refine ⟨?_, by rw [map_div, map_mul, cn_diff', ht, div_self', one_mul, div_mul_cancel]⟩
  have hx : x = c * (s z / z) := by rw [hz, mul_div_cancel]
  have h1 := T.rel
  rw [hx, map_mul, mul_div_mul_comm, hd, map_div] at h1
  rw [← div_eq_one, map_div, map_mul, map_div, div_div_div_comm, ← h1, ← h,
    mul_div_mul_comm, ← hd]
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_one, map_mul, map_div]
  abel

end Grp

theorem orderOf_toRingEquiv {K L : Type} [Field K] [Field L] [Algebra K L] (g : Gal(L/K)) :
    orderOf g.toRingEquiv = orderOf g :=
  orderOf_injective (⟨⟨AlgEquiv.toRingEquiv, rfl⟩, fun _ _ => rfl⟩ : Gal(L/K) →* (L ≃+* L))
    (fun _ _ h => AlgEquiv.ext fun x => DFunLike.congr_fun h x) g

theorem giter {K L : Type} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K)) (i : ℕ) (x : Lˣ) :
    (gal σ)^[i] x = gal (σ ^ i) x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl

variable (F K M : Type) [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M]
  [IsScalarTower F K M] [FiniteDimensional K M] [FF F K] [FF F M] [Finite F] [IsGalois K M]

/-- A bicyclic extension `M/K`: `σ` of prime order `l` generates the Galois group over a
constant extension, `τ` of order `m` is the relative Frobenius. -/
structure Bi where
  σ : Gal(M/K)
  τ : Gal(M/K)
  l : ℕ
  m : ℕ
  r : ℕ
  prime : l.Prime
  m_pos : 0 < m
  r_pos : 0 < r
  comm : σ * τ = τ * σ
  indep : ∀ i j : ℕ, σ ^ i * τ ^ j = 1 ↔ l ∣ i ∧ m ∣ j
  gen : ∀ g : Gal(M/K), ∃ i j : ℕ, σ ^ i * τ ^ j = g
  r_dvd : ∀ v : Pl F K, r ∣ v.degree
  frob : ∀ (W : Pl F M) (g : Gal(M/K)), IsFrob K W g → ∃ i, g = σ ^ i * τ ^ ((dn K W).degree / r)
  /-- Ramification comes from `σ` alone. -/
  ram_cases : ∀ W : Pl F M, ram K W = 1 ∨ (ram K W = l ∧ σ • W = W)
  fix_ord : ∀ (W : Pl F M) (z : M), ram K W = l → σ • W = W → σ z = z → (l : ℤ) ∣ W.ord z
  /-- Hasse's norm theorem over the fixed field of `σ`. -/
  hasse : ∀ a : Kˣ, (∀ (W : Pl F M) (e : ℕ), σ • W = W → (ram K W ≠ 1 ∨ (dn K W).ord a ≠ 0) →
    ∃ y : Mˣ, inc K M a / cn (gal σ) l y ∈ cong {W} e) → ∃ x : Mˣ, cn (gal σ) l x = inc K M a

namespace Bi

variable {F K M} (B : Bi F K M)

theorem σ_pow : B.σ ^ B.l = 1 := by simpa using (B.indep B.l 0).2 ⟨dvd_rfl, dvd_zero _⟩
theorem τ_pow : B.τ ^ B.m = 1 := by simpa using (B.indep 0 B.m).2 ⟨dvd_zero _, dvd_rfl⟩

theorem dvd_of_σ {i : ℕ} (h : B.σ ^ i = 1) : B.l ∣ i := ((B.indep i 0).1 (by simpa using h)).1
theorem dvd_of_τ {j : ℕ} (h : B.τ ^ j = 1) : B.m ∣ j := ((B.indep 0 j).1 (by simpa using h)).2

theorem orderOf_σ : orderOf B.σ = B.l :=
  Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one B.σ_pow) (B.dvd_of_σ (pow_orderOf_eq_one _))

theorem l_pos : 0 < B.l := B.prime.pos

theorem commute : Commute B.σ B.τ := B.comm

theorem c (x : Mˣ) : gal B.σ (gal B.τ x) = gal B.τ (gal B.σ x) :=
  Units.ext (DFunLike.congr_fun B.comm (x : M))

theorem per_σ (x : Mˣ) : (gal B.σ)^[B.l] x = x := by rw [giter, B.σ_pow]; rfl
theorem per_τ (x : Mˣ) : (gal B.τ)^[B.m] x = x := by rw [giter, B.τ_pow]; rfl

theorem h90σ (x : Mˣ) (hx : cn (gal B.σ) B.l x = 1) : ∃ z, gal B.σ z / z = x :=
  h90 B.σ.toRingEquiv B.l_pos ((orderOf_toRingEquiv _).trans B.orderOf_σ) x hx

theorem fixed {x : Mˣ} (h1 : gal B.σ x = x) (h2 : gal B.τ x = x) : x ∈ (inc K M).range := by
  obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (x : M)).2 fun g => by
    obtain ⟨i, j, rfl⟩ := B.gen g
    rw [AlgEquiv.mul_apply, ← coe_gal, ← giter, Function.iterate_fixed h2, ← coe_gal,
      ← giter, Function.iterate_fixed h1]
  exact ⟨Units.mk0 z (by rintro rfl; exact x.ne_zero (by rw [← hz, map_zero])), Units.ext hz⟩

/-- The exponent of `τ` in the Frobenius at `v`. -/
def β (v : Pl F K) : ℕ := v.degree / B.r

theorem deg_eq (v : Pl F K) : v.degree = B.r * B.β v := (Nat.mul_div_cancel' (B.r_dvd v)).symm

theorem β_pos (v : Pl F K) : 0 < B.β v :=
  Nat.pos_of_ne_zero fun h => (deg_pos v).ne' (by rw [B.deg_eq v, h, mul_zero])

theorem exists_tr (a : Kˣ) {x : Mˣ} (hx : cn (gal B.σ) B.l x = inc K M a) :
    ∃ (y : Mˣ) (b : Kˣ), Tr (gal B.σ) (gal B.τ) B.l (inc K M a) x y ∧
      cn (gal B.τ) B.m y = inc K M b := by
  obtain ⟨y, hy⟩ := B.h90σ (gal B.τ x / x) (by
    rw [map_div, ← comm_cn (fun x => (B.c x).symm), hx, gal_inc, div_self'])
  obtain ⟨b, hb⟩ := B.fixed (x := cn (gal B.τ) B.m y) (by
    rw [← div_eq_one, comm_cn B.c, ← map_div, hy, cn_diff', B.per_τ, div_self'])
    (apply_cn _ (B.per_τ y))
  exact ⟨y, b, ⟨hx, hy.symm⟩, hb.symm⟩

theorem mul_pow' (i j k : ℕ) : (B.σ ^ i * B.τ ^ j) ^ k = B.σ ^ (i * k) * B.τ ^ (j * k) := by
  rw [(B.commute.pow_pow i j).mul_pow, pow_mul, pow_mul]

theorem exists_frob (W : Pl F M) :
    ∃ α, IsFrob K W (B.σ ^ α * B.τ ^ B.β (dn K W)) := by
  obtain ⟨g, hg⟩ := exists_isFrob (K := K) W
  obtain ⟨i, rfl⟩ := B.frob W g hg
  exact ⟨i, hg⟩

/-- At an unramified place. -/
theorem grid {a b : Kˣ} {x y : Mˣ} (T : Tr (gal B.σ) (gal B.τ) B.l (inc K M a) x y)
    (hb : cn (gal B.τ) B.m y = inc K M b) {W : Pl F M} (he : ram K W = 1) {α : ℕ}
    (hα : IsFrob K W (B.σ ^ α * B.τ ^ B.β (dn K W))) :
    (B.l * B.m : ℤ) ∣ B.m * α * (dn K W).ord a + B.l * B.β (dn K W) * (dn K W).ord b := by
  let V : Mˣ → ℕ → ℕ → ℤ := fun z i j => W.ord ((gal B.σ)^[i] ((gal B.τ)^[j] z))
  have hfix : ∀ z i j, V z (i + α) (j + B.β (dn K W)) = V z i j := fun z i j => by
    simp only [V]
    rw [add_comm i, add_comm j, Function.iterate_add_apply, Function.iterate_add_apply,
      iter_comm B.c i, giter B.σ α, giter B.τ, coe_gal, coe_gal, ← AlgEquiv.mul_apply]
    exact ord_dec hα.1 _
  refine grid_dvd (V x) (V y) _ _ _ _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (hfix x) (hfix y)
  · simp only [V]
    have e1 : (gal B.σ)^[i] ((gal B.τ)^[j + 1] x) / (gal B.σ)^[i] ((gal B.τ)^[j] x) =
        it (gal B.σ) i (it (gal B.τ) j (gal B.τ x / x)) := by
      rw [map_div, map_div]; rfl
    have e2 : (gal B.σ)^[i + 1] ((gal B.τ)^[j] y) / (gal B.σ)^[i] ((gal B.τ)^[j] y) =
        it (gal B.σ) i (it (gal B.τ) j (gal B.σ y / y)) := by
      rw [map_div, map_div, it_apply (gal B.τ), ← comm_iter B.c]; rfl
    rw [← ord_divU, ← ord_divU, e1, e2, T.rel]
  · have : cn (gal B.σ) B.l ((gal B.σ)^[i] ((gal B.τ)^[j] x)) = inc K M a := by
      rw [cn_iter _ (B.per_σ _), ← it_apply, ← map_cn (gal B.σ) (it (gal B.τ) j) (gal B.σ)
        (fun z => (comm_iter B.c j z).symm), T.nrm, it_apply,
        Function.iterate_fixed (gal_inc _ _)]
    have h2 := ord_cn' W (gal B.σ) B.l ((gal B.σ)^[i] ((gal B.τ)^[j] x))
    rw [this, ord_inc, he, Nat.cast_one, one_mul] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun k _ => by simp only [V]; rw [add_comm, Function.iterate_add_apply]
  · have : cn (gal B.τ) B.m ((gal B.σ)^[i] ((gal B.τ)^[j] y)) = inc K M b := by
      rw [← it_apply (gal B.σ), ← map_cn (gal B.τ) (it (gal B.σ) i) (gal B.τ)
        (fun z => (comm_iter (fun z => (B.c z).symm) i z).symm), it_apply,
        cn_iter _ (B.per_τ _), hb, Function.iterate_fixed (gal_inc _ _)]
    have h2 := ord_cn' W (gal B.τ) B.m ((gal B.σ)^[i] ((gal B.τ)^[j] y))
    rw [this, ord_inc, he, Nat.cast_one, one_mul] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [V]; rw [add_comm, Function.iterate_add_apply, iter_comm B.c i k]

/-- The two divisibilities are equivalent. -/
theorem dvd_iff {α β : ℕ} {A C : ℤ} (h : (B.l * B.m : ℤ) ∣ B.m * α * A + B.l * β * C) :
    (B.l : ℤ) ∣ α * A ↔ (B.m : ℤ) ∣ β * C := by
  have hl : (B.l : ℤ) ≠ 0 := by exact_mod_cast B.l_pos.ne'
  have hm : (B.m : ℤ) ≠ 0 := by exact_mod_cast B.m_pos.ne'
  have h1 : (B.l : ℤ) ∣ α * A ↔ (B.l * B.m : ℤ) ∣ B.m * α * A := by
    rw [mul_comm (B.l : ℤ), mul_assoc, mul_dvd_mul_iff_left hm]
  have h2 : (B.m : ℤ) ∣ β * C ↔ (B.l * B.m : ℤ) ∣ B.l * β * C := by
    rw [mul_assoc, mul_dvd_mul_iff_left hl]
  rw [h1, h2]
  exact ⟨fun h' => (dvd_add_right h').1 h, fun h' => (dvd_add_left h').1 h⟩

theorem dvd_deg_iff (v : Pl F K) (C : ℤ) :
    ((B.r * B.m : ℕ) : ℤ) ∣ v.degree * C ↔ (B.m : ℤ) ∣ B.β v * C := by
  rw [B.deg_eq v]
  push_cast
  rw [mul_assoc, mul_dvd_mul_iff_left (by exact_mod_cast B.r_pos.ne')]

/-- The product formula. -/
theorem dvd_of_forall_ne (b : Kˣ) (v : Pl F K)
    (h : ∀ w, w ≠ v → (B.m : ℤ) ∣ B.β w * w.ord b) : (B.m : ℤ) ∣ B.β v * v.ord b := by
  classical
  rw [← B.dvd_deg_iff]
  have hs : ∑ w ∈ insert v (pdiv F b).support, (w.degree : ℤ) * w.ord b = 0 := by
    rw [← sum_deg_pdiv (F := F) b]
    refine (Finset.sum_subset (Finset.subset_insert _ _) fun w _ hw => ?_).symm
    rw [Finsupp.notMem_support_iff, pdiv_apply] at hw
    rw [hw, mul_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self v _)] at hs
  rw [eq_neg_of_add_eq_zero_left hs, dvd_neg]
  exact Finset.dvd_sum fun w hw => (B.dvd_deg_iff w _).2 (h w (Finset.ne_of_mem_erase hw))

/-- If `l β ∣ m` then `σ` does not fix an unramified place. -/
theorem not_fix {W : Pl F M} (he : ram K W = 1) (hm : B.l * B.β (dn K W) ∣ B.m) :
    B.σ • W ≠ W := by
  intro hσ
  obtain ⟨α, hα⟩ := B.exists_frob W
  obtain ⟨k, hk⟩ := hα.exists_pow he hσ
  rw [B.mul_pow'] at hk
  have h1 : B.σ ^ (α * k + (B.l - 1)) * B.τ ^ (B.β (dn K W) * k) = 1 := by
    rw [add_comm, pow_add, mul_assoc, hk, ← pow_succ, Nat.sub_add_cancel B.l_pos, B.σ_pow]
  obtain ⟨h2, h3⟩ := (B.indep _ _).1 h1
  have h4 : B.l ∣ k := Nat.dvd_of_mul_dvd_mul_left (B.β_pos _) (mul_comm B.l _ ▸ hm.trans h3)
  have h5 : B.l ∣ B.l - 1 := (Nat.dvd_add_right (h4.mul_left α)).1 h2
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt B.prime.one_lt) h5
  have := B.l_pos
  omega

end Bi

end

end ClassField
