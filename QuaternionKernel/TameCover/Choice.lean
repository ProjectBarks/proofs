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

public import QuaternionKernel.TameCover.Tower

/-!
# Choosing the element `x = 1 + t √d`

Weak approximation in `k`, local conditions on `t` making `(1 + t √d)/(1 - t √d)` a
uniformizer or a principal unit, and recovery of coordinates near `1`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace TameCover

open NumberField IsDedekindDomain
open QuaternionKernel.Local
open QuaternionKernel (Kv Place ordv OrdGe resCard LocSq)
open QuaternionKernel.Squares (IntAt up intAt_one intAt_zero QE toQ scE cjE rtE quoE nm)
open Inputs (QNear)

/-! ### Local conditions -/

section Local

variable {F : Type} [Field F] [LField F]

/-- `(1 + t s)/(1 - t s)`. -/
def ratio (s t : F) : F := (1 + t * s) / (1 - t * s)

theorem ord_eq_of_near {x y : F} (hy : y ≠ 0) (h : Sm (ord y + 1) (x - y)) :
    x ≠ 0 ∧ ord x = ord y := by
  have h1 : ¬ Sm (ord y + 1) x := fun H => not_sm_ord_succ hy ((sm_congr h).1 H)
  exact ⟨ne_zero_of_not_sm h1,
    ord_eq_of_sm ((sm_congr (h.mono (by omega))).2 (sm_ord y)) h1⟩

theorem sm_mul_of {k : ℤ} {x s : F} (hs : s ≠ 0) (h : Sm (k - ord s) x) : Sm k (x * s) := by
  have := (sm_mul_iff' (k := k - ord s) (x := x) hs).2 h
  rwa [sub_add_cancel] at this

/-- Near a suitable `t₀`, the ratio is a uniformizer. -/
theorem exists_ratio_unif {s : F} (hs : s ≠ 0) :
    ∃ (t₀ : F) (m : ℤ), ∀ t, Sm m (t - t₀) → ratio s t ≠ 0 ∧ ord (ratio s t) = 1 := by
  have he := ord_nonneg_two (F := F)
  set u : F := π F ^ (ord (2 : F) + 1) with hu
  have hu0 : u ≠ 0 := zpow_ne_zero _ π_ne_zero
  have huo : ord u = ord (2 : F) + 1 := by rw [hu, ord_zpow, ord_π, mul_one]
  refine ⟨(u - 1) / s, ord (2 : F) + 2 - ord s, fun t ht => ?_⟩
  have h1 : Sm (ord u + 1) (1 + t * s - u) := by
    rw [show 1 + t * s - u = (t - (u - 1) / s) * s by field_simp; ring]
    exact sm_mul_of hs (ht.mono (by omega))
  obtain ⟨h10, h1o⟩ := ord_eq_of_near hu0 h1
  have h2 : Sm (ord (2 : F) + 1) (1 - t * s - 2) := by
    rw [show 1 - t * s - 2 = -(1 + t * s) by ring]
    have := sm_ord (1 + t * s)
    rw [h1o, huo] at this
    exact this.neg
  obtain ⟨h20, h2o⟩ := ord_eq_of_near two_ne_zero h2
  refine ⟨div_ne_zero h10 h20, ?_⟩
  rw [ratio, div_eq_mul_inv, ord_mul h10 (inv_ne_zero h20), ord_inv, h1o, h2o, huo]; ring

/-- For small `t`, the ratio is a principal unit. -/
theorem ratio_deep {s t : F} (hs : s ≠ 0) (ht : Sm (1 - ord s) t) :
    ratio s t ≠ 0 ∧ Sm 1 (ratio s t - 1) := by
  have h := sm_mul_of hs ht
  have hu : vl (1 - t * s) = 1 := unit_of_sm_sub_one (by simpa using h.neg)
  have hu' : vl (1 + t * s) = 1 := unit_of_sm_sub_one (by simpa using h)
  have h0 := ne_zero_of_unit hu
  refine ⟨div_ne_zero (ne_zero_of_unit hu') h0, ?_⟩
  rw [ratio, div_sub_one h0, div_eq_mul_inv, sm_unit_mul_iff (unit_inv hu),
    show 1 + t * s - (1 - t * s) = 2 * (t * s) by ring]
  exact Sm.two.mul' h (by omega)

end Local

/-! ### Approximation -/

variable {k : Type} [Field k] [NumberField k]

theorem ordGe_iff {v : Place k} {m : ℤ} {x : k} : OrdGe v m x ↔ Sm m (emb v x) :=
  (sm_emb v).symm

/-- A positive integer of prescribed depth on a finite set of places. -/
theorem exists_deepNat (V : Finset (Place k)) (e : Place k → ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∀ v ∈ V, e v ≤ ord (emb v (N : k)) := by
  set M : ℕ := ∏ v ∈ V, resCard v with hM
  have hM0 : 0 < M := Finset.prod_pos fun v _ =>
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  set E : ℕ := V.sup fun v => (e v).toNat with hE
  refine ⟨M ^ E, pow_pos hM0 _, fun v hv => ?_⟩
  have h1 : 1 ≤ ord (emb v (M : k)) := by
    rw [map_natCast]
    exact (sm_iff (by exact_mod_cast hM0.ne')).1 ((sm_one_natCast_adic v).2
      (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem resCard hv))
        (Ideal.absNorm_mem _)))
  have h2 : e v ≤ E := (Int.self_le_toNat _).trans
    (by exact_mod_cast Finset.le_sup (f := fun v => (e v).toNat) hv)
  rw [Nat.cast_pow, map_pow, ord_pow]
  nlinarith

/-- **Weak approximation** in `k`. -/
theorem weakApprox (V : Finset (Place k)) (x : ∀ v, Kv v) (m : Place k → ℤ) :
    ∃ t : k, ∀ v ∈ V, Sm (m v) (emb v t - x v) := by
  classical
  obtain ⟨N, hN, hNv⟩ := exists_deepNat V fun v => -ord (x v)
  have hN0 : ∀ v : Place k, (N : Kv v) ≠ 0 := fun v => by exact_mod_cast hN.ne'
  simp only [map_natCast] at hNv
  have hint : ∀ v ∈ V, Sm 0 ((N : Kv v) * x v) := fun v hv =>
    (sm_ord _).mul' (sm_ord _) (by have := hNv v hv; omega)
  let e : Place k → ℕ := fun v => (m v + ord (N : Kv v)).toNat
  have : ∀ v : V, ∃ a : 𝓞 k, Sm (e v) (emb v.1 (a : k) - N * x v) := fun v =>
    exists_int_sm v.1 (hint v v.2) _
  choose a ha using this
  obtain ⟨y, hy⟩ := exists_forall_sub_mem_ideal (s := V) (·.asIdeal) e (fun v _ => v.prime)
    (fun _ _ _ _ h h' => h (HeightOneSpectrum.ext h')) a
  refine ⟨(y : k) / N, fun v hv => ?_⟩
  have h1 : Sm (e v) (emb v (y : k) - emb v (a ⟨v, hv⟩ : k)) := by
    rw [← map_sub, show (y : k) - a ⟨v, hv⟩ = ((y - a ⟨v, hv⟩ : 𝓞 k) : k) by simp]
    exact (sm_emb_int v).2 (hy v hv)
  have h2 := sm_trans h1 (ha ⟨v, hv⟩)
  have h3 : (emb v ((y : k) / N) - x v) * N = emb v (y : k) - N * x v := by
    have := hN0 v
    rw [map_div₀, map_natCast]; field_simp
  rw [← h3] at h2
  exact (sm_mul_iff' (hN0 v)).1 (h2.mono (Int.self_le_toNat _))

/-- A common shift preserving prescribed depths. -/
theorem exists_shift (V : Finset (Place k)) (m : Place k → ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∀ v ∈ V, ∀ R : ℕ, Sm (m v) (emb v ((N * R : ℕ) : k)) := by
  obtain ⟨N, hN, h⟩ := exists_deepNat V m
  refine ⟨N, hN, fun v hv R => ?_⟩
  rw [Nat.cast_mul, map_mul, map_natCast (emb v) R]
  exact ((sm_ord _).mono (h v hv)).mul' (Sm.natCast R) (by omega)

/-! ### Coordinates near `1` -/

variable {d : k} [Fact (¬ IsSquare d)]

theorem intAt_iff_sm {v : Place k} {x : k} : IntAt v x ↔ Sm 0 (emb v x) := by
  rw [sm_emb]; simp [IntAt]

/-- The depth required of the modulus `D`. -/
def depthD (d : k) (n : ℕ) (v : Place k) : ℤ :=
  n + ord (2 : Kv v) + |ord (emb v d)| + 1

theorem cong1_cj {w : Place (QE d)} {D : k} {s : QE d}
    (h : ∀ w' : Place (QE d), und k w' = und k w → Cong1 w' (scE D) s) :
    Cong1 w (scE D) (cjE s) := by
  obtain ⟨w', h1, h2⟩ := exists_conj (cjE (F := d)) w
  have := h w' h2
  rw [Cong1, IntAt, h1, map_div₀, map_sub, map_one, QuaternionKernel.Squares.cjE_sc] at this
  exact this

/-- If `s ≡ 1 mod D` above `v`, then `s / s̄` is close to `1` at `v`. -/
theorem qnear_quoE {v : Place k} {n : ℕ} {D : k} (hD : D ≠ 0)
    (hDv : depthD d n v ≤ ord (emb v D)) {s : QE d} (hs : s ≠ 0)
    (h : ∀ w : Place (QE d), und k w = v → Cong1 w (scE D) s) :
    QNear v n (crd (quoE s)) := by
  obtain ⟨w, hw⟩ := exists_und_eq (QE d) v
  have hd0 : d ≠ 0 := QuaternionKernel.Squares.F_ne_zero
  have hD0 : emb v D ≠ 0 := by simpa using hD
  have hd0' : emb v d ≠ 0 := by simpa using hd0
  have h2 := ord_nonneg_two (F := Kv v)
  have habs1 := le_abs_self (ord (emb v d))
  have habs2 := neg_abs_le (ord (emb v d))
  unfold depthD at hDv
  have hDE : (scE D : QE d) ≠ 0 := QuaternionKernel.Squares.scE_ne_zero hD
  have hlt : w.valuation (QE d) (scE D) < 1 := by
    rw [val_ext_lt_one, hw, ← vl_emb]; exact sm_one_iff.1 ((sm_ord _).mono (by omega))
  have hy : Cong1 w (scE D) (quoE s) := by
    rw [quoE_eq s hs]; exact (h w hw).div hDE hlt (cong1_cj (hw ▸ h))
  have hy' : Cong1 w (scE D) (cjE (quoE s)) := by
    rw [quoE_eq s hs, map_div₀, QuaternionKernel.Squares.cjE_cjE]
    exact (cong1_cj (hw ▸ h)).div hDE hlt (h w hw)
  set y := quoE s
  have hsum : IntAt v (2 * ((crd y).1 - 1) / D) := by
    rw [← hw, ← intAt_ext w]
    have : algebraMap k (QE d) (2 * ((crd y).1 - 1) / D) = (y - 1) / scE D + (cjE y - 1) / scE D := by
      rw [← add_div, map_div₀, show 2 * ((crd y).1 - 1) = 2 * (crd y).1 - 2 by ring, map_sub,
        show algebraMap k (QE d) (2 * (crd y).1) = y + cjE y from (crd_add_cj y).symm, map_ofNat]
      ring
    rw [this]; exact IntAt.add w hy hy'
  have hdif : IntAt v (4 * d * (crd y).2 ^ 2 / D ^ 2) := by
    rw [← hw, ← intAt_ext w]
    have : algebraMap k (QE d) (4 * d * (crd y).2 ^ 2 / D ^ 2) =
        ((y - 1) / scE D - (cjE y - 1) / scE D) * ((y - 1) / scE D - (cjE y - 1) / scE D) := by
      rw [← sub_div, sub_sub_sub_cancel_right, crd_sub_cj, ← sq, div_pow, mul_pow, sq (rtE d),
        QuaternionKernel.Squares.rtE_mul]
      simp only [map_div₀, map_mul, map_pow, map_ofNat]; ring
    rw [this]; exact (IntAt.sub w hy hy').mul w (IntAt.sub w hy hy')
  rw [intAt_iff_sm] at hsum hdif
  simp only [map_div₀, map_mul, map_sub, map_pow, map_one, map_ofNat] at hsum hdif
  refine ⟨ordGe_iff.2 ?_, ordGe_iff.2 ?_⟩
  · rw [map_sub, map_one, show emb v (crd y).1 - 1 =
      2 * (emb v (crd y).1 - 1) / emb v D * (emb v D * 2⁻¹) by field_simp]
    refine hsum.mul' (l := n) ((sm_iff (mul_ne_zero hD0 (by simp))).2 ?_) (by omega)
    rw [ord_mul hD0 (by simp), ord_inv]; omega
  · have h4 : (4 : Kv v) = 2 ^ 2 := by norm_num
    have hc : emb v D ^ 2 * (4 * emb v d)⁻¹ ≠ 0 := by simp [hD0, hd0']
    have hsq : Sm (2 * n) (emb v (crd y).2 ^ 2) := by
      rw [show emb v (crd y).2 ^ 2 = 4 * emb v d * emb v (crd y).2 ^ 2 / emb v D ^ 2 *
        (emb v D ^ 2 * (4 * emb v d)⁻¹) by field_simp]
      refine hdif.mul' (l := 2 * n) ((sm_iff hc).2 ?_) (by omega)
      rw [ord_mul (pow_ne_zero _ hD0) (by simp [hd0']), ord_inv, ord_mul (by norm_num) hd0',
        h4, ord_pow, ord_pow]
      push_cast; omega
    by_cases h0 : emb v (crd y).2 = 0
    · rw [h0]; exact Sm.zero _
    rw [sm_iff (pow_ne_zero _ h0), ord_pow] at hsq
    rw [sm_iff h0]; push_cast at hsq; omega

end TameCover

end
