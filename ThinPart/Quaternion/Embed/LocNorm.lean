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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Embed.QGrp
public import ThinPart.Quaternion.Embed.LocSq

@[expose] public section

set_option linter.all false

/-!
# The norm index of a quadratic extension of a local field

For a nonsquare `a` in a nonarchimedean local field, the norms from `F(√a)` have index two.
The proof computes the Herbrand quotient of the conjugation, using an acyclic group of deep
principal units. For this method see J.-P. Serre, *Local Fields*, Chapter VIII, §4.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace GapTheory.QF.Embed

open Subgroup GapTheory.QF.Local QG

variable {F : Type} [Field F] [LField F]

/-- `x + y √a` lies in `ϖ^k (O θ + O θ̄)`, where `θ = (1 + √a) / 2`. -/
def Lat (k : ℤ) (x y : F) : Prop := Sm k (x + y) ∧ Sm k (x - y)

namespace Lat

variable {k l : ℤ} {x y u v : F}

theorem add (h : Lat k x y) (h' : Lat k u v) : Lat k (x + u) (y + v) :=
  ⟨by convert h.1.add h'.1 using 1; ring, by convert h.2.add h'.2 using 1; ring⟩

theorem conj (h : Lat k x y) : Lat k x (-y) :=
  ⟨by convert h.2 using 1; ring, by convert h.1 using 1; ring⟩

theorem of (hx : Sm k x) (hy : Sm k y) : Lat k x y := ⟨hx.add hy, hx.sub hy⟩

theorem mono (h : Lat l x y) (hkl : k ≤ l) : Lat k x y := ⟨h.1.mono hkl, h.2.mono hkl⟩

theorem left (h : Lat k x y) : Sm (k - e2 F) x := by
  have := sm_half (k := k - e2 F) (x := (x + y) + (x - y)) (by simpa using h.1.add h.2)
  convert this using 1; ring

theorem right (h : Lat k x y) : Sm (k - e2 F) y := by
  have := sm_half (k := k - e2 F) (x := (x + y) - (x - y)) (by simpa using h.1.sub h.2)
  convert this using 1; ring

theorem smul {c : F} (hc : Sm l c) (h : Lat k x y) : Lat (k + l) (x * c) (y * c) :=
  ⟨by convert h.1.mul hc using 1; ring, by convert h.2.mul hc using 1; ring⟩

theorem mul {a : F} (ha : Sm 0 a) (h : Lat k x y) (h' : Lat l u v) :
    Lat (k + l - 2 * e2 F) (x * u + a * y * v) (x * v + y * u) :=
  of ((h.left.mul' h'.left (by omega)).add ((ha.mul h.right).mul' h'.right (by omega)))
    ((h.left.mul' h'.right (by omega)).add (h.right.mul' h'.left (by omega)))

theorem congr (h : Lat k x y) (hx : x = u) (hy : y = v) : Lat k u v := hx ▸ hy ▸ h

end Lat

theorem sm_sq {k : ℤ} {x : F} (h : Sm k x) : Sm (2 * k) (x ^ 2) := by simpa using h.pow 2

/-- The norm of `1 + x + y √a`. -/
theorem sm_nrm_sub_one {a x y : F} {k : ℤ} (ha : Sm 0 a) (hk : 2 * e2 F ≤ k) (h : Lat k x y) :
    Sm k (nrm a (1 + x) y - 1) := by
  have : nrm a (1 + x) y - 1 = (x + y) + (x - y) + x ^ 2 - a * y ^ 2 := by unfold nrm; ring
  rw [this]
  exact (((h.1.add h.2).add ((sm_sq h.left).mono (by omega))).sub
    (ha.mul' (sm_sq h.right) (by omega)))

/-- Boundedness of the coordinates of elements of integral norm. -/
theorem sm_of_sm_nrm {a x y : F} (hsq : ¬ IsSquare a) (ha : Sm 0 a) (h : Sm 0 (nrm a x y)) :
    Sm (-(e2 F : ℤ)) x ∧ Sm (-(2 * e2 F + ord a : ℤ)) y := by
  have ha0 := ne_zero_of_not_isSquare hsq
  have hx : Sm (-(e2 F : ℤ)) x := by
    by_contra hx
    have hx0 := ne_zero_of_not_sm hx
    rw [sm_iff hx0] at hx
    obtain ⟨z, hz, -⟩ := exists_sqrt_near (a := x) (d := a * y ^ 2) hx0 (by
      rw [ord_mul two_ne_zero hx0, ← e2_eq]; exact h.mono (by omega))
    have hy0 : y ≠ 0 := by
      rintro rfl
      have : Sm 0 (x ^ 2) := by simpa [nrm] using h
      rw [sm_iff (pow_ne_zero _ hx0), ord_pow] at this
      push_cast at this; omega
    exact hsq ⟨z / y, by rw [div_mul_div_comm, ← sq, ← sq, hz]; field_simp⟩
  refine ⟨hx, ?_⟩
  have h1 : Sm (-(2 * e2 F : ℤ)) (a * y ^ 2) := by
    rw [show a * y ^ 2 = x ^ 2 - nrm a x y by unfold nrm; ring]
    exact ((sm_sq hx).mono (by omega)).sub (h.mono (by omega))
  by_cases hy0 : y = 0
  · rw [hy0]; exact Sm.zero _
  rw [sm_iff (mul_ne_zero ha0 (pow_ne_zero _ hy0)), ord_mul ha0 (pow_ne_zero _ hy0),
    ord_pow] at h1
  have := (sm_iff ha0).1 ha
  rw [sm_iff hy0]
  push_cast at h1
  omega

theorem vl_nrm_of_lat {a x y : F} {k : ℤ} (ha : Sm 0 a) (hk : 2 * e2 F < k)
    (h : Lat k (x - 1) y) : vl (nrm a x y) = 1 := by
  have := sm_nrm_sub_one ha hk.le h
  rw [add_sub_cancel] at this
  exact unit_of_sm_sub_one (this.mono (by omega))

/-- The deep principal units of `F(√a)`. -/
def deep {a : F} (ha : Sm 0 a) {k : ℤ} (hk : 2 * e2 F < k) : Subgroup (QG a) where
  carrier := {g | Lat k (g.x - 1) g.y}
  one_mem' := show Lat k _ _ from Lat.of (by simp) (by simp)
  mul_mem' {g h} hg hh := by
    have hg : Lat k (g.x - 1) g.y := hg
    have hh : Lat k (h.x - 1) h.y := hh
    exact ((hg.add hh).add ((hg.mul ha hh).mono (by omega))).congr (by simp; ring) (by simp; ring)
  inv_mem' {g} hg := by
    have hg : Lat k (g.x - 1) g.y := hg
    have hu : vl g.n = 1 := vl_nrm_of_lat ha hk hg
    have hn : Sm k (g.n - 1) := by
      have := sm_nrm_sub_one ha hk.le hg
      rwa [add_sub_cancel] at this
    have h1 : Lat k (g.x - 1 + -(g.n - 1)) (-g.y + 0) := hg.conj.add (Lat.of hn.neg (Sm.zero _))
    have h2 := (h1.smul (sm_of_unit (unit_inv hu))).mono (k := k) (by omega)
    have := g.n_ne
    exact h2.congr (by rw [x_inv]; field_simp; ring) (by rw [y_inv]; ring)

section Deep

variable {a : F} {ha : Sm 0 a} {k : ℤ} {hk : 2 * e2 F < k}

theorem mem_deep {g : QG a} : g ∈ deep ha hk ↔ Lat k (g.x - 1) g.y := Iff.rfl

/-- An element `1 + x + y √a` of the deep group. -/
def mkDeep (ha : Sm 0 a) (hk : 2 * e2 F < k) {x y : F} (h : Lat k x y) : QG a :=
  ⟨1 + x, y, ne_zero_of_unit (vl_nrm_of_lat ha hk (by simpa using h))⟩

theorem mkDeep_mem {x y : F} (h : Lat k x y) : mkDeep ha hk h ∈ deep ha hk := by
  rw [mem_deep]; simpa [mkDeep] using h

theorem lat_half {s : F} (hs : Sm k s) : Lat k (s / 2) (s / 2) :=
  ⟨by convert hs using 1; ring, by simp⟩

theorem sm_one_sub (ha : Sm 0 a) : Sm 0 (1 - a) := Sm.one.sub ha

/-- Hilbert 90 inside the deep group. -/
theorem deep_h90 (hk' : 3 * e2 F < k) :
    deep ha hk ⊓ (trc cj).ker ≤ (deep ha hk).map (dif cj) := by
  rintro g ⟨hg, hn⟩
  have hn : g.n = 1 := mem_ker_trc.1 hn
  have hg : Lat k (g.x - 1) g.y := hg
  obtain ⟨x, y, hne⟩ := g
  change nrm a x y = 1 at hn
  change Lat k (x - 1) y at hg
  obtain ⟨x, rfl⟩ : ∃ x', x = 1 + x' := ⟨x - 1, by ring⟩
  rw [add_sub_cancel_left] at hg
  unfold nrm at hn
  -- the correction term
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - y * (1 - a) / 2 := ⟨_, rfl⟩
  have hw1 : vl w = 1 := unit_of_sm_sub_one (by
    rw [hw, show 1 - y * (1 - a) / 2 - 1 = -(y * (1 - a) / 2) by ring]
    have := hk'
    exact (sm_half (hg.right.mul' (sm_one_sub ha) (by omega))).neg)
  have hw0 := ne_zero_of_unit hw1
  have hs : Sm k ((x + y) * w⁻¹) := (sm_unit_mul_iff (unit_inv hw1)).2 hg.1
  refine ⟨mkDeep ha hk (lat_half hs), mkDeep_mem _, dif_eq_iff.2 ?_⟩
  ext
  · simp only [mkDeep, x_mul, x_cj, y_cj]
    field_simp
    rw [hw]; linear_combination -hn
  · simp only [mkDeep, y_mul, x_cj, y_cj]
    field_simp
    rw [hw]; linear_combination hn

/-- Surjectivity of the norm inside the deep group. -/
theorem deep_norm [CharZero F] (hk' : 3 * e2 F < k) :
    deep ha hk ⊓ (dif cj).ker ≤ (deep ha hk).map (trc cj) := by
  rintro g ⟨hg, hy⟩
  have hy : g.y = 0 := mem_ker_dif.1 hy
  have hg : Lat k (g.x - 1) g.y := hg
  obtain ⟨x, y, hne⟩ := g
  change y = 0 at hy
  change Lat k (x - 1) y at hg
  subst hy
  obtain ⟨z, rfl⟩ : ∃ z, x = 1 + z := ⟨x - 1, by ring⟩
  have hz : Sm k z := by simpa using hg.1
  let b := mkDeep ha hk (lat_half hz)
  have hb : b.n = 1 + z + z ^ 2 * (1 - a) / 4 := by
    simp only [b, mkDeep, n, nrm]; ring
  have hbu : vl b.n = 1 := vl_nrm_of_lat ha hk (mkDeep_mem (lat_half hz))
  have hb0 := b.n_ne
  have hd : Sm (k + e2 F) ((1 + z) / b.n - 1) := by
    rw [sm_div_sub_one hbu, hb, show 1 + z - (1 + z + z ^ 2 * (1 - a) / 4) =
      -(z ^ 2 * (1 - a) / 4) by ring]
    exact (sm_quarter ((sm_sq hz).mul' (sm_one_sub ha) (by omega))).neg
  obtain ⟨r, hr, hr1⟩ := exists_sqrt_deep (by omega) hd
  have hrl : Lat k (r - 1) 0 := Lat.of hr1 (Sm.zero _)
  refine ⟨b * mkDeep ha hk hrl, mul_mem (mkDeep_mem _) (mkDeep_mem _), ?_⟩
  rw [trc_eq]
  ext
  · simp only [x_sc, val_nh, n_mul]
    rw [show (mkDeep ha hk hrl).n = r ^ 2 by simp [mkDeep, n, nrm], hr]
    field_simp
  · rfl

end Deep

/-- The valuation of the norm. -/
def nu (a : F) : QG a →* Multiplicative ℤ := (ordHom F).comp nh

theorem mem_nu_ker {a : F} {g : QG a} : g ∈ (nu a).ker ↔ vl g.n = 1 := mem_ordHom_ker

theorem relIndex_deep {a : F} (hsq : ¬ IsSquare a) (ha : Sm 0 a) {k : ℕ}
    (hk : 2 * (e2 F : ℤ) < k) : (deep ha hk).relIndex (nu a).ker ≠ 0 := by
  have ha0 := ne_zero_of_not_isSquare hsq
  have hd := (sm_iff ha0).1 ha
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = 2 * e2 F + ord a := ⟨(2 * e2 F + ord a).toNat, by omega⟩
  have hbd : ∀ g ∈ (nu a).ker, Sm (-(c : ℤ)) g.x ∧ Sm (-(c : ℤ)) g.y := fun g hg => by
    obtain ⟨h1, h2⟩ := sm_of_sm_nrm hsq ha (sm_of_unit (mem_nu_ker.1 hg))
    exact ⟨h1.mono (by omega), h2.mono (by omega)⟩
  have hsh : ∀ {t : ℤ} {x : F}, Sm (t - c) x → Sm t (x * π F ^ (c : ℤ)) := fun h =>
    h.mul' (Sm.self _) (by omega)
  have hsh' : ∀ {t : ℤ} {x : F}, Sm t (x * π F ^ (c : ℤ)) → Sm (t - c) x := fun h =>
    sm_π_zpow_mul_iff.1 (by rwa [sub_add_cancel])
  refine (relIndex_le_card (fun g : QG a =>
    (res (k + 2 * c) (g.x * π F ^ (c : ℤ)), res (k + 2 * c) (g.y * π F ^ (c : ℤ))))
    fun g hg h hh heq => ?_).1
  rw [Prod.mk.injEq] at heq
  have h0 : ∀ {x : F}, Sm (-(c : ℤ)) x → Sm 0 (x * π F ^ (c : ℤ)) := fun h => hsh (by simpa using h)
  have key : ∀ {x y : F}, Sm (-(c : ℤ)) x → Sm (-(c : ℤ)) y →
      res (k + 2 * c) (x * π F ^ (c : ℤ)) = res (k + 2 * c) (y * π F ^ (c : ℤ)) →
      Sm (k + c) (y - x) := fun hx hy he => by
    have := (res_eq_iff (h0 hy) (h0 hx)).1 he.symm
    rw [← sub_mul] at this
    exact (hsh' this).mono (by push_cast; omega)
  have hx := key (hbd g hg).1 (hbd h hh).1 heq.1
  have hy := key (hbd g hg).2 (hbd h hh).2 heq.2
  have hgi : Sm (-(c : ℤ)) g⁻¹.x ∧ Sm (-(c : ℤ)) g⁻¹.y := hbd _ (inv_mem hg)
  rw [mem_deep]
  have ex : (g⁻¹ * h).x - 1 = g⁻¹.x * (h.x - g.x) + a * g⁻¹.y * (h.y - g.y) := by
    have := congrArg QG.x (inv_mul_cancel g)
    rw [x_mul, x_one] at this
    rw [x_mul]; linear_combination this
  have ey : (g⁻¹ * h).y = g⁻¹.x * (h.y - g.y) + g⁻¹.y * (h.x - g.x) := by
    have := congrArg QG.y (inv_mul_cancel g)
    rw [y_mul, y_one] at this
    rw [y_mul]; linear_combination this
  rw [ex, ey]
  exact Lat.of ((hgi.1.mul' hx (by omega)).add ((ha.mul hgi.2).mul' hy (by omega)))
    ((hgi.1.mul' hy (by omega)).add (hgi.2.mul' hx (by omega)))

theorem index_nrms_of_sm {a : F} (hsq : ¬ IsSquare a) (ha : Sm 0 a) : (nrms a).index = 2 := by
  have ha0 := ne_zero_of_not_isSquare hsq
  obtain ⟨k, hkk⟩ : ∃ k : ℕ, k = 3 * e2 F + 1 := ⟨_, rfl⟩
  have hk : 2 * (e2 F : ℤ) < k := by omega
  have hk' : 3 * (e2 F : ℤ) < k := by omega
  have := index_trc (cj (a := a)) cj_cj (nu a) (fun g => by simp [nu, ordHom]) (fun h => by
      have : nu a (sc (Units.mk0 (π F) π_ne_zero)) ∈ (nu a).range := ⟨_, rfl⟩
      rw [h, mem_bot] at this
      have := congrArg Multiplicative.toAdd this
      simp [nu, ordHom, ord_pow] at this)
    (M := deep ha hk) (fun g hg => mem_nu_ker.2 (vl_nrm_of_lat ha hk hg))
    (relIndex_deep hsq ha hk) (fun g hg => Lat.conj hg) (ker_trc_le ha0) (deep_h90 hk')
    (deep_norm hk')
  rw [← this, ker_dif, ← index_comap]
  congr 1
  ext c
  simp only [mem_comap, MonoidHom.mem_range, trc_eq, sc_inj.eq_iff, nrms]

theorem nrms_mul_sq {K : Type*} [Field K] (a : K) {t : K} (ht : t ≠ 0) :
    nrms (a * t ^ 2) = nrms a := by
  ext c
  rw [mem_nrms, mem_nrms]
  constructor
  · rintro ⟨x, y, h⟩; exact ⟨x, t * y, by rw [h]; ring⟩
  · rintro ⟨x, y, h⟩; exact ⟨x, y / t, by rw [h]; field_simp⟩

/-- **The local norm index.** -/
theorem index_nrms {a : F} (hsq : ¬ IsSquare a) : (nrms a).index = 2 := by
  obtain ⟨t, ht⟩ : ∃ t : F, t = π F ^ (ord a).natAbs := ⟨_, rfl⟩
  have ht0 : t ≠ 0 := ht ▸ pow_ne_zero _ π_ne_zero
  have ha0 := ne_zero_of_not_isSquare hsq
  rw [← nrms_mul_sq a ht0]
  refine index_nrms_of_sm (fun ⟨s, hs⟩ => hsq ⟨s / t, ?_⟩) ?_
  · rw [div_mul_div_comm, ← hs]; field_simp
  · rw [sm_iff (mul_ne_zero ha0 (pow_ne_zero _ ht0)), ord_mul ha0 (pow_ne_zero _ ht0), ord_pow,
      ht, ord_pow, ord_π]
    push_cast; have := neg_abs_le (ord a); have := abs_nonneg (ord a); omega

theorem indexTwo_lfield : IndexTwo F where
  exists_not c hc := by
    obtain ⟨d, -, hd, -⟩ := relIndex_eq_two_iff_exists_notMem_and.1
      ((relIndex_top_right _).trans (index_nrms hc))
    exact ⟨d, d.ne_zero, mt mem_nrms.2 hd⟩
  mul_of_not c d e hc hd he h1 h2 := by
    have hsq : ¬ IsSquare c := fun h => h1 (isNorm_of_isSquare hc h d)
    have := (mul_mem_iff_of_index_two (index_nrms hsq) (a := Units.mk0 d hd)
      (b := Units.mk0 e he)).2 (iff_of_false (mt mem_nrms.1 h1) (mt mem_nrms.1 h2))
    exact mem_nrms.1 this

end GapTheory.QF.Embed

end
