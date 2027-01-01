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

public import TernaryKernel.Layers.Model

/-!
# Lemma 12 inside a subgroup of `Ξ`

The ratios of diagonal elements of `SL₃` form the subgroup of pairs whose product is a cube.
We produce a quadruple family inside any subgroup containing these ratios and stable under
`swap e`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open Finset

/-- The ratios `(d₀/d₁, d₀/d₂)`. -/
def ratio {G : Type*} [CommGroup G] (d : Fin 3 → G) : G × G := (d 0 / d 1, d 0 / d 2)

/-- The pairs `(d₀/d₁, d₀/d₂)` are those whose product is a cube. -/
theorem exists_ratio_iff {G : Type*} [CommGroup G] (a : G × G) :
    (∃ d : Fin 3 → G, d 0 * d 1 * d 2 = 1 ∧ ratio d = a) ↔ ∃ c, a.1 * a.2 = c ^ 3 := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d 0, ?_⟩
    simp only [ratio]
    rw [div_mul_div_comm, div_eq_iff_eq_mul, ← mul_one (d 0 * d 0), ← hd]; simp [pow_succ]; group
  · rintro ⟨c, hc⟩
    refine ⟨![c, c / a.1, c / a.2], ?_, by simp [ratio]⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show c * (c / a.1) * (c / a.2) = c ^ 3 / (a.1 * a.2) by
      simp only [div_eq_mul_inv, pow_succ, pow_zero, one_mul, mul_inv]; ac_rfl, hc, div_self']

section Sub

variable {G : Type*} [CommGroup G] {H : Subgroup G}

theorem cyc_coe_iff [Finite G] {a x y : H} :
    cyc (a : G) x = cyc (a : G) y ↔ cyc a x = cyc a y := by
  simp only [cyc, QuotientGroup.eq]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h
    exact ⟨j, Subtype.ext (by simpa using hj)⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by simpa using congrArg Subtype.val hj⟩

theorem coe_quad (b : H) (σ : H → H) (τ : G → G) (hσ : ∀ x : H, (σ x : G) = τ x) (x : H)
    (p : Bool × Bool) : ((quad b σ x p : H) : G) = quad (b : G) τ x p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> simp only [quad_ff, quad_ft, quad_tf, quad_tt, hσ, Subgroup.coe_mul]

end Sub

theorem corr_three : ∀ e a b : (ZMod 3)ˣ, e * (a ^ 3 * b⁻¹) ≠ b ∨
    e * ((-1 * a) ^ 3 * (1 * b)⁻¹) ≠ 1 * b := by decide

variable {v n : ℕ} [hv : Fact v.Prime]

/-- A correction: for all `u`, `c`, one of the points `(u, c³ u⁻¹)`, `(g u, (h c)³ (g u)⁻¹)`
has its cycle moved by `swap e`. -/
theorem exists_corr (hv2 : v ≠ 2) (hn : 1 ≤ n) (e : (ZMod (v ^ n))ˣ) :
    ∃ g h : (ZMod (v ^ n))ˣ, ∀ u c : (ZMod (v ^ n))ˣ,
      red1 hn (e * (c ^ 3 * u⁻¹)) ≠ red1 hn u ∨
        red1 hn (e * ((h * c) ^ 3 * (g * u)⁻¹)) ≠ red1 hn (g * u) := by
  have h3 : 3 ≤ v := by have := hv.out.two_le; omega
  by_cases hv3 : v = 3
  · subst hv3
    refine ⟨1, -1, fun u c => ?_⟩
    have hm : red1 hn (-1) = -1 := Units.ext (map_neg (ZMod.castHom
      (dvd_pow_self 3 (Nat.one_le_iff_ne_zero.1 hn)) (ZMod 3)) 1 |>.trans (by rw [map_one]; rfl))
    simp only [map_mul, hm, map_pow, map_inv, map_one]
    exact corr_three _ _ _
  · have h5 : 5 ≤ v := by
      by_contra h
      have : v = 4 := by omega
      subst this; exact absurd hv.out (by decide)
    obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := (ZMod v)ˣ)
    have hr2 : r ^ 2 ≠ 1 := fun h => by
      have h1 : orderOf r = Nat.card (ZMod v)ˣ := orderOf_eq_card_of_forall_mem_zpowers hr
      rw [Nat.card_eq_fintype_card, ZMod.card_units] at h1
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h)
      omega
    obtain ⟨g, rfl⟩ := red1_surjective hn r
    refine ⟨g, 1, fun u c => ?_⟩
    rw [one_mul]
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    simp only [map_mul, map_inv] at h1 h2
    rw [← mul_assoc, ← div_eq_mul_inv, div_eq_iff_eq_mul] at h1 h2
    rw [h1] at h2
    apply hr2
    have : red1 hn u * red1 hn u = red1 hn g ^ 2 * (red1 hn u * red1 hn u) := by
      conv_lhs => rw [h2]
      rw [sq, mul_mul_mul_comm]
    exact (mul_eq_right.1 this.symm)

/-- **Lemma 12** inside a subgroup `H` of `Ξ` containing the ratios of diagonal elements. -/
theorem exists_quadFamily_sub {k : ℕ} (hv2 : v ≠ 2) (hk : 1 ≤ k) (hkn : k < n)
    {lam sig e : (ZMod (v ^ n))ˣ} (hl : Exact v k ((lam : ZMod (v ^ n)) - 1))
    (hs1 : Dvd' v 1 ((sig : ZMod (v ^ n)) - 1)) (hs : sig ≠ 1)
    (H : Subgroup (Xi v n)) (hH : ∀ x : Xi v n, (∃ c, x.1 * x.2 = c ^ 3) → x ∈ H)
    (a b : H) (ha : (a : Xi v n) = torusT lam) (hb : (b : Xi v n) = torusS sig)
    (σ : H → H) (hσ : ∀ x : H, (σ x : Xi v n) = swap e x) :
    ∃ S : Finset H, IsQuadFamily a b σ S ∧ v ^ n ≤ 128 * S.card := by
  classical
  have hn : 1 ≤ n := by omega
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  have : Fintype H := Fintype.ofFinite _
  have h3 : 3 ≤ v := by have := hv.out.two_le; omega
  have hl1 : red1 hn lam = 1 := (red1_eq_one_iff hn lam).2 (hl.1.mono hk)
  let good : Xi v n → Prop := fun x => red1 hn (e * x.2) ≠ red1 hn x.1
  let P : Finset H := univ.filter fun x => good x
  obtain ⟨S, -, hS, hcard⟩ := exists_quadFamily a b σ (fun x y h => by
      rw [← cyc_coe_iff, hσ, hσ, ha] at h
      rw [← cyc_coe_iff, ha]
      simpa [swap_swap] using cyc_swap_congr (e := e) h) P fun x hx p q h => by
    replace h := cyc_coe_iff.2 h
    rw [coe_quad b σ _ hσ, coe_quad b σ _ hσ, ha, hb] at h
    exact quad_injective_xi hv2 hn hl1 hs1 hs (mem_filter.1 hx).2 h
  refine ⟨S, hS, ?_⟩
  -- counting `P`
  let U := (ZMod (v ^ n))ˣ
  obtain ⟨g, h, hg⟩ := exists_corr hv2 hn e
  let pt : U × U → Xi v n := fun p => (p.1, p.2 ^ 3 * p.1⁻¹)
  let sh : U × U → U × U := fun p => (g * p.1, h * p.2)
  let f' : U × U → U × U := fun p => if good (pt p) then p else sh p
  let f : U × U → Xi v n := fun p => pt (f' p)
  have hpt : ∀ p, (pt p).1 * (pt p).2 = p.2 ^ 3 := fun p =>
    (mul_comm _ _).trans (inv_mul_cancel_right _ _)
  have hf : ∀ p : U × U, (f' p = p ∨ f' p = sh p) ∧ good (f p) := fun p => by
    by_cases h : good (pt p)
    · simp only [f, f', ite_eq_left h]; exact ⟨Or.inl trivial, h⟩
    · simp only [f, f', ite_eq_right h]; exact ⟨Or.inr trivial, (hg p.1 p.2).resolve_left h⟩
  have := ZMod.isCyclic_units_of_prime_pow v hv.out hv2 n
  have hcube : ∀ d : U, (univ.filter fun c : U => c ^ 3 = d).card ≤ 3 := fun d => by
    by_cases hd : ∃ c₀ : U, c₀ ^ 3 = d
    · obtain ⟨c₀, rfl⟩ := hd
      refine (card_le_card_of_injOn (fun c => c * c₀⁻¹)
        (t := univ.filter fun c : U => c ^ 3 = 1) (fun c hc => ?_)
        (fun c _ c' _ h => mul_right_cancel h)).trans (IsCyclic.card_pow_eq_one_le (by norm_num))
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      rw [mul_pow, inv_pow, hc, mul_inv_cancel]
    · rw [filter_eq_empty_iff.2 fun c _ h => hd ⟨c, h⟩]; simp
  have himg : (univ : Finset (U × U)).card ≤ 6 * (univ.image f).card := by
    refine card_le_mul_card_image _ _ fun x _ => ?_
    let C := (univ.filter fun c : U => c ^ 3 = x.1 * x.2).image fun c => (x.1, c)
    have hC : ∀ p, pt p = x → p ∈ C := by
      rintro p rfl
      exact mem_image.2 ⟨p.2, mem_filter.2 ⟨mem_univ _, (hpt p).symm⟩, rfl⟩
    have hCc : C.card ≤ 3 := card_image_le.trans (hcube _)
    refine (card_le_card (t := C ∪ C.image fun q => (g⁻¹ * q.1, h⁻¹ * q.2)) fun p hp => ?_).trans
      ((card_union_le _ _).trans ?_)
    · obtain rfl := (mem_filter.1 hp).2
      rcases (hf p).1 with e | e
      · exact mem_union_left _ (hC p (congrArg pt e.symm))
      · exact mem_union_right _ (mem_image.2 ⟨sh p, hC _ (congrArg pt e.symm), by simp [sh]⟩)
    · have := card_image_le (s := C) (f := fun q => (g⁻¹ * q.1, h⁻¹ * q.2))
      omega
  have hP : (univ.image f).card ≤ P.card := by
    rw [← card_image_of_injective P Subtype.val_injective]
    refine card_le_card fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := mem_image.1 hx
    exact mem_image.2 ⟨⟨f p, hH _ ⟨_, hpt _⟩⟩, mem_filter.2 ⟨mem_univ _, (hf p).2⟩, rfl⟩
  have hord : orderOf a = v ^ (n - k) := by
    rw [← Subgroup.orderOf_coe, ha, (orderOf_lam hv2 hk hkn hl).2]
  rw [hord] at hcard
  have hU : (univ : Finset (U × U)).card = (v ^ (n - 1) * (v - 1)) * (v ^ (n - 1) * (v - 1)) := by
    rw [card_univ, Fintype.card_prod, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hv.out hn]
  rw [hU] at himg
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at himg
  have hr : v ^ (m + 1 - k) ≤ v ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 3 * v ≤ 4 * ((v - 1) * (v - 1)) := by
    obtain ⟨w, hw⟩ : ∃ w, v = w + 3 := ⟨v - 3, by omega⟩
    rw [hw, show w + 3 - 1 = w + 2 from rfl]; nlinarith
  have hpos : 0 < v ^ m := pow_pos hv.out.pos _
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 3 * v ^ m by positivity)
  calc v ^ (m + 1) * (3 * v ^ m) = 3 * v * (v ^ m * v ^ m) := by ring
    _ ≤ 4 * ((v - 1) * (v - 1)) * (v ^ m * v ^ m) := Nat.mul_le_mul_right _ h5
    _ = 4 * (v ^ m * (v - 1) * (v ^ m * (v - 1))) := by ring
    _ ≤ 4 * (6 * (16 * v ^ (m + 1 - k) * S.card)) :=
      Nat.mul_le_mul_left _ (himg.trans (Nat.mul_le_mul_left _ (hP.trans hcard)))
    _ ≤ 4 * (6 * (16 * v ^ m * S.card)) := by gcongr
    _ = 128 * S.card * (3 * v ^ m) := by ring

end LayerLib
