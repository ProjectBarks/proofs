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

public import FunctionFieldKernel.ClassField.Ray

/-! The places in the kernel of a surjective homomorphism from a ray class group onto a finite group Q have upper density at most 1/|Q|. -/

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

variable {F K : Type} [Field F] [Field K] [Algebra F K] {S : Finset (Pl F K)} {e : ℕ}

open Classical in
/-- Drop the places of `S`. -/
def drop (S : Finset (Pl F K)) : Dv F K →+ away S where
  toFun D := ⟨D.filter (· ∉ S), fun v hv => by simp [hv]⟩
  map_zero' := Subtype.ext (Finsupp.filter_zero _)
  map_add' D E := Subtype.ext Finsupp.filter_add

theorem drop_apply [DecidableEq (Pl F K)] (D : Dv F K) (v : Pl F K) :
    (drop S D : Dv F K) v = if v ∈ S then 0 else D v := by
  simp [drop, Finsupp.filter_apply]

theorem drop_of_notMem {D : Dv F K} {v : Pl F K} (hv : v ∉ S) : (drop S D : Dv F K) v = D v := by
  classical rw [drop_apply, if_neg hv]

theorem drop_of_mem {D : Dv F K} (hD : D ∈ away S) : (drop S D : Dv F K) = D :=
  Finsupp.ext fun v => by
    by_cases hv : v ∈ S
    · rw [(drop S D).2 v hv, hD v hv]
    · exact drop_of_notMem hv

theorem drop_coe (D : away S) : drop S D = D := Subtype.ext (drop_of_mem D.2)

theorem drop_eq_iff {D E : Dv F K} : drop S D = drop S E ↔ ∀ v ∉ S, D v = E v := by
  constructor
  · intro h v hv; rw [← drop_of_notMem (D := D) hv, h, drop_of_notMem hv]
  · intro h; refine Subtype.ext (Finsupp.ext fun v => ?_)
    by_cases hv : v ∈ S
    · rw [(drop S D).2 v hv, (drop S E).2 v hv]
    · rw [drop_of_notMem hv, drop_of_notMem hv, h v hv]

theorem toDiv_mem_away {D : Pl F K →₀ ℕ} : (toDiv D : Dv F K) ∈ away S ↔ ∀ v ∈ D.support, v ∉ S := by
  constructor
  · intro h v hv hS
    have := h v hS
    simp only [toDiv_apply, Nat.cast_eq_zero] at this
    exact Finsupp.mem_support_iff.1 hv this
  · intro h v hv
    by_contra h0
    exact h v (Finsupp.mem_support_iff.2 (by simpa using h0)) hv

variable [FF F K]

/-- Ray equivalence. -/
def RayEq (S : Finset (Pl F K)) (e : ℕ) (D E : Dv F K) : Prop := ∃ x ∈ cong S e, pdiv F x + D = E

theorem RayEq.refl (D : Dv F K) : RayEq S e D D := ⟨1, one_mem _, by rw [pdiv_one, zero_add]⟩

theorem RayEq.symm {D E : Dv F K} : RayEq S e D E → RayEq S e E D
  | ⟨x, hx, h⟩ => ⟨x⁻¹, inv_mem hx, by rw [pdiv_inv, ← h]; abel⟩

theorem RayEq.trans {D E G : Dv F K} : RayEq S e D E → RayEq S e E G → RayEq S e D G
  | ⟨x, hx, h⟩, ⟨y, hy, h'⟩ => ⟨y * x, mul_mem hy hx, by rw [pdiv_mul, ← h', ← h]; abel⟩

theorem RayEq.deg {D E : Dv F K} : RayEq S e D E → Divisor.degree D = Divisor.degree E
  | ⟨x, _, h⟩ => by rw [← h, map_add, deg_pdiv, zero_add]

theorem RayEq.mem {D E : Dv F K} (h : RayEq S e D E) (hD : D ∈ away S) : E ∈ away S := by
  obtain ⟨x, hx, rfl⟩ := h
  exact add_mem (pdiv_mem_away.2 (cong_le_unitsAt hx)) hD

variable [Finite F]

theorem mem_layerIn {m : ℕ} {D : Pl F K →₀ ℕ} : D ∈ (zsys F K).layerIn {v | v ∉ S} m ↔
    Divisor.degree (toDiv D : Dv F K) = m ∧ (toDiv D : Dv F K) ∈ away S := by
  rw [ZSys.layerIn, deg_toDiv, toDiv_mem_away, Nat.cast_inj]
  simp only [Finset.mem_filter, ZSys.mem_layer]
  rfl

/-- The effective divisors in the ray class of `D`. -/
def rlin (S : Finset (Pl F K)) (e : ℕ) (D : Dv F K) : Finset (Pl F K →₀ ℕ) :=
  open Classical in ((zsys F K).layerIn {v | v ∉ S} (Divisor.degree D).toNat).filter
    fun E => RayEq S e D (toDiv E)

theorem mem_rlin {D : Dv F K} (hD : D ∈ away S) (hd : 0 ≤ Divisor.degree D) {E : Pl F K →₀ ℕ} :
    E ∈ rlin S e D ↔ RayEq S e D (toDiv E) := by
  classical
  rw [rlin, Finset.mem_filter, and_iff_right_iff_imp, mem_layerIn]
  exact fun h => ⟨by rw [← h.deg, Int.toNat_of_nonneg hd], h.mem hD⟩

theorem card_rlin (hS : S.Nonempty) {D : Dv F K} (hD : D ∈ away S) {x : Kˣ} (hx : x ∈ cong S e)
    (h0 : 0 ≤ pdiv F x + D) :
    (rlin S e D).card = Nat.card (riemannRochSpace (pdiv F x + D - modulus S e)) := by
  have hr : RayEq S e D (pdiv F x + D) := ⟨x, hx, rfl⟩
  have hd : 0 ≤ Divisor.degree D := hr.deg ▸ Divisor.degree_nonneg h0
  rw [← card_rayClass hS (hr.mem hD) h0, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr ⟨fun E => ⟨toDiv E, toDiv_nonneg _, hr.symm.trans ((mem_rlin hD hd).1 E.2)⟩,
    fun E => ⟨ofDiv E.1, (mem_rlin hD hd).2 (by rw [toDiv_ofDiv E.2.1]; exact hr.trans E.2.2)⟩,
    fun E => Subtype.ext (ofDiv_toDiv _), fun E => Subtype.ext (toDiv_ofDiv E.2.1)⟩

/-- Disjoint representatives of the ray classes of degree zero. -/
def raySetoid (S : Finset (Pl F K)) (e : ℕ) : Setoid (Dv F K) :=
  ⟨RayEq S e, RayEq.refl, RayEq.symm, RayEq.trans⟩

def canon (S : Finset (Pl F K)) (e : ℕ) (D : Dv F K) : Dv F K :=
  Quotient.out (Quotient.mk (raySetoid S e) D)

theorem canon_rayEq (D : Dv F K) : RayEq S e (canon S e D) D :=
  Quotient.exact (s := raySetoid S e) (Quotient.out_eq _)

theorem exists_rayReps' (S : Finset (Pl F K)) (e : ℕ) : ∃ R : Finset (Dv F K),
    (∀ r ∈ R, r ∈ away S ∧ Divisor.degree r = 0) ∧
    (∀ D ∈ away S, Divisor.degree D = 0 → ∃ r ∈ R, RayEq S e r D) ∧
    ∀ r ∈ R, ∀ r' ∈ R, RayEq S e r r' → r = r' := by
  classical
  obtain ⟨R, hR, hrep⟩ := exists_rayReps S e
  let g := canon S e
  have hg : ∀ r, RayEq S e (g r) r := canon_rayEq
  refine ⟨R.image g, fun t ht => ?_, fun D hD h0 => ?_, fun t ht t' ht' h => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨(hg r).symm.mem (hR r hr).1, (hg r).deg.trans (hR r hr).2⟩
  · obtain ⟨r, hr, x, hx, h⟩ := hrep D hD h0
    exact ⟨g r, Finset.mem_image_of_mem _ hr, (hg r).trans ⟨x, hx, by rw [h, sub_add_cancel]⟩⟩
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨r', -, rfl⟩ := Finset.mem_image.1 ht'
    exact congrArg Quotient.out (Quotient.sound (s := raySetoid S e) ((hg r).symm.trans (h.trans (hg r'))))

variable {Q : Type} [CommGroup Q]

/-- Extension of a homomorphism on divisors outside `S`. -/
def ext (φ : away S →+ Additive Q) (D : Dv F K) : Q := Additive.toMul (φ (drop S D))

theorem ext_coe (φ : away S →+ Additive Q) (D : away S) : ext φ D = Additive.toMul (φ D) := by
  rw [ext, drop_coe]

theorem ext_add (φ : away S →+ Additive Q) (D E : Dv F K) : ext φ (D + E) = ext φ D * ext φ E := by
  simp [ext]

theorem ext_sub (φ : away S →+ Additive Q) (D E : Dv F K) : ext φ (D - E) = ext φ D / ext φ E := by
  simp [ext]

theorem ext_zero (φ : away S →+ Additive Q) : ext φ 0 = 1 := by simp [ext]

theorem ext_nsmul (φ : away S →+ Additive Q) (D : Dv F K) (n : ℕ) : ext φ (n • D) = ext φ D ^ n := by
  simp [ext]

theorem ext_zsmul (φ : away S →+ Additive Q) (D : Dv F K) (n : ℤ) : ext φ (n • D) = ext φ D ^ n := by
  simp [ext]

theorem dcls_ext (φ : away S →+ Additive Q) (D : Pl F K →₀ ℕ) :
    ZSys.dcls (fun v => ext φ (Finsupp.single v 1)) D = ext φ (toDiv D) := by
  induction D using Finsupp.induction with
  | zero => rw [toDiv_zero, ext_zero]; simp [ZSys.dcls]
  | single_add i n D _ _ ih =>
    rw [toDiv_add, ext_add, ← ih, ZSys.dcls, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
      Finsupp.prod_single_index (by simp), toDiv_single, ← ext_nsmul, Finsupp.smul_single]
    simp [ZSys.dcls]

/-- **Second inequality, analytic form.** -/
theorem ray_density [Finite Q] (hS : S.Nonempty) (φ : away S →+ Additive Q)
    (hφ : Function.Surjective φ) (hk : ∀ x ∈ cong S e, φ (drop S (pdiv F x)) = 0) :
    ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), Nat.card Q *
      (zsys F K).zs {v | v ∉ S ∧ ext φ (Finsupp.single v 1) = 1} s ≤ lam s + M := by
  classical
  have hray : ∀ {D E}, RayEq S e D E → ext φ D = ext φ E := by
    rintro D _ ⟨x, hx, rfl⟩
    rw [ext_add, show ext φ (pdiv F x) = 1 by rw [ext, hk x hx]; rfl, one_mul]
  obtain ⟨M₀, hM₀⟩ := abs_zall_sub_lam F K
  obtain ⟨G, hG, δ, hδ, hGδ, hdvd⟩ := exists_degGen S
  obtain ⟨R, hR, hrep, huniq⟩ := exists_rayReps' S e
  obtain ⟨c₁, hc₁⟩ := exists_eff_in_rayClass hS e
  obtain ⟨c₂, c', hc₂⟩ := exists_dim_eq (F := F) (K := K)
  let H₀ : Subgroup Q :=
    { carrier := {g | ∃ D ∈ away S, Divisor.degree D = 0 ∧ ext φ D = g}
      mul_mem' := by
        rintro _ _ ⟨D, hD, h0, rfl⟩ ⟨E, hE, h1, rfl⟩
        exact ⟨D + E, add_mem hD hE, by simp [h0, h1], ext_add _ _ _⟩
      one_mem' := ⟨0, zero_mem _, map_zero _, ext_zero _⟩
      inv_mem' := by
        rintro _ ⟨D, hD, h0, rfl⟩
        exact ⟨0 - D, sub_mem (zero_mem _) hD, by simp [h0], by rw [ext_sub, ext_zero, one_div]⟩ }
  have hgen : ∀ χ : Q →* ℂˣ, (∀ h ∈ H₀, χ h = 1) → χ (ext φ G) = 1 → χ = 1 := by
    intro χ h0 hγ
    ext g
    obtain ⟨D, hD⟩ := hφ (Additive.ofMul g)
    obtain ⟨k, hk'⟩ := hdvd D D.2
    have := h0 _ ⟨D - k • G, sub_mem D.2 (zsmul_mem hG k), by rw [map_sub, map_zsmul, hGδ, hk']; simp [mul_comm], rfl⟩
    rw [ext_sub, ext_zsmul, ext_coe, hD, map_div, map_zpow, hγ, one_zpow, div_one] at this
    simpa using this
  -- fibres of `ext` on `R` have equal size
  let fib : Q → Finset (Dv F K) := fun g => R.filter fun r => ext φ r = g
  have hfib : ∀ g ∈ H₀, (fib g).card ≤ (fib 1).card ∧ (fib 1).card ≤ (fib g).card := by
    rintro _ ⟨D, hD, h0, rfl⟩
    choose! ρ hρ hρ' using hrep
    have key : ∀ E ∈ away S, Divisor.degree E = 0 → ∀ g, (fib g).card ≤ (fib (g * ext φ E)).card := by
      intro E hE h1 g
      have hm : ∀ r ∈ R, r + E ∈ away S ∧ Divisor.degree (r + E) = 0 := fun r hr =>
        ⟨add_mem (hR r hr).1 hE, by simp [(hR r hr).2, h1]⟩
      refine Finset.card_le_card_of_injOn (fun r => ρ (r + E)) (fun r hr => ?_) fun r hr r' hr' h => ?_
      · obtain ⟨hr, hrg⟩ := Finset.mem_filter.1 ‹_›
        exact Finset.mem_filter.2 ⟨hρ _ (hm r hr).1 (hm r hr).2,
          (hray (hρ' _ (hm r hr).1 (hm r hr).2)).trans (by rw [ext_add, hrg])⟩
      · have hr := (Finset.mem_filter.1 hr).1
        have hr' := (Finset.mem_filter.1 hr').1
        have a := hρ' _ (hm r hr).1 (hm r hr).2
        simp only at h
        rw [h] at a
        obtain ⟨x, hx, h⟩ := a.symm.trans (hρ' _ (hm r' hr').1 (hm r' hr').2)
        exact huniq r hr r' hr' ⟨x, hx, add_right_cancel (b := E) (by rw [add_assoc, h])⟩
    refine ⟨?_, by simpa using key D hD h0 1⟩
    have := key (0 - D) (sub_mem (zero_mem _) hD) (by simp [h0]) (ext φ D)
    rwa [ext_sub, ext_zero, one_div, mul_inv_cancel] at this
  set Md := Divisor.degree (modulus S e) with hMd
  let m₀ : ℕ := (max (max c₁ 0) (c₂ + Md)).toNat
  have hm₀ : ∀ m : ℕ, m₀ ≤ m → c₁ ≤ m ∧ c₂ + Md ≤ m := fun m hm => by simp only [m₀] at hm; omega
  let N : ℕ → ℝ := fun m => if δ ∣ m then (fib 1).card * (Nat.card F : ℝ) ^ ((m - Md - c').toNat) else 0
  have hN : ∀ m, m₀ ≤ m → |N (m + δ) - ((zsys F K).q : ℝ) ^ δ * N m| ≤ 0 := by
    intro m hm
    obtain ⟨_, h2⟩ := hm₀ m hm
    simp only [N, Nat.dvd_add_self_right]
    split_ifs with h
    · obtain ⟨D, hD, h0⟩ : ∃ D ∈ away S, Divisor.degree D = m := ⟨(m / δ) • G, nsmul_mem hG _, by
        rw [map_nsmul, hGδ, nsmul_eq_mul]; exact_mod_cast Nat.div_mul_cancel h⟩
      have h3 := hc₂ (D - modulus S e) (by rw [map_sub, h0]; omega)
      rw [map_sub, h0] at h3
      rw [show ((m + δ : ℕ) - Md - c' : ℤ).toNat = δ + ((m : ℤ) - Md - c').toNat by omega, pow_add]
      change |_ - (Nat.card F : ℝ) ^ δ * _| ≤ 0
      rw [abs_nonpos_iff]; ring
    · simp
  have := Fintype.ofFinite H₀
  have := Fintype.ofFinite Q
  refine (zsys F K).exists_card_mul_zs_le hM₀ {v | v ∉ S} _ H₀ (ext φ G) hgen hδ N le_rfl hN
    fun m hm χ => ?_
  simp only [dcls_ext]
  obtain ⟨h1, h2⟩ := hm₀ m hm
  by_cases h : δ ∣ m
  swap
  · rw [Finset.sum_eq_zero fun D hD => absurd (by
      have := hdvd _ (mem_layerIn.1 hD).2
      rw [(mem_layerIn.1 hD).1] at this; exact_mod_cast this) h]
    simp [N, h]
  set B : Dv F K := (m / δ) • G with hB
  have hBa : B ∈ away S := nsmul_mem hG _
  have hBd : Divisor.degree B = m := by
    rw [hB, map_nsmul, hGδ, nsmul_eq_mul]; exact_mod_cast Nat.div_mul_cancel h
  have hra : ∀ r ∈ R, B + r ∈ away S := fun r hr => add_mem hBa (hR r hr).1
  have hrd : ∀ r ∈ R, Divisor.degree (B + r) = m := fun r hr => by rw [map_add, hBd, (hR r hr).2, add_zero]
  have hmem : ∀ r ∈ R, ∀ E, E ∈ rlin S e (B + r) ↔ RayEq S e (B + r) (toDiv E) := fun r hr E =>
    mem_rlin (hra r hr) (by rw [hrd r hr]; omega)
  have hU : (zsys F K).layerIn {v | v ∉ S} m = R.biUnion fun r => rlin S e (B + r) := by
    ext E
    rw [Finset.mem_biUnion, mem_layerIn]
    constructor
    · rintro ⟨hd, ha⟩
      obtain ⟨r, hr, x, hx, h⟩ := hrep (toDiv E - B) (sub_mem ha hBa) (by rw [map_sub, hd, hBd, sub_self])
      exact ⟨r, hr, (hmem r hr E).2 ⟨x, hx, by rw [add_left_comm, h]; abel⟩⟩
    · rintro ⟨r, hr, h⟩
      have := (hmem r hr E).1 h
      exact ⟨this.deg.symm.trans (hrd r hr), this.mem (hra r hr)⟩
  set n : ℕ := Nat.card F ^ ((m - Md - c').toNat) with hn
  have hcard : ∀ r ∈ R, (rlin S e (B + r)).card = n := fun r hr => by
    obtain ⟨x, hx, h0⟩ := hc₁ _ (hra r hr) (by rw [hrd r hr]; exact h1)
    rw [card_rlin hS (hra r hr) hx h0, card_rr, hn]
    have hd : Divisor.degree (pdiv F x + (B + r) - modulus S e) = m - Md := by
      rw [map_sub, map_add, deg_pdiv, zero_add, hrd r hr]
    have := hc₂ (pdiv F x + (B + r) - modulus S e) (by omega)
    congr 1; omega
  rw [hU, Finset.sum_biUnion fun r hr r' hr' hne => Finset.disjoint_left.2 fun E a b => hne
    (huniq r hr r' hr' (by
      obtain ⟨x, hx, h⟩ := ((hmem r hr E).1 a).trans ((hmem r' hr' E).1 b).symm
      exact ⟨x, hx, add_left_cancel (a := B) (by rw [add_left_comm, h])⟩))]
  rw [Finset.sum_congr rfl (g := fun r => (n : ℂ) * χ (ext φ G ^ (m / δ) * ext φ r)) fun r hr => by
    rw [Finset.sum_congr rfl fun E hE => by rw [← hray ((hmem r hr E).1 hE)], Finset.sum_const,
      hcard r hr, ext_add, hB, ext_nsmul, nsmul_eq_mul]]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter (· ∈ H₀)) (g := ext φ)
    fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ _, r, (hR r hr).1, (hR r hr).2, rfl⟩,
    Finset.mul_sum, Finset.sum_subtype (p := (· ∈ H₀)) _ (by simp)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2], Finset.sum_const,
    nsmul_eq_mul, show (R.filter fun r => ext φ r = g).card = (fib 1).card from
      le_antisymm (hfib g g.2).1 (hfib g g.2).2]
  simp only [N, if_pos h, hn]
  push_cast; ring

end

end ClassField
