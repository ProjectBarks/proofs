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

public import ThinPart.LevelTheory.AdLat
public import ThinPart.LevelTheory.Approx

@[expose] public section

set_option linter.all false

/-!
# Automorphisms close to the identity are exponentials of inner derivations
-/

namespace LevelTheory.Ad

open Finset Matrix ThinPart Place EC EC.Filt

set_option linter.unusedSectionVars false

noncomputable section

variable {F : Type} [Field F] [CharZero F] {n : ℕ} {P : Place F} {c : Bracket n F}

/-! ### The exponential of an inner derivation intertwines -/

section Intertwine
variable (hc : IsSemisimple c)
include hc

theorem rad_ad (x u : Vec n F) (j : ℕ) :
    rad (-ad c x) j (ad c u) = ad c ((ad c x ^ j) *ᵥ u) := by
  induction j with
  | zero => simp [rad]
  | succ j ih =>
    rw [rad, ih, pow_succ', ← mulVec_mulVec, ad_mulVec, ad_br hc, mul_neg, neg_mul]; abel

theorem radp_ad (x u : Vec n F) (j : ℕ) :
    radp (-ad c x) j (ad c u) = ad c (dpow (ad c x) j *ᵥ u) := by
  rw [radp, rad_ad hc, dpow, rat_smul_eq (F := F), rat_smul_eq (F := F), smul_mulVec,
    ← adL_apply c (_ • _), map_smul, adL_apply]

theorem ad_texp_mul {V : Filt (Mat n F)} (K : ℕ) {x u : Vec n F} (hx : ad c x ∈ V.F 2)
    (hu : ad c u ∈ V.F 0) :
    texp K (-ad c x) * ad c (texp K (ad c x) *ᵥ u) - ad c u * texp K (-ad c x) ∈ V.F K := by
  have := mul_texp_approx K (neg_mem hx) hu
  simp only [radp_ad hc] at this
  rwa [show texp K (ad c x) = ∑ i ∈ range (K + 1), dpow (ad c x) i from rfl, sum_mulVec, ← adL_apply c (∑ i ∈ _, _), map_sum]

end Intertwine

theorem defect_eq (h : Mat n F) (u : Vec n F) :
    defect c (h - 1) u = (h * ad c u - ad c (h *ᵥ u) * h) + ad c ((h - 1) *ᵥ u) * (h - 1) := by
  rw [defect, sub_mulVec, one_mulVec, ← adL_apply c (h *ᵥ u - u), map_sub, adL_apply, adL_apply]
  noncomm_ring

/-- A rescaling `V` of the filtration of `M_n(F)`: `V.F t = π ^ idx t M_n(O)`, and losing `b`
levels of the latter costs at most `ℓ` levels of `V`. -/
structure Gauge (T : AdLat P c) (V : Filt (Mat n F)) where
  idx : ℤ → ℤ
  eq : ∀ t, V.F t = P.mlat n (idx t)
  idx_zero : idx 0 = 0
  ℓ : ℕ
  shift : ∀ t, idx (t - ℓ) ≤ idx t - T.b

namespace Gauge

variable {T : AdLat P c} {V : Filt (Mat n F)} (G : Gauge T V) {t : ℤ} {M N : Mat n F}
include G

theorem mem : M ∈ V.F t ↔ P.Dm (G.idx t) M := by rw [G.eq]; rfl

theorem mem0 : M ∈ V.F 0 ↔ P.Dm 0 M := by rw [G.mem, G.idx_zero]

theorem down (h' : P.Dm (G.idx t - T.b) N) : N ∈ V.F (t - G.ℓ) :=
  G.mem.2 (h'.mono (G.shift t))

theorem ad_app (h : M ∈ V.F t) {u : Vec n F} (hu : P.Dv 0 u) : ad c (M *ᵥ u) ∈ V.F t :=
  G.mem.2 (T.ad_mem (((G.mem.1 h).app hu).mono (by omega)))

/-- The discrepancy of an automorphism is an approximate derivation. -/
theorem defect_disc {K : ℕ} (hK : 2 ≤ K) {g : Mat n F} (hg : PreservesBracket c g)
    (hg0 : P.Dm 0 g) {y : Vec n F} (hy : ad c y ∈ V.F 2) {t' : ℤ} (ht : t' ≤ t + t)
    (htK : t' ≤ K) (hd : disc K g (ad c y) ∈ V.F t) {u : Vec n F} (hu : P.Dv 0 u) :
    defect c (disc K g (ad c y)) u ∈ V.F t' := by
  set E := texp K (ad c y) with hE
  set E' := texp K (-ad c y) with hE'
  have hE'0 : P.Dm 0 E' := G.mem0.1 (texp_mem0 (neg_mem hy))
  have hv : P.Dv 0 (E' *ᵥ u) := (hE'0.app hu).mono le_rfl
  have h1 := ad_texp_mul T.ss K hy (G.mem0.2 (T.ad_mem hv))
  rw [← hE, ← hE'] at h1
  have h2 : ad c (E *ᵥ E' *ᵥ u) - ad c u ∈ V.F K := by
    rw [← adL_apply, ← adL_apply, ← map_sub, mulVec_mulVec]
    have := G.ad_app (texp_mul_neg hK le_rfl hy) hu
    rwa [sub_mulVec, one_mulVec] at this
  have h3 : E' * ad c u - ad c (E' *ᵥ u) * E' ∈ V.F K := by
    have := sub_mem h1 (V.mul' (G.mem0.2 hE'0) h2 (k := K) (by omega))
    convert this using 1; noncomm_ring
  have h4 : g * E' * ad c u - ad c ((g * E') *ᵥ u) * (g * E') ∈ V.F K := by
    rw [← mulVec_mulVec, ← mul_assoc (ad c _), ← intertwine hg, mul_assoc, mul_assoc,
      ← mul_sub]
    exact V.mul' (G.mem0.2 hg0) h3 (by omega)
  change defect c (g * E' - 1) u ∈ _
  rw [defect_eq]
  exact add_mem (V.le h4 htK) (V.mul' (G.ad_app hd hu) hd ht)

theorem sub_proj_mem {D : Mat n F}
    (h : ∀ u, P.Dv 0 u → defect c D u ∈ V.F t) : D - ad c (proj c D) ∈ V.F (t - G.ℓ) :=
  G.down (Dm.of_mulVec fun l => by
    rw [sub_ad_proj T.ss]
    exact Dv.neg (Dv.sum fun j _ => (Dv.smul (((G.mem.1 (h _ (Dv.single l))).mul
      (T.ad_mem (T.dual_mem j))).trace) (Dv.single j)).mono (by omega)))

/-- **Automorphisms close to `1` are exponentials.** Let `g` be an integral automorphism with
`g ≡ 1` modulo `F a`. If elements of `ad 𝔤` in `F (a - ℓ)` lie in `L j`, then `g` is congruent
to the exponential of an element of `L j`. -/
theorem exists_exp {κ : ℕ} {hκ : T.b ≤ κ} (E : Embed (T.S κ hκ) V) {j a : ℤ}
    (hj : E.j₀ ≤ j) (ha : 2 * G.ℓ + 2 ≤ a)
    (hdown : ∀ x, ad c x ∈ V.F (a - G.ℓ) → P.Dv j x) {g : Mat n F}
    (hg : PreservesBracket c g) (hg1 : g - 1 ∈ V.F a) :
    ∃ y ∈ T.L j, g - texp E.K y ∈ V.F E.K := by
  have hg0 : P.Dm 0 g := G.mem0.1 (Filt.mem0 (V.le hg1 (by omega)))
  refine E.exists_approx' (K' := E.K + G.ℓ + 1) (by omega) hj ha (by omega) hg1 ?_
  rintro t ht htK _ ⟨y, hy, rfl⟩ hd
  have hy2 : ad c y ∈ V.F 2 := E.mem2 hj ⟨y, hy, rfl⟩
  have hw : ad c (proj c (disc (E.K + G.ℓ + 1) g (ad c y))) ∈ V.F (t - G.ℓ) :=
    G.down (T.ad_mem (T.proj_mem (G.mem.1 hd)))
  refine ⟨_, ⟨_, hdown _ (V.le hw (by omega)), rfl⟩, hw, V.le (G.sub_proj_mem (t := t + 1 + G.ℓ)
    fun u hu => G.defect_disc (by omega) hg hg0 hy2 (by omega) (by push_cast; omega) hd hu)
    (by omega)⟩

end Gauge

end

end LevelTheory.Ad
