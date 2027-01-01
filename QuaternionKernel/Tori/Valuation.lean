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

public import QuaternionKernel.Tori.Density
public import QuaternionKernel.Tori.Local

/-!
# From integrality above a place to integrality of coordinates
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField IsDedekindDomain

namespace Inputs.Tor

open QuaternionKernel
open QuaternionKernel.Squares (QE toQ scE cjE rtE rtE_mul cjE_rtE add_cjE cjE_cjE cjE_sc IntAt Above
  exists_frac val_one ord)
open QuaternionKernel.Detect (above mem_above_iff)

noncomputable section

open Classical

variable {K : Type} [Field K] [NumberField K] {d : K} [Fact (¬ IsSquare d)]

/-- Conjugation on integers. -/
def cjO : 𝓞 (QE d) →+* 𝓞 (QE d) := RingOfIntegers.mapRingHom (cjE (F := d)).toAlgHom.toRingHom

theorem coe_cjO (x : 𝓞 (QE d)) : (cjO x : QE d) = cjE x := rfl

theorem cjO_cjO (x : 𝓞 (QE d)) : cjO (cjO x) = x := RingOfIntegers.ext (cjE_cjE _)

/-- The conjugate place. -/
def cjP (P : QuaternionKernel.Place (QE d)) : QuaternionKernel.Place (QE d) :=
  ⟨P.asIdeal.comap cjO, Ideal.comap_isPrime _ _, fun h => by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
    have : cjO x ∈ P.asIdeal.comap cjO := by rw [Ideal.mem_comap, cjO_cjO]; exact hx
    rw [h, Ideal.mem_bot] at this
    exact hx0 (by rw [← cjO_cjO x, this, map_zero])⟩

theorem mem_cjP {P : QuaternionKernel.Place (QE d)} {x : 𝓞 (QE d)} : x ∈ (cjP P).asIdeal ↔ cjO x ∈ P.asIdeal :=
  Iff.rfl

theorem above_under (P : QuaternionKernel.Place (QE d)) : Above P (P.under (𝓞 K)) := fun _ => Iff.rfl

theorem under_cjP (P : QuaternionKernel.Place (QE d)) : (cjP P).under (𝓞 K) = P.under (𝓞 K) := by
  refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
  change cjO (algebraMap (𝓞 K) _ a) ∈ P.asIdeal ↔ algebraMap (𝓞 K) _ a ∈ P.asIdeal
  rw [show cjO (algebraMap (𝓞 K) (𝓞 (QE d)) a) = algebraMap (𝓞 K) _ a from
    RingOfIntegers.ext (cjE_sc _)]

theorem intAt_cj {P : QuaternionKernel.Place (QE d)} {γ : QE d} (h : IntAt (cjP P) γ) : IntAt P (cjE γ) := by
  obtain ⟨a, s, hs, e⟩ := exists_frac _ h
  have e' : cjE γ * (cjO s : QE d) = cjO a := by
    rw [coe_cjO, coe_cjO, ← map_mul]; exact congrArg _ e
  have := QuaternionKernel.Squares.intAt_coe P (cjO a)
  change IntAt P (cjO a : QE d) at this
  rwa [← e', IntAt, map_mul, (val_one (p := P) (a := cjO s)).2 hs, mul_one] at this

/-- `γ` is integral at every place above `v`. -/
def IntAb (v : QuaternionKernel.Place K) (γ : QE d) : Prop := ∀ P : QuaternionKernel.Place (QE d), P.under (𝓞 K) = v → IntAt P γ

theorem IntAb.cj {v : QuaternionKernel.Place K} {γ : QE d} (h : IntAb v γ) : IntAb v (cjE γ) :=
  fun P hP => intAt_cj (h _ ((under_cjP P).trans hP))

theorem IntAb.sc {v : QuaternionKernel.Place K} {x : K} (h : IntAb v (scE x : QE d)) : IntAt v x := by
  obtain ⟨P, hP⟩ := QuaternionKernel.Squares.exists_above (F := d) v
  have : P.under (𝓞 K) = v := HeightOneSpectrum.ext (Ideal.ext fun a => hP a)
  exact (hP.intAt_iff x).1 (h P this)

theorem IntAb.re {v : QuaternionKernel.Place K} {γ : QE d} (h : IntAb v γ) : IntAt v (2 * (toQ γ).re) :=
  IntAb.sc (d := d) fun P hP => add_cjE γ ▸ (h P hP).add P (h.cj P hP)

theorem IntAb.im {v : QuaternionKernel.Place K} {γ : QE d} (h : IntAb v γ) {c : K} (hc : IntAt v c) (hd : IntAt v (c * d)) :
    IntAt v (2 * (c * d * (toQ γ).im)) := by
  have e : (γ - cjE γ) * (γ - cjE γ) = scE (d * ((2 * (toQ γ).im) * (2 * (toQ γ).im))) := by
    apply toQ.injective
    rw [map_mul, map_sub, QuaternionKernel.Squares.toQ_cj, QuaternionKernel.Squares.toQ_sc]
    ext <;> simp ; ring
  have h1 : IntAt v (d * ((2 * (toQ γ).im) * (2 * (toQ γ).im))) :=
    IntAb.sc (d := d) fun P hP => e ▸ ((h P hP).sub P (h.cj P hP)).mul P
      ((h P hP).sub P (h.cj P hP))
  apply QuaternionKernel.Squares.intAt_of_sq
  convert hc.mul v (hd.mul v h1) using 1; ring

theorem norm_le_of_intAt {v : QuaternionKernel.Place K} {x : K} (h : IntAt v x) :
    ‖algebraMap K (Kv v) x‖ ≤ 1 := (QuaternionKernel.Algebra.norm_emb_le_iff v x).2 h

/-- At a place where `2` and `d` are units, the coordinates are integral. -/
theorem IntAb.coords {v : QuaternionKernel.Place K} {γ : QE d} (h : IntAb v γ)
    (h2 : ‖(2 : Kv v)‖ = 1) (hd : ‖algebraMap K (Kv v) d‖ = 1) :
    ‖algebraMap K (Kv v) (toQ γ).re‖ ≤ 1 ∧ ‖algebraMap K (Kv v) (toQ γ).im‖ ≤ 1 := by
  have a1 := norm_le_of_intAt h.re
  have a2 := norm_le_of_intAt (h.im (c := 1) (QuaternionKernel.Squares.intAt_one v) (by
    rw [one_mul]; exact (QuaternionKernel.Algebra.norm_emb_le_iff v d).1 hd.le))
  simp only [map_mul, map_ofNat, norm_mul, h2, hd, one_mul] at a1 a2
  exact ⟨a1, a2⟩

/-- Elements small above `v` have small coordinates. -/
theorem exists_small_coords (v : QuaternionKernel.Place K) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ γ : QE d, (∀ P : QuaternionKernel.Place (QE d), P.under (𝓞 K) = v →
      P.valuation (QE d) γ ≤ WithZero.exp (-(m : ℤ))) →
      ‖algebraMap K (Kv v) (toQ γ).re‖ ≤ ε ∧ ‖algebraMap K (Kv v) (toQ γ).im‖ ≤ ε := by
  have hd : d ≠ 0 := QuaternionKernel.Squares.F_ne_zero
  set e := algebraMap K (Kv v)
  -- `c` clears `d`, and `s` is the scale.
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 ((map_ne_zero e).2 hd)))
    (QuaternionKernel.Group.norm_unif_lt_one v)
  set c : K := (QuaternionKernel.Group.unif v : K) ^ i
  have hc : e c = QuaternionKernel.Group.uv v ^ i := by rw [map_pow]; rfl
  have hc0 : c ≠ 0 := fun h0 => QuaternionKernel.Group.uv_pow_ne v i (by rw [← hc, h0, map_zero])
  have hcd : IntAt v (c * d) := (QuaternionKernel.Algebra.norm_emb_le_iff v _).1 (by
    change ‖e (c * d)‖ ≤ 1
    rw [map_mul, norm_mul, hc, norm_pow]
    rw [← one_div, lt_div_iff₀ (norm_pos_iff.2 ((map_ne_zero e).2 hd))] at hi
    exact hi.le)
  set B := min ‖e 2‖ ‖e (2 * (c * d))‖
  have hB : 0 < B := lt_min (norm_pos_iff.2 ((map_ne_zero e).2 two_ne_zero))
    (norm_pos_iff.2 ((map_ne_zero e).2 (mul_ne_zero two_ne_zero (mul_ne_zero hc0 hd))))
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (mul_pos hB hε) (QuaternionKernel.Group.norm_unif_lt_one v)
  set s : K := (QuaternionKernel.Group.unif v : K) ^ j
  have hs : e s = QuaternionKernel.Group.uv v ^ j := by rw [map_pow]; rfl
  have hs0 : s ≠ 0 := fun h0 => QuaternionKernel.Group.uv_pow_ne v j (by rw [← hs, h0, map_zero])
  have hsB : ‖e s‖ ≤ B * ε := by rw [hs, norm_pow]; exact hj.le
  refine ⟨(above (QE d) v).sup fun P => (ord P (scE s : QE d)).toNat, fun γ hγ => ?_⟩
  have hI : IntAb v (scE s⁻¹ * γ) := fun P hP => by
    have h1 := hγ P hP
    have h2 : (ord P (scE s : QE d)).toNat ≤
        (above (QE d) v).sup fun P => (ord P (scE s : QE d)).toNat :=
      Finset.le_sup (f := fun P => (ord P (scE s : QE d)).toNat) (mem_above_iff.2 hP)
    have h3 := QuaternionKernel.Squares.scE_ne_zero (F := d) hs0
    rw [IntAt, map_mul, show (scE s⁻¹ : QE d) = (scE s)⁻¹ from map_inv₀ _ _, map_inv₀,
      inv_mul_le_iff₀ (zero_lt_iff.2 (QuaternionKernel.Squares.val_ne_zero P h3)), mul_one,
      QuaternionKernel.Squares.val_eq_exp P h3]
    exact h1.trans (WithZero.exp_le_exp.2 (by omega))
  have er : (toQ (scE s⁻¹ * γ)).re = s⁻¹ * (toQ γ).re := by
    rw [map_mul, QuaternionKernel.Squares.toQ_sc]; generalize s⁻¹ = t; simp
  have ei : (toQ (scE s⁻¹ * γ)).im = s⁻¹ * (toQ γ).im := by
    rw [map_mul, QuaternionKernel.Squares.toQ_sc]; generalize s⁻¹ = t; simp
  have key : ∀ t x : K, B ≤ ‖e t‖ → IntAt v (t * (s⁻¹ * x)) → ‖e x‖ ≤ ε := fun t x ht hx => by
    have := norm_le_of_intAt hx
    change ‖e _‖ ≤ 1 at this
    rw [map_mul, map_mul, map_inv₀, norm_mul, norm_mul, norm_inv, mul_left_comm,
      inv_mul_le_iff₀ (norm_pos_iff.2 ((map_ne_zero e).2 hs0)), mul_one] at this
    exact le_of_mul_le_mul_left (((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans this).trans
      hsB) hB
  refine ⟨key 2 _ (min_le_left _ _) (er ▸ hI.re), key _ _ (min_le_right _ _) ?_⟩
  have := hI.im ((QuaternionKernel.Algebra.norm_emb_le_iff v _).1 (by
    change ‖e c‖ ≤ 1; rw [hc]; exact QuaternionKernel.Group.norm_uv_pow_le v i)) hcd
  rwa [ei, ← mul_assoc] at this

end

end Inputs.Tor
