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

public import QuaternionKernel.Orbital.Arch
public import QuaternionKernel.Defs.Completion

/-!
# Embeddings of a quadratic field into the quaternion algebra
-/

@[expose] public section

open NumberField IsDedekindDomain

namespace QuaternionKernel.Orbital

noncomputable section

set_option linter.unusedSectionVars false

section Quat

variable {k : Type} [Field k] {a b : k}

theorem q_alg (r : k) : algebraMap k (Quat a b) r = ⟨r, 0, 0, 0⟩ := rfl

theorem q_add_star (x : Quat a b) : x + star x = algebraMap k _ (trd x) := by
  rw [q_alg]; ext <;> simp [trd]; ring

theorem q_star_eq (x : Quat a b) : star x = algebraMap k _ (trd x) - x := by
  rw [← q_add_star, add_sub_cancel_left]

theorem q_mul_star (x : Quat a b) : x * star x = algebraMap k _ (nrd x) := by
  rw [q_alg]; ext <;> simp [nrd] <;> ring

theorem q_sq (x : Quat a b) :
    x * x = algebraMap k _ (trd x) * x - algebraMap k _ (nrd x) := by
  rw [← q_add_star, ← star_mul_self, add_mul, add_sub_cancel_right]

theorem q_alg_inj : Function.Injective (algebraMap k (Quat a b)) :=
  fun _ _ h => congrArg QuaternionAlgebra.re h

theorem trd_alg (r : k) : trd (algebraMap k (Quat a b) r) = 2 * r := rfl

theorem nrd_alg (r : k) : nrd (algebraMap k (Quat a b) r) = r ^ 2 := by
  rw [q_alg]; simp [nrd]

theorem trd_comm (x y : Quat a b) : trd (x * y) = trd (y * x) := by
  simp only [trd, QuaternionAlgebra.re_mul]; ring

theorem tr_conj (g h : SL1 a b) : (h * g * h⁻¹).tr = g.tr := by
  rw [SL1.tr, SL1.tr, SL1.val_mul, trd_comm, ← SL1.val_mul, inv_mul_cancel_left]

/-- Uniqueness of the quadratic relation of a noncentral element. -/
theorem q_rel_unique {x : Quat a b} (hx : x ∉ Set.range (algebraMap k (Quat a b)))
    {t n : k} (h : x * x = algebraMap k _ t * x - algebraMap k _ n) :
    trd x = t ∧ nrd x = n := by
  have e : algebraMap k _ (trd x - t) * x = algebraMap k _ (nrd x - n) := by
    rw [map_sub, map_sub, sub_mul]
    rw [q_sq] at h
    rw [sub_eq_sub_iff_sub_eq_sub, h]
  by_cases ht : trd x = t
  · rw [ht, sub_self, map_zero, zero_mul, eq_comm, ← map_zero (algebraMap k (Quat a b))] at e
    exact ⟨ht, sub_eq_zero.1 (q_alg_inj e)⟩
  · refine absurd ⟨(trd x - t)⁻¹ * (nrd x - n), ?_⟩ hx
    rw [map_mul, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 ht), map_one,
      one_mul]

theorem q_anticomm (w u : Quat a b) (hw : w.re = 0) (hu : u.re = 0) :
    w * u + u * w = algebraMap k _ (trd (w * u)) := by
  rw [q_alg]; ext <;> simp [trd, hw, hu] <;> ring

theorem q_split (x : Quat a b) :
    x = algebraMap k _ x.re + (⟨0, x.imI, x.imJ, x.imK⟩ : Quat a b) := by
  rw [q_alg]; ext <;> simp

/-- The centralizer of a noncentral element `x` of a quaternion division algebra is `k[x]`. -/
theorem q_centralizer [CharZero k] (hD : Aniso a b) {x y : Quat a b}
    (hx : x ∉ Set.range (algebraMap k (Quat a b))) (hxy : y * x = x * y) :
    ∃ s t : k, y = algebraMap k _ s + algebraMap k _ t * x := by
  have hu := q_split x
  have hw := q_split y
  generalize x.re = p at hu
  generalize y.re = q at hw
  generalize hu' : (⟨0, x.imI, x.imJ, x.imK⟩ : Quat a b) = u at hu
  generalize hw' : (⟨0, y.imI, y.imJ, y.imK⟩ : Quat a b) = w at hw
  have u0 : u.re = 0 := by rw [← hu']
  have w0 : w.re = 0 := by rw [← hw']
  have hn : nrd u ≠ 0 := fun h => hx ⟨p, by rw [hD u h, add_zero] at hu; exact hu.symm⟩
  have hc : w * u = u * w := by
    rw [hu, hw] at hxy
    simp only [add_mul, mul_add] at hxy
    rw [← _root_.Algebra.commutes p w, ← _root_.Algebra.commutes q u, ← map_mul, ← map_mul, mul_comm p q] at hxy
    have : algebraMap k _ (q * p) + algebraMap k _ p * w +
        (algebraMap k _ q * u + w * u) = algebraMap k _ (q * p) +
        algebraMap k _ p * w + (algebraMap k _ q * u + u * w) := by
      rw [hxy]; abel
    exact add_left_cancel (add_left_cancel this)
  have h2 : (2 : k) * nrd u ≠ 0 := mul_ne_zero two_ne_zero hn
  have e1 : algebraMap k _ (2 : k) * (w * u) = algebraMap k _ (trd (w * u)) := by
    rw [← q_anticomm w u w0 u0, ← hc, map_ofNat, two_mul]
  have e2 : u * u = -algebraMap k _ (nrd u) := by
    rw [q_sq]; simp [trd, u0]
  have e3 : algebraMap k _ (2 * nrd u) * w = algebraMap k _ (-trd (w * u)) * u := by
    rw [map_neg, neg_mul, ← e1, mul_assoc, mul_assoc, e2, map_mul, mul_assoc, mul_neg,
      mul_neg, neg_neg, _root_.Algebra.commutes (nrd u) w]
  refine ⟨q - -trd (w * u) / (2 * nrd u) * p, -trd (w * u) / (2 * nrd u), ?_⟩
  have e4 : w = algebraMap k _ (-trd (w * u) / (2 * nrd u)) * u := by
    rw [div_eq_inv_mul, map_mul, mul_assoc, ← e3, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ h2, map_one, one_mul]
  generalize -trd (w * u) / (2 * nrd u) = t at e4
  conv_lhs => rw [hw, e4]
  conv_rhs => rw [hu]
  rw [map_sub, map_mul, mul_add]; abel

end Quat

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [_root_.Algebra k L]
  {a b : k}

theorem smul_eq_mul' (s : 𝓞 k) (x : Quat a b) : s • x = algebraMap k _ (s : k) * x := by
  rw [← _root_.Algebra.smul_def, algebraMap_smul]

/-- Elements of an order are integral over `𝓞 k`. -/
theorem isIntegral_of_mem_order {O : Submodule (𝓞 k) (Quat a b)} (hO : IsOrder O)
    {x : Quat a b} (hx : x ∈ O) : IsIntegral (𝓞 k) x := by
  let A : Subalgebra (𝓞 k) (Quat a b) :=
    { carrier := O, mul_mem' := fun {x y} hx hy => hO.mul_mem x hx y hy,
      add_mem' := O.add_mem, algebraMap_mem' := fun r => by
        rw [_root_.Algebra.algebraMap_eq_smul_one]; exact O.smul_mem r hO.one_mem }
  exact IsIntegral.of_mem_of_fg A hO.fg x hx

namespace Quad

variable (Q : Quad k L) (ψ : L →ₐ[k] Quat a b)

theorem not_mem_range {x : L} (hx : Q.σ x ≠ x) :
    ψ x ∉ Set.range (algebraMap k (Quat a b)) := by
  rintro ⟨s, hs⟩
  rw [← ψ.commutes] at hs
  obtain rfl := ψ.toRingHom.injective hs
  exact hx (Q.σ.commutes s)

/-- The norm in `k`. -/
def nm (x : L) : k := _root_.Algebra.norm k x

theorem trd_nrd (x : L) : trd (ψ x) = Q.tr x ∧ nrd (ψ x) = nm (k := k) x := by
  by_cases hx : Q.σ x = x
  · obtain ⟨s, rfl⟩ := Q.exists_of_fixed hx
    rw [AlgHom.commutes, trd_alg, nrd_alg, (Q.tr_eq (a := 2 * s) (by rw [hx, map_mul, map_ofNat]; ring)),
      nm, _root_.Algebra.norm_algebraMap, Q.deg]
    exact ⟨rfl, rfl⟩
  · refine q_rel_unique (Q.not_mem_range ψ hx) ?_
    rw [← ψ.commutes, ← ψ.commutes, ← map_mul, ← map_mul, ← map_sub, algebraMap_tr, nm,
      Q.norm_eq]
    congr 1; ring

theorem map_σ (x : L) : ψ (Q.σ x) = star (ψ x) := by
  rw [q_star_eq, (Q.trd_nrd ψ x).1, ← ψ.commutes, ← map_sub, algebraMap_tr, add_sub_cancel_left]

theorem nm_eq_one {x : L} (hx : x * Q.σ x = 1) : nm (k := k) x = 1 :=
  (algebraMap k L).injective (by rw [nm, Q.norm_eq, hx, map_one])

theorem norm_of_nm {x : L} (hx : nm (k := k) x = 1) : x * Q.σ x = 1 := by
  rw [← Q.norm_eq, ← nm, hx, map_one]

/-- The image in `SL₁` of a norm-one element. -/
def toG (x : L) (hx : x * Q.σ x = 1) : SL1 a b := ⟨ψ x, (Q.trd_nrd ψ x).2.trans (Q.nm_eq_one hx)⟩

theorem tr_toG (x : L) (hx : x * Q.σ x = 1) : (Q.toG ψ x hx).tr = Q.tr x := (Q.trd_nrd ψ x).1

theorem map_toL (s : 𝓞 k) (x : L) : ψ (toL k L s * x) = s • ψ x := by
  rw [smul_eq_mul', map_mul, toL_apply, AlgHom.commutes]

/-- The centralizer of `ψ x` in `SL₁` is the image of the norm-one elements. -/
theorem exists_of_commute (hD : Aniso a b) {x : L} (hx : Q.σ x ≠ x) {g : SL1 a b}
    (hg : g.val * ψ x = ψ x * g.val) : ∃ y : L, y * Q.σ y = 1 ∧ ψ y = g.val := by
  obtain ⟨s, t, h⟩ := q_centralizer hD (Q.not_mem_range ψ hx) hg
  have e : ψ (algebraMap k L s + algebraMap k L t * x) = g.val := by
    rw [h, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
  exact ⟨_, Q.norm_of_nm (by rw [← (Q.trd_nrd ψ _).2, e, g.norm_eq]), e⟩

/-- An element whose image lies in an order is integral. -/
theorem isIntegral_of_map_mem {O : Submodule (𝓞 k) (Quat a b)} (hO : IsOrder O) {x : L}
    (hx : ψ x ∈ O) : IsIntegral ℤ x :=
  isIntegral_trans x ((isIntegral_algHom_iff (ψ.restrictScalars (𝓞 k))
    ψ.toRingHom.injective).1 (isIntegral_of_mem_order hO hx))

/-- A norm-one element with `s x` integral for `s` supported on `W` maps into `Γ_W`. -/
theorem toG_mem {O : Submodule (𝓞 k) (Quat a b)} (hO : IsOrder O) {W : Set (Place k)}
    {x : L} (hx : x * Q.σ x = 1) {s : 𝓞 k} (hs : Supp W s) (h : ψ (toL k L s * x) ∈ O) :
    Q.toG ψ x hx ∈ gammaW hO W := by
  have h1 : InOS O W (ψ x) := ⟨s, hs, by rwa [← map_toL]⟩
  refine ⟨h1, s, hs, ?_⟩
  change s • star (ψ x) ∈ O
  rw [← Q.map_σ, ← map_toL]
  -- `s σ x = s tr x - s x`, and `s tr x = trd (s ψ x)`
  have e : ψ (toL k L s * Q.σ x) = algebraMap k _ (trd (ψ (toL k L s * x))) -
      ψ (toL k L s * x) := by
    rw [← q_star_eq, ← Q.map_σ, map_mul Q.σ, σ_toL]
  rw [e]
  obtain ⟨r, hr⟩ : ∃ r : 𝓞 k, (r : k) = trd (ψ (toL k L s * x)) := by
    rw [(Q.trd_nrd ψ _).1]
    have hi : IsIntegral ℤ (Q.tr (toL k L s * x)) := by
      have h0 := isIntegral_of_map_mem ψ hO h
      rw [← isIntegral_algebraMap_iff (B := L), algebraMap_tr]
      exact h0.add (h0.map (Q.σ.toAlgHom.restrictScalars ℤ))
    exact ⟨mkInt _ hi, rfl⟩
  refine O.sub_mem ?_ h
  rw [← hr, ← mul_one (algebraMap k _ _), ← smul_eq_mul']
  exact O.smul_mem r hO.one_mem

end Quad

/-- Conjugation preserves principal congruence subgroups. -/
theorem conj_mem_congW {O : Submodule (𝓞 k) (Quat a b)} {hO : IsOrder O} {W : Set (Place k)}
    {I : Ideal (𝓞 k)} {g : gammaW hO W} (hg : g ∈ congW hO W I) (h : gammaW hO W) :
    h * g * h⁻¹ ∈ congW hO W I := by
  obtain ⟨s, hs, hx⟩ := hg
  obtain ⟨t, ht, hy⟩ := h.2.1
  obtain ⟨t', ht', hy'⟩ := h.2.2
  refine ⟨t * (s * t'), ht.mul (hs.mul ht'), ?_⟩
  have e : ((h * g * h⁻¹ : gammaW hO W) : SL1 a b).val - 1 =
      (h : SL1 a b).val * (((g : SL1 a b).val - 1) * star (h : SL1 a b).val) := by
    rw [sub_mul, one_mul, mul_sub, q_mul_star, (h : SL1 a b).norm_eq, map_one, ← mul_assoc]
    rfl
  rw [e, ← smul_mul_smul_comm, ← smul_mul_smul_comm]
  generalize t • (h : SL1 a b).val = y at hy
  generalize t' • star (h : SL1 a b).val = y' at hy'
  generalize s • ((g : SL1 a b).val - 1) = x at hx
  refine Submodule.smul_induction_on hx (fun r hr z hz => ?_) (fun z w hz hw => ?_)
  · rw [smul_mul_assoc, mul_smul_comm]
    exact Submodule.smul_mem_smul hr (hO.mul_mem _ hy _ (hO.mul_mem _ hz _ hy'))
  · rw [add_mul, mul_add]; exact add_mem hz hw

end

end QuaternionKernel.Orbital
