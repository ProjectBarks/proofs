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

public import QuaternionKernel.Tori.Frobenius
public import QuaternionKernel.Approx.Weak

/-!
# Almost strong approximation in a norm-one torus, in coordinates
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField IsDedekindDomain Filter Topology

namespace Inputs.Tor

open QuaternionKernel
open QuaternionKernel.Squares (QE toQ cjE IntAt)
open QuaternionKernel.Detect (FrobClass Consistent above mem_above_iff)
open QuaternionKernel.Algebra (emb)

noncomputable section

open Classical

variable {K : Type} [Field K] [NumberField K] {d : K} [Fact (¬ IsSquare d)]

/-- The local coordinates of an element of `K(√d)`. -/
def lc (v : QuaternionKernel.Place K) (d : K) [Fact (¬ IsSquare d)] : QE d →+* QA (emb v d) :=
  (bc (emb v) d).comp (toQ (F := d)).toAlgHom.toRingHom

theorem lc_apply (v : QuaternionKernel.Place K) (x : QE d) : lc v d x = bc (emb v) d (toQ x) := rfl

theorem norm_toQ_ne {x : QE d} (hx : x ≠ 0) : (toQ x).norm ≠ 0 :=
  QuaternionKernel.Squares.nm_eq (toQ x) ▸ QuaternionKernel.Squares.nmE_ne_zero hx

theorem dist_lt_of {F : Type} [NormedField F] {p q : F × F} {ε : ℝ} (h1 : ‖p.1 - q.1‖ ≤ ε / 2)
    (h2 : ‖p.2 - q.2‖ ≤ ε / 2) (hε : 0 < ε) : dist p q < ε := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact max_lt (by linarith) (by linarith)

/-- The core approximation statement. -/
theorem core (hR : RayBound) {ι : Type} [Fintype ι] {b : ι → 𝓞 K} {ε : ι → Bool}
    (hb : Consistent b ε) {c : 𝓞 K} (hc0 : c ≠ 0) (hc : IsSquare (d * c))
    (hind : ∀ T : Finset ι, ¬ IsSquare ((c * ∏ i ∈ T, b i : 𝓞 K) : K))
    (A V : Finset (QuaternionKernel.Place K))
    (hV : ∀ v ∉ V, ‖(2 : Kv v)‖ = 1 ∧ ‖emb v d‖ = 1)
    (τ : ∀ v : QuaternionKernel.Place K, QA (emb v d)) (hτ : ∀ v ∈ V, (τ v).norm = 1)
    (U : ∀ v : QuaternionKernel.Place K, Set (Kv v × Kv v)) (hU : ∀ v ∈ V, U v ∈ 𝓝 (1, 0)) :
    ∃ z : QA d, z.norm = 1 ∧
      (∀ v ∈ V, pr (star (τ v ^ (2 * (2 ^ Fintype.card ι).factorial)) * bc (emb v) d z) ∈ U v) ∧
      ∀ v ∉ V, v ∉ FrobClass b ε \ (A : Set (QuaternionKernel.Place K)) → ‖emb v z.re‖ ≤ 1 ∧ ‖emb v z.im‖ ≤ 1 := by
  set M := (2 ^ Fintype.card ι).factorial
  -- radii
  have hrad : ∀ v, ∃ δ > (0 : ℝ), v ∈ V → ∀ x u : QA (emb v d), dist (pr x) (pr (τ v)) < δ →
      dist (pr u) (1, 0) < δ → x.norm ≠ 0 ∧ pr (err (τ v) M x u) ∈ U v := fun v => by
    by_cases hv : v ∈ V
    · obtain ⟨δ, hδ, h⟩ := exists_err_near (hτ v hv) M (hU v hv)
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hv⟩
  choose δ hδ hδ' using hrad
  obtain ⟨δ0, hδ0, hle⟩ := QuaternionKernel.Approx.exists_pos_le V (fun v => δ v / 2) fun v _ => half_pos (hδ v)
  obtain ⟨x1, hx1⟩ := QuaternionKernel.Approx.weak_k V (fun v => (τ v).re) hδ0
  obtain ⟨x2, hx2⟩ := QuaternionKernel.Approx.weak_k V (fun v => (τ v).im) hδ0
  -- a nonzero global approximant
  obtain ⟨α, hα0, hα⟩ : ∃ α : QE d, α ≠ 0 ∧ ∀ v ∈ V, dist (pr (lc v d α)) (pr (τ v)) < δ v := by
    have hnear : ∀ v ∈ V, dist (pr (lc v d (⟨⟨x1, x2⟩⟩ : QE d))) (pr (τ v)) < δ v := fun v hv =>
      dist_lt_of ((hx1 v hv).trans (hle v hv)) ((hx2 v hv).trans (hle v hv)) (hδ v)
    by_cases h0 : (⟨⟨x1, x2⟩⟩ : QE d) = 0
    · refine ⟨1, one_ne_zero, fun v hv => absurd ?_ ((hδ' v hv _ 1 (hnear v hv)
        (by change dist ((1 : Kv v), (0 : Kv v)) _ < _; rw [dist_self]; exact hδ v)).1)⟩
      rw [h0, map_zero, QuadraticAlgebra.norm_zero]
    · exact ⟨_, h0, hnear⟩
  -- depth
  have hdep : ∀ v, ∃ m : ℕ, ∀ γ : QE d, (∀ P : QuaternionKernel.Place (QE d), P.under (𝓞 K) = v →
      P.valuation (QE d) γ ≤ WithZero.exp (-(m : ℤ))) →
      ‖emb v (toQ γ).re‖ ≤ δ v / 2 ∧ ‖emb v (toQ γ).im‖ ≤ δ v / 2 := fun v =>
    exists_small_coords v (half_pos (hδ v))
  choose m hm using hdep
  set T : Finset (QuaternionKernel.Place (QE d)) := V.biUnion (above (QE d))
  have hT : ∀ P, P ∈ T ↔ P.under (𝓞 K) ∈ V := fun P => by
    simp [T, mem_above_iff]
  have hWT : ∀ P : QuaternionKernel.Place (QE d), P ∈ {w : QuaternionKernel.Place (QE d) |
      w.under (𝓞 K) ∈ FrobClass b ε ∧ w.under (𝓞 K) ∉ A ∪ V} → P ∉ T := fun P hP h =>
    hP.2 (Finset.mem_union_right _ ((hT P).1 h))
  have hidx := index_le (m := V.sup m) hR (by positivity) (dense_above (d := d) hb hc0 hc hind (A ∪ V)) hWT
  obtain ⟨β, hβ, hβ'⟩ := exists_approx (N := M) hWT
    (fun i hi hi' => Nat.dvd_factorial hi (hi'.trans hidx)) (Units.mk0 α hα0)
  have hβ0 : (β : QE d) ≠ 0 := β.ne_zero
  refine ⟨qq (toQ (β : QE d)), norm_qq (norm_toQ_ne hβ0), fun v hv => ?_, fun v hv hv' => ?_⟩
  · set u : QE d := (β : QE d) / α ^ M
    have hu := hm v (u - 1) fun P hP => (hβ P ((hT P).2 (hP ▸ hv))).trans
      (WithZero.exp_le_exp.2 (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup (f := m) hv))))
    have e : (β : QE d) = α ^ M * u := (mul_div_cancel₀ _ (pow_ne_zero _ hα0)).symm
    have hnear : dist (pr (lc v d u)) (1, 0) < δ v := by
      rw [map_sub, map_one] at hu
      refine dist_lt_of ?_ ?_ (hδ v)
      · change ‖emb v (toQ u).re - 1‖ ≤ _
        simpa [QuadraticAlgebra.re_one] using hu.1
      · change ‖emb v (toQ u).im - 0‖ ≤ _
        simpa [QuadraticAlgebra.im_one] using hu.2
    have := (hδ' v hv _ _ (hα v hv) hnear).2
    rw [bc_qq, ← lc_apply, e, map_mul, map_pow]
    exact this
  · have hunit : ∀ P : QuaternionKernel.Place (QE d), P.under (𝓞 K) = v → P.valuation (QE d) β = 1 :=
      fun P hP => hβ' P (fun h => hv (hP ▸ (hT P).1 h)) fun h => hv' (hP ▸
        ⟨h.1, fun h' => h.2 (Finset.mem_union_left _ h')⟩)
    have hI : IntAb v ((β : QE d) * (cjE β)⁻¹) := fun P hP => by
      refine IntAt.mul P (hunit P hP).le ?_
      rw [← map_inv₀]
      exact IntAb.cj (v := v) (fun Q hQ => by rw [IntAt, map_inv₀, hunit Q hQ, inv_one]) P hP
    have e : toQ ((β : QE d) * (cjE β)⁻¹) = qq (toQ (β : QE d)) := by
      have h1 := QuaternionKernel.Squares.quoE_mul (β : QE d) hβ0
      rw [← div_eq_mul_inv, (eq_div_of_mul_eq (QuaternionKernel.Squares.cjE_ne_zero hβ0) h1).symm]
      change QuaternionKernel.Squares.quo _ = _
      rw [QuaternionKernel.Squares.quo, qq, QuaternionKernel.Squares.nm_eq]
    rw [← e]
    exact hI.coords (hV v hv).1 (hV v hv).2

end

end Inputs.Tor
