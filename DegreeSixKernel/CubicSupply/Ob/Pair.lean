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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CubicSupply.Ob.Mod
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Local pairs at good places -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {v : Place} {I : Invol Z} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}

/-- A local pair for the model `M` at `v`. -/
structure Pr (M : QMod I w) (v : Place) (x y : Z.D) : Prop where
  ux : UnC I x
  uy : UnC I y
  g : Uv v (x⁻¹ * val M.g * y)
  o : ∀ z : 𝓞 L, GD v 0 (x⁻¹ * M.ψ z * x)

theorem uv_of_nrd {x : Z.D} (h : nrdQ x = 1) (hx : GD v 0 x) : Uv v x :=
  uv_of (fun h0 => by rw [h0, nrdQ_zero] at h; exact zero_ne_one h) hx
    (by rw [h, inv_one]; exact gq_one)

theorem pr_one {M : QMod I w} (hg : GD v 0 (val M.g)) (ho : ∀ z : 𝓞 L, GD v 0 (M.ψ z)) :
    Pr M v 1 1 :=
  ⟨unc_one, unc_one, by simpa using uv_of_nrd (nrdQ_val _) hg, fun z => by simpa using ho z⟩

/-- The image of an integral basis is integral almost everywhere. -/
theorem finite_not_gd_emb (ψ : L →ₐ[ℚ] Z.D) : {v : Place | ¬ ∀ z : 𝓞 L, GD v 0 (ψ z)}.Finite :=
  (Set.finite_iUnion fun i => finite_not_gd (ψ (RingOfIntegers.basis L i))).subset fun v hv => by
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
    refine hv fun z => ?_
    rw [← (RingOfIntegers.basis L).sum_repr z]
    simp only [map_sum, map_zsmul]
    refine gd_sum _ fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact (h i).int _

theorem exists_gd_emb (ψ : L →ₐ[ℚ] Z.D) : ∃ k : ℕ, ∀ z : 𝓞 L, GD v (-k) (ψ z) := by
  obtain ⟨k, hk⟩ := exists_gd_all (v := v) fun i => ψ (RingOfIntegers.basis L i)
  refine ⟨k, fun z => ?_⟩
  rw [← (RingOfIntegers.basis L).sum_repr z]
  simp only [map_sum, map_zsmul]
  refine gd_sum _ fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℚ]
  exact (hk i).int _

/-- `z ∈ O_L + O_L √r`. -/
def IE {r : ℤ} (z : QE r L) : Prop := IsIntegral ℤ z.re ∧ IsIntegral ℤ z.im

section
variable {r : ℤ} {z u : QE r L}

theorem IE.mul (hz : IE z) (hu : IE u) : IE (z * u) :=
  ⟨(hz.1.mul hu.1).add (((isIntegral_intCast r).mul hz.2).mul hu.2),
    ((hz.1.mul hu.2).add (hz.2.mul hu.1)).add ((isIntegral_zero.mul hz.2).mul hu.2)⟩
theorem IE.add (hz : IE z) (hu : IE u) : IE (z + u) := ⟨hz.1.add hu.1, hz.2.add hu.2⟩
theorem IE.cjq (hz : IE z) : IE (cjq z) := ⟨hz.1, hz.2.neg⟩
theorem ie_ofq {x : L} (hx : IsIntegral ℤ x) : IE (ofq x : QE r L) := ⟨hx, isIntegral_zero⟩
theorem ie_one : IE (1 : QE r L) := ie_ofq isIntegral_one
theorem ie_zero : IE (0 : QE r L) := ie_ofq isIntegral_zero
theorem ie_omq : IE (omq : QE r L) := ⟨isIntegral_zero, isIntegral_one⟩
end

namespace QM
variable (Q : QM I w)

/-- The order `R + R jj`. -/
def R0 : Set Z.D := {x | ∃ a b, IE a ∧ IE b ∧ x = Q.qm a b}

theorem R0_mul {x y : Z.D} (hx : x ∈ Q.R0) (hy : y ∈ Q.R0) : x * y ∈ Q.R0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨c, d, hc, hd, rfl⟩ := hy
  have hn : IE (ofq Q.nn : EE I L) :=
    ie_ofq ((isIntegral_one.add (RingOfIntegers.isIntegral_coe w)).mul
      (RingOfIntegers.isIntegral_coe w))
  exact ⟨_, _, (ha.mul hc).add (hn.mul (hb.mul hd.cjq)), (ha.mul hd).add (hb.mul hc.cjq),
    Q.qm_mul a b c d⟩

theorem e_R0 {z : EE I L} (hz : IE z) : Q.e z ∈ Q.R0 := ⟨z, 0, hz, ie_zero, (Q.qm_zero z).symm⟩

theorem t_R0 : I.tOf Q.M.g ∈ Q.R0 := by
  have h2 : IsIntegral ℤ (2 : L) := by simpa using isIntegral_natCast (R := ℤ) (B := L) 2
  exact ⟨_, _, ie_ofq (isIntegral_one.add (h2.mul (RingOfIntegers.isIntegral_coe w))),
    ie_ofq h2, Q.t_eq⟩

/-- A pair from an order in the model. -/
theorem exists_pr (G : GoodPl I v) {A : Set Z.D} {k : ℕ} (hk : ∀ a ∈ A, GD v (-k) a)
    (h1 : (1 : Z.D) ∈ A) (hmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (hs : I.s ∈ A)
    (ht : I.tOf Q.M.g ∈ A) (ho : ∀ z : 𝓞 L, Q.M.ψ z ∈ A) :
    ∃ x y, Pr Q.M v x y ∧ Gen I v (span v A) x := by
  have hl : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ span v A := fun a ha b hb => mem_span (hmul a ha b hb)
  obtain ⟨x, y, hx, hy, hu⟩ := (rid_span hk h1 (hl _ hs)).exists_pair G (val_ne Q.M.g)
    (fun _ h => span_left (hl _ (by rw [Q.gs_eq]; exact hmul _ ht _ hs)) h)
  exact ⟨x, y, ⟨hx.1, hy.1, hu, fun z => hx.left fun _ h => span_left (hl _ (ho z)) h⟩, hx⟩

theorem exists_pr_good (G : GoodPl I v) : ∃ x y, Pr Q.M v x y := by
  obtain ⟨k, hk⟩ := exists_gd_emb (v := v) Q.M.ψ
  obtain ⟨l, hl⟩ := exists_gd (v := v) Q.jj
  have he : ∀ z : EE I L, IE z → GD v (-k) (Q.e z) := fun z hz =>
    (hk ⟨_, hz.1⟩).add (gd_congr (GD.mul (hk ⟨_, hz.2⟩) G.s.2.1) (add_zero _))
  obtain ⟨x, y, h, -⟩ := Q.exists_pr G (A := Q.R0) (k := k + l)
    (by
      rintro _ ⟨a, b, ha, hb, rfl⟩
      exact ((he a ha).mono (by omega)).add (gd_congr (GD.mul (he b hb) hl) (by push_cast; ring)))
    (map_one Q.e ▸ Q.e_R0 ie_one) (fun _ ha _ hb => Q.R0_mul ha hb)
    (emb_omq Q.M ▸ Q.e_R0 ie_omq) Q.t_R0
    (fun z => emb_ofq Q.M _ ▸ Q.e_R0 (ie_ofq (RingOfIntegers.isIntegral_coe z)))
  exact ⟨x, y, h⟩

end QM

end

end CubicSupply.Ob
end
