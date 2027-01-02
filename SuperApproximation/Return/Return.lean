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

public import SuperApproximation.Return.CoverLift
public import SuperApproximation.PerfectMult.Main
public import SuperApproximation.Product.Matrices
public import SuperApproximation.Return.Growth

/-!
# The return trip of `AffSetupC`

From exact covers in the affine model to super-approximation in the given embedding, given
a perfect congruence tower `J` and return data `RetData`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Shared
open SuperApproximation (gen SuperApprox)

/-! ### Helpers for building `RetData` -/

/-- The loss `e θ / q'` of a cover. -/
def loss (θ q' e : ℕ) : ℕ := e * (θ / q')

theorem loss_mul {θ q' e : ℕ} (h : q' ∣ θ) : loss θ q' e * q' = e * θ := by
  rw [loss, mul_assoc, Nat.div_mul_cancel h]

/-- The constant produced by `count_of`. -/
def cntC (c₁ c₂ c₃ m : ℕ) : ℕ := c₁ * c₂ * c₃ ^ m

/-- The exponent produced by `count_of`. -/
def cntK (k₁ k₂ k₃ m : ℕ) : ℕ := k₁ + k₂ + k₃ * m

/-- `RetInst.count` from three bounds in terms of the loss `l = loss θ q' e`: the size of
`Γ ⧸ Jq` against the Levi quotient and the tower, the Levi cosets met by `Y`, and the scale
`e₁`. -/
theorem count_of {Γ : Type} [Group Γ] {Jq H : Subgroup Γ} {r Q e₁ θ q' e c₁ c₂ c₃ k₁ k₂ k₃ : ℕ} {D : ℕ → ℕ}
    {Y : Set Γ} (hd : q' ∣ θ)
    (h1 : Jq.index ≤ c₁ * loss θ q' e ^ k₁ * (H.index * Q ^ totRank r D))
    (h2 : (H.index : ℝ) ≤ c₂ * (loss θ q' e : ℝ) ^ k₂ * kcard H Y)
    (h3 : e₁ ≤ c₃ * loss θ q' e ^ k₃) :
    (Jq.index : ℝ) * (q' : ℝ) ^ cntK k₁ k₂ k₃ (propExp r D) * (e₁ : ℝ) ^ propExp r D ≤
      cntC c₁ c₂ c₃ (propExp r D) * ((e : ℝ) * θ) ^ cntK k₁ k₂ k₃ (propExp r D) *
        (kcard H Y * (Q : ℝ) ^ totRank r D) := by
  have hY := kcard_nonneg (K := H) (A := Y)
  have h1' : (Jq.index : ℝ) ≤ c₁ * (loss θ q' e : ℝ) ^ k₁ * (H.index * (Q : ℝ) ^ totRank r D) := by
    exact_mod_cast h1
  have h3' : (e₁ : ℝ) ≤ c₃ * (loss θ q' e : ℝ) ^ k₃ := by exact_mod_cast h3
  have hl : (e : ℝ) * θ = loss θ q' e * q' := by exact_mod_cast (loss_mul hd).symm
  rw [hl]
  have hl0 : (0 : ℝ) ≤ loss θ q' e := Nat.cast_nonneg _
  generalize (loss θ q' e : ℝ) = l at *
  have h4 : (Jq.index : ℝ) ≤ c₁ * l ^ k₁ * ((c₂ * l ^ k₂ * kcard H Y) * (Q : ℝ) ^ totRank r D) :=
    h1'.trans (by gcongr)
  calc _ ≤ (c₁ * l ^ k₁ * ((c₂ * l ^ k₂ * kcard H Y) * (Q : ℝ) ^ totRank r D)) *
        (q' : ℝ) ^ cntK k₁ k₂ k₃ (propExp r D) * (c₃ * l ^ k₃) ^ propExp r D := by gcongr
    _ = _ := by simp only [cntC, cntK]; push_cast; ring

/-- A cover of `E` modulo `H' ≤ H` meets at least `[Γ : H] / [Γ : E]` cosets of `H`. -/
theorem index_le_of_covers {Γ : Type} [Group Γ] {E H H' : Subgroup Γ} [E.FiniteIndex]
    [H.FiniteIndex] (hle : H' ≤ H) {Y Z : Set Γ} (h : CoversIn E H' Y) (hYZ : Y ⊆ Z) :
    (H.index : ℝ) ≤ E.index * kcard H Z :=
  index_le_mul_kcard.trans (mul_le_mul_of_nonneg_left ((kcard_le_of_covers fun g hg =>
    let ⟨y, hy, h'⟩ := h g hg; ⟨y, hYZ hy, hle h'⟩)) (Nat.cast_nonneg _))

/-- A thickening `c₀ q ^ (j + 1)` satisfies `RetData.θ_mem` and `RetData.le_θ`. -/
theorem thick_spec {q₀ c₀ : ℕ} (hc : c₀ ∈ moduli q₀) (j : ℕ) :
    (∀ q ∈ moduli q₀, c₀ * q ^ (j + 1) ∈ moduli q₀) ∧ ∀ q ∈ moduli q₀, q ≤ c₀ * q ^ (j + 1) :=
  ⟨fun _ hq => mul_mem_moduli hc ⟨pow_pos hq.1 _, hq.2.pow_left _⟩,
    fun q _ => (Nat.le_self_pow j.succ_ne_zero q).trans (Nat.le_mul_of_pos_left _ hc.1)⟩

/-- A tower with a single layer. -/
def NilTower.single {Γ : Type} [Group Γ] {K U : Subgroup Γ} {Q d : ℕ} (hK : K ≤ U)
    (φ : Γ → Lay Q d) (add : ∀ g ∈ U, ∀ h ∈ U, φ (g * h) = φ g + φ h)
    (zero : ∀ g ∈ K, φ g = 0) : NilTower K Q 1 (fun _ => d) 1 0 where
  U i := if i = 0 then U else K
  anti i hi := by obtain rfl : i = 0 := by omega
                  exact hK
  le := le_rfl
  φ _ := φ
  add i hi := by obtain rfl : i = 0 := by omega
                 exact add
  zero i hi := by obtain rfl : i = 0 := by omega
                  exact zero
  β _ _ _ := 0
  comm_mem i hi := absurd hi (by omega)
  comm_eq i hi := absurd hi (by omega)
  smul i hi := absurd hi (by omega)
  span i hi := absurd hi (by omega)

/-! ### The return trip -/

variable {q₀ d N N' c c' s a b : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {κ : ℝ}
  {K J : ℕ → Subgroup (_root_.SuperApproximation.gen Ω)}

/-- Super-approximation from exact covers over `K`, a perfect tower `J` refining the
congruence kernels up to the factor `c'`, and return data. -/
theorem superApprox_of_ret (hv : Valid q₀ Ω) (hK : KFam (moduli q₀) K N')
    (T : GenTower q₀ J N c s a b κ) (hc : c' ∈ moduli q₀)
    (hJ : ∀ q ∈ moduli q₀, ∀ g ∈ J (q * c'), Orig q g) (R : RetData (moduli q₀) K J)
    (hG : CoverGrowth (gens Ω) (moduli q₀) K) : SuperApprox q₀ Ω :=
  let ⟨_, hδ, hM⟩ := T.mult
  superApprox_of_kgrowth hv T.fam hc hJ hδ hM (R.kgrowth hK T.fam hG)

/-- The return trip for an affine model, in the form required by `AffSetupC`. -/
theorem ret_of_aff (M : AffModel q₀ d Ω) (T : GenTower q₀ J N c s a b κ) (hc : c' ∈ moduli q₀)
    (hJ : ∀ q ∈ moduli q₀, ∀ g ∈ J (q * c'), Orig q g) (R : RetData (moduli q₀) M.kA J) :
    CoverGrowth (gens Ω) (moduli q₀) M.kA → SuperApprox q₀ Ω :=
  superApprox_of_ret M.valid M.famA T hc hJ R

/-- The same from `PerfTower'`. -/
theorem ret_of_aff' (M : AffModel q₀ d Ω) (T : PerfTower' q₀ J N c s κ) (hc : c' ∈ moduli q₀)
    (hJ : ∀ q ∈ moduli q₀, ∀ g ∈ J (q * c'), Orig q g) (R : RetData (moduli q₀) M.kA J) :
    CoverGrowth (gens Ω) (moduli q₀) M.kA → SuperApprox q₀ Ω :=
  let ⟨_, hind⟩ := T.indep
  ret_of_aff M (T.toGen hind) hc hJ R

end ProductTheory.Ret
