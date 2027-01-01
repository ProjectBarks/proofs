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
public import DegreeSixKernel.LayerExclusion.AB.Extend
public import DegreeSixKernel.LayerExclusion.AB.Decomp
public import DegreeSixKernel.LayerExclusion.AB.Quot
public import DegreeSixKernel.LayerExclusion.AB.Aug
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Extending characters over a product with a pro-`p` factor -/

set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.AB

open LayerExclusion.L

open Module Submodule
open scoped Topology

noncomputable section

/-- An open subgroup `V = Vin · Vout` of `K`, normalized by `K`, where `Vin` lies in a
pro-`p` subgroup `H` of `K` normalized by `K`. -/
structure Spl (X : Ext) [TopologicalSpace X.A] (p : ℕ) where
  K : Subgroup X.A
  V : Subgroup X.A
  Vin : Subgroup X.A
  Vout : Subgroup X.A
  H : Subgroup X.A
  compact : IsCompact (K.comap X.θ : Set X.E)
  isOpen : IsOpen (K.comap X.θ : Set X.E)
  cont : Continuous X.θ
  openMap : IsOpenMap X.θ
  le_K : V ≤ K
  isOpen_V : IsOpen (V : Set X.A)
  norm_V : T.Normalizes K V
  in_le : Vin ≤ V
  out_le : Vout ≤ V
  in_H : Vin ≤ H
  H_le : H ≤ K
  norm_out : T.Normalizes V Vout
  norm_in : T.Normalizes V Vin
  norm_H : T.Normalizes K H
  comm : ∀ a ∈ Vin, ∀ b ∈ Vout, Commute a b
  comm_H : ∀ h ∈ H, ∀ x ∈ V, T.comm h x ∈ Vin
  decomp : ∀ x ∈ V, ∃ a ∈ Vin, a⁻¹ * x ∈ Vout
  basis : ∀ U : Subgroup X.A, IsOpen (U : Set X.A) → ∃ N : Subgroup X.A, (N : Set X.A) ⊆ U ∧
    IsOpen (N : Set X.A) ∧ ∀ x ∈ N, ∃ a ∈ Vin, a ∈ U ∧ a⁻¹ * x ∈ Vout
  pow : ∀ N : Subgroup X.A, IsOpen (N : Set X.A) → ∀ a ∈ H, ∃ j : ℕ, a ^ p ^ j ∈ N

namespace Spl

variable {X : Ext} [TopologicalSpace X.A] {p : ℕ} (S : Spl X p) {l : ℕ}

/-- `θ⁻¹(K)`. -/
abbrev D : Subgroup X.E := S.K.comap X.θ

theorem conj_comap {K B : Subgroup X.A} (hB : T.Normalizes K B) {e x : X.E} (he : X.θ e ∈ K)
    (hx : x ∈ B.comap X.θ) : e * x * e⁻¹ ∈ B.comap X.θ := by
  rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]; exact hB _ he _ hx

theorem ker_le_comap (B : Subgroup X.A) : X.C ≤ B.comap X.θ := fun _ hc => by
  rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hc]; exact one_mem _

theorem inv_mul_mem_comap {B : Subgroup X.A} {q x : X.E} :
    q⁻¹ * x ∈ B.comap X.θ ↔ (X.θ q)⁻¹ * X.θ x ∈ B := by
  rw [Subgroup.mem_comap, map_mul, map_inv]

include S in
theorem isOpen_pre {B : Subgroup X.A} (hB : IsOpen (B : Set X.A)) :
    IsOpen (B.comap X.θ : Set X.E) := hB.preimage S.cont

theorem coprime_pow [Fact l.Prime] (hp : p.Prime) (hpl : (p : ZMod l) ≠ 0) (j : ℕ) :
    (p ^ j).Coprime l :=
  Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Fact.out).2 fun e => hpl (by simp [e]))

variable [Fact l.Prime]

/-- Extend finitely many characters to `θ⁻¹(V)`, all vanishing on one open subgroup
normalized by `θ⁻¹(K)`. -/
theorem exists_ext (hp : p.Prime) (hpl : (p : ZMod l) ≠ 0) {ι : Type} [Finite ι]
    (y : ι → W X l) (hext : ∀ i, y i ∈ extSub l S.Vout)
    (hfix : ∀ i, ∀ a ∈ S.V, repA X l a (y i) = y i) :
    ∃ (O : Subgroup X.E) (F : ι → X.E → ZMod l), O ≤ S.V.comap X.θ ∧ IsOpen (O : Set X.E) ∧
      T.Normalizes S.D O ∧ ∀ i, T.IsChar (S.V.comap X.θ) (F i) ∧ (∀ o ∈ O, F i o = 0) ∧
        ∀ c : X.C, F i c = (y i).1 c := by
  choose φ hφ using hext
  let P := S.V.comap X.θ
  let B := S.Vout.comap X.θ
  let Q := S.Vin.comap X.θ
  have hBP : B ≤ P := Subgroup.comap_mono S.out_le
  have hQP : Q ≤ P := Subgroup.comap_mono S.in_le
  have hPK : P ≤ S.D := Subgroup.comap_mono S.le_K
  have hPo : IsOpen (P : Set X.E) := S.isOpen_pre S.isOpen_V
  choose U hU hUφ using fun i => (hφ i).cont
  have hUo : IsOpen ((P ⊓ ⨅ i, U i : Subgroup X.E) : Set X.E) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact hPo.inter (isOpen_iInter_of_finite hU)
  obtain ⟨O, hOU, -, hO, hOn⟩ := T.exists_core S.compact S.isOpen hUo
  have hOP : O ≤ P := hOU.trans inf_le_left
  obtain ⟨N, -, hN, hNs⟩ := S.basis (O.map X.θ) (S.openMap _ hO)
  let M : Subgroup X.E := O ⊓ Q
  let O' : Subgroup X.E := O ⊓ N.comap X.θ
  have hsplit : ∀ o ∈ O', ∃ q ∈ M, q⁻¹ * o ∈ B := fun o ho => by
    obtain ⟨_, ha, ⟨q, hq, rfl⟩, hao⟩ := hNs _ ho.2
    exact ⟨q, ⟨hq, ha⟩, inv_mul_mem_comap.2 hao⟩
  have hO' : O' ≤ M ⊔ B := fun o ho => by
    obtain ⟨q, hq, hb⟩ := hsplit o ho
    simpa using mul_mem (Subgroup.mem_sup_left hq) (Subgroup.mem_sup_right hb)
  have hO'o : IsOpen (O' : Set X.E) := hO.inter (S.isOpen_pre hN)
  have Dc : T.Decomp l X.C B Q M P :=
    { le_C := ker_le_comap _, le_B := hBP, le_Q := hQP, le_M := inf_le_right
      norm_B := fun x hx b hb => conj_comap S.norm_out hx hb
      norm_M := fun x hx q hq => ⟨hOn x (hPK hx) q hq.1, conj_comap S.norm_in hx hq.2⟩
      decomp := fun x hx => by
        obtain ⟨a, ha, hao⟩ := S.decomp _ hx
        obtain ⟨q, rfl⟩ := X.surjective_θ a
        exact ⟨q, ha, q⁻¹ * x, inv_mul_mem_comap.2 hao, mul_inv_cancel_left _ _⟩
      comm_mem := fun q hq b hb => by
        rw [MonoidHom.mem_ker]
        have := T.comm_eq_one (S.comm _ hq _ hb)
        simpa [T.comm] using this
      finite := mt (Subgroup.relIndex_eq_zero_of_le_left hO')
        (mt (Subgroup.relIndex_eq_zero_of_le_right hPK)
          (T.relIndex_ne_zero_of_isOpen S.compact hO'o))
      coprime := fun q hq => by
        obtain ⟨j, hj⟩ := S.pow N hN _ (S.in_H hq)
        obtain ⟨a, ha, ⟨o, ho, rfl⟩, hao⟩ := hNs _ hj
        refine ⟨_, coprime_pow hp hpl j, ?_⟩
        have hb : o⁻¹ * q ^ p ^ j ∈ B := inv_mul_mem_comap.2 (by rwa [map_pow])
        simpa using mul_mem (Subgroup.mem_sup_left (show o ∈ M from ⟨ho, ha⟩))
          (Subgroup.mem_sup_right hb) }
  have hφO : ∀ i, ∀ o ∈ O, o ∈ B → φ i o = 0 := fun i o ho hb =>
    hUφ i o (Subgroup.mem_iInf.1 (hOU ho).2 i) hb
  have hφc : ∀ i, T.IsChar B (φ i) := fun i a ha b hb => (hφ i).mul a b ha hb
  have hφf : ∀ i, ∀ x ∈ P, ∀ c ∈ X.C, φ i (x * c * x⁻¹) = φ i c := fun i x hx c hc =>
    ((hφ i).eq (X.cj x ⟨c, hc⟩)).trans ((fixes_of_mem_stab (hfix i _ hx) ⟨c, hc⟩).trans
      ((hφ i).eq ⟨c, hc⟩).symm)
  choose F hF hFB hFM using fun i =>
    Dc.exists_extend (hφc i) (hφf i) fun o ho => hφO i o ho.1
  obtain ⟨O'', hle, -, hO'', hOn''⟩ := T.exists_core S.compact S.isOpen hO'o
  refine ⟨O'', F, fun o ho => hOP (hle ho).1, hO'', hOn'', fun i => ⟨hF i, fun o ho => ?_,
    fun c => (hFB i _ (ker_le_comap _ c.2)).trans ((hφ i).eq c)⟩⟩
  obtain ⟨q, hq, hb⟩ := hsplit o (hle ho)
  rw [← mul_inv_cancel_left q o, hF i q (hOP hq.1) _ (hBP hb), hFM i q hq, hFB i _ hb,
    hφO i _ (mul_mem (inv_mem hq.1) (hle ho).1) hb, add_zero]

end Spl

end

end LayerExclusion.AB
end
