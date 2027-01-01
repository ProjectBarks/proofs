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
public import DegreeSixKernel.LayerExclusion.AB.TChar
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Extending characters across a coprime extension

This replaces the splitting `P = B × R_{Qv} × R^{Qv}` in the proof of Proposition 21.
A character of `D ≤ P` that is invariant under conjugation by `P` extends to `P` when the
index `[P : D]` is finite and prime to `l`, by the transfer. In the application `D = M B`,
where `B` is the preimage of the part of `K(lev)` outside `Qv` and `M` is a subgroup of
finite index in the preimage of the part inside `Qv`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.AB.T

open Subgroup

variable {G : Type*} [Group G] {l : ℕ}

/-- `P` normalizes `H`. -/
def Normalizes (P H : Subgroup G) : Prop := ∀ x ∈ P, ∀ h ∈ H, x * h * x⁻¹ ∈ H

theorem Normalizes.inv {P H : Subgroup G} (hN : Normalizes P H) {x h : G} (hx : x ∈ P)
    (hh : h ∈ H) : x⁻¹ * h * x ∈ H := by
  simpa using hN _ (P.inv_mem hx) h hh

theorem cast_ne_zero_of_coprime [Fact l.Prime] {n : ℕ} (hn : n.Coprime l) : (n : ZMod l) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hn.symm

/-- **Extension by transfer.** An invariant character of a normal subgroup of finite index
prime to `l` extends. -/
theorem exists_extend_of_coprime [Fact l.Prime] {D P : Subgroup G} (hDP : D ≤ P)
    (hN : Normalizes P D) (hcop : (D.relIndex P).Coprime l) {f : G → ZMod l}
    (hf : IsChar D f) (hinv : ∀ x ∈ P, ∀ d ∈ D, f (x * d * x⁻¹) = f d) :
    ∃ F : G → ZMod l, IsChar P F ∧ ∀ d ∈ D, F d = f d := by
  classical
  set n := D.relIndex P with hn
  have hn0 : (n : ZMod l) ≠ 0 := cast_ne_zero_of_coprime hcop
  let D' : Subgroup P := D.subgroupOf P
  have hidx : D'.index = n := rfl
  have : D'.FiniteIndex := ⟨fun h => hn0 (by rw [← hidx, h]; simp)⟩
  have : Fintype (P ⧸ D') := Fintype.ofFinite _
  let r : P ⧸ D' → G := fun q => q.out
  have hr : ∀ q, r q ∈ P := fun q => q.out.2
  let c : P → P ⧸ D' → G := fun x q => (r (x • q))⁻¹ * (x * r q)
  have hc : ∀ x q, c x q ∈ D := fun x q => by
    have h : ((x • q).out : P ⧸ D') = ((x * q.out : P) : P ⧸ D') := by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    exact (QuotientGroup.eq (s := D')).1 h
  let T : P → ZMod l := fun x => ∑ q, f (c x q)
  have hTmul : ∀ x y, T (x * y) = T x + T y := fun x y => by
    have e : ∀ q, c (x * y) q = c x (y • q) * c y q := fun q => by
      simp only [c, mul_smul, coe_mul]; group
    simp only [T, e, fun q => hf _ (hc x (y • q)) _ (hc y q), Finset.sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv (MulAction.toPerm y) _ (fun q => f (c x q)) fun _ => rfl
  have hTD : ∀ x : P, (x : G) ∈ D → T x = n * f x := fun x hx => by
    have hfix : ∀ q : P ⧸ D', x • q = q := fun q => by
      induction q using QuotientGroup.induction_on with
      | H y =>
        change ((x * y : P) : P ⧸ D') = y
        rw [QuotientGroup.eq]
        change ((x * y)⁻¹ * y : G) ∈ D
        simpa [mul_assoc] using hN.inv y.2 (D.inv_mem hx)
    have e : ∀ q, f (c x q) = f x := fun q => by
      simp only [c, hfix]
      have := hinv _ (P.inv_mem (hr q)) _ hx
      rw [inv_inv] at this
      rwa [← mul_assoc]
    simp only [T, e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card]; rfl
  refine ⟨fun x => if hx : x ∈ P then (n : ZMod l)⁻¹ * T ⟨x, hx⟩ else 0, ?_, ?_⟩
  · intro x hx y hy
    simp only [hx, hy, P.mul_mem hx hy, dite_true]
    rw [show (⟨x * y, _⟩ : P) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, hTmul, mul_add]
  · intro d hd
    simp only [hDP hd, dite_true]
    rw [hTD _ hd, inv_mul_cancel_left₀ hn0]

/-- The product `M B` of two subgroups, when `M` normalizes `B`. -/
def prodSub (M B : Subgroup G) (h : Normalizes M B) : Subgroup G where
  carrier := {x | ∃ m ∈ M, ∃ b ∈ B, m * b = x}
  one_mem' := ⟨1, M.one_mem, 1, B.one_mem, mul_one 1⟩
  mul_mem' := by
    rintro _ _ ⟨m, hm, b, hb, rfl⟩ ⟨m', hm', b', hb', rfl⟩
    exact ⟨m * m', M.mul_mem hm hm', m'⁻¹ * b * m' * b', B.mul_mem (h.inv hm' hb) hb', by group⟩
  inv_mem' := by
    rintro _ ⟨m, hm, b, hb, rfl⟩
    exact ⟨m⁻¹, M.inv_mem hm, m * b⁻¹ * m⁻¹, h m hm _ (B.inv_mem hb), by group⟩

theorem left_le_prodSub {M B : Subgroup G} (h : Normalizes M B) : M ≤ prodSub M B h :=
  fun m hm => ⟨m, hm, 1, B.one_mem, mul_one m⟩

theorem right_le_prodSub {M B : Subgroup G} (h : Normalizes M B) : B ≤ prodSub M B h :=
  fun b hb => ⟨1, M.one_mem, b, hb, one_mul b⟩

theorem prodSub_le {M B P : Subgroup G} (h : Normalizes M B) (hM : M ≤ P) (hB : B ≤ P) :
    prodSub M B h ≤ P := by
  rintro _ ⟨m, hm, b, hb, rfl⟩
  exact P.mul_mem (hM hm) (hB hb)

/-- An invariant character of `B` vanishing on `M ∩ B` extends to a character of `P`
vanishing on `M`, when `[P : M B]` is finite and prime to `l`. -/
theorem exists_extend_prod [Fact l.Prime] {B M P : Subgroup G} {f : G → ZMod l}
    (le_B : B ≤ P) (le_M : M ≤ P) (norm_B : Normalizes P B) (norm_M : Normalizes P M)
    (char : IsChar B f) (vanish : ∀ m ∈ M, m ∈ B → f m = 0)
    (coprime : ((prodSub M B fun x hx => norm_B x (le_M hx)).relIndex P).Coprime l)
    (fixed_B : ∀ {x b : G}, x ∈ P → b ∈ B → f (x * b * x⁻¹) = f b) :
    ∃ F : G → ZMod l, IsChar P F ∧ (∀ b ∈ B, F b = f b) ∧ ∀ m ∈ M, F m = 0 := by
  classical
  have hMB : Normalizes M B := fun x hx => norm_B x (le_M hx)
  have hwd : ∀ {m m' b b'}, m ∈ M → m' ∈ M → b ∈ B → b' ∈ B → m * b = m' * b' → f b = f b' := by
    intro m m' b b' hm hm' hb hb' he
    have e : m'⁻¹ * m = b' * b⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he]; group
    have := vanish _ (M.mul_mem (M.inv_mem hm') hm) (e ▸ B.mul_mem hb' (B.inv_mem hb))
    rw [e, char _ hb' _ (B.inv_mem hb), char.inv hb, add_neg_eq_zero] at this
    exact this.symm
  let g : G → ZMod l := fun x =>
    if h : ∃ b ∈ B, ∃ m ∈ M, m * b = x then f h.choose else 0
  have hg : ∀ {m b}, m ∈ M → b ∈ B → g (m * b) = f b := fun {m b} hm hb => by
    have h : ∃ b' ∈ B, ∃ m' ∈ M, m' * b' = m * b := ⟨b, hb, m, hm, rfl⟩
    obtain ⟨hb', m', hm', he⟩ := h.choose_spec
    simp only [g, h, dite_true]
    exact hwd hm' hm hb' hb he
  have hgc : IsChar (prodSub M B hMB) g := by
    rintro _ ⟨m, hm, b, hb, rfl⟩ _ ⟨m', hm', b', hb', rfl⟩
    have hc := norm_B.inv (le_M hm') hb
    rw [show m * b * (m' * b') = m * m' * (m'⁻¹ * b * m' * b') by group,
      hg (M.mul_mem hm hm') (B.mul_mem hc hb'), hg hm hb, hg hm' hb', char _ hc _ hb']
    have := fixed_B (P.inv_mem (le_M hm')) hb
    rw [inv_inv] at this
    rw [this]
  have hsplit : ∀ {x m b : G},
      x * (m * b) * x⁻¹ = x * m * x⁻¹ * (x * b * x⁻¹) := by intros; group
  obtain ⟨F, hF, hFg⟩ := exists_extend_of_coprime (prodSub_le _ le_M le_B)
    (by
      rintro x hx _ ⟨m, hm, b, hb, rfl⟩
      exact ⟨_, norm_M x hx m hm, _, norm_B x hx b hb, hsplit.symm⟩) coprime hgc
    (by
      rintro x hx _ ⟨m, hm, b, hb, rfl⟩
      rw [hsplit, hg (norm_M x hx m hm) (norm_B x hx b hb), hg hm hb,
        fixed_B hx hb])
  refine ⟨F, hF, fun b hb => ?_, fun m hm => ?_⟩
  · rw [hFg b (right_le_prodSub _ hb)]
    simpa using hg M.one_mem hb
  · rw [hFg m (left_le_prodSub _ hm)]
    simpa [char.one] using hg hm B.one_mem

end LayerExclusion.AB.T
end
