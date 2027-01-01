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
public import DegreeSixKernel.KernelCore.Br.Cyc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Characters of finite-index subgroups and vanishing of characters on the kernel -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.Br

open Filter Topology

noncomputable section

open KernelCore.Gr.Abs

/-- A character on a subgroup as a homomorphism. -/
def HomOn.toHom {G : Type} [Group G] {H : Subgroup G} {χ : G → I} (h : HomOn H χ) :
    H →* Multiplicative I where
  toFun g := .ofAdd (χ g)
  map_one' := h.one
  map_mul' a b := h a a.2 b b.2

theorem HomOn.finite_image {G : Type} [Group G] {H : Subgroup G} {χ : G → I} (h : HomOn H χ)
    (hf : (Set.range h.toHom).Finite) : (χ '' H).Finite :=
  (hf.image Multiplicative.toAdd).subset (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, rfl⟩)

/-- The embedding `ZMod q → I`. -/
def emb (q : ℕ) (a : ZMod q) : I := a.val • gen q

theorem nsmul_gen_mod {q : ℕ} (hq : 0 < q) (j : ℕ) : (j % q) • gen q = j • gen q := by
  conv_rhs => rw [← Nat.mod_add_div j q]
  rw [add_nsmul, (gen_nsmul_eq_zero hq _).2 (dvd_mul_right _ _), add_zero]

theorem emb_natCast {q : ℕ} [NeZero q] (j : ℕ) : emb q j = j • gen q := by
  rw [emb, ZMod.val_natCast, nsmul_gen_mod (NeZero.pos q)]

theorem emb_add {q : ℕ} [NeZero q] (a b : ZMod q) : emb q (a + b) = emb q a + emb q b := by
  rw [emb, ZMod.val_add, nsmul_gen_mod (NeZero.pos q), add_nsmul]; rfl

theorem emb_inj {q : ℕ} [NeZero q] : Function.Injective (emb q) := by
  have key : ∀ i j : ℕ, i ≤ j → j < q → i • gen q = j • gen q → i = j := fun i j h hj e ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_nsmul, left_eq_add, gen_nsmul_eq_zero (NeZero.pos q)] at e
    rw [Nat.eq_zero_of_dvd_of_lt e (by omega), add_zero]
  intro a b e
  apply ZMod.val_injective
  rcases le_total a.val b.val with h | h
  exacts [key _ _ h b.val_lt e, (key _ _ h a.val_lt e.symm).symm]

open Classical in
/-- The inverse of `emb`. -/
def lg (q : ℕ) (x : I) : ZMod q := if h : ∃ a, emb q a = x then h.choose else 0

theorem emb_lg {q : ℕ} [NeZero q] {x : I} (hx : q • x = 0) : emb q (lg q x) = x := by
  obtain ⟨j, rfl⟩ := exists_nsmul_gen (NeZero.pos q) hx
  have h : ∃ a, emb q a = j • gen q := ⟨j, emb_natCast j⟩
  rw [lg, dite_eq_left h]; exact h.choose_spec

/-- A character with finite image has finite exponent. -/
theorem exists_exp {E : Type} [Group E] {H : Subgroup E} {χ : E → I} (h : HomOn H χ)
    (hf : (χ '' H).Finite) : ∃ n : ℕ, 0 < n ∧ ∀ a ∈ H, n • χ a = 0 := by
  have : Finite h.toHom.range :=
    ((hf.image Multiplicative.ofAdd).subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, ⟨g, g.2, rfl⟩, rfl⟩)
      : (h.toHom.range : Set (Multiplicative I)).Finite)
  refine ⟨Nat.card h.toHom.range, Nat.card_pos, fun a ha ↦ ?_⟩
  exact congrArg (fun x : h.toHom.range ↦ (x : Multiplicative I).toAdd)
    (pow_card_eq_one' (x := (⟨_, ⟨a, ha⟩, rfl⟩ : h.toHom.range)))

/-- Some multiple of a nonzero character of finite exponent has prime exponent. -/
theorem exists_prime_mult {E : Type} [Group E] {H : Subgroup E} {χ : E → I} (h : HomOn H χ)
    {n : ℕ} (hn : 0 < n) (hexp : ∀ a ∈ H, n • χ a = 0) (hne : ∃ a ∈ H, χ a ≠ 0) :
    ∃ k q : ℕ, q.Prime ∧ (∀ a ∈ H, q • k • χ a = 0) ∧ ∃ a ∈ H, k • χ a ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing χ with
  | _ n ih =>
  obtain ⟨a, ha, hne⟩ := hne
  have hn1 : n ≠ 1 := by rintro rfl; exact hne (by simpa using hexp a ha)
  obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  by_cases h0 : ∀ b ∈ H, m • χ b = 0
  · exact ih m (lt_mul_left hm hq.one_lt) h hm h0 ⟨a, ha, hne⟩
  · push Not at h0
    exact ⟨m, q, hq, fun b hb ↦ by rw [smul_smul]; exact hexp b hb, h0⟩

namespace Cov

variable {G A E : Type} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {X : Cov G A E}

/-- The kernel of a continuous character. -/
def kerH {ψ : E → I} (h : ∀ a b, ψ (a * b) = ψ a + ψ b) : Subgroup E :=
  (show HomOn ⊤ ψ from fun a _ b _ ↦ h a b).ker

theorem mem_kerH {ψ : E → I} (h : ∀ a b, ψ (a * b) = ψ a + ψ b) {e : E} :
    e ∈ kerH h ↔ ψ e = 0 := ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

theorem isOpen_kerH (X : Cov G A E) {ψ : E → I} (hc : Continuous ψ) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) :
    IsOpen (kerH h : Set E) := by
  obtain ⟨U, hU, hs⟩ := X.basisE _ ((isOpen_small.preimage hc).mem_nhds (show ‖ψ 1‖ < 1 / 4 by
    rw [(show HomOn ⊤ ψ from fun a _ b _ ↦ h a b).one]; norm_num))
  exact Subgroup.isOpen_mono (fun e he ↦ (mem_kerH h).2
    (eq_zero_of_small_on ψ (fun a _ b _ ↦ h a b) (fun a ha ↦ hs ha) he)) hU

/-- Vanishing of continuous characters on the kernel, from a semilocal statement. -/
theorem inj_of [T2Space A] (Nr : ℕ → Subgroup A) (hNo : ∀ m, IsOpen (Nr m : Set A))
    (hN : ∀ U : Subgroup E, IsOpen (U : Set E) → ⁅(⊤ : Subgroup E), ⊤⁆ ≤ U →
      ∃ m, Nr m ≤ U.map X.θ)
    (hS : ∀ (m q : ℕ), q.Prime → ∀ χ : G → ZMod q,
      (∀ g h, X.d g ∈ Nr m → X.d h ∈ Nr m → χ (g * h) = χ g + χ h) →
      ∃ m', ∀ g, X.d g ∈ Nr m' → χ g = 0) : X.Inj := by
  intro ψ hc h c hcC
  by_contra hne
  have hC : HomOn X.C ψ := fun a _ b _ ↦ h a b
  have hK := isOpen_kerH X hc h
  have hfin : (ψ '' X.C).Finite := by
    obtain ⟨T, hT⟩ := exists_finite_cover X.isCompact_C hK
    refine (T.finite_toSet.image ψ).subset ?_
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨t, ht, htd⟩ := hT d hd
    refine ⟨t, ht, ?_⟩
    have := h t (t⁻¹ * d)
    rw [mul_inv_cancel_left, (mem_kerH h).1 htd, add_zero] at this
    exact this.symm
  obtain ⟨n, hn, hexp⟩ := exists_exp hC hfin
  obtain ⟨k, q, hq, hexp', a, ha, hka⟩ := exists_prime_mult hC hn hexp ⟨c, hcC, hne⟩
  have := Fact.mk hq
  let φ : E → I := fun e ↦ k • ψ e
  have hφ : ∀ a b, φ (a * b) = φ a + φ b := fun a b ↦ by simp only [φ, h, smul_add]
  have hφc : Continuous φ := hc.const_smul k
  let φq : E → I := fun e ↦ q • φ e
  have hφq : ∀ a b, φq (a * b) = φq a + φq b := fun a b ↦ by simp only [φq, hφ, smul_add]
  have hT : HomOn ⊤ φq := fun a _ b _ ↦ hφq a b
  obtain ⟨m, hm⟩ := hN (kerH hφq) (isOpen_kerH X (hφc.const_smul q) hφq)
    (Subgroup.commutator_le.2 fun a _ b _ ↦ (mem_kerH hφq).2 (by
      rw [commutatorElement_def, hφq, hφq, hφq, hT.inv trivial, hT.inv trivial]; abel))

  have hq0 : ∀ e, X.θ e ∈ Nr m → q • φ e = 0 := fun e he ↦ by
    obtain ⟨e', he', hee⟩ := hm he
    have h1 : e * e'⁻¹ ∈ X.C := by simp [hee]
    have := hφq (e * e'⁻¹) e'
    rw [inv_mul_cancel_right, (mem_kerH hφq).1 he', add_zero] at this
    exact this.trans (hexp' _ h1)
  obtain ⟨m', hm'⟩ := hS m q hq (fun g ↦ lg q (φ (X.ι g))) fun g g' hg hg' ↦ emb_inj (by
    rw [emb_add, emb_lg (hq0 _ hg), emb_lg (hq0 _ hg'), map_mul, hφ,
      emb_lg (by rw [smul_add, hq0 _ hg, hq0 _ hg', add_zero])])
  have hopen : IsOpen (((Nr m ⊓ Nr m').comap X.θ : Subgroup E) : Set E) :=
    ((hNo m).inter (hNo m')).preimage X.cont
  refine hka ((mem_kerH hφ).1 (mem_of_dense X.dense hopen
    (Subgroup.isClosed_of_isOpen _ (isOpen_kerH X hφc hφ)) (fun g hg ↦ ?_)
    (show X.θ a ∈ Nr m ⊓ Nr m' by rw [MonoidHom.mem_ker.1 ha]; exact one_mem _)))
  rw [SetLike.mem_coe, mem_kerH, ← emb_lg (hq0 _ hg.1), hm' g hg.2]
  simp [emb]

end Cov

end

end KernelCore.Br
end
