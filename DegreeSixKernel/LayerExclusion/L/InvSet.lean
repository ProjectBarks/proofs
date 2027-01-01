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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The invariant set of Section 10 and Lemma 24

For a homomorphism `q : Q →* P` of finite groups and `c : Q`, `commSet q c g h` is the set `S(g,h)` of elements `x` over `g` such that `[x, c]` commutes with some element over `h`, and `invSet q c ε` is the union of the small ones.
-/

namespace LayerExclusion.L

open Finset
set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

/-- The commutator `[x, c] = x c x⁻¹ c⁻¹`. -/
def cm {Q : Type*} [Group Q] (x c : Q) : Q := x * c * x⁻¹ * c⁻¹

variable {Q P : Type*} [Group Q] [Group P] (q : Q →* P) (c : Q)

/-- `S(g,h)`: elements `x` over `g` such that `[x, c]` commutes with some element over `h`. -/
def commSet (g h : P) : Set Q := {x | q x = g ∧ ∃ y, q y = h ∧ Commute (cm x c) y}

/-- `Inv(ε)`. -/
def invSet (ε : ℝ) : Set Q :=
  {x | ∃ g h, (Nat.card (commSet q c g h) : ℝ) ≤ ε * Nat.card q.ker ∧ x ∈ commSet q c g h}

theorem mem_invSet {ε : ℝ} {x s : Q} (hts : Commute (cm x c) s)
    (h : (Nat.card (commSet q c (q x) (q s)) : ℝ) ≤ ε * Nat.card q.ker) : x ∈ invSet q c ε :=
  ⟨q x, q s, h, rfl, s, rfl, hts⟩

/-- `|Inv(ε)| ≤ |P|² ε |B|`. -/
theorem card_invSet_le [Finite Q] [Finite P] {ε : ℝ} (hε : 0 ≤ ε) :
    (Nat.card (invSet q c ε) : ℝ) ≤ (Nat.card P : ℝ) ^ 2 * (ε * Nat.card q.ker) := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite P
  let U : P × P → Finset Q := fun gh =>
    if (Nat.card (commSet q c gh.1 gh.2) : ℝ) ≤ ε * Nat.card q.ker then
      univ.filter (· ∈ commSet q c gh.1 gh.2) else ∅
  have hU : ∀ gh, ((U gh).card : ℝ) ≤ ε * Nat.card q.ker := fun gh => by
    simp only [U]; split_ifs with h
    · rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    · simp only [card_empty, CharP.cast_eq_zero]; positivity
  have hsub : invSet q c ε ⊆ (univ.biUnion U : Finset Q) := by
    rintro x ⟨g, h, hle, hx⟩
    simp only [coe_biUnion, coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, mem_coe]
    exact ⟨(g, h), by simp only [U, hle, ite_true, mem_filter, mem_univ, true_and]; exact hx⟩
  have h1 : Nat.card (invSet q c ε) ≤ ∑ gh, (U gh).card := by
    refine (Nat.card_mono (finite_toSet _) hsub).trans ?_
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact card_biUnion_le
  calc (Nat.card (invSet q c ε) : ℝ) ≤ ∑ gh, ((U gh).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _gh : P × P, ε * Nat.card q.ker := sum_le_sum fun gh _ => hU gh
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card (α := P),
      Fintype.card_prod]; push_cast; ring

/-- `S(g,h)` is carried along by conjugation with an element commuting with `c`. -/
theorem card_commSet_conj {k : Q} (hk : Commute k c) (g h : P) :
    Nat.card (commSet q c (q k * g * (q k)⁻¹) (q k * h * (q k)⁻¹)) =
      Nat.card (commSet q c g h) := by
  have hcm : ∀ m x : Q, Commute m c → cm (m * x * m⁻¹) c = m * cm x c * m⁻¹ := by
    intro m x hm
    have e1 : m⁻¹ * c = c * m⁻¹ := hm.inv_left.eq
    have e2 : m⁻¹ * c⁻¹ = c⁻¹ * m⁻¹ := hm.inv_left.inv_right.eq
    calc cm (m * x * m⁻¹) c = m * x * (m⁻¹ * c) * m * x⁻¹ * (m⁻¹ * c⁻¹) := by
          simp only [cm]; group
      _ = m * x * (c * m⁻¹) * m * x⁻¹ * (c⁻¹ * m⁻¹) := by rw [e1, e2]
      _ = _ := by simp only [cm]; group
  refine Nat.card_congr ((MulAut.conj k⁻¹).toEquiv.subtypeEquiv fun x => ?_)
  change _ ↔ k⁻¹ * x * k⁻¹⁻¹ ∈ commSet q c g h
  simp only [commSet, Set.mem_ofPred_eq]
  rw [hcm _ _ hk.inv_left]
  simp only [inv_inv, map_mul, map_inv]
  have e : ∀ a b : P, (q k)⁻¹ * a * q k = b ↔ a = q k * b * (q k)⁻¹ := fun a b => by
    constructor <;> rintro rfl <;> group
  rw [e]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, hy, hc⟩
    refine ⟨k⁻¹ * y * k, by rw [map_mul, map_mul, map_inv, e, hy], ?_⟩
    simpa using hc.conj k⁻¹
  · rintro ⟨y, hy, hc⟩
    refine ⟨k * y * k⁻¹, by rw [map_mul, map_mul, map_inv, hy], ?_⟩
    have := hc.conj k
    convert this using 1; group

/-! ## Lemma 24 -/

section Abelian

variable {q c} {B : Type*} [AddCommGroup B] (ι : Multiplicative B →* Q)

/-- Conjugation by `x` acts on `B` through `f`. -/
def ActsBy (x : Q) (f : B →+ B) : Prop :=
  ∀ b : B, x * ι (.ofAdd b) = ι (.ofAdd (f b)) * x

/-- The image of `f - 1`. -/
def diffIm (f : B →+ B) : AddSubgroup B := (f - AddMonoidHom.id B).range

/-- The homomorphism `B → B / (f - 1) B` induced by `(g - 1)(1 - h)`. -/
def induced (f g h : B →+ B) : B →+ B ⧸ diffIm f :=
  (QuotientAddGroup.mk' (diffIm f)).comp ((g - AddMonoidHom.id B).comp (AddMonoidHom.id B - h))

theorem ActsBy.cm_mul {x₀ : Q} {f h : B →+ B} (hf : ActsBy ι (cm x₀ c) f) (hh : ActsBy ι c h)
    (a : B) : cm (ι (.ofAdd a) * x₀) c = ι (.ofAdd (a - f (h a))) * cm x₀ c := by
  have e1 : cm (ι (.ofAdd a) * x₀) c =
      ι (.ofAdd a) * (cm x₀ c * (c * ι (.ofAdd (-a)))) * c⁻¹ := by
    rw [ofAdd_neg, map_inv]; simp only [cm]; group
  rw [e1, hh, ← mul_assoc (cm x₀ c), hf, sub_eq_add_neg, ofAdd_add, map_mul, map_neg, map_neg]
  group

/-- **Lemma 24**, in the kernel. -/
theorem card_commSet_le_ker [Finite B] (hι : Function.Injective ι) (hr : ι.range = q.ker)
    {x₀ y₀ : Q} {f g h : B →+ B} (hf : ActsBy ι (cm x₀ c) f) (hg : ActsBy ι y₀ g)
    (hh : ActsBy ι c h) (hgf : ∀ b, g (f b) = f (g b)) :
    Nat.card (commSet q c (q x₀) (q y₀)) ≤ Nat.card (induced f g h).ker := by
  have hlift : ∀ {z x : Q}, q x = q z → ∃ a : B, ι (.ofAdd a) * z = x := fun {z x} h => by
    have : x * z⁻¹ ∈ ι.range := by rw [hr, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    obtain ⟨a, ha⟩ := this
    exact ⟨a.toAdd, by rw [ofAdd_toAdd, ha, inv_mul_cancel_right]⟩
  set t₀ := cm x₀ c
  have key : ∀ a d : B, Commute (ι (.ofAdd a) * t₀) (ι (.ofAdd d) * y₀) →
      ι (.ofAdd (a + f d - (d + g a))) = y₀ * t₀ * (t₀ * y₀)⁻¹ := fun a d h => by
    have e1 : ι (.ofAdd a) * t₀ * (ι (.ofAdd d) * y₀) = ι (.ofAdd (a + f d)) * (t₀ * y₀) := by
      rw [ofAdd_add, map_mul, mul_assoc, ← mul_assoc t₀, hf]; simp only [mul_assoc]
    have e2 : ι (.ofAdd d) * y₀ * (ι (.ofAdd a) * t₀) = ι (.ofAdd (d + g a)) * (y₀ * t₀) := by
      rw [ofAdd_add, map_mul, mul_assoc, ← mul_assoc y₀, hg]; simp only [mul_assoc]
    have e3 := h.eq
    rw [e1, e2] at e3
    rw [eq_mul_inv_iff_mul_eq, sub_eq_neg_add, ofAdd_add, ofAdd_neg, map_mul, map_inv,
      mul_assoc, e3, inv_mul_cancel_left]
  have key2 : ∀ a : B, ∀ x : commSet q c (q x₀) (q y₀), ι (.ofAdd a) * x₀ = x →
      ∃ d : B, ι (.ofAdd ((a - f (h a)) + f d - (d + g (a - f (h a))))) =
        y₀ * t₀ * (t₀ * y₀)⁻¹ := by
    rintro a ⟨x, -, y, hy, hc⟩ rfl
    obtain ⟨d, rfl⟩ := hlift hy
    rw [ActsBy.cm_mul ι hf hh] at hc
    exact ⟨d, key _ d hc⟩
  have hind : ∀ a d : B, induced f g h a =
      -(((a - f (h a)) + f d - (d + g (a - f (h a))) : B) : B ⧸ diffIm f) := by
    intro a d
    change ((g (a - h a) - (a - h a) : B) : B ⧸ diffIm f) = _
    rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
    refine ⟨-d + (h a - g (h a)), ?_⟩
    change f (-d + (h a - g (h a))) - (-d + (h a - g (h a))) = _
    simp only [map_add, map_sub, map_neg, hgf]
    abel
  rcases isEmpty_or_nonempty (commSet q c (q x₀) (q y₀)) with hE | ⟨⟨x₁⟩⟩
  · simp
  choose A hA using fun x : commSet q c (q x₀) (q y₀) => hlift x.2.1
  have hsame : ∀ x, induced f g h (A x) = induced f g h (A x₁) := fun x => by
    obtain ⟨d, hd⟩ := key2 _ x (hA x)
    obtain ⟨d₁, hd₁⟩ := key2 _ x₁ (hA x₁)
    rw [hind _ d, hind _ d₁, Multiplicative.ofAdd.injective (hι (hd.trans hd₁.symm))]
  refine Nat.card_le_card_of_injective
    (fun x => ⟨A x - A x₁, by rw [AddMonoidHom.mem_ker, map_sub, hsame, sub_self]⟩)
    fun x y h => Subtype.ext ?_
  have : A x = A y := sub_left_injective (congrArg Subtype.val h)
  rw [← hA x, ← hA y, this]

/-- `|ker φ| * |im φ| = |B|`. -/
theorem card_ker_mul_card_range {C : Type*} [AddCommGroup C] (φ : B →+ C) :
    Nat.card φ.ker * Nat.card φ.range = Nat.card B := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]
  rw [mul_comm]; exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker).symm

/-- **Lemma 24.** `|S(g,h)| · |im (B → B/(t-1)B)| ≤ |B|`. -/
theorem card_commSet_mul_le [Finite B] (hι : Function.Injective ι) (hr : ι.range = q.ker)
    {x₀ y₀ : Q} {f g h : B →+ B} (hf : ActsBy ι (cm x₀ c) f) (hg : ActsBy ι y₀ g)
    (hh : ActsBy ι c h) (hgf : ∀ b, g (f b) = f (g b)) :
    Nat.card (commSet q c (q x₀) (q y₀)) * Nat.card (induced f g h).range ≤ Nat.card B :=
  (Nat.mul_le_mul_right _ (card_commSet_le_ker ι hι hr hf hg hh hgf)).trans_eq
    (card_ker_mul_card_range _)

end Abelian

/-! ### Duality -/

section Dual

variable {l : ℕ} [Fact l.Prime] {B : Type*} [AddCommGroup B] [Module (ZMod l) B] [Finite B]

/-- The image of `f - 1` as a subspace. -/
def diffSub (f : B →ₗ[ZMod l] B) : Submodule (ZMod l) B := LinearMap.range (f - LinearMap.id)

/-- The fixed vectors `Y^g` of the dual action. -/
def dualFix (f : B →ₗ[ZMod l] B) : Submodule (ZMod l) (Module.Dual (ZMod l) B) :=
  (diffSub f).dualAnnihilator

theorem mem_dualFix {f : B →ₗ[ZMod l] B} {φ : Module.Dual (ZMod l) B} :
    φ ∈ dualFix f ↔ ∀ b, φ (f b) = φ b := by
  rw [dualFix, Submodule.mem_dualAnnihilator]
  constructor
  · intro h b
    simpa [sub_eq_zero] using h _ ⟨b, rfl⟩
  · rintro h _ ⟨b, rfl⟩
    simp [h b]

/-- The rank of `(h - 1)(g - 1)` on `Y^f`, for the dual action. -/
noncomputable def dualRank (f g h : B →ₗ[ZMod l] B) : ℕ :=
  Module.finrank (ZMod l)
    ((dualFix f).map ((g - LinearMap.id) ∘ₗ (LinearMap.id - h)).dualMap)

theorem dualRank_le (f g h : B →ₗ[ZMod l] B) :
    dualRank f g h ≤ Module.finrank (ZMod l)
      (LinearMap.range ((diffSub f).mkQ ∘ₗ ((g - LinearMap.id) ∘ₗ (LinearMap.id - h)))) := by
  set ψ := (diffSub f).mkQ ∘ₗ ((g - LinearMap.id) ∘ₗ (LinearMap.id - h))
  rw [dualRank, ← LinearMap.finrank_range_dualMap_eq_finrank_range ψ]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨φ, hφ, rfl⟩
  refine ⟨(diffSub f).liftQ φ fun b hb => (Submodule.mem_dualAnnihilator _).1 hφ b hb, ?_⟩
  rfl

/-- **Lemma 24** in the form of the text: `|S(g,h)| l^rank ≤ |B|`. -/
theorem card_commSet_mul_pow_le (ι : Multiplicative B →* Q) (hι : Function.Injective ι)
    (hr : ι.range = q.ker) {x₀ y₀ : Q} {f g h : B →ₗ[ZMod l] B}
    (hf : ActsBy ι (cm x₀ c) f.toAddMonoidHom) (hg : ActsBy ι y₀ g.toAddMonoidHom)
    (hh : ActsBy ι c h.toAddMonoidHom) (hgf : ∀ b, g (f b) = f (g b)) :
    Nat.card (commSet q c (q x₀) (q y₀)) * l ^ dualRank f g h ≤ Nat.card B := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) (card_commSet_mul_le ι hι hr hf hg hh hgf)
  set ψ := (diffSub f).mkQ ∘ₗ ((g - LinearMap.id) ∘ₗ (LinearMap.id - h))
  have h1 : Nat.card (LinearMap.range ψ) = l ^ Module.finrank (ZMod l) (LinearMap.range ψ) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod l), Nat.card_zmod]
  refine (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (dualRank_le f g h)).trans ?_
  rw [← h1]
  have hd : (diffSub f).toAddSubgroup = diffIm f.toAddMonoidHom := rfl
  let e := QuotientAddGroup.quotientAddEquivOfEq hd
  refine Nat.card_le_card_of_injective (fun z => ⟨e z.1, ?_⟩) fun z w h => ?_
  · obtain ⟨_, b, rfl⟩ := z; exact ⟨b, rfl⟩
  · exact Subtype.ext (e.injective (congrArg Subtype.val h))

end Dual

end LayerExclusion.L
end
