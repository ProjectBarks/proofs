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

public import ThinPart.LieArith.CvFix
public import ThinPart.LieArith.Descent

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # The pre-cover over the algebraic closure -/

open Shared.Tr (Fund IsTr xg g0_ind exists_cover_transfer hom_unique)

/-- Two elements whose powers differ by elements of a fixed finite set have equal powers. -/
theorem exists_pow_eq {G : Type} [Group G] {Z : Set G} (hZ : Z.Finite) :
    ∃ N : ℕ, 0 < N ∧ ∀ a b : G, (∀ n : ℕ, (a ^ n)⁻¹ * b ^ n ∈ Z) → a ^ N = b ^ N := by
  have := hZ.to_subtype
  refine ⟨(Nat.card Z).factorial, Nat.factorial_pos _, fun a b h => ?_⟩
  have key : ∀ i j : ℕ, i < j → j ≤ Nat.card Z → (a ^ i)⁻¹ * b ^ i = (a ^ j)⁻¹ * b ^ j →
      a ^ (Nat.card Z).factorial = b ^ (Nat.card Z).factorial := fun i j hij hj e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have e' : a ^ (d + 1) = b ^ (d + 1) := by
      rw [_root_.add_assoc, add_comm i, pow_add b _ i, pow_add a _ i] at e
      have aux : ∀ p q r s : G, q⁻¹ * p = (s * q)⁻¹ * (r * p) → s = r := fun p q r s e => by
        have : q⁻¹ * (s⁻¹ * r) * p = q⁻¹ * 1 * p := by rw [mul_one, e]; group
        exact inv_mul_eq_one.1 (mul_left_cancel (mul_right_cancel this))
      exact aux _ _ _ _ e
    obtain ⟨t, ht⟩ := Nat.dvd_factorial (Nat.succ_pos d) (show d + 1 ≤ Nat.card Z by omega)
    rw [ht, pow_mul, pow_mul, e']
  have := Fintype.ofFinite Z
  obtain ⟨i, j, hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Nat.card Z + 1) => (⟨_, h i⟩ : Z)) (by simp [Nat.card_eq_fintype_card])
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with l | l
  exacts [key _ _ l (Nat.le_of_lt_succ j.2) (congrArg Subtype.val e),
    key _ _ l (Nat.le_of_lt_succ i.2) (congrArg Subtype.val e).symm]

theorem index_le_of_lab {G Q : Type} [Group G] [Finite Q] (H : Subgroup G) (f : G → Q)
    (h : ∀ g g', f g = f g' → g⁻¹ * g' ∈ H) : H.index ≠ 0 ∧ H.index ≤ Nat.card Q := by
  have hinj : Function.Injective fun q : G ⧸ H => f q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (h _ _ e)
  have := Finite.of_injective _ hinj
  rw [Subgroup.index_eq_card]
  exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective _ hinj⟩

theorem Iso.ad_eq {F : Type} [Field F] {D : ℕ} {c c' : Bracket D F} {C : (Mat D F)ˣ}
    (h : Iso c c' C) (x : Vec D F) : ad c' ((C : Mat D F) *ᵥ x) = cju C (ad c x) :=
  ((cju_eq_iff _).2 (mat_ext' fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mulVec, ad_mulVec]; exact h _ _)).symm

/-- Conjugation by an isomorphism carries automorphisms to automorphisms. -/
theorem Iso.conj_mem {F : Type} [Field F] {D : ℕ} {c c' : Bracket D F} {C a : (Mat D F)ˣ}
    (h : Iso c c' C) (ha : a ∈ autGroup c) : C * a * C⁻¹ ∈ autGroup c' :=
  show Iso c' c' ((C * a * C⁻¹ : (Mat D F)ˣ) : Mat D F) by
    rw [mul_assoc]; exact h.mul (Iso.mul (c' := c) (C := (a : Mat D F)) ha h.inv)

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F} {Q : Coef X F}
  {M : Submonoid (Mat X.n F)}

/-- The kernel of the adjoint action has at most `zk ^ r` elements. -/
theorem Coef.Ok.exists_ker (hQ : Coef.Ok P Q M) (hS : Sgn X.S) :
    ∃ K : Finset P.G0, K.card ≤ zk X.S ^ X.S.r ∧ ∀ g : P.G0, (g : Pr X F).2 = 1 → g ∈ K := by
  classical
  have : NeZero (zk X.S) := ⟨(zk_pos _).ne'⟩
  let f : (Fin X.S.r → rootsOfUnity (zk X.S) F) → P.G0 := fun z =>
    ⟨P.T fun i => z i, T_mem0 _⟩
  have := Fintype.ofFinite (rootsOfUnity (zk X.S) F)
  refine ⟨univ.image f, card_image_le.trans ?_, fun g hg => ?_⟩
  · rw [card_univ, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin]
    exact Nat.pow_le_pow_left (card_rootsOfUnity F _) _
  · obtain ⟨z, e⟩ := hQ.mem_T_of_ker hS g.2 hg
    rw [e, T_snd, ← map_one P.R.T] at hg
    have hz := pow_zk (P.R.T_injective hg)
    exact mem_image.2 ⟨fun i => ⟨z i, (mem_rootsOfUnity _ _).2
      (congrFun hz i)⟩, mem_univ _, Subtype.ext e.symm⟩

variable [IsAlgClosed F]

theorem T_mem_A0 (z : Fin X.S.r → Fˣ) : P.R.T z ∈ P.A0 := by
  have : ∀ i, ∃ w : Fˣ, w ^ zk X.S = z i := fun i => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z i : F) (zk_pos X.S)
    exact ⟨Units.mk0 w fun e => (z i).ne_zero (by rw [← hw, e, zero_pow (zk_pos _).ne']),
      Units.ext (by simpa using hw)⟩
  choose w hw using this
  rw [show z = w ^ zk X.S from funext fun i => (hw i).symm, map_pow]
  exact T_pow_mem w

/-- The adjoint image of `G0` has index at most `m!` in the automorphisms. -/
theorem exists_label : ∃ f : autGroup P.c → Equiv.Perm (Fin X.S.m),
    ∀ a b, f a = f b → (a : (Mat X.D F)ˣ)⁻¹ * b ∈ P.A0 := by
  choose u hu hn using fun a : autGroup P.c => exists_nc (P := P) a.2
  refine ⟨fun a => (hn a).tr.perm, fun a b e => ?_⟩
  have h1 := (hn a).pm.inv.mul (hn b).pm
  simp only at e
  rw [e, inv_mul_cancel] at h1
  obtain ⟨z, hz⟩ : (u a * a)⁻¹ * (u b * b) ∈ P.R.T.range := h1.mem_T
  have h2 : (u a * a)⁻¹ * (u b * b) ∈ P.A0 := hz ▸ T_mem_A0 z
  have h3 := (Subgroup.mem_normalizer_iff.1 (A0_norm (P := P) (inv_mem a.2)) _).1
    (mul_mem (inv_mem (hu a)) (hu b))
  rw [← Subgroup.mul_mem_cancel_left _ h3]
  convert h2 using 1; group

end Rep

/-! ### Transfer and Galois action -/

section Gal
variable {X : Dat} {k : Type} [Field k] [CharZero k] {m : ℕ} {c : Bracket X.D k}
  {ρ : Vec X.D k →ₗ[k] Mat m k} {P : Rep X (AlgebraicClosure k)} {Q : Coef X (AlgebraicClosure k)}
  {M : Submonoid (Mat X.n (AlgebraicClosure k))}
  {B : GLF k X.D} {Φ : P.G0 →* GLF k m}

/-- The properties of the transfer into `coverGroup ρ`. -/
structure TrC (ρ : Vec X.D k →ₗ[k] Mat m k) (B : GLF k X.D) (Φ : P.G0 →* GLF k m) : Prop where
  tr : IsTr (extL ρ _ ∘ₗ (B : MF k X.D).mulVecLin) Φ
  cov : ∀ g, Φ g ∈ coverGroup ρ
  acts : ∀ g : P.G0, Acts ρ (Φ g) (cju B ((g : Pr X (AlgebraicClosure k)).2 : MF k X.D))

theorem exists_trC (hS : Sgn X.S) (hF : Fund P) (hρ : IsFaithfulRep c ρ)
    (hB : Iso P.c (c.map (algebraMap k _)) B) : ∃ Φ : P.G0 →* GLF k m, TrC ρ B Φ :=
  let ⟨Φ, a, b, d⟩ := exists_cover_transfer hS hF hρ B hB; ⟨Φ, a, b, d⟩

/-- The exponential of a nilpotent as an element of `G0`. -/
def eg {x : Vec X.D (AlgebraicClosure k)} (hx : P.Nil x) : P.G0 := ⟨P.E x, Rep.E_mem0 hx⟩

variable (ρ B) in
/-- The representation in the coordinates of the cover. -/
abbrev σB : Vec X.D (AlgebraicClosure k) →ₗ[AlgebraicClosure k] MF k m :=
  extL ρ _ ∘ₗ (B : MF k X.D).mulVecLin

variable (hρ : IsFaithfulRep c ρ) (hB : Iso P.c (c.map (algebraMap k _)) B)
include hρ hB

theorem σB_hom (x y : Vec X.D (AlgebraicClosure k)) :
    σB ρ B (br P.c x y) = σB ρ B x * σB ρ B y - σB ρ B y * σB ρ B x := by
  change extL ρ _ ((B : MF k X.D) *ᵥ _) = _
  rw [hB, extL_br _ hρ]; rfl

theorem σB_nil {x : Vec X.D (AlgebraicClosure k)} (hx : P.Nil x) : IsNilpotent (σB ρ B x) :=
  LieOf.isNilpotent_of_ad (B := ⟨P.c, P.hc⟩) (σB ρ B) (σB_hom hρ hB) hx.ad

/-- The transfer sends every nilpotent exponential to the corresponding exponential. -/
theorem TrC.eg_eq (hc : IsSemisimple c) (T : TrC ρ B Φ) {x : Vec X.D (AlgebraicClosure k)}
    (hx : P.Nil x) : (Φ (eg hx) : MF k m) = nilExp (σB ρ B x) := by
  obtain ⟨N, hN, H⟩ := exists_pow_eq (finite_center hc hρ)
  have hi : Function.Injective (σB ρ B) := (extL_injective _ hρ.1).comp
    (Function.LeftInverse.injective (mv_inv_mv B))
  have hd : ∀ y (hy : P.Nil y), (ex (σB ρ B y))⁻¹ * Φ (eg hy) ∈
      {z : GLF k m | z ∈ coverGroup ρ ∧ Acts ρ z 1} := fun y hy => by
    have hn := σB_nil hρ hB hy
    refine ⟨mul_mem (inv_mem (Subgroup.subset_closure ⟨_, hn, coe_ex hn⟩)) (T.cov _), fun z => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ w, (B : MF k X.D) *ᵥ w = z := ⟨_, mv_mv_inv B z⟩
    rw [one_mulVec, cju_mul_left]
    change σB ρ B z = cju _ (cju _ (σB ρ B z))
    rw [← T.tr.act, eq_comm]
    conv_rhs => rw [← cju_inv_cju (ex (σB ρ B y)) (A := σB ρ B z)]
    congr 1
    rw [ex, dif_pos hn, ← (exp_adj hi (σB_hom hρ hB) hn).2, ← nilExp_eq hy.ad, ← Rep.coe_E_snd hy]
    rfl
  have hN' : (N : AlgebraicClosure k) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 := hx.smul (N : AlgebraicClosure k)⁻¹
  have e : ∀ n : ℕ, eg (h1.smul n) = eg h1 ^ n := fun n => Subtype.ext (Rep.E_nsmul h1 n)
  have e' : ∀ n : ℕ, ex (σB ρ B ((n : AlgebraicClosure k) • (N : AlgebraicClosure k)⁻¹ • x)) =
      ex (σB ρ B ((N : AlgebraicClosure k)⁻¹ • x)) ^ n := fun n => by
    rw [map_smul, ex_nsmul (σB_nil hρ hB h1)]
  have h2 := (H (ex (σB ρ B ((N : AlgebraicClosure k)⁻¹ • x))) (Φ (eg h1)) fun n => by rw [← map_pow, ← e, ← e']; exact hd _ _).symm
  have e2 : eg hx = eg h1 ^ N := Subtype.ext (by
    change P.E x = P.E _ ^ N
    rw [← Rep.E_nsmul h1, smul_smul, mul_inv_cancel₀ hN', one_smul])
  rw [e2, map_pow, h2, ← e', smul_smul, mul_inv_cancel₀ hN', one_smul,
    coe_ex (σB_nil hρ hB hx)]

/-- **Galois differences.** For elements with rational adjoint image, the Galois conjugates of
the transfer differ from it by elements of a set of size at most `zk ^ r`. -/
theorem TrC.exists_diff (hc : IsSemisimple c) (T : TrC ρ B Φ) (hQ : Rep.Coef.Ok P Q M)
    (hS : Sgn X.S) : ∃ C : Finset (GLF k m), C.card ≤ zk X.S ^ X.S.r ∧
      ∀ (g : P.G0) (a : Mat X.D k), cju B ((g : Pr X (AlgebraicClosure k)).2 : MF k X.D) = up a →
        ∀ σ, galU σ (Φ g) * (Φ g)⁻¹ ∈ C := by
  classical
  obtain ⟨K, hK, hK'⟩ := hQ.exists_ker hS
  refine ⟨K.image Φ, card_image_le.trans hK, fun g a ha σ => ?_⟩
  let Γ := Rep.galOf (P := P) σ.toRingEquiv (algebraMap k _) σ.commutes ⟨c, hc⟩ B⁻¹ hB.inv
  obtain ⟨ψ, hψ, hψE⟩ := Rep.exists_lift hQ hS Γ
  have hθ : ∀ x, (B : MF k X.D) *ᵥ Γ.θ x = σ ∘ ((B : MF k X.D) *ᵥ x) := fun x => by
    change (B : MF k X.D) *ᵥ (((B⁻¹ * (mu σ.toRingEquiv.toRingHom B⁻¹)⁻¹ : GLF k X.D) :
      MF k X.D) *ᵥ (σ.toRingEquiv.toRingHom ∘ x)) = _
    rw [mv_mul, mv_mv_inv, map_inv, inv_inv, coe_mu, map_mv]; rfl
  have heq : Φ.comp ψ = (galU σ).comp Φ := MonoidHom.ext <| g0_ind P
    (p := fun g => Φ (ψ g) = galU σ (Φ g)) (by simp)
    (fun g h a b => by rw [map_mul, map_mul, map_mul, map_mul, a, b]) fun i t => Units.ext (by
      have hn := (Rep.nil_e (P := P) i).smul t
      have hn' : P.Nil (Γ.θ (t • P.R.e i)) := Rep.nil_of_ad (Γ.nil_θ hn.ad)
      rw [show ψ (xg P i t) = eg hn' from Subtype.ext (hψE _ hn), T.eg_eq hρ hB hc hn']
      change _ = ((Φ (xg P i t) : MF k m)).map σ.toRingEquiv.toRingHom
      rw [T.tr.xr, ← nilExp_map]
      congr 1
      change extL ρ _ ((B : MF k X.D) *ᵥ _) = (extL ρ _ ((B : MF k X.D) *ᵥ _)).map σ
      rw [hθ, gal_extL])
  refine mem_image.2 ⟨ψ g * g⁻¹, hK' _ ?_, by rw [map_mul, map_inv, show Φ (ψ g) = _ from DFunLike.congr_fun heq g]; rfl⟩
  rw [Subgroup.coe_mul, Prod.snd_mul, Subgroup.coe_inv, Prod.snd_inv, hψ,
    mul_inv_eq_one]
  refine Units.ext (cju_inj B ?_)
  rw [ha]
  change cju B (cju (B⁻¹ * (mu σ.toRingEquiv.toRingHom B⁻¹)⁻¹)
    (((g : Pr X (AlgebraicClosure k)).2 : MF k X.D).map σ.toRingEquiv.toRingHom)) = _
  rw [cju_mul_left, cju_cju_inv, map_inv, inv_inv, ← map_cju, ha]
  exact gal_up σ a

end Gal

end

end LieArith.Cv
