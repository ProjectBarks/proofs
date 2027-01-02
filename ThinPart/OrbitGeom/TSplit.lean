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

public import TauCeti.RepresentationTheory.RelativeNorm
public import Mathlib
public import TauCeti.RepresentationTheory.PGroupInvariants

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open Representation LinearMap

variable {k G V W : Type} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

theorem norm_app (ρ : Representation k G V) (x : V) : ρ.norm x = ∑ g, ρ g x := by
  simp [Representation.norm]

theorem norm_mem_inv (ρ : Representation k G V) (x : V) : ρ.norm x ∈ ρ.invariants :=
  fun g => ρ.self_norm_apply g x

theorem lnorm_app (ρ : Representation k G V) (σ : Representation k G W) (φ : V →ₗ[k] W) (x : V) :
    (linHom ρ σ).norm φ x = ∑ g, σ g (φ (ρ g⁻¹ x)) := by
  simp [norm_app]

/-- A norm of an endomorphism commutes with the action. -/
theorem lnorm_comm (ρ : Representation k G V) (σ : Representation k G W) (φ : V →ₗ[k] W)
    (g : G) (x : V) : (linHom ρ σ).norm φ (ρ g x) = σ g ((linHom ρ σ).norm φ x) := by
  have := LinearMap.congr_fun ((linHom ρ σ).self_norm_apply g φ) (ρ g x)
  rw [linHom_apply] at this
  simpa using this.symm

theorem lnorm_mul (ρ : Representation k G V) (φ ψ : End k V)
    (hψ : ∀ g x, ψ (ρ g x) = ρ g (ψ x)) :
    (linHom ρ ρ).norm (φ * ψ) = (linHom ρ ρ).norm φ * ψ := by
  ext x; simp [lnorm_app, hψ]

section P
variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem exists_fixed (hG : IsPGroup p G) (ρ : Representation k G V) (K : Submodule k V)
    (hK : ∀ g, ∀ x ∈ K, ρ g x ∈ K) (hne : K ≠ ⊥) : ∃ x ∈ K, x ≠ 0 ∧ x ∈ ρ.invariants := by
  have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨y, hy0, hy⟩ := (ρ.subrepresentation K fun g x hx => hK g x hx
    ).exists_ne_zero_apply_eq_self_of_forall_pow_eq_one p
      fun g ↦ (hG g).imp fun _ hn ↦ by rw [← map_pow, hn, map_one]
  exact ⟨y, y.2, fun h => hy0 (Subtype.ext h), fun g => congrArg Subtype.val (hy g)⟩

/-- The translation action on `G → W`. -/
def transl (k G W : Type) [Field k] [Group G] [AddCommGroup W] [Module k W] :
    Representation k G (G → W) where
  toFun h := LinearMap.funLeft k W (h⁻¹ * ·)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

theorem transl_app (h g : G) (w : G → W) : transl k G W h w g = w (h⁻¹ * g) := rfl

variable [FiniteDimensional k V]

/-- Over a `p`-group, some norm in `End V` differs from the identity by a map of rank at most
`|G|` times the dimension of `V^G / N V`. -/
theorem exists_lnorm_pgroup (hG : IsPGroup p G) (ρ : Representation k G V) :
    ∃ φ : End k V, finrank k (range (1 - (linHom ρ ρ).norm φ)) +
      Fintype.card G * finrank k (range ρ.norm) ≤ Fintype.card G * finrank k ρ.invariants := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ker ρ.norm)
  let f : (G → W) →ₗ[k] V := ∑ g : G, ρ g ∘ₗ W.subtype ∘ₗ LinearMap.proj g
  have hf (w : G → W) : f w = ∑ g : G, ρ g (w g) := by simp [f]
  have hfσ (h : G) (w : G → W) : f (transl k G W h w) = ρ h (f w) := by
    rw [hf, hf, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ ?_
    simp [transl_app, ← mul_apply_eq_comp, ← map_mul]
  have hinj : Function.Injective f := by
    rw [← ker_eq_bot]
    by_contra hK
    obtain ⟨y, hy, hy0, hfix⟩ := exists_fixed p hG (transl k G W) (ker f)
      (fun g x hx => by rw [mem_ker] at hx ⊢; rw [hfσ, hx, map_zero]) hK
    have hc (g : G) : y g = y 1 := by simpa [transl_app] using congrFun (hfix g⁻¹) 1
    have h0 : (y 1 : V) ∈ ker ρ.norm ⊓ W := ⟨by
      rw [mem_ker, hf] at hy; simpa [norm_app, hc] using hy, (y 1).2⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at h0
    exact hy0 (funext fun g => Subtype.ext (by simpa [hc g] using h0))
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.2 hinj)
  have hr' (w : G → W) : r (f w) = w := LinearMap.congr_fun hr w
  let φ : End k V := W.subtype ∘ₗ LinearMap.proj 1 ∘ₗ r
  let π : End k V := (linHom ρ ρ).norm φ
  have hπ (w : G → W) : π (f w) = f w := by
    simp only [π, lnorm_app]
    conv_rhs => rw [hf]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [φ, ← hfσ, hr', transl_app]
  have hπr (x : V) : π x ∈ range f := by
    refine ⟨fun g => r (ρ g⁻¹ x) 1, ?_⟩
    simp [π, lnorm_app, hf, φ]
  have hππ (x : V) : π (π x) = π x := by obtain ⟨w, hw⟩ := hπr x; rw [← hw, hπ]
  have hcomm (g : G) (x : V) : π (ρ g x) = ρ g (π x) := lnorm_comm ρ ρ φ g x
  -- the complement
  let K := ker π
  let I := K ⊓ ρ.invariants
  obtain ⟨s, hs⟩ := I.subtype.exists_leftInverse_of_injective I.ker_subtype
  let u : K →ₗ[k] (G → I) := LinearMap.pi fun g => s ∘ₗ ρ g ∘ₗ K.subtype
  have hu : Function.Injective u := by
    rw [← ker_eq_bot]
    by_contra hK
    have hKs : ∀ g, ∀ x ∈ K, ρ g x ∈ K := fun g x hx => by
      simp only [K, mem_ker] at hx ⊢; rw [hcomm, hx, map_zero]
    obtain ⟨y, hy, hy0, hfix⟩ := exists_fixed p hG (ρ.subrepresentation K hKs) (ker u)
      (fun g x hx => by
        rw [mem_ker] at hx ⊢; ext h
        have := congrFun hx (h * g)
        simpa [u] using congrArg Subtype.val this) hK
    have hyI : (y : V) ∈ I := ⟨y.2, fun g => congrArg Subtype.val (hfix g)⟩
    have h1 : s (ρ 1 y) = 0 := congrFun (mem_ker.1 hy) 1
    have h2 : s y = ⟨y, hyI⟩ := LinearMap.congr_fun hs ⟨y, hyI⟩
    rw [map_one, one_apply_eq_self, h2] at h1
    exact hy0 (Subtype.ext (congrArg Subtype.val h1 : (y : V) = 0))
  have h1 := finrank_le_finrank_of_injective hu
  rw [finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Finset.card_univ] at h1
  have h2 : finrank k W = finrank k (range ρ.norm) := by
    have := Submodule.finrank_add_eq_of_isCompl hW
    have := finrank_range_add_finrank_ker ρ.norm
    omega
  have hdisj : I ⊓ range ρ.norm = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨hx, -⟩, v, rfl⟩
    have hv : v ∈ ker ρ.norm ⊔ W := hW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    have : ρ.norm (a + b) = f fun _ => ⟨b, hb⟩ := by
      rw [map_add, mem_ker.1 ha, zero_add, hf, norm_app]
    rw [this] at hx ⊢
    rw [Submodule.mem_bot, ← hπ fun _ => ⟨b, hb⟩]; exact hx
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq I (range ρ.norm)
  rw [hdisj, finrank_bot, add_zero] at h3
  have h4 : finrank k ↥(I ⊔ range ρ.norm) ≤ finrank k ρ.invariants :=
    Submodule.finrank_mono (sup_le inf_le_right (by rintro _ ⟨v, rfl⟩; exact norm_mem_inv ρ v))
  have h5 : finrank k (range (1 - π)) ≤ finrank k K :=
    Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; simp [K, hππ])
  refine ⟨φ, ?_⟩
  have := Nat.mul_le_mul_left (Fintype.card G) (h3 ▸ h4)
  rw [mul_add] at this
  exact le_trans (Nat.add_le_add_right (h5.trans h1) _) this

end P

theorem finrank_range_add_le [FiniteDimensional k V] (a b : End k V) :
    finrank k (range (a + b)) ≤ finrank k (range a) + finrank k (range b) :=
  (Submodule.finrank_mono (range_add_le a b)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem finrank_range_sum_le [FiniteDimensional k V] {ι : Type} (s : Finset ι) (a : ι → End k V) :
    finrank k (range (∑ i ∈ s, a i)) ≤ ∑ i ∈ s, finrank k (range (a i)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, LinearMap.range_zero, finrank_bot]; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (finrank_range_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- In a finite monoid every element has an idempotent positive power. -/
theorem exists_pow_idem {M : Type} [Monoid M] [Finite M] (a : M) :
    ∃ m, 0 < m ∧ a ^ m * a ^ m = a ^ m := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => a ^ n
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have key (n t : ℕ) (hn : i ≤ n) : a ^ (n + (d + 1) * t) = a ^ n := by
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show i ≤ n + (d + 1) * t by omega)
      rw [← ih, show n + (d + 1) * (t + 1) = (i + d + 1) + l by rw [mul_add, ← add_assoc, hl]; ring,
        pow_add, ← h, ← pow_add, ← hl]
  refine ⟨(d + 1) * (i + 1), by positivity, ?_⟩
  rw [← pow_add, key _ _ (by nlinarith)]


theorem exists_idem_lnorm (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k] [FiniteDimensional k V]
    (ρ : Representation k G V) (P : Subgroup G) [Fintype P] (hP : IsPGroup p P)
    (hi : ¬ p ∣ P.index) (c : ℕ)
    (hc : finrank k (invariants (ρ.comp P.subtype)) ≤
      finrank k (range (Representation.norm (ρ.comp P.subtype))) + c) :
    ∃ φ : End k V, (linHom ρ ρ).norm φ * (linHom ρ ρ).norm φ = (linHom ρ ρ).norm φ ∧
      finrank k (ker ((linHom ρ ρ).norm φ)) ≤ Fintype.card G * c := by
  obtain ⟨φ, hφ⟩ := exists_lnorm_pgroup p hP (ρ.comp P.subtype)
  let _ : Fintype (G ⧸ P) := Subgroup.fintypeQuotientOfFiniteIndex
  have hne : ((P.index : ℕ) : k) ≠ 0 := fun h => hi ((CharP.cast_eq_zero_iff k p _).1 h)
  let π : End k V := Representation.norm ((linHom ρ ρ).comp P.subtype) φ
  have hsum : (linHom ρ ρ).norm φ = ∑ q : G ⧸ P, (linHom ρ ρ) q.out π := by
    rw [← relNorm_norm_apply (ρ := linHom ρ ρ) (H := P), relNorm_apply]; congr!
  let a : k := ((P.index : ℕ) : k)⁻¹
  let θ : End k V := (linHom ρ ρ).norm (a • φ)
  have hθ : 1 - θ = a • ∑ q : G ⧸ P, (linHom ρ ρ) q.out (1 - π) := by
    have h1 (g : G) : (linHom ρ ρ) g 1 = 1 := by ext; simp
    simp only [θ, map_smul, hsum, map_sub, h1, Finset.sum_sub_distrib, smul_sub,
      Finset.sum_const, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hrk : finrank k (range (1 - θ)) ≤ Fintype.card G * c := by
    rw [hθ]
    refine (Submodule.finrank_mono (t := range (∑ q : G ⧸ P, (linHom ρ ρ) q.out (1 - π)))
      (by rintro _ ⟨v, rfl⟩; exact Submodule.smul_mem _ _ ⟨v, rfl⟩)).trans ?_
    refine (finrank_range_sum_le _ _).trans ?_
    have hq (q : G ⧸ P) : finrank k (range ((linHom ρ ρ) q.out (1 - π))) ≤
        Fintype.card P * c := by
      have : range ((linHom ρ ρ) q.out (1 - π)) ≤ (range (1 - π)).map (ρ q.out) := by
        rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩
      refine (Submodule.finrank_mono this).trans ((Submodule.finrank_map_le _ _).trans ?_)
      have := Nat.mul_le_mul_left (Fintype.card P) hc
      rw [mul_add] at this
      exact Nat.le_of_add_le_add_right (hφ.trans (this.trans_eq (add_comm _ _)))
    refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => hq q).trans (le_of_eq ?_)
    rw [smul_eq_mul, ← mul_assoc, Finset.card_univ, ← Nat.card_eq_fintype_card (α := G ⧸ P),
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
      Subgroup.index_mul_card]
  have : Finite V := Module.finite_of_finite k
  have : Finite (End k V) := Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨m, hm, hidem⟩ := exists_pow_idem θ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have he : (linHom ρ ρ).norm ((a • φ) * θ ^ m) = θ ^ (m + 1) := by
    rw [lnorm_mul, pow_succ']
    intro g x
    have : ∀ n, (θ ^ n) (ρ g x) = ρ g ((θ ^ n) x) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, lnorm_comm]
    exact this m
  refine ⟨(a • φ) * θ ^ m, by rw [he]; exact hidem, ?_⟩
  rw [he]
  refine le_trans ?_ hrk
  have hle : ker (1 - θ) ≤ ker (1 - θ ^ (m + 1)) := by
    intro x hx
    rw [mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hx ⊢
    clear hidem he hm
    induction m with
    | zero => simpa using hx
    | succ m ih => rw [pow_succ, mul_apply_eq_comp, ← hx, ← ih]
  have := Submodule.finrank_mono hle
  have := finrank_range_add_finrank_ker (1 - θ)
  have := finrank_range_add_finrank_ker (1 - θ ^ (m + 1))
  have := finrank_range_add_finrank_ker (θ ^ (m + 1))
  have : ker (1 - θ ^ (m + 1)) ≤ range (θ ^ (m + 1)) := fun x hx =>
    ⟨x, by rw [mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hx; exact hx.symm⟩
  have := Submodule.finrank_mono this
  omega

end

end OrbitGeom.Tor
