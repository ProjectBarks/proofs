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

public import SuperApproximation.Affine.Coboundary
public import SuperApproximation.PerfectMult.Shallow
public import SuperApproximation.PerfectMult.Deep

/-!
# Fans at one prime
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Finset Module Shared
open StrongApprox (Keeps KeepsG fixK Fan commute_act fan_heis)
open scoped commutatorElement

noncomputable section

variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- `D` multiplies the dimension of a subspace `W' ≤ W`, stable under every subgroup of the
family `E` commuting with `D`, by `m`. -/
def FanO (ρ : Γ →* End ℂ V) (D : Subgroup Γ) (W : Submodule ℂ V) (m : ℕ) : Prop :=
  ∃ W' ≤ W, W' ≠ ⊥ ∧ (∀ E : Subgroup Γ, (∀ h ∈ E, ∀ g ∈ D, Commute (ρ h) (ρ g)) →
    KeepsG ρ E W → KeepsG ρ E W') ∧ m * finrank ℂ W' ≤ finrank ℂ W

theorem fanO_of {ρ : Γ →* End ℂ V} {D : Subgroup Γ} {W : Submodule ℂ V} {m : ℕ} (h : Fan ρ D W m) :
    FanO ρ D W m :=
  let ⟨W', h1, h2, h3, h4⟩ := h
  ⟨W', h1, h2, fun _ hc hE h hh => h3 h (hc h hh) (hE h hh), h4 W' le_rfl⟩

/-- Fans of pairwise commuting subgroups multiply. -/
theorem prod_le_finrank' (ρ : Γ →* End ℂ V) (I : Finset ℕ) (D : ℕ → Subgroup Γ) (m : ℕ → ℕ)
    (hc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ g ∈ D i, ∀ h ∈ D j, Commute (ρ g) (ρ h))
    (hF : ∀ i ∈ I, ∀ W, W ≠ ⊥ → KeepsG ρ (D i) W → FanO ρ (D i) W (m i))
    (W : Submodule ℂ V) (hW : W ≠ ⊥) (hS : ∀ i ∈ I, KeepsG ρ (D i) W) :
    ∏ i ∈ I, m i ≤ finrank ℂ W := by
  induction I using Finset.induction_on generalizing W with
  | empty => rw [prod_empty]; exact Submodule.one_le_finrank_iff.2 hW
  | insert i I hi ih =>
    obtain ⟨W', -, h0, hst, hm⟩ := hF i (mem_insert_self i I) W hW (hS i (mem_insert_self i I))
    have hs : ∀ j ∈ I, j ∈ insert i I := fun j hj => mem_insert_of_mem hj
    have := ih (fun a ha b hb => hc a (hs a ha) b (hs b hb)) (fun a ha => hF a (hs a ha)) W' h0
      fun j hj => hst _ (hc j (hs j hj) i (mem_insert_self i I) fun e => hi (e ▸ hj))
        (hS j (hs j hj))
    rw [prod_insert hi]
    exact (Nat.mul_le_mul_left _ this).trans hm

theorem finIm_of (N : Subgroup Γ) [N.Normal] [N.FiniteIndex] {σ : Γ →* End ℂ V}
    (h : N ≤ kerE σ) : FinIm σ := by
  obtain ⟨τ, hτ⟩ := exists_desc (QuotientGroup.mk'_surjective N) σ fun g hg =>
    mem_kerE.1 (h ((QuotientGroup.eq_one_iff g).1 hg))
  exact ⟨Γ ⧸ N, inferInstance, Fintype.ofFinite _, _, τ, QuotientGroup.mk'_surjective N,
    MonoidHom.ext hτ⟩

theorem exists_lift {R N H : Subgroup Γ} [N.Normal] (hI : H ≤ R ⊔ N) {g : Γ} (hg : g ∈ H) :
    ∃ g' ∈ R, Cg N g' g := by
  obtain ⟨g', h1, k, h2, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hI hg)
  exact ⟨g', h1, cg_iff.2 (by simpa using h2)⟩

/-- The setting at the prime `p`: `R` is the kernel at the other primes. -/
structure Loc (ρ : Γ →* End ℂ V) (K : ℕ → Subgroup Γ) (R : Subgroup Γ) (p n : ℕ) : Prop where
  normal : R.Normal
  kill : R ⊓ K (p ^ n) ≤ kerE ρ
  new : ∀ w : V, (∀ g ∈ R ⊓ K (p ^ (n - 1)), ρ g w = w) → w = 0

variable {ρ : Γ →* End ℂ V} {K : ℕ → Subgroup Γ} {R : Subgroup Γ} {p n c₀ s : ℕ}

theorem Loc.not_le (hL : Loc ρ K R p n) {W : Submodule ℂ V} (hW : W ≠ ⊥) :
    ¬ R ⊓ K (p ^ (n - 1)) ≤ fixK ρ W := fun h => by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hW
  exact hw0 (hL.new w fun g hg => h hg w hw)

/-- The fan at large exponents. -/
theorem Loc.deep (hL : Loc ρ K R p n) (A : At K p c₀ s) {a t : ℕ} (ha : c₀ ≤ a)
    (h3 : n ≤ a + (a + a)) (hn : a + t + a + s < n) (hI : K (p ^ a) ≤ R ⊔ K (p ^ n))
    {W : Submodule ℂ V} (hW : W ≠ ⊥) (hR : KeepsG ρ R W) : Fan ρ R W (p ^ (t + 1)) := by
  have h2 := A.two
  have := A.normal n
  have hkill : ∀ g ∈ R, g ∈ K (p ^ n) → ρ g = 1 := fun g h1 h2 => mem_kerE.1 (hL.kill ⟨h1, h2⟩)
  have hlift : ∀ g ∈ K (p ^ a), ∃ g' ∈ R, g' ∈ K (p ^ a) ∧ Cg (K (p ^ n)) g' g := fun g hg => by
    obtain ⟨g', h1, h⟩ := exists_lift hI hg
    exact ⟨g', h1, (h.mem_iff (A.anti a n (by omega))).2 hg, h⟩
  obtain ⟨x, hx, y, hy, hz⟩ := A.witness ha h3 hn (F := (fixK ρ W ⊓ R) ⊔ K (p ^ n)) le_sup_right
    fun h => hL.not_le hW fun g hg => by
      obtain ⟨f, hf, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (h hg.2)
      have hk' : k ∈ R := (R.mul_mem_cancel_left hf.2).1 hg.1
      exact mul_mem hf.1 fun w _ => by rw [hkill k hk' hk]; rfl
  obtain ⟨x', hxR, hx', ex⟩ := hlift x hx
  obtain ⟨y', hyR, hy', ey⟩ := hlift y hy
  have hxy := A.comm_le (n := a + a) (by omega) (by omega) le_rfl hx' hy'
  have hcR : ∀ {u v}, u ∈ R → v ∈ R → ⁅u, v⁆ ∈ R := fun hu hv =>
    Subgroup.commutator_le_self R (Subgroup.commutator_mem_commutator hu hv)
  have hzR := hcR hxR hyR
  refine fan_heis A.prime hR ⟨hxR, hyR, ?_, ?_, n, ?_⟩ fun h => hz ?_
  · exact hkill _ (hcR hxR hzR) (A.comm_le (by omega) (by omega) h3 hx' hxy)
  · exact hkill _ (hcR hyR hzR) (A.comm_le (by omega) (by omega) h3 hy' hxy)
  · exact hkill _ (pow_mem hzR _)
      (A.anti _ _ (Nat.le_add_left _ _) (A.pow_pow (by omega) hxy n))
  · exact ((Cg.pow (Cg.comm ex ey) _).mem_iff le_sup_right).1
      (Subgroup.mem_sup_left ⟨h, pow_mem hzR _⟩)

/-- The localized representation. -/
theorem Loc.exists_rep (hL : Loc ρ K R p n) [(K (p ^ n)).Normal] (hI : ⊤ ≤ R ⊔ K (p ^ n)) :
    ∃ σ : Γ →* End ℂ V, K (p ^ n) ≤ kerE σ ∧ (∀ g ∈ R, σ g = ρ g) ∧ ∀ g, ∃ d ∈ R, σ g = ρ d := by
  choose l hl hl' using fun g => exists_lift hI (Subgroup.mem_top g)
  have key : ∀ g, ∀ d ∈ R, Cg (K (p ^ n)) d g → ρ (l g) = ρ d := fun g d hd h => by
    have := mem_kerE.1 (hL.kill (x := d⁻¹ * l g)
      ⟨R.mul_mem (R.inv_mem hd) (hl g), cg_iff.1 (h.trans (hl' g).symm)⟩)
    rw [show l g = d * (d⁻¹ * l g) by group, map_mul, this, mul_one]
  refine ⟨{ toFun := fun g => ρ (l g)
            map_one' := by rw [key 1 1 (one_mem _) rfl, map_one]
            map_mul' := fun g h => by
              rw [← map_mul]
              exact key _ _ (mul_mem (hl g) (hl h)) (congrArg₂ (· * ·) (hl' g) (hl' h)) },
    fun g hg => mem_kerE.2 ?_, fun g hg => key g g hg rfl, fun g => ⟨l g, hl g, rfl⟩⟩
  change ρ (l g) = 1
  rw [key g 1 (one_mem _) (cg_iff.2 (by simpa using hg)), map_one]

/-- A subgroup whose image modulo `N` is a finite `p`-group is nilpotent modulo `N`. -/
theorem nil_of_pow {P N : Subgroup Γ} [N.Normal] [N.FiniteIndex] (hp : p.Prime)
    (h : ∀ g ∈ P, ∃ k, g ^ p ^ k ∈ N) : ∃ k, P.lowerCentralSeries k ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  let π := QuotientGroup.mk' N
  have hP : IsPGroup p (P.map π) := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨k, hk⟩ := h g hg
    exact ⟨k, Subtype.ext (by
      change π g ^ p ^ k = 1
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 hk)⟩
  have := hP.isNilpotent
  obtain ⟨k, hk⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries _).1 this
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries]
  exact hk

/-- The hypotheses at a large prime `p` and exponent `n`: the reduction modulo `N` is
perfect, and `P` is a normal subgroup whose image modulo `N` is a `p`-group (for instance
the preimage of the unipotent radical modulo `p`) such that nontrivial representations
killing `P` are large. -/
def ShalAt (N : Subgroup Γ) (p : ℕ) (m : ℝ) : Prop :=
  commutator Γ ⊔ N = ⊤ ∧ ∃ P : Subgroup Γ, P.Normal ∧ (∀ g ∈ P, ∃ k, g ^ p ^ k ∈ N) ∧
    QuasiOn P m

/-- The fan at small exponents for large primes. -/
theorem Loc.shal (hL : Loc ρ K R p n) (A : At K p c₀ s) [(K (p ^ n)).FiniteIndex]
    (hI : ⊤ ≤ R ⊔ K (p ^ n)) {κ : ℝ} {m : ℕ} (hS : ShalAt (K (p ^ n)) p κ)
    (hm : ∀ d : ℕ, 1 ≤ d → (κ ≤ 2 * (d : ℝ) ^ 2 ∨ p ≤ d) → m ≤ d)
    {W : Submodule ℂ V} (hW : W ≠ ⊥) (hR : KeepsG ρ R W) : FanO ρ R W m := by
  have := A.normal n
  obtain ⟨hperf, P, hPn, hPp, hq⟩ := hS
  obtain ⟨σ, hσ, hσR, hσ'⟩ := hL.exists_rep hI
  have hinv : Inv σ W := fun g => by obtain ⟨d, hd, e⟩ := hσ' g; rw [Keeps, e]; exact hR d hd
  obtain ⟨U, hUW, hU⟩ := exists_irr hW hinv
  have hS : Shal P (K (p ^ n)) p := ⟨A.prime, hPn, hPp, nil_of_pow A.prime hPp, hperf⟩
  have hN : K (p ^ n) ≤ kerE (sub σ hU.2.1) := fun g hg => mem_kerE.2 (LinearMap.ext fun u =>
    Subtype.ext (by rw [sub_apply, mem_kerE.1 (hσ hg)]; rfl))
  have hne : kerE (sub σ hU.2.1) ≠ ⊤ := fun e => hL.not_le hU.1 fun g hg u hu => by
    have := congrArg (fun T : End ℂ U => (T ⟨u, hu⟩ : V))
      (mem_kerE.1 (e ▸ Subgroup.mem_top g : g ∈ kerE (sub σ hU.2.1)))
    simpa [sub_apply, hσR g hg.1] using this
  obtain ⟨W', h1, h2, h3, h4⟩ := hU.mult (finIm_of _ hσ) hUW hinv
  refine ⟨W', h1, h2, fun E hc hE h hh => h3 _ (fun g => ?_) (hE h hh),
    (Nat.mul_le_mul_right _ (hm _ (Submodule.one_le_finrank_iff.2 hU.1)
      (hS.bound hN hq hU.sub_top hne))).trans h4⟩
  obtain ⟨d, hd, e⟩ := hσ' g
  rw [e]; exact hc h hh d hd

end

end ProductTheory.Ret
