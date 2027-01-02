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

public import SuperApproximation.Nori.Quasi
public import SuperApproximation.Multiplicity.Link

/-!
# From witnesses to the multiplicity bound
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Mu

open Finset Module
open Shared (KFam Presents KNew KMult)
open scoped commutatorElement

noncomputable section

section Cplx
variable {G : Type} [Group G] {E : Submodule ℝ (G → ℝ)}

/-- The action on complex functions by right translations. -/
def cact : G →* End ℂ (G → ℂ) where
  toFun s :=
    { toFun := fun f g => f (g * s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f g; simp
  map_mul' s t := by ext f g; simp [mul_assoc]

theorem cact_apply (s : G) (f : G → ℂ) (g : G) : cact s f g = f (g * s) := rfl

/-- A real function as a complex one. -/
def cx : (G → ℝ) →ₗ[ℝ] (G → ℂ) :=
  (Algebra.linearMap ℝ ℂ).compLeft G

theorem cx_apply (f : G → ℝ) (g : G) : cx f g = f g := rfl

variable [Fintype G]

/-- The complexification of `E`. -/
def cplx (E : Submodule ℝ (G → ℝ)) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun i => cx (finBasis ℝ E i : G → ℝ))

theorem cx_mem {f : G → ℝ} (hf : f ∈ E) : cx f ∈ cplx E := by
  have : (⊤ : Submodule ℝ E) ≤ ((cplx E).restrictScalars ℝ).comap (cx ∘ₗ E.subtype) := by
    rw [← (finBasis ℝ E).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact this (Submodule.mem_top (x := ⟨f, hf⟩))

theorem cplx_le {W : Submodule ℂ (G → ℂ)} (h : ∀ f ∈ E, cx f ∈ W) : cplx E ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h _ (finBasis ℝ E i).2)

theorem finrank_cplx_le : finrank ℂ (cplx E) ≤ finrank ℝ E :=
  (finrank_range_le_card _).trans (Fintype.card_fin _).le

theorem cplx_ne_bot (hE : E ≠ ⊥) : cplx E ≠ ⊥ := fun h => by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  have := cx_mem hf
  rw [h, Submodule.mem_bot] at this
  exact hf0 (funext fun g => by simpa [cx_apply] using congrFun this g)

theorem keeps_cplx (hE : RInv E) (s : G) : Keeps cact s (cplx E) := fun _ hw =>
  cplx_le (W := (cplx E).comap (cact s)) (fun f hf => cx_mem (hE f hf s)) hw

/-- Functions with vanishing sums over the cosets of `S`. -/
def newAt (S : Finset G) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ x, ∑ s ∈ S, f (s * x) = 0}
  add_mem' ha hb x := by simp only [Pi.add_apply, sum_add_distrib, ha x, hb x, add_zero]
  zero_mem' x := by simp
  smul_mem' c f hf x := by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hf x, mul_zero]

open Classical in
/-- The elements of a subgroup. -/
def elts (S : Subgroup G) : Finset G := univ.filter (· ∈ S)

theorem mem_elts {S : Subgroup G} {s : G} : s ∈ elts S ↔ s ∈ S := by simp [elts]

theorem newAt_cx {S : Subgroup G} {f : G → ℝ} (h : ∀ x, ∑ᶠ s ∈ (S : Set G), f (s * x) = 0) :
    cx f ∈ newAt (elts S) := fun x => by
  have := h x
  rw [show (S : Set G) = elts S by ext; simp [mem_elts], finsum_mem_coe_finset] at this
  simp only [cx_apply]
  exact_mod_cast this

/-- A nonzero function with vanishing sums over the cosets of a normal subgroup is moved by
that subgroup. -/
theorem exists_moved {S : Subgroup G} [hS : S.Normal] {f : G → ℂ} (hf : f ∈ newAt (elts S))
    (h0 : f ≠ 0) : ∃ s ∈ S, cact s f ≠ f := by
  by_contra hc; push Not at hc
  refine h0 (funext fun x => ?_)
  have h1 : ∑ s ∈ elts S, f (s * x) = 0 := hf x
  have h2 : ∀ s ∈ elts S, f (s * x) = f x := fun s hs => by
    have := congrFun (hc _ (hS.conj_mem s (mem_elts.1 hs) x⁻¹)) x
    rwa [cact_apply, show x * (x⁻¹ * s * x⁻¹⁻¹) = s * x by group] at this
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left
    (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨1, mem_elts.2 (one_mem S)⟩))

/-- The action on the complexification of `E`. -/
def cactE (hE : RInv E) : G →* End ℂ (cplx E) where
  toFun s := (cact s).restrict (keeps_cplx hE s)
  map_one' := by ext f g; simp [cact_apply]
  map_mul' s t := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    change f.1 (g * (s * t)) = f.1 (g * s * t); rw [mul_assoc])

end Cplx

section Abs
variable {Γ : Type} [Group Γ] {Fm : Set ℕ} {J : ℕ → Subgroup Γ} {N q : ℕ}

/-- The abstract multiplicity bound for one modulus. -/
theorem prod_le_finrank_of_wit (hF : KFam Fm J N) (hq : q ∈ Fm) (D : ℕ → Subgroup Γ)
    (m : ℕ → ℕ) (hc : ∀ i ∈ q.primeFactors, ∀ j ∈ q.primeFactors, i ≠ j →
      ∀ g ∈ D i, ∀ h ∈ D j, ⁅g, h⁆ ∈ J q)
    (hw : ∀ i ∈ q.primeFactors, ∀ F,
      J q ≤ F ∧ ¬ loc J q i ⊓ J (i ^ (q.factorization i - 1)) ≤ F → Wit (J q) F (D i) (m i))

    {G : Type} [Group G] [Fintype G] {π : Γ →* G} (hπ : Presents (J q) π)
    {E : Submodule ℝ (G → ℝ)} (hE0 : E ≠ ⊥) (hnew : ∀ f ∈ E, KNew J q π f) (hE : RInv E) :
    ∏ i ∈ q.primeFactors, m i ≤ finrank ℝ E := by
  set ρ : Γ →* End ℂ (cplx E) := (cactE hE).comp π
  have hN : ∀ g ∈ J q, ρ g = 1 := fun g hg => by
    change cactE hE (π g) = 1; rw [(hπ.2 g).2 hg, map_one]
  have htop : (⊤ : Submodule ℂ (cplx E)) ≠ ⊥ := by
    have := Submodule.nontrivial_iff_ne_bot.2 (cplx_ne_bot hE0)
    exact top_ne_bot
  refine (prod_le_finrank (ρ := ρ) q.primeFactors D m
    (fun i hi j hj hij g hg h hh => commute_act (hN _ (hc i hi j hj hij g hg h hh)))
    (fun i hi W hW hD => (hw i hi _ ⟨fun g hg w _ => by rw [hN g hg, End.one_apply],
      fun hle => ?_⟩).fan hN hW hD) ⊤ htop
    fun _ _ _ _ _ _ => trivial).trans ((finrank_top ℂ _).le.trans finrank_cplx_le)
  obtain ⟨hr, h1, h2⟩ := div_mem hi
  have hrm := hF.dvd_mem q hq _ (Nat.mem_properDivisors.1 hr).1
  have := hF.normal _ hrm
  have : ((J (q / i)).map π).Normal := Subgroup.Normal.map inferInstance π hπ.1
  have hle' : J (q / i) ≤ loc J q i ⊓ J (i ^ (q.factorization i - 1)) :=
    le_inf (le_iInf₂ fun s hs => hF.anti _ hrm _ (h2 s (mem_of_mem_erase hs) (ne_of_mem_erase hs)))
      (hF.anti _ hrm _ h1)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨_, ⟨g, hg, rfl⟩, hgw⟩ := exists_moved (S := (J (q / i)).map π)
    (cplx_le (fun f hf => newAt_cx ((hnew f hf).2 _ hr)) w.2) fun h => hw0 (Subtype.ext h)
  exact hgw (congrArg Subtype.val (hle (hle' hg) w hwW))

/-- A polynomial bound gives the multiplicity bound. -/
theorem kmult_of_le_pow (C K : ℕ) (h : ∀ q ∈ Fm, ∀ (G : Type) [Group G] [Fintype G]
    (π : Γ →* G), Presents (J q) π → ∀ E : Submodule ℝ (G → ℝ), E ≠ ⊥ →
      (∀ f ∈ E, KNew J q π f) → RInv E → q ≤ C * finrank ℝ E ^ K) :
    ∃ δ : ℝ, 0 < δ ∧ KMult Fm J δ := by
  refine ⟨1 / (2 * (K + 1) : ℕ), by positivity, C ^ 2 + 1,
    fun q hq hq1 G _ _ π hπ E hE0 hnew hE => ?_⟩
  have h1 := h q hq G π hπ E hE0 hnew hE
  have hd : 1 ≤ finrank ℝ E := Submodule.one_le_finrank_iff.2 hE0
  generalize finrank ℝ E = d at h1 hd
  have h2 : q ≤ d ^ (2 * (K + 1)) := by
    refine Nat.le_of_mul_le_mul_left (c := q) ?_ (by omega)
    calc q * q ≤ (C * d ^ K) * (C * d ^ K) := Nat.mul_le_mul h1 h1
      _ = C ^ 2 * d ^ (2 * K) := by ring
      _ ≤ q * d ^ (2 * (K + 1)) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hd (by omega))
  rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity), Real.rpow_natCast]
  exact_mod_cast h2

end Abs

end

end StrongApprox.Mu
