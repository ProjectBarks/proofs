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

public import SuperApproximation.Affine.Fill

/-!
# Filling and cleaning over a family of primes
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec tp vp vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP dp_gP exists_nat_dv evAt)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} {G : Alg M} {κ : ℕ}

/-! ### Lengths of words -/

section Len
variable {Γ : Type*} [Group Γ] {A : Set Γ} {C D : ℕ}

/-- The length of an iterated commutator. -/
def nestLen (C : ℕ) : ℕ → ℕ → ℕ
  | 0, D => D
  | R + 1, D => C + nestLen C R D + C + nestLen C R D

theorem nest_ball {R : ℕ} {h : Fin R → Γ} {u : Γ} (hh : ∀ i, h i ∈ ball A C)
    (hu : u ∈ ball A D) : nest h u ∈ ball A (nestLen C R D) := by
  induction R with
  | zero => exact hu
  | succ R ih => exact Calculus.ball_comm (hh 0) (ih fun i => hh _)

theorem fprod_ball {ι : Type*} [Fintype ι] {f : ι → Γ} (hf : ∀ i, f i ∈ ball A C) :
    fprod f ∈ ball A (Fintype.card ι * C) := Calculus.ball_prod _ fun _ => hf _

/-- The length of a filling element. -/
def fillLen (n J R C D : ℕ) : ℕ := n * J * (C + nestLen C R D + C + nestLen C R D)

theorem fillElt_ball {ι : Type*} [Fintype ι] {J R : ℕ} {h : Fin J → Fin R → Γ}
    {k : ι × Fin J → Γ} {u : ι → Γ} (hh : ∀ j r, h j r ∈ ball A C) (hk : ∀ ij, k ij ∈ ball A C)
    (hu : ∀ i, u i ∈ ball A D) : fillElt h k u ∈ ball A (fillLen (Fintype.card ι) J R C D) := by
  have := fprod_ball fun ij : ι × Fin J => Calculus.ball_comm (hk ij) (nest_ball (hh ij.2) (hu ij.1))
  rwa [Fintype.card_prod, Fintype.card_fin] at this

theorem cleanElt_ball {J : ℕ} {c k : Fin J → Γ} (hc : ∀ j, c j ∈ ball A C)
    (hk : ∀ j, k j ∈ ball A C) : cleanElt c k ∈ ball A (J * (C + C + C + C)) :=
  Calculus.ball_prod _ fun j => Calculus.ball_comm (hc j) (hk j)

end Len

/-- A family of places with local data. -/
structure Board (G : Alg M) (κ : ℕ) (ι : Type) where
  p : ι → ℕ
  [prime : ∀ i, Fact (p i).Prime]
  L : ∀ i, Loc G (p i) κ
  /-- The precision. -/
  m : ι → ℕ

attribute [instance] Board.prime

namespace Board
variable {ι : Type} (B : Board G κ ι)

/-- Families of vectors. -/
abbrev V (D : ℕ) := ∀ i, PVec (B.p i) D

/-- `Y` realizes every family of logarithms of depth `a`. -/
def Sec (Y : Set (gen Ω)) (a : ι → ℕ) : Prop :=
  ∀ x : B.V M.𝔤.D, (∀ i, Dv (a i) (x i)) → ∃ g ∈ Y, ∀ i, M.Nr (B.p i) (B.m i) g (x i)

variable {B} {Y : Set (gen Ω)} {a : ι → ℕ}

theorem Sec.pi {J : Type*} (hS : B.Sec Y a) (x : J → B.V M.𝔤.D)
    (hx : ∀ j i, Dv (a i) (x j i)) :
    ∃ g : J → gen Ω, (∀ j, g j ∈ Y) ∧ ∀ j i, M.Nr (B.p i) (B.m i) (g j) (x j i) := by
  choose g hg hg' using fun j => hS (x j) (hx j)
  exact ⟨g, hg, hg'⟩

/-- Filling on the board. -/
theorem fill {J : Type*} [Fintype J] (hS : B.Sec Y a) {β s : ι → ℕ}
    (ha : ∀ i, a i ≤ β i) (hβ : ∀ i, κ + s i + 2 ≤ β i) (hm : ∀ i, 2 * β i ≤ B.m i)
    (u : J → gen Ω) (hs : ∀ i, lat (s i) ≤ genMod (fun j => M.vP (B.p i) (u j)) (B.m i))
    (hu : ∀ j i, M.KH (B.p i) (B.m i) (u j)) (x : B.V M.n)
    (hx : ∀ i, Dv (β i + G.R * β i + κ + s i : ℕ) (x i)) :
    ∃ (h : Fin G.J → Fin G.R → gen Ω) (k : J × Fin G.J → gen Ω),
      (∀ j r, h j r ∈ Y) ∧ (∀ ij, k ij ∈ Y) ∧
        ∀ i, M.IsV (B.p i) (B.m i) (x i) (fillElt h k u) := by
  obtain ⟨h, hh, hh'⟩ := hS.pi (fun jr : Fin G.J × Fin G.R => fun i => (B.L i).inner (β i) jr.1 jr.2)
    fun jr i => ((B.L i).dv_inner _ _).mono (by exact_mod_cast ha i)
  choose y hy hy' using fun i => (B.L i).fill (fun j => dv_vP (B.L i).hq (u j)) (hs i) (hβ i)
    (hm i) le_rfl (h := fun j r => h (j, r)) (fun j r => hh' (j, r) i) (hx i)
  obtain ⟨k, hk, hk'⟩ := hS.pi (fun ij i => y i ij) fun ij i => (hy i ij).mono
    (by exact_mod_cast ha i)
  exact ⟨fun j r => h (j, r), k, fun _ _ => hh _, hk, fun i => hy' i k u (fun ij => hk' ij i)
    fun j => ⟨hu j i, by rw [sub_self]; exact Dv.zero _⟩⟩

/-- Cleaning on the board in `N` steps. -/
theorem clean (hS : B.Sec Y a) {γ δ : ι → ℕ} (ha : ∀ i, a i ≤ γ i)
    (hγ : ∀ i, 3 * κ + δ i ≤ γ i) (hm : ∀ i, γ i ≤ B.m i) (N : ℕ)
    (hN : ∀ i, B.m i ≤ γ i + N * δ i + γ i + κ) (x : B.V M.𝔤.D)
    (hx : ∀ i, Dv (γ i + γ i + κ : ℕ) (x i)) :
    ∃ (c : Fin G.Jb → gen Ω) (k : Fin N → Fin G.Jb → gen Ω), (∀ j, c j ∈ Y) ∧
      (∀ n j, k n j ∈ Y) ∧ ∀ i, M.Clean (B.p i) (γ i) (B.m i) (B.m i) (x i)
        (List.ofFn fun n => cleanElt c (k n)).prod := by
  obtain ⟨c, hc, hc'⟩ := hS.pi (fun j i => (B.L i).first (γ i) j)
    fun j i => ((B.L i).dv_first j).mono (by exact_mod_cast ha i)
  obtain ⟨f, hf, hg⟩ := greedy
    (fun n g => ∀ i, M.Clean (B.p i) (γ i) (B.m i) (γ i + n * δ i + γ i + κ) (x i) g)
    (fun _ => {g | ∃ k : Fin G.Jb → gen Ω, (∀ j, k j ∈ Y) ∧ g = cleanElt c k})
    (fun n g hg => by
      choose y hy hy' using fun i => (B.L i).clean_step (hγ i) (hm i) (Nat.le_add_right _ _)
        (fun j => hc' j i) (hg i)
      obtain ⟨k, hk, hk'⟩ := hS.pi (fun j i => y i j) fun j i => (hy i j).mono (by
        have := ha i; have := hm i; omega)
      refine ⟨_, ⟨k, hk, rfl⟩, fun i => ?_⟩
      have := hy' i k fun j => hk' j i
      rwa [show γ i + (n + 1) * δ i = γ i + n * δ i + δ i by ring])
    (fun i => by simpa using (B.L i).clean_one (hx i)) N
  choose k hk hk' using hf
  refine ⟨c, k, hc, hk, fun i => ?_⟩
  rw [← funext hk']
  have := hg i
  rwa [AffModel.Clean, min_eq_right (hN i), ← min_self (B.m i)] at this

end Board


/-- Combining a clean element with a vector. -/
theorem AffModel.combine {p : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) {m : ℕ} {g h : gen Ω}
    {w : PVec p M.n} (hh : M.IsV p m (w - M.vP p g) h) :
    M.KH p m ((h * g)⁻¹ * g) ∧ Dv m (M.vP p (h * g) - w) := by
  refine ⟨?_, ?_⟩
  · have := (KH.conj hq (inv_mem hh.1) g⁻¹)
    rwa [show g⁻¹ * h⁻¹ * g⁻¹⁻¹ = (h * g)⁻¹ * g by group] at this
  · rw [vP_mul]
    convert hh.2.add (dv_act hq hh.1 (dv_vP hq g)) using 1
    abel

end

end Shared
