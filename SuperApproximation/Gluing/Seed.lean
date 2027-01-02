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

public import SuperApproximation.Gluing.Cases

/-!
# The choice of a seed in one round of the gluing
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Gl

open Finset
open SuperApproximation (gen)
open Shared (PMat Model ball sqIn mul_mem_ball inv_mem_ball one_mem_ball mem_ball)
open Calculus (Dp LieLat sc lmul sc_nat Sys DvdPow)
open Calculus.LieLat (F_le F_trans F_symm F_of_sub sc_mem' lmul_congr lmul_sub)
open Calculus.Ad
open Calculus.Ad.Cfg
open Classical

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

theorem of_zsmul_mem_F {p : ℕ} [Fact p.Prime] {𝔤 : Shared.LieModel} {κ : Comp p 𝔤} {D : ℤ}
    {k : ℕ} {z : ℤ} {v : PMat p 𝔤.D} (hD : DvdPow p D k) (h : D • v ∈ κ.lat.F (z + k)) :
    v ∈ κ.lat.F z := by
  obtain ⟨r, hr⟩ := hD
  refine of_pow_mem_F k ?_
  have := Calculus.LieLat.F_psmul h r
  rwa [← Int.cast_smul_eq_zsmul ℤ_[p], smul_smul, mul_comm, hr, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul] at this

theorem Seed.mono' {X : Cfg M} {P : gen Ω → Finset X.I → Prop} {C C' : Finset X.I} {w w' : ℝ}
    (h : ∃ y, ∃ U ⊆ C', w' ≤ wt U ∧ P y U) (hC : C' ⊆ C) (hw : w ≤ w') :
    ∃ y, ∃ U ⊆ C, w ≤ wt U ∧ P y U :=
  let ⟨y, U, hU, hwU, hP⟩ := h; ⟨y, U, hU.trans hC, hw.trans hwU, hP⟩

namespace Rnd
variable {X : Cfg M} (R : Rnd X)

/-- `y` is shallow at `i`. -/
def Sh (i : X.I) (y : gen Ω) : Prop := ¬ At i (dp (R.E + 1) i) y

/-- There is a seed of length `L` that is shallow on weight `w` of `C`. -/
def Seed (L : ℕ) (C : Finset X.I) (w : ℝ) : Prop :=
  ∃ y, ∃ U ⊆ C, w ≤ wt U ∧ y ∈ ball R.A L ∧ y ∈ R.K ∧ ∀ i ∈ U, R.Sh i y

variable {R}

theorem seed_of {Ω' : Type} [Fintype Ω'] [Nonempty Ω'] {L : ℕ} {C : Finset X.I}
    (y : Ω' → gen Ω) (hy : ∀ x, y x ∈ ball R.A L ∧ y x ∈ R.K)
    (h : ∀ i ∈ C, Quarter fun x => R.Sh i (y x)) : R.Seed L C (wt C / 4) := by
  obtain ⟨x, hx⟩ := exists_avg C u u_nonneg (fun x i => R.Sh i (y x)) h
  exact ⟨y x, _, filter_subset _ _, hx, (hy x).1, (hy x).2, fun i hi => (mem_filter.1 hi).2⟩

theorem Seed.mono {L : ℕ} {C C' : Finset X.I} {w w' : ℝ} (h : R.Seed L C' w') (hC : C' ⊆ C)
    (hw : w ≤ w') : R.Seed L C w := Seed.mono' h hC hw

theorem two_ball (x : R.σ.Q) (g : gen Ω) : R.σ.two x g ∈ ball R.A (R.B + R.B) :=
  mul_mem_ball (R.σ.mem _) (R.σ.mem _)

theorem df_ball (z : R.σ.Q × R.σ.Q) : R.σ.df z ∈ ball R.A (R.B + R.B + R.B) :=
  mul_mem_ball (mul_mem_ball (R.σ.mem _) (R.σ.mem _)) (inv_mem_ball (R.σ.mem _))

theorem E1_le (i : X.I) : dp (R.E + 1) i ≤ mf i := dp_le_mf R.hT i

/-! ### The first case -/

/-- The sample space of the first case. -/
abbrev Smp (R : Rnd X) : Type := (Fin 2000 → R.σ.Q × R.σ.Q) × (Fin 2000 → Bool)

variable (R) in
/-- The summands of the first case. -/
def a1 (ω : R.Smp) (j : Fin 2000) : gen Ω := if ω.2 j then R.σ.df (ω.1 j) else 1

theorem a1_mem (ω : R.Smp) (j : Fin 2000) : R.a1 ω j ∈ R.K := by
  unfold a1; split_ifs
  exacts [R.σ.df_ker _, one_mem _]

theorem a1_ball (ω : R.Smp) (j : Fin 2000) : R.a1 ω j ∈ ball R.A (R.B + R.B + R.B) := by
  unfold a1; split_ifs
  exacts [df_ball _, one_mem_ball]

variable {N : ℕ} (W : X.S.Summer N)

theorem case1 (hN : 2000 ≤ N) {i : X.I} (hκ : W.κ i ≤ X.c) (h : R.Many i) :
    Quarter fun ω => R.Sh i (W.sum' (R.a1 ω)) := by
  refine (quarter_bsum (fun z => _root_.Calculus.Ad.Cfg.lg i (R.σ.df z)) ((cp i).lat.F (dp R.E i)) h).mono
    fun ω hω H => hω ?_
  have e : Expansion.bsum (fun j => _root_.Calculus.Ad.Cfg.lg i (R.σ.df (ω.1 j))) ω.2 = ∑ j, _root_.Calculus.Ad.Cfg.lg i (R.a1 ω j) :=
    sum_congr rfl fun j _ => by unfold a1; split_ifs <;> simp [lg_one']
  rw [e]
  have h1 : _root_.Calculus.Ad.Cfg.lg i (W.sum' (R.a1 ω)) - W.D • ∑ j, _root_.Calculus.Ad.Cfg.lg i (R.a1 ω j) ∈ (cp i).lat.F (mf i) :=
    W.lg_sum' hN fun j => dg_H (a1_mem ω j)
  have h2 := F_of_sub (F_symm (F_le h1 (E1_le i))) H
  have h3 := c_le_dp (le_refl 1) i
  have h4 : (W.κ i : ℤ) ≤ X.c := by exact_mod_cast hκ
  exact of_zsmul_mem_F (κ := cp i) (W.dvd i) (F_le h2 (by rw [dp_add]; omega))

/-! ### The third case -/

variable (R) in
/-- The family realizing the vectors `x i` for `i ∈ C`. -/
def fam3 (C : Finset X.I) (x : ∀ i : X.I, LV (_root_.Calculus.Ad.Cfg.pr i) M.𝔤) : X.S.Vec := fun j =>
  if h : ∃ i ∈ C, i.1 = j.1 then emb h.choose.1 (x h.choose) j else 0

theorem fam3_eq {C : Finset X.I} (hC : Thin C) (x : ∀ i : X.I, LV (_root_.Calculus.Ad.Cfg.pr i) M.𝔤) {i : X.I}
    (hi : i ∈ C) (κ : Comp (_root_.Calculus.Ad.Cfg.pr i) M.𝔤) : fam3 C x ⟨i.1, κ⟩ = x i κ := by
  have h : ∃ i' ∈ C, i'.1 = (⟨i.1, κ⟩ : X.I).1 := ⟨i, hi, rfl⟩
  rw [fam3, dite_eq_left h]
  have e : h.choose = i := hC _ h.choose_spec.1 i hi (congrArg Subtype.val h.choose_spec.2)
  rw [e, emb_same]

theorem fam3_mem {C : Finset X.I} {x : ∀ i : X.I, LV (_root_.Calculus.Ad.Cfg.pr i) M.𝔤}
    (hx : ∀ i ∈ C, Lat (loc R.Q i.1) (dp R.ζ i) (x i)) :
    ∀ j ∈ R.Q, fam3 C x j ∈ (cp j).lat.F (dp R.ζ j) := fun j hj => by
  unfold fam3
  split_ifs with h
  · exact emb_mem (Q := R.Q) (ζ := R.ζ) (hx _ h.choose_spec.1) j hj
  · exact zero_mem _

theorem y3_mem (γ : gen Ω) {h₀ : gen Ω} (hh : h₀ ∈ R.G) (x : R.σ.Q) : R.y3 γ h₀ x ∈ R.K := by
  have h1 : _ ∈ R.K := conj_mem_deep γ (R.σ.two_spec x hh)
  have h2 : _ ∈ R.K := R.σ.two_spec x (conj_mem_deep γ hh)
  have : _ ∈ R.K := conj_mem_deep (γ * h₀ * γ⁻¹) (mul_mem (inv_mem h1) h2)
  rwa [show γ * h₀ * γ⁻¹ * ((γ * ((R.σ.two x h₀)⁻¹ * h₀) * γ⁻¹)⁻¹ *
    ((R.σ.two x (γ * h₀ * γ⁻¹))⁻¹ * (γ * h₀ * γ⁻¹))) * (γ * h₀ * γ⁻¹)⁻¹ = R.y3 γ h₀ x by
    unfold y3; group] at this



/-! ### All cases -/

/-- The length of a seed. -/
def slen (len B : ℕ) : ℕ := len * (B + B + B) + (B + B + B + B + 4)

variable (R) in
/-- The second case applies at `i`. -/
def IsDeep (i : X.I) : Prop :=
  ∃ u S, R.σ.Near (R.Ki i) (R.Ni i) u S ∧ R.Deep i u

/-- The choice of a seed. -/
theorem exists_seed (hN : 2000 ≤ N) (hκ : ∀ i, W.κ i ≤ X.c) {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    {B' : Set (gen Ω)} (hB : Picks (X := X) B' R.k ϑ) (hBG : B' ⊆ R.G)
    (hBA : B' ⊆ ball R.A 2) (hA : Picks (X := X) R.A 1 ϑ) {C : Finset X.I} (hC : Thin C)
    (hCQ : ∀ i ∈ C, i ∉ R.Q) : R.Seed (slen W.len R.B) C ((wt C / 3 - ϑ) / 4) := by
  have hL : R.B + R.B + R.B + R.B + 4 ≤ slen W.len R.B := Nat.le_add_left _ _
  rcases three_cases u C R.Many R.IsDeep with h | h | h
  · change wt C / 3 ≤ wt _ at h
    exact (seed_of (fun ω => W.sum' (R.a1 ω)) (fun ω => ⟨Shared.ball_le
      (Nat.le_add_right _ _) (W.sum'_mem_ball (a1_ball ω)), W.sum'_mem (a1_mem ω)⟩)
      fun i hi => case1 W hN (hκ i) (mem_filter.1 hi).2).mono (filter_subset _ _) (by linarith)
  · set C₂ := C.filter fun i => ¬ R.Many i ∧ R.IsDeep i
    change wt C / 3 ≤ wt C₂ at h
    obtain ⟨g, hg, C', hC', hw, hok⟩ := hB C₂ Test.car
    have hgG : g ∈ R.G := hBG hg
    refine (seed_of (R.y2 g) (fun x => ⟨Shared.ball_le (le_trans ?_ hL)
      (mul_mem_ball (hBA hg) (inv_mem_ball (two_ball x g))), ?_⟩) fun i hi => ?_).mono
      (hC'.trans (filter_subset _ _)) (by linarith)
    · omega
    · have : _ ∈ R.K := conj_mem_deep g (R.σ.two_spec x hgG)
      rwa [show g * ((R.σ.two x g)⁻¹ * g) * g⁻¹ = R.y2 g x by unfold y2; group] at this


    · obtain ⟨u, S, Nn, hd⟩ := (mem_filter.1 (hC' hi)).2.2
      exact case2 Nn hd hgG (hok i hi)
  · set C₃ := C.filter fun i => ¬ R.Many i ∧ ¬ R.IsDeep i
    change wt C / 3 ≤ wt C₃ at h
    have hC₃ : C₃ ⊆ C := filter_subset _ _
    have h3 : ∀ i ∈ C₃, Nonempty (C3 i R) := fun i hi => by
      obtain ⟨hi, h1, h2⟩ := mem_filter.1 hi
      obtain ⟨u, S, Nn⟩ := (R.dich i).resolve_left h1
      exact (case3 Nn (hCQ i hi)).resolve_left fun hd => h2 ⟨u, S, Nn, hd⟩
    let τ : ∀ i : X.I, Test i := fun i => if h : i ∈ C₃ then (h3 i h).some.τ else Test.skip i
    let x : ∀ i : X.I, LV (_root_.Calculus.Ad.Cfg.pr i) M.𝔤 := fun i => if h : i ∈ C₃ then (h3 i h).some.x₀ else 0
    obtain ⟨γ, hγ, C', hC', hw, hok⟩ := hA C₃ τ
    have hx : ∀ i ∈ C₃, Lat (loc R.Q i.1) (dp R.ζ i) (x i) := fun i hi => by
      simp only [x, dite_eq_left hi]; exact (h3 i hi).some.hx₀
    obtain ⟨hh, hr⟩ := rz_spec R.hF (fam3_mem hx)
    set h₀ := rz R.hF (fam3 C₃ x)
    refine (seed_of (R.y3 γ h₀) (fun z => ⟨Shared.ball_le (le_trans ?_ hL)
      (mul_mem_ball (mul_mem_ball (mul_mem_ball (mem_ball hγ le_rfl) (two_ball z h₀))
        (inv_mem_ball (mem_ball hγ le_rfl))) (inv_mem_ball (two_ball z _))), y3_mem γ hh z⟩)
      fun i hi => ?_).mono (hC'.trans hC₃) (by linarith)
    · omega
    · have hi3 := hC' hi
      have hok' := hok i hi
      simp only [τ, dite_eq_left hi3] at hok'
      refine (h3 i hi3).some.spec γ h₀ hok' hh fun κ hκ => ?_
      have := hr ⟨i.1, κ⟩ (mem_loc.1 hκ)
      rwa [fam3_eq (hC.mono hC₃) x hi3, show x i = (h3 i hi3).some.x₀ from dite_eq_left hi3]
        at this

end Rnd

end

end StrongApprox.Gl
