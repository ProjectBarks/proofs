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

public import SuperApproximation.Calculus.Shift
public import SuperApproximation.Extraction.Lattices
public import SuperApproximation.SumProduct.Frame
public import SuperApproximation.Local.Select

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open SuperApproximation (gen InSInt)
open Shared (QMat QVec PMat toP IntM IntV LieModel Model pexp plog DvdS moduli ball gens)
open Calculus.LieLat (Gen GenMod brSum adSum Spreads Fam)
open scoped NumberField
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Calculus.Ad.Comp
open Module (finrank)

/-! # Carrier and directions -/

section Comb
variable {p D : ℕ} [hp : Fact p.Prime] {J : Type*} [Fintype J]

/-- `x` is a combination of the `w l` with coefficients in `p^s ℤ_p`. -/
def Cmb (w : J → PMat p D) (s : ℤ) (x : PMat p D) : Prop :=
  ∃ r : J → ℚ_[p], (∀ l, Ds s (r l)) ∧ ∑ l, r l • w l = x

namespace Cmb
variable {w : J → PMat p D} {s s' : ℤ} {x y : PMat p D}

theorem zero (w : J → PMat p D) (s : ℤ) : Cmb w s 0 := ⟨0, fun _ => Ds.zero s, by simp⟩
theorem mono (h : Cmb w s x) (hs : s' ≤ s) : Cmb w s' x :=
  let ⟨r, hr, e⟩ := h; ⟨r, fun l => (hr l).mono hs, e⟩
theorem add (h : Cmb w s x) (h' : Cmb w s y) : Cmb w s (x + y) := by
  obtain ⟨r, hr, rfl⟩ := h; obtain ⟨r', hr', rfl⟩ := h'
  exact ⟨r + r', fun l => (hr l).add (hr' l), by simp [add_smul, sum_add_distrib]⟩
theorem smul {a : ℚ_[p]} (ha : Ds s' a) (h : Cmb w s x) : Cmb w (s' + s) (a • x) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨fun l => a * r l, fun l => ha.mul (hr l), by simp [smul_sum, mul_smul]⟩
theorem smul' {a : ℚ_[p]} (ha : Ds 0 a) (h : Cmb w s x) : Cmb w s (a • x) :=
  (h.smul ha).mono (by omega)
theorem sub (h : Cmb w s x) (h' : Cmb w s y) : Cmb w s (x - y) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℚ_[p] y]; exact h.add (h'.smul' Ds.one.neg)
theorem sc (i : ℤ) (h : Cmb w s x) : Cmb w (i + s) (sc i x) := h.smul (Ds.zpow i)
theorem single (w : J → PMat p D) (l : J) : Cmb w 0 (w l) := by
  classical
  refine ⟨Pi.single l 1, fun k => ?_, by simp [Pi.single_apply]⟩
  by_cases hk : k = l
  · subst hk; simpa using Ds.one
  · rw [Pi.single_eq_of_ne hk]; exact Ds.zero 0
theorem cons {n : ℕ} {w : Fin n → PMat p D} (z : PMat p D) (h : Cmb w s x) :
    Cmb (Fin.cons z w : Fin (n + 1) → PMat p D) s x := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨Fin.cons 0 r, fun l => Fin.cases (Ds.zero s) hr l, by simp [Fin.sum_univ_succ]⟩
theorem sum {ι : Type*} {t : Finset ι} {f : ι → PMat p D} (h : ∀ a ∈ t, Cmb w s (f a)) :
    Cmb w s (∑ a ∈ t, f a) := sum_induction f (Cmb w s) (fun _ _ => add) (zero w s) h

end Cmb

/-- `p^e L ⊆ ∑ ℤ_p w l`. -/
def Spans (M : LieLat p D) (w : J → PMat p D) (e : ℤ) : Prop :=
  ∀ s, ∀ x ∈ M.F (s + e), Cmb w s x

theorem spans_of {M : LieLat p D} {w : J → PMat p D} {e : ℤ}
    (h : ∀ x ∈ M.F 0, Cmb w 0 (sc e x)) : Spans M w e := fun s x hx => by
  have := (h _ (LieLat.sc_mem' (i := -(s + e)) hx (by omega))).sc s
  rwa [sc_sc, sc_sc, show s + e + -(s + e) = 0 by ring, sc_zero, add_zero] at this

/-- The valuation of a linear map on a lattice. -/
theorem exists_val_on {M : LieLat p D} {s : ℤ} (R : PMat p D →ₗ[ℚ_[p]] PMat p D)
    (h : ∃ x ∈ M.F s, R x ≠ 0) :
    ∃ (j : ℤ) (y : PMat p D), y ∈ M.F s ∧ (∀ x ∈ M.F s, Dp j (R x)) ∧ ¬ Dp (j + 1) (R y) := by
  obtain ⟨x, hx, h0⟩ := h
  obtain ⟨c, hc⟩ := exists_lossMM R
  obtain ⟨i, hi⟩ := Dp.exists_bound (R x)
  obtain ⟨v, -, -, hv'⟩ := exists_dp_val hi h0
  obtain ⟨j, hj, hj'⟩ := Int.exists_greatest_of_bdd (P := fun j => ∀ x ∈ M.F s, Dp j (R x))
    ⟨v, fun j hj => not_lt.1 fun hlt => hv' ((hj x hx).mono hlt)⟩
    ⟨s - c, fun x hx => hc s x (LieLat.F_dp hx)⟩
  have : ¬ ∀ x ∈ M.F s, Dp (j + 1) (R x) := fun h => by have := hj' _ h; omega
  push Not at this
  obtain ⟨y, hy, hy'⟩ := this
  exact ⟨j, y, hy, hj, hy'⟩

/-- A linear form taking the value `1` at `x` and integral on `p^v M_D(ℤ_p)`. -/
theorem exists_dual {v : ℤ} {x : PMat p D} (hx : ¬ Dp (v + 1) x) :
    ∃ ψ : PMat p D →ₗ[ℚ_[p]] ℚ_[p], ψ x = 1 ∧ ∀ i y, Dp i y → Ds (i - v) (ψ y) := by
  obtain ⟨a, b, hab⟩ := exists_ent hx
  refine ⟨(x a b)⁻¹ • ent a b, inv_mul_cancel₀ (Ds.ne_zero hab), fun i y hy => ?_⟩
  exact ds_mul' (Ds.inv hab) (dp_iff.1 hy a b) (by omega)

/-- The partial choice of directions. -/
structure Part (M : LieLat p D) {n : ℕ} (w : Fin n → PMat p D) where
  R : PMat p D →ₗ[ℚ_[p]] PMat p D
  e : ℤ
  e0 : 0 ≤ e
  res : ∀ x ∈ M.F 0, Cmb w 0 (sc e x - R x)
  rk : finrank ℚ_[p] (M.V.map R) + n ≤ finrank ℚ_[p] M.V ∨ ∀ x ∈ M.V, R x = 0

namespace Part
variable {M : LieLat p D} {n : ℕ} {w : Fin n → PMat p D}

def init (w : Fin 0 → PMat p D) : Part M w where
  R := LinearMap.id
  e := 0
  e0 := le_rfl
  res x _ := by simpa using Cmb.zero w 0
  rk := Or.inl (by rw [Submodule.map_id]; omega)

/-- One more direction. -/
theorem step (P : Part M w) {j K : ℤ} (hK : 0 ≤ K) (hj : ∀ x ∈ M.F 0, Dp j (P.R x))
    {z : PMat p D} (hz : z ∈ M.F 0) (hz' : ¬ Dp (j + K) (P.R z)) :
    ∃ P' : Part M (Fin.cons z w : Fin (n + 1) → PMat p D), P'.e ≤ P.e + K := by
  obtain ⟨v, hv1, hv2, -, hv⟩ := exists_dp_cap (hj z hz) hz'
  obtain ⟨ψ, hψ, hψ'⟩ := exists_dual hv
  let R₁ : PMat p D →ₗ[ℚ_[p]] PMat p D := P.R - (ψ ∘ₗ P.R).smulRight (P.R z)
  let R' : PMat p D →ₗ[ℚ_[p]] PMat p D := (p : ℚ_[p]) ^ (v - j) • R₁
  have hR' : ∀ x, R' x = sc (v - j) (P.R x - ψ (P.R x) • P.R z) := fun x => rfl
  refine ⟨⟨R', v - j + P.e, by have := P.e0; omega, fun x hx => ?_, Or.inl ?_⟩, by
    change v - j + P.e ≤ _; omega⟩
  · have h1 : Ds 0 ((p : ℚ_[p]) ^ (v - j) * ψ (P.R x)) :=
      ds_mul' (Ds.zpow _) (hψ' _ _ (hj x hx)) (by omega)
    have h2 : Cmb (Fin.cons z w : Fin (n + 1) → PMat p D) 0 (P.R z) := by
      have := ((Cmb.single (Fin.cons z w : Fin (n + 1) → PMat p D) 0).sc P.e).mono
        (show 0 ≤ P.e + 0 by have := P.e0; omega)
      simpa using this.sub ((P.res z hz).cons z)
    have h3 := ((P.res x hx).cons z).sc (v - j)
    have h4 := (h3.mono (show 0 ≤ v - j + 0 by omega)).add (h2.smul' h1)
    rw [hR']
    convert h4 using 1
    rw [← sc_sc, mul_smul]
    simp only [sc, smul_sub, smul_add]
    abel
  · have hrk : finrank ℚ_[p] (M.V.map P.R) + n ≤ finrank ℚ_[p] M.V :=
      P.rk.resolve_right fun h => hz' (h z (LieLat.F_V hz) ▸ Dp.zero _)
    have hlt : M.V.map R' < M.V.map P.R := by
      refine lt_of_le_of_ne ?_ fun heq => ?_
      · rintro _ ⟨x, hx, rfl⟩
        rw [hR']
        have a1 : P.R x ∈ M.V.map P.R := ⟨x, hx, rfl⟩
        have a2 : P.R z ∈ M.V.map P.R := ⟨z, LieLat.F_V hz, rfl⟩
        have a3 := (M.V.map P.R).sub_mem a1 ((M.V.map P.R).smul_mem (ψ (P.R x)) a2)
        exact (M.V.map P.R).smul_mem ((p : ℚ_[p]) ^ (v - j)) a3
      · have : P.R z ∈ M.V.map R' := heq ▸ Submodule.mem_map_of_mem (LieLat.F_V hz)
        obtain ⟨x, -, hx⟩ := this
        have := congrArg ψ hx
        rw [hR', sc, map_smul, map_sub, map_smul, hψ] at this
        simp at this
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

/-- Skip a direction. -/
def skip (P : Part M w) (h : ∀ x ∈ M.V, P.R x = 0) (z : PMat p D) :
    Part M (Fin.cons z w : Fin (n + 1) → PMat p D) :=
  ⟨P.R, P.e, P.e0, fun x hx => (P.res x hx).cons z, Or.inr h⟩

theorem spans (P : Part M w) (hn : finrank ℚ_[p] M.V ≤ n) : Spans M w P.e := by
  have h : ∀ x ∈ M.V, P.R x = 0 := P.rk.elim (fun h x hx => by
    have : M.V.map P.R = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    have h2 : P.R x ∈ M.V.map P.R := Submodule.mem_map_of_mem hx
    rwa [this, Submodule.mem_bot] at h2) id
  exact spans_of fun x hx => by simpa [h x (LieLat.F_V hx)] using P.res x hx

end Part

theorem br_sum_right {ι : Type*} (S : Finset ι) (f : ι → PMat p D) (y : PMat p D) :
    br y (∑ a ∈ S, f a) = ∑ a ∈ S, br y (f a) := by
  simp [br, sum_mul, mul_sum]

theorem br_neg_right (x y : PMat p D) : br x (-y) = -br x y := by simp [br]; abel

/-- Brackets with a spanning family generate. -/
theorem Spans.gen {M : LieLat p D} {K : Type*} [Fintype K] {w : J → PMat p D}
    {f : K → PMat p D} {e χ : ℤ} (h : Spans M w e) (hf : M.Fam 0 f)
    (hg : M.Gen (brSum f) 0 χ) : M.Gen (brSum w) 0 (e + χ) := fun t ht => by
  obtain ⟨z, hz, rfl⟩ := hg.brSum_shift e t (LieLat.F_le ht (by omega))
  choose r hr hrz using fun k => h 0 (z k) (LieLat.F_le (hz k) (by omega))
  refine ⟨fun l => -∑ k, r k l • f k, fun l => neg_mem (sum_mem fun k _ => ?_), ?_⟩
  · obtain ⟨r', hr'⟩ := (hr k l).toPint
    rw [← hr']; exact LieLat.F_psmul (hf k) r'
  · simp only [brSum, ← hrz, br_sum_right, br_smul_right, br_sum_right, br_neg_right,
      ← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [br_swap, smul_neg, neg_neg]
end Comb

section Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔤 : LieModel}

theorem finrank_V_le (κ : Comp p 𝔤) : finrank ℚ_[p] κ.lat.V ≤ 𝔤.D := by
  have : Function.Injective ((unq p 𝔤).comp κ.lat.V.subtype) := fun x y h => Subtype.ext (by
    have h' : unq p 𝔤 x = unq p 𝔤 y := h
    rw [← adq_unq (V_Vq x.2), h', adq_unq (V_Vq y.2)])
  simpa using LinearMap.finrank_le_finrank_of_injective this

theorem exists_F_of_V {κ : Comp p 𝔤} {x : PMat p 𝔤.D} (hx : x ∈ κ.V) :
    ∃ i : ℤ, sc i x ∈ κ.lat.F 0 := by
  obtain ⟨c, hc⟩ := (evB_dp x).get
  exact ⟨c, mk_F (sc_mem_sub hx _) (dp_sc.2 hc) (by omega)⟩

theorem map_sc {D : ℕ} (R : PMat p D →ₗ[ℚ_[p]] PMat p D) (i : ℤ) (x : PMat p D) :
    R (sc i x) = sc i (R x) := map_smul R _ x

end Loc

/-- Choice with a side condition. -/
theorem choose_if {ι : Type*} {α : ι → Sort*} [∀ i, Nonempty (α i)] {Q : ι → Prop}
    {P : ∀ i, α i → Prop} (h : ∀ i, Q i → ∃ a, P i a) : ∃ a : ∀ i, α i, ∀ i, Q i → P i (a i) := by
  classical
  have : ∀ i, ∃ a, Q i → P i a := fun i => by
    by_cases hi : Q i
    · obtain ⟨a, ha⟩ := h i hi; exact ⟨a, fun _ => ha⟩
    · exact ⟨Classical.ofNonempty, fun h => absurd h hi⟩
  exact Classical.skolem.1 this

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

namespace Cfg
variable {M : Model q₀ d Ω} {X : Cfg M}

/-- The vectors at a component. -/
abbrev Vc (i : X.I) : Type := PMat (pr i) M.𝔤.D

/-- The normalized logarithm. -/
def x0 (i : X.I) (b : gen Ω) (v : ℤ) : Vc i := sc (-v) (lg i b)

theorem exists_val {i : X.I} {g : gen Ω} {s : ℤ} (hg : g ∈ X.S.H)
    (h : lg i g ∉ (cp i).lat.F s) :
    ∃ v, dp X.na i ≤ v ∧ v < s ∧ lg i g ∈ (cp i).lat.F v ∧ lg i g ∉ (cp i).lat.F (v + 1) := by
  have hV := F_V (lg_mem' hg i)
  obtain ⟨v, h1, h2, h3, h4⟩ := exists_dp_cap (F_dp (lg_mem' hg i)) (not_dp_of_not_F hV h)
  exact ⟨v, h1, h2, mem_F.2 ⟨hV, h3⟩, fun h => h4 (F_dp h)⟩

theorem x0_mem {i : X.I} {b : gen Ω} {v : ℤ} (h : lg i b ∈ (cp i).lat.F v) :
    x0 i b v ∈ (cp i).lat.F 0 := LieLat.sc_mem' h (by omega)
theorem x0_not_mem {i : X.I} {b : gen Ω} {v : ℤ} (h : lg i b ∉ (cp i).lat.F (v + 1)) :
    x0 i b v ∉ (cp i).lat.F 1 := fun h' => h (by
  simpa [x0, sc_sc_neg] using LieLat.sc_mem' (k := v + 1) h' (i := v) rfl)

/-- The action of `g` on a component. -/
def act (i : X.I) (g : gen Ω) (x : Vc i) : Vc i := apq (pr i) M.𝔤 (gP (pr i) M g) x

/-- The next test in the choice of directions. -/
theorem dir_step {i : X.I} {x : Vc i} (hx : x ∈ (cp i).lat.F 0) (hx' : x ∉ (cp i).lat.F 1)
    {n : ℕ} {w : Fin n → Vc i} (P : Part (cp i).lat w) :
    ∃ τ : Test i, ∀ g, τ.Ok 1 g →
      ∃ P' : Part (cp i).lat (Fin.cons (act i g x) w : Fin (n + 1) → Vc i),
        P'.e ≤ P.e + dp 2 i := by
  by_cases h : ∃ y ∈ (cp i).lat.F 0, P.R y ≠ 0
  · obtain ⟨j, y, hy, hj, hy'⟩ := exists_val_on P.R h
    obtain ⟨o, ho, hod, rfl⟩ := (gd i).move (cp i) 0 0 x y hx hx' hy
    refine ⟨⟨P.R ∘ₗ (apB (p := pr i) (𝔤 := M.𝔤)).flip x, 0, X.c + j + 1,
      ⟨sc X.c o, sc_mem_sub ho.1 _, dp_sc' hod (by omega), fun h => hy' ?_⟩, false⟩,
      fun g hg => ?_⟩
    · change Dp _ (P.R (apq _ _ (sc X.c o) x)) at h
      rw [apq_sc, map_sc] at h
      exact dp_of_sc h (by omega)
    · have h1 := Test.ok_of rfl hg
      change ¬ Dp (X.c + j + 1 + dp 1 i) (P.R (act i g x) - 0) at h1
      rw [sub_zero, show (X.c : ℤ) + j + 1 + dp 1 i = j + (X.c + 1 + dp 1 i) by ring] at h1
      have h2 := c_le_dp (le_refl 1) i
      have h3 : dp 2 i = dp 1 i + dp 1 i := dp_add 1 1 i
      obtain ⟨P', hP'⟩ := P.step (by omega) hj (conj_F g i hx) h1
      exact ⟨P', by omega⟩
  · push Not at h
    refine ⟨Test.skip i, fun g _ => ⟨P.skip (fun y hy => ?_) _, ?_⟩⟩
    · obtain ⟨k, hk⟩ := exists_F_of_V (κ := cp i) hy
      have := h _ hk
      rw [map_sc] at this
      rw [← sc_neg_sc k (P.R y), this, sc_zero']
    · exact le_add_of_nonneg_right (dp_nonneg 2 i)

/-- A carrier and directions spanning the components in `C`. -/
structure Dirs (X : Cfg M) where
  b : gen Ω
  g : Fin M.𝔤.D → gen Ω
  C : Finset X.I
  v : X.I → ℤ
  e : X.I → ℤ
  bH : b ∈ X.S.H
  hv : ∀ i ∈ C, dp X.na i ≤ v i
  mem : ∀ i ∈ C, lg i b ∈ (cp i).lat.F (v i)
  nmem : ∀ i ∈ C, lg i b ∉ (cp i).lat.F (v i + 1)
  e0 : ∀ i ∈ C, 0 ≤ e i
  span : ∀ i ∈ C, Spans (cp i).lat (fun l => act i (g l) (x0 i b (v i))) (e i)

/-- The choice of a carrier and directions. -/
theorem exists_dirs {A B : Set (gen Ω)} {nb : ℕ} {θ θ' : ℝ} (hB : Picks (X := X) B nb θ')
    (hBH : B ⊆ X.S.H) (hA : Picks (X := X) A 1 θ) (C : Finset X.I) :
    ∃ Dd : Dirs X, Dd.b ∈ B ∧ (∀ l, Dd.g l ∈ A) ∧ Dd.C ⊆ C ∧
      wt C ≤ wt Dd.C + θ' + M.𝔤.D * θ ∧
      ∀ i ∈ Dd.C, Dd.v i < dp (nb + 1) i ∧ Dd.e i ≤ dp (2 * M.𝔤.D) i := by
  obtain ⟨b, hb, C₁, hC₁, hw₁, hok⟩ := hB C Test.car
  have hbH : b ∈ X.S.H := hBH hb
  obtain ⟨v, hv⟩ := choose_if (Q := (· ∈ C₁)) fun i hi =>
    exists_val hbH (Test.not_mem_of_car hbH (hok i hi))
  have key : ∀ n : ℕ, ∃ (g : Fin n → gen Ω) (C' : Finset X.I), (∀ l, g l ∈ A) ∧ C' ⊆ C₁ ∧
      wt C₁ ≤ wt C' + n * θ ∧ ∀ i ∈ C',
        ∃ P : Part (cp i).lat (fun l => act i (g l) (x0 i b (v i))), P.e ≤ n * dp 2 i := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, C₁, fun l => l.elim0, subset_rfl, by simp,
        fun i _ => ⟨Part.init _, by simp [Part.init]⟩⟩
    | succ n ih =>
      obtain ⟨g, C', hg, hC', hw, hP⟩ := ih
      have : ∀ i : X.I, Nonempty (Test i) := fun i => ⟨Test.skip i⟩
      obtain ⟨τ, hτ⟩ := choose_if (Q := (· ∈ C')) (P := fun i τ => ∀ g', Test.Ok τ 1 g' →
        ∃ P' : Part (cp i).lat (fun l => act i ((Fin.cons g' g : Fin (n + 1) → gen Ω) l)
          (x0 i b (v i))), P'.e ≤ (n + 1 : ℕ) * dp 2 i) fun i hi => by
        obtain ⟨P, hPe⟩ := hP i hi
        obtain ⟨-, -, h3, h4⟩ := hv i (hC' hi)
        obtain ⟨τ, hτ⟩ := dir_step (x0_mem h3) (x0_not_mem h4) P
        refine ⟨τ, fun g' hg' => ?_⟩
        have e : (fun l => act i ((Fin.cons g' g : Fin (n + 1) → gen Ω) l) (x0 i b (v i))) =
            Fin.cons (act i g' (x0 i b (v i))) fun l => act i (g l) (x0 i b (v i)) := by
          funext l; refine Fin.cases rfl (fun _ => rfl) l
        rw [e]
        obtain ⟨P', hP'⟩ := hτ g' hg'
        exact ⟨P', by push_cast; linarith⟩
      obtain ⟨g', hg', C'', hC'', hw', hok'⟩ := hA C' τ
      exact ⟨Fin.cons g' g, C'', Fin.cases hg' hg, hC''.trans hC', by push_cast; linarith,
        fun i hi => hτ i (hC'' hi) g' (hok' i hi)⟩
  obtain ⟨g, C', hg, hC', hw, hP⟩ := key M.𝔤.D
  obtain ⟨e, he⟩ := choose_if (Q := (· ∈ C')) (P := fun i (e : ℤ) => 0 ≤ e ∧
    e ≤ dp (2 * M.𝔤.D) i ∧ Spans (cp i).lat (fun l => act i (g l) (x0 i b (v i))) e)
    fun i hi => by
      obtain ⟨P, hPe⟩ := hP i hi
      exact ⟨P.e, P.e0, by rw [mul_comm, dp_mul]; exact hPe, P.spans (finrank_V_le _)⟩
  exact ⟨⟨b, g, C', v, e, hbH, fun i hi => (hv i (hC' hi)).1, fun i hi => (hv i (hC' hi)).2.2.1,
    fun i hi => (hv i (hC' hi)).2.2.2, fun i hi => (he i hi).1, fun i hi => (he i hi).2.2⟩,
    hb, hg, hC'.trans hC₁, by linarith, fun i hi => ⟨(hv i (hC' hi)).2.1, (he i hi).2.1⟩⟩

namespace Dirs
variable (Dd : Dirs X) {i : X.I}

/-- The shifted carriers. -/
def w (l : Fin M.𝔤.D) : gen Ω := Dd.g l * Dd.b * (Dd.g l)⁻¹

theorem wH (l : Fin M.𝔤.D) : Dd.w l ∈ X.S.H := conj_mem _ Dd.bH

theorem lg_w (l : Fin M.𝔤.D) (i : X.I) :
    lg i (Dd.w l) = sc (Dd.v i) (act i (Dd.g l) (x0 i Dd.b (Dd.v i))) := by
  rw [w, lg_conj _ Dd.bH, act, x0, apq_sc', sc_sc_neg]

theorem w_ball {A : Set (gen Ω)} {B : ℕ} (hb : Dd.b ∈ ball A B) (hg : ∀ l, Dd.g l ∈ A)
    (l : Fin M.𝔤.D) : Dd.w l ∈ ball A (1 + B + 1) := ball_conj (ball_of_mem (hg l)) hb

theorem fam (hi : i ∈ Dd.C) : (cp i).lat.Fam (Dd.v i) fun l => lg i (Dd.w l) := fun l =>
  lg_conj_F _ Dd.bH (Dd.mem i hi)

theorem gen (hi : i ∈ Dd.C) :
    (cp i).lat.Gen (brSum fun l => lg i (Dd.w l)) 0 (Dd.v i + (Dd.e i + X.c)) := by
  obtain ⟨f, hf, hg⟩ := (gd i).gen (cp i)
  have := ((Dd.span i hi).gen hf hg).brSum_scale (Dd.v i)
  simp only [lg_w]
  rwa [add_comm]

/-- The generation hypothesis of the shift. -/
theorem genMod (hi : i ∈ Dd.C) (he : Dd.e i + X.c + 9 ≤ dp X.na i) (s m : ℤ) :
    (cp i).lat.GenMod (adSum fun l => lg i (Dd.w l)) s (Dd.v i + (Dd.e i + X.c)) m :=
  LieLat.Gen.adSum_all (Sys.base_of_le (S := X.S) (Dd.hv i hi)) (Dd.fam hi) (Dd.gen hi)
    (by rw [ω_eq]; have := Dd.hv i hi; omega) m s

end Dirs
end Cfg

end

end Calculus.Ad
