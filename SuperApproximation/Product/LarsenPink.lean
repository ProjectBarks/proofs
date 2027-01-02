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

public import SuperApproximation.Product.Ultraproduct

/-!
# The Larsen-Pink inequality for approximate subgroups

In an ultraproduct of finite groups acting densely on an absolutely simple factor, a subset of
a ball around a generating set `X` whose limit has dimension `k` has at most
`|X| ^ (k / d + o(1))` elements, provided the balls have size `|X| ^ (1 + o(1))`.
-/

@[expose] public section

set_option linter.all false

open Matrix Module Filter Shared.Dim Shared.Dim.LP
open StrongApprox (ev_all ev_ex)
open Shared (LieModel ball)

namespace ProductTheory

noncomputable section

section Ball
variable {G : Type} [Group G] {X : Set G} {j k : ℕ} {g h : G}

theorem b_one : (1 : G) ∈ ball X j := ⟨[], Nat.zero_le _, by simp, rfl⟩

theorem b_mem (hg : g ∈ X) : g ∈ ball X 1 := ⟨[g], le_rfl, by simpa using Or.inl hg, by simp⟩

theorem b_le (hjk : j ≤ k) : ball X j ⊆ ball X k := fun _ ⟨l, hl, hm, e⟩ => ⟨l, hl.trans hjk, hm, e⟩

theorem b_mul (hg : g ∈ ball X j) (hh : h ∈ ball X k) : g * h ∈ ball X (j + k) := by
  obtain ⟨l, hl, hm, rfl⟩ := hg
  obtain ⟨l', hl', hm', rfl⟩ := hh
  exact ⟨l ++ l', by simp; omega, fun a ha => (List.mem_append.1 ha).elim (hm a) (hm' a), by simp⟩

theorem b_inv (hg : g ∈ ball X j) : g⁻¹ ∈ ball X j := by
  obtain ⟨l, hl, hm, rfl⟩ := hg
  refine ⟨(l.map (·⁻¹)).reverse, by simpa using hl, fun a ha => ?_, (List.prod_inv_reverse l).symm⟩
  simp only [List.mem_reverse, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  simpa using (hm b hb).symm

theorem b_conj {t : G} (hg : g ∈ ball X j) (ht : t ∈ ball X k) :
    g * t * g⁻¹ ∈ ball X (j + k + j) := b_mul (b_mul hg ht) (b_inv hg)

/-- A generating symmetric set: predicates stable under left multiplication hold everywhere. -/
theorem gen_ind (hX : ∀ x ∈ X, x⁻¹ ∈ X) (hgen : Subgroup.closure X = ⊤) (P : G → Prop)
    (h1 : P 1) (hm : ∀ x ∈ X, ∀ g, P g → P (x * g)) (g : G) : P g := by
  have : g ∈ Subgroup.closure X := hgen ▸ Subgroup.mem_top g
  induction this using Subgroup.closure_induction_left with
  | one => exact h1
  | mul_left x hx y _ ih => exact hm x hx y ih
  | inv_mul_cancel x hx y _ ih => exact hm _ (hX x hx) y ih

end Ball

/-- `a n ≥ N n ^ (α - o(1))` along `U`. -/
def Ge (U : Ultrafilter ℕ) (N : ℕ → ℝ) (a : ℕ → ℕ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), N n ^ (α - ε) ≤ a n

namespace Rep
variable {W : Lim} {ι : Type} [Fintype ι] [DecidableEq ι] (R : Rep W ι)

theorem comm_iff {a b : ∀ n, R.G n} :
    R.σ a * R.σ b = R.σ b * R.σ a ↔ W.Ev fun n => a n * b n = b n * a n := by
  rw [← map_mul, ← map_mul, R.σ_eq]; rfl

/-- A bound on subsets of `A` read on subsets of the groups. -/
def Bd' (N : ℕ → ℝ) (A : ∀ n, Set (R.G n)) (k : ℕ) (α : ℝ) : Prop :=
  ∀ T : ∀ n, Set (R.G n), (∀ n, T n ⊆ A n) → MDim (R.S T) (k + 1) → Le W.U N (fun n => (T n).ncard) α

end Rep

namespace Rep
variable {W : Lim} {𝔤 : LieModel} (R : Rep W (Fin 𝔤.D)) {F : Fac 𝔤 W.K}

theorem σ_inv (hΓ : F.Dense R.Γ) (a : ∀ n, R.G n) : R.σ a⁻¹ = invL (R.σ a) :=
  inv_unique (by rw [← map_mul, mul_inv_cancel, map_one]) (Fac.mul_inv (hΓ.sub (R.σ_mem a)))

theorem σ_conj (hΓ : F.Dense R.Γ) (a b : ∀ n, R.G n) :
    R.σ (fun n => a n * b n * (a n)⁻¹) = R.σ a * R.σ b * invL (R.σ a) := by
  rw [← R.σ_inv hΓ, ← map_mul, ← map_mul]; rfl

theorem σ_conj' (hΓ : F.Dense R.Γ) (a b : ∀ n, R.G n) :
    R.σ (fun n => (a n)⁻¹ * b n * a n) = invL (R.σ a) * R.σ b * R.σ a := by
  rw [← R.σ_inv hΓ, ← map_mul, ← map_mul]; rfl

variable {R}

/-- A symmetric generating set containing `1`. -/
structure Gens (R : Rep W (Fin 𝔤.D)) (X : ∀ n, Set (R.G n)) : Prop where
  one : ∀ n, (1 : R.G n) ∈ X n
  inv : ∀ n, ∀ x ∈ X n, x⁻¹ ∈ X n
  gen : ∀ n, Subgroup.closure (X n) = ⊤

/-- The limit of a generating set generates the limit group up to closure. -/
theorem Gens.lim {X : ∀ n, Set (R.G n)} (hX : R.Gens X) (M : Set (Mat (Fin 𝔤.D) W.K))
    (hM : R.S X ⊆ M) (hmul : ∀ a ∈ M, ∀ b ∈ M, a ∈ R.Γ → b ∈ R.Γ → a * b ∈ M) :
    R.Γ ⊆ mcl (M ∩ R.Γ) := by
  have c1 : ∀ a ∈ M ∩ R.Γ, ∀ b ∈ mcl (M ∩ R.Γ), a * b ∈ mcl (M ∩ R.Γ) := fun a ha b hb =>
    (isMMap_mulL a).cl (S := M ∩ R.Γ) (T := M ∩ R.Γ) (fun b hb => sub_mcl _ ⟨hmul a ha.1 b hb.1 ha.2 hb.2,
      R.mgrp.mul a ha.2 b hb.2⟩) hb
  have c2 : ∀ a ∈ mcl (M ∩ R.Γ), ∀ b ∈ mcl (M ∩ R.Γ), a * b ∈ mcl (M ∩ R.Γ) := fun a ha b hb =>
    (isMMap_mulR b).cl (fun a ha => c1 a ha b hb) ha
  obtain ⟨z, hz⟩ := Lim.lift_mcl (W := W) (M ∩ R.Γ)
  have hz' : ∀ a, R.σ a ∈ mcl (M ∩ R.Γ) ↔ W.Ev fun n => R.ρ n (a n) ∈ z n := fun a => hz _
  have e1 : W.Ev fun n => ∀ x, x ∈ X n → R.ρ n x ∈ z n := ev_all fun a =>
    Ultrafilter.eventually_imp.2 fun ha => (hz' a).1 (sub_mcl _ ⟨hM (R.mem_S.2 ha), R.σ_mem a⟩)
  have e2 : W.Ev fun n => ∀ a b, R.ρ n a ∈ z n → R.ρ n b ∈ z n → R.ρ n (a * b) ∈ z n :=
    ev_all fun a => ev_all fun b => Ultrafilter.eventually_imp.2 fun ha =>
      Ultrafilter.eventually_imp.2 fun hb => (hz' (a * b)).1 (by
        rw [map_mul]; exact c2 _ ((hz' a).2 ha) _ ((hz' b).2 hb))
  intro y hy
  obtain ⟨a, rfl⟩ := R.mem_Γ.1 hy
  refine (hz' a).2 ?_
  filter_upwards [e1, e2] with n h1 h2
  exact gen_ind (hX.inv n) (hX.gen n) (fun g => R.ρ n g ∈ z n) (h1 1 (hX.one n))
    (fun x hx g hg => h2 x g (h1 x hx) hg) (a n)

/-- The Larsen-Pink inequality on a family of layers. -/
theorem lp (hΓ : F.Dense R.Γ) {X : ∀ n, Set (R.G n)} (hX : R.Gens X)
    {A : ℕ → ∀ n, Set (R.G n)} {N : ℕ → ℝ} (hN : Tendsto N W.U atTop)
    (hc : ∀ j, Le W.U N (fun n => (A j n).ncard) 1)
    (hmul : ∀ j, ∃ j', ∀ n, ∀ x ∈ A j n, ∀ g ∈ X n, ∀ s ∈ A j n, ∀ y ∈ A j n,
      x * (g * s⁻¹) * y ∈ A j' n) (k : ℕ) (j : ℕ) : R.Bd' N (A j) k (k / F.d) := by
  have hpos : 0 < F.d := by
    rw [Nat.pos_iff_ne_zero, Fac.d, Ne, Submodule.finrank_eq_zero]
    exact fun h1 => F.ne (F.idem.eq_zero fun x => (Submodule.mem_bot W.K).1 (h1 ▸ Fac.sp_mem x))
  have hdpos : (0 : ℝ) < F.d := by exact_mod_cast hpos
  have hE : LEsc W.U W.π (fun j => R.C (A j)) F.d := by
    classical
    refine R.lesc fun j b T hT hI hn hd hb hb' => ?_
    obtain ⟨s, hs, g, hg, hdim⟩ := hΓ.escape (R.S_sub X)
      (map_one R.σ ▸ R.mem_S.2 (Eventually.of_forall hX.one)) hX.lim (R.S_sub T) hI hn hd hb hb'
    obtain ⟨s, rfl, hs'⟩ := R.exists_of_mem_S hs
    obtain ⟨g, rfl, hg'⟩ := R.exists_of_mem_S hg
    obtain ⟨j', hj'⟩ := hmul j
    let c : ∀ n, R.G n := fun n => if g n ∈ X n ∧ s n ∈ T n then g n * (s n)⁻¹
      else if h : (A j n).Nonempty then h.some⁻¹ else 1
    refine ⟨j', c, fun n x hx y hy => ?_, ?_⟩
    · by_cases h : g n ∈ X n ∧ s n ∈ T n
      · simp only [c, if_pos h]
        exact hj' n x (hT n hx) _ h.1 _ (hT n h.2) y (hT n hy)
      · have h' : (A j n).Nonempty := ⟨x, hT n hx⟩
        simp only [c, if_neg h, dif_pos h']
        simpa using hj' n x (hT n hx) 1 (hX.one n) _ h'.some_mem y (hT n hy)
    · have : R.σ c = R.σ g * invL (R.σ s) := by
        rw [← R.σ_inv hΓ, ← map_mul, R.σ_eq]
        filter_upwards [hs', hg'] with n h1 h2
        simp [c, h1, h2]
      rwa [this]
  intro T hT hdim
  have := lcore (geoT W.K) W.up hN (fun j => R.finite_C (A j))
    (fun j => by simpa only [R.ncard_C] using hc j) hE (t := 1 / F.d) (by positivity)
    (by rw [mul_one_div_cancel hdpos.ne']) k j
  rw [mul_one_div] at this
  exact R.bd_apply this hT hdim

/-- The Larsen-Pink inequality on the balls around `X`. -/
theorem lp_ball (hΓ : F.Dense R.Γ) {X : ∀ n, Set (R.G n)} (hX : R.Gens X) {N : ℕ → ℝ}
    (hN : Tendsto N W.U atTop) (hc : ∀ j, Le W.U N (fun n => (ball (X n) j).ncard) 1)
    (k j : ℕ) : R.Bd' N (fun n => ball (X n) j) k (k / F.d) :=
  lp hΓ hX (A := fun j n => ball (X n) j) hN hc
    (fun j => ⟨_, fun _ _ hx _ hg _ hs _ hy => b_mul (b_mul hx (b_mul (b_mem hg) (b_inv hs))) hy⟩)
    k j

/-- The Larsen-Pink inequality on the whole groups. -/
theorem lp_univ (hΓ : F.Dense R.Γ) (hN : Tendsto (fun n => (Fintype.card (R.G n) : ℝ)) W.U atTop)
    (k : ℕ) : R.Bd' (fun n => (Fintype.card (R.G n) : ℝ)) (fun _ => Set.univ) k (k / F.d) :=
  lp hΓ (X := fun _ => Set.univ) ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ => by simp⟩
    (A := fun _ _ => Set.univ) hN
    (fun _ => UltrafilterExponentLe.one hN fun n => by simp [Set.ncard_univ])
    (fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ => trivial⟩) k 0

/-- The limit group is irreducible when proper subgroups have unbounded index. -/
theorem irr (hΓ : F.Dense R.Γ)
    (hidx : ∀ m : ℕ, W.Ev fun n => ∀ H : Subgroup (R.G n), H ≠ ⊤ → m < H.index) : MIrr R.Γ := by
  classical
  refine hΓ.irr fun H hH hcl ⟨S, hS, hcov⟩ => ?_
  obtain ⟨z, hz⟩ := Lim.lift_mcl (W := W) H
  have hz' : ∀ a, R.σ a ∈ H ↔ W.Ev fun n => R.ρ n (a n) ∈ z n := fun a =>
    ⟨fun h => (hz _).1 (sub_mcl _ h), fun h => hcl ((hz _).2 h)⟩
  choose! r hr using fun s (hs : s ∈ S) => R.mem_Γ.1 (hS hs)
  let P : ∀ n, R.G n → Prop := fun n g => R.ρ n g ∈ z n
  have e1 : W.Ev fun n => P n 1 := (hz' 1).1 (by rw [map_one]; exact hH.one)
  have e2 : W.Ev fun n => ∀ a b, P n a → P n b → P n (a * b) :=
    ev_all fun a => ev_all fun b => Ultrafilter.eventually_imp.2 fun ha =>
      Ultrafilter.eventually_imp.2 fun hb => (hz' (a * b)).1 (by
        rw [map_mul]; exact hH.mul _ ((hz' a).2 ha) _ ((hz' b).2 hb))
  have e3 : W.Ev fun n => ∀ a, P n a → P n a⁻¹ := ev_all fun a =>
    Ultrafilter.eventually_imp.2 fun ha => (hz' a⁻¹).1 (by
      obtain ⟨b, hb, e⟩ := hH.inv _ ((hz' a).2 ha)
      rwa [inv_unique (b := R.σ a⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]) e])
  have e4 : W.Ev fun n => ∀ g, ∃ s ∈ S, P n ((r s n)⁻¹ * g) := ev_all fun a => by
    obtain ⟨s, hs, h⟩ := hcov _ (R.σ_mem a)
    rw [← hr s hs, ← R.σ_inv hΓ, ← map_mul] at h
    exact ((hz' _).1 h).mono fun n h => ⟨s, hs, h⟩
  have e5 : W.Ev fun n => ∀ g, P n g := by
    filter_upwards [e1, e2, e3, e4, hidx S.card] with n h1 h2 h3 h4 h5
    let K : Subgroup (R.G n) := ⟨⟨⟨{g | P n g}, fun ha hb => h2 _ _ ha hb⟩, h1⟩, fun ha => h3 _ ha⟩
    have hsurj : Function.Surjective fun s : S => (QuotientGroup.mk (r s n) : R.G n ⧸ K) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨s, hs, h⟩ := h4 g
        exact ⟨⟨s, hs⟩, QuotientGroup.eq.2 h⟩
    have hle : K.index ≤ S.card := by
      have := Nat.card_le_card_of_surjective _ hsurj
      rwa [Nat.card_eq_fintype_card (α := S), Fintype.card_coe] at this
    have htop : K = ⊤ := by_contra fun hne => absurd (h5 K hne) (not_lt.2 hle)
    exact fun g => (htop ▸ Subgroup.mem_top g : g ∈ K)
  intro y hy
  obtain ⟨a, rfl⟩ := R.mem_Γ.1 hy
  exact (hz' a).2 (e5.mono fun n h => h _)

end Rep

end

end ProductTheory
