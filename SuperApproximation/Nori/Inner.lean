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

public import SuperApproximation.Nori.Dense

/-!
# A finite index subgroup reducing into `G⁺`

The elements of a dense group whose reduction modulo `p` lies in `G⁺(F_p)` form a subgroup
of bounded index, so their intersection over all large primes has finite index.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix Filter
open SuperApproximation (red InGL gen)
open Shared (QMat QVec LieModel redM redV)
open ProductTheory (MGrp)
open Idem (sp)

noncomputable section

/-! ### Uniform bounds -/

/-- A quantity bounded along every ultraproduct is bounded for large primes. -/
theorem exists_bound_of_up {a : ℕ → ℕ} (h : ∀ W : UP, ∃ C : ℕ, W.Ev fun n => a (W.p n) ≤ C) :
    ∃ C : ℕ, Large fun p => a p ≤ C := by
  by_contra hc
  have hc' : ∀ C, ∃ p, p.Prime ∧ C < p ∧ C < a p := fun C => by
    by_contra h'
    push Not at h'
    exact hc ⟨C, C, h'⟩
  choose q hq hlt ha using hc'
  obtain ⟨p₀, h⟩ := large_of_up (P := fun p => ∀ i, q i ≠ p) fun W => by
    obtain ⟨C, hC⟩ := h W
    filter_upwards [hC, W.ev_gt ((range (C + 1)).sup q)] with n h1 h2 i hi
    rcases le_or_gt i C with h3 | h3
    · have := le_sup (f := q) (mem_range.2 (Nat.lt_succ_of_le h3))
      rw [hi] at this
      exact absurd this (not_le.2 h2)
    · have := ha i
      rw [hi] at this
      omega
  exact h _ (hq p₀) (hlt p₀) p₀ rfl

/-! ### Subgroups of bounded index -/

/-- In a finitely generated group one finite index subgroup lies in every subgroup of
index at most `C`. -/
theorem exists_le_of_index_le {Γ : Type*} [Group Γ] (s : Finset Γ)
    (hs : Subgroup.closure (s : Set Γ) = ⊤) (C : ℕ) :
    ∃ Δ : Subgroup Γ, Δ.FiniteIndex ∧ ∀ N : Subgroup Γ, 0 < N.index → N.index ≤ C → Δ ≤ N := by
  have hfin : ∀ k : ℕ, Finite (Γ →* Equiv.Perm (Fin k)) := fun k =>
    Finite.of_injective (fun (f : Γ →* Equiv.Perm (Fin k)) (x : s) => f x) fun f g h =>
      MonoidHom.eq_of_eqOn_dense hs fun x hx => congrFun h ⟨x, hx⟩
  refine ⟨⨅ (k : Fin (C + 1)) (f : Γ →* Equiv.Perm (Fin k)), f.ker,
    Subgroup.finiteIndex_iInf fun k => Subgroup.finiteIndex_iInf fun f => inferInstance,
    fun N h0 hC => ?_⟩
  have : N.FiniteIndex := ⟨h0.ne'⟩
  let e : Γ ⧸ N ≃ Fin N.index := Finite.equivFin _
  let f : Γ →* Equiv.Perm (Fin N.index) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Γ (Γ ⧸ N))
  intro g hg
  have hg' : f g = 1 := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg ⟨N.index, by omega⟩) f
  refine N.normalCore_le ?_
  rw [Subgroup.normalCore_eq_ker]
  exact e.permCongrHom.injective (hg'.trans (map_one _).symm)

/-! ### The preimage of `G⁺` -/

/-- The preimage of a submonoid under a homomorphism into a finite monoid. -/
def preSub {Γ A : Type*} [Group Γ] [Monoid A] [Finite A] (φ : Γ →* A) (S : Submonoid A) :
    Subgroup Γ where
  carrier := {g | φ g ∈ S}
  one_mem' := by change φ 1 ∈ S; rw [map_one]; exact S.one_mem
  mul_mem' {a b} ha hb := by
    change φ (a * b) ∈ S; rw [map_mul]; exact S.mul_mem ha hb
  inv_mem' {a} ha := by
    change φ a⁻¹ ∈ S
    obtain ⟨k, hk, h⟩ := (isOfFinOrder_of_finite (φ.toHomUnits a)).exists_pow_eq_one
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
    have h1 : φ a * φ a ^ k = 1 := by
      rw [← pow_succ']
      simpa using congrArg Units.val h
    have h2 : φ a⁻¹ * φ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have : φ a⁻¹ = φ a ^ k := by rw [← mul_one (φ a⁻¹), ← h1, ← mul_assoc, h2, one_mul]
    rw [this]; exact S.pow_mem ha k

theorem mem_preSub {Γ A : Type*} [Group Γ] [Monoid A] [Finite A] {φ : Γ →* A}
    {S : Submonoid A} {g : Γ} : g ∈ preSub φ S ↔ φ g ∈ S := Iff.rfl

/-- The part of the image in a submonoid. -/
def inSub {Γ A : Type*} [Group Γ] [Monoid A] (φ : Γ →* A) (S : Submonoid A) : Set A :=
  {a ∈ Set.range φ | a ∈ S}

theorem index_preSub_mul_le {Γ A : Type*} [Group Γ] [Monoid A] [Finite A] (φ : Γ →* A)
    (S : Submonoid A) :
    0 < (preSub φ S).index ∧ (preSub φ S).index * (inSub φ S).ncard ≤ (Set.range φ).ncard := by
  have hker : φ.toHomUnits.ker ≤ preSub φ S := fun g hg => by
    have : φ g = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hg)
    rw [mem_preSub, this]; exact S.one_mem
  have : (preSub φ S).FiniteIndex := Subgroup.finiteIndex_of_le hker
  refine ⟨Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  have hinv : ∀ g, φ g⁻¹ * φ g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have : (Set.univ : Set ((Γ ⧸ preSub φ S) × inSub φ S)).ncard ≤ (Set.range φ).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun x => φ x.1.out * x.2) ?_ ?_
    · rintro ⟨c, _, ⟨g, rfl⟩, -⟩ -
      exact ⟨c.out * g, map_mul _ _ _⟩
    · rintro ⟨c, a, ⟨g, rfl⟩, ha⟩ - ⟨c', b, ⟨g', rfl⟩, hb⟩ - e
      change φ c.out * φ g = φ c'.out * φ g' at e
      have h3 : φ g' * φ g'⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have e2 : φ (c.out⁻¹ * c'.out) = φ (g * g'⁻¹) := by
        rw [map_mul, map_mul, ← mul_one (φ c'.out), ← h3, ← mul_assoc (φ c'.out), ← e,
          ← mul_assoc, ← mul_assoc, hinv, one_mul]
      have hm : c.out⁻¹ * c'.out ∈ preSub φ S := by
        rw [mem_preSub, e2]
        exact (preSub φ S).mul_mem (show g ∈ preSub φ S from ha)
          ((preSub φ S).inv_mem (show g' ∈ preSub φ S from hb))
      obtain rfl : c = c' := by
        rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
        exact QuotientGroup.eq.2 hm
      have : φ g = φ g' := by rw [← one_mul (φ g), ← hinv c.out, mul_assoc, e, ← mul_assoc,
        hinv, one_mul]
      exact Prod.ext rfl (Subtype.ext this)
  rw [Set.ncard_univ, Nat.card_prod] at this
  exact this

theorem mgrp_inSub {Γ : Type*} [Group Γ] {D : ℕ} {R : Type} [Field R] [Finite R]
    (φ : Γ →* Mat D R) (S : Submonoid (Mat D R)) : MGrp (inSub φ S) := by
  have : inSub φ S = Set.range (φ.comp (preSub φ S).subtype) := by
    ext a
    exact ⟨by rintro ⟨⟨g, rfl⟩, h⟩; exact ⟨⟨g, h⟩, rfl⟩, by rintro ⟨g, rfl⟩; exact ⟨⟨g, rfl⟩, g.2⟩⟩
  rw [this]; exact mgrp_range _

theorem unipM_sub_plusMod {𝔤 : LieModel} {p : ℕ} {G : Set (Mat 𝔤.D (ZMod p))}
    (hG : G ⊆ autEM 𝔤 1) {u : Mat 𝔤.D (ZMod p)} (hu : u ∈ unipM G) : u ∈ 𝔤.plusMod p :=
  Submonoid.subset_closure ⟨(hG hu.1).1.1, hu.2⟩

/-! ### Counting -/

namespace UP
variable {W : UP} {D : ℕ} {𝔤 : LieModel}

/-- If the logarithms span, the group has bounded index in the automorphisms. -/
theorem index_up {e : ∀ n, Mat 𝔤.D (W.F n)} (he : Idem (W.m _ e))
    {H : ∀ n, Set (Mat 𝔤.D (W.F n))} (hH : W.Ev fun n => MGrp (H n))
    (hHA : W.Ev fun n => H n ⊆ autEM 𝔤 (e n))
    (hS : ∀ x, W.m _ e *ᵥ x ∈ Submodule.span W.K (logs H)) :
    ∃ C : ℕ, W.Ev fun n => (autEM 𝔤 (e n)).ncard ≤ C * (H n).ncard := by
  have hsub := sub_autE hHA
  have hspan : Submodule.span W.K (logs H) = sp (W.m _ e) := le_antisymm
    (Submodule.span_le.2 fun x hx => he.mem_sp.2 (logs_spec he hsub hx).2.2)
    (by rintro _ ⟨x, rfl⟩; exact hS x)
  obtain ⟨y, hy, hli⟩ := exists_basis_sub hspan
  obtain ⟨C', hup⟩ : W.Bnd (fun n => (autEM 𝔤 (e n)).ncard)
      (Module.finrank W.K (sp (W.m _ e))) := by
    refine bd_mat ?_
    rw [SM_autE]
    have : fl '' AutE (W.m _ e) = ProductTheory.cs (AutE (W.m _ e)) :=
      Set.ext fun x => ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun h => ⟨ufl x, h, rfl⟩⟩
    rw [this]; exact mdim_autE he (mgrp_autE he) subset_rfl
  choose u hu hyu using hy
  choose a ha hau using fun i => (hu i)
  have hnil : ∀ i, (W.m _ (a i) - 1) ^ 𝔤.D = 0 := fun i => (mem_unip.1 (hau i ▸ hu i)).2
  have hlg : ∀ i, lg (W.m _ (a i)) = ad 𝔤 W.K (y i) := fun i => by
    rw [← hyu i, ← hau i]
    obtain ⟨hx, hE, -⟩ := AutE.unip he (hsub (mem_unip.1 (hau i ▸ hu i)).1) (hnil i)
    conv_lhs => rw [← hE]
    exact lg_ex hx
  obtain ⟨hpoly, hdim⟩ := not_dimLt_exProd (y := fun i => lg (W.m _ (a i)))
    (by simp only [hlg]; exact hli.map' (ad 𝔤 W.K) (LinearMap.ker_eq_bot.2 ad_inj))
    fun i => lg_pow (hnil i)
  obtain ⟨C, hC⟩ := ge_of_image (g := fun n t => fl (exProd (fun i => lg (a i n)) t))
    (fun t => by
      change fl _ = fl (W.m _ fun n => exProd (fun i => lg (a i n)) (t n))
      rw [m_exProd fun i n => lg (a i n)]; simp only [m_lg]) hpoly hdim
  have hmem : W.Ev fun n => ∀ i, a i n ∈ H n ∧ ∀ k : ℕ, ex ((k : W.F n) • lg (a i n)) = a i n ^ k :=
    eventually_all.2 fun i => ((ha i).mono fun _ h => h.1).and (ev_ex_pow (hnil i))
  refine ⟨C' * C, ?_⟩
  filter_upwards [hC, hup, hmem, hH] with n hC hup hmem hH
  have h2 : (Set.range fun t => fl (exProd (fun i => lg (a i n)) t)).ncard ≤ (H n).ncard := by
    rw [show (fun t => fl (exProd (fun i => lg (a i n)) t)) =
      fl ∘ exProd (fun i => lg (a i n)) from rfl, Set.range_comp,
      Set.ncard_image_of_injective _ fl_inj]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨t, rfl⟩
    refine exProd_mem hH fun i => ?_
    rw [← ZMod.natCast_zmod_val (t i), (hmem i).2]
    exact MGrp_pow hH (hmem i).1 _
  rw [mul_assoc]
  exact hup.trans (Nat.mul_le_mul_left _ (hC.trans (Nat.mul_le_mul_left C h2)))

end UP

theorem DenseAt.pair {𝔤 : LieModel} {Γ : Type*} [Group Γ] {p : ℕ} [Fact p.Prime]
    {φ : Γ →* Mat 𝔤.D (ZMod p)} (h : DenseAt 𝔤 φ) : PairM 𝔤 1 (Set.range φ) (Set.range φ) :=
  PairM.self (idemM_one 𝔤 p) (mgrp_range φ) (by rintro _ ⟨g, rfl⟩; exact mem_autEM_one (h.aut g))
    h.spans

open Classical in
/-- The index of the preimage of `G⁺`. -/
def innerIdx {q₀ : ℕ} {𝔤 : LieModel} {Γ : Type*} [Group Γ] {ρ : Γ →* GL (Fin 𝔤.D) ℚ}
    (hρ : DenseRep q₀ 𝔤 ρ) (p : ℕ) : ℕ :=
  if h : p.Prime then
    have : NeZero p := ⟨h.ne_zero⟩
    (preSub (rdHom ρ hρ.int p) (𝔤.plusMod p)).index
  else 0

theorem innerIdx_eq {q₀ : ℕ} {𝔤 : LieModel} {Γ : Type*} [Group Γ] {ρ : Γ →* GL (Fin 𝔤.D) ℚ}
    (hρ : DenseRep q₀ 𝔤 ρ) {p : ℕ} [hp : Fact p.Prime] :
    innerIdx hρ p = (preSub (rdHom ρ hρ.int p) (𝔤.plusMod p)).index := by
  rw [innerIdx, dif_pos hp.out]

theorem DenseRep.inner_bound {q₀ : ℕ} {𝔤 : LieModel} {Γ : Type*} [Group Γ]
    {ρ : Γ →* GL (Fin 𝔤.D) ℚ} (hρ : DenseRep q₀ 𝔤 ρ) (hq₀ : q₀ ≠ 0) :
    ∃ C : ℕ, Large fun p => innerIdx hρ p ≤ C := exists_bound_of_up fun W => by
  let G := fun n => Set.range (rdHom ρ hρ.int (W.p n))
  let H := fun n => inSub (rdHom ρ hρ.int (W.p n)) (𝔤.plusMod (W.p n))
  have hd := UP.ev_large (W := W) (hρ.large hq₀)
  have hP : W.Ev fun n => PairM 𝔤 1 (G n) (G n) := hd.mono fun n h => h.pair
  obtain ⟨he, -, hG, -, hn, hsp⟩ := UP.pair_up (e := fun _ => 1) hP
  have hS := UP.core_up he (Eventually.of_forall fun n => mgrp_range _) hG hG hn hsp
    (UP.crit_iff.2 (hd.mono fun n h => h.crit))
  have hlogs : UP.logs (𝔤 := 𝔤) G ⊆ UP.logs (𝔤 := 𝔤) H := Set.image_mono (UP.SM_mono (hP.mono fun n h u hu =>
    ⟨⟨hu.1, unipM_sub_plusMod h.sub hu⟩, hu.2⟩))
  obtain ⟨C, hC⟩ := UP.index_up (e := fun _ => 1) he (H := H)
    (Eventually.of_forall fun n => mgrp_inSub _ _)
    (hP.mono fun n h a ha => h.sub ha.1) fun x => Submodule.span_mono hlogs (hS x)
  refine ⟨C, ?_⟩
  filter_upwards [hC, hP] with n hC hP
  rw [innerIdx_eq]
  obtain ⟨-, h1⟩ := index_preSub_mul_le (rdHom ρ hρ.int (W.p n)) (𝔤.plusMod (W.p n))
  have hpos : 0 < (H n).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨1, (mgrp_inSub _ _).one⟩
  exact Nat.le_of_mul_le_mul_right ((h1.trans (Set.ncard_le_ncard hP.sub)).trans hC) hpos

/-- A finite index subgroup reduces into `G⁺` at all large primes. -/
theorem inner : Shared.InnerC := by
  intro q₀ d Ω 𝔤 ρ hv hi ha hc hsp
  have hρ : DenseRep q₀ 𝔤 ρ := ⟨hi, ha, hc, hsp⟩
  obtain ⟨C, p₀, hC⟩ := hρ.inner_bound (Nat.one_le_iff_ne_zero.1 hv.1)
  obtain ⟨Δ, hΔ, H⟩ := exists_le_of_index_le (Shared.gens Ω) Expansion.closure_gens C
  refine ⟨Δ, hΔ, p₀, fun p hp hq hlt g hg => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have h1 : innerIdx hρ p ≤ C := hC p hp hlt
  rw [innerIdx_eq] at h1
  have h2 := H _ (index_preSub_mul_le _ _).1 h1 hg
  rwa [mem_preSub, rdHom_apply _ (hp.coprime_iff_not_dvd.2 hq)] at h2

end

end StrongApprox
