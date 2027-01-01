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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Bld

/-! The one-place theorem in a composite with a constant extension. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

variable {F K L M : Type} [Field F] [Field K] [Field L] [Field M] [Algebra F K] [Algebra F L]
  [Algebra F M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower F K L]
  [IsScalarTower F K M] [IsScalarTower F L M] [IsScalarTower K L M] [FiniteDimensional K L]
  [FiniteDimensional K M] [FiniteDimensional L M] [FF F K] [FF F L] [FF F M] [Finite F]

variable [IsGalois K L] [IsGalois K M] [IsGalois L M]

variable (F K L M) in
/-- `M` is generated over `L` by constants. -/
def ByCst : Prop := ∀ g : Gal(M/K), rs L g = 1 → Acts F g 0 → g = 1

/-- Restriction of scalars in a tower. -/
def gK {E : Type} [Field E] [Algebra K E] [Algebra E M] [IsScalarTower K E M] (g : Gal(M/E)) :
    Gal(M/K) :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun c => by
    rw [IsScalarTower.algebraMap_apply K E M]; exact g.commutes _

theorem gK_apply {E : Type} [Field E] [Algebra K E] [Algebra E M] [IsScalarTower K E M]
    (g : Gal(M/E)) (x : M) : gK (K := K) g x = g x := rfl

theorem ByCst.ext (H : ByCst F K L M) {g g' : Gal(M/K)} (h1 : rs L g = rs L g')
    (h2 : ∀ x ∈ cst (K := M) F, g x = g' x) : g = g' := by
  refine (inv_mul_eq_one.1 (H (g'⁻¹ * g) (by rw [map_mul, map_inv, h1, inv_mul_cancel])
    (acts_of_fix fun x hx => ?_))).symm
  rw [AlgEquiv.mul_apply, h2 x hx, ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl

theorem ByCst.ram_eq_one (H : ByCst F K L M) (W : Pl F M) : ram L W = 1 := by
  by_contra he
  obtain ⟨g, h1, hg, hg'⟩ := exists_inertia (K := L) W he
  have : gK (K := K) g = 1 := H _ (rs_eq_one.2 fun x => g.commutes x)
    (acts_of_inertia (w := W) hg')
  exact h1 (AlgEquiv.ext fun x => DFunLike.congr_fun this x)

theorem ByCst.ram_eq (H : ByCst F K L M) (W : Pl F M) : ram K W = ram K (dn L W) := by
  rw [ram_tower (K := K) (L := L), H.ram_eq_one, one_mul]

theorem rs_surj : Function.Surjective (rs (K := K) (M := M) L) :=
  AlgEquiv.restrictNormalHom_surjective M

theorem exists_pow_acts {r : ℕ} {g g' : Gal(M/K)} (hg : Acts F g r) {e : ℕ} (hg' : Acts F g' e)
    (hr : r ∣ e) : Acts F (g ^ (e / r)) e := by
  have := hg.pow (e / r)
  rwa [Nat.mul_div_cancel' hr] at this

theorem dvd_of_acts {r m : ℕ} (hr : 0 < r) (hm : ncst F M = r * m) {g : Gal(M/K)}
    (hg : Acts F g r) {j : ℕ} (hj : Acts F (g ^ j) 0) : m ∣ j := by
  have := Nat.modEq_zero_iff_dvd.1 ((hg.pow j).modEq hj)
  rw [hm] at this
  exact Nat.dvd_of_mul_dvd_mul_left hr this

theorem acts_zero_pow {r m : ℕ} (hm : ncst F M = r * m) {g : Gal(M/K)}
    (hg : Acts F g r) {j : ℕ} (hj : m ∣ j) : Acts F (g ^ j) 0 :=
  (hg.pow j).congr (Nat.modEq_zero_iff_dvd.2 (hm ▸ mul_dvd_mul_left r hj))

/-! ### The constant case -/

theorem one_place_cst (hl : (Module.finrank K L).Prime)
    (hc : ∀ g : Gal(M/K), Acts F g 0 → g = 1) (a : Kˣ) (v : Pl F K)
    (h : ∀ w, w ≠ v → (fv L w : ℤ) ∣ w.ord a) : (fv L v : ℤ) ∣ v.ord a := by
  have ext : ∀ {g g' : Gal(M/K)} {e : ℕ}, Acts F g e → Acts F g' e → g = g' :=
    fun {g g' e} h1 h2 => (inv_mul_eq_one.1 (hc (g'⁻¹ * g) (acts_of_fix fun x hx => by
      rw [AlgEquiv.mul_apply, h1.eq_on h2 hx, ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl))).symm
  obtain ⟨r, φ, hr, -, -, hφ, hmin⟩ := exists_gen_exp (F := F) (Set.univ : Set Gal(M/K)) trivial
    (fun _ _ _ _ => trivial) fun g _ => exists_frob_gal g
  have hgen : ∀ g : Gal(M/K), ∃ j : ℕ, φ ^ j = g := fun g => by
    obtain ⟨e, he⟩ := exists_frob_gal (F := F) g
    exact ⟨_, ext (exists_pow_acts hφ he (hmin g trivial e he)) he⟩
  have hne : rs L φ ≠ 1 := fun h1 => by
    have : Subsingleton Gal(L/K) := ⟨fun g g' => by
      obtain ⟨g, rfl⟩ := rs_surj (M := M) g
      obtain ⟨g', rfl⟩ := rs_surj (M := M) g'
      obtain ⟨i, rfl⟩ := hgen g
      obtain ⟨j, rfl⟩ := hgen g'
      simp [h1]⟩
    have := Nat.card_unique (α := Gal(L/K))
    rw [IsGalois.card_aut_eq_finrank] at this
    exact hl.ne_one this
  have hord : orderOf (rs L φ) = Module.finrank K L :=
    (orderOf_eq_card_of_forall_mem_zpowers (gen_of_ne hl hne)).trans
      (IsGalois.card_aut_eq_finrank K L)
  have hunr : ∀ W : Pl F M, ram K W = 1 := fun W => by_contra fun he => by
    obtain ⟨g, h1, -, hg⟩ := exists_inertia (K := K) W he
    exact h1 (hc g (acts_of_inertia hg))
  have key : ∀ w : Pl F K, ((r * Module.finrank K L : ℕ) : ℤ) ∣ w.degree * w.ord a ↔
      (fv L w : ℤ) ∣ w.ord a := fun w => by
    obtain ⟨W, rfl⟩ : ∃ W : Pl F M, dn K W = w := ⟨_, dn_abv w⟩
    obtain ⟨g, hg⟩ := exists_isFrob (K := K) W
    have hd := hmin g trivial _ hg.acts
    obtain rfl := ext (exists_pow_acts hφ hg.acts hd) hg.acts
    have he : ram K (dn L W) = 1 := by
      have := hunr W
      rw [ram_tower (K := K) (L := L), mul_eq_one] at this; exact this.2
    have hα := hg.rs (L := L)
    rw [map_pow] at hα
    rw [← dn_dn (L := L) W, ← ine_dvd_iff hord hl he hα, dn_dn]
    conv_lhs => rw [← Nat.mul_div_cancel' hd]
    push_cast
    rw [mul_assoc, mul_dvd_mul_iff_left (by exact_mod_cast hr.ne')]
  exact (key v).1 (dvd_of_ne a v _ fun w hw => (key w).2 (h w hw))

/-! ### The geometric case -/

/-- The fixed field of `σ`, with the structure needed for Hasse's norm theorem. -/
theorem with_fix (σ : Gal(M/K)) (hl : (orderOf σ).Prime) {P : Prop}
    (h : ∀ (Z : Type) [Field Z] [Algebra F Z] [Algebra K Z] [Algebra Z M] [IsScalarTower F K Z]
      [IsScalarTower F Z M] [IsScalarTower K Z M] [FiniteDimensional K Z] [FiniteDimensional Z M]
      [FF F Z] [IsGalois Z M] [IsCyclic Gal(M/Z)] (σ' : Gal(M/Z)), (∀ x, σ x = σ' x) →
      (∀ τ : Gal(M/Z), τ ∈ Subgroup.zpowers σ') → Module.finrank Z M = orderOf σ → P) : P := by
  let H := Subgroup.zpowers σ
  let Z := IntermediateField.fixedField H
  let _ : Algebra F Z := ((algebraMap K Z).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K Z := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F Z M := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F K M]; rfl
  have := ff_ext F K Z
  have hfr : Module.finrank Z M = orderOf σ :=
    (IntermediateField.finrank_fixedField_eq_card H).trans (Nat.card_zpowers σ)
  let σ' : Gal(M/Z) := IntermediateField.subgroupEquivAlgEquiv H ⟨σ, Subgroup.mem_zpowers σ⟩
  have hσ : ∀ x, σ x = σ' x := fun _ => rfl
  have : Fact (Nat.card Gal(M/Z)).Prime := ⟨by rwa [IsGalois.card_aut_eq_finrank, hfr]⟩
  have := isCyclic_of_prime_card (α := Gal(M/Z)) rfl
  have hne : σ' ≠ 1 := fun h1 => by
    have : σ = 1 := AlgEquiv.ext fun x => DFunLike.congr_fun h1 x
    rw [this, orderOf_one] at hl
    exact Nat.not_prime_one hl
  exact h Z σ' hσ (fun _ => mem_zpowers_of_prime_card rfl hne) hfr

theorem exists_bi (H : ByCst F K L M) (hl : (Module.finrank K L).Prime) {g0 : Gal(L/K)}
    (hg0 : g0 ≠ 1) (hgeo : ∃ σ : Gal(M/K), σ ≠ 1 ∧ Acts F σ 0) :
    ∃ B : Bi F K M, rs L B.σ = g0 ∧ rs L B.τ = 1 ∧ B.l = Module.finrank K L ∧
      ncst F M = B.r * B.m ∧ Acts F B.τ B.r ∧ Acts F B.σ 0 := by
  obtain ⟨σ0, hσ0, ha0⟩ := hgeo
  have hne0 : rs L σ0 ≠ 1 := fun h => hσ0 (H σ0 h ha0)
  obtain ⟨i0, hi0⟩ : ∃ i : ℕ, rs L σ0 ^ i = g0 :=
    mem_powers_iff_mem_zpowers.2 (gen_of_ne hl hne0 g0)
  set σ := σ0 ^ i0 with hσdef
  have hrs : rs L σ = g0 := by rw [hσdef, map_pow, hi0]
  have hσ : Acts F σ 0 := by simpa using ha0.pow i0
  have hσp : ∀ i, Acts F (σ ^ i) 0 := fun i => by simpa using hσ.pow i
  have hord0 : orderOf g0 = Module.finrank K L :=
    (orderOf_eq_card_of_forall_mem_zpowers (gen_of_ne hl hg0)).trans
      (IsGalois.card_aut_eq_finrank K L)
  have hpow : ∀ i, σ ^ i = 1 ↔ Module.finrank K L ∣ i := fun i => by
    rw [← pow_dvd_iff hord0, ← hrs, ← map_pow]
    exact ⟨fun h => by rw [h, map_one], fun h => H _ h (hσp i)⟩
  have hord : orderOf σ = Module.finrank K L := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((hpow _).2 dvd_rfl)) ((hpow _).1 (pow_orderOf_eq_one _))
  have hdec : ∀ g : Gal(M/K), ∃ i j : ℕ, rs L (σ ^ i) = rs L g ∧ rs L (σ ^ j * g) = 1 :=
    fun g => by
      obtain ⟨i, hi⟩ : ∃ i : ℕ, g0 ^ i = rs L g :=
        mem_powers_iff_mem_zpowers.2 (gen_of_ne hl hg0 _)
      refine ⟨i, (Module.finrank K L - 1) * i, by rw [map_pow, hrs, hi], ?_⟩
      rw [map_mul, map_pow, hrs, ← hi, ← pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hl.pos,
        pow_dvd_iff hord0]
      exact dvd_mul_right _ _
  have hzero : ∀ g : Gal(M/K), Acts F g 0 → ∃ i : ℕ, σ ^ i = g := fun g hg => by
    obtain ⟨i, -, hi, -⟩ := hdec g
    exact ⟨i, H.ext hi fun x hx => (hσp i).eq_on hg hx⟩
  obtain ⟨r, τ, hr, ⟨m, hm⟩, hτ, haτ, hmin⟩ := exists_gen_exp (F := F)
    {g : Gal(M/K) | rs L g = 1} (map_one _)
    (fun g hg g' hg' => by
      simp only [Set.mem_ofPred_eq] at *
      rw [map_mul, hg, hg', one_mul]) fun g _ => exists_frob_gal g
  have hτ : rs L τ = 1 := hτ
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => (ncst_pos (F := F) (L := M)).ne' (by rw [hm, h, mul_zero])
  have hmix : ∀ i j, Acts F (σ ^ i * τ ^ j) (r * j) := fun i j => by
    simpa using (hσp i).mul (haτ.pow j)
  have hrmix : ∀ i j, rs L (σ ^ i * τ ^ j) = rs L (σ ^ i) := fun i j => by
    rw [map_mul, map_pow (rs L) τ, hτ, one_pow, mul_one]
  have hall : ∀ (g : Gal(M/K)) (e : ℕ), Acts F g e → r ∣ e := fun g e he => by
    obtain ⟨-, j, -, hj⟩ := hdec g
    exact hmin _ hj e (by simpa using (hσp j).mul he)
  have hgen : ∀ (g : Gal(M/K)) (e : ℕ), Acts F g e → ∃ i, σ ^ i * τ ^ (e / r) = g :=
    fun g e he => by
      obtain ⟨i, -, hi, -⟩ := hdec g
      refine ⟨i, H.ext ((hrmix _ _).trans hi) fun x hx => ?_⟩
      have := hmix i (e / r)
      rw [Nat.mul_div_cancel' (hall g e he)] at this
      exact this.eq_on he hx
  have hI : ∀ (W : Pl F M) (g : Gal(M/K)), Inert W g → ∃ i : ℕ, σ ^ i = g :=
    fun W g hg => hzero g (acts_of_inertia hg.2)
  have hdvd : ∀ W : Pl F M, ram K W ∣ Module.finrank K L := fun W => by
    rw [H.ram_eq]; exact ram_dvd _
  refine with_fix (F := F) σ (hord ▸ hl) ?_
  intro Z _ _ _ _ _ _ _ _ _ _ _ _ σ' hσ' hgen' hfr
  rw [hord] at hfr
  refine ⟨⟨σ, τ, Module.finrank K L, m, r, hl, hm0, hr, ?_, fun i j => ?_, fun g => ?_,
    fun v => ?_, fun W g hg => ?_, fun W => ?_, fun W z he _ hz => ?_, ?_⟩, hrs, hτ, rfl, hm, haτ, hσ⟩
  · refine H.ext (by rw [map_mul, map_mul, hτ, one_mul, mul_one]) fun x hx => ?_
    exact ((hσ.mul haτ).eq_on (by simpa using haτ.mul hσ) hx)
  · rw [← pow_dvd_iff hord0, ← hrs, ← map_pow]
    refine ⟨fun h => ⟨by rw [← hrmix i j, h, map_one], dvd_of_acts hr hm haτ ?_⟩, fun h => ?_⟩
    · have := hmix i j
      rw [h] at this
      exact (haτ.pow j).congr (this.modEq acts_one)
    · exact H _ (by rw [hrmix, h.1]) ((hmix i j).congr
        (Nat.modEq_zero_iff_dvd.2 (hm ▸ mul_dvd_mul_left r h.2)))
  · obtain ⟨e, he⟩ := exists_frob_gal (F := F) g
    obtain ⟨i, hi⟩ := hgen g e he
    exact ⟨i, _, hi⟩
  · obtain ⟨g, hg⟩ := exists_isFrob (K := K) (abv M v)
    simpa [dn_abv] using hall g _ hg.acts
  · obtain ⟨i, hi⟩ := hgen g _ hg.acts
    exact ⟨i, hi.symm⟩
  · by_cases he : ram K W = 1
    · exact Or.inl he
    obtain ⟨g, h1, hg⟩ := exists_inertia (K := K) W he
    obtain ⟨i, rfl⟩ := hI W g hg
    refine Or.inr ⟨((Nat.dvd_prime hl).1 (hdvd W)).resolve_left he, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (g0 ^ i) ^ k = g0 := mem_powers_iff_mem_zpowers.2
      (gen_of_ne hl (fun h => h1 (H _ (by rw [map_pow, hrs, h]) (hσp i))) g0)
    have hk' : (σ ^ i) ^ k = σ := H.ext (by rw [map_pow, map_pow, hrs, hk]) fun x hx => by
      rw [← pow_mul]; exact (hσp _).eq_on hσ hx
    exact hk' ▸ smul_pow_fix hg.1 k
  · exact fix_ord_fix (F := F) hσ' hgen' hfr hl hI hdvd W z he hz
  · exact hasse_fix (F := F) hσ' hgen' hfr hl hI hdvd

end

end ClassField
