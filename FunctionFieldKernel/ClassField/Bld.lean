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

public import FunctionFieldKernel.ClassField.Expo

/-! Construction of the bicyclic extension and the one-place theorem. -/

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

/-! ### The statement -/

variable (L) in
/-- `a` is a local norm from `L` at `v`, in a strong sense at ramified places. -/
def Triv [Algebra.IsSeparable K L] [IsGalois K L] (D : Pl F K → ℕ) (v : Pl F K) (a : Kˣ) : Prop :=
  (v ∈ rams K L → a ∈ cong {v} (D v)) ∧ (v ∉ rams K L → (fv L v : ℤ) ∣ v.ord a)

variable (F K L) in
/-- The one-place theorem at unramified places. -/
def OnePlace [IsGalois K L] : Prop :=
  ∃ D : Pl F K → ℕ, ∀ (a : Kˣ) (v : Pl F K), v ∉ rams K L → (∀ w, w ≠ v → Triv L D w a) →
    (fv L v : ℤ) ∣ v.ord a

theorem mem_rams [Algebra.IsSeparable K L] [IsGalois K L] (w : Pl F L) :
    dn K w ∈ rams K L ↔ ram K w ≠ 1 := by
  classical
  refine ⟨fun h => ?_, fun h => by_contra fun h' => h (ram_eq_one h')⟩
  obtain ⟨w', hw', e⟩ := Finset.mem_image.1 h
  rw [ram_eq e.symm]; exact (Set.Finite.mem_toFinset _).1 hw'

theorem triv_unr [IsGalois K L] {D : Pl F K → ℕ} {v : Pl F K} {a : Kˣ} (h : v ∉ rams K L) :
    Triv L D v a ↔ (fv L v : ℤ) ∣ v.ord a := ⟨fun H => H.2 h, fun H => ⟨fun h' => absurd h' h, fun _ => H⟩⟩

theorem triv_ram [IsGalois K L] {D : Pl F K → ℕ} {v : Pl F K} {a : Kˣ} (h : v ∈ rams K L) :
    Triv L D v a ↔ a ∈ cong {v} (D v) := ⟨fun H => H.1 h, fun H => ⟨fun _ => H, fun h' => absurd h h'⟩⟩

theorem dvd_mul_iff_prime {l α f : ℕ} (hl : l.Prime) (hf : f ∣ l) (h : f ∣ 1 ↔ l ∣ α) (A : ℤ) :
    (l : ℤ) ∣ α * A ↔ (f : ℤ) ∣ A := by
  rcases (Nat.dvd_prime hl).1 hf with rfl | rfl
  · have : (l : ℤ) ∣ α := by exact_mod_cast h.1 (one_dvd _)
    exact iff_of_true (this.mul_right _) (by simp)
  · have h' : ¬ (f : ℤ) ∣ α := fun h' => hl.not_dvd_one (h.2 (by exact_mod_cast h'))
    exact ⟨fun H => ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd H).resolve_left h',
      fun H => H.mul_left _⟩

theorem pow_dvd_iff {G : Type} [Group G] {g : G} {l : ℕ} (hg : orderOf g = l) (i : ℕ) :
    g ^ i = 1 ↔ l ∣ i := by rw [← hg, orderOf_dvd_iff_pow_eq_one]

theorem ine_dvd_iff [IsGalois K L] {g : Gal(L/K)} (hg : orderOf g = Module.finrank K L)
    (hl : (Module.finrank K L).Prime) {w : Pl F L} (he : ram K w = 1) {α : ℕ}
    (hα : IsFrob K w (g ^ α)) (A : ℤ) :
    (Module.finrank K L : ℤ) ∣ α * A ↔ (fv L (dn K w) : ℤ) ∣ A := by
  rw [fv_dn]
  refine dvd_mul_iff_prime hl (ine_dvd w) ?_ A
  rw [← hα.pow_eq_one_iff he, pow_one, pow_dvd_iff hg]

/-! ### Restriction -/

variable (L) in
/-- Restriction of automorphisms. -/
abbrev rs [Normal K L] : Gal(M/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L

theorem rs_apply [Normal K L] (g : Gal(M/K)) (x : L) :
    algebraMap L M (rs L g x) = g (algebraMap L M x) := AlgEquiv.restrictNormal_commutes g L x

theorem rs_eq_one [Normal K L] {g : Gal(M/K)} :
    rs L g = 1 ↔ ∀ x : L, g (algebraMap L M x) = algebraMap L M x := by
  rw [AlgEquiv.ext_iff]
  refine forall_congr' fun x => ?_
  rw [← (algebraMap L M).injective.eq_iff, rs_apply]; rfl

theorem IsFrob.rs [IsGalois K L] [IsGalois K M] {W : Pl F M} {g : Gal(M/K)} (h : IsFrob K W g) :
    IsFrob K (dn L W) (rs L g) := by
  refine ⟨dn_smul_of (rs_apply g) h.1, fun x hx => ?_⟩
  rw [← deep_alg1 (w := W), map_sub, map_pow, rs_apply, dn_dn]
  exact h.2 _ (deep_alg0.2 hx)

theorem IsFrob.acts [IsGalois K L] {w : Pl F L} {g : Gal(L/K)} (h : IsFrob K w g) :
    Acts F g (dn K w).degree := fun _ hx => h.cst hx

theorem acts_of_inertia [IsGalois K L] {w : Pl F L} {g : Gal(L/K)}
    (h : ∀ x, Deep w 0 x → Deep w 1 (g x - x)) : Acts F g 0 :=
  acts_of_fix fun x hx => eq_of_cst (cst_gal g hx) hx (h x (deep_cst w hx))

theorem tr_rs [Normal K L] (g : Gal(M/K)) (n : ℕ) (x : L) :
    tr g.toRingEquiv n (algebraMap L M x) = algebraMap L M (tr (rs L g).toRingEquiv n x) := by
  rw [tr, tr, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gpow_apply, gpow_apply, ← rs_apply, map_pow]

theorem gen_of_ne [IsGalois K L] (hl : (Module.finrank K L).Prime) {g : Gal(L/K)} (hg : g ≠ 1) :
    ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers g := fun _ =>
  mem_zpowers_of_prime_card (IsGalois.card_aut_eq_finrank K L) (hp := ⟨hl⟩) hg

theorem inc_inc (a : Kˣ) : inc L M (inc K L a) = inc K M a :=
  Units.ext (IsScalarTower.algebraMap_apply K L M a).symm

/-! ### Over the fixed field -/

/-- `g` lies in the inertia group at `W`. -/
def Inert (W : Pl F M) (g : Gal(M/K)) : Prop := g • W = W ∧ ∀ x, Deep W 0 x → Deep W 1 (g x - x)

theorem pow_congr {E : Type} [Field E] [Algebra E M] {g : Gal(M/K)} {g' : Gal(M/E)}
    (h : ∀ x, g x = g' x) (i : ℕ) (x : M) : (g ^ i) x = (g' ^ i) x := by
  rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow, show (g : M → M) = g' from funext h]

section Fix
variable {Z : Type} [Field Z] [Algebra F Z] [Algebra K Z] [Algebra Z M] [IsScalarTower F K Z]
  [IsScalarTower F Z M] [IsScalarTower K Z M] [FiniteDimensional K Z] [FiniteDimensional Z M]
  [FF F Z] [IsGalois K M] [IsGalois Z M] [IsCyclic Gal(M/Z)]
variable {σ : Gal(M/K)} {σ' : Gal(M/Z)} (hσ : ∀ x, σ x = σ' x)
  (hgen : ∀ τ : Gal(M/Z), τ ∈ Subgroup.zpowers σ') {l : ℕ} (hfr : Module.finrank Z M = l) (hl : l.Prime)
  (hI : ∀ (W : Pl F M) (g : Gal(M/K)), Inert W g → ∃ i : ℕ, σ ^ i = g)
  (hdvd : ∀ W : Pl F M, ram K W ∣ l)
include hσ hgen hfr hl hI hdvd

theorem ram_fix (W : Pl F M) : ram Z W = ram K W := by
  by_cases he : ram K W = 1
  · have h := he
    rw [ram_tower (K := K) (L := Z) W, mul_eq_one] at h
    rw [h.1, he]
  obtain ⟨g, hg1, hg⟩ := exists_inertia W he
  obtain ⟨i, rfl⟩ := hI W g hg
  have hpow := pow_congr hσ i
  have hfix : (σ' ^ i) • W = W := (smul_congr hpow W) ▸ hg.1
  have hne : ram Z W ≠ 1 := fun h => hg1 (AlgEquiv.ext fun x => by
    rw [hpow, eq_one_of_unr h hfix fun y hy => hpow y ▸ hg.2 y hy]; rfl)
  have h1 : ram Z W = l := ((Nat.dvd_prime hl).1 (hfr ▸ ram_dvd W)).resolve_left hne
  have h2 := (Nat.dvd_prime hl).1 (hdvd W) |>.resolve_left he
  rw [h1, h2]

theorem fix_ord_fix (W : Pl F M) (z : M) (he : ram K W = l) (hz : σ z = z) :
    (l : ℤ) ∣ W.ord z := by
  obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := Z) z).2 fun τ => by
    obtain ⟨i, rfl⟩ := exists_pow hgen τ
    rw [AlgEquiv.coe_pow]; exact Function.iterate_fixed ((hσ z).symm.trans hz) i
  rw [← hy, ord_alg, ram_fix hσ hgen hfr hl hI hdvd, he]
  exact dvd_mul_right _ _

theorem hasse_fix (a : Kˣ) (h : ∀ (W : Pl F M) (e : ℕ), σ • W = W →
    (ram K W ≠ 1 ∨ (dn K W).ord a ≠ 0) →
    ∃ y : Mˣ, inc K M a / cn (gal σ) (l) y ∈ cong {W} e) :
    ∃ x : Mˣ, cn (gal σ) (l) x = inc K M a := by
  subst hfr
  rw [gal_congr hσ, ← inc_inc (L := Z) a]
  refine hasse_up (F := F) hgen hl _ fun W e hW h0 => ?_
  rw [inc_inc, ← gal_congr hσ]
  refine h W e ((smul_congr hσ W).trans hW) (h0.imp (fun h => ram_fix hσ hgen rfl hl hI hdvd W ▸ h)
    fun h h' => h ?_)
  rw [ord_inc, dn_dn, h', mul_zero]

end Fix

end

end ClassField
