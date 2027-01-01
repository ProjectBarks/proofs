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

public import FunctionFieldKernel.ClassField.BiAbs
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-! Constants and Frobenius elements. -/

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

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]

/-! ### Constants -/

variable (F) in
/-- The constants of `K`. -/
abbrev cst : IntermediateField F K := algebraicClosure F K

theorem deep_cst (v : Pl F K) {x : K} (hx : x ∈ cst F) : Deep v 0 x :=
  deep_of_le_ord (v.ord_eq_zero_of_isAlgebraic (mem_algebraicClosure_iff.1 hx)).ge

theorem eq_zero_of_cst {v : Pl F K} {x : K} (hx : x ∈ cst F) (h : Deep v 1 x) : x = 0 := by
  by_contra h0
  have := h.le h0
  rw [v.ord_eq_zero_of_isAlgebraic (mem_algebraicClosure_iff.1 hx)] at this
  omega

theorem eq_of_cst {v : Pl F K} {x y : K} (hx : x ∈ cst F) (hy : y ∈ cst F)
    (h : Deep v 1 (x - y)) : x = y := sub_eq_zero.1 (eq_zero_of_cst (sub_mem hx hy) h)

theorem cst_of_pow {x : K} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) : x ∈ cst F :=
  mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow hn (h ▸ isAlgebraic_one))

theorem cst_alg {x : K} : algebraMap K L x ∈ cst F ↔ x ∈ cst F := by
  rw [mem_algebraicClosure_iff, mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap_iff (algebraMap K L).injective

theorem cst_gal (σ : Gal(L/K)) {x : L} (hx : x ∈ cst F) : σ x ∈ cst F :=
  mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 hx).algHom (σ.restrictScalars F).toAlgHom)

theorem ord_powUA (P : Pl F K) (x : Kˣ) (n : ℕ) : P.ord ((x ^ n : Kˣ) : K) = n * P.ord x := by
  rw [Units.val_pow_eq_pow_val, P.ord_pow]

theorem ord_oneUA (P : Pl F K) : P.ord ((1 : Kˣ) : K) = 0 := by simp

theorem ord_cn {G : Type} [CommGroup G] (s : G →* G) (o : G → ℤ) (h1 : o 1 = 0)
    (hm : ∀ x y, o (x * y) = o x + o y) (n : ℕ) (x : G) :
    o (cn s n x) = ∑ i ∈ Finset.range n, o (s^[i] x) := by
  induction n with
  | zero => simp [cn_zero, h1]
  | succ n ih => rw [cn_succ, hm, ih, Finset.sum_range_succ]

theorem ord_cn' (P : Pl F K) (s : Kˣ →* Kˣ) (n : ℕ) (x : Kˣ) :
    P.ord (cn s n x) = ∑ i ∈ Finset.range n, P.ord (s^[i] x) :=
  ord_cn s (fun x : Kˣ => P.ord x) (ord_oneUA P) (ord_mulU P) n x

theorem ord_cn_inv (P : Pl F K) (s : Kˣ →* Kˣ) (hs : ∀ x : Kˣ, P.ord (s x) = P.ord x) (n : ℕ)
    (x : Kˣ) : P.ord (cn s n x) = n * P.ord x := by
  have : ∀ i, P.ord (s^[i] x) = P.ord x := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hs, ih]
  simp [ord_cn', this]

variable [FF F K] [Finite F]

theorem deg_pos (v : Pl F K) : 0 < v.degree := v.one_le_degree_of_isFunctionField ff

theorem card_res (v : Pl F K) : Nat.card v.ResidueField = Nat.card F ^ v.degree := by
  have := v.finiteDimensional_residueField ff
  exact Module.natCard_eq_pow_finrank (K := F)

theorem sum_deg_pdiv (x : Kˣ) : ∑ v ∈ (pdiv F x).support, (v.degree : ℤ) * v.ord x = 0 := by
  have key : ∀ D : Dv F K, Divisor.degree D = D.sum fun v n => (v.degree : ℤ) * n := fun D => by
    induction D using Finsupp.induction with
    | zero => simp
    | single_add w n D _ _ ih =>
      rw [map_add, ih, Divisor.degree_single, Finsupp.sum_add_index' (by simp) (by intros; ring),
        Finsupp.sum_single_index (by simp)]
      ring
  have := deg_pdiv (F := F) x
  rw [key] at this
  simpa [Finsupp.sum] using this

theorem finite_cst : Finite (cst (K := K) F) :=
  have := (ff (F := F) (K := K)).finiteDimensional_algebraicClosure
  Module.finite_of_finite F

theorem card_cst : Nat.card (cst (K := K) F) = Nat.card F ^ Module.finrank F (cst (K := K) F) :=
  have := (ff (F := F) (K := K)).finiteDimensional_algebraicClosure
  Module.natCard_eq_pow_finrank (K := F)

theorem pow_cst {x : K} (hx : x ∈ cst F) {n : ℕ} (hn : Module.finrank F (cst (K := K) F) ∣ n) :
    x ^ Nat.card F ^ n = x := by
  obtain ⟨k, rfl⟩ := hn
  have := finite_cst (F := F) (K := K)
  let := Fintype.ofFinite (cst (K := K) F)
  have h := FiniteField.pow_card_pow k (⟨x, hx⟩ : cst (K := K) F)
  rw [← Nat.card_eq_fintype_card, card_cst, ← pow_mul] at h
  exact congrArg Subtype.val h

/-- A generator of the multiplicative group of constants. -/
theorem exists_gen_cst : ∃ ζ : K, ζ ∈ cst F ∧ ζ ≠ 0 ∧
    (∀ x ∈ cst (K := K) F, x ≠ 0 → ∃ i : ℕ, ζ ^ i = x) ∧
    ∀ i j : ℕ, ζ ^ Nat.card F ^ i = ζ ^ Nat.card F ^ j →
      i ≡ j [MOD Module.finrank F (cst (K := K) F)] := by
  have := (ff (F := F) (K := K)).finiteDimensional_algebraicClosure
  have := finite_cst (F := F) (K := K)
  let := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (cst (K := K) F)ˣ)
  have hgen : ∀ x : cst (K := K) F, x ≠ 0 → ∃ i : ℕ, (g : cst (K := K) F) ^ i = x := fun x hx => by
    obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 x hx))
    exact ⟨i, by rw [← Units.val_pow_eq_pow_val]; exact congrArg Units.val hi⟩
  refine ⟨(g : cst (K := K) F), (g : cst (K := K) F).2, by simp, fun x hx h0 => ?_, fun i j h => ?_⟩
  · obtain ⟨i, hi⟩ := hgen ⟨x, hx⟩ fun e => h0 (congrArg Subtype.val e)
    exact ⟨i, congrArg Subtype.val hi⟩
  · have h' : (g : cst (K := K) F) ^ Nat.card F ^ i = (g : cst (K := K) F) ^ Nat.card F ^ j :=
      Subtype.ext h
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F (cst (K := K) F),
      ← pow_eq_pow_iff_modEq]
    ext x
    rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
      pow_iterate, pow_iterate,
      ← Nat.card_eq_fintype_card]
    by_cases hx : x = 0
    · have : Nat.card F ≠ 0 := Nat.card_pos.ne'
      simp [hx, this]
    obtain ⟨k, rfl⟩ := hgen x hx
    simp only [pow_right_comm _ k, h']

/-- Every embedding of the constants is a power of Frobenius. -/
theorem exists_frob_cst (f : cst (K := K) F →ₐ[F] K) :
    ∃ e : ℕ, ∀ x : cst (K := K) F, f x = (x : K) ^ Nat.card F ^ e := by
  have := finite_cst (F := F) (K := K)
  let := Fintype.ofFinite F
  let g : cst (K := K) F →ₐ[F] cst (K := K) F :=
    f.codRestrict (cst (K := K) F).toSubalgebra fun x =>
      mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := F) x).algHom f)
  obtain ⟨e, he⟩ := (FiniteField.bijective_frobeniusAlgHom_pow F (cst (K := K) F)).2 g
  refine ⟨e, fun x => ?_⟩
  have := DFunLike.congr_fun he x
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
    ← Nat.card_eq_fintype_card] at this
  exact congrArg Subtype.val this.symm

/-! ### Frobenius elements -/

theorem res_powA {v : Pl F K} {x : K} (hx : Deep v 0 x) (n : ℕ) :
    Deep v 0 (x ^ n) ∧ res v (x ^ n) = res v x ^ n := by
  induction n with
  | zero => simpa [res_one] using deep_one' v
  | succ n ih => rw [pow_succ, pow_succ, res_mul ih.1 hx, ih.2]; exact ⟨by simpa using ih.1.mul hx, rfl⟩

theorem deep_pow_card {v : Pl F K} {x : K} (hx : Deep v 0 x) :
    Deep v 1 (x ^ Nat.card F ^ v.degree - x) := by
  have := finite_res v
  let := Fintype.ofFinite v.ResidueField
  refine (res_eq_iff (res_powA hx _).1 hx).1 ?_
  rw [(res_powA hx _).2, ← card_res, Nat.card_eq_fintype_card, FiniteField.pow_card]

variable [FF F L] [IsGalois K L]

theorem exists_frob_gal (σ : Gal(L/K)) :
    ∃ e : ℕ, ∀ x ∈ cst (K := L) F, σ x = x ^ Nat.card F ^ e := by
  obtain ⟨e, he⟩ := exists_frob_cst ((σ.restrictScalars F).toAlgHom.comp (cst (K := L) F).val)
  exact ⟨e, fun x hx => he ⟨x, hx⟩⟩

variable (K) in
/-- `g` is a Frobenius element at `w`. -/
def IsFrob (w : Pl F L) (g : Gal(L/K)) : Prop :=
  g • w = w ∧ ∀ x, Deep w 0 x → Deep w 1 (g x - x ^ Nat.card F ^ (dn K w).degree)

theorem exists_isFrob (w : Pl F L) : ∃ g, IsFrob K w g := by
  have := finite_res w
  have := finite_res (dn K w)
  let := Fintype.ofFinite (dn K w).ResidueField
  obtain ⟨g, hg⟩ := TauCeti.Place.residueAut_surjective K w
    (FiniteField.frobeniusAlgEquivOfAlgebraic (dn K w).ResidueField w.ResidueField)
  refine ⟨g, mem_dec.1 g.2, fun x hx => (res_eq_iff ((deep_dec g).2 hx) (res_powA hx _).1).1 ?_⟩
  rw [res_dec g hx, hg, (res_powA hx _).2, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
    ← Nat.card_eq_fintype_card, card_res]

theorem IsFrob.cst {w : Pl F L} {g : Gal(L/K)} (h : IsFrob K w g) {x : L} (hx : x ∈ cst F) :
    g x = x ^ Nat.card F ^ (dn K w).degree :=
  eq_of_cst (cst_gal g hx) (pow_mem hx _) (h.2 x (deep_cst w hx))

/-- An element of inertia acts trivially on residues. -/
theorem exists_inertia (w : Pl F L) (h : ram K w ≠ 1) :
    ∃ g : Gal(L/K), g ≠ 1 ∧ g • w = w ∧ ∀ x, Deep w 0 x → Deep w 1 (g x - x) := by
  have := finite_res w
  have hc := TauCeti.Place.card_inertiaSubgroup K w
  obtain ⟨g, hg, hne⟩ : ∃ g ∈ w.integers.inertiaSubgroup K, g ≠ 1 := by
    by_contra! H
    exact h (hc.symm.trans (Subgroup.card_eq_one.2 ((Subgroup.eq_bot_iff_forall _).2 H)))
  refine ⟨g, fun e => hne (Subtype.ext e), mem_dec.1 g.2, fun x hx =>
    (res_eq_iff ((deep_dec g).2 hx) hx).1 ?_⟩
  rw [← TauCeti.Place.ker_residueAut, MonoidHom.mem_ker] at hg
  rw [res_dec g hx, hg]; rfl

/-- At an unramified place an element of the decomposition group acting trivially on residues
is trivial. -/
theorem eq_one_of_unr {w : Pl F L} (h : ram K w = 1) {g : Gal(L/K)} (hg : g • w = w)
    (H : ∀ x, Deep w 0 x → Deep w 1 (g x - x)) : g = 1 := by
  have := finite_res w
  have hc := (TauCeti.Place.card_inertiaSubgroup K w).trans h
  rw [Subgroup.card_eq_one, ← TauCeti.Place.ker_residueAut] at hc
  have : (⟨g, mem_dec.2 hg⟩ : dec K w) ∈ (TauCeti.Place.residueAut K w).ker := by
    ext c
    obtain ⟨x, hx, rfl⟩ := exists_res w c
    exact (res_dec ⟨g, mem_dec.2 hg⟩ hx).symm.trans
      ((res_eq_iff ((deep_dec ⟨g, mem_dec.2 hg⟩).2 hx) hx).2 (H x hx))
  rw [hc, Subgroup.mem_bot] at this
  exact congrArg Subtype.val this

theorem IsFrob.pow {w : Pl F L} {g : Gal(L/K)} (h : IsFrob K w g) (i : ℕ) {x : L}
    (hx : Deep w 0 x) :
    Deep w 0 ((g ^ i) x) ∧ Deep w 1 ((g ^ i) x - x ^ Nat.card F ^ ((dn K w).degree * i)) := by
  induction i with
  | zero => exact ⟨hx, by simpa using deep_zero⟩
  | succ i ih =>
    rw [pow_succ', AlgEquiv.mul_apply]
    have h1 : Deep w 0 (g ((g ^ i) x)) := (deep_dec ⟨g, mem_dec.2 h.1⟩).2 ih.1
    refine ⟨h1, ?_⟩
    have h2 : Deep w 1 ((g ^ i) x ^ Nat.card F ^ (dn K w).degree -
        (x ^ Nat.card F ^ ((dn K w).degree * i)) ^ Nat.card F ^ (dn K w).degree) := by
      have h3 := (res_powA hx (Nat.card F ^ ((dn K w).degree * i))).1
      rw [← res_eq_iff (res_powA ih.1 _).1 (res_powA h3 _).1, (res_powA ih.1 _).2, (res_powA h3 _).2,
        (res_eq_iff ih.1 h3).2 ih.2]
    rw [← pow_mul, ← pow_add, ← Nat.mul_succ] at h2
    simpa using (h.2 _ ih.1).add h2

/-- At an unramified place the order of Frobenius is the residue degree. -/
theorem IsFrob.pow_eq_one_iff {w : Pl F L} {g : Gal(L/K)} (h : IsFrob K w g) (he : ram K w = 1)
    (i : ℕ) : g ^ i = 1 ↔ ine K w ∣ i := by
  have hfix : (g ^ i) • w = w := mem_dec.1 (pow_mem (mem_dec.2 h.1) i)
  have := finite_res w
  have := finite_res (dn K w)
  let := Fintype.ofFinite (dn K w).ResidueField
  have hord : (FiniteField.frobeniusAlgHom (dn K w).ResidueField w.ResidueField) ^ i = 1 ↔
      ine K w ∣ i := by
    rw [← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgHom]; rfl
  rw [← hord]
  have hval : ∀ x, Deep w 0 x →
      ((FiniteField.frobeniusAlgHom (dn K w).ResidueField w.ResidueField) ^ i) (res w x) =
        res w ((g ^ i) x) := fun x hx => by
    rw [(res_eq_iff (h.pow i hx).1 (res_powA hx _).1).2 (h.pow i hx).2, (res_powA hx _).2,
      AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ← Nat.card_eq_fintype_card,
      card_res, pow_mul]
  constructor
  · intro hi
    ext c
    obtain ⟨x, hx, rfl⟩ := exists_res w c
    rw [hval x hx, hi]; rfl
  · intro hi
    refine eq_one_of_unr he hfix fun x hx => (res_eq_iff (h.pow i hx).1 hx).1 ?_
    rw [← hval x hx, hi]; rfl

theorem ord_dec {w : Pl F L} {g : Gal(L/K)} (hg : g • w = w) (x : L) : w.ord (g x) = w.ord x := by
  rw [ord_gal, inv_smul_eq_iff.2 hg.symm]

theorem deep_fix {w : Pl F L} {g : Gal(L/K)} (hg : g • w = w) {a : ℤ} {x : L} :
    Deep w a (g x) ↔ Deep w a x := by
  rw [deep_gal, inv_smul_eq_iff.2 hg.symm]

/-- At an unramified place Frobenius generates the decomposition group. -/
theorem IsFrob.exists_pow {w : Pl F L} {g : Gal(L/K)} (h : IsFrob K w g) (he : ram K w = 1)
    {g' : Gal(L/K)} (hg' : g' • w = w) : ∃ i : ℕ, g ^ i = g' := by
  have hord : orderOf g = ine K w := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((h.pow_eq_one_iff he _).2 dvd_rfl))
    ((h.pow_eq_one_iff he _).1 (pow_orderOf_eq_one g))
  have heq : Subgroup.zpowers g = dec K w := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.2 (mem_dec.2 h.1)) (by
      rw [Nat.card_zpowers, hord, TauCeti.Place.card_decompositionSubgroup,
        show TauCeti.Place.ramificationIdx K w = 1 from he, one_mul])
  exact mem_powers_iff_mem_zpowers.2 (heq ▸ mem_dec.2 hg')

end

end ClassField
