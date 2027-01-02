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

public import ThinPart.LevelTheory.Casimir
public import ThinPart.LevelTheory.Place

@[expose] public section

set_option linter.all false

/-!
# The adjoint lattice of a semisimple Lie algebra over a discretely valued field

An `AdLat P c` consists of a semisimple bracket with integral structure constants and a bound
`b` on the denominators of the dual basis. The lattice `ad (π ^ i O ^ n)` inside `M_n(F)` is a
`FiltLie` and compares with the filtration of `M_n(F)` up to `b`.
-/

namespace LevelTheory.Ad

open Finset Matrix ThinPart Place

noncomputable section

/-- A semisimple bracket with integral structure constants whose dual basis has denominators
bounded by `π ^ b`. -/
structure AdLat {F : Type} [Field F] {n : ℕ} (P : Place F) (c : Bracket n F) where
  ss : IsSemisimple c
  int : ∀ i j l, c i j l ∈ P.O
  b : ℕ
  dual_mem : ∀ i, P.Dv (-b) (dual c i)

namespace AdLat

variable {F : Type} [Field F] {n : ℕ} {P : Place F} {c : Bracket n F} (T : AdLat P c)
  {i j : ℤ} {x y : Vec n F} {M : Mat n F}

include T in
theorem ad_mem (hx : P.Dv i x) : P.Dm i (ad c x) := fun l m => by
  simp only [ad, of_apply]
  exact Ds.sum fun t _ => (hx t).mul' (ds_zero_iff.2 (T.int t m l)) (by omega)

include T in
theorem br_mem (hx : P.Dv i x) (hy : P.Dv j y) : P.Dv (i + j) (br c x y) :=
  ad_mulVec c x y ▸ (T.ad_mem hx).app hy

theorem proj_mem (hM : P.Dm i M) : P.Dv (i - T.b) (proj c M) := fun l =>
  ((hM.mul (T.ad_mem (T.dual_mem l))).trace).mono (by omega)

theorem of_ad_mem (h : P.Dm i (ad c x)) : P.Dv (i - T.b) x := proj_ad T.ss x ▸ T.proj_mem h

include T in
theorem ad_inj : Function.Injective (ad c) := fun x y h => by
  rw [← proj_ad T.ss x, h, proj_ad T.ss]

/-- The lattice `ad (π ^ i O ^ n)`. -/
def L (_ : AdLat P c) (i : ℤ) : AddSubgroup (Mat n F) := (P.vlat n i).map (adL c).toAddMonoidHom

theorem mem_L : M ∈ T.L i ↔ ∃ x, P.Dv i x ∧ ad c x = M := Iff.rfl

theorem ad_mem_L : ad c x ∈ T.L i ↔ P.Dv i x :=
  ⟨fun ⟨_, h, e⟩ => T.ad_inj e ▸ h, fun h => T.mem_L.2 ⟨x, h, rfl⟩⟩

theorem derived {κ : ℕ} (hκ : T.b ≤ κ) (j : ℤ) : T.L (j + κ) ≤
    AddSubgroup.closure {z | ∃ w ∈ T.L 0, ∃ x ∈ T.L j, z = commBr F _ w x} := by
  intro M hM
  obtain ⟨x, hx, rfl⟩ := T.mem_L.1 hM
  rw [← casimir_apply T.ss x, ← adL_apply, map_sum]
  refine sum_mem fun l _ => AddSubgroup.subset_closure ⟨_, T.ad_mem_L.2 (Dv.single l), _,
    T.ad_mem_L.2 ((T.br_mem (T.dual_mem l) hx).mono (by omega)), ?_⟩
  rw [adL_apply, ad_br T.ss, commBr_apply]

/-- The adjoint lattice as a `FiltLie`. -/
def S (κ : ℕ) (hκ : T.b ≤ κ) : FiltLie F (Mat n F) where
  π := P.π
  π_ne := P.π_ne
  L := T.L
  anti _ _ h _ := fun ⟨x, hx, e⟩ => ⟨x, Dv.mono hx h, e⟩
  smul_mem m i M := by
    rw [mem_L, mem_L]
    constructor
    · rintro ⟨x, hx, e⟩
      refine ⟨P.π ^ (-m) • x, ?_, ?_⟩
      · rw [← Dv.zpow_smul m, smul_smul, ← zpow_add₀ P.π_ne]; simpa using hx
      · rw [← adL_apply, map_smul, adL_apply, e, smul_smul, ← zpow_add₀ P.π_ne]; simp
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (Dv.zpow_smul m).2 hx, map_smul (adL c) _ _⟩
  br := commBr F _
  br_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, T.br_mem hx hy, ad_br T.ss x y⟩
  κ := κ
  derived := T.derived hκ

/-- Comparison with the filtration of `M_n(F)`. -/
def lat [CharZero F] (κ : ℕ) (hκ : T.b ≤ κ) : (P.filt n).Lat (T.S κ hκ) T.b where
  g := LinearMap.range (adL c)
  lie := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨br c x y, ad_br T.ss x y⟩
  le_g _ _ := fun ⟨x, _, e⟩ => ⟨x, e⟩
  br_eq _ _ := rfl
  toM := fun ⟨_, hx, e⟩ => e ▸ (T.ad_mem hx).mono (by omega)
  ofM := by
    rintro i _ ⟨x, rfl⟩ h
    exact ⟨x, (T.of_ad_mem h).mono (by omega), rfl⟩

/-- `DVRData` for the adjoint lattice. -/
def dvr (κ : ℕ) (hκ : T.b ≤ κ) : DVRData (T.S κ hκ) P.q :=
  P.dvr _ rfl fun a ha _ _ => fun ⟨x, hx, e⟩ =>
    ⟨a • x, (Dv.smul (ds_zero_iff.2 ha) hx).mono (by omega), e ▸ map_smul (adL c) a x⟩

theorem layer_index (i : ℤ) : (T.L (i + 1)).relIndex (T.L i) ≠ 0 ∧
    (T.L (i + 1)).relIndex (T.L i) ≤ P.q ^ n :=
  by
  suffices h : (T.L (i + 1)).relIndex (T.L i) ≠ 0 ∧
      (T.L (i + 1)).relIndex (T.L i) ≤ Nat.card (Fin n → Fin P.q) by simpa using h
  refine addRelIndex_of_label (fun M l => P.res i (proj c M.1 l)) fun M N h => ?_
  obtain ⟨x, hx, ex⟩ := T.mem_L.1 M.2
  obtain ⟨y, hy, ey⟩ := T.mem_L.1 N.2
  simp only [← ex, ← ey, proj_ad T.ss] at h ⊢
  exact ⟨y - x, fun l => ds_sub_of_res (hx l) (hy l) (congrFun h l), map_sub (adL c) y x⟩

/-! ### Automorphisms -/

variable (P c) in
/-- The group of automorphisms of `c` preserving `O ^ n`. -/
def aut : Subgroup (Mat n F)ˣ where
  carrier := {g | PreservesBracket c (g : Mat n F) ∧ P.Dm 0 (g : Mat n F) ∧
    P.Dm 0 ((g⁻¹ : (Mat n F)ˣ) : Mat n F)}
  one_mem' := ⟨fun x y => by simp, by simpa using Dm.one, by simpa using Dm.one⟩
  mul_mem' := fun ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ => ⟨fun x y => by
      rw [Units.val_mul, ← mulVec_mulVec, k1, h1, mulVec_mulVec, mulVec_mulVec],
    h2.mul' k2 le_rfl, by rw [_root_.mul_inv_rev]; exact k3.mul' h3 le_rfl⟩
  inv_mem' {g} := fun ⟨h1, h2, h3⟩ => ⟨fun x y => by
      have := h1 (((g⁻¹ : (Mat n F)ˣ) : Mat n F) *ᵥ x) (((g⁻¹ : (Mat n F)ˣ) : Mat n F) *ᵥ y)
      simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
      rw [← this, mulVec_mulVec, Units.inv_mul, one_mulVec], h3, h2⟩

variable (P c) in
/-- The inclusion of a group of integral automorphisms. -/
def incl (H : Subgroup (aut P c)) : H →* Mat n F :=
  (Units.coeHom _).comp ((aut P c).subtype.comp H.subtype)

theorem incl_mem {H : Subgroup (aut P c)} (h : H) : P.Dm 0 (incl P c H h) := h.1.2.2.1

theorem incl_pres {H : Subgroup (aut P c)} (h : H) : PreservesBracket c (incl P c H h) :=
  h.1.2.1

theorem conj_eq {H : Subgroup (aut P c)} (h : H) (x : Vec n F) :
    incl P c H h * ad c x * incl P c H h⁻¹ = ad c (incl P c H h *ᵥ x) := by
  rw [intertwine (incl_pres h), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem stab {H : Subgroup (aut P c)} (h : H) (j : ℤ) :
    ∀ M ∈ T.L j, incl P c H h * M * incl P c H h⁻¹ ∈ T.L j := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ((incl_mem h).app hx).mono (by omega), (conj_eq h x).symm⟩

end AdLat

end

end LevelTheory.Ad
