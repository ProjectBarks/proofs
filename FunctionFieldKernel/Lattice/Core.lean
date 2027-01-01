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

public import FunctionFieldKernel.Lattice.Short

/-!
# Discreteness and reduction for a pair of places `{v, ∞}`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace LatticeAction

open KernelCore KernelCore.Trees
open StrongApproximation (pg pg_ne finite_pdeg_le)
open KernelCore.Algebra (Q coord coord_smul ext_coord InR mkUnit isUnit_iff_nrd aniso_left aniso_right
  inOS_integral gsmul)

variable {k : Type} [Field k] [FFld k] [RatF k] {a b : k}
  {K₁ K₂ : Type} [Field K₁] [DVal K₁] [_root_.Algebra k K₁]
  [Field K₂] [DVal K₂] [_root_.Algebra k K₂]

/-- `K₁` carries the valuation of `v` and `K₂` the valuation at `∞`. -/
structure Pair (v : Place k) (W : Set (Place k)) (ρ₁ : Q k a b →ₐ[k] M2 K₁)
    (ρ₂ : Q k a b →ₐ[k] M2 K₂) : Prop where
  aniso : Aniso a b
  mem : v ∈ W
  only : ∀ w ∈ W, w = v
  kx₁ : ∀ c : k, kx K₁ c = -ordv v c
  kx₂ : ∀ c : k, kx K₂ c = -ordInf c
  q₁ : qres K₁ = resCard v
  q₂ : qres K₂ = qcard k
  tr₁ : ∀ x, tr (ρ₁ x) = algebraMap k K₁ (trd x)
  tr₂ : ∀ x, tr (ρ₂ x) = algebraMap k K₂ (trd x)
  det₁ : ∀ x, (ρ₁ x).det = algebraMap k K₁ (nrd x)
  det₂ : ∀ x, (ρ₂ x).det = algebraMap k K₂ (nrd x)

theorem val_eq_of_kx {K : Type} [Field K] [DVal K] [_root_.Algebra k K]
    (w : Valuation k (WithZero (Multiplicative ℤ)))
    (h : ∀ c : k, kx K c = WithZero.log (w c)) (c : k) : val (algebraMap k K c) = w c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [val_eq_ex (alg_ne' hc), ← WithZero.exp_log ((Valuation.ne_zero_iff w).2 hc), ← h]; rfl

namespace Pair

variable {v : Place k} {W : Set (Place k)} {ρ₁ : Q k a b →ₐ[k] M2 K₁}
  {ρ₂ : Q k a b →ₐ[k] M2 K₂} (H : Pair v W ρ₁ ρ₂)
include H

theorem kb₁ {t : ℤ} {c : k} : KB K₁ t c ↔ v.valuation k c ≤ WithZero.exp t := by
  rw [KB, Bd, val_eq_of_kx (v.valuation k) fun c => by rw [H.kx₁, ordv, neg_neg]]

theorem int₁ (x : OInt k) (hx : x ≠ 0) : kx K₁ (up x) ≤ 0 :=
  (kb_iff (up_ne hx)).1 (H.kb₁.2 (by simpa using v.valuation_le_one (K := k) x))

theorem int₂ (x : OInt k) (hx : x ≠ 0) : kx K₂ (up x) = pdeg x := by
  rw [H.kx₂, ordInf_coe hx, neg_neg]

theorem pg₁ : kx K₁ (up (pg v)) = -1 := by rw [H.kx₁, ordv_pg]

theorem deg_pos : 0 < pdeg (pg v) := by
  have h := two_le_qres K₁
  rw [H.q₁, resCard_eq] at h
  refine Nat.pos_of_ne_zero fun e => ?_
  rw [e] at h; simp at h

theorem exists_int {c : k} (hc : SI v c) (h : KB K₁ 0 c) : ∃ x : OInt k, up x = c :=
  exists_up hc (by simpa using H.kb₁.1 h)

/-- Finitely many elements integral outside `v` are bounded at `v` and at `∞`. -/
theorem finite_bdd (t₁ t₂ : ℤ) : {c : k | SI v c ∧ KB K₁ t₁ c ∧ KB K₂ t₂ c}.Finite := by
  have hp : up (pg v) ^ t₁.toNat ≠ 0 := pow_ne_zero _ (up_ne (pg_ne v))
  refine (((finite_pdeg_le (k := k) ((t₁.toNat * pdeg (pg v) : ℕ) + t₂).toNat).image
    fun x => up x / up (pg v) ^ t₁.toNat)).subset ?_
  rintro c ⟨hc, h₁, h₂⟩
  have hsi : SI v (up (pg v) ^ t₁.toNat * c) := by
    have := (si_up v (pg v ^ t₁.toNat)).mul hc
    rwa [up, map_pow] at this
  obtain ⟨x, hx⟩ := H.exists_int hsi (KB.mono (KB.mul (kb_kx _) h₁) (by rw [kx_pow, H.pg₁]; omega))
  refine ⟨x, ?_, by simp only [hx]; field_simp⟩
  change pdeg x ≤ _
  by_cases hx0 : x = 0
  · subst hx0; simp [pdeg, toPoly]
  · have := (kb_iff (up_ne hx0)).1 (hx ▸ KB.mul (kb_kx (K := K₂) _) h₂)
    rw [H.int₂ x hx0, kx_pow, H.int₂ _ (pg_ne v)] at this
    push_cast; omega

variable {O : Submodule (OInt k) (Q k a b)} (hO : IsOrder O)
include hO

/-- **Discreteness.** -/
theorem finite_disc (t₁ t₂ : ℤ) :
    {x : Q k a b | InOS O W x ∧ MBd t₁ (ρ₁ x) ∧ MBd t₂ (ρ₂ x)}.Finite := by
  obtain ⟨r, hr, -, hout⟩ := exists_sandwich hO
  obtain ⟨n₁, h₁⟩ := exists_cmp (aniso_left H.aniso) (aniso_right H.aniso) ρ₁ H.tr₁
  obtain ⟨n₂, h₂⟩ := exists_cmp (aniso_left H.aniso) (aniso_right H.aniso) ρ₂ H.tr₂
  have hf := Set.Finite.pi fun _ : Fin 4 =>
    H.finite_bdd (kx K₁ (up r) + (t₁ + n₁)) (kx K₂ (up r) + (t₂ + n₂))
  refine Set.Finite.of_finite_image (f := fun x => coord (up r • x)) (hf.subset ?_)
    fun x _ y _ e => smul_right_injective _ (up_ne hr) (ext_coord (congrFun e))
  rintro _ ⟨x, ⟨⟨s, hs, hx⟩, m₁, m₂⟩, rfl⟩ j -
  refine ⟨si_of_supp H.only hs ?_, QB.smul (kb_kx _) ((h₁ t₁ x).2 m₁) j,
    QB.smul (kb_kx _) ((h₂ t₂ x).2 m₂) j⟩
  obtain ⟨y, hy⟩ := hout _ hx j
  rw [gsmul, coord_smul] at hy
  dsimp only; rw [coord_smul, mul_left_comm, ← hy]
  exact si_up v y

/-- **Short elements.** Every pair of vertices is near the images of the base points under
an element of the `S`-order whose norm is an integer of bounded degree. -/
theorem exists_close : ∃ B : ℕ, ∀ (x₁ : Vert K₁) (x₂ : Vert K₂),
    ∃ (u : (Q k a b)ˣ) (ν : OInt k), InOS O W (u : Q k a b) ∧ ν ≠ 0 ∧
      up ν = nrd (u : Q k a b) ∧ pdeg ν ≤ B ∧
      dst x₁ (vert (Units.map ρ₁.toMonoidHom u)) ≤ B ∧
      dst x₂ (vert (Units.map ρ₂.toMonoidHom u)) ≤ B := by
  obtain ⟨r, hr, hin, -⟩ := exists_sandwich hO
  obtain ⟨n₁, h₁⟩ := exists_cmp (aniso_left H.aniso) (aniso_right H.aniso) ρ₁ H.tr₁
  obtain ⟨n₂, h₂⟩ := exists_cmp (aniso_left H.aniso) (aniso_right H.aniso) ρ₂ H.tr₂
  obtain ⟨c, hc⟩ := exists_short ρ₁ ρ₂ (fun t x => (h₁ t x).1) (fun t x => (h₂ t x).1)
    (H.q₁.trans (resCard_eq v)) H.q₂ H.int₁ H.int₂ (up_ne (pg_ne v)) (up_ne hr) H.pg₁
    (H.int₂ _ (pg_ne v))
  refine ⟨2 * c, fun x₁ x₂ => ?_⟩
  obtain ⟨m, z, hz, hz0, l₁, l₂⟩ := hc x₁ x₂
  have hp : up (pg v) ^ m ≠ 0 := pow_ne_zero _ (up_ne (pg_ne v))
  have hS : InOS O W ((up r * (up (pg v) ^ m)⁻¹) • z) := by
    refine inOS_of_supp (supp_pg H.mem m) (inOS_of_mem ?_)
    rw [smul_smul, show up (pg v ^ m) * (up r * (up (pg v) ^ m)⁻¹) = up r by
      rw [up, map_pow]; change up (pg v) ^ m * _ = _; field_simp]
    exact hin z hz
  have h0 : nrd ((up r * (up (pg v) ^ m)⁻¹) • z) ≠ 0 := fun e =>
    hz0 ((smul_eq_zero.1 (H.aniso _ e)).resolve_left (mul_ne_zero (up_ne hr) (inv_ne_zero hp)))
  generalize (up r * (up (pg v) ^ m)⁻¹) • z = y at hS h0 l₁ l₂
  let u := mkUnit y h0
  let g₁ : G2 K₁ := Units.map ρ₁.toMonoidHom u
  let g₂ : G2 K₂ := Units.map ρ₂.toMonoidHom u
  have d₁ : dex g₁ = kx K₁ (nrd y) := congrArg ex (H.det₁ y)
  have d₂ : dex g₂ = kx K₂ (nrd y) := congrArg ex (H.det₂ y)
  have e₁ := dex_le_of_lat (g := g₁) l₁
  have e₂ := dex_le_of_lat (g := g₂) l₂
  have f₁ := dst_le_of_lat (g := g₁) l₁
  have f₂ := dst_le_of_lat (g := g₂) l₂
  have hsi : SI v (nrd y) := fun w hw => (inOS_integral hO hS).1 w fun h => hw (H.only w h)
  obtain ⟨ν, hν⟩ := H.exists_int hsi ((kb_iff h0).2 (by omega))
  have hν0 : ν ≠ 0 := fun e => h0 (by rw [← hν, e, up, map_zero])
  rw [d₁, ← hν, H.kx₁] at f₁
  rw [d₂, ← hν, H.int₂ ν hν0] at e₂ f₂
  have hle := ordv_le_pdeg v H.deg_pos hν0
  exact ⟨u, ν, hS, hν0, hν, by omega, by change dst x₁ (vert g₁) ≤ _; omega,
    by change dst x₂ (vert g₂) ≤ _; omega⟩

/-- **Reduction on the two trees.** -/
theorem exists_reps : ∃ (C : Finset (Q k a b)ˣ) (B : ℕ), ∀ (x₁ : Vert K₁) (x₂ : Vert K₂),
    ∃ r ∈ C, ∃ g ∈ gammaW hO W, ∃ u : (Q k a b)ˣ, (u : Q k a b) = g.val * r ∧
      dst x₁ (vert (Units.map ρ₁.toMonoidHom u)) ≤ B ∧
      dst x₂ (vert (Units.map ρ₂.toMonoidHom u)) ≤ B := by
  classical
  obtain ⟨B, hB⟩ := H.exists_close hO
  let N := (finite_pdeg_le (k := k) B).toFinset.erase 0
  obtain ⟨C, hC⟩ := reduce hO H.mem H.only N fun ν hν => Finset.ne_of_mem_erase hν
  refine ⟨C, B, fun x₁ x₂ => ?_⟩
  obtain ⟨u, ν, hS, hν0, hν, hdeg, d₁, d₂⟩ := hB x₁ x₂
  obtain ⟨r, hr, g, hg, e⟩ := hC u hS
    ⟨ν, Finset.mem_erase.2 ⟨hν0, (Set.Finite.mem_toFinset _).2 hdeg⟩, hν⟩
  exact ⟨r, hr, g, hg, u, e, d₁, d₂⟩

end Pair

end LatticeAction

end
