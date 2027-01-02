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

public import ThinPart.GapTheory.CoreFilt
public import ThinPart.GapTheory.CoreMod
public import ThinPart.LevelTheory.ShellAbs
public import ThinPart.WeightModel.Glob

@[expose] public section

set_option linter.all false

/-!
# Assembly of `ShellC` from a cover in matrix form

`Kit` packages a `GapTheory.Flt.Cov` with the remaining inputs of `LevelTheory.Sh.Shell`: the
subgroup `X0`, its index in `dl r`, an auxiliary modulus and absorption at good primes.
`shellC_of_kit` derives `ShellC` from a construction of a `Kit` on top of `HasFit`.
`exists_idx_bound` bounds the index of the image of a subgroup of the rational part of a
pre-cover.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Asm

open Matrix Finset Real NumberField ThinPart
open Shared.Tor (Pm Dm Cg)
open Shared.Exp (und)
open GapTheory.Lat (lieLat)
open GapTheory.Flt (Cov Off)
open LevelTheory (logN)
open LevelTheory.Sh (dl Fills Shell ShellC pow_mem_of_dvd)
open LieArith (TorOf SF)
open scoped commutatorElement

noncomputable section

/-! ### Bookkeeping -/

section Book

variable {k : Type} [Field k] [NumberField k]

theorem logN_nonneg (a : 𝓞 k) : 0 ≤ logN a := log_natCast_nonneg _

theorem logN_mul {a b : 𝓞 k} (ha : a ≠ 0) (hb : b ≠ 0) : logN (a * b) = logN a + logN b := by
  have h : ∀ {a : 𝓞 k}, a ≠ 0 → ((Algebra.norm ℤ a).natAbs : ℝ) ≠ 0 := fun ha => by
    exact_mod_cast Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 ha)
  rw [logN, map_mul, Int.natAbs_mul, Nat.cast_mul, log_mul (h ha) (h hb)]; rfl

theorem log_mul_le {a b : ℕ} {A B : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hA : log a ≤ A)
    (hB : log b ≤ B) : a * b ≠ 0 ∧ log (a * b : ℕ) ≤ A + B :=
  ⟨mul_ne_zero ha hb, by
    rw [Nat.cast_mul, log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]; linarith⟩

/-- Chaining index bounds. -/
theorem relIndex_trans {G : Type} [Group G] {H K M : Subgroup G} (hHK : H ≤ K) (hKM : K ≤ M)
    {A B : ℝ} (h1 : H.relIndex K ≠ 0) (h2 : log (H.relIndex K) ≤ A) (h3 : K.relIndex M ≠ 0)
    (h4 : log (K.relIndex M) ≤ B) : H.relIndex M ≠ 0 ∧ log (H.relIndex M) ≤ A + B := by
  rw [← Subgroup.relIndex_mul_relIndex H K M hHK hKM]; exact log_mul_le h1 h3 h2 h4

/-- The index of the image of a subgroup of bounded index inside a subgroup. -/
theorem relIndex_map_trans {Y G : Type} [Group Y] [Group G] (φ : Y →* G) {H : Subgroup Y}
    {M : Subgroup G} (hM : φ.range ≤ M) {A B : ℝ} (h1 : H.index ≠ 0) (h2 : log H.index ≤ A)
    (h3 : φ.range.relIndex M ≠ 0) (h4 : log (φ.range.relIndex M) ≤ B) :
    (H.map φ).relIndex M ≠ 0 ∧ log ((H.map φ).relIndex M) ≤ A + B :=
  let ⟨h5, h6⟩ := GapTheory.Lift.relIndex_map_le φ h1
  relIndex_trans (Subgroup.map_le_range φ H) hM h5
    ((log_le_log (by positivity) (by exact_mod_cast h6)).trans h2) h3 h4

/-- The index of an intersection. -/
theorem index_inf_trans {Y : Type} [Group Y] {H K : Subgroup Y} {A B : ℝ} (h1 : H.index ≠ 0)
    (h2 : log H.index ≤ A) (h3 : K.relIndex H ≠ 0) (h4 : log (K.relIndex H) ≤ B) :
    (H ⊓ K).index ≠ 0 ∧ log (H ⊓ K).index ≤ B + A := by
  have := relIndex_trans (inf_le_left : H ⊓ K ≤ H) le_top (A := B) (B := A)
    (by rwa [Subgroup.inf_relIndex_left]) (by rwa [Subgroup.inf_relIndex_left])
    (by rwa [Subgroup.relIndex_top_right]) (by rwa [Subgroup.relIndex_top_right])
  rwa [Subgroup.relIndex_top_right] at this

end Book

variable {A : Amb} {P : Arith A}

theorem σ_mem_dl (r : Rat P) (γ : P.Γ) : r.σ.toHomUnits γ ∈ dl r :=
  ⟨⟨r.aut γ, (Tor.nrm_rlz P r).nrm γ⟩, (Tor.nrm_rlz P r).mem γ⟩

/-- The unit of the logarithmic budget for a modulus `b` and an extension `L`. -/
def bud (L : Type) [Field L] [NumberField L] (b : 𝓞 P.k) : ℝ :=
  logN b + P.deg + log (LieArith.dsc L)

theorem bud_nonneg (L : Type) [Field L] [NumberField L] (b : 𝓞 P.k) : 0 ≤ bud L b :=
  add_nonneg (add_nonneg (logN_nonneg b) (Nat.cast_nonneg _)) (log_nonneg LieArith.one_le_dsc)

/-! ### The index of the rational part -/

section Idx

variable {L : Type} [Field L] [NumberField L] [Algebra P.k L]

theorem nrmA_up (b : 𝓞 P.k) :
    GapTheory.Sel.nrmA (algebraMap (𝓞 P.k) (𝓞 L) b) =
      (Algebra.norm ℤ b).natAbs ^ Module.finrank P.k L := by
  rw [GapTheory.Sel.nrmA, ← Set.image_singleton, ← Ideal.map_span, Ideal.absNorm_algebraMap,
    Ideal.absNorm_span_singleton, IsFractionRing.finrank_eq (𝓞 P.k) P.k (𝓞 L) L]

theorem up_ne_zero {b : 𝓞 P.k} (hb : b ≠ 0) : algebraMap (𝓞 P.k) (𝓞 L) b ≠ 0 :=
  (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hb

theorem sel_size_le {d : ℕ} (hd : Module.finrank P.k L ≤ d) (b : 𝓞 P.k) :
    GapTheory.Sel.size (algebraMap (𝓞 P.k) (𝓞 L) b) ≤ (d + 1) * bud L b := by
  have hd' : (Module.finrank P.k L : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (Module.finrank ℚ L : ℝ) = P.deg * Module.finrank P.k L := by
    rw [Arith.deg, ← Nat.cast_mul, Module.finrank_mul_finrank]
  have h2 := logN_nonneg b
  have h3 : 0 ≤ P.deg := Nat.cast_nonneg _
  have h4 : 0 ≤ log (LieArith.dsc L) := log_nonneg LieArith.one_le_dsc
  have h5 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [GapTheory.Sel.size, nrmA_up, Nat.cast_pow, log_pow, h1, bud]
  change _ + _ * logN b + log (LieArith.dsc L) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hd' h3, mul_le_mul_of_nonneg_right hd' h2]

open GapTheory.Lift (Ctl ratG) in
/-- **Index of the rational part.** For a pre-cover `Y` with controlled block matrices over
`F`, the subgroup of elements defined over `L` has controlled index and exponent. -/
theorem exists_idx_bound (N R₀ d : ℕ) : ∃ (e : ℕ) (c : ℝ), 0 < e ∧ 0 ≤ c ∧
    ∀ (A : Amb) (P : Arith A) (L F : Type) [Field L] [NumberField L] [Algebra P.k L] [Field F]
      [Algebra L F] (n R : ℕ) (blk : Fin n → Fin R) (b : 𝓞 P.k) (Y : Type) [Group Y]
      (ρ : Y →* (Mat n F)ˣ), n ≤ N → R ≤ R₀ → Module.finrank P.k L ≤ d → b ≠ 0 →
      (∀ y, Ctl blk (algebraMap (𝓞 P.k) (𝓞 L) b) (ρ y)) →
      (ratG L ρ).index ≠ 0 ∧ log (ratG L ρ).index ≤ c * bud L b ∧
        ∀ y : Y, y ^ e ∈ ratG L ρ := by
  obtain ⟨e, c, he, hc, H⟩ := GapTheory.Lift.exists_lift_bound_blk R₀ N
  refine ⟨e, c * (d + 1), he, by positivity, fun A P L F _ _ _ _ _ n R blk b Y _ ρ hn hR hd hb h => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := H L F (Fin R) n blk _ Y ρ (by simpa using hR)
    (fun i => (GapTheory.Lift.sz_le i).trans hn) (up_ne_zero hb) h
  exact ⟨h1, h2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sel_size_le hd b) hc), h3⟩

end Idx

/-! ### The kit -/

/-- A cover in matrix form with the remaining inputs of `Shell`. The exponent `e₀` governs
`X0`, `p₀` is the threshold for the residue characteristic and `E` the logarithmic budget. -/
structure Kit (r : Rat P) (L : Type) [Field L] [NumberField L] [Algebra P.k L] (n R e₀ p₀ : ℕ)
    (E : ℝ) where
  C : Cov r L n R
  e0_dvd : C.e0 ∣ e₀
  b_le : logN C.b ≤ E
  X0 : Subgroup C.X
  pow0 : ∀ x : C.X, x ^ e₀ ∈ X0
  idx_ne : (X0.map C.rep).relIndex (dl r) ≠ 0
  idx_le : log ((X0.map C.rep).relIndex (dl r)) ≤ E
  /-- An auxiliary modulus. -/
  m : 𝓞 P.k
  m_ne : m ≠ 0
  m_le : logN m ≤ E
  absorb : ∀ v : Plc P.k, p₀ < chr v → C.b ∉ v.asIdeal → m ∉ v.asIdeal →
    SelfDualAt (lieLat r) v P.ck →
    (∀ w : Pm L, und P.k w = v → ∀ x, Dm w 0 (C.u x : Mat n L)) →
    ∀ Z N : Subgroup C.X, (∀ x, (∀ w : Pm L, und P.k w = v → Cg w 1 (C.u x)) → x ∈ N) →
    Fills (lieLat r) C.rep P.ck v Z → X0 ≤ Z ⊔ N

variable {r : Rat P} {L : Type} [Field L] [NumberField L] [Algebra P.k L] {n R e₀ p₀ : ℕ} {E : ℝ}

/-- The `Shell` attached to a kit. -/
def Kit.shell (K : Kit r L n R e₀ p₀ E) {e p : ℕ} {a : 𝓞 P.k} {E' : ℝ}
    (O : GapTheory.Flt.Out K.C e p a E') (he : e₀ * e₀ ∣ e) (hp : p₀ ≤ p) (ha : a ≠ 0)
    (haE : logN a ≤ E') (hE : E ≤ E')
    (hoff : ∀ v : Plc P.k, a ∉ v.asIdeal → K.C.b ∉ v.asIdeal ∧ K.m ∉ v.asIdeal ∧
      SelfDualAt (lieLat r) v P.ck ∧ r.EndAt (lieLat r) v) : Shell r e p E' where
  X := K.C.X
  rep := K.C.rep
  mem := K.C.mem
  X0 := K.X0
  comm_mem x y := pow_mem_of_dvd ((dvd_mul_right _ _).trans he) (K.pow0 _)
  idx_ne := K.idx_ne
  idx_le := K.idx_le.trans hE
  pow_mem γ := by
    obtain ⟨x, hx⟩ := K.C.lift0 _ (σ_mem_dl r γ)
    exact pow_mem_of_dvd ((Nat.mul_dvd_mul_right K.e0_dvd _).trans he) ⟨x ^ e₀, K.pow0 x, by
      rw [map_pow, hx, pow_mul]⟩
  a := a
  a_ne := ha
  a_le := haE
  off v hv := (hoff v hv).2.2
  F := O.F
  mem_Γ := O.mem_Γ
  bad_le := O.bad_le
  good_le := O.good_le
  lift := O.lift
  absorb v _ hv Z hZ := by
    obtain ⟨hb, hm, hs, -⟩ := hoff v hv.1
    refine K.absorb v (hp.trans_lt hv.2.1) hb hm hs (fun w hw x => ?_) Z _ 
      (fun x hx => (O.good_iff v hv x).2 hx) hZ
    have := GapTheory.Flt.Cov.dm_u w x
    rwa [GapTheory.Flt.Cov.β_eq_zero (show Off K.C.b w by rw [Off, hw]; exact hb),
      Nat.cast_zero, neg_zero] at this

end

end Shared.Asm
