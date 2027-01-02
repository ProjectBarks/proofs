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

public import SuperApproximation.BoundedAffine.Action
public import SuperApproximation.Cocycles.Blocks

/-!
# The graph of a cocycle modulo `p`
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Coc

open Finset Matrix
open SuperApproximation (red)
open Shared (QMat QVec LieModel AffModel eb intV_eb moduli)
open Shared.Dim.LP (big_fibre)
open Calculus.Ad (vec_eq_sum)
open Expansion (ZMat zq exists_zq SMat smod sqm sqm_inj liftMat sA sintMod)
open StrongApprox hiding Mat

noncomputable section

abbrev Γ {d : ℕ} (Ω : Finset (GL (Fin d) ℚ)) : Type := SuperApproximation.gen Ω

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-! ### `f` over any ring -/

def fZ (i : Fin M.𝔤.D) : ZMat M.n := (exists_zq (M.f_int _ (intV_eb i))).choose

theorem zq_fZ (i : Fin M.𝔤.D) : zq _ (fZ M i) = M.f (eb i) :=
  (exists_zq (M.f_int _ (intV_eb i))).choose_spec

def fG {R : Type} [CommRing R] : Vec M.𝔤.D R →ₗ[R] Mx M.n R :=
  Fintype.linearCombination R fun i => (Int.castRingHom R).mapMatrix (fZ M i)

variable {M}

theorem fG_apply {R : Type} [CommRing R] (x : Vec M.𝔤.D R) :
    fG M x = ∑ i, x i • (Int.castRingHom R).mapMatrix (fZ M i) := rfl

theorem map_fG {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Vec M.𝔤.D R) :
    φ.mapMatrix (fG M x) = fG M (φ ∘ x) := by
  rw [fG_apply, fG_apply, map_sum]
  refine sum_congr rfl fun i _ => Matrix.ext fun a b => ?_
  simp

theorem fG_rat (x : QVec M.𝔤.D) : fG M x = M.f x := by
  rw [fG_apply]
  conv_rhs => rw [vec_eq_sum x, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, ← zq_fZ]

theorem fG_eq {K : Type} [Field K] [CharZero K] (x : Vec M.𝔤.D K) : fG M x = fk M K x := by
  rw [fG_apply, fk, extV_apply]
  exact sum_congr rfl fun i _ => by rw [zc_eq, zq_fZ]

variable (M)

def sS (g : Γ Ω) : SMat q₀ M.n := liftMat (M.S g) fun i j => (M.σ_int g i j).1

/-- `Ad g` modulo `p`. -/
def rA (p : ℕ) : Γ Ω →* Mx M.𝔤.D (ZMod p) := rdHom M.ρ M.int p

/-- `σ g` modulo `p`. -/
def rS (p : ℕ) : Γ Ω →* Mx M.n (ZMod p) := rdHom M.σ M.σ_int p

/-- The primes under consideration. -/
def Ok (p : ℕ) : Prop := p.Prime ∧ ¬ p ∣ q₀ ∧ ¬ p ∣ M.c

variable {M} {p : ℕ}

theorem Ok.mod (h : Ok M p) : p ∈ moduli q₀ := ⟨h.1.pos, h.1.coprime_iff_not_dvd.2 h.2.1⟩

theorem rA_eq (h : Ok M p) (g : Γ Ω) : rA M p g = red p (M.ρ g) := rdHom_apply _ h.mod.2 g
theorem rS_eq (h : Ok M p) (g : Γ Ω) : rS M p g = red p (M.σ g) := rdHom_apply _ h.mod.2 g

theorem rS_pj (h : Ok M p) (g : Γ Ω) :
    pjG (dual M).a (dual M).b (rS M p g) = (dual M).m • rS M p g := by
  have : pjG (dual M).a (dual M).b (sS M g) = (dual M).m • sS M g := sqm_inj (by
    rw [map_pjG, map_nsmul]; exact (dual M).fix _ (M.σ_mem g))
  have := congrArg (smod h.mod.2) this
  rw [map_pjG, map_nsmul] at this
  rw [rS_eq h]; exact this

theorem rS_fG (h : Ok M p) (g : Γ Ω) (x : Vec M.𝔤.D (ZMod p)) :
    rS M p g * fG M x = fG M (rA M p g *ᵥ x) * rS M p g := by
  obtain ⟨z, rfl⟩ := Expansion.exists_cv x
  have : sS M g * fG M (Expansion.cv z) = fG M (sA M.toModel g *ᵥ Expansion.cv z) * sS M g :=
    sqm_inj (by
      rw [map_mul, map_mul, map_fG, map_fG, fG_rat, fG_rat]
      rw [show (Expansion.sint q₀).subtype ∘ (sA M.toModel g *ᵥ Expansion.cv z) = _ from
        Expansion.sqv_mulVec (sA M.toModel g) (Expansion.cv z)]
      exact M.σ_f g _)
  have := congrArg (smod h.mod.2) this
  have e : sintMod h.mod.2 ∘ (sA M.toModel g *ᵥ Expansion.cv z) =
      smod h.mod.2 (sA M.toModel g) *ᵥ Expansion.cv z := funext fun i => by
    rw [Function.comp_apply, RingHom.map_mulVec, Expansion.map_cv]; rfl
  rw [map_mul, map_mul, map_fG, map_fG, e, Expansion.map_cv] at this
  rw [rS_eq h, rA_eq h]; exact this

theorem mem_ker (h : Ok M p) (g : Γ Ω) : g ∈ M.ker p ↔ rA M p g = 1 := by
  rw [rA_eq h]; exact M.mem_ker p h.mod g

theorem mem_kH (h : Ok M p) (g : Γ Ω) : g ∈ M.kH p ↔ rA M p g = 1 ∧ rS M p g = 1 := by
  rw [rS_eq h, ← mem_ker h]; exact M.mem_kH p h.mod g

/-! ### The kernel of the central extension -/

theorem relIndex_le (h : Ok M p) : (M.kH p).relIndex (M.ker p) ≤ M.B := by
  simpa using M.bound p 1 h.1 h.2.1 h.2.2

theorem ker_eq (h : Ok M p) :
    (M.kH p).subgroupOf (M.ker p) = ((rS M p).toHomUnits.comp (M.ker p).subtype).ker := by
  ext g
  rw [Subgroup.mem_subgroupOf, mem_kH h, MonoidHom.mem_ker, Units.ext_iff]
  exact and_iff_right ((mem_ker h g).1 g.2)

theorem pow_mem_kH (h : Ok M p) {g : Γ Ω} (hg : g ∈ M.ker p) : g ^ M.B.factorial ∈ M.kH p := by
  have : NeZero p := ⟨h.1.ne_zero⟩
  have h0 : (M.kH p).relIndex (M.ker p) ≠ 0 := by
    rw [Subgroup.relIndex, ker_eq h, Subgroup.index_ker]
    exact Nat.card_pos.ne'
  obtain ⟨k, hk, hle, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h0 hg
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hk (hle.trans (relIndex_le h))
  rw [ht, pow_mul]
  exact pow_mem hm.1 t

theorem card_ker_le (h : Ok M p) : (rS M p '' (M.ker p : Set (Γ Ω))).ncard ≤ M.B := by
  have : NeZero p := ⟨h.1.ne_zero⟩
  refine le_trans ?_ (relIndex_le h)
  rw [Subgroup.relIndex, ker_eq h, Subgroup.index_ker]
  set φ := (rS M p).toHomUnits.comp (M.ker p).subtype
  have : rS M p '' (M.ker p : Set (Γ Ω)) = Units.val '' (φ.range : Set _) := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, g.2, rfl⟩
  rw [this, Set.ncard_image_of_injective _ Units.val_injective, ← Nat.card_coe_set_eq]
  rfl

theorem inv_mul_mem (h : Ok M p) {g g' : Γ Ω} (e : rA M p g = rA M p g') :
    g⁻¹ * g' ∈ M.ker p := by
  rw [mem_ker h, map_mul, ← e, ← map_mul, inv_mul_cancel, map_one]

/-! ### The graph -/

variable (M p) in
/-- A cocycle modulo `N`. -/
structure IsCoc (N : Submodule (ZMod p) (Vec M.n (ZMod p))) (z : Γ Ω → Vec M.n (ZMod p)) :
    Prop where
  stab : ∀ g, ∀ w ∈ N, rS M p g *ᵥ w ∈ N
  ker : ∀ g ∈ M.kH p, z g ∈ N
  mul : ∀ g h, z (g * h) - (z g + rS M p g *ᵥ z h) ∈ N

variable (M) in
/-- The graph of `z`, saturated by `N`. -/
def Gr (N : Submodule (ZMod p) (Vec M.n (ZMod p))) (z : Γ Ω → Vec M.n (ZMod p)) :
    Set (BM M (ZMod p)) :=
  {X | ∃ g c, c - z g ∈ N ∧ X = blk (rA M p g) (rS M p g) c 1}

variable {N : Submodule (ZMod p) (Vec M.n (ZMod p))} {z : Γ Ω → Vec M.n (ZMod p)}

theorem mem_Gr (g : Γ Ω) : blk (rA M p g) (rS M p g) (z g) 1 ∈ Gr M N z :=
  ⟨g, _, by simp, rfl⟩

theorem IsCoc.congr (h : Ok M p) (hz : IsCoc M p N z) {g g' : Γ Ω} (h1 : rA M p g = rA M p g')
    (h2 : rS M p g = rS M p g') : z g' - z g ∈ N := by
  have hk : g⁻¹ * g' ∈ M.kH p := by
    rw [mem_kH h, ← mem_ker h]
    exact ⟨inv_mul_mem h h1, by rw [map_mul, ← h2, ← map_mul, inv_mul_cancel, map_one]⟩
  have := add_mem (hz.mul g (g⁻¹ * g')) (hz.stab g _ (hz.ker _ hk))
  rw [mul_inv_cancel_left] at this
  convert this using 1; abel

theorem IsCoc.grp [Fact p.Prime] (h : Ok M p) (hz : IsCoc M p N z) : MGrp (Gr M N z) where
  one := ⟨1, 0, by simpa using hz.ker 1 (one_mem _), by simp [blk_one]⟩
  mul := by
    rintro _ ⟨g, c, hc, rfl⟩ _ ⟨g', c', hc', rfl⟩
    refine ⟨g * g', rS M p g *ᵥ c' + c, ?_, by simp [blk_mul]⟩
    have := sub_mem (add_mem hc (hz.stab g _ hc')) (hz.mul g g')
    rw [mulVec_sub] at this
    convert this using 1; abel
  inv := by
    rintro _ ⟨g, c, hc, rfl⟩
    refine ⟨_, ⟨g⁻¹, -(rS M p g⁻¹ *ᵥ c), ?_, rfl⟩, ?_⟩
    · have h1 := hz.mul g g⁻¹
      rw [mul_inv_cancel] at h1
      have h2 := sub_mem (sub_mem h1 (hz.ker 1 (one_mem _))) hc
      have := hz.stab g⁻¹ _ h2
      rw [mulVec_sub, mulVec_sub, mulVec_sub, mulVec_sub, mulVec_add, mulVec_mulVec, ← map_mul,
        inv_mul_cancel, map_one, one_mulVec] at this
      convert this using 1; abel
    · rw [blk_mul, ← map_mul, ← map_mul, mulVec_neg, mulVec_mulVec, ← map_mul]; simp [blk_one]

theorem card_fib {α β : Type} [Finite α] [Nonempty β] (A : Set α) (f : α → β) {k l : ℕ}
    (h1 : (f '' A).ncard ≤ k) (h2 : ∀ x ∈ A, {w ∈ A | f w = f x}.ncard ≤ l) :
    A.ncard ≤ k * l := by
  obtain ⟨y, hy⟩ := big_fibre A (Set.toFinite _) f
  refine hy.trans (Nat.mul_le_mul h1 ?_)
  by_cases he : ∃ x ∈ A, f x = y
  · obtain ⟨x, hx, rfl⟩ := he; exact h2 x hx
  · rw [Set.eq_empty_of_forall_notMem (s := {w ∈ A | f w = y}) fun x hx => he ⟨x, hx⟩]; simp

theorem ex_Gr {X : BM M (ZMod p)} (h : X ∈ Gr M N z) :
    ∃ g, X = blk (rA M p g) (rS M p g) (bC X) 1 ∧ bA X = rA M p g ∧ bS X = rS M p g ∧
      bC X - z g ∈ N := by
  obtain ⟨g, c, hc, rfl⟩ := h
  exact ⟨g, by simp, by simp, by simp, by simpa using hc⟩

theorem IsCoc.card (h : Ok M p) (hz : IsCoc M p N z) :
    (Gr M N z).ncard ≤ (Set.range (rA M p)).ncard * (M.B * (N : Set (Vec M.n (ZMod p))).ncard) := by
  have : NeZero p := ⟨h.1.ne_zero⟩
  refine card_fib _ bA (Set.ncard_le_ncard ?_) fun X hX => ?_
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨g, -, e, -⟩ := ex_Gr hX
    exact ⟨g, e.symm⟩
  obtain ⟨g₀, -, e0, -⟩ := ex_Gr hX
  rw [e0]
  refine card_fib _ bS ?_ fun Y hY => ?_
  · refine (Set.ncard_le_ncard (t := (rS M p g₀ * ·) '' (rS M p '' (M.ker p : Set (Γ Ω)))) ?_).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans (card_ker_le h))
    rintro _ ⟨Y, ⟨hY, e1⟩, rfl⟩
    obtain ⟨g, -, e2, e3, -⟩ := ex_Gr hY
    exact ⟨_, ⟨_, inv_mul_mem h (e2.symm.trans e1).symm, rfl⟩, by simp [← map_mul, e3]⟩
  obtain ⟨hY, e1⟩ := hY
  obtain ⟨g₁, -, e2, e3, -⟩ := ex_Gr hY
  rw [e3]
  refine (Set.ncard_le_ncard (t := (fun w => blk (rA M p g₀) (rS M p g₁) (w + z g₁) 1) ''
    (N : Set (Vec M.n (ZMod p)))) ?_).trans (Set.ncard_image_le (Set.toFinite _))
  rintro Z ⟨⟨hZ, f1⟩, f2⟩
  obtain ⟨g, f0, f3, f4, hc⟩ := ex_Gr hZ
  have h1 := e2.symm.trans (e1.trans (f3.symm.trans f1).symm)
  have h2 := (f4.symm.trans f2).symm
  exact ⟨bC Z - z g₁, by simpa using add_mem hc (hz.congr h h1 h2), by
    rw [f0, f3.symm.trans f1, ← h2]; simp⟩

/-- Raising to the power `B!` makes lifts of unipotent elements unipotent. -/
theorem lift_unip [Fact p.Prime] (h : Ok M p) (hp : M.𝔤.D + (M.n + 1) ≤ p) {g : Γ Ω}
    (hg : rA M p g ^ p = 1) (c : Vec M.n (ZMod p)) :
    (blk (rA M p (g ^ M.B.factorial)) (rS M p (g ^ M.B.factorial)) c 1 : BM M (ZMod p)) ^ p = 1 := by
  have h1 : g ^ p ∈ M.ker p := by rwa [mem_ker h, map_pow]
  obtain ⟨-, h2⟩ := (mem_kH h _).1 (pow_mem_kH h h1)
  rw [← pow_mul, mul_comm, pow_mul, map_pow] at h2
  refine pow_p_of_nil hp (pow_D ?_)
  rw [← blk_one, blk_sub, sub_self]
  refine blk_nil _ ⟨M.𝔤.D, nil_of_pow_p ?_⟩ ⟨M.n, nil_of_pow_p h2⟩
  rw [map_pow, ← pow_mul, mul_comm, pow_mul, hg, one_pow]

end

end ProductTheory.Coc
