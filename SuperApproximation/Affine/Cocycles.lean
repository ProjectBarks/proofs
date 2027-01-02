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

public import SuperApproximation.Affine.Data

/-!
# Calculus in coordinates and cocycles modulo a module
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp dp_pexp dp_pexp_rem pexp_pow)
open Calculus.Ad (PVec tp vp vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP lgP DpG exists_nat_dv)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} [hp : Fact p.Prime] {M : AffModel q₀ d Ω}

namespace AffModel

variable (M p) in
/-- `N` is an open submodule for the integral elements of `envF f`. -/
structure Stab (N : AddSubgroup (PVec p M.n)) : Prop where
  opn : ∃ T : ℤ, lat T ≤ N
  act : ∀ A ∈ M.envP p, Dp 0 A → ∀ x ∈ N, A *ᵥ x ∈ N

variable {N : AddSubgroup (PVec p M.n)}

theorem Stab.sP (hN : M.Stab p N) (hq : ¬ p ∣ q₀) (g : gen Ω) :
    ∀ x ∈ N, M.sP p g *ᵥ x ∈ N := hN.act _ (envP_sP g) (dp_sP hq g)

theorem Stab.fq (hN : M.Stab p N) {z : PVec p M.𝔤.D} (hz : Dv 0 z) :
    ∀ x ∈ N, M.fq p z *ᵥ x ∈ N := hN.act _ (envP_fq z) (dp_fq hz)

theorem Stab.smul (hN : M.Stab p N) {r : ℚ_[p]} (hr : Ds 0 r) {x : PVec p M.n} (hx : x ∈ N) :
    r • x ∈ N := let ⟨_, hT⟩ := hN.opn; smul_mem_of_lat hT hr hx

theorem stab_lat (T : ℤ) : M.Stab p (lat T) :=
  ⟨⟨T, le_rfl⟩, fun _ _ hA _ hx => dv_mv hA hx (by omega)⟩

theorem Stab.sup (hN : M.Stab p N) (T : ℤ) : M.Stab p (N ⊔ lat T) :=
  ⟨⟨T, le_sup_right⟩, fun A hA hA0 x hx => by simpa using mv_mem_sup hA0 (hN.act A hA hA0) hx⟩

theorem Stab.div (hN : M.Stab p N) (k : ℕ) : M.Stab p (divN k N) := by
  obtain ⟨T, hT⟩ := hN.opn
  exact ⟨⟨T, fun x hx => hT (dv_pw' hx (by omega))⟩, fun A hA hA0 x hx => by
    rw [mem_divN, ← mulVec_smul]; exact hN.act A hA hA0 _ hx⟩

/-- Applying an operator of depth `i` to an approximate element. -/
theorem Stab.mv (hN : M.Stab p N) {A : PMat p M.n} (hA : A ∈ M.envP p) {i j k : ℤ}
    (hi : 0 ≤ i) (hA' : Dp i A) {x : PVec p M.n} (hx : x ∈ N ⊔ lat j) (hk : k ≤ i + j) :
    A *ᵥ x ∈ N ⊔ lat k := sup_mono' (mv_mem_sup hA' (hN.act A hA (hA'.mono hi)) hx) hk

variable (M p) in
/-- `c` is a cocycle on `H` modulo `N`. -/
def Coc (H : Subgroup (gen Ω)) (N : AddSubgroup (PVec p M.n)) (c : gen Ω → PVec p M.n) : Prop :=
  ∀ g ∈ H, ∀ h ∈ H, c (g * h) - (c g + M.sP p g *ᵥ c h) ∈ N

variable {H : Subgroup (gen Ω)} {c : gen Ω → PVec p M.n} {g h : gen Ω}

theorem coc_vP : M.Coc p H N (M.vP p) := fun g _ h _ => by simp [vP_mul]

/-- The coboundary of `u`. -/
def cob (u : PVec p M.n) (g : gen Ω) : PVec p M.n := (M.sP p g - 1) *ᵥ u

theorem cob_mul (u : PVec p M.n) (g h : gen Ω) :
    cob u (g * h) = cob u g + M.sP p g *ᵥ cob u h := by
  simp only [cob, map_mul, mulVec_mulVec, ← add_mulVec]; congr 1; noncomm_ring

theorem Coc.sub_cob (hc : M.Coc p H N c) (u : PVec p M.n) :
    M.Coc p H N fun g => c g - cob u g := fun g hg h hh => by
  convert hc g hg h hh using 1; dsimp only; rw [cob_mul, mulVec_sub]; abel

theorem Coc.smul (hc : M.Coc p H N c) (k : ℕ) : M.Coc p H N fun g => pw p k • c g :=
  fun g hg h hh => by
  convert pw_mem k (hc g hg h hh) using 1; dsimp only; rw [mulVec_smul, smul_sub, smul_add]

namespace Coc
variable (hc : M.Coc p H N c) (hN : M.Stab p N) (hq : ¬ p ∣ q₀)
include hc

theorem one : c 1 ∈ N := by
  have := hc 1 H.one_mem 1 H.one_mem
  simpa using neg_mem this

theorem inv (hg : g ∈ H) : c g⁻¹ + M.sP p g⁻¹ *ᵥ c g ∈ N := by
  have h1 := hc g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel] at h1
  convert sub_mem hc.one h1 using 1; abel

theorem inv_mul (hg : g ∈ H) (hh : h ∈ H) :
    c (g⁻¹ * h) - M.sP p g⁻¹ *ᵥ (c h - c g) ∈ N := by
  convert add_mem (hc _ (inv_mem hg) h hh) (hc.inv hg) using 1
  rw [mulVec_sub]; abel

theorem mul_inv (hg : g ∈ H) (hh : h ∈ H) :
    c (g * h⁻¹) - (c g - M.sP p (g * h⁻¹) *ᵥ c h) ∈ N := by
  have h1 := hc _ (mul_mem hg (inv_mem hh)) h hh
  rw [inv_mul_cancel_right] at h1
  convert neg_mem h1 using 1; abel

include hN hq

theorem act' (g : gen Ω) {x y : PVec p M.n} (h : x - y ∈ N) :
    M.sP p g *ᵥ x - M.sP p g *ᵥ y ∈ N := by rw [← mulVec_sub]; exact hN.sP hq g _ h

theorem conj (hg : g ∈ H) (hh : h ∈ H) :
    c (g * h * g⁻¹) - ((1 - M.sP p (g * h * g⁻¹)) *ᵥ c g + M.sP p g *ᵥ c h) ∈ N := by
  convert add_mem (hc.mul_inv (mul_mem hg hh) hg) (hc g hg h hh) using 1
  rw [sub_mulVec, one_mulVec]; abel

theorem comm (hg : g ∈ H) (hh : h ∈ H) :
    c ⁅g, h⁆ - ((1 - M.sP p (g * h * g⁻¹)) *ᵥ c g + (M.sP p g - M.sP p ⁅g, h⁆) *ᵥ c h) ∈ N := by
  have hk : g * h * g⁻¹ ∈ H := mul_mem (mul_mem hg hh) (inv_mem hg)
  rw [commutatorElement_def]
  convert add_mem (hc.mul_inv hk hh) (hc.conj hN hq hg hh) using 1
  rw [sub_mulVec (M.sP p g)]; abel

theorem pow (hg : g ∈ H) (n : ℕ) :
    c (g ^ n) - (∑ i ∈ range n, M.sP p g ^ i) *ᵥ c g ∈ N := by
  induction n with
  | zero => simpa using hc.one
  | succ n ih =>
    rw [pow_succ', sum_range_succ', add_mulVec, pow_zero, one_mulVec]
    convert add_mem (hc g hg _ (pow_mem hg n)) (hc.act' hN hq g ih) using 1
    simp only [pow_succ', ← mul_sum, mulVec_mulVec]; abel

/-- If `g⁻¹ h` is killed by `c`, then `c g ≡ c h`. -/
theorem sub_of (hg : g ∈ H) (hh : h ∈ H) (h0 : c (g⁻¹ * h) ∈ N) : c h - c g ∈ N := by
  have := hN.sP hq g _ (sub_mem h0 (hc.inv_mul hg hh))
  rwa [sub_sub_cancel, mulVec_mulVec, sP_mul_inv, one_mulVec] at this

end Coc
end AffModel

/-! ### Calculus in coordinates -/

theorem comm_mem' {Γ : Type*} [Group Γ] {H : Subgroup Γ} {g h : Γ} (hg : g ∈ H) (hh : h ∈ H) :
    ⁅g, h⁆ ∈ H := mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)

theorem prod_mem' {Γ : Type*} [Group Γ] {H : Subgroup Γ} {n : ℕ} {f : Fin n → Γ}
    (hf : ∀ k, f k ∈ H) : (List.ofFn f).prod ∈ H := list_prod_mem fun x hx => by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx; exact hf k

/-- The sum of the first `n` powers. -/
theorem dp_geom {D : ℕ} {G X : PMat p D} {a k : ℤ} (ha : 2 ≤ a) (hX : Dp a X)
    (hG : G = pexp X) (t : ℕ) (hk : k ≤ t + a - 1) (hk' : k ≤ a + a - 1) :
    Dp k ((∑ i ∈ range (p ^ t), G ^ i) - pw p t • 1) := by
  have e : ∀ i : ℕ, Dp (a + a - 1) (G ^ i - 1 - (i : ℚ_[p]) • X) := fun i => by
    rw [hG, pexp_pow (hX.mono ha), Nat.cast_smul_eq_nsmul]
    exact dp_pexp_rem ha (hX.nsmul i)
  have hs : (2 : ℚ_[p]) * ∑ i ∈ range (p ^ t), (i : ℚ_[p]) = pw p t * (pw p t - 1) := by
    have := sum_range_id_mul_two (p ^ t)
    have h1 : 1 ≤ p ^ t := Nat.one_le_pow _ _ hp.out.pos
    have := congrArg (Nat.cast : ℕ → ℚ_[p]) this
    push_cast [Nat.cast_sub h1] at this
    rw [← this]; ring
  have h2 : ¬ Ds 2 (2 : ℚ_[p]) := by exact_mod_cast Calculus.Ad.not_ds_nat (p := p) two_pos
  have hsum : Ds (t - 1) (∑ i ∈ range (p ^ t), (i : ℚ_[p])) := by
    have : ∑ i ∈ range (p ^ t), (i : ℚ_[p]) = (2 : ℚ_[p])⁻¹ * (pw p t * (pw p t - 1)) := by
      rw [← hs]; field_simp
    rw [this]
    have := (Ds.inv (i := 1) h2).mul ((ds_pow t).mul (((ds_pow (p := p) t).mono (j := 0) (by omega)).sub Ds.one))
    exact this.mono (by omega)
  have e' : (∑ i ∈ range (p ^ t), G ^ i) - pw p t • 1 =
      (∑ i ∈ range (p ^ t), (G ^ i - 1 - (i : ℚ_[p]) • X)) +
        (∑ i ∈ range (p ^ t), (i : ℚ_[p])) • X := by
    rw [sum_smul, ← sum_add_distrib]
    simp only [sub_add_cancel, sum_sub_distrib, sum_const, card_range]
    rw [pw, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rw [e']
  exact (Dp.sum fun i _ => (e i).mono hk').add ((ds_smul_dp hsum hX).mono (by omega))


namespace Loc
variable {G : Alg M} {κ : ℕ} (L : Loc G p κ) {g h : gen Ω} {a b : ℕ}
include L

theorem k16 (hg : M.KH p a g) (ha : κ ≤ a) : M.KH p 16 g := hg.mono L.hq (L.hκ.trans ha)

/-- Coordinates of the logarithm. -/
theorem dvx (hg : M.KH p a g) (ha : κ ≤ a) : Dv (a - κ : ℕ) (M.xP p g) :=
  (L.un _ _ (dp_adx L.hq (L.hκ.trans ha) hg)).mono (by omega)

theorem dvx' {i : ℤ} (hg : M.KH p a g) (ha : κ ≤ a) (hi : i ≤ a - κ) : Dv i (M.xP p g) :=
  (L.un _ _ (dp_adx L.hq (L.hκ.trans ha) hg)).mono (by omega)

theorem kh (hg : M.KH p 16 g) (ha : 16 ≤ a) (h : Dv a (M.xP p g)) : M.KH p a g :=
  KH_of_xP L.hq ha hg h

theorem kh_diff (hg : M.KH p 16 g) (hh : M.KH p 16 h) (hd : Dv a (M.xP p h - M.xP p g)) :
    M.KH p a (g⁻¹ * h) := KH_inv_mul L.hq hg hh hd

theorem dv_diff (hg : M.KH p 16 g) (hh : M.KH p 16 h) (hd : M.KH p a (g⁻¹ * h)) :
    Dv (a - κ) (M.xP p h - M.xP p g) := L.un _ _ ((KH_inv_mul_iff L.hq hg hh).1 hd).1

/-- `σ g - 1 ≡ f (log g)` up to `2a - κ`. -/
theorem rem (hg : M.KH p a g) (ha : κ ≤ a) :
    Dp (2 * a - κ) (M.sP p g - 1 - M.fq p (M.xP p g)) :=
  (rem_fx L.hq (L.hκ.trans ha) hg).mono (by have := L.hκ; omega)

theorem xmul (hg : M.KH p a g) (hh : M.KH p b h) (ha : κ ≤ a) (hb : κ ≤ b) :
    Dv (a + b - 2 * κ) (M.xP p (g * h) - (M.xP p g + M.xP p h)) :=
  (L.un _ _ (xP_mul L.hq (L.hκ.trans ha) (L.hκ.trans hb) hg hh)).mono (by have := L.hκ; omega)

theorem xprod {n : ℕ} (f : Fin n → gen Ω) (hf : ∀ k, M.KH p a (f k)) (ha : κ ≤ a) :
    Dv (2 * a - 2 * κ) (M.xP p (List.ofFn f).prod - ∑ k, M.xP p (f k)) :=
  (L.un _ _ (xP_prod L.hq (L.hκ.trans ha) f hf).2).mono (by have := L.hκ; omega)

theorem xcomm (hg : M.KH p a g) (hh : M.KH p a h) (ha : κ ≤ a) :
    Dv (3 * a - 2 * κ) (M.xP p ⁅g, h⁆ - M.brk p (M.xP p g) (M.xP p h)) :=
  (L.un _ _ (xP_comm L.hq (L.hκ.trans ha) (L.hκ.trans ha) hg hh)).mono
    (by have := L.hκ; rw [min_self]; omega)

theorem xcomm' (hg : M.KH p a g) (hh : M.KH p b h) (ha : κ ≤ a) (hb : κ ≤ b) (hab : a ≤ b) :
    Dv (2 * a + b - 2 * κ) (M.xP p ⁅g, h⁆ - M.brk p (M.xP p g) (M.xP p h)) :=
  (L.un _ _ (xP_comm L.hq (L.hκ.trans ha) (L.hκ.trans hb) hg hh)).mono
    (by have := L.hκ; rw [min_eq_left (by exact_mod_cast hab)]; omega)

end Loc

end

end Shared
