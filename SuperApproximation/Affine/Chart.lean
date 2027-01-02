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

public import SuperApproximation.Affine.Cocycles

/-!
# Charts for cocycles on deep congruence subgroups
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP exists_nat_dv)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

section Ap
variable {p D : ℕ} [Fact p.Prime] {N : AddSubgroup (PVec p D)} {E E' : ℤ} {x y z : PVec p D}

/-- `x ≡ y` modulo `N + p^E W`. -/
def Ap (N : AddSubgroup (PVec p D)) (E : ℤ) (x y : PVec p D) : Prop := x - y ∈ N ⊔ lat E

theorem Ap.refl (x : PVec p D) : Ap N E x x := by rw [Ap, sub_self]; exact zero_mem _
theorem Ap.of (h : x - y ∈ N) : Ap N E x y := mem_sup_l h
theorem Ap.of' (h : Dv E (x - y)) : Ap N E x y := lat_mem_sup h
theorem Ap.symm (h : Ap N E x y) : Ap N E y x := by rw [Ap, ← neg_sub]; exact neg_mem h
theorem Ap.trans (h : Ap N E x y) (h' : Ap N E y z) : Ap N E x z := by
  rw [Ap, ← sub_add_sub_cancel x y z]; exact add_mem h h'
theorem Ap.add {x' y' : PVec p D} (h : Ap N E x y) (h' : Ap N E x' y') :
    Ap N E (x + x') (y + y') := by rw [Ap, add_sub_add_comm]; exact add_mem h h'
theorem Ap.sub {x' y' : PVec p D} (h : Ap N E x y) (h' : Ap N E x' y') :
    Ap N E (x - x') (y - y') := by rw [Ap, sub_sub_sub_comm]; exact sub_mem h h'
theorem Ap.neg (h : Ap N E x y) : Ap N E (-x) (-y) := by
  rw [Ap, neg_sub_neg]; exact h.symm
theorem Ap.mono (h : Ap N E x y) (hE : E' ≤ E) : Ap N E' x y := sup_mono' h hE
theorem Ap.mem (h : Ap N E x y) (hy : y ∈ N ⊔ lat E) : x ∈ N ⊔ lat E := by
  simpa using add_mem h hy
theorem Ap.mem' (h : Ap N E x y) (hx : x ∈ N ⊔ lat E) : y ∈ N ⊔ lat E := h.symm.mem hx
theorem Ap.pw (k : ℕ) (h : Ap N E x y) (hE : E' ≤ k + E) : Ap N E' (pw p k • x) (pw p k • y) := by
  rw [Ap, ← smul_sub]; exact sup_mono' (pw_mem_sup k h) hE
theorem Ap.nsmul (n : ℕ) (h : Ap N E x y) : Ap N E (n • x) (n • y) := by
  rw [Ap, ← smul_sub]; exact nsmul_mem h n
theorem Ap.sum {ι : Type*} {s : Finset ι} {f g : ι → PVec p D} (h : ∀ i ∈ s, Ap N E (f i) (g i)) :
    Ap N E (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Ap, ← sum_sub_distrib]; exact sum_mem h
theorem Ap.congr (h : Ap N E x y) {x' y' : PVec p D} (e : x - y = x' - y') : Ap N E x' y' := by
  rw [Ap, ← e]; exact h

end Ap

variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} [hp : Fact p.Prime] {M : AffModel q₀ d Ω}
  {G : Alg M} {κ : ℕ}

theorem envP_sub1 (g : gen Ω) : M.sP p g - 1 ∈ M.envP p := sub_mem (envP_sP g) envP_one

namespace AffModel.Stab
variable {N : AddSubgroup (PVec p M.n)} (hN : M.Stab p N) {E E' : ℤ} {x y : PVec p M.n}
include hN

theorem ap {A : PMat p M.n} (hA : A ∈ M.envP p) {i : ℤ} (hi : 0 ≤ i) (hA' : Dp i A)
    (h : Ap N E x y) (hE : E' ≤ i + E) : Ap N E' (A *ᵥ x) (A *ᵥ y) := by
  rw [Ap, ← mulVec_sub]; exact hN.mv hA hi hA' h hE

theorem ap0 {A : PMat p M.n} (hA : A ∈ M.envP p) (hA' : Dp 0 A) (h : Ap N E x y) :
    Ap N E (A *ᵥ x) (A *ᵥ y) := hN.ap hA le_rfl hA' h (by omega)

theorem apf {z : PVec p M.𝔤.D} (hz : Dv 0 z) (h : Ap N E x y) :
    Ap N E (M.fq p z *ᵥ x) (M.fq p z *ᵥ y) := hN.ap0 (envP_fq z) (dp_fq hz) h

theorem apg (hq : ¬ p ∣ q₀) (g : gen Ω) (h : Ap N E x y) :
    Ap N E (M.sP p g *ᵥ x) (M.sP p g *ᵥ y) := hN.ap0 (envP_sP g) (dp_sP hq g) h

/-- Replacing an operator. -/
theorem swap {A B : PMat p M.n} (hA : A - B ∈ M.envP p) {i j : ℤ} (hi : 0 ≤ i)
    (hAB : Dp i (A - B)) (hx : x ∈ N ⊔ lat j) (hE : E ≤ i + j) : Ap N E (A *ᵥ x) (B *ᵥ x) := by
  rw [Ap, ← sub_mulVec]; exact hN.mv hA hi hAB hx hE

end AffModel.Stab

/-- A parametrization of the elements of depth at least `l` in `H`, up to depth `m`. -/
structure Chart (L : Loc G p κ) (l m : ℕ) where
  H : Subgroup (gen Ω)
  hl : 4 * κ ≤ l
  hm : l ≤ m
  le : ∀ g ∈ H, M.KH p l g
  ex : PVec p M.𝔤.D → gen Ω
  mem : ∀ x, Dv l x → ex x ∈ H
  near : ∀ x, Dv l x → Dv m (M.xP p (ex x) - x)

/-- A cocycle on the chart with integral values, vanishing at depth `m`. -/
structure CChart {L : Loc G p κ} {l m : ℕ} (C : Chart L l m) (N : AddSubgroup (PVec p M.n))
    (c : gen Ω → PVec p M.n) : Prop where
  st : M.Stab p N
  coc : M.Coc p C.H N c
  bd : ∀ g ∈ C.H, c g ∈ N ⊔ lat 0
  van : ∀ g ∈ C.H, M.KH p m g → c g ∈ N

variable {L : Loc G p κ} {l m : ℕ} {N : AddSubgroup (PVec p M.n)} {c : gen Ω → PVec p M.n}

namespace Chart
variable (C : Chart L l m) {x y : PVec p M.𝔤.D} {a : ℕ} {g h : gen Ω}

theorem k16 (hg : g ∈ C.H) : M.KH p 16 g := L.k16 (C.le g hg) (by have := C.hl; omega)

theorem kh (hx : Dv a x) (ha : l ≤ a) (ha' : a ≤ m) : M.KH p a (C.ex x) := by
  have hx' : Dv l x := hx.mono (by exact_mod_cast ha)
  exact L.kh (C.k16 (C.mem x hx')) (by have := C.hl; have := L.hκ; omega)
    (dv_of_sub ((C.near x hx').mono (by exact_mod_cast ha')) hx)

/-- `g` represents `x`. -/
def Rep (g : gen Ω) (x : PVec p M.𝔤.D) : Prop := g ∈ C.H ∧ Dv m (M.xP p g - x)

theorem rep (hx : Dv l x) : C.Rep (C.ex x) x := ⟨C.mem x hx, C.near x hx⟩

theorem Rep.kh (hg : C.Rep g x) (hx : Dv a x) (ha : l ≤ a) (ha' : a ≤ m) : M.KH p a g :=
  L.kh (C.k16 hg.1) (by have := C.hl; have := L.hκ; omega)
    (dv_of_sub (hg.2.mono (by exact_mod_cast ha')) hx)

theorem Rep.pow (hg : C.Rep g x) (t : ℕ) : C.Rep (g ^ p ^ t) (pw p t • x) :=
  ⟨pow_mem hg.1 _, by
    rw [xP_pow L.hq (C.k16 hg.1), Nat.cast_pow, ← smul_sub]; exact dv_pw' hg.2 (by omega)⟩

theorem Rep.npow (hg : C.Rep g x) (n : ℕ) : C.Rep (g ^ n) ((n : ℚ_[p]) • x) :=
  ⟨pow_mem hg.1 _, by rw [xP_pow L.hq (C.k16 hg.1), ← smul_sub]; exact dv_nat hg.2 n⟩

theorem Rep.self (hg : g ∈ C.H) : C.Rep g (M.xP p g) := ⟨hg, by rw [sub_self]; exact Dv.zero _⟩

end Chart

namespace CChart
variable {C : Chart L l m} (K : CChart C N c) {x y : PVec p M.𝔤.D} {a t : ℕ} {g h : gen Ω}
include K

theorem eq_of {x : PVec p M.𝔤.D} (hg : C.Rep g x) (hh : C.Rep h x) : c g - c h ∈ N :=
  K.coc.sub_of K.st L.hq hh.1 hg.1 (K.van _ (mul_mem (inv_mem hh.1) hg.1)
    (L.kh_diff (C.k16 hh.1) (C.k16 hg.1) (dv_trans hg.2 (dv_symm hh.2))))

/-- Continuity. -/
theorem cont {e : ℕ} (hg : g ∈ C.H) (hh : h ∈ C.H) (hd : Dv e (M.xP p h - M.xP p g))
    (H : ∀ k ∈ C.H, M.KH p e k → c k ∈ N ⊔ lat t) : Ap N t (c h) (c g) := by
  have hk : g⁻¹ * h ∈ C.H := mul_mem (inv_mem hg) hh
  have := (Ap.of (E := t) (K.coc.inv_mul hg hh)).mem' (H _ hk (L.kh_diff (C.k16 hg) (C.k16 hh) hd))
  have := K.st.mv (envP_sP g) le_rfl (dp_sP L.hq g) this (k := t) (by omega)
  rwa [mulVec_mulVec, sP_mul_inv, one_mulVec] at this

/-- The value at a power. -/
theorem pow' (hg : g ∈ C.H) (ha : κ ≤ a) (hga : M.KH p a g) (t : ℕ) {j E : ℤ}
    (hc : c g ∈ N ⊔ lat j) (hE : E ≤ t + a - 1 + j) (hE' : E ≤ a + a - 1 + j) :
    Ap N E (c (g ^ p ^ t)) (pw p t • c g) := by
  have h16 := L.hκ
  have hd := dp_geom (by omega) (dp_fx L.hq (h16.trans ha) hga) (pexp_fx L.hq (C.k16 hg)).symm t
    (k := max 0 (E - j)) (by omega) (by omega)
  have hmem : (∑ i ∈ range (p ^ t), M.sP p g ^ i) - pw p t • (1 : PMat p M.n) ∈ M.envP p :=
    sub_mem (Submodule.sum_mem _ fun i _ => by rw [← map_pow]; exact envP_sP _)
      (Submodule.smul_mem _ _ envP_one)
  have := K.st.swap (E := E) hmem (le_max_left _ _) hd hc (by omega)
  rw [smul_mulVec, one_mulVec] at this
  exact (Ap.of (K.coc.pow K.st L.hq hg _)).trans this

/-- Values at depth `l + t` have depth `t`. -/
theorem depth (t : ℕ) (ht : l + t ≤ m) : ∀ {g x}, C.Rep g x → Dv (l + t : ℕ) x →
    c g ∈ N ⊔ lat t := by
  induction t with
  | zero => exact fun hg _ => K.bd _ hg.1
  | succ t ih =>
    intro g x hg hx
    have hx' : Dv (l + t : ℕ) (unpw 1 x) := dv_unpw (hx.mono (by push_cast; omega))
    have hl : Dv l (unpw 1 x) := hx'.mono (by omega)
    have hr := C.rep hl
    have h1 := K.pow' hr.1 (by have := C.hl; omega) (hr.kh C hx' (by omega) (by omega)) 1
      (E := (t + 1 : ℕ)) (ih (by omega) hr hx') (by have := C.hl; have := L.hκ; push_cast; omega)
      (by have := C.hl; have := L.hκ; push_cast; omega)
    have h2 := hr.pow C 1
    rw [pw_unpw] at h2
    exact ((Ap.of (K.eq_of hg h2)).trans h1).mem
      (sup_mono' (pw_mem_sup 1 (ih (by omega) hr hx')) (by push_cast; omega))

theorem depth' (ht : l + κ + t ≤ m) (hg : g ∈ C.H) (hga : M.KH p (l + κ + t) g) :
    c g ∈ N ⊔ lat t :=
  K.depth t (by omega) (Chart.Rep.self C hg) (L.dvx' hga (by omega) (by push_cast; omega))

end CChart

end

end Shared
