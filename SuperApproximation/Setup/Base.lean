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

public import SuperApproximation.Affine.Kernels
public import SuperApproximation.Adjoint.Group
public import SuperApproximation.Algebraic.LieQ

/-!
# Tools for the congruence link

Bounds on fixed rational data that hold with a uniform loss at every prime and with no loss
at large primes, base change of linear maps, kernels of reduction, and first order
expansions of rational polynomials near `1`.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open Calculus (Dp br sc dp_sc sc_nat)
open Calculus.Ad
open ProductTheory (ev MVan mdir dd co linP)

namespace ModelSetup

noncomputable section

/-! ### Bounds -/

/-- `P c p` holds at every prime for large `c`, and `P 0 p` holds at every large prime. -/
structure Bnd (P : ℕ → ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop where
  unif : Unif P
  large : ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → P 0 p

namespace Bnd
variable {P Q : ℕ → ∀ (p : ℕ) [Fact p.Prime], Prop}

theorem imp (h : Bnd P) (h' : ∀ c (p : ℕ) [Fact p.Prime], P c p → Q c p) : Bnd Q :=
  ⟨h.unif.imp h', let ⟨a, ha⟩ := h.large; ⟨a, fun p _ hp => h' 0 p (ha p hp)⟩⟩

theorem and (h : Bnd P) (h' : Bnd Q) : Bnd fun c p _ => P c p ∧ Q c p :=
  ⟨h.unif.and h'.unif, let ⟨a, ha⟩ := h.large; let ⟨b, hb⟩ := h'.large
    ⟨a + b, fun p _ hp => ⟨ha p (by omega), hb p (by omega)⟩⟩⟩

theorem all {ι : Type*} [Finite ι] {P : ι → ℕ → ∀ (p : ℕ) [Fact p.Prime], Prop}
    (h : ∀ i, Bnd (P i)) : Bnd fun c p _ => ∀ i, P i c p := by
  refine ⟨Unif.all fun i => (h i).unif, ?_⟩
  choose f hf using fun i => (h i).large
  obtain ⟨a, ha⟩ := (Set.finite_range f).bddAbove
  exact ⟨a, fun p _ hp i => hf i p ((ha ⟨i, rfl⟩).trans_lt hp)⟩

theorem scale (h : Bnd P) (k : ℕ)
    (h' : ∀ c c' (p : ℕ) [Fact p.Prime], k * c ≤ c' → P c p → Q c' p) : Bnd Q :=
  ⟨h.unif.scale k 0 fun c c' p _ hc => h' c c' p (by omega),
    let ⟨a, ha⟩ := h.large; ⟨a, fun p _ hp => h' 0 0 p (by simp) (ha p hp)⟩⟩

theorem of_forall (h : ∀ c (p : ℕ) [Fact p.Prime], P c p) : Bnd P :=
  ⟨⟨0, fun c _ p _ => h c p⟩, 0, fun p _ _ => h 0 p⟩

theorem get (h : Bnd P) (p : ℕ) [Fact p.Prime] : ∃ c, P c p :=
  let ⟨c, hc⟩ := h.unif.get; ⟨c, hc p⟩

end Bnd

theorem bnd_rat (x : ℚ) : Bnd fun c p _ => Ds (-c) (x : ℚ_[p]) := by
  refine ⟨unif_rat x, x.den, fun p hp hlt => ?_⟩
  have hc : x.den.Coprime p :=
    (hp.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt x.den_pos hlt)).symm
  have e : (x : ℚ_[p]) = (x.num : ℚ_[p]) * (x.den : ℚ_[p])⁻¹ := by
    rw [← div_eq_mul_inv]; exact_mod_cast (congrArg (Rat.cast : ℚ → ℚ_[p]) x.num_div_den).symm
  rw [e]; simpa using (Ds.int x.num).mul (ds_inv_coprime hc)

theorem bnd_mat {D : ℕ} (x : QMat D) : Bnd fun c p _ => Dp (-c) (tp p x) :=
  (Bnd.all fun a => Bnd.all fun b => bnd_rat (x a b)).imp fun _ _ _ h a b => h a b

theorem bnd_vec {D : ℕ} (x : QVec D) : Bnd fun c p _ => Dv (-c) (vp p x) :=
  (Bnd.all fun a => bnd_rat (x a)).imp fun _ _ _ h a => h a

/-! ### Base change -/

section BC
variable {p D E : ℕ} [Fact p.Prime]

/-- Base change of a map from vectors to matrices. -/
def vmQ (f : QVec D →ₗ[ℚ] QMat E) : PVec p D →ₗ[ℚ_[p]] PMat p E := extV fun y => tp p (f y)

/-- Base change of a map from matrices to vectors. -/
def mvQ (f : QMat E →ₗ[ℚ] QVec D) : PMat p E →ₗ[ℚ_[p]] PVec p D := extM fun y => vp p (f y)

/-- Base change of a map between matrices. -/
def mmQ (f : QMat D →ₗ[ℚ] QMat E) : PMat p D →ₗ[ℚ_[p]] PMat p E := extM fun y => tp p (f y)

@[simp] theorem vmQ_vp (f : QVec D →ₗ[ℚ] QMat E) (x : QVec D) : vmQ f (vp p x) = tp p (f x) :=
  extV_vp (tp p).toAddMonoidHom tp_smul f x
@[simp] theorem mvQ_tp (f : QMat E →ₗ[ℚ] QVec D) (x : QMat E) : mvQ f (tp p x) = vp p (f x) :=
  extM_tp (vpH p D) vp_smul f x
@[simp] theorem mmQ_tp (f : QMat D →ₗ[ℚ] QMat E) (x : QMat D) : mmQ f (tp p x) = tp p (f x) :=
  extM_tp (tp p).toAddMonoidHom tp_smul f x

end BC

theorem bnd_vmQ {D E : ℕ} (f : QVec D →ₗ[ℚ] QMat E) :
    Bnd fun c p _ => ∀ i x, Dv i x → Dp (i - c) (vmQ (p := p) f x) :=
  (Bnd.all fun a => bnd_mat (f (Pi.single a 1))).imp fun c p _ h i x hx =>
    show Dp _ (∑ a, x a • tp p (f (Pi.single a 1))) from Dp.sum fun a _ => ds_smul_dp (hx a) (h a)

theorem bnd_mvQ {D E : ℕ} (f : QMat E →ₗ[ℚ] QVec D) :
    Bnd fun c p _ => ∀ i x, Dp i x → Dv (i - c) (mvQ (p := p) f x) :=
  (Bnd.all fun a => Bnd.all fun b => bnd_vec (f (single a b 1))).imp fun c p _ h i x hx =>
    show Dv _ (∑ a, ∑ b, x a b • vp p (f (single a b 1))) from
      Dv.sum fun a _ => Dv.sum fun b _ => Dv.smul (r := x a b) (hx a b) (h a b)

theorem bnd_mmQ {D E : ℕ} (f : QMat D →ₗ[ℚ] QMat E) :
    Bnd fun c p _ => ∀ i x, Dp i x → Dp (i - c) (mmQ (p := p) f x) :=
  (Bnd.all fun a => Bnd.all fun b => bnd_mat (f (single a b 1))).imp fun c p _ h i x hx =>
    show Dp _ (∑ a, ∑ b, x a b • tp p (f (single a b 1))) from
      Dp.sum fun a _ => Dp.sum fun b _ => ds_smul_dp (hx a b) (h a b)

/-! ### Kernels of reduction -/

section Ker
variable {q₀ D q : ℕ} {G : Type} [Group G] (ρ : G →* GL (Fin D) ℚ) (h : ∀ g, InGL q₀ (ρ g))

open Classical in
/-- The kernels of reduction of a representation over `ℤ[1/q₀]`. -/
def kfam (q : ℕ) : Subgroup G :=
  if hq : q.Coprime q₀ then (redOf (sRep ρ h) hq).toHomUnits.ker else ⊤

theorem redFam_kfam : RedFam (sRep ρ h) (kfam ρ h) := fun q hq g => by
  rw [kfam, dite_eq_left hq.2, dv_sub_one_iff _ hq, MonoidHom.mem_ker, Units.ext_iff]; rfl

theorem mem_kfam (hq : q ∈ moduli q₀) (g : G) : g ∈ kfam ρ h q ↔ red q (ρ g) = 1 := by
  rw [redFam_kfam ρ h q hq, dv_sub_one_iff _ hq]; rfl

theorem fam_kfam : KFam (moduli q₀) (kfam ρ h) (D ^ 2) := (redFam_kfam ρ h).fam

variable {p : ℕ} [hp : Fact p.Prime]

/-- A rational representation over `ℚ_p`. -/
def pRep (p : ℕ) [Fact p.Prime] : G →* PMat p D := (tp p).toMonoidHom.comp ((Units.coeHom _).comp ρ)

theorem pRep_apply (g : G) : pRep ρ p g = tp p (glMat (ρ g)) := rfl

theorem mem_kfam_pow (hq : ¬ p ∣ q₀) (n : ℕ) (g : G) :
    g ∈ kfam ρ h (p ^ n) ↔ Dp n (pRep ρ p g - 1) := by
  rw [redFam_kfam ρ h _ (pow_mem_moduli hp.out hq n), dp_sqm_iff hq, map_sub, map_one, map_sub,
    map_one]
  rfl

include h in
theorem dp_pRep (hq : ¬ p ∣ q₀) (g : G) : Dp 0 (pRep ρ p g) := fun a b => ds_sint hq (h g a b).1

include h in
/-- Some positive power of `g` is deep. -/
theorem exists_pow_dp (hq : ¬ p ∣ q₀) (n : ℕ) (g : G) :
    ∃ m : ℕ, 0 < m ∧ Dp n (pRep ρ p (g ^ m) - 1) := by
  have := (fam_kfam ρ h).fin _ (pow_mem_moduli hp.out hq n)
  obtain ⟨m, hm, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := kfam ρ h (p ^ n))) g
  exact ⟨m, hm, (mem_kfam_pow ρ h hq n _).1 hmem⟩

end Ker

/-! ### Logarithms -/

section Log
variable {p d : ℕ} [hp : Fact p.Prime]

theorem plog_pow {g : PMat p d} (hg : Dp 2 (g - 1)) (n : ℕ) : plog (g ^ n) = n • plog g := by
  have h1 := Calculus.dp_plog le_rfl hg
  conv_lhs => rw [← Calculus.pexp_plog hg, Calculus.pexp_pow h1]
  exact Calculus.plog_pexp (h1.nsmul n)

theorem pexp_pow_sc {x : PMat p d} (hx : Dp 2 x) (k : ℕ) : pexp x ^ p ^ k = pexp (sc k x) := by
  rw [Calculus.pexp_pow hx, sc_nat]

theorem dp_sc_nat {i : ℤ} {x : PMat p d} (k : ℕ) (h : Dp i x) : Dp (k + i) (sc k x) := dp_sc.2 h

theorem sc_map {e : ℕ} (f : PMat p d →ₗ[ℚ_[p]] PMat p e) (i : ℤ) (x : PMat p d) :
    f (sc i x) = sc i (f x) := map_smul f _ x

/-- A matrix whose multiples by `p^k` have depth `2k - c` vanishes. -/
theorem eq_zero_of_sc {x : PMat p d} (c : ℤ) (h : ∀ k : ℕ, Dp (k + k - c) (sc k x)) : x = 0 :=
  Dp.eq_zero fun n => dp_sc.1 ((h (n + c.toNat)).mono (by omega))

end Log

/-! ### Polynomials over `ℚ_p` -/

section Poly
variable {p d : ℕ} [hp : Fact p.Prime]

/-- Evaluation of a rational polynomial at a `p`-adic matrix. -/
def evP (z : PMat p d) : QPoly d →+* ℚ_[p] := eval₂Hom (Rat.castHom ℚ_[p]) (co z)

theorem evP_tp (x : QMat d) (f : QPoly d) : evP (tp p x) f = (ev x f : ℚ_[p]) :=
  (eval₂_comp (Rat.castHom ℚ_[p]) (co x) f).symm

theorem evP_one (f : QPoly d) : evP (1 : PMat p d) f = (ev (1 : QMat d) f : ℚ_[p]) := by
  rw [← evP_tp, map_one]

theorem evP_C (z : PMat p d) (a : ℚ) : evP z (C a) = a := eval₂Hom_C _ _ _
theorem evP_X (z : PMat p d) (ij : Fin d × Fin d) : evP z (X ij) = z ij.1 ij.2 := eval₂Hom_X' _ _ _

/-- The derivative at `1` in the direction `u`. -/
def dP (u : PMat p d) (f : QPoly d) : ℚ_[p] := dd (evP 1) (co u) f

theorem dP_eq (u : PMat p d) (f : QPoly d) :
    dP u f = ∑ ij : Fin d × Fin d, u ij.1 ij.2 * (ev (1 : QMat d) (pderiv ij f) : ℚ_[p]) := by
  simp only [dP, dd, evP_one]; rfl

theorem dP_tp (x : QMat d) (f : QPoly d) : dP (tp p x) f = ((mdir 1 x f : ℚ) : ℚ_[p]) := by
  rw [dP_eq, mdir_eq]; push_cast; rfl

/-- `dP · f` as a linear form. -/
def dL (f : QPoly d) : PMat p d →ₗ[ℚ_[p]] ℚ_[p] where
  toFun u := dP u f
  map_add' u v := by simp [dP_eq, add_mul, sum_add_distrib]
  map_smul' r u := by simp [dP_eq, mul_sum, mul_assoc]

theorem dL_apply (f : QPoly d) (u : PMat p d) : dL f u = dP u f := rfl

end Poly

/-- The derivative at `1` of a rational polynomial as a linear form. -/
def dQ {d : ℕ} (f : QPoly d) : QMat d →ₗ[ℚ] ℚ where
  toFun u := mdir 1 u f
  map_add' u v := ProductTheory.mdir_add 1 u v f
  map_smul' r u := ProductTheory.mdir_smul 1 u r f

/-- `f ↦ dQ f`. -/
def dQh (d : ℕ) : QPoly d →ₗ[ℚ] Module.Dual ℚ (QMat d) where
  toFun := dQ
  map_add' f g := LinearMap.ext fun u => ProductTheory.dd_add _ _ f g
  map_smul' r f := LinearMap.ext fun u => by
    change mdir 1 u (r • f) = r * mdir 1 u f
    rw [smul_eq_C_mul, mdir_C_mul]

/-- The polynomials vanishing on `Γ`, as a subspace. -/
def vanQ {d : ℕ} (Γ : Subgroup (GL (Fin d) ℚ)) : Submodule ℚ (QPoly d) where
  carrier := {f | MVan (mq Γ) f}
  add_mem' hf hg x hx := by rw [map_add, hf x hx, hg x hx, add_zero]
  zero_mem' x _ := map_zero _
  smul_mem' r f hf x hx := by
    change ev x (r • f) = 0
    rw [smul_eq_C_mul, map_mul, hf x hx, mul_zero]

/-- Every linear form vanishing on `lieQ Γ` is the derivative of an equation of `Γ`. -/
theorem exists_dQ {d : ℕ} {Γ : Subgroup (GL (Fin d) ℚ)} (l : QMat d →ₗ[ℚ] ℚ)
    (hl : ∀ x ∈ lieQ Γ, l x = 0) : ∃ f : QPoly d, MVan (mq Γ) f ∧ ∀ u, mdir 1 u f = l u := by
  let W : Submodule ℚ (Module.Dual ℚ (QMat d)) := (vanQ Γ).map (dQh d)
  have hW : W.dualCoannihilator ≤ lieQ Γ := fun u hu f hf =>
    (Submodule.mem_dualCoannihilator u).1 hu (dQ f) ⟨f, hf, rfl⟩
  have : l ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
    exact (Submodule.mem_dualAnnihilator l).2 fun u hu => hl u (hW hu)
  obtain ⟨f, hf, e⟩ := this
  exact ⟨f, hf, fun u => LinearMap.congr_fun e u⟩

/-- First order expansion of a rational polynomial near `1`. -/
theorem bnd_taylor {d : ℕ} (f : QPoly d) : Bnd fun c p _ => Ds (-c) (evP (1 : PMat p d) f) ∧
    ∀ (a : ℤ) (u : PMat p d), 0 ≤ a → Dp a u →
      Ds (a - c) (dP u f) ∧ Ds (a + a - c) (evP (1 + u) f - evP 1 f - dP u f) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine (bnd_rat r).imp fun c p _ h => ⟨by rwa [evP_C], fun a u _ _ => ?_⟩
    simp only [dP, ProductTheory.dd_C, evP_C, sub_self]
    exact ⟨Ds.zero _, Ds.zero _⟩
  | add f g hf hg =>
    refine (hf.and hg).imp fun c p _ ⟨⟨f0, hf⟩, g0, hg⟩ => ⟨?_, fun a u ha hu => ?_⟩
    · rw [map_add]; exact f0.add g0
    obtain ⟨f1, f2⟩ := hf a u ha hu
    obtain ⟨g1, g2⟩ := hg a u ha hu
    simp only [dP, ProductTheory.dd_add, map_add] at f1 f2 g1 g2 ⊢
    refine ⟨f1.add g1, ?_⟩
    convert f2.add g2 using 1; ring
  | mul_X f ij hf =>
    refine ((hf.and (bnd_rat ((1 : QMat d) ij.1 ij.2))).scale 2 fun c c' p _ hc ⟨⟨f0, hf⟩, x0⟩ =>
      ?_)
    have x0' : evP (1 : PMat p d) (X ij) = ((1 : QMat d) ij.1 ij.2 : ℚ_[p]) := by
      rw [evP_one]; exact congrArg _ (ProductTheory.ev_X _ _ _)
    have x1 : ∀ u : PMat p d, evP (1 + u) (X ij) = evP 1 (X ij) + u ij.1 ij.2 := fun u => by
      rw [evP_X, evP_X]; rfl
    refine ⟨?_, fun a u ha hu => ?_⟩
    · rw [map_mul, x0']; exact (f0.mul x0).mono (by omega)
    obtain ⟨f1, f2⟩ := hf a u ha hu
    have u1 : Ds a (u ij.1 ij.2) := hu _ _
    simp only [dP, ProductTheory.dd_mul, ProductTheory.dd_X, map_mul, x1] at f1 f2 ⊢
    change Ds _ (_ * _ + _ * u ij.1 ij.2) ∧ Ds _ (_ * _ - _ * _ - (_ * _ + _ * u ij.1 ij.2))
    rw [x0']
    refine ⟨((x0.mul f1).mono (by omega)).add ((f0.mul u1).mono (by omega)), ?_⟩
    have := ((x0.mul f2).mono (j := a + a - c') (by omega)).add
      ((u1.mul ((f2.mono (j := a - c) (by omega)).add f1)).mono (by omega))
    convert this using 1; ring

/-- A rational polynomial is bounded on integral matrices. -/
theorem bnd_evP {d : ℕ} (f : QPoly d) :
    Bnd fun c p _ => ∀ z : PMat p d, Dp 0 z → Ds (-c) (evP z f) := by
  induction f using MvPolynomial.induction_on with
  | C r => exact (bnd_rat r).imp fun c p _ h z _ => by rwa [evP_C]
  | add f g hf hg => refine (hf.and hg).imp fun c p _ h z hz => by rw [map_add]; exact (h.1 z hz).add (h.2 z hz)
  | mul_X f ij hf => refine hf.imp fun c p _ h z hz => by rw [map_mul, evP_X]; simpa using (h z hz).mul (show Ds 0 _ from hz ij.1 ij.2)

end

end ModelSetup
