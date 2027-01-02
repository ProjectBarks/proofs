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

public import SuperApproximation.Return.Coord

/-!
# The local core of the return trip

Let `L` be the logarithm of `g ^ p ^ E` and `A` the logarithm of its adjoint image. Removing
a lift of `A` from `L` leaves an element of the radical, whose coordinates divided by
`p ^ E` are approximated by a vector `z` of natural numbers.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret.Loc

open Finset
open Shared (QMat QVec PMat pexp plog dv_symm dv_trans dv_of_sub dv_pw dv_pw' dp_pw'
  exists_nat_pw)
open Calculus (Dp)
open Calculus.Ad (PVec tp vp Ds Dv)
open ModelSetup (vmQ mvQ mmQ vmQ_vp mvQ_tp mmQ_tp bnd_vmQ bnd_mvQ bnd_mmQ)
open ModelSetup.PO (sp sp_eq)

noncomputable section

/-- A vector of natural numbers over `ℚ_p`. -/
def zp {p N : ℕ} [Fact p.Prime] (z : Fin N → ℕ) : PVec p N := fun i => z i

theorem vp_zq {p N : ℕ} [Fact p.Prime] (z : Fin N → ℕ) : vp p (zq z) = zp z := by
  ext i; simp [zq, zp]

theorem dv_zp {p N : ℕ} [Fact p.Prime] (z : Fin N → ℕ) : Dv 0 (zp (p := p) z) :=
  fun i => Ds.nat _

/-- Congruence of vectors of natural numbers. -/
def Cong {N : ℕ} (m : ℕ) (z z' : Fin N → ℕ) : Prop := ∀ i, z i ≡ z' i [MOD m]

theorem Cong.refl {N : ℕ} (m : ℕ) (z : Fin N → ℕ) : Cong m z z := fun _ => Nat.ModEq.refl _

theorem dv_cong {p N k : ℕ} [Fact p.Prime] {z z' : Fin N → ℕ} (h : Cong (p ^ k) z z') :
    Dv k (zp (p := p) z - zp z') := fun i => by
  have := (Ds.int_iff (p := p) k ((z i : ℤ) - z' i)).2 (by exact_mod_cast (h i).symm.dvd)
  simpa [zp] using this

/-- The linear maps used in the core. -/
structure Maps (d D n N : ℕ) (W : Submodule ℚ (QMat d)) where
  /-- The adjoint image. -/
  ad : QMat d →ₗ[ℚ] QMat D
  /-- A lift of the adjoint image. -/
  lev : QMat D →ₗ[ℚ] QMat d
  /-- The coordinates of the radical part. -/
  co : QMat d →ₗ[ℚ] QVec N
  emb : QVec N →ₗ[ℚ] QMat d
  phi : QMat d →ₗ[ℚ] QVec n
  phiL : QMat D →ₗ[ℚ] QVec n
  phiE : QVec N →ₗ[ℚ] QVec n
  rec' : ∀ x ∈ W, emb (co x) = x - lev (ad x)
  phiL_eq : ∀ x, phiL x = phi (lev x)
  phiE_eq : ∀ z, phiE z = phi (emb z)

variable {d D n N p : ℕ} {W : Submodule ℚ (QMat d)} (F : Maps d D n N W)

/-- Base change of a map between vectors. -/
def vvQ [Fact p.Prime] (f : QVec N →ₗ[ℚ] QVec n) : PVec p N →ₗ[ℚ_[p]] PVec p n :=
  Calculus.Ad.extV fun y => vp p (f y)

@[simp] theorem vvQ_vp [Fact p.Prime] (f : QVec N →ₗ[ℚ] QVec n) (x : QVec N) :
    vvQ f (vp p x) = vp p (f x) :=
  Calculus.Ad.extV_vp (Calculus.Ad.vpH p n) Calculus.Ad.vp_smul f x

theorem bnd_vvQ (f : QVec N →ₗ[ℚ] QVec n) :
    ModelSetup.Bnd fun c p _ => ∀ i x, Dv i x → Dv (i - c) (vvQ (p := p) f x) :=
  (ModelSetup.Bnd.all fun a => ModelSetup.bnd_vec (f (Pi.single a 1))).imp fun c p _ h i x hx =>
    show Dv _ (∑ a, x a • vp p (f (Pi.single a 1))) from Dv.sum fun a _ => Dv.smul (hx a) (h a)

namespace Maps

/-- Every map loses at most `c` digits. -/
structure Loss (c : ℕ) (p : ℕ) [Fact p.Prime] : Prop where
  lev : ∀ i x, Dp i x → Dp (i - c) (mmQ (p := p) F.lev x)
  co : ∀ i x, Dp i x → Dv (i - c) (mvQ (p := p) F.co x)
  emb : ∀ i x, Dv i x → Dp (i - c) (vmQ (p := p) F.emb x)
  phiL : ∀ i x, Dp i x → Dv (i - c) (mvQ (p := p) F.phiL x)
  phiE : ∀ i x, Dv i x → Dv (i - c) (vvQ (p := p) F.phiE x)

theorem bnd : ModelSetup.Bnd (F.Loss) :=
  ((bnd_mmQ F.lev).and ((bnd_mvQ F.co).and ((bnd_vmQ F.emb).and ((bnd_mvQ F.phiL).and
    (bnd_vvQ F.phiE))))).imp fun _ _ _ ⟨a, b, c, e, f⟩ => ⟨a, b, c, e, f⟩

variable [Fact p.Prime]

theorem recP {x : PMat p d} (hx : x ∈ sp p W) :
    vmQ F.emb (mvQ F.co x) = x - mmQ F.lev (mmQ F.ad x) :=
  sp_eq (vmQ F.emb ∘ₗ mvQ F.co)
    (LinearMap.id - mmQ F.lev ∘ₗ mmQ F.ad) (fun y hy => by simpa using congrArg (tp p) (F.rec' y hy)) hx

theorem phiLP (x : PMat p D) : mvQ F.phiL x = mvQ F.phi (mmQ F.lev x) :=
  Calculus.Ad.mat_ind (mvQ F.phiL) (mvQ F.phi ∘ₗ mmQ F.lev) (fun y => by simp [F.phiL_eq]) x

theorem phiEP (z : PVec p N) : vvQ F.phiE z = mvQ F.phi (vmQ F.emb z) :=
  Calculus.Ad.vec_ind (vvQ F.phiE) (mvQ F.phi ∘ₗ vmQ F.emb) (fun y => by simp [F.phiE_eq]) z

variable {F}

/-- The core estimate. -/
theorem core {c E s k m : ℕ} (hF : F.Loss c p) (hs : c ≤ s) (hk : c ≤ k)
    (h16 : 2 * c + 2 ≤ E + s) (h2 : 2 ≤ E + m)
    {L : PMat p d} {v w : PVec p n}
    (hW : L ∈ sp p W) (hL : Dp (E + s : ℕ) L) (hA : Dp (E + m + k : ℕ) (mmQ F.ad L))
    (hw : Dv (E + m : ℕ) (mvQ F.phi L - w)) (hv : Dv (E + m : ℕ) (w - (p : ℚ_[p]) ^ E • v)) :
    ∃ z : Fin N → ℕ, ∀ z', Cong (p ^ (m + k)) z z' →
      Dp 2 ((p ^ E) • tp p (F.emb (zq z'))) ∧
      Dp (E + m : ℕ) (pexp L - pexp ((p ^ E) • tp p (F.emb (zq z')))) ∧
      Dv m (vp p (F.phi (F.emb (zq z'))) - v) := by
  set A := mmQ F.ad L
  set u := mvQ F.co L
  have hrec : vmQ F.emb u = L - mmQ F.lev A := F.recP hW
  have hu : Dv (E + s - c : ℕ) u := (hF.co _ _ hL).mono (by omega)
  have hy : Dp 2 (vmQ F.emb u) := (hF.emb _ _ hu).mono (by omega)
  obtain ⟨z, hz⟩ := exists_nat_pw (k := E) (hu.mono (by omega)) (E + m + k)
  refine ⟨z, fun z' hz' => ?_⟩
  set u' : PVec p N := (p : ℚ_[p]) ^ E • zp z'
  have hd : Dv (E + m + k : ℕ) (u - u') :=
    dv_trans hz (by rw [← smul_sub]; exact dv_pw' (dv_cong hz') (by omega))
  have e1 : (p ^ E) • tp p (F.emb (zq z')) = vmQ F.emb u' := by
    rw [map_smul, ← vp_zq, vmQ_vp, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have e2 : (p : ℚ_[p]) ^ E • vp p (F.phi (F.emb (zq z'))) = vvQ F.phiE u' := by
    rw [map_smul, ← vp_zq, vvQ_vp, F.phiE_eq]
  have h3 : Dp (E + m : ℕ) (vmQ F.emb u - vmQ F.emb u') := by
    rw [← map_sub]; exact (hF.emb _ _ hd).mono (by omega)
  have hy' : Dp 2 (vmQ F.emb u') := (h3.symm.mono (by omega)).of_sub hy
  rw [e1]
  refine ⟨hy', ?_, ?_⟩
  · have h4 : Dp (E + m : ℕ) (mmQ F.lev A) := (hF.lev _ _ hA).mono (by omega)
    refine Calculus.dp_pexp_sub (hL.mono (by omega)) hy' ?_
    rw [hrec] at h3
    convert h4.add h3 using 1; abel
  · refine (Calculus.Ad.dv_pow_iff E).1 ?_
    rw [smul_sub, e2]
    have h3 : Dv (E + m : ℕ) (vvQ F.phiE u' - vvQ F.phiE u) := by
      rw [← map_sub]; exact (hF.phiE _ _ (dv_symm hd)).mono (by omega)
    have h4 : Dv (E + m : ℕ) (mvQ F.phiL A) := (hF.phiL _ _ hA).mono (by omega)
    rw [F.phiLP] at h4
    rw [F.phiEP u, hrec, map_sub] at h3
    have h5 : Dv (E + m : ℕ) (vvQ F.phiE u' - mvQ F.phi L) := by
      convert h3.sub h4 using 1; abel
    exact (dv_trans (dv_trans h5 hw) hv).mono (by omega)

end Maps

end

end ProductTheory.Ret.Loc
