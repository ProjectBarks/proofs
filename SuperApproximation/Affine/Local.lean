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
public import SuperApproximation.Affine.Algebra

/-!
# The affine model over `ℚ_p`
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp deep_iff dp_pexp dp_plog dp_pexp_rem dp_plog_rem pexp_plog plog_pexp pexp_pow
  plog_comm dp_comm dp_comm_sub_one dp_pexp_sub dp_plog_sub p_ne dp_mul_sub_one)
open Calculus.Ad (PVec tp vp vp_smul tp_smul tp_mulVec vp_single vp_sum vp_add vp_sub vp_neg
  vp_zero vec_eq_sum extV extV_apply extV_vp bcMV bcMV_tp vec_ind spanP tp_mem_spanP spanP_le
  Ds Dv ds_smul_dp Unif unif_mat unif_vec unif_rat unif_MV unif_MM evAt tp_ofFn_prod adq unq
  unq_adq adq_vp adq_br dp_adq ds_sint ds_pow dvdS_iff_ds dp_sqm_iff exists_nat_dv dv_pow_iff
  dp_pow_smul gP lgP DpG mem_ker_iff dp_tp_int dv_vp_int exists_comb exists_decomp)
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Scalars and lattices -/

section Scal
variable {p D : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- `p ^ k`. -/
abbrev pw (k : ℕ) : ℚ_[p] := (p : ℚ_[p]) ^ k

theorem pw_add (a b : ℕ) : pw p (a + b) = pw p a * pw p b := pow_add ..
theorem pw_ne (k : ℕ) : pw p k ≠ 0 := pow_ne_zero _ p_ne

theorem dv_pw {k : ℕ} {i : ℤ} {x : PVec p D} (h : Dv i x) : Dv (k + i) (pw p k • x) :=
  (dv_pow_iff k).2 h
theorem dv_pw' {k : ℕ} {i j : ℤ} {x : PVec p D} (h : Dv i x) (hj : j ≤ k + i) :
    Dv j (pw p k • x) := (dv_pw h).mono hj
theorem dp_pw' {k : ℕ} {i j : ℤ} {x : PMat p D} (h : Dp i x) (hj : j ≤ k + i) :
    Dp j (pw p k • x) := (dp_pow_smul k h).mono hj
theorem dv_mv {i j k : ℤ} {A : PMat p D} {x : PVec p D} (hA : Dp i A) (h : Dv j x)
    (hk : k ≤ i + j) : Dv k (A *ᵥ x) := (Dv.mulVec' hA h).mono hk
theorem dv_neg {i : ℤ} {x : PVec p D} (h : Dv i x) : Dv i (-x) := fun a => (h a).neg
theorem dv_symm {i : ℤ} {x y : PVec p D} (h : Dv i (x - y)) : Dv i (y - x) := by
  simpa using dv_neg h
theorem dv_trans {i : ℤ} {x y z : PVec p D} (h : Dv i (x - y)) (h' : Dv i (y - z)) :
    Dv i (x - z) := by simpa using h.add h'
theorem dv_of_sub {i : ℤ} {x y : PVec p D} (h : Dv i (x - y)) (h' : Dv i y) : Dv i x := by
  simpa using h.add h'
theorem dv_nsmul {i : ℤ} {x : PVec p D} (h : Dv i x) (n : ℕ) : Dv i (n • x) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p]]; simpa using Dv.smul (Ds.nat n) h
theorem dv_nat {i : ℤ} {x : PVec p D} (h : Dv i x) (n : ℕ) : Dv i ((n : ℚ_[p]) • x) := by
  simpa using Dv.smul (Ds.nat n) h
theorem dv_single (i : Fin D) : Dv 0 (Pi.single i 1 : PVec p D) :=
  vp_single (p := p) i ▸ dv_vp_int (intV_eb i)

/-- `x / p ^ k`. -/
def unpw (k : ℕ) (x : PVec p D) : PVec p D := (pw p k)⁻¹ • x
theorem pw_unpw (k : ℕ) (x : PVec p D) : pw p k • unpw k x = x := by
  rw [unpw, smul_smul, mul_inv_cancel₀ (pw_ne k), one_smul]
theorem dv_unpw {k : ℕ} {i : ℤ} {x : PVec p D} (h : Dv (k + i) x) : Dv i (unpw k x) :=
  (dv_pow_iff k).1 (by rw [pw_unpw]; exact h)

/-- The lattice `p ^ i ℤ_p^D`. -/
def lat (i : ℤ) : AddSubgroup (PVec p D) where
  carrier := {x | Dv i x}
  add_mem' := Dv.add
  zero_mem' := Dv.zero i
  neg_mem' := dv_neg

theorem mem_lat {i : ℤ} {x : PVec p D} : x ∈ lat i ↔ Dv i x := Iff.rfl
theorem lat_anti {i j : ℤ} (h : i ≤ j) : (lat j : AddSubgroup (PVec p D)) ≤ lat i :=
  fun _ hx => Dv.mono hx h

/-- An additive subgroup containing some lattice is stable under `ℤ_p`. -/
theorem smul_mem_of_lat {N : AddSubgroup (PVec p D)} {T : ℤ} (hT : lat T ≤ N) {r : ℚ_[p]}
    (hr : Ds 0 r) {x : PVec p D} (hx : x ∈ N) : r • x ∈ N := by
  obtain ⟨c, hc⟩ := (Calculus.Ad.evB_dv x).get
  obtain ⟨n, hn⟩ := Calculus.Ad.exists_nat_ds hr (T + c).toNat
  have h1 : (r - n) • x ∈ N := hT ((Dv.smul hn hc).mono (by omega))
  have h2 : (n : ℚ_[p]) • x ∈ N := by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx n
  simpa [sub_smul] using add_mem h1 h2

theorem pw_mem {N : AddSubgroup (PVec p D)} (k : ℕ) {x : PVec p D} (hx : x ∈ N) :
    pw p k • x ∈ N := by
  rw [pw, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx _

theorem pw_mem_mono {N : AddSubgroup (PVec p D)} {k k' : ℕ} (hk : k ≤ k') {x : PVec p D}
    (hx : pw p k • x ∈ N) : pw p k' • x ∈ N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pw_add, mul_smul]; exact pw_mem j hx

/-- `{x | p ^ k x ∈ N}`. -/
def divN (k : ℕ) (N : AddSubgroup (PVec p D)) : AddSubgroup (PVec p D) :=
  N.comap (DistribSMul.toAddMonoidHom (PVec p D) (pw p k))

theorem mem_divN {k : ℕ} {N : AddSubgroup (PVec p D)} {x : PVec p D} :
    x ∈ divN k N ↔ pw p k • x ∈ N := Iff.rfl

theorem mem_sup_lat {N : AddSubgroup (PVec p D)} {i : ℤ} {x : PVec p D} :
    x ∈ N ⊔ lat i ↔ ∃ y ∈ N, Dv i (x - y) := by
  rw [AddSubgroup.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨y, hy, by rw [← e, add_sub_cancel_left]; exact hz⟩,
    fun ⟨y, hy, h⟩ => ⟨y, hy, x - y, h, by abel⟩⟩

theorem mv_mem_sup {N : AddSubgroup (PVec p D)} {i j : ℤ} {A : PMat p D} {x : PVec p D}
    (hA : Dp i A) (hN : ∀ y ∈ N, A *ᵥ y ∈ N) (hx : x ∈ N ⊔ lat j) : A *ᵥ x ∈ N ⊔ lat (i + j) := by
  obtain ⟨y, hy, h⟩ := mem_sup_lat.1 hx
  exact mem_sup_lat.2 ⟨_, hN y hy, by rw [← mulVec_sub]; exact Dv.mulVec' hA h⟩

theorem pw_mem_sup {N : AddSubgroup (PVec p D)} {j : ℤ} (k : ℕ) {x : PVec p D}
    (hx : x ∈ N ⊔ lat j) : pw p k • x ∈ N ⊔ lat (k + j) := by
  obtain ⟨y, hy, h⟩ := mem_sup_lat.1 hx
  exact mem_sup_lat.2 ⟨_, pw_mem k hy, by rw [← smul_sub]; exact dv_pw h⟩

theorem sup_mono' {N : AddSubgroup (PVec p D)} {i j : ℤ} {x : PVec p D} (hx : x ∈ N ⊔ lat i)
    (h : j ≤ i) : x ∈ N ⊔ lat j := (sup_le_sup_left (lat_anti h) N : _ ≤ _) hx

theorem lat_mem_sup {N : AddSubgroup (PVec p D)} {i : ℤ} {x : PVec p D} (h : Dv i x) :
    x ∈ N ⊔ lat i := AddSubgroup.mem_sup_right h

theorem mem_sup_l {N : AddSubgroup (PVec p D)} {i : ℤ} {x : PVec p D} (h : x ∈ N) :
    x ∈ N ⊔ lat i := AddSubgroup.mem_sup_left h

/-- Integral approximation of a vector of depth `k`. -/
theorem exists_nat_pw {k : ℕ} {x : PVec p D} (h : Dv k x) (T : ℕ) :
    ∃ n : Fin D → ℕ, Dv T (x - pw p k • fun a => (n a : ℚ_[p])) := by
  obtain ⟨n, hn⟩ := exists_nat_dv (dv_unpw (k := k) (i := 0) (by simpa using h)) T
  refine ⟨n, ?_⟩
  have := dv_pw' (k := k) (j := T) hn (by omega)
  rwa [smul_sub, pw_unpw] at this

end Scal

/-! ### The group over `ℚ_p` -/

namespace AffModel
variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} [hp : Fact p.Prime] (M : AffModel q₀ d Ω)

variable (p) in
/-- `f` over `ℚ_p`. -/
def fq : PVec p M.𝔤.D →ₗ[ℚ_[p]] PMat p M.n := extV fun y => tp p (M.f y)

variable (p) in
/-- `σ g` over `ℚ_p`. -/
def sP : gen Ω →* PMat p M.n := (tp p).toMonoidHom.comp ((Units.coeHom _).comp M.σ)

variable (p) in
/-- `v g` over `ℚ_p`. -/
def vP (g : gen Ω) : PVec p M.n := vp p (M.v g)

variable (p) in
/-- The logarithm of `g` in coordinates. -/
def xP (g : gen Ω) : PVec p M.𝔤.D := unq p M.𝔤 (lgP p M.toModel g)

variable (p) in
/-- The bracket. -/
abbrev brk (x y : PVec p M.𝔤.D) : PVec p M.𝔤.D := adq p M.𝔤 x *ᵥ y

variable (p) in
/-- `g` has depth `a` in the Levi factor. -/
abbrev KH (a : ℕ) (g : gen Ω) : Prop := g ∈ M.kH (p ^ a)

variable (p) in
/-- `g` has depth `a`. -/
abbrev KA (a : ℕ) (g : gen Ω) : Prop := g ∈ M.kA (p ^ a)

variable {M}

theorem fq_eq (x : PVec p M.𝔤.D) : M.fq p x = extP p M.f x := rfl

@[simp] theorem fq_vp (x : QVec M.𝔤.D) : M.fq p (vp p x) = tp p (M.f x) :=
  extV_vp (tp p).toAddMonoidHom tp_smul M.f x

theorem dp_fq {i : ℤ} {x : PVec p M.𝔤.D} (hx : Dv i x) : Dp i (M.fq p x) := by
  change Dp i (∑ a, x a • tp p (M.f (Pi.single a 1)))
  exact Dp.sum fun a _ => (ds_smul_dp (hx a) (dp_tp_int (M.f_int _ (intV_eb a)))).mono (by omega)

theorem dv_brk {i j : ℤ} {x y : PVec p M.𝔤.D} (hx : Dv i x) (hy : Dv j y) :
    Dv (i + j) (M.brk p x y) := Dv.mulVec' (dp_adq hx) hy

theorem fq_brk (x y : PVec p M.𝔤.D) :
    M.fq p (M.brk p x y) = M.fq p x * M.fq p y - M.fq p y * M.fq p x := by
  let B : PMat p M.n →ₗ[ℚ_[p]] PMat p M.n →ₗ[ℚ_[p]] PMat p M.n :=
    LinearMap.mul ℚ_[p] _ - (LinearMap.mul ℚ_[p] _).flip
  have h1 : ∀ x : QVec M.𝔤.D, M.fq p (tp p (M.𝔤.ad x) *ᵥ y) = B (tp p (M.f x)) (M.fq p y) :=
    fun x => vec_ind (M.fq p ∘ₗ (tp p (M.𝔤.ad x)).mulVecLin) (B (tp p (M.f x)) ∘ₗ M.fq p)
      (fun y => by simp [B, tp_mulVec, M.f_lie]) y
  exact vec_ind (M.fq p ∘ₗ evAt y ∘ₗ adq p M.𝔤) (B.flip (M.fq p y) ∘ₗ M.fq p)
    (fun x => by simpa using h1 x) x

theorem sP_apply (g : gen Ω) : M.sP p g = tp p (M.S g) := rfl
theorem dp_sP (hq : ¬ p ∣ q₀) (g : gen Ω) : Dp 0 (M.sP p g) :=
  fun a b => ds_sint hq (M.σ_int g a b).1
theorem sP_mul_inv (g : gen Ω) : M.sP p g * M.sP p g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]
theorem sP_inv_mul (g : gen Ω) : M.sP p g⁻¹ * M.sP p g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem sP_mul_fq (g : gen Ω) (x : PVec p M.𝔤.D) :
    M.sP p g * M.fq p x = M.fq p (gP p M.toModel g *ᵥ x) * M.sP p g :=
  vec_ind (LinearMap.mulLeft ℚ_[p] (M.sP p g) ∘ₗ M.fq p)
    (LinearMap.mulRight ℚ_[p] (M.sP p g) ∘ₗ M.fq p ∘ₗ (gP p M.toModel g).mulVecLin)
    (fun x => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        mulVecLin_apply, Calculus.Ad.gP_apply, tp_mulVec, fq_vp, sP_apply, ← map_mul]
      rw [M.σ_f]) x

theorem dv_vP (hq : ¬ p ∣ q₀) (g : gen Ω) : Dv 0 (M.vP p g) := fun a => ds_sint hq (M.v_int g a)
theorem vP_mul (g h : gen Ω) : M.vP p (g * h) = M.vP p g + M.sP p g *ᵥ M.vP p h := by
  rw [vP, vP, vP, sP_apply, tp_mulVec, M.v_mul', vp_add]
theorem vP_one : M.vP p 1 = 0 := by rw [vP, v_one, vp_zero]
theorem vP_inv (g : gen Ω) : M.vP p g⁻¹ = -(M.sP p g⁻¹ *ᵥ M.vP p g) := by
  rw [vP, vP, sP_apply, tp_mulVec, M.v_inv, vp_neg]

/-! #### Kernels at `p` -/

variable {g h : gen Ω} {a b : ℕ}

theorem modp (hq : ¬ p ∣ q₀) (a : ℕ) : p ^ a ∈ moduli q₀ := pow_mem_moduli hp.out hq a

theorem KH_iff (hq : ¬ p ∣ q₀) :
    M.KH p a g ↔ DpG p M.toModel a g ∧ Dp a (M.sP p g - 1) := by
  rw [KH, kH_eq (modp hq a), Subgroup.mem_inf, mem_ker_iff hq, redFam_rker _ _ (modp hq a),
    dp_sqm_iff hq, map_sub, map_one, map_sub, map_one]; rfl

theorem KA_iff (hq : ¬ p ∣ q₀) : M.KA p a g ↔ M.KH p a g ∧ Dv a (M.vP p g) := by
  rw [KA, M.mem_kA _ (modp hq a)]
  exact and_congr_right fun _ => forall_congr' fun i => dvdS_iff_ds hq (M.v_int g i) a

theorem KH.mono (hq : ¬ p ∣ q₀) (hg : M.KH p a g) (hb : b ≤ a) : M.KH p b g :=
  M.famH.anti _ (modp hq a) _ (pow_dvd_pow p hb) hg
theorem KA.mono (hq : ¬ p ∣ q₀) (hg : M.KA p a g) (hb : b ≤ a) : M.KA p b g :=
  M.famA.anti _ (modp hq a) _ (pow_dvd_pow p hb) hg
theorem KH.conj (hq : ¬ p ∣ q₀) (hg : M.KH p a g) (h : gen Ω) : M.KH p a (h * g * h⁻¹) :=
  (M.famH.normal _ (modp hq a)).conj_mem g hg h
theorem KH.G (hq : ¬ p ∣ q₀) (hg : M.KH p a g) : DpG p M.toModel a g := ((KH_iff hq).1 hg).1
theorem KH.S (hq : ¬ p ∣ q₀) (hg : M.KH p a g) : Dp a (M.sP p g - 1) := ((KH_iff hq).1 hg).2

theorem KH.comm (hq : ¬ p ∣ q₀) (hg : M.KH p a g) (hh : M.KH p b h) :
    M.KH p (a + b) ⁅g, h⁆ := by
  rw [KH_iff hq]
  refine ⟨?_, ?_⟩
  · have := Expansion.mker_comm M.toModel (modp hq a) (modp hq b) (kH_le_ker (modp hq a) hg)
      (kH_le_ker (modp hq b) hh)
    rwa [← pow_add, mem_ker_iff hq] at this
  · rw [commutatorElement_def]; simp only [map_mul]
    exact dp_comm_sub_one (hg.S hq) (hh.S hq) (sP_mul_inv g) (sP_mul_inv h) (dp_sP hq _)
      (dp_sP hq _)

theorem KA.comm (hq : ¬ p ∣ q₀) (hg : M.KA p a g) (hh : M.KA p b h) :
    M.KA p (a + b) ⁅g, h⁆ := by
  have h1 := ((KA_iff hq).1 hg).1.comm hq ((KA_iff hq).1 hh).1
  rw [KA, kA_eq (modp hq _)] at hg hh ⊢
  have := (redFam_rker M.sT).comm (modp hq a) (modp hq b) hg.2 hh.2
  rw [← pow_add] at this
  exact ⟨h1, this⟩

/-! #### Logarithms -/

theorem xP_spec (hq : ¬ p ∣ q₀) (hg : M.KH p 16 g) :
    adq p M.𝔤 (M.xP p g) = lgP p M.toModel g ∧ M.fq p (M.xP p g) = plog (M.sP p g) := by
  obtain ⟨x, h1, h2⟩ := M.log_f p hq g (deep_iff.2 (hg.G hq)) (deep_iff.2 (hg.S hq))
  have e : M.xP p g = x := by
    rw [xP, show lgP p M.toModel g = adq p M.𝔤 x from h1, unq_adq]
  rw [e]; exact ⟨h1.symm, h2.symm⟩

theorem adq_xP (hq : ¬ p ∣ q₀) (hg : M.KH p 16 g) : adq p M.𝔤 (M.xP p g) = lgP p M.toModel g :=
  (xP_spec hq hg).1
theorem fq_xP (hq : ¬ p ∣ q₀) (hg : M.KH p 16 g) : M.fq p (M.xP p g) = plog (M.sP p g) :=
  (xP_spec hq hg).2

theorem dp_fx (hq : ¬ p ∣ q₀) (ha : 16 ≤ a) (hg : M.KH p a g) : Dp a (M.fq p (M.xP p g)) := by
  rw [fq_xP hq (hg.mono hq ha)]; exact dp_plog (by omega) (hg.S hq)

theorem pexp_fx (hq : ¬ p ∣ q₀) (hg : M.KH p 16 g) : pexp (M.fq p (M.xP p g)) = M.sP p g := by
  rw [fq_xP hq hg]; exact pexp_plog ((hg.S hq).mono (by omega))

/-- `σ g - 1 ≡ f (log g)`. -/
theorem rem_fx (hq : ¬ p ∣ q₀) (ha : 16 ≤ a) (hg : M.KH p a g) :
    Dp (a + a - 1) (M.sP p g - 1 - M.fq p (M.xP p g)) := by
  rw [fq_xP hq (hg.mono hq ha)]; exact (dp_plog_rem (by omega) (hg.S hq)).symm

theorem xP_one : M.xP p 1 = 0 := by rw [xP, Calculus.Ad.lgP_one, map_zero]

theorem xP_inv (hq : ¬ p ∣ q₀) (hg : M.KH p 16 g) : M.xP p g⁻¹ = -M.xP p g := by
  rw [xP, xP, Calculus.Ad.lgP_inv (hg.G hq).two, map_neg]

theorem xP_pow (hq : ¬ p ∣ q₀) (hg : M.KH p 16 g) (n : ℕ) :
    M.xP p (g ^ n) = (n : ℚ_[p]) • M.xP p g := by
  rw [xP, xP, Calculus.Ad.lgP_pow (hg.G hq).two, map_smul]

theorem xP_conj (hq : ¬ p ∣ q₀) (hh : M.KH p 16 h) (g : gen Ω) :
    M.xP p (g * h * g⁻¹) = gP p M.toModel g *ᵥ M.xP p h := by
  rw [xP, Calculus.Ad.lgP_conj hq (hh.G hq), Calculus.Ad.apq, unq_adq]; rfl

/-- Depth of the logarithm on the adjoint side. -/
theorem dp_adx (hq : ¬ p ∣ q₀) (ha : 16 ≤ a) (hg : M.KH p a g) :
    Dp a (adq p M.𝔤 (M.xP p g)) := by
  rw [adq_xP hq (hg.mono hq ha)]; exact dp_plog (by omega) (hg.G hq)

/-- Membership in `kH` from the logarithm. -/
theorem KH_of_xP (hq : ¬ p ∣ q₀) (hb : 16 ≤ b) (hg : M.KH p 16 g) (h : Dv b (M.xP p g)) :
    M.KH p b g := by
  rw [KH_iff hq]
  refine ⟨Calculus.Ad.dpG_of_lgP (by omega) (hg.G hq).two (adq_xP hq hg ▸ dp_adq h), ?_⟩
  rw [← pexp_fx hq hg]; exact dp_pexp (by omega) (dp_fq h)

theorem KH_inv_mul_iff (hq : ¬ p ∣ q₀) (hg : M.KH p 16 g) (hh : M.KH p 16 h) :
    M.KH p b (g⁻¹ * h) ↔ Dp b (adq p M.𝔤 (M.xP p h - M.xP p g)) ∧
      Dp b (M.fq p (M.xP p h - M.xP p g)) := by
  have hgi : M.KH p 16 g⁻¹ := inv_mem hg
  have e : M.sP p g⁻¹ = pexp (-M.fq p (M.xP p g)) := by
    rw [← map_neg, ← xP_inv hq hg, pexp_fx hq hgi]
  have h2 : ∀ {g}, M.KH p 16 g → Dp 2 (M.fq p (M.xP p g)) := fun hg =>
    (dp_fx hq le_rfl hg).mono (by omega)
  rw [KH_iff hq, Calculus.Ad.dpG_inv_mul_iff (hg.G hq).two (hh.G hq).two, map_sub, map_sub,
    adq_xP hq hg, adq_xP hq hh, ← Calculus.dp_neg_mul_iff (h2 hg) (h2 hh), map_mul, e,
    pexp_fx hq hh]

theorem KH_inv_mul (hq : ¬ p ∣ q₀) (hg : M.KH p 16 g) (hh : M.KH p 16 h)
    (hd : Dv b (M.xP p h - M.xP p g)) : M.KH p b (g⁻¹ * h) :=
  (KH_inv_mul_iff hq hg hh).2 ⟨dp_adq hd, dp_fq hd⟩

theorem xP_mul (hq : ¬ p ∣ q₀) (ha : 16 ≤ a) (hb : 16 ≤ b) (hg : M.KH p a g)
    (hh : M.KH p b h) :
    Dp (a + b - 2) (adq p M.𝔤 (M.xP p (g * h) - (M.xP p g + M.xP p h))) := by
  have hg' := hg.mono hq ha; have hh' := hh.mono hq hb
  rw [map_sub, map_add, adq_xP hq hg', adq_xP hq hh', adq_xP hq (mul_mem hg' hh')]
  exact Calculus.Ad.lgP_mul_sub (by omega) (by omega) (hg.G hq) (hh.G hq)

theorem xP_prod {n : ℕ} (hq : ¬ p ∣ q₀) (ha : 16 ≤ a) (f : Fin n → gen Ω)
    (hf : ∀ k, M.KH p a (f k)) : M.KH p a (List.ofFn f).prod ∧
      Dp (a + a - 2) (adq p M.𝔤 (M.xP p (List.ofFn f).prod - ∑ k, M.xP p (f k))) := by
  obtain ⟨-, h2⟩ := Calculus.Ad.lgP_prod (by omega) f fun k => (hf k).G hq
  have h1 : M.KH p a (List.ofFn f).prod := list_prod_mem fun x hx => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx; exact hf k
  refine ⟨h1, ?_⟩
  rw [map_sub, map_sum, adq_xP hq (h1.mono hq ha)]
  simpa only [fun k => adq_xP hq ((hf k).mono hq ha)] using h2

theorem xP_comm (hq : ¬ p ∣ q₀) (ha : 16 ≤ a) (hb : 16 ≤ b) (hg : M.KH p a g)
    (hh : M.KH p b h) : Dp (a + b + min (a : ℤ) b - 4)
      (adq p M.𝔤 (M.xP p ⁅g, h⁆ - M.brk p (M.xP p g) (M.xP p h))) := by
  have hg' := hg.mono hq ha; have hh' := hh.mono hq hb
  have hc : M.KH p 16 ⁅g, h⁆ := (hg'.comm hq hh').mono hq (by omega)
  rw [map_sub, adq_xP hq hc, adq_br, adq_xP hq hg', adq_xP hq hh']
  have := plog_comm (a := a) (b := b) (by omega) (by omega)
    (Calculus.Ad.dp_lgP (by omega) (hg.G hq)) (Calculus.Ad.dp_lgP (by omega) (hh.G hq))
  rw [← Calculus.Ad.lgP_inv (hg'.G hq).two, ← Calculus.Ad.lgP_inv (hh'.G hq).two] at this
  have i1 : DpG p M.toModel 2 g⁻¹ := (KH.G hq (inv_mem hg')).two
  have i2 : DpG p M.toModel 2 h⁻¹ := (KH.G hq (inv_mem hh')).two
  rw [Calculus.Ad.pexp_lgP (hg'.G hq).two, Calculus.Ad.pexp_lgP (hh'.G hq).two,
    Calculus.Ad.pexp_lgP i1, Calculus.Ad.pexp_lgP i2] at this
  rw [lgP, commutatorElement_def]; simp only [map_mul]
  exact this

end AffModel

end

end Shared
