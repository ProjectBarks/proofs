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

public import SuperApproximation.Affine.Local

/-!
# Fixed algebraic data of the affine model, normalized over `ℚ_p`
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec tp vp vp_smul tp_smul tp_mulVec vp_single vp_sum vp_add vp_sub vp_neg
  vp_zero vec_eq_sum extV extV_apply bcMV bcMV_tp vec_ind spanP tp_mem_spanP spanP_le
  Ds Dv ds_smul_dp Unif unif_mat unif_vec unif_rat unif_MV unif_MM evAt tp_ofFn_prod adq unq
  unq_adq adq_vp adq_br dp_adq ds_pow dv_pow_iff dp_pow_smul gP lgP DpG exists_comb
  exists_decomp bcMM bcMM_tp bilin_mem_spanP)
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

/-- Fixed rational decompositions. -/
structure Alg {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω) where
  Jb : ℕ
  zb : Fin Jb → QVec M.𝔤.D
  Tb : Fin Jb → QMat M.𝔤.D
  brk_eq : ∑ j, M.𝔤.ad (zb j) * Tb j = 1
  R : ℕ
  J : ℕ
  t : Fin J → Fin R → QVec M.𝔤.D
  ρ : Fin J → QMat M.n →ₗ[ℚ] QVec M.𝔤.D
  dec_eq : ∀ y ∈ envF M.f, ∑ j, M.f (ρ j y) * wprod M.f (t j) = y

theorem nonempty_alg {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω) :
    Nonempty (Alg M) := by
  obtain ⟨_, Jb, z, f, h⟩ := Calculus.Ad.exists_decomp M.𝔤
  obtain ⟨R, J, t, ρ, h'⟩ := exists_words M.f M.gen_f
  exact ⟨⟨Jb, z, _, h, R, J, t, ρ, h'⟩⟩

section Help
variable {p D n : ℕ} [hp : Fact p.Prime]

theorem dv_smul' {i j k : ℤ} {r : ℚ_[p]} {x : PVec p D} (hr : Ds i r) (h : Dv j x)
    (hk : k ≤ i + j) : Dv k (r • x) := (Dv.smul hr h).mono hk

theorem sum_pw {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (s : Finset ι)
    (r : ℚ_[p]) (f : ι → V) : ∑ i ∈ s, r • f i = r • ∑ i ∈ s, f i := smul_sum.symm

theorem pw_split {a b : ℕ} (h : a ≤ b) : pw p b = pw p (b - a) * pw p a := by
  rw [← pw_add, Nat.sub_add_cancel h]

theorem list_prod_smul {R : ℕ} (r : ℚ_[p]) (f : Fin R → PMat p D) :
    (List.ofFn fun i => r • f i).prod = r ^ R • (List.ofFn f).prod := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, smul_mul_smul_comm,
      pow_succ']

/-- Base change of a map from matrices to vectors. -/
def mvP {p : ℕ} [Fact p.Prime] {D n : ℕ} (f : QMat n →ₗ[ℚ] QVec D) :
    PMat p n →ₗ[ℚ_[p]] PVec p D := Calculus.Ad.extM fun y => vp p (f y)

@[simp] theorem mvP_tp {p : ℕ} [Fact p.Prime] {D n : ℕ} (f : QMat n →ₗ[ℚ] QVec D)
    (x : QMat n) : mvP f (tp p x) = vp p (f x) :=
  Calculus.Ad.extM_tp (Calculus.Ad.vpH p D) vp_smul f x

theorem unif_mvP {D n : ℕ} (f : QMat n →ₗ[ℚ] QVec D) :
    Unif fun c p _ => ∀ i x, Dp i x → Dv (i - c) (mvP (p := p) f x) :=
  (Calculus.Ad.EvB.all fun a => Calculus.Ad.EvB.all fun b => unif_vec (f (single a b 1))).imp
    fun c h p _ i x hx => by
    change Dv _ (∑ a, ∑ b, x a b • vp p (f (single a b 1)))
    exact Dv.sum fun a _ => Dv.sum fun b _ => Dv.smul (r := x a b) (hx a b) (h a b p)

end Help

namespace AffModel
variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} [hp : Fact p.Prime] (M : AffModel q₀ d Ω)

variable (p) in
/-- `envF f` over `ℚ_p`. -/
def envP : Submodule ℚ_[p] (PMat p M.n) := spanP (envF M.f)

variable (p) in
/-- The product of the operators `f (t i)`. -/
def wP {R : ℕ} (t : Fin R → PVec p M.𝔤.D) : PMat p M.n := (List.ofFn fun i => M.fq p (t i)).prod

variable {M}

theorem envP_tp {y : QMat M.n} (hy : y ∈ envF M.f) : tp p y ∈ M.envP p := tp_mem_spanP hy
theorem envP_one : (1 : PMat p M.n) ∈ M.envP p := map_one (tp p) ▸ envP_tp M.one_mem
theorem envP_mul {y z : PMat p M.n} (hy : y ∈ M.envP p) (hz : z ∈ M.envP p) :
    y * z ∈ M.envP p :=
  bilin_mem_spanP (LinearMap.mul ℚ_[p] _) (fun a ha b hb => by
    change tp p a * tp p b ∈ _; rw [← map_mul]; exact envP_tp (mul_mem_envF ha hb)) hy hz
theorem envP_sP (g : gen Ω) : M.sP p g ∈ M.envP p := envP_tp (M.S_mem g)
theorem envP_fq (x : PVec p M.𝔤.D) : M.fq p x ∈ M.envP p := by
  rw [fq, extV_apply]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (envP_tp (mem_envF _))

theorem wP_vp {R : ℕ} (t : Fin R → QVec M.𝔤.D) :
    M.wP p (fun i => vp p (t i)) = tp p (wprod M.f t) := by
  rw [wprod, tp_ofFn_prod]; simp [wP]

theorem wP_smul {R : ℕ} (r : ℚ_[p]) (t : Fin R → PVec p M.𝔤.D) :
    M.wP p (fun i => r • t i) = r ^ R • M.wP p t := by
  simp only [wP, map_smul, list_prod_smul]

theorem wP_zero (t : Fin 0 → PVec p M.𝔤.D) : M.wP p t = 1 := by simp [wP]
theorem wP_succ {R : ℕ} (t : Fin (R + 1) → PVec p M.𝔤.D) :
    M.wP p t = M.fq p (t 0) * M.wP p fun i => t i.succ := by
  rw [wP, List.ofFn_succ, List.prod_cons]; rfl

theorem dp_wP {R : ℕ} {t : Fin R → PVec p M.𝔤.D} (h : ∀ i, Dv 0 (t i)) : Dp 0 (M.wP p t) := by
  induction R with
  | zero => rw [wP_zero]; exact Dp.one
  | succ R ih => rw [wP_succ]; exact (dp_fq (h 0)).mul' (ih fun i => h _) le_rfl

theorem envP_wP {R : ℕ} (t : Fin R → PVec p M.𝔤.D) : M.wP p t ∈ M.envP p := by
  induction R with
  | zero => rw [wP_zero]; exact envP_one
  | succ R ih => rw [wP_succ]; exact envP_mul (envP_fq _) (ih _)

/-! #### Casimir over `ℚ_p` -/

theorem casB_invP {W : Type*} [AddCommGroup W] [Module ℚ_[p] W]
    (B : PVec p M.𝔤.D →ₗ[ℚ_[p]] PVec p M.𝔤.D →ₗ[ℚ_[p]] W) (z : PVec p M.𝔤.D) :
    ∑ i, B (M.brk p z (Pi.single i 1)) (vp p (yb M.𝔤 i)) +
      ∑ i, B (Pi.single i 1) (M.brk p z (vp p (yb M.𝔤 i))) = 0 := by
  let F : PVec p M.𝔤.D →ₗ[ℚ_[p]] W := ∑ i,
    ((B.flip (vp p (yb M.𝔤 i)) ∘ₗ evAt (Pi.single i 1) ∘ₗ adq p M.𝔤) +
      (B (Pi.single i 1) ∘ₗ evAt (vp p (yb M.𝔤 i)) ∘ₗ adq p M.𝔤))
  have hF : ∀ z, F z = ∑ i, B (M.brk p z (Pi.single i 1)) (vp p (yb M.𝔤 i)) +
      ∑ i, B (Pi.single i 1) (M.brk p z (vp p (yb M.𝔤 i))) := fun z => by
    simp [F, sum_add_distrib]
  rw [← hF]
  refine (vec_ind F 0 (fun z => ?_) z :)
  rw [hF]
  let _ : Module ℚ W := Module.compHom W (Rat.castHom ℚ_[p])
  have hs : ∀ (r : ℚ) (w : W), r • w = (r : ℚ_[p]) • w := fun _ _ => rfl
  let B' : QVec M.𝔤.D →ₗ[ℚ] QVec M.𝔤.D →ₗ[ℚ] W :=
    LinearMap.mk₂ ℚ (fun x y => B (vp p x) (vp p y)) (fun _ _ _ => by simp)
      (fun r _ _ => by rw [vp_smul, map_smul, hs]; rfl) (fun _ _ _ => by simp)
      (fun r _ _ => by rw [vp_smul, map_smul, hs])
  have := casB_inv B' z
  change ∑ i, B (vp p (M.𝔤.ad z *ᵥ eb i)) (vp p (yb M.𝔤 i)) +
    ∑ i, B (vp p (eb i)) (vp p (M.𝔤.ad z *ᵥ yb M.𝔤 i)) = 0 at this
  simp only [← tp_mulVec, vp_single] at this
  simpa only [brk, adq_vp, LinearMap.zero_apply] using this

theorem casimir_P : tp p (casimir M.𝔤 M.f) = ∑ i, M.fq p (Pi.single i 1) * M.fq p (vp p (yb M.𝔤 i)) := by
  rw [← casB_fmul, casB, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← vp_single, fq_vp, fq_vp, ← map_mul]; rfl

/-- The contraction identity over `ℚ_p`. -/
theorem contractP (Δ : PVec p M.𝔤.D →ₗ[ℚ_[p]] PVec p M.n) (z : PVec p M.𝔤.D) :
    tp p (casimir M.𝔤 M.f) *ᵥ Δ z - M.fq p z *ᵥ ∑ i, M.fq p (Pi.single i 1) *ᵥ Δ (vp p (yb M.𝔤 i)) =
      ∑ i, M.fq p (Pi.single i 1) *ᵥ (Δ (M.brk p z (vp p (yb M.𝔤 i))) -
        M.fq p z *ᵥ Δ (vp p (yb M.𝔤 i)) + M.fq p (vp p (yb M.𝔤 i)) *ᵥ Δ z) := by
  let B : PVec p M.𝔤.D →ₗ[ℚ_[p]] PVec p M.𝔤.D →ₗ[ℚ_[p]] PVec p M.n :=
    LinearMap.mk₂ ℚ_[p] (fun x y => M.fq p x *ᵥ Δ y) (fun _ _ _ => by simp [add_mulVec])
      (fun _ _ _ => by simp [smul_mulVec]) (fun _ _ _ => by simp [mulVec_add])
      (fun _ _ _ => by simp [mulVec_smul])
  have h := casB_invP B z
  change ∑ i, M.fq p (M.brk p z (Pi.single i 1)) *ᵥ Δ (vp p (yb M.𝔤 i)) +
    ∑ i, M.fq p (Pi.single i 1) *ᵥ Δ (M.brk p z (vp p (yb M.𝔤 i))) = 0 at h
  have hc : tp p (casimir M.𝔤 M.f) *ᵥ Δ z =
      ∑ i, M.fq p (Pi.single i 1) *ᵥ M.fq p (vp p (yb M.𝔤 i)) *ᵥ Δ z := by
    rw [casimir_P, sum_mulVec]; simp
  simp only [fq_brk, sub_mulVec, ← mulVec_mulVec, sum_sub_distrib] at h
  simp only [hc, mulVec_add, mulVec_sub, mulVec_sum, sum_add_distrib, sum_sub_distrib]
  rw [eq_neg_of_add_eq_zero_right h]; abel

end AffModel

/-! ### Normalized data at one prime -/

open AffModel

/-- The data of `Alg` at `p`, with all losses absorbed into the factor `p ^ κ`. -/
structure Loc {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} (G : Alg M)
    (p : ℕ) [Fact p.Prime] (κ : ℕ) where
  hq : ¬ p ∣ q₀
  hκ : 16 ≤ κ
  un : ∀ (i : ℤ) (x : PVec p M.𝔤.D), Dp i (adq p M.𝔤 x) → Dv (i - κ) x
  zb : Fin G.Jb → PVec p M.𝔤.D
  zb_int : ∀ j, Dv 0 (zb j)
  brk_dec : ∀ (i : ℤ) (x : PVec p M.𝔤.D), Dv i x →
    ∃ y : Fin G.Jb → PVec p M.𝔤.D, (∀ j, Dv i (y j)) ∧ ∑ j, M.brk p (zb j) (y j) = pw p κ • x
  t : Fin G.J → Fin G.R → PVec p M.𝔤.D
  t_int : ∀ j l, Dv 0 (t j l)
  dec : ∀ (i : ℤ) (A : PMat p M.n), A ∈ M.envP p → Dp i A →
    ∃ y : Fin G.J → PVec p M.𝔤.D, (∀ j, Dv i (y j)) ∧
      ∑ j, M.fq p (y j) * M.wP p (t j) = pw p κ • A
  Y : Fin M.𝔤.D → PVec p M.𝔤.D
  Y_int : ∀ i, Dv 0 (Y i)
  Ci : PMat p M.n
  Ci_int : Dp 0 Ci
  Ci_mem : Ci ∈ M.envP p
  Ci_eq : Ci * ∑ i, M.fq p (Pi.single i 1) * M.fq p (Y i) = pw p κ • 1
  contract : ∀ (Δ : PVec p M.𝔤.D →ₗ[ℚ_[p]] PVec p M.n) (z : PVec p M.𝔤.D),
    (∑ i, M.fq p (Pi.single i 1) * M.fq p (Y i)) *ᵥ Δ z -
        M.fq p z *ᵥ ∑ i, M.fq p (Pi.single i 1) *ᵥ Δ (Y i) =
      ∑ i, M.fq p (Pi.single i 1) *ᵥ (Δ (M.brk p z (Y i)) - M.fq p z *ᵥ Δ (Y i) +
        M.fq p (Y i) *ᵥ Δ z)

namespace Alg
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} (G : Alg M)

theorem brk_eqP {p : ℕ} [Fact p.Prime] (x : PVec p M.𝔤.D) :
    ∑ j, M.brk p (vp p (G.zb j)) (tp p (G.Tb j) *ᵥ x) = x := by
  conv_rhs => rw [← one_mulVec x, ← map_one (tp p), ← G.brk_eq]
  simp [brk, sum_mulVec]

theorem dec_eqP {p : ℕ} [Fact p.Prime] {A : PMat p M.n} (hA : A ∈ M.envP p) :
    ∑ j, M.fq p (mvP (G.ρ j) A) * M.wP p (fun l => vp p (G.t j l)) = A := by
  let F : PMat p M.n →ₗ[ℚ_[p]] PMat p M.n := ∑ j,
    LinearMap.mulRight ℚ_[p] (M.wP p fun l => vp p (G.t j l)) ∘ₗ M.fq p ∘ₗ mvP (G.ρ j)
  have hF : ∀ A, F A = ∑ j, M.fq p (mvP (G.ρ j) A) * M.wP p (fun l => vp p (G.t j l)) :=
    fun A => by simp [F]
  rw [← hF]
  refine (spanP_le (T := LinearMap.eqLocus F LinearMap.id) fun y hy => ?_) hA
  change F (tp p y) = tp p y
  rw [hF]; conv_rhs => rw [← G.dec_eq y hy]
  simp [wP_vp]

/-- All raw data lose at most `c` digits. -/
def Raw (c p : ℕ) [Fact p.Prime] : Prop :=
  (∀ i x, Dp i x → Dv (i - c) (unq p M.𝔤 x)) ∧
  (∀ j, Dv (-c) (vp p (G.zb j)) ∧ Dp (-c) (tp p (G.Tb j))) ∧
  (∀ j, (∀ l, Dv (-c) (vp p (G.t j l))) ∧ ∀ i x, Dp i x → Dv (i - c) (mvP (p := p) (G.ρ j) x)) ∧
  (∀ i, Dv (-c) (vp p (yb M.𝔤 i))) ∧ Dp (-c) (tp p (casimir M.𝔤 M.f)⁻¹)

theorem unif_raw : Unif G.Raw := by
  refine Unif.and (unif_MV _) (Unif.and (Unif.all fun j => (unif_vec _).and (unif_mat _))
    (Unif.and (Unif.all fun j => (Unif.all fun l => unif_vec _).and (unif_mvP _))
      ((Unif.all fun i => unif_vec _).and (unif_mat _))))

theorem nonempty_loc {c κ p : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) (hR : G.Raw c p)
    (hκ : (G.R + 2) * c + 16 ≤ κ) : Nonempty (Loc G p κ) := by
  obtain ⟨hun, hb, hd, hY, hC⟩ := hR
  have h2 : c + c ≤ κ := by nlinarith
  have hR' : c * G.R + c ≤ κ := by nlinarith
  have hu : IsUnit (casimir M.𝔤 M.f).det := isUnit_iff_ne_zero.2 M.cas
  have hcas : ∑ i, M.fq p (Pi.single i 1) * M.fq p (pw p c • vp p (yb M.𝔤 i)) =
      pw p c • tp p (casimir M.𝔤 M.f) := by
    rw [casimir_P, smul_sum]; simp
  refine ⟨{
    hq := hq
    hκ := by omega
    un := fun i x hx => by simpa using (hun i _ hx).mono (j := i - κ) (by omega)
    zb := fun j => pw p c • vp p (G.zb j)
    zb_int := fun j => dv_pw' (hb j).1 (by omega)
    brk_dec := fun i x hx => ⟨fun j => pw p (κ - c) • tp p (G.Tb j) *ᵥ x, fun j => ?_, ?_⟩
    t := fun j l => pw p c • vp p (G.t j l)
    t_int := fun j l => dv_pw' ((hd j).1 l) (by omega)
    dec := fun i A hA hi => ⟨fun j => pw p (κ - c * G.R) • mvP (G.ρ j) A,
      fun j => dv_pw' ((hd j).2 i A hi) (by omega), ?_⟩
    Y := fun i => pw p c • vp p (yb M.𝔤 i)
    Y_int := fun i => dv_pw' (hY i) (by omega)
    Ci := pw p (κ - c) • tp p (casimir M.𝔤 M.f)⁻¹
    Ci_int := dp_pw' hC (by omega)
    Ci_mem := Submodule.smul_mem _ _ (envP_tp (inv_mem_envF M.one_mem (casimir_mem _ _) M.cas))
    Ci_eq := ?_
    contract := fun Δ z => ?_ }⟩
  · exact dv_pw' (Dv.mulVec' (hb j).2 hx) (by omega)
  · have e : pw p κ = pw p (κ - c) * pw p c := pw_split (by omega)
    rw [e]
    conv_rhs => rw [← G.brk_eqP x]
    simp [brk, mulVec_smul, smul_mulVec, smul_sum, mul_smul]
  · simp only [wP_smul, map_smul, smul_mul_smul_comm, sum_pw, G.dec_eqP hA]
    rw [pw, pw, ← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  · rw [hcas, smul_mul_smul_comm, ← map_mul, nonsing_inv_mul _ hu, map_one, ← pw_add,
      Nat.sub_add_cancel (by omega)]
  · rw [hcas]
    have := congrArg (pw p c • ·) (contractP Δ z)
    simp only [map_smul, brk, mulVec_smul, smul_mulVec, smul_sub, smul_add, smul_sum,
      mulVec_sum, mulVec_add, mulVec_sub] at this ⊢
    exact this

end Alg


namespace Loc
variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} [Fact p.Prime] {M : AffModel q₀ d Ω}
  {G : Alg M} {κ : ℕ} (L : Loc G p κ)

/-- The scaled Casimir operator. -/
def Cas : PMat p M.n := ∑ i, M.fq p (Pi.single i 1) * M.fq p (L.Y i)

theorem dp_Cas : Dp 0 L.Cas :=
  Dp.sum fun i _ => (dp_fq (dv_single i)).mul' (dp_fq (L.Y_int i)) le_rfl

theorem Cas_mem : L.Cas ∈ M.envP p :=
  Submodule.sum_mem _ fun _ _ => envP_mul (envP_fq _) (envP_fq _)

theorem Cas_eq : L.Cas * L.Ci = pw p κ • 1 := by
  have h1 : ((pw p κ)⁻¹ • L.Ci) * L.Cas = 1 := by
    rw [smul_mul_assoc, Cas, L.Ci_eq, smul_smul, inv_mul_cancel₀ (pw_ne κ), one_smul]
  have := mul_eq_one_comm.1 h1
  rw [mul_smul_comm] at this
  rw [← this, smul_smul, mul_inv_cancel₀ (pw_ne κ), one_smul]

theorem Cas_comm (z : PVec p M.𝔤.D) : M.fq p z * L.Cas = L.Cas * M.fq p z := by
  refine ext_iff_mulVec.2 fun v => ?_
  have h := L.contract (evAt v ∘ₗ M.fq p) z
  have h0 : ∀ i, M.fq p (Pi.single i 1) *ᵥ ((evAt v ∘ₗ M.fq p) (M.brk p z (L.Y i)) -
      M.fq p z *ᵥ (evAt v ∘ₗ M.fq p) (L.Y i) + M.fq p (L.Y i) *ᵥ (evAt v ∘ₗ M.fq p) z) = 0 :=
    fun i => by
      simp only [LinearMap.comp_apply, Calculus.Ad.evAt_apply, fq_brk, sub_mulVec,
        mulVec_mulVec]; rw [sub_right_comm, sub_self, zero_sub, neg_add_cancel, mulVec_zero]
  rw [sum_eq_zero fun i _ => h0 i, sub_eq_zero] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, Cas]
  refine Eq.trans ?_ h.symm
  rw [sum_mulVec]; simp

theorem Ci_comm (z : PVec p M.𝔤.D) : L.Ci * M.fq p z = M.fq p z * L.Ci := by
  have : pw p κ • (L.Ci * M.fq p z) = pw p κ • (M.fq p z * L.Ci) := by
    calc pw p κ • (L.Ci * M.fq p z) = L.Ci * M.fq p z * (L.Cas * L.Ci) := by
          rw [L.Cas_eq, mul_smul_comm, mul_one]
      _ = (L.Ci * L.Cas) * (M.fq p z * L.Ci) := by
          rw [mul_assoc, ← mul_assoc (M.fq p z), L.Cas_comm]; simp only [mul_assoc]
      _ = _ := by rw [Cas, L.Ci_eq, smul_mul_assoc, one_mul]
  exact smul_right_injective _ (pw_ne κ) this

theorem Ci_Cas (v : PVec p M.n) : L.Ci *ᵥ L.Cas *ᵥ v = pw p κ • v := by
  rw [mulVec_mulVec, Cas, L.Ci_eq, smul_mulVec, one_mulVec]

end Loc

end

end Shared
