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

public import SuperApproximation.Affine.Coboundary

/-!
# Filling vectors and cleaning elements at one prime
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec tp vp vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP dp_gP exists_nat_dv evAt)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

section Grp
variable {Γ : Type*} [Group Γ]

/-- The iterated commutator `⁅h 0, ⁅h 1, ... u⁆⁆`. -/
def nest : {R : ℕ} → (Fin R → Γ) → Γ → Γ
  | 0, _, u => u
  | _ + 1, h, u => ⁅h 0, nest (fun i => h i.succ) u⁆

/-- The product over a finite type. -/
def fprod {ι : Type*} [Fintype ι] (f : ι → Γ) : Γ :=
  (List.ofFn fun k => f ((Fintype.equivFin ι).symm k)).prod

theorem fprod_mem {ι : Type*} [Fintype ι] {H : Subgroup Γ} {f : ι → Γ} (hf : ∀ i, f i ∈ H) :
    fprod f ∈ H := prod_mem' fun _ => hf _

theorem nest_mem {H : Subgroup Γ} {R : ℕ} {h : Fin R → Γ} {u : Γ} (hh : ∀ i, h i ∈ H)
    (hu : u ∈ H) : nest h u ∈ H := by
  induction R with
  | zero => exact hu
  | succ R ih => exact comm_mem' (hh 0) (ih fun i => hh _)

end Grp

variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} [hp : Fact p.Prime] {M : AffModel q₀ d Ω}
  {G : Alg M} {κ : ℕ}

namespace AffModel
variable (M p) in
/-- `g` is the vector `w` modulo `p ^ m`. -/
def IsV (m : ℕ) (w : PVec p M.n) (g : gen Ω) : Prop := M.KH p m g ∧ Dv m (M.vP p g - w)

variable (M p) in
/-- `g` is a deep element with logarithm `x` modulo `p ^ m`. -/
def Nr (m : ℕ) (g : gen Ω) (x : PVec p M.𝔤.D) : Prop := M.KH p 16 g ∧ Dv m (M.xP p g - x)

variable {g h : gen Ω} {m a : ℕ} {w w' : PVec p M.n} {x : PVec p M.𝔤.D}

theorem vP_comm (g h : gen Ω) : M.vP p ⁅g, h⁆ = (1 - M.sP p (g * h * g⁻¹)) *ᵥ M.vP p g +
    (M.sP p g - M.sP p ⁅g, h⁆) *ᵥ M.vP p h := by
  have e : ∀ g h : gen Ω, M.vP p (g * h⁻¹) = M.vP p g - M.sP p (g * h⁻¹) *ᵥ M.vP p h := by
    intro g h
    have := vP_mul (M := M) (p := p) (g * h⁻¹) h
    rw [inv_mul_cancel_right] at this
    rw [this]; abel
  rw [commutatorElement_def, e, e, vP_mul, sub_mulVec, one_mulVec, sub_mulVec]; abel

theorem vP_conj (g h : gen Ω) : M.vP p (g * h * g⁻¹) =
    (1 - M.sP p (g * h * g⁻¹)) *ᵥ M.vP p g + M.sP p g *ᵥ M.vP p h := by
  have := vP_mul (M := M) (p := p) (g * h * g⁻¹) g
  rw [inv_mul_cancel_right, vP_mul] at this
  rw [sub_mulVec, one_mulVec, eq_sub_of_add_eq this.symm]; abel

variable (hq : ¬ p ∣ q₀)
include hq

theorem dv_vP_comm (hg : M.KH p a g) (hh : M.KH p a h) : Dv a (M.vP p ⁅g, h⁆) := by
  rw [vP_comm]
  have h1 : Dp a (1 - M.sP p (g * h * g⁻¹)) := by
    simpa using ((hh.conj hq g).S hq).neg
  have h2 : Dp a (M.sP p g - M.sP p ⁅g, h⁆) :=
    (hg.S hq).trans (((hg.comm hq hh).mono hq (by omega)).S hq).symm
  exact (dv_mv h1 (dv_vP hq g) (by omega)).add (dv_mv h2 (dv_vP hq h) (by omega))

theorem dv_vP_mul (hg : Dv a (M.vP p g)) (hh : Dv a (M.vP p h)) : Dv a (M.vP p (g * h)) := by
  rw [vP_mul]; exact hg.add (dv_mv (dp_sP hq g) hh (by omega))

theorem dv_vP_prod {n : ℕ} (f : Fin n → gen Ω) (hf : ∀ k, Dv a (M.vP p (f k))) :
    Dv a (M.vP p (List.ofFn f).prod) := by
  induction n with
  | zero => rw [List.ofFn_zero, List.prod_nil, vP_one]; exact Dv.zero _
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]; exact dv_vP_mul hq (hf 0) (ih _ fun k => hf _)

theorem isV_one : M.IsV p m 0 1 := ⟨Subgroup.one_mem _, by rw [vP_one, sub_zero]; exact Dv.zero _⟩

theorem IsV.congr (hg : M.IsV p m w g) (h : Dv m (w - w')) : M.IsV p m w' g :=
  ⟨hg.1, dv_trans hg.2 h⟩

theorem IsV.mono {m' : ℕ} (hg : M.IsV p m w g) (h : m' ≤ m) : M.IsV p m' w g :=
  ⟨hg.1.mono hq h, hg.2.mono (by exact_mod_cast h)⟩

theorem dv_act (hg : M.KH p m g) (hw : Dv 0 w) : Dv m (M.sP p g *ᵥ w - w) := by
  have := dv_mv (hg.S hq) hw (k := m) (by omega)
  rwa [sub_mulVec, one_mulVec] at this

theorem IsV.mul (hg : M.IsV p m w g) (hh : M.IsV p m w' h) : M.IsV p m (w + w') (g * h) := by
  refine ⟨mul_mem hg.1 hh.1, ?_⟩
  rw [vP_mul, add_sub_add_comm]
  exact hg.2.add (dv_trans (dv_act hq hg.1 (dv_vP hq h)) hh.2)

theorem IsV.inv (hg : M.IsV p m w g) : M.IsV p m (-w) g⁻¹ := by
  refine ⟨inv_mem hg.1, ?_⟩
  rw [vP_inv, neg_sub_neg]
  exact dv_symm (dv_trans (dv_act hq (inv_mem hg.1) (dv_vP hq g)) hg.2)

theorem IsV.comm (hg : M.IsV p m w g) (h : gen Ω) :
    M.IsV p m ((M.sP p h - 1) *ᵥ w) ⁅h, g⁆ := by
  have kc : M.KH p m ⁅h, g⁆ := by
    rw [commutatorElement_def]; exact mul_mem (hg.1.conj hq h) (inv_mem hg.1)
  refine ⟨kc, ?_⟩
  rw [vP_comm]
  have h1 : Dv m ((1 - M.sP p (h * g * h⁻¹)) *ᵥ M.vP p h) :=
    dv_mv (by simpa using ((hg.1.conj hq h).S hq).neg) (dv_vP hq h) (by omega)
  have h2 : Dp 0 (M.sP p h - 1) := (dp_sP hq h).sub Dp.one
  have h3 := (dv_mv (kc.S hq) (dv_vP hq g) (k := m) (by omega))
  have h4 := dv_mv h2 hg.2 (k := m) (by omega)
  convert (h1.sub h3).add h4 using 1
  simp only [sub_mulVec, one_mulVec, mulVec_sub]; abel

theorem IsV.nest {R : ℕ} (hg : M.IsV p m w g) (h : Fin R → gen Ω) :
    M.IsV p m ((List.ofFn fun i => M.sP p (h i) - 1).prod *ᵥ w) (nest h g) := by
  induction R with
  | zero => simpa [AffModel.IsV, Shared.nest] using hg
  | succ R ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mulVec_mulVec]
    exact (ih fun i => h i.succ).comm hq (h 0)

theorem IsV.prod {n : ℕ} (f : Fin n → gen Ω) (w : Fin n → PVec p M.n)
    (hf : ∀ k, M.IsV p m (w k) (f k)) : M.IsV p m (∑ k, w k) (List.ofFn f).prod := by
  induction n with
  | zero => rw [List.ofFn_zero, List.prod_nil, Fin.sum_univ_zero]; exact isV_one hq
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact (hf 0).mul hq (ih _ _ fun k => hf _)

theorem IsV.fprod {ι : Type*} [Fintype ι] (f : ι → gen Ω) (w : ι → PVec p M.n)
    (hf : ∀ k, M.IsV p m (w k) (f k)) : M.IsV p m (∑ k, w k) (fprod f) := by
  rw [← (Fintype.equivFin ι).symm.sum_comp]
  exact IsV.prod hq _ _ fun k => hf _

theorem Nr.dv (hg : M.Nr p m g x) (hx : Dv a x) (ha : a ≤ m) : Dv a (M.xP p g) :=
  dv_of_sub (hg.2.mono (by exact_mod_cast ha)) hx

theorem Nr.kh (hg : M.Nr p m g x) (hx : Dv a x) (ha : 16 ≤ a) (ha' : a ≤ m) : M.KH p a g :=
  KH_of_xP hq ha hg.1 (hg.dv hq hx ha')

theorem Nr.rem (hg : M.Nr p m g x) (hx : Dv a x) (ha : 16 ≤ a) (ha' : a ≤ m) {k : ℤ}
    (hk : k ≤ 2 * a - 1) (hk' : k ≤ m) : Dp k (M.sP p g - 1 - M.fq p x) := by
  have h1 := (rem_fx hq ha (hg.kh hq hx ha ha')).mono (j := k) (by omega)
  have h2 := (dp_fq (M := M) hg.2).mono hk'
  rw [map_sub] at h2
  simpa using h1.add h2

/-- Products of approximate operators. -/
theorem Nr.wprod {R : ℕ} {h : Fin R → gen Ω} {t : Fin R → PVec p M.𝔤.D} (ha : 16 ≤ a)
    (ha' : a ≤ m) {e : ℤ} (he : e ≤ a - 1) (he' : a + e ≤ m) (hh : ∀ i, M.Nr p m (h i) (pw p a • t i))
    (ht : ∀ i, Dv 0 (t i)) :
    Dp (R * a + e) ((List.ofFn fun i => M.sP p (h i) - 1).prod - pw p (R * a) • M.wP p t) := by
  induction R with
  | zero => simp only [List.ofFn_zero, List.prod_nil, wP_zero, zero_mul, pw, pow_zero, one_smul,
      sub_self]; exact Dp.zero _
  | succ R ih =>
    have ih := ih (h := fun i => h i.succ) (t := fun i => t i.succ) (fun i => hh _) fun i => ht _
    have hx : Dv a (pw p a • t 0) := dv_pw' (ht 0) (by omega)
    have h1 := (hh 0).rem hq hx ha ha' (k := a + e) (by omega) he'
    rw [map_smul] at h1
    have h2 : Dp a (M.sP p (h 0) - 1) := ((hh 0).kh hq hx ha ha').S hq
    have h3 : Dp (R * a : ℕ) (pw p (R * a) • M.wP p fun i => t i.succ) :=
      dp_pw' (dp_wP fun i => ht _) (by omega)
    have := (h2.mul' ih (k := ((R + 1) * a : ℕ) + e) (by push_cast; linarith)).add
      (h1.mul' h3 (k := ((R + 1) * a : ℕ) + e) (by push_cast; linarith))
    rw [List.ofFn_succ, List.prod_cons, wP_succ, Nat.succ_mul, add_comm (R * a), pw_add,
      ← smul_mul_smul_comm]
    rw [show ∀ A B C D : PMat p M.n, A * B - C * D = A * (B - D) + (A - C) * D from
      fun A B C D => by noncomm_ring]
    exact this

end AffModel

namespace AffModel
variable (M p) in
/-- Integral elements of `envP`. -/
def Op (A : PMat p M.n) : Prop := A ∈ M.envP p ∧ Dp 0 A

theorem op_zero : M.Op p 0 := ⟨zero_mem _, Dp.zero _⟩
theorem op_one : M.Op p 1 := ⟨envP_one, Dp.one⟩
theorem Op.add {A B : PMat p M.n} (h : M.Op p A) (h' : M.Op p B) : M.Op p (A + B) :=
  ⟨add_mem h.1 h'.1, h.2.add h'.2⟩
theorem Op.neg {A : PMat p M.n} (h : M.Op p A) : M.Op p (-A) := ⟨neg_mem h.1, h.2.neg⟩
theorem Op.mul {A B : PMat p M.n} (h : M.Op p A) (h' : M.Op p B) : M.Op p (A * B) :=
  ⟨envP_mul h.1 h'.1, h.2.mul' h'.2 le_rfl⟩

variable {ι : Type*} [Fintype ι]

/-- The module generated by the vectors `w` and `p ^ T W`. -/
def genMod (w : ι → PVec p M.n) (T : ℤ) : AddSubgroup (PVec p M.n) where
  carrier := {x | ∃ A : ι → PMat p M.n, (∀ i, M.Op p (A i)) ∧ Dv T (x - ∑ i, A i *ᵥ w i)}
  zero_mem' := ⟨0, fun _ => op_zero, by simpa using Dv.zero T⟩
  add_mem' := by
    rintro x y ⟨A, hA, h⟩ ⟨B, hB, h'⟩
    refine ⟨A + B, fun i => (hA i).add (hB i), ?_⟩
    simp only [Pi.add_apply, add_mulVec, sum_add_distrib, add_sub_add_comm]
    exact h.add h'
  neg_mem' := by
    rintro x ⟨A, hA, h⟩
    refine ⟨-A, fun i => (hA i).neg, ?_⟩
    simp only [Pi.neg_apply, neg_mulVec, sum_neg_distrib, neg_sub_neg]
    exact dv_symm h

variable {w : ι → PVec p M.n} {T : ℤ} {x : PVec p M.n}

theorem mem_genMod : x ∈ genMod w T ↔
    ∃ A : ι → PMat p M.n, (∀ i, M.Op p (A i)) ∧ Dv T (x - ∑ i, A i *ᵥ w i) := Iff.rfl

theorem lat_le_genMod : lat T ≤ genMod w T := fun x hx =>
  ⟨0, fun _ => op_zero, by simpa using (mem_lat.1 hx)⟩

theorem sum_mem_genMod {A : ι → PMat p M.n} (hA : ∀ i, M.Op p (A i)) :
    ∑ i, A i *ᵥ w i ∈ genMod w T := ⟨A, hA, by rw [sub_self]; exact Dv.zero _⟩

theorem mem_genMod_self (i : ι) : w i ∈ genMod w T := by
  classical
  have := sum_mem_genMod (w := w) (T := T) (A := fun j => if j = i then 1 else 0)
    fun j => by split_ifs; exacts [op_one, op_zero]
  rwa [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), ite_eq_left rfl, one_mulVec] at this

theorem stab_genMod : M.Stab p (genMod w T) := ⟨⟨T, lat_le_genMod⟩, by
  rintro B hB hB0 x ⟨A, hA, h⟩
  refine ⟨fun i => B * A i, fun i => Op.mul ⟨hB, hB0⟩ (hA i), ?_⟩
  simp only [← mulVec_mulVec, ← mulVec_sum, ← mulVec_sub]
  exact dv_mv hB0 h (by omega)⟩

theorem genMod_le {N : AddSubgroup (PVec p M.n)} (hN : M.Stab p N) (hT : lat T ≤ N)
    (hw : ∀ i, w i ∈ N) : genMod w T ≤ N := by
  rintro x ⟨A, hA, h⟩
  simpa using add_mem (hT h) (sum_mem (t := univ) fun i _ => hN.act _ (hA i).1 (hA i).2 _ (hw i))

theorem dv_of_genMod {i : ℤ} (hw : ∀ k, Dv i (w k)) (hT : i ≤ T) (hx : x ∈ genMod w T) :
    Dv i x := by
  obtain ⟨A, hA, h⟩ := hx
  exact dv_of_sub (h.mono hT) (Dv.sum fun k _ => dv_mv (hA k).2 (hw k) (by omega))

/-- The inverse of an element of `envP` close to `1`. -/
theorem exists_inv_envP {A : PMat p M.n} (hA : A ∈ M.envP p) (h : Dp 1 (A - 1)) :
    ∃ B, M.Op p B ∧ B * A = 1 := by
  have key : ∀ {X : PMat p M.n} {i : ℤ}, Dp i (A * X) → Dp i X := by
    intro X i hX
    have ind : ∀ k : ℕ, ∀ j : ℤ, i ≤ j + k → Dp j X → Dp i X := by
      intro k
      induction k with
      | zero => intro j hj hX'; exact hX'.mono (by omega)
      | succ k ih =>
        intro j hj hX'
        by_cases hij : i ≤ j
        · exact hX'.mono hij
        refine ih (j + 1) (by omega) ?_
        have := (hX.mono (j := j + 1) (by omega)).sub (h.mul' hX' (k := j + 1) (by omega))
        rwa [sub_mul, one_mul, sub_sub_cancel] at this
    obtain ⟨j, hj⟩ := Dp.exists_bound X
    exact ind (i - j).toNat j (by omega) hj
  let F : M.envP p →ₗ[ℚ_[p]] M.envP p :=
    (LinearMap.mulLeft ℚ_[p] A).restrict fun z hz => envP_mul hA hz
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz' : A * z = 0 := congrArg Subtype.val hz
    exact Subtype.ext (Dp.eq_zero fun k => key (by rw [hz']; exact Dp.zero _))
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨1, envP_one⟩
  have hz' : A * z = 1 := congrArg Subtype.val hz
  exact ⟨z, ⟨z.2, key (by rw [hz']; exact Dp.one)⟩, mul_eq_one_comm.1 hz'⟩

end AffModel

/-- The filling element. -/
def fillElt {Γ : Type*} [Group Γ] {ι : Type*} [Fintype ι] {J R : ℕ}
    (h : Fin J → Fin R → Γ) (k : ι × Fin J → Γ) (u : ι → Γ) : Γ :=
  fprod fun ij : ι × Fin J => ⁅k ij, nest (h ij.2) (u ij.1)⁆

/-- The element cleaning one window. -/
def cleanElt {Γ : Type*} [Group Γ] {J : ℕ} (c k : Fin J → Γ) : Γ :=
  (List.ofFn fun j => ⁅c j, k j⁆).prod

theorem dvb' {D : ℕ} (a : ℕ) {z : PVec p D} (hz : Dv 0 z) : Dv a (pw p a • z) :=
  dv_pw' hz (by omega)

theorem dv_unpw0 {D a : ℕ} {x : PVec p D} (hx : Dv a x) : Dv 0 (unpw a x) :=
  dv_unpw (by simpa using hx)

namespace Loc
variable (L : Loc G p κ) {ι : Type*} [Fintype ι] {w : ι → PVec p M.n} {T : ℤ}
  {x : PVec p M.n} {β m e : ℕ}
include L

/-- Exact generation of a scalar by the operators `S k - 1`. -/
theorem exact_gen {k : Fin M.𝔤.D → gen Ω} (ha : 4 * κ ≤ β) (hm : 2 * β ≤ m)
    (hk : ∀ i, M.Nr p m (k i) (pw p β • L.Y i)) :
    ∃ A : Fin M.𝔤.D → PMat p M.n, (∀ i, M.Op p (A i)) ∧
      ∑ i, A i * (M.sP p (k i) - 1) = pw p (β + κ) • 1 := by
  have h16 := L.hκ
  let B : Fin M.𝔤.D → PMat p M.n := fun i => L.Ci * M.fq p (Pi.single i 1)
  have hB : ∀ i, M.Op p (B i) := fun i => Op.mul ⟨L.Ci_mem, L.Ci_int⟩
    ⟨envP_fq _, dp_fq (dv_single i)⟩
  let S := ∑ i, B i * (M.sP p (k i) - 1)
  have hS : S ∈ M.envP p := Submodule.sum_mem _ fun i _ => envP_mul (hB i).1 (envP_sub1 _)
  have h0 : ∑ i, B i * (pw p β • M.fq p (L.Y i)) = pw p (β + κ) • 1 := by
    simp only [B, mul_smul_comm, sum_pw, mul_assoc, ← mul_sum]
    rw [L.Ci_eq, smul_smul, ← pw_add]
  have h1 : Dp (β + κ + 1) (S - pw p (β + κ) • 1) := by
    rw [← h0, ← sum_sub_distrib]
    refine Dp.sum fun i _ => ?_
    rw [← mul_sub]
    have := (hk i).rem L.hq (dvb' β (L.Y_int i)) (by omega) (by omega) (k := β + κ + 1)
      (by omega) (by omega)
    rw [map_smul] at this
    exact (hB i).2.mul' this (by omega)
  obtain ⟨C, hC, hC'⟩ := exists_inv_envP (A := (pw p (β + κ))⁻¹ • S)
    (Submodule.smul_mem _ _ hS) (by
      have : Dp ((β + κ : ℕ) + 1) (pw p (β + κ) • ((pw p (β + κ))⁻¹ • S - 1)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ (pw_ne _), one_smul]; exact h1
      have := (Dp.zpow_smul_iff (p := p) ((β + κ : ℕ) : ℤ) (i := 1)
        (x := (pw p (β + κ))⁻¹ • S - 1)).1 (by rwa [zpow_natCast])
      exact this)
  refine ⟨fun i => C * B i, fun i => hC.mul (hB i), ?_⟩
  simp only [mul_assoc, ← mul_sum]
  rw [mul_smul_comm] at hC'
  change C * S = _
  rw [← hC', smul_smul, mul_inv_cancel₀ (pw_ne _), one_smul]

/-- If `(S k - 1) v ∈ N` for the elements `k` above, then `p ^ (β + κ) v ∈ N`. -/
theorem mem_of_gen {N : AddSubgroup (PVec p M.n)} (hN : M.Stab p N) {k : Fin M.𝔤.D → gen Ω}
    (ha : 4 * κ ≤ β) (hm : 2 * β ≤ m) (hk : ∀ i, M.Nr p m (k i) (pw p β • L.Y i))
    (hv : ∀ i, (M.sP p (k i) - 1) *ᵥ x ∈ N) : pw p (β + κ) • x ∈ N := by
  obtain ⟨A, hA, h⟩ := L.exact_gen ha hm hk
  rw [← one_mulVec x, ← smul_mulVec, ← h, sum_mulVec]
  exact sum_mem fun i _ => by rw [← mulVec_mulVec]; exact hN.act _ (hA i).1 (hA i).2 _ (hv i)

/-- The fixed inner logarithms for filling. -/
def inner (β : ℕ) (j : Fin G.J) (r : Fin G.R) : PVec p M.𝔤.D := pw p β • L.t j r

theorem dv_inner (j : Fin G.J) (r : Fin G.R) : Dv β (L.inner β j r) := dvb' β (L.t_int j r)

/-- Linear generation. -/
theorem lin_gen {s : ℕ} (hs : lat s ≤ genMod w T) {c o : ℕ} (hx : Dv (c + o + κ + s : ℕ) x) :
    ∃ y : ι × Fin G.J → PVec p M.𝔤.D, (∀ ij, Dv c (y ij)) ∧
      Dv (c + o + κ + T) (x - ∑ ij : ι × Fin G.J,
        M.fq p (y ij) *ᵥ (pw p o • M.wP p (L.t ij.2)) *ᵥ w ij.1) := by
  have hx' : unpw (c + o + κ) x ∈ genMod w T := hs (dv_unpw (hx.mono (by push_cast; omega)))
  obtain ⟨A, hA, h⟩ := hx'
  choose y hy hy' using fun i => L.dec 0 (A i) (hA i).1 (hA i).2
  refine ⟨fun ij => pw p c • y ij.1 ij.2, fun ij => dvb' c (hy _ _), ?_⟩
  have hsum : ∑ ij : ι × Fin G.J, M.fq p (pw p c • y ij.1 ij.2) *ᵥ
      (pw p o • M.wP p (L.t ij.2)) *ᵥ w ij.1 = pw p (c + o + κ) • ∑ i, A i *ᵥ w i := by
    rw [Fintype.sum_prod_type, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : ∑ j, M.fq p (pw p c • y i j) *ᵥ (pw p o • M.wP p (L.t j)) *ᵥ w i =
        pw p (c + o) • (∑ j, M.fq p (y i j) * M.wP p (L.t j)) *ᵥ w i := by
      rw [sum_mulVec, smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, pw_smul_smul]
    rw [this, hy', smul_mulVec, pw_smul_smul]
  have h2 := dv_pw' (k := c + o + κ) (j := c + o + κ + T) h (by push_cast; omega)
  rwa [smul_sub, pw_unpw, ← hsum] at h2

/-- Filling to precision `m` in one product. -/
theorem fill {s : ℕ} (hw : ∀ i, Dv 0 (w i)) (hs : lat s ≤ genMod w T)
    (hβ : κ + s + 2 ≤ β) (hβm : 2 * β ≤ m) (hT : (m : ℤ) ≤ T)
    {h : Fin G.J → Fin G.R → gen Ω} (hh : ∀ j r, M.Nr p m (h j r) (L.inner β j r))
    (hx : Dv (β + G.R * β + κ + s : ℕ) x) :
    ∃ y : ι × Fin G.J → PVec p M.𝔤.D, (∀ ij, Dv β (y ij)) ∧
      ∀ (k : ι × Fin G.J → gen Ω) (u : ι → gen Ω), (∀ ij, M.Nr p m (k ij) (y ij)) →
        (∀ i, M.IsV p m (w i) (u i)) → M.IsV p m x (fillElt h k u) := by
  have h16 := L.hκ
  set o := G.R * β
  let Z : Fin G.J → PMat p M.n := fun j => (List.ofFn fun r => M.sP p (h j r) - 1).prod
  let W : Fin G.J → PMat p M.n := fun j => pw p o • M.wP p (L.t j)
  have hZW : ∀ j, Dp (o + (β - 1)) (Z j - W j) := fun j =>
    Nr.wprod L.hq (by omega) (by omega) (by omega) (by omega) (hh j) (L.t_int j)
  have hW : ∀ j, Dp o (W j) := fun j => dp_pw' (dp_wP (L.t_int j)) (by omega)
  have hZ : ∀ j, Dp o (Z j) := fun j => ((hZW j).mono (by omega)).of_sub (hW j)
  let Ψ : (ι × Fin G.J → PVec p M.𝔤.D) → PVec p M.n := fun y =>
    ∑ ij, (pexp (M.fq p (y ij)) - 1) *ᵥ Z ij.2 *ᵥ w ij.1
  let Φ : (ι × Fin G.J → PVec p M.𝔤.D) → PVec p M.n := fun y =>
    ∑ ij, M.fq p (y ij) *ᵥ W ij.2 *ᵥ w ij.1
  have hf : ∀ {z : PVec p M.𝔤.D}, Dv β z → Dp β (M.fq p z) := fun hz => dp_fq hz
  have key : ∀ n : ℕ, ∃ y : ι × Fin G.J → PVec p M.𝔤.D, (∀ ij, Dv β (y ij)) ∧
      Dv (β + n + o + κ + s : ℕ) (x - Ψ y) := by
    intro n
    induction n with
    | zero => exact ⟨0, fun _ => Dv.zero _, by simpa [Ψ, Calculus.pexp_zero] using hx⟩
    | succ n ih =>
      obtain ⟨y, hy, hd⟩ := ih
      obtain ⟨z, hz, hz'⟩ := L.lin_gen hs hd
      have hzβ : ∀ ij, Dv β (z ij) := fun ij => (hz ij).mono (by omega)
      refine ⟨y + z, fun ij => (hy ij).add (hzβ ij), ?_⟩
      have h1 : Dv (β + n + o + κ + s + 1 : ℕ) (x - Ψ y - Φ z) :=
        hz'.mono (by push_cast; omega)
      have h2 : Dv (β + n + o + κ + s + 1 : ℕ) (Ψ (y + z) - Ψ y - Φ z) := by
        simp only [Ψ, Φ, ← sum_sub_distrib]
        refine Dv.sum fun ij _ => ?_
        have e1 : (pexp (M.fq p ((y + z) ij)) - 1) *ᵥ Z ij.2 *ᵥ w ij.1 -
            (pexp (M.fq p (y ij)) - 1) *ᵥ Z ij.2 *ᵥ w ij.1 - M.fq p (z ij) *ᵥ W ij.2 *ᵥ w ij.1 =
            ((pexp (M.fq p (y ij + z ij)) - pexp (M.fq p (y ij)) -
              (M.fq p (y ij + z ij) - M.fq p (y ij))) * Z ij.2 +
              M.fq p (z ij) * (Z ij.2 - W ij.2)) *ᵥ w ij.1 := by
          simp only [Pi.add_apply, map_add, mulVec_mulVec, ← sub_mulVec]
          congr 1; noncomm_ring
        rw [e1]
        have hd' : Dp (β + n : ℕ) (M.fq p (y ij + z ij) - M.fq p (y ij)) := by
          rw [map_add, add_sub_cancel_left]; exact dp_fq (hz ij)
        have r1 := Calculus.dp_pexp_sub_rem (by omega) (hf ((hy ij).add (hzβ ij))) (hf (hy ij)) hd'
        exact dv_mv ((r1.mul' (hZ ij.2) (k := (β + n + o + κ + s + 1 : ℕ)) (by push_cast; omega)).add
          ((dp_fq (hz ij)).mul' (hZW ij.2) (by push_cast; omega))) (hw _) (by omega)
      convert (h1.sub h2).mono (j := (β + (n + 1) + o + κ + s : ℕ)) (by omega) using 1
      abel
  obtain ⟨y, hy, hd⟩ := key m
  refine ⟨y, hy, fun k u hk hu => ?_⟩
  refine (IsV.fprod L.hq _ (fun ij : ι × Fin G.J =>
    (M.sP p (k ij) - 1) *ᵥ Z ij.2 *ᵥ w ij.1) fun ij =>
      ((hu ij.1).nest L.hq (h ij.2)).comm L.hq (k ij)).congr L.hq ?_
  refine dv_trans (y := Ψ y) ?_ (dv_symm (hd.mono (by omega)))
  simp only [Ψ, ← sum_sub_distrib]
  refine Dv.sum fun ij _ => ?_
  rw [← sub_mulVec, ← pexp_fx L.hq (hk ij).1, sub_sub_sub_cancel_right]
  have h2 : ∀ {z}, Dv β z → Dp 2 (M.fq p z) := fun hz => (hf hz).mono (by omega)
  exact dv_mv (Calculus.dp_pexp_sub (h2 ((hk ij).dv L.hq (hy ij) (by omega))) (h2 (hy ij))
    (by rw [← map_sub]; exact dp_fq (hk ij).2)) (dv_mv (hZ _) (hw _) (k := 0) (by omega))
    (by omega)

end Loc

theorem le_mul_succ (R β : ℕ) : β ≤ (R + 1) * β := Nat.le_mul_of_pos_left _ (by omega)

namespace Loc
variable (L : Loc G p κ) {γ m e : ℕ} {x : PVec p M.𝔤.D}
include L

/-- The fixed first factors for cleaning. -/
def first (γ : ℕ) (j : Fin G.Jb) : PVec p M.𝔤.D := pw p γ • L.zb j

theorem dv_first (j : Fin G.Jb) : Dv γ (L.first γ j) := dvb' γ (L.zb_int j)

variable (M p) in
/-- `g` is a clean approximation of `x` up to `min e m`. -/
def _root_.Shared.AffModel.Clean (γ m e : ℕ) (x : PVec p M.𝔤.D) (g : gen Ω) : Prop :=
  M.KH p (γ + γ) g ∧ Dv γ (M.vP p g) ∧ Dv (min e m : ℕ) (x - M.xP p g)

theorem clean_one (hx : Dv (γ + γ + κ : ℕ) x) : M.Clean p γ m (γ + γ + κ) x 1 :=
  ⟨Subgroup.one_mem _, by rw [vP_one]; exact Dv.zero _, by
    rw [xP_one, sub_zero]; exact hx.mono (by omega)⟩

/-- One step of cleaning. -/
theorem clean_step {η δ : ℕ} {g : gen Ω} (hγ : 3 * κ + δ ≤ γ) (hγm : γ ≤ m) (hη : γ ≤ η)
    {c : Fin G.Jb → gen Ω} (hc : ∀ j, M.Nr p m (c j) (L.first γ j))
    (hg : M.Clean p γ m (η + γ + κ) x g) :
    ∃ y : Fin G.Jb → PVec p M.𝔤.D, (∀ j, Dv (min η m : ℕ) (y j)) ∧
      ∀ k : Fin G.Jb → gen Ω, (∀ j, M.Nr p m (k j) (y j)) →
        M.Clean p γ m (η + δ + γ + κ) x (g * cleanElt c k) := by
  have h16 := L.hκ
  have hkc : ∀ j, M.KH p γ (c j) := fun j => (hc j).kh L.hq (L.dv_first j) (by omega) hγm
  set η' := min η m
  have hη' : γ ≤ η' := by omega
  -- the output for any choice
  have out : ∀ k : Fin G.Jb → gen Ω, (∀ j, M.KH p η' (k j)) →
      M.KH p (γ + η') (cleanElt c k) ∧ Dv γ (M.vP p (g * cleanElt c k)) ∧
      Dv (γ + γ + (γ + η') - 2 * κ) (M.xP p (g * cleanElt c k) -
        (M.xP p g + M.xP p (cleanElt c k))) := fun k hk => by
    have h1 : M.KH p (γ + η') (cleanElt c k) := prod_mem' fun j => (hkc j).comm L.hq (hk j)
    exact ⟨h1, dv_vP_mul L.hq hg.2.1 (dv_vP_prod L.hq _ fun j =>
      dv_vP_comm L.hq (hkc j) ((hk j).mono L.hq hη')),
      (L.xmul hg.1 h1 (by omega) (by omega)).mono (by push_cast; omega)⟩
  by_cases hdone : m ≤ η + γ + κ
  · refine ⟨0, fun _ => Dv.zero _, fun k hk => ?_⟩
    have hk' : ∀ j, M.KH p m (k j) := fun j => (hk j).kh L.hq (Dv.zero _) (by omega) le_rfl
    obtain ⟨h1, h2, -⟩ := out k fun j => (hk' j).mono L.hq (by omega)
    have h3 : M.KH p (γ + m) (cleanElt c k) := prod_mem' fun j => (hkc j).comm L.hq (hk' j)
    have h4 := (L.xmul hg.1 h3 (by omega) (by omega)).mono (j := m) (by push_cast; omega)
    have h5 : Dv m (M.xP p (cleanElt c k)) := L.dvx' h3 (by omega) (by push_cast; omega)
    refine ⟨mul_mem hg.1 (h1.mono L.hq (by omega)), h2, ?_⟩
    have h6 : Dv m (x - M.xP p g) := hg.2.2.mono (by omega)
    convert ((h6.sub h4).sub h5).mono (j := (min (η + δ + γ + κ) m : ℕ)) (by omega) using 1
    abel
  have hηe : η' = η := by omega
  set r := x - M.xP p g
  have hr : Dv (η + γ + κ : ℕ) r := hg.2.2.mono (by omega)
  obtain ⟨y, hy, hy'⟩ := L.brk_dec 0 _ (dv_unpw0 hr)
  refine ⟨fun j => pw p η • y j, fun j => (dvb' η (hy j)).mono (by omega), fun k hk => ?_⟩
  have hk' : ∀ j, M.KH p η (k j) := fun j => (hk j).kh L.hq (dvb' η (hy j)) (by omega) (by omega)
  obtain ⟨h1, h2, h3⟩ := out k fun j => hηe ▸ hk' j
  rw [hηe] at h1
  obtain ⟨E, hEE⟩ : ∃ E : ℤ, E = (min (η + δ + γ + κ) m : ℕ) := ⟨_, rfl⟩
  have hE : E ≤ m ∧ E ≤ η + δ + γ + κ := by omega

  have hsum : ∑ j, M.brk p (L.first γ j) (pw p η • y j) = r := by
    simp only [first, brk_pw, sum_pw, hy', pw_smul_smul]
    rw [add_comm γ η, pw_unpw]
  have hcc : ∀ j, Dv E (M.xP p ⁅c j, k j⁆ - M.brk p (L.first γ j) (pw p η • y j)) := fun j => by
    refine dv_trans ((L.xcomm' (hkc j) (hk' j) (by omega) (by omega) hη).mono (by omega)) ?_
    exact brk_sub_sub ((hc j).2.mono hE.1) ((hk j).2.mono hE.1) (L.dv_first j)
      ((hk j).dv L.hq (dvb' η (hy j)) (by omega)) (by omega) (by omega)
  have h4 := (L.xprod _ (fun j => (hkc j).comm L.hq (hk' j)) (by omega)).mono (j := E)
    (by push_cast; omega)
  have h5 := Dv.sum (t := univ) fun j _ => hcc j
  rw [sum_sub_distrib, hsum] at h5
  refine ⟨mul_mem hg.1 (h1.mono L.hq (by omega)), h2, ?_⟩
  have h3' : Dv E (M.xP p (g * cleanElt c k) - (M.xP p g + M.xP p (cleanElt c k))) :=
    h3.mono (by omega)
  rw [← hEE]
  convert dv_neg ((h3'.add h4).add h5) using 1
  simp only [r, cleanElt]; abel

end Loc

/-- Greedy approximation in an abstract group. -/
theorem greedy {Γ : Type*} [Group Γ] (Good : ℕ → Γ → Prop) (Y : ℕ → Set Γ)
    (step : ∀ n g, Good n g → ∃ y ∈ Y n, Good (n + 1) (g * y)) (h0 : Good 0 1) (n : ℕ) :
    ∃ f : Fin n → Γ, (∀ i : Fin n, f i ∈ Y i) ∧ Good n (List.ofFn f).prod := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simpa using h0⟩
  | succ n ih =>
    obtain ⟨f, hf, hg⟩ := ih
    obtain ⟨y, hy, hg'⟩ := step n _ hg
    refine ⟨Fin.snoc f y, fun i => ?_, by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]; simpa using hg'⟩
    induction i using Fin.lastCases with
    | last => simpa using hy
    | cast i => simpa using hf i

end

end Shared
