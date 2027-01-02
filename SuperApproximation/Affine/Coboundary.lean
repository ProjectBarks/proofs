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

public import SuperApproximation.Affine.Chart

/-!
# Cocycles on deep congruence subgroups are approximately coboundaries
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

section Help
variable {p D n : ℕ} [Fact p.Prime] {N : AddSubgroup (PVec p D)} {E : ℤ} {x y : PVec p D}

theorem Ap.zero_iff : Ap N E x 0 ↔ x ∈ N ⊔ lat E := by rw [Ap, sub_zero]
theorem Ap.eq (h : x = y) : Ap N E x y := h ▸ Ap.refl x
theorem Ap.l {x' : PVec p D} (e : x' = x) (h : Ap N E x y) : Ap N E x' y := e ▸ h
theorem Ap.r {y' : PVec p D} (h : Ap N E x y) (e : y = y') : Ap N E x y' := e ▸ h
theorem Ap.smul {r : ℚ_[p]} (hr : Ds 0 r) (h : Ap N E x y) :
    Ap N E (r • x) (r • y) := by
  rw [Ap, ← smul_sub]; exact smul_mem_of_lat (le_sup_right : lat E ≤ N ⊔ lat E) hr h

theorem exists_lift (h : x ∈ N ⊔ lat E) : ∃ w, Dv E w ∧ x - w ∈ N := by
  obtain ⟨y, hy, h⟩ := mem_sup_lat.1 h
  exact ⟨x - y, h, by rwa [sub_sub_cancel]⟩

/-- The linear map with given values on the basis. -/
def linOf (w : Fin D → PVec p n) : PVec p D →ₗ[ℚ_[p]] PVec p n :=
  Fintype.linearCombination ℚ_[p] w

theorem linOf_apply (w : Fin D → PVec p n) (x : PVec p D) :
    linOf w x = ∑ i, x i • w i := Fintype.linearCombination_apply _ _ _

theorem linOf_single (w : Fin D → PVec p n) (i : Fin D) : linOf w (Pi.single i 1) = w i := by
  simp [linOf]

theorem dv_linOf {w : Fin D → PVec p n} {i j k : ℤ} (hw : ∀ a, Dv j (w a)) (hx : Dv i x)
    (hk : k ≤ i + j) : Dv k (linOf w x) := by rw [linOf_apply]; exact Dv.sum fun a _ => dv_smul' (hx a) (hw a) hk

theorem nat_eq_sum (v : Fin D → ℕ) :
    (fun a => (v a : ℚ_[p])) = ∑ i, (v i : ℚ_[p]) • (Pi.single i 1 : PVec p D) :=
  vec_eq_sum _

theorem dv_natv (v : Fin D → ℕ) : Dv 0 (fun a => (v a : ℚ_[p])) := fun a => Ds.nat (v a)

theorem pw_smul_smul {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (a b : ℕ) (x : V) :
    pw p a • pw p b • x = pw p (a + b) • x := by rw [smul_smul, pw_add]

theorem unpw_pw (k : ℕ) (x : PVec p D) : unpw k (pw p k • x) = x := by
  rw [unpw, smul_smul, inv_mul_cancel₀ (pw_ne k), one_smul]

end Help

variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} [hp : Fact p.Prime] {M : AffModel q₀ d Ω}
  {G : Alg M} {κ : ℕ} {L : Loc G p κ} {l m : ℕ} {N : AddSubgroup (PVec p M.n)}
  {c : gen Ω → PVec p M.n}

theorem brk_sub_sub {i j k : ℤ} {x x' y y' : PVec p M.𝔤.D} (hx : Dv k (x - x'))
    (hy : Dv k (y - y')) (hx' : Dv i x') (hy' : Dv j y) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    Dv k (M.brk p x y - M.brk p x' y') := by
  have : M.brk p x y - M.brk p x' y' = M.brk p (x - x') y + M.brk p x' (y - y') := by
    simp only [brk, map_sub, sub_mulVec, mulVec_sub]; abel
  rw [this]
  exact ((dv_brk hx hy').mono (by omega)).add ((dv_brk hx' hy).mono (by omega))

theorem brk_pw (a b : ℕ) (x y : PVec p M.𝔤.D) :
    M.brk p (pw p a • x) (pw p b • y) = pw p (a + b) • M.brk p x y := by
  simp only [brk, map_smul, smul_mulVec, mulVec_smul, smul_smul, pw_add, mul_comm]

theorem dv_brk0 {x y : PVec p M.𝔤.D} (hx : Dv 0 x) (hy : Dv 0 y) : Dv 0 (M.brk p x y) :=
  (dv_brk hx hy).mono (by omega)

/-- The parameters of the cocycle lemma. -/
structure CobP (κ l m b : ℕ) : Prop where
  hκ : 16 ≤ κ
  hl : 4 * κ ≤ l
  hb : l ≤ b
  hb' : 8 * κ ≤ b
  hm : 3 * b ≤ m

/-- The error level. -/
def cobE (κ l b : ℕ) : ℤ := 3 * b - l - 4 * κ

namespace Chart
variable (C : Chart L l m) {x y z : PVec p M.𝔤.D} {a b : ℕ} {g h : gen Ω}

theorem Rep.dv (hg : C.Rep g x) (hx : Dv a x) (ha : a ≤ m) : Dv a (M.xP p g) :=
  dv_of_sub (hg.2.mono (by exact_mod_cast ha)) hx

theorem Rep.rem (hg : C.Rep g x) (hx : Dv a x) (ha : l ≤ a) {k : ℤ} (hk : k ≤ 2 * a - κ)
    (hk' : k ≤ m) (ha' : a ≤ m) : Dp k (M.sP p g - 1 - M.fq p x) := by
  have h1 := (L.rem (hg.kh C hx ha ha') (by have := C.hl; omega)).mono hk
  have h2 := (dp_fq (M := M) hg.2).mono hk'
  rw [map_sub] at h2
  simpa using h1.add h2

theorem Rep.near' {e : ℕ} (hg : C.Rep g x) (hh : C.Rep h y) (hd : Dv e (y - x)) (he : e ≤ m) :
    Dv e (M.xP p h - M.xP p g) :=
  dv_trans (dv_trans (hh.2.mono (by exact_mod_cast he)) hd)
    (dv_symm (hg.2.mono (by exact_mod_cast he)))

theorem rep' (hx : Dv a x) (ha : l ≤ a) : C.Rep (C.ex x) x := C.rep (hx.mono (by exact_mod_cast ha))

/-- The element with logarithm `p ^ a z`. -/
def at' (a : ℕ) (z : PVec p M.𝔤.D) : gen Ω := C.ex (pw p a • z)

end Chart

namespace CChart
variable {C : Chart L l m} (K : CChart C N c) {x y z : PVec p M.𝔤.D} {a b : ℕ} {g h : gen Ω}
  {E : ℤ}
include K

theorem dep (ha : l ≤ a) (ha' : a ≤ m) (hg : C.Rep g x) (hx : Dv a x) (hE : E ≤ a - l) :
    c g ∈ N ⊔ lat E := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha
  exact sup_mono' (K.depth t ha' hg hx) (by push_cast at hE; omega)

theorem near (e : ℕ) (he : l + κ ≤ e) (he' : e ≤ m) (hg : g ∈ C.H) (hh : h ∈ C.H)
    (hd : Dv e (M.xP p h - M.xP p g)) (hE : E ≤ e - l - κ) : Ap N E (c h) (c g) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
  exact (K.cont hg hh hd fun k hk hke => K.depth' he' hk hke).mono (by push_cast at hE; omega)

end CChart


/-- Setting of the cocycle lemma. -/
structure CobX {L : Loc G p κ} {l m : ℕ} (C : Chart L l m) (N : AddSubgroup (PVec p M.n))
    (c : gen Ω → PVec p M.n) (b : ℕ) : Prop where
  K : CChart C N c
  P : CobP κ l m b

namespace CobX
variable {C : Chart L l m} {b : ℕ} (X : CobX C N c b) {x y z : PVec p M.𝔤.D} {a : ℕ}
  {g h : gen Ω}

theorem dvb (a : ℕ) (hz : Dv 0 z) : Dv a (pw p a • z) := dv_pw' hz (by omega)

include X

theorem ar : 16 ≤ κ ∧ 4 * κ ≤ l ∧ l ≤ b ∧ 8 * κ ≤ b ∧ 3 * b ≤ m ∧
    cobE κ l b = 3 * b - l - 4 * κ := ⟨X.P.hκ, X.P.hl, X.P.hb, X.P.hb', X.P.hm, rfl⟩

theorem rep (ha : b ≤ a) (hz : Dv 0 z) : C.Rep (C.at' a z) (pw p a • z) :=
  C.rep' (dvb a hz) (X.P.hb.trans ha)

theorem kh (ha : b ≤ a) (ha' : a ≤ 3 * b) (hz : Dv 0 z) : M.KH p a (C.at' a z) :=
  (X.rep ha hz).kh C (dvb a hz) (X.P.hb.trans ha) (ha'.trans X.P.hm)

theorem near {e : ℕ} (hg : C.Rep g x) (hh : C.Rep h y) (hd : Dv e (y - x))
    (he : 3 * b ≤ e + 2 * κ) : Ap N (cobE κ l b) (c h) (c g) := by
  have := X.ar
  exact X.K.near (3 * b - 2 * κ) (by omega) (by omega) hg.1 hh.1
    (hg.near' C hh (hd.mono (by omega)) (by omega)) (by omega)

theorem dep1 (hz : Dv 0 z) : c (C.at' b z) ∈ N ⊔ lat (b - l) := by
  have := X.ar
  exact X.K.dep (by omega) (by omega) (X.rep le_rfl hz) (dvb b hz) le_rfl

theorem dep2 (hz : Dv 0 z) : c (C.at' (b + b) z) ∈ N ⊔ lat (2 * b - l) := by
  have := X.ar
  exact X.K.dep (by omega) (by omega) (X.rep (by omega) hz) (dvb _ hz) (by push_cast; omega)

theorem rem1 (hz : Dv 0 z) :
    Dp (2 * b - κ) (M.sP p (C.at' b z) - 1 - pw p b • M.fq p z) := by
  have := X.ar
  rw [← map_smul]
  exact (X.rep le_rfl hz).rem C (dvb b hz) (by omega) le_rfl (by omega) (by omega)

theorem rem2 (hz : Dv 0 z) :
    Dp (3 * b) (M.sP p (C.at' (b + b) z) - 1 - pw p (b + b) • M.fq p z) := by
  have := X.ar
  rw [← map_smul]
  exact (X.rep (by omega) hz).rem C (dvb _ hz) (by omega) (by push_cast; omega) (by omega)
    (by omega)

theorem swap1 {A B : PMat p M.n} (hA : A ∈ M.envP p) (hB : B ∈ M.envP p)
    (hAB : Dp (2 * b - κ) (A - B)) (hz : Dv 0 z) :
    Ap N (cobE κ l b) (A *ᵥ c (C.at' b z)) (B *ᵥ c (C.at' b z)) := by
  have := X.ar
  exact X.K.st.swap (sub_mem hA hB) (by omega) hAB (X.dep1 hz) (by omega)

theorem swap2 {A B : PMat p M.n} (hA : A ∈ M.envP p) (hB : B ∈ M.envP p)
    (hAB : Dp (b + b : ℕ) (A - B)) (hz : Dv 0 z) :
    Ap N (cobE κ l b) (A *ᵥ c (C.at' (b + b) z)) (B *ᵥ c (C.at' (b + b) z)) := by
  have := X.ar
  exact X.K.st.swap (sub_mem hA hB) (by omega) hAB (X.dep2 hz) (by push_cast; omega)

/-- Homogeneity between depths `b` and `2b`. -/
theorem hom (hz : Dv 0 z) :
    Ap N (cobE κ l b) (c (C.at' (b + b) z)) (pw p b • c (C.at' b z)) := by
  have := X.ar
  have r1 := X.rep le_rfl hz
  have r2 := r1.pow C b
  rw [pw_smul_smul] at r2
  exact (Ap.of (X.K.eq_of (X.rep (by omega) hz) r2)).trans
    (X.K.pow' r1.1 (by omega) (X.kh le_rfl (by omega) hz) b (X.dep1 hz) (by omega) (by omega))

theorem add (hz : Dv 0 z) (hy : Dv 0 y) :
    Ap N (cobE κ l b) (c (C.at' (b + b) (z + y)))
      (c (C.at' (b + b) z) + c (C.at' (b + b) y)) := by
  have := X.ar
  have r1 := X.rep (a := b + b) (by omega) hz
  have r2 := X.rep (a := b + b) (by omega) hy
  have r3 := X.rep (a := b + b) (by omega) (hz.add hy)
  have k1 := X.kh (a := b + b) (by omega) (by omega) hz
  have k2 := X.kh (a := b + b) (by omega) (by omega) hy
  have hd := L.xmul k1 k2 (by omega) (by omega)
  have h1 := X.near (e := 3 * b) (Chart.Rep.self C (mul_mem r1.1 r2.1)) r3 (by
    rw [smul_add]
    have := (r1.2.add r2.2).mono (j := (3 * b : ℕ)) (by omega)
    rw [sub_add_sub_comm] at this
    exact dv_symm (dv_trans (hd.mono (by push_cast; omega)) this)) (by omega)
  have h2 := X.swap2 (envP_sP _) envP_one (k1.S L.hq) hy
  rw [one_mulVec] at h2
  exact h1.trans ((Ap.of (X.K.coc _ r1.1 _ r2.1)).trans ((Ap.refl _).add h2))

theorem nsmul (hz : Dv 0 z) (n : ℕ) :
    Ap N (cobE κ l b) (c (C.at' (b + b) ((n : ℚ_[p]) • z))) (n • c (C.at' (b + b) z)) := by
  have := X.ar
  have r1 := X.rep (a := b + b) (by omega) hz
  have r2 := r1.npow C n
  rw [smul_comm] at r2
  have k1 := X.kh (a := b + b) (by omega) (by omega) hz
  have e : (∑ i ∈ range n, M.sP p (C.at' (b + b) z) ^ i) - (n : ℚ_[p]) • 1 =
      ∑ i ∈ range n, (M.sP p (C.at' (b + b) z ^ i) - 1) := by
    simp [sum_sub_distrib, Nat.cast_smul_eq_nsmul]
  have h2 := X.swap2 (A := ∑ i ∈ range n, M.sP p (C.at' (b + b) z) ^ i) (B := (n : ℚ_[p]) • 1)
    (Submodule.sum_mem _ fun i _ => by rw [← map_pow]; exact envP_sP _)
    (Submodule.smul_mem _ _ envP_one)
    (by rw [e]; exact Dp.sum fun i _ => KH.S L.hq (pow_mem k1 i)) hz
  rw [smul_mulVec, one_mulVec, Nat.cast_smul_eq_nsmul] at h2
  exact (Ap.of (X.K.eq_of (X.rep (by omega) (dv_nat hz n)) r2)).trans
    ((Ap.of (X.K.coc.pow X.K.st L.hq r1.1 n)).trans h2)

theorem sum {ι : Type*} (s : Finset ι) (f : ι → PVec p M.𝔤.D) (hf : ∀ i, Dv 0 (f i)) :
    Ap N (cobE κ l b) (c (C.at' (b + b) (∑ i ∈ s, f i)))
      (∑ i ∈ s, c (C.at' (b + b) (f i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, Ap.zero_iff]
    have := X.ar
    exact X.K.dep (a := 3 * b) (by omega) (by omega) (X.rep (by omega) (Dv.zero 0))
      (by rw [smul_zero]; exact Dv.zero _) (by push_cast; omega)
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (X.add (hf i) (Dv.sum fun j _ => hf j)).trans ((Ap.refl _).add ih)

/-- The derivation identity. -/
theorem der (hz : Dv 0 z) (hy : Dv 0 y) :
    Ap N (cobE κ l b) (c (C.at' (b + b) (M.brk p z y)))
      (M.fq p z *ᵥ c (C.at' (b + b) y) - M.fq p y *ᵥ c (C.at' (b + b) z)) := by
  have := X.ar
  set g := C.at' b z
  set h := C.at' b y
  have r1 : C.Rep g (pw p b • z) := X.rep le_rfl hz
  have r2 : C.Rep h (pw p b • y) := X.rep le_rfl hy
  have k1 : M.KH p b g := X.kh le_rfl (by omega) hz
  have k2 : M.KH p b h := X.kh le_rfl (by omega) hy
  have kc := k1.comm L.hq k2
  have hc := comm_mem' r1.1 r2.1
  have hd : Dv (3 * b - 2 * κ : ℕ) (M.xP p ⁅g, h⁆ - pw p (b + b) • M.brk p z y) := by
    rw [← brk_pw]
    refine dv_trans ((L.xcomm k1 k2 (by omega)).mono (by omega)) ?_
    exact brk_sub_sub (r1.2.mono (by omega)) (r2.2.mono (by omega)) (dvb b hz)
      (r2.dv C (dvb b hy) (by omega)) (by omega) (by omega)
  have h0 := X.near (e := 3 * b - 2 * κ) (Chart.Rep.self C hc)
    (X.rep (by omega) (dv_brk0 hz hy)) (dv_symm hd) (by omega)
  have hcj : Dp (b + b : ℕ) (M.sP p (g * h * g⁻¹) - M.sP p h) := by
    have : M.sP p (g * h * g⁻¹) - M.sP p h = (M.sP p ⁅g, h⁆ - 1) * M.sP p h := by
      rw [sub_mul, one_mul, ← map_mul, commutatorElement_def, inv_mul_cancel_right]
    rw [this]; exact (kc.S L.hq).mul' (dp_sP L.hq h) (by omega)
  have o1 : Dp (2 * b - κ) ((1 - M.sP p (g * h * g⁻¹)) - -(pw p b • M.fq p y)) := by
    convert ((hcj.mono (by push_cast; omega)).add (X.rem1 hy)).neg using 1; abel
  have o2 : Dp (2 * b - κ) ((M.sP p g - M.sP p ⁅g, h⁆) - pw p b • M.fq p z) := by
    convert (X.rem1 hz).sub ((kc.S L.hq).mono (by push_cast; omega)) using 1; abel
  have t1 := X.swap1 (sub_mem envP_one (envP_sP _))
    (neg_mem (Submodule.smul_mem _ _ (envP_fq y))) o1 hz
  have t2 := X.swap1 (sub_mem (envP_sP _) (envP_sP _))
    (Submodule.smul_mem _ _ (envP_fq z)) o2 hy
  rw [neg_mulVec, smul_mulVec, ← mulVec_smul] at t1
  rw [smul_mulVec, ← mulVec_smul] at t2
  refine h0.trans ((Ap.of (X.K.coc.comm X.K.st L.hq r1.1 r2.1)).trans
    (((t1.trans (X.K.st.apf hy (X.hom hz).symm).neg).add
      (t2.trans (X.K.st.apf hz (X.hom hy).symm))).r (by abel)))

end CobX

namespace CobX
variable {C : Chart L l m} {b : ℕ} (X : CobX C N c b) {x y z : PVec p M.𝔤.D} {a : ℕ}
  {g h : gen Ω}
include X

/-- Linearization. -/
theorem lin : ∃ w : Fin M.𝔤.D → PVec p M.n, (∀ i, Dv (2 * b - l) (w i)) ∧
    ∀ z, Dv 0 z → Ap N (cobE κ l b) (c (C.at' (b + b) z)) (linOf w z) := by
  have := X.ar
  choose w hw hw' using fun i => exists_lift (X.dep2 (dv_single i))
  refine ⟨w, hw, fun z hz => ?_⟩
  obtain ⟨v, hv⟩ := exists_nat_dv hz b
  have hv0 := dv_natv (p := p) v
  have h1 : Ap N (cobE κ l b) (c (C.at' (b + b) z))
      (c (C.at' (b + b) fun a => (v a : ℚ_[p]))) :=
    X.near (e := 3 * b) (X.rep (by omega) hv0) (X.rep (by omega) hz)
      (by rw [← smul_sub]; exact dv_pw' hv (by push_cast; omega)) (by omega)
  have h2 : Ap N (cobE κ l b) (c (C.at' (b + b) fun a => (v a : ℚ_[p])))
      (linOf w fun a => (v a : ℚ_[p])) := by
    rw [linOf_apply]
    refine (Ap.l (congrArg (fun z => c (C.at' (b + b) z)) (nat_eq_sum v))
      (X.sum univ _ fun i => dv_nat (dv_single i) (v i))).trans (Ap.sum fun i _ => ?_)
    rw [Nat.cast_smul_eq_nsmul]
    exact (X.nsmul (dv_single i) _).trans ((Ap.of (hw' i)).nsmul _)
  refine h1.trans (h2.trans (Ap.of' ?_))
  rw [← map_sub]
  exact dv_linOf hw (dv_symm hv) (by omega)

/-- Contraction. -/
theorem contr : ∃ w : PVec p M.n, Dv (2 * b - l) w ∧ ∀ z, Dv 0 z →
    Ap N (cobE κ l b) (pw p κ • c (C.at' (b + b) z)) (M.fq p z *ᵥ w) := by
  obtain ⟨v, hv, hΔ⟩ := X.lin
  set Δ := linOf v
  let w := ∑ i, M.fq p (Pi.single i 1) *ᵥ Δ (L.Y i)
  have hw : Dv (2 * b - l) w := Dv.sum fun i _ =>
    dv_mv (dp_fq (dv_single i)) (dv_linOf hv (L.Y_int i) (k := 2 * b - l) (by omega)) (by omega)
  refine ⟨L.Ci *ᵥ w, dv_mv L.Ci_int hw (by omega), fun z hz => ?_⟩
  have hd : ∀ i, Ap N (cobE κ l b) (Δ (M.brk p z (L.Y i)) - M.fq p z *ᵥ Δ (L.Y i) +
      M.fq p (L.Y i) *ᵥ Δ z) 0 := fun i => by
    have hY := L.Y_int i
    have := (hΔ _ (dv_brk0 hz hY)).symm.trans ((X.der hz hY).trans
      ((X.K.st.apf hz (hΔ _ hY)).sub (X.K.st.apf hY (hΔ _ hz))))
    exact this.congr (by abel)
  have h1 : Ap N (cobE κ l b) (L.Cas *ᵥ Δ z) (M.fq p z *ᵥ w) := by
    rw [Ap, Loc.Cas, L.contract Δ z]
    exact sum_mem fun i _ => Ap.zero_iff.1 (((X.K.st.apf (dv_single i) (hd i))).r (mulVec_zero _))
  have h2 := X.K.st.ap0 L.Ci_mem L.Ci_int h1
  rw [L.Ci_Cas, mulVec_mulVec, L.Ci_comm, ← mulVec_mulVec] at h2
  exact ((hΔ z hz).pw κ (by omega)).trans h2

end CobX

/-- The scaled error cocycle. -/
def errC (c : gen Ω → PVec p M.n) (k : ℕ) (w : PVec p M.n) (g : gen Ω) : PVec p M.n :=
  pw p k • c g - cob w g

namespace CobX
variable {C : Chart L l m} {b : ℕ} (X : CobX C N c b) {x y z : PVec p M.𝔤.D} {a : ℕ}
  {g h : gen Ω} {w : PVec p M.n}
include X

theorem err_coc (w : PVec p M.n) : M.Coc p C.H N (errC c (b + b + κ) w) :=
  (X.K.coc.smul _).sub_cob w

theorem err_bd (hw : Dv (2 * b - l) w) (hg : g ∈ C.H) :
    errC c (b + b + κ) w g ∈ N ⊔ lat (2 * b) := by
  have := X.ar
  exact sub_mem (sup_mono' (pw_mem_sup _ (X.K.bd g hg)) (by push_cast; omega))
    (lat_mem_sup (dv_mv ((C.le g hg).S L.hq) hw (by omega)))

variable (hw : Dv (2 * b - l) w)
  (hw' : ∀ z, Dv 0 z → Ap N (cobE κ l b) (pw p κ • c (C.at' (b + b) z)) (M.fq p z *ᵥ w))
include hw hw'

theorem err_deep (hg : g ∈ C.H) (hx : Dv (b + b : ℕ) (M.xP p g)) :
    errC c (b + b + κ) w g ∈ N ⊔ lat (2 * b + cobE κ l b) := by
  have := X.ar
  set z := unpw (b + b) (M.xP p g)
  have hz : Dv 0 z := dv_unpw (by simpa using hx)
  have r0 : C.Rep g (pw p (b + b) • z) := by rw [pw_unpw]; exact Chart.Rep.self C hg
  have r1 := X.rep (a := b + b) (by omega) hz
  have h1 : Ap N (2 * b + cobE κ l b) (pw p (b + b + κ) • c g)
      (pw p (b + b) • M.fq p z *ᵥ w) := by
    rw [pw_add, mul_smul]
    exact (((Ap.of (E := cobE κ l b) (X.K.eq_of r0 r1)).pw κ (E' := cobE κ l b)
      (by omega)).trans (hw' z hz)).pw _ (by push_cast; omega)
  have h2 : Dv (2 * b + cobE κ l b) ((M.sP p g - 1 - pw p (b + b) • M.fq p z) *ᵥ w) := by
    have := r0.rem C (dvb _ hz) (by omega) (k := 3 * b) (by push_cast; omega) (by omega)
      (by omega)
    rw [map_smul] at this
    exact dv_mv this hw (by omega)
  rw [sub_mulVec, smul_mulVec] at h2
  exact Ap.zero_iff.1 ((h1.trans (Ap.of' h2).symm).congr (sub_zero _).symm)

theorem transfer (hg : g ∈ C.H) :
    pw p (b + b + κ) • errC c (b + b + κ) w g ∈ N ⊔ lat (2 * b + cobE κ l b) := by
  have := X.ar
  set e := errC c (b + b + κ) w g
  have he := X.err_coc w
  have key : ∀ i, pw p (b + b) • M.fq p (L.Y i) *ᵥ e ∈ N ⊔ lat (2 * b + cobE κ l b) := by
    intro i
    have hY := L.Y_int i
    set k := C.at' (b + b) (L.Y i)
    have rk : C.Rep k (pw p (b + b) • L.Y i) := X.rep (by omega) hY
    set h := g⁻¹ * k * g⁻¹⁻¹
    have hh : h ∈ C.H := mul_mem (mul_mem (inv_mem hg) rk.1) (inv_mem (inv_mem hg))
    have hk : g * h * g⁻¹ = k := by simp only [h]; group
    have xk := rk.dv C (dvb _ hY) (by omega)
    have xh : Dv (b + b : ℕ) (M.xP p h) := by
      rw [xP_conj L.hq (C.k16 rk.1)]; exact dv_mv (dp_gP L.hq _) xk (by omega)
    have kh : M.KH p (b + b) h := L.kh (C.k16 hh) (by omega) xh
    have kc := (C.le g hg).comm L.hq kh
    have xc : Dv (b + b : ℕ) (M.xP p ⁅g, h⁆) := L.dvx' kc (by omega) (by push_cast; omega)
    have h0 := he.comm X.K.st L.hq hg hh
    rw [hk] at h0
    have m1 := X.err_deep hw hw' (comm_mem' hg hh) xc
    have m2 := X.K.st.mv (sub_mem (envP_sP g) (envP_sP ⁅g, h⁆)) le_rfl
      ((dp_sP L.hq g).sub (dp_sP L.hq _)) (X.err_deep hw hw' hh xh)
      (k := 2 * b + cobE κ l b) (by omega)
    have m3 : (1 - M.sP p k) *ᵥ e ∈ N ⊔ lat (2 * b + cobE κ l b) := by
      convert sub_mem (sub_mem m1 (mem_sup_l h0)) m2 using 1; abel
    have m4 : (M.sP p k - 1) *ᵥ e ∈ N ⊔ lat (2 * b + cobE κ l b) := by
      convert neg_mem m3 using 1; rw [← neg_mulVec, neg_sub]
    have := X.K.st.swap (E := 2 * b + cobE κ l b)
      (sub_mem (envP_sub1 k) (Submodule.smul_mem _ _ (envP_fq _))) (by omega) (X.rem2 hY)
      (X.err_bd hw hg) (by omega)
    rw [smul_mulVec] at this
    exact this.mem' m4
  have h1 : pw p (b + b) • L.Cas *ᵥ e ∈ N ⊔ lat (2 * b + cobE κ l b) := by
    rw [Loc.Cas, sum_mulVec, smul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mulVec_mulVec, ← mulVec_smul]
    exact X.K.st.mv (envP_fq _) le_rfl (dp_fq (dv_single i)) (key i) (by omega)
  have h2 := X.K.st.mv L.Ci_mem le_rfl L.Ci_int h1 (k := 2 * b + cobE κ l b) (by omega)
  rwa [mulVec_smul, L.Ci_Cas, smul_smul, ← pw_add] at h2

end CobX

/-- A cocycle on a deep congruence subgroup is approximately a
coboundary. -/
theorem CChart.exists_cob {C : Chart L l m} (K : CChart C N c) (b : ℕ) (hb : l ≤ b)
    (hb' : 8 * κ ≤ b) (hm : 3 * b ≤ m) :
    ∃ u : PVec p M.n, Dv (-l - κ) u ∧ ∀ g ∈ C.H,
      pw p (4 * b + 2 * κ) • (c g - cob u g) ∈ N ⊔ lat (5 * b - l - 4 * κ) := by
  have X : CobX C N c b := ⟨K, L.hκ, C.hl, hb, hb', hm⟩
  have := X.ar
  obtain ⟨w, hw, hw'⟩ := X.contr
  refine ⟨unpw (b + b + κ) w, dv_unpw (hw.mono (by push_cast; omega)), fun g hg => ?_⟩
  have := X.transfer hw hw' hg
  have e : pw p (4 * b + 2 * κ) • (c g - cob (unpw (b + b + κ) w) g) =
      pw p (b + b + κ) • errC c (b + b + κ) w g := by
    rw [show 4 * b + 2 * κ = b + b + κ + (b + b + κ) by omega, ← pw_smul_smul]
    rw [errC, cob, cob, smul_sub, ← mulVec_smul, pw_unpw]
  rw [e]
  exact sup_mono' this (by omega)

end

end Shared
