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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.L.Loc
public import DegreeSixKernel.LayerExclusion.L.Fam
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Units of `ℤ_v`, the torus and the model set. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open Matrix
open LayerExclusion.Mod (msg pl redv)

variable {v : Place}

/-! ## Units -/

variable (v) in
/-- Reduction `ℤ_v → ℤ/p^n`. -/
def redHom (n : ℕ) : Ov v →+* ZMod (v.prime ^ n) where
  toFun x := red v n x
  map_one' := red_one n
  map_zero' := red_zero n
  map_mul' x y := red_mul x.2 y.2
  map_add' x y := red_add x.2 y.2

/-- Units of `ℤ_v`. -/
abbrev OU (v : Place) := (Ov v)ˣ

/-- Units modulo `p^n`. -/
abbrev RU (v : Place) (n : ℕ) := (ZMod (v.prime ^ n))ˣ

/-- The model set. -/
abbrev Xi (v : Place) (n : ℕ) := UG (ZMod (v.prime ^ n))

/-- The image of a unit of `ℤ_v`. -/
def uval : OU v →* Kv v := (Ov v).subtype.toMonoidHom.comp (Units.coeHom _)

theorem uval_mem (u : OU v) : uval u ∈ Ov v := (u : Ov v).2

theorem uval_inv (u : OU v) : uval u⁻¹ = (uval u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])

theorem uval_ne (u : OU v) : uval u ≠ 0 := fun h => by
  have := congrArg uval (mul_inv_cancel u)
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem uval_inj : Function.Injective (uval (v := v)) := fun _ _ h => Units.ext (Subtype.ext h)

/-- A unit from an integral element with integral inverse. -/
def mkOU (x : Kv v) (hx : x ∈ Ov v) (hx' : x⁻¹ ∈ Ov v) (h0 : x ≠ 0) : OU v :=
  ⟨⟨x, hx⟩, ⟨x⁻¹, hx'⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩

@[simp] theorem uval_mkOU (x : Kv v) (hx : x ∈ Ov v) (hx' : x⁻¹ ∈ Ov v) (h0 : x ≠ 0) :
    uval (mkOU x hx hx' h0) = x := rfl

/-- Reduction of units. -/
def ru (n : ℕ) : OU v →* RU v n := Units.map (redHom v n).toMonoidHom

theorem ru_val (n : ℕ) (u : OU v) : (ru n u : ZMod (v.prime ^ n)) = red v n (uval u) := rfl

theorem ru_eq_one {n : ℕ} {u : OU v} : ru n u = 1 ↔ Dp v n (uval u - 1) := by
  rw [Units.ext_iff, ru_val, Units.val_one, ← red_one (v := v) n,
    red_eq_iff (uval_mem u) (one_mem _)]

theorem redv_ru {n : ℕ} (hn : 1 ≤ n) (u : OU v) : redv v.prime hn (ru n u) = rd (uval u) :=
  rd_eq_redv hn _ (uval_mem u)

theorem not_dvd_val {n : ℕ} (hn : 1 ≤ n) (u : RU v n) : ¬ v.prime ∣ (u : ZMod (v.prime ^ n)).val :=
  fun h => LayerExclusion.Mod.redv_ne_zero hn u.isUnit (by
    rw [← ZMod.natCast_zmod_val (u : ZMod (v.prime ^ n)), map_natCast,
      ZMod.natCast_eq_zero_iff]; exact h)

/-- A lift of a unit modulo `p^n`. -/
def lu {n : ℕ} (hn : 1 ≤ n) (u : RU v n) : OU v :=
  mkOU ((u : ZMod (v.prime ^ n)).val : Kv v) (natCast_mem _ _) (inv_natCast_mem_Ov (not_dvd_val hn u))
    (natCast_ne_zero' v fun h => not_dvd_val hn u (h ▸ dvd_zero _))

@[simp] theorem ru_lu {n : ℕ} (hn : 1 ≤ n) (u : RU v n) : ru n (lu hn u) = u :=
  Units.ext (red_val _)

/-! ## The torus -/

/-- The plane of an index. -/
def ipl : Ix → Fin 3
  | .inl _ => 0
  | .inr p => pl p.1

/-- The line of an index. -/
def iln : Ix → Bool
  | .inl a => a
  | .inr p => p.2

/-- The other line of the same plane. -/
def swI : Ix → Ix
  | .inl a => .inl (!a)
  | .inr p => .inr (p.1, !p.2)

@[simp] theorem swI_swI (i : Ix) : swI (swI i) = i := by rcases i with a | ⟨p, b⟩ <;> simp [swI]

theorem ipl_swI (i : Ix) : ipl (swI i) = ipl i := by rcases i with a | ⟨p, b⟩ <;> rfl

theorem prod_ix {G : Type*} [CommMonoid G] (f : Fin 3 → Bool → G) :
    ∏ i : Ix, f (ipl i) (iln i) = ∏ k, f k false * f k true := by
  simp [ipl, iln, pl, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_three,
    mul_comm, mul_left_comm, mul_assoc]

/-- The product of the entries. -/
def prodH (ι G : Type*) [Fintype ι] [CommGroup G] : (ι → G) →* G where
  toFun d := ∏ i, d i
  map_one' := by simp
  map_mul' d d' := by simp [Finset.prod_mul_distrib]

/-- The integral diagonal torus. -/
abbrev Tor (v : Place) : Type := (prodH Ix (OU v)).ker

namespace Tor

/-- The entries. -/
def ent (t : Tor v) (i : Ix) : Kv v := uval (t.1 i)

theorem ent_det (t : Tor v) : ∏ i, t.ent i = 1 := by
  have := congrArg uval (show ∏ i, t.1 i = 1 from t.2)
  rwa [map_prod, map_one] at this

variable (v) in
/-- The embedding into `SL₆(ℚ_v)`. -/
def emb : Tor v →* G6 v where
  toFun t := ⟨diagonal t.ent, by rw [det_diagonal, t.ent_det]⟩
  map_one' := sl_ext diagonal_one
  map_mul' t t' := sl_ext (diagonal_mul_diagonal t.ent t'.ent).symm

theorem isDiag (t : Tor v) : IsDg (emb v t) t.ent := rfl

theorem emb_mem_iff (t : Tor v) (n : ℕ) : emb v t ∈ Cg v n ↔ ∀ i, ru n (t.1 i) = 1 :=
  (isDiag_mem_Cg t.isDiag).trans (forall_congr' fun _ => ru_eq_one.symm)

theorem emb_mem (t : Tor v) : emb v t ∈ Cg v 0 :=
  (isDiag_mem_Cg t.isDiag).2 fun i => Dp.zero_iff.2 (sub_mem (uval_mem _) (one_mem _))

/-- The ratios. -/
def rat {R : Type*} [CommRing R] (d : Ix → Rˣ) : UG R := fun a p b => d (.inl a) * (d (.inr (p, b)))⁻¹

/-- The action on the model set. -/
def rr (n : ℕ) : Tor v →* Xi v n where
  toFun t := rat fun i => ru n (t.1 i)
  map_one' := by funext a p b; simp [rat]
  map_mul' s t := by funext a p b; simp [rat, mul_comm, mul_left_comm, mul_assoc]

theorem rr_apply (n : ℕ) (t : Tor v) : rr n t = rat fun i => ru n (t.1 i) := rfl

/-- The element `(d₀, 1/d₀, d₁, 1/d₁, d₂, 1/d₂)`. -/
def ofT (d : Fin 3 → OU v) : Tor v := ⟨fun i => msg (d (ipl i)) (iln i), by
  change ∏ i : Ix, msg (d (ipl i)) (iln i) = 1
  rw [prod_ix fun k b => msg (d k) b]; simp [msg]⟩

theorem ent_ofT (d : Fin 3 → OU v) (i : Ix) :
    (ofT d).ent i = if iln i then (uval (d (ipl i)))⁻¹ else uval (d (ipl i)) := by
  change uval (msg _ _) = _
  cases iln i <;> simp [msg, uval_inv]

theorem rr_ofT (n : ℕ) (d : Fin 3 → OU v) : rr n (ofT d) = tor fun k => ru n (d k) := by
  funext a p b; cases a <;> cases b <;> simp [rr_apply, rat, tor, ofT, ipl, iln, msg]

theorem ofT_mem_iff {n : ℕ} (d : Fin 3 → OU v) :
    emb v (ofT d) ∈ Cg v n ↔ (fun k => ru n (d k)) = 1 := by
  rw [emb_mem_iff]
  have key : ∀ i, ru n ((ofT d).1 i) = 1 ↔ ru n (d (ipl i)) = 1 := fun i => by
    change ru n (msg _ _) = 1 ↔ _
    cases iln i <;> simp [msg]
  simp only [key, funext_iff, Pi.one_apply]
  refine ⟨fun h k => ?_, fun h i => h _⟩
  fin_cases k
  exacts [h (.inl false), h (.inr (false, false)), h (.inr (true, false))]

/-- The element acting by `e k` on the `k`-th plane. -/
def ofE (e : Fin 3 → OU v) (he : e 0 * e 1 * e 2 = 1) : Tor v := ⟨fun i => e (ipl i), by
  change ∏ i : Ix, e (ipl i) = 1
  rw [prod_ix fun k _ => e k, Fin.prod_univ_three]
  calc _ = (e 0 * e 1 * e 2) * (e 0 * e 1 * e 2) := by ac_rfl
    _ = 1 := by rw [he, one_mul]⟩

theorem rr_ofE (n : ℕ) (e : Fin 3 → OU v) (he : e 0 * e 1 * e 2 = 1) :
    rr n (ofE e he) = eps fun k => ru n (e k) := rfl

/-- The element acting by `z²` on the first plane and by `1/z` elsewhere. -/
def ofZ (z : OU v) : Tor v := ⟨Sum.elim (fun _ => z ^ 2) fun _ => z⁻¹, by
  change ∏ i : Ix, Sum.elim (fun _ => z ^ 2) (fun _ => z⁻¹) i = 1
  simp [Fintype.prod_sum_type, Fintype.prod_prod_type]
  rw [← pow_mul, mul_inv_cancel]⟩

theorem rr_ofZ (n : ℕ) (z : OU v) : rr n (ofZ z) = scl (ru n z ^ 3) := by
  funext a p b; simp [rr_apply, rat, ofZ, scl, pow_succ]

end Tor

/-! ## Model points -/

/-- The entry of a model point. -/
def xat {R : Type*} [CommRing R] (x : UG R) (p : Ps) : Rˣ := x p.1 p.2.1 p.2.2

theorem xat_ext {R : Type*} [CommRing R] {x y : UG R} (h : ∀ p, xat x p = xat y p) : x = y :=
  funext fun a => funext fun p => funext fun b => h (a, p, b)

/-- A lift of a model point. -/
def liftX {n : ℕ} (x : Xi v n) : Vc v := fun p => ((xat x p : ZMod (v.prime ^ n)).val : Kv v)

theorem liftX_mem {n : ℕ} (x : Xi v n) (p : Ps) : liftX x p ∈ Ov v := natCast_mem _ _

theorem red_liftX {n : ℕ} (x : Xi v n) (p : Ps) :
    red v n (liftX x p) = (xat x p : ZMod (v.prime ^ n)) := red_val _

/-- `y` reduces to `x`. -/
def Red {n : ℕ} (y : Vc v) (x : Xi v n) : Prop :=
  ∀ p, y p ∈ Ov v ∧ red v n (y p) = (xat x p : ZMod (v.prime ^ n))

theorem red_liftX' {n : ℕ} (x : Xi v n) : Red (liftX x) x := fun p => ⟨liftX_mem x p, red_liftX x p⟩

theorem Red.dp {n : ℕ} {y y' : Vc v} {x : Xi v n} (h : Red y x) (h' : Red y' x) :
    Dp2 n (y - y') := fun p => (red_eq_iff (h p).1 (h' p).1).1 ((h p).2.trans (h' p).2.symm)

theorem Red.eq {n : ℕ} {y y' : Vc v} {x x' : Xi v n} (h : Red y x) (h' : Red y' x')
    (hd : Dp2 n (y - y')) : x = x' := xat_ext fun p => Units.ext (by
  rw [← (h p).2, ← (h' p).2]; exact (red_eq_iff (h p).1 (h' p).1).2 (hd p))

theorem Red.congr {n : ℕ} {y y' : Vc v} {x : Xi v n} (h : Red y x) (hd : Dp2 n (y' - y)) :
    Red y' x := fun p => by
  have hm : y' p ∈ Ov v := by simpa using add_mem (hd p).mem (h p).1
  exact ⟨hm, ((red_eq_iff hm (h p).1).2 (hd p)).trans (h p).2⟩

theorem liftX_eq_iff {n : ℕ} (x y : Xi v n) : Dp2 n (liftX x - liftX y) ↔ x = y :=
  ⟨(red_liftX' x).eq (red_liftX' y), fun h => h ▸ (red_liftX' x).dp (red_liftX' x)⟩

theorem rt_eq (t : Tor v) (p : Ps) : rt t.ent p = uval (t.1 (.inl p.1) * (t.1 (.inr p.2))⁻¹) := by
  rw [map_mul, uval_inv, ← div_eq_mul_inv]; rfl

theorem Red.tor {n : ℕ} {y : Vc v} {x : Xi v n} (h : Red y x) (t : Tor v) :
    Red (sc (rt t.ent) y) (Tor.rr n t * x) := fun p => by
  rw [sc, rt_eq]
  refine ⟨mul_mem (uval_mem _) (h p).1, ?_⟩
  rw [red_mul (uval_mem _) (h p).1, (h p).2, ← ru_val, map_mul, map_inv]; rfl

/-! ## The swap -/

/-- The other position under the swap. -/
def swP (p : Ps) : Ps := (!p.1, p.2.1, !p.2.2)

@[simp] theorem swP_swP (p : Ps) : swP (swP p) = p := by simp [swP]

/-- The matrix with entries `s i` in position `(i, swI i)`. -/
def swM (s : Ix → Kv v) : M6 (Kv v) := Matrix.of fun i j => if j = swI i then s i else 0

theorem swM_mul (s : Ix → Kv v) (A : M6 (Kv v)) (i j : Ix) : (swM s * A) i j = s i * A (swI i) j := by
  simp [Matrix.mul_apply, swM]

theorem mul_swM (s : Ix → Kv v) (A : M6 (Kv v)) (i j : Ix) :
    (A * swM s) i j = A i (swI j) * s (swI j) := by
  have : ∀ k, (j = swI k) ↔ (k = swI j) := fun k => ⟨fun h => by rw [h, swI_swI], fun h => by
    rw [h, swI_swI]⟩
  simp [Matrix.mul_apply, swM, this]

/-- The ratios of the entries of the swap matrix. -/
def kap (s : Ix → OU v) (p : Ps) : OU v := s (.inl p.1) * (s (.inr p.2))⁻¹

/-- The action of the swap on coordinates. -/
def swV (s : Ix → OU v) (x : Vc v) : Vc v := fun p => uval (kap s p) * x (swP p)

/-- The ratios of the entries of the swap matrix, reduced. -/
def kapR (n : ℕ) (s : Ix → OU v) : Xi v n := Tor.rat fun i => ru n (s i)

theorem Red.swp {n : ℕ} {y : Vc v} {x : Xi v n} (h : Red y x) (s : Ix → OU v) :
    Red (swV s y) (swp (kapR n s) x) := fun p => by
  refine ⟨mul_mem (uval_mem _) (h _).1, ?_⟩
  rw [swV, red_mul (uval_mem _) (h _).1, (h _).2, ← ru_val, kap, map_mul, map_inv]; rfl

theorem swM_mul_un (s : Ix → OU v) (x : Vc v) :
    swM (fun i => uval (s i)) * mat (un x) = mat (un (swV s x)) * swM fun i => uval (s i) := by
  rw [mat_un, mat_un, add_mul, mul_add, one_mul, mul_one]
  congr 1
  ext i j
  rw [swM_mul, mul_swM]
  rcases i with a | ⟨p, a⟩ <;> rcases j with b | ⟨q, b⟩ <;>
    simp only [swI, swI_swI, swV, swP, kap, upM_lr, upM_ll, upM_rl, upM_rr, mul_zero, zero_mul,
      map_mul, uval_inv]
  rw [Bool.not_not, mul_right_comm, inv_mul_cancel_right₀ (uval_ne _)]

theorem swM_mul_bb (s : Ix → Kv v) (e : ℕ) : swM s * mat (bb v e) = mat (bb v e) * swM s := by
  rw [show mat (bb v e) = diagonal (bbd v e) from rfl]
  ext i j
  rw [swM_mul, mul_swM]
  by_cases h : j = swI i
  · subst h
    rw [swI_swI, diagonal_apply_eq, diagonal_apply_eq, mul_comm]
    rcases i with a | a <;> rfl
  · have h' : i ≠ swI j := fun e => h (by rw [e, swI_swI])
    rw [diagonal_apply_ne _ (Ne.symm h), diagonal_apply_ne _ h', mul_zero, zero_mul]

/-! ## Conjugations -/

theorem dp2_smul_iff {m n : ℕ} {x : Vc v} : Dp2 (m + n) (pp v m • x) ↔ Dp2 n x :=
  forall_congr' fun _ => Dp.pp_mul

theorem dp2_inv_smul_iff {m n : ℕ} {x : Vc v} : Dp2 n ((pp v m)⁻¹ • x) ↔ Dp2 (m + n) x := by
  rw [← dp2_smul_iff (m := m), smul_smul, mul_inv_cancel₀ (pp_ne m), one_smul]

theorem bb_conj_un (e : ℕ) (x : Vc v) :
    (bb v e)⁻¹ * un x * bb v e = un ((pp v (3 * e))⁻¹ • x) := by
  rw [bb_inv_mul_un, inv_mul_cancel_right]

theorem Tor.commute_bb (t : Tor v) (e : ℕ) : Commute (Tor.emb v t) (bb v e) :=
  isDiag_commute t.isDiag (isDiag_bb e)

theorem Tor.emb_mul_un (t : Tor v) (x : Vc v) :
    Tor.emb v t * un x = un (sc (rt t.ent) x) * Tor.emb v t := isDiag_mul_un t.isDiag x

/-- Conjugating a torus element by `un x * bb^e`. -/
theorem conj_tor_bb (e : ℕ) (t : Tor v) (x : Vc v) :
    (un x * bb v e)⁻¹ * Tor.emb v t * (un x * bb v e) =
      un ((pp v (3 * e))⁻¹ • (sc (rt t.ent) x - x)) * Tor.emb v t := by
  have : (un x * bb v e)⁻¹ * Tor.emb v t * (un x * bb v e) =
      (bb v e)⁻¹ * ((un x)⁻¹ * (Tor.emb v t * un x)) * bb v e := by group
  rw [this, t.emb_mul_un, ← mul_assoc (un x)⁻¹, un_neg_add, ← mul_assoc, bb_inv_mul_un,
    mul_assoc, (t.commute_bb e).eq, ← mul_assoc, inv_mul_cancel_right]

theorem conj_un_bb (e : ℕ) (x y : Vc v) :
    (un x * bb v e)⁻¹ * (un y * bb v e) = un ((pp v (3 * e))⁻¹ • (y - x)) := by
  rw [← bb_conj_un, ← un_neg_add]; group

theorem tor_mul_un_bb (e : ℕ) (t : Tor v) (x : Vc v) :
    Tor.emb v t * (un x * bb v e) = un (sc (rt t.ent) x) * bb v e * Tor.emb v t := by
  rw [← mul_assoc, t.emb_mul_un, mul_assoc, (t.commute_bb e).eq, mul_assoc]

theorem un_eq_pow {N : ℕ} (hN : ¬ v.prime ∣ N) {x : Vc v} (hx : Dp2 0 x) :
    ∃ y, Dp2 0 y ∧ un x = un y ^ N := by
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero _)
  have hinv := inv_natCast_mem_Ov hN
  refine ⟨(N : Kv v)⁻¹ • x, fun p => (hx p).mul_left hinv, ?_⟩
  rw [← un_nsmul, ← Nat.cast_smul_eq_nsmul (Kv v), smul_smul,
    mul_inv_cancel₀ (natCast_ne_zero' v hN0), one_smul]

/-- A signed permutation matrix conjugating one diagonal element to another. -/
theorem exists_perm_conj (τ : Ix ≃ Ix) : ∃ w ∈ Cg v 0, ∀ (g g' : G6 v) (d : Ix → Kv v),
    IsDg g (fun i => d (τ i)) → IsDg g' d → w * g = g' * w := by
  let ε : Ix → Kv v := fun i => if i = .inl false then ((Equiv.Perm.sign τ : ℤ) : Kv v) else 1
  have hε : ∀ i, ε i ∈ Ov v := fun i => by
    simp only [ε]; split_ifs
    exacts [intCast_mem _ _, one_mem _]
  have hdet : ((diagonal ε).submatrix id τ).det = 1 := by
    rw [det_permute', det_diagonal]
    simp only [ε, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  refine ⟨⟨_, hdet⟩, mem_Cg0.2 fun i j => ?_, fun g g' d hg hg' => sl_ext ?_⟩
  · change diagonal ε i (τ j) ∈ _
    rw [diagonal_apply]; split_ifs
    exacts [hε i, zero_mem _]
  · change (diagonal ε).submatrix id τ * mat g = mat g' * (diagonal ε).submatrix id τ
    rw [hg, hg']
    ext i j
    rw [mul_diagonal, diagonal_mul, submatrix_apply, id, diagonal_apply]
    split_ifs with h
    · subst h; exact mul_comm _ _
    · simp

end

end LayerExclusion.L
end
