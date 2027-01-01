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
public import DegreeSixKernel.LayerExclusion.AB.Rank
public import DegreeSixKernel.LayerExclusion.AB.Aug
public import DegreeSixKernel.LayerExclusion.L.Site
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Lemma 23 in a representation of a group containing lifts of `K_v`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.AB

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open LayerExclusion.L Module Finset
open Matrix (single single_apply)

variable {v : Place} {N : ℕ}

/-! ## Reduction of coordinates -/

/-- Reduction of coordinates modulo `p^N`. -/
def redV (N : ℕ) (x : Vc v) : UV v N := fun p => red v N (x p)

/-- A lift of reduced coordinates. -/
def liftV (x : UV v N) : Vc v := fun p => ((x p).val : Kv v)

theorem liftV_dp (x : UV v N) : Dp2 0 (liftV x) := fun _ => Dp.zero_iff.2 (natCast_mem _ _)

@[simp] theorem redV_liftV (x : UV v N) : redV N (liftV x) = x := funext fun _ => red_val _

theorem redV_add {x y : Vc v} (hx : Dp2 0 x) (hy : Dp2 0 y) :
    redV N (x + y) = redV N x + redV N y := funext fun p => red_add (hx p).mem (hy p).mem

theorem redV_zero : redV N (0 : Vc v) = 0 := funext fun _ => red_zero _

theorem redV_eq_iff {x y : Vc v} (hx : Dp2 0 x) (hy : Dp2 0 y) :
    redV N x = redV N y ↔ Dp2 N (x - y) :=
  funext_iff.trans (forall_congr' fun p => red_eq_iff (hx p).mem (hy p).mem)

theorem redV_eq_zero {x : Vc v} (hx : Dp2 0 x) : redV N x = 0 ↔ Dp2 N x :=
  funext_iff.trans (forall_congr' fun p => red_eq_zero_iff (hx p).mem)

theorem dp2_zero (n : ℕ) : Dp2 n (0 : Vc v) := fun _ => Dp.zero n
theorem dp2_add {n : ℕ} {x y : Vc v} (hx : Dp2 n x) (hy : Dp2 n y) : Dp2 n (x + y) :=
  fun p => (hx p).add (hy p)
theorem dp2_neg {n : ℕ} {x : Vc v} (hx : Dp2 n x) : Dp2 n (-x) := fun p => (hx p).neg
theorem dp2_zero_of {n : ℕ} {x : Vc v} (hx : Dp2 n x) : Dp2 0 x := hx.mono (Nat.zero_le _)

theorem dp2_tor {n : ℕ} (t : Tor v) {x : Vc v} (hx : Dp2 n x) : Dp2 n (sc (rt t.ent) x) :=
  fun p => by rw [sc, rt_eq]; exact (hx p).mul_left (uval_mem _)

theorem redV_tor (t : Tor v) {x : Vc v} (hx : Dp2 0 x) :
    redV N (sc (rt t.ent) x) = mulH (Tor.rr N t) (redV N x) := funext fun p => by
  rw [mulH_apply, redV, redV, sc, rt_eq, red_mul (uval_mem _) (hx p).mem, ← ru_val, map_mul,
    map_inv]; rfl

theorem dp2_swV {n : ℕ} (s : Ix → OU v) {x : Vc v} (hx : Dp2 n x) : Dp2 n (swV s x) :=
  fun _ => (hx _).mul_left (uval_mem _)

theorem redV_swV (s : Ix → OU v) {x : Vc v} (hx : Dp2 0 x) :
    redV N (swV s x) = swH (kapR N s) (redV N x) := funext fun p => by
  rw [swH_apply, redV, redV, swV, red_mul (uval_mem _) (hx _).mem, ← ru_val, kap, map_mul,
    map_inv]; rfl

theorem sc_inv_sc (t : Tor v) (x : Vc v) : sc (rt t.ent) (sc (rt (t⁻¹).ent) x) = x := by
  funext p
  rw [sc, sc, rt_eq, rt_eq, ← mul_assoc, ← map_mul, ← mul_mul_mul_comm, ← mul_inv]
  simp

/-! ## Shears -/

theorem shear_dp {n : ℕ} {P : Prop} [Decidable P] {a c : Kv v} (ha : Dp v n a) (hc : c ∈ Ov v) :
    Dp v n (if P then a * c else 0) := by
  split_ifs
  exacts [ha.mul_right hc, Dp.zero n]

theorem dp2_colS {n : ℕ} (i j : Cl) {c : Kv v} (hc : c ∈ Ov v) {x : Vc v} (hx : Dp2 n x) :
    Dp2 n (colS i j c x) := dp2_add hx fun p => shear_dp (hx _) hc

theorem dp2_rowS {n : ℕ} (a : Bool) {c : Kv v} (hc : c ∈ Ov v) {x : Vc v} (hx : Dp2 n x) :
    Dp2 n (rowS a c x) := dp2_add hx fun p => shear_dp (hx _) hc

theorem red_shear {P : Prop} [Decidable P] {a b c : Kv v} (ha : a ∈ Ov v) (hb : b ∈ Ov v)
    (hc : c ∈ Ov v) : red v N (a + if P then b * c else 0) =
      red v N a + if P then red v N b * red v N c else 0 := by
  split_ifs
  · rw [red_add ha (mul_mem hb hc), red_mul hb hc]
  · rw [add_zero, add_zero]

theorem redV_colS (i j : Cl) {c : Kv v} (hc : c ∈ Ov v) {x : Vc v} (hx : Dp2 0 x) :
    redV N (colS i j c x) = colS i j (red v N c) (redV N x) := funext fun p =>
  red_shear (hx p).mem (hx _).mem hc

theorem redV_rowS (a : Bool) {c : Kv v} (hc : c ∈ Ov v) {x : Vc v} (hx : Dp2 0 x) :
    redV N (rowS a c x) = rowS a (red v N c) (redV N x) := funext fun p =>
  red_shear (hx p).mem (hx _).mem hc

theorem colS_neg {R : Type*} [CommRing R] {i j : Cl} (hij : i ≠ j) (l : R) (x : Ps → R) :
    colS i j (-l) (colS i j l x) = x := by
  funext p; simp only [colS, Pi.add_apply, hij, if_false]; split_ifs <;> ring

theorem rowS_neg {R : Type*} [CommRing R] (a : Bool) (l : R) (x : Ps → R) :
    rowS a (-l) (rowS a l x) = x := by
  funext p
  have : ((!a) = a) = False := by simp
  simp only [rowS, Pi.add_apply, this, if_false]; split_ifs <;> ring

/-- A column operation. -/
def tvc {i j : Cl} (hij : i ≠ j) (c : Kv v) : G6 v :=
  tv (fun e => hij (Sum.inr_injective e) : (Sum.inr i : Ix) ≠ Sum.inr j) c

/-- A row operation. -/
def tvr (a : Bool) (c : Kv v) : G6 v := tv (show (Sum.inl a : Ix) ≠ Sum.inl (!a) by simp) c

theorem un_mul_tvc' {i j : Cl} (hij : i ≠ j) (c : Kv v) (x : Vc v) :
    un x * tvc hij c = tvc hij c * un (colS i j c x) := un_mul_tvc hij c x

theorem tvr_mul_un (a : Bool) (c : Kv v) (x : Vc v) :
    tvr a c * un x = un (rowS a c x) * tvr a c := by
  apply sl_ext
  have h0 : ∀ y : Vc v, upM y * single (Sum.inl a : Ix) (Sum.inl (!a) : Ix) c = 0 := fun y => by
    ext (r | r) (s | s) <;> simp [Matrix.mul_apply, single_apply]
  have h1 : single (Sum.inl a : Ix) (Sum.inl (!a) : Ix) c * upM x =
      upM fun p => if p.1 = a then x (!a, p.2) * c else 0 := by
    ext (r | r) (s | s)
    · simp [Matrix.mul_apply, single_apply]
    · cases a <;> cases r <;> simp [Matrix.mul_apply, single_apply, mul_comm]
    · simp [Matrix.mul_apply, single_apply]
    · simp [Matrix.mul_apply, single_apply]
  simp only [tvr, rowS, mat_mul, mat_un, mat_tv, mul_add, add_mul, one_mul, mul_one, h0, h1,
    upM_add, add_zero]
  abel

/-! ## The Levi subgroup -/

/-- `g` conjugates the unipotent radical into itself. -/
def NormU (g : G6 v) : Prop := ∀ x : Vc v, ∃ y, g * un x = un y * g

theorem NormU.mul {g h : G6 v} (hg : NormU g) (hh : NormU h) : NormU (g * h) := fun x => by
  obtain ⟨y, hy⟩ := hh x
  obtain ⟨z, hz⟩ := hg y
  exact ⟨z, by rw [mul_assoc, hy, ← mul_assoc, hz, mul_assoc]⟩

theorem NormU.one : NormU (1 : G6 v) := fun x => ⟨x, by rw [one_mul, mul_one]⟩

theorem NormU.dp {g : G6 v} (hg : g ∈ Cg v 0) (h : NormU g⁻¹) {n : ℕ} {x : Vc v}
    (hx : Dp2 n x) : ∃ y, Dp2 n y ∧ un x * g = g * un y := by
  obtain ⟨y, hy⟩ := h x
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq] at hy
  refine ⟨y, un_mem_Cg.1 ?_, hy⟩
  rw [show un y = g⁻¹ * un x * g by rw [mul_assoc, hy, inv_mul_cancel_left]]
  exact conj_mem_Cg' hg (un_mem_Cg.2 hx)

variable (v) in
/-- The integral Levi subgroup. -/
def LeviG : Subgroup (G6 v) where
  carrier := {g | g ∈ Cg v 0 ∧ (∀ e, Commute g (bb v e)) ∧ NormU g ∧ NormU g⁻¹}
  one_mem' := ⟨one_mem _, fun _ => Commute.one_left _, NormU.one, by rw [inv_one]; exact NormU.one⟩
  mul_mem' {g h} hg hh := ⟨mul_mem hg.1 hh.1, fun e => (hg.2.1 e).mul_left (hh.2.1 e),
    hg.2.2.1.mul hh.2.2.1, by rw [_root_.mul_inv_rev]; exact hh.2.2.2.mul hg.2.2.2⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, fun e => (hg.2.1 e).inv_left, hg.2.2.2,
    by rw [inv_inv]; exact hg.2.2.1⟩

theorem tor_mem_LeviG (t : Tor v) : Tor.emb v t ∈ LeviG v :=
  ⟨t.emb_mem, t.commute_bb, fun x => ⟨_, t.emb_mul_un x⟩, fun x => ⟨_, by
    rw [← map_inv]; exact (t⁻¹).emb_mul_un x⟩⟩

theorem normU_inv_of {g : G6 v} {f f' : Vc v → Vc v} (h : ∀ x, un x * g = g * un (f x))
    (hf : ∀ x, f (f' x) = x) : NormU g ∧ NormU g⁻¹ :=
  ⟨fun x => ⟨f' x, by rw [h, hf]⟩, fun x => ⟨f x, by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]⟩⟩

theorem tv_mem_LeviG {i j : Ix} (h : i ≠ j) {c : Kv v} (hc : c ∈ Ov v)
    (hd : ∀ e, bbd v e i = bbd v e j) (f f' : Vc v → Vc v)
    (hu : ∀ x, un x * tv h c = tv h c * un (f x)) (hf : ∀ x, f (f' x) = x) :
    tv h c ∈ LeviG v :=
  ⟨tv_mem_Cg0 h hc, fun e => ((isDiag_bb e).mul_tv h (c' := c) (by rw [hd, mul_comm])).symm,
    normU_inv_of hu hf⟩

theorem tvc_mem_LeviG {i j : Cl} (hij : i ≠ j) {c : Kv v} (hc : c ∈ Ov v) :
    tvc hij c ∈ LeviG v :=
  tv_mem_LeviG (fun e => hij (Sum.inr_injective e)) hc (fun _ => rfl) (colS i j c) (colS i j (-c)) (un_mul_tvc' hij c) fun x => by
    have := colS_neg hij (-c) x
    rwa [neg_neg] at this

theorem un_mul_tvr (a : Bool) (c : Kv v) (x : Vc v) :
    un x * tvr a c = tvr a c * un (rowS a (-c) x) := by
  rw [tvr_mul_un]; have := rowS_neg a (-c) x; rw [neg_neg] at this; rw [this]

theorem tvr_mem_LeviG (a : Bool) {c : Kv v} (hc : c ∈ Ov v) : tvr a c ∈ LeviG v :=
  tv_mem_LeviG (by simp) hc (fun _ => rfl) (rowS a (-c)) (rowS a c) (un_mul_tvr a c) (rowS_neg a c)

/-! ## Representations -/

section Rep
variable {F V A : Type*} [Field F] [AddCommGroup V] [Module F V] [Group A]

/-- The vectors fixed by every element of a set. -/
def fixSet (ρ : Representation F A V) (S : Set A) : Submodule F V :=
  ⨅ g : S, fixedBy (ρ g)

theorem mem_fixSet {ρ : Representation F A V} {S : Set A} {z : V} :
    z ∈ fixSet ρ S ↔ ∀ g ∈ S, ρ g z = z := by
  simp [fixSet, mem_fixedBy]

theorem rep_comm (ρ : Representation F A V) {g h : A} (hc : Commute g h) (z : V) :
    ρ g (ρ h z) = ρ h (ρ g z) := by rw [← rep_mul, ← rep_mul, hc.eq]

theorem rep_swap (ρ : Representation F A V) {g h g' h' : A} (e : g * h = g' * h') (z : V) :
    ρ g (ρ h z) = ρ g' (ρ h' z) := by rw [← rep_mul, e, rep_mul]

/-- `ρ g` preserves `Y`. -/
def Pres (ρ : Representation F A V) (Y : Submodule F V) (g : A) : Prop := ∀ z ∈ Y, ρ g z ∈ Y

/-- The restriction of `ρ g` to `Y`, or `0`. -/
def rsub (ρ : Representation F A V) (Y : Submodule F V) (g : A) : End F Y :=
  open Classical in if h : Pres ρ Y g then (ρ g).restrict h else 0

theorem coe_rsub {ρ : Representation F A V} {Y : Submodule F V} {g : A} (h : Pres ρ Y g)
    (z : Y) : (rsub ρ Y g z : V) = ρ g z := by
  rw [rsub, dif_pos h]; rfl

theorem rsub_inj {ρ : Representation F A V} {Y : Submodule F V} {g : A} (h : Pres ρ Y g) :
    Function.Injective (rsub ρ Y g) := fun a b e => Subtype.ext (rep_inj ρ g (by
  rw [← coe_rsub h, ← coe_rsub h, e]))

theorem rsub_pow {ρ : Representation F A V} {Y : Submodule F V} {g : A} (h : Pres ρ Y g)
    (k : ℕ) (z : Y) : ((rsub ρ Y g ^ k) z : V) = ρ (g ^ k) z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', End.mul_apply, coe_rsub h, ih, rep_mul]

theorem rk2_rsub_le {ρ : Representation F A V} {Y Z' : Submodule F V} [FiniteDimensional F Y]
    (hle : Z' ≤ Y) {t s c : A} (ht : Pres ρ Z' t) (hs : Pres ρ Z' s) (hc : Pres ρ Z' c) :
    rk2 (rsub ρ Z' t) (rsub ρ Z' s) (rsub ρ Z' c) ≤
      finrank F ((Y ⊓ fixedBy (ρ t)).map ((ρ c - 1) * (ρ s - 1) : End F V)) := by
  have : FiniteDimensional F Z' := Submodule.finiteDimensional_of_le hle
  rw [rk2, (Submodule.equivMapOfInjective _ Z'.injective_subtype _).finrank_eq]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨_, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
  refine ⟨w, ⟨hle w.2, mem_fixedBy.2 ?_⟩, ?_⟩
  · have : rsub ρ Z' t w = w := mem_fixedBy.1 hw
    rw [← coe_rsub ht, this]
  · simp only [LinearMap.comp_apply, Submodule.subtype_apply, End.mul_apply,
      LinearMap.sub_apply, End.one_apply, Submodule.coe_sub, coe_rsub hs, coe_rsub hc]

/-- A unipotent operator of order `p` that moves `w` moves `U w - w`. -/
theorem sub_ne_of_pow {U : End F V} {p : ℕ} (hp : (p : F) ≠ 0) {w : V} (hpow : (U ^ p) w = w)
    (hw : U w ≠ w) : U (U w - w) ≠ U w - w := fun h => hw (by
  rw [map_sub] at h
  have key : ∀ k : ℕ, (U ^ k) w = w + (k : F) • (U w - w) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', End.mul_apply, ih, map_add, map_smul, map_sub, h]; push_cast; module
  rw [key, add_eq_left] at hpow
  exact sub_eq_zero.1 ((smul_eq_zero.1 hpow).resolve_left hp))

end Rep

/-! ## Lifts of the local group -/

/-- Lifts of the unipotent radical and of `K_v` in a group `A`. -/
structure LocL (v : Place) (A : Type*) [Group A] where
  u : Vc v → A
  u_add : ∀ x y, u (x + y) = u x * u y
  s : G6 v → A
  s_mul : ∀ g ∈ Cg v 0, ∀ h ∈ Cg v 0, s (g * h) = s g * s h
  u_eq : ∀ x, Dp2 0 x → u x = s (un x)

namespace LocL
variable {F V A : Type*} [Field F] [AddCommGroup V] [Module F V] [Group A] (Λ : LocL v A)

theorem u_zero : Λ.u 0 = 1 := by simpa using Λ.u_add 0 0

theorem u_nsmul (k : ℕ) (x : Vc v) : Λ.u (k • x) = Λ.u x ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, u_zero]
  | succ k ih => rw [succ_nsmul, u_add, ih, pow_succ]

theorem u_comm (x y : Vc v) : Commute (Λ.u x) (Λ.u y) := by
  change _ * _ = _ * _; rw [← u_add, ← u_add, add_comm]

theorem u_mul_s {g : G6 v} (hg : g ∈ Cg v 0) {x y : Vc v} (hx : Dp2 0 x) (hy : Dp2 0 y)
    (h : un x * g = g * un y) : Λ.u x * Λ.s g = Λ.s g * Λ.u y := by
  rw [Λ.u_eq x hx, Λ.u_eq y hy, ← Λ.s_mul _ (un_mem_Cg.2 hx) _ hg,
    ← Λ.s_mul _ hg _ (un_mem_Cg.2 hy), h]

/-- `g` acts on the unipotent radical modulo `p^N` by `β`. -/
def Acts (g : A) (β : UV v N →+ UV v N) : Prop :=
  ∀ x, Dp2 0 x → ∃ y, Dp2 0 y ∧ Λ.u x * g = g * Λ.u y ∧ redV N y = β (redV N x)

/-- The lifts of `u(p^n ℤ_v)`. -/
def uSet (n : ℕ) : Set A := Λ.u '' {x | Dp2 n x}

/-- The lifts of the Levi elements in `K_v(n)`. -/
def qSet (n : ℕ) : Set A := Λ.s '' {g | g ∈ LeviG v ∧ g ∈ Cg v n}

variable {Λ}

theorem acts_s {g : G6 v} (hg : g ∈ Cg v 0) {β : UV v N →+ UV v N} (f : Vc v → Vc v)
    (hf : ∀ x, Dp2 0 x → Dp2 0 (f x)) (h : ∀ x, un x * g = g * un (f x))
    (hr : ∀ x, Dp2 0 x → redV N (f x) = β (redV N x)) : Λ.Acts (Λ.s g) β := fun x hx =>
  ⟨f x, hf x hx, Λ.u_mul_s hg hx (hf x hx) (h x), hr x hx⟩

theorem acts_tor (t : Tor v) : Λ.Acts (Λ.s (Tor.emb v t)) (mulH (Tor.rr N t)⁻¹) :=
  acts_s t.emb_mem _ (fun _ => dp2_tor t⁻¹) (fun x => by rw [t.emb_mul_un, sc_inv_sc])
    fun x hx => by rw [redV_tor _ hx, map_inv]

theorem Acts.mul_left {g o : A} {β : UV v N →+ UV v N} (h : Λ.Acts g β)
    (ho : ∀ x, Dp2 0 x → Commute (Λ.u x) o) : Λ.Acts (o * g) β := fun x hx => by
  obtain ⟨y, hy, e, hr⟩ := h x hx
  exact ⟨y, hy, by rw [← mul_assoc, (ho x hx).eq, mul_assoc, e, mul_assoc], hr⟩

theorem Acts.dp {g : A} {β : UV v N →+ UV v N} (h : Λ.Acts g β) {x : Vc v} (hx : Dp2 N x) :
    ∃ y, Dp2 N y ∧ Λ.u x * g = g * Λ.u y := by
  obtain ⟨y, hy, e, hr⟩ := h x (dp2_zero_of hx)
  rw [(redV_eq_zero (dp2_zero_of hx)).2 hx, map_zero] at hr
  exact ⟨y, (redV_eq_zero hy).1 hr, e⟩

/-! ### The subspaces -/

variable (Λ) in
/-- The vectors of `Y` fixed by the unipotent radical and the Levi subgroup at depth `N`. -/
def base (ρ : Representation F A V) (Y : Submodule F V) (N : ℕ) : Submodule F V :=
  Y ⊓ fixSet ρ (Λ.uSet N) ⊓ fixSet ρ (Λ.qSet N)

variable {ρ : Representation F A V} {Y : Submodule F V} {z : V}

theorem mem_base : z ∈ Λ.base ρ Y N ↔ (z ∈ Y ∧ ∀ x, Dp2 N x → ρ (Λ.u x) z = z) ∧
    ∀ g ∈ LeviG v, g ∈ Cg v N → ρ (Λ.s g) z = z := by
  simp only [base, Submodule.mem_inf, mem_fixSet, uSet, qSet, Set.forall_mem_image,
    Set.mem_setOf_eq, and_imp]

theorem base_le : Λ.base ρ Y N ≤ Y := fun _ h => (mem_base.1 h).1.1

theorem fix_u (hz : z ∈ Λ.base ρ Y N) {x : Vc v} (hx : Dp2 N x) : ρ (Λ.u x) z = z :=
  (mem_base.1 hz).1.2 x hx

theorem congr_u (hz : z ∈ Λ.base ρ Y N) {x y : Vc v} (h : Dp2 N (x - y)) :
    ρ (Λ.u x) z = ρ (Λ.u y) z := by
  rw [← sub_add_cancel x y, add_comm, u_add, rep_mul, fix_u hz h]

theorem pres_base_u (hY : ∀ x, Dp2 0 x → Pres ρ Y (Λ.u x)) {x : Vc v} (hx : Dp2 0 x) :
    Pres ρ (Λ.base ρ Y N) (Λ.u x) := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_base.1 hz
  refine mem_base.2 ⟨⟨hY x hx z h1, fun y hy => by rw [rep_comm ρ (Λ.u_comm y x), h2 y hy]⟩,
    fun g hg hgN => ?_⟩
  obtain ⟨y, e⟩ := hg.2.2.1 x
  have e' : g * un x * g⁻¹ = un y := by rw [e, mul_inv_cancel_right]
  have hyN : Dp2 N (y - x) := by
    rw [← un_mem_Cg, un_sub, ← e', show g * un x * g⁻¹ * (un x)⁻¹ = g * (un x * g⁻¹ * (un x)⁻¹)
      by group]
    exact mul_mem hgN (conj_mem_Cg (un_mem_Cg.2 hx) (inv_mem hgN))
  have hy0 : Dp2 0 y := by rw [← un_mem_Cg, ← e']; exact conj_mem_Cg hg.1 (un_mem_Cg.2 hx)
  rw [rep_swap ρ (g' := Λ.u y) (h' := Λ.s g) (Λ.u_mul_s hg.1 hy0 hx e.symm).symm, h3 g hg hgN]
  exact congr_u hz hyN

/-- `g` preserves `Y` and normalizes the Levi subgroup at depth `N`. -/
structure Norm (Λ : LocL v A) (ρ : Representation F A V) (Y : Submodule F V) (N : ℕ) (g : A) :
    Prop where
  pres : Pres ρ Y g
  conj : ∀ q ∈ Λ.qSet N, ∃ q' ∈ Λ.qSet N, q * g = g * q'

theorem Norm.base {g : A} {β : UV v N →+ UV v N} (h : Λ.Norm ρ Y N g) (ha : Λ.Acts g β) :
    Pres ρ (Λ.base ρ Y N) g := fun z hz => by
  obtain ⟨⟨h1, -⟩, -⟩ := mem_base.1 hz
  refine ⟨⟨h.pres z h1, mem_fixSet.2 ?_⟩, mem_fixSet.2 fun q hq => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := ha.dp hx
    rw [rep_swap ρ e, fix_u hz hy]
  · obtain ⟨q', hq', e⟩ := h.conj q hq
    rw [rep_swap ρ e, mem_fixSet.1 hz.2 q' hq']

theorem norm_s {g : G6 v} (hg : g ∈ LeviG v) (hp : Pres ρ Y (Λ.s g)) :
    Λ.Norm ρ Y N (Λ.s g) := ⟨hp, by
  rintro _ ⟨q, ⟨hq, hqN⟩, rfl⟩
  have h1 : g⁻¹ * q * g ∈ LeviG v := mul_mem (mul_mem (inv_mem hg) hq) hg
  refine ⟨_, ⟨_, ⟨h1, conj_mem_Cg' hg.1 hqN⟩, rfl⟩, ?_⟩
  rw [← Λ.s_mul _ hq.1 _ hg.1, ← Λ.s_mul _ hg.1 _ h1.1]; congr 1; group⟩

theorem Norm.mul_left {g o : A} (h : Λ.Norm ρ Y N g) (hp : Pres ρ Y o)
    (ho : ∀ q ∈ Λ.qSet N, Commute q o) : Λ.Norm ρ Y N (o * g) :=
  ⟨fun z hz => by rw [rep_mul]; exact hp _ (h.pres z hz), fun q hq => by
    obtain ⟨q', hq', e⟩ := h.conj q hq
    exact ⟨q', hq', by rw [← mul_assoc, (ho q hq).eq, mul_assoc, e, mul_assoc]⟩⟩

/-! ### The action of the finite group -/

variable (Λ ρ) in
/-- The action of `(ℤ/p^N)^8` on a stable subspace of `base`. -/
def urep (Zs : Submodule F V) (hle : Zs ≤ Λ.base ρ Y N)
    (hst : ∀ x, Dp2 0 x → Pres ρ Zs (Λ.u x)) : URep F Zs (UV v N) where
  op x := rsub ρ Zs (Λ.u (liftV x))
  zero := LinearMap.ext fun z => Subtype.ext (by
    rw [coe_rsub (hst _ (liftV_dp _))]
    exact fix_u (hle z.2) ((redV_eq_zero (liftV_dp _)).1 (redV_liftV _)))
  add x y := LinearMap.ext fun z => Subtype.ext (by
    rw [End.mul_apply, coe_rsub (hst _ (liftV_dp _)), coe_rsub (hst _ (liftV_dp _)),
      coe_rsub (hst _ (liftV_dp _)), ← rep_mul, ← u_add]
    refine congr_u (hle z.2) ((redV_eq_iff (liftV_dp _) (dp2_add (liftV_dp _) (liftV_dp _))).1 ?_)
    rw [redV_add (liftV_dp _) (liftV_dp _), redV_liftV, redV_liftV, redV_liftV])

section URep
variable {Zs : Submodule F V} (hle : Zs ≤ Λ.base ρ Y N) (hst : ∀ x, Dp2 0 x → Pres ρ Zs (Λ.u x))

theorem coe_urep {x : Vc v} (hx : Dp2 0 x) (z : Zs) :
    ((Λ.urep ρ Zs hle hst).op (redV N x) z : V) = ρ (Λ.u x) z :=
  (coe_rsub (hst _ (liftV_dp _)) z).trans
    (congr_u (hle z.2) ((redV_eq_iff (liftV_dp _) hx).1 (redV_liftV _)))

theorem coe_urep' (x : UV v N) (z : Zs) :
    ((Λ.urep ρ Zs hle hst).op x z : V) = ρ (Λ.u (liftV x)) z := coe_rsub (hst _ (liftV_dp _)) z

theorem Acts.twists {g : A} {β : UV v N →+ UV v N} (ha : Λ.Acts g β) (hg : Pres ρ Zs g) :
    (Λ.urep ρ Zs hle hst).Twists (rsub ρ Zs g) β := fun x z => Subtype.ext (by
  obtain ⟨y, hy, e, hr⟩ := ha _ (liftV_dp x)
  rw [redV_liftV] at hr
  rw [coe_urep', coe_rsub hg, coe_rsub hg, ← hr, coe_urep hle hst hy, rep_swap ρ e])

theorem Acts.moves {g : A} {β : UV v N →+ UV v N} (ha : Λ.Acts g β) (hg : Pres ρ Zs g) :
    Moves (Λ.urep ρ Zs hle hst) β := ⟨_, ha.twists hle hst hg, rsub_inj hg⟩

end URep

theorem exists_deep (hN : 1 ≤ N) {x : Vc v} (hx : Dp2 (N - 1) x) :
    redV N x ∈ (deepH v N).range := by
  choose y hy e using fun p => Dp.iff.1 (hx p)
  refine ⟨redV N y, funext fun p => ?_⟩
  change (v.prime ^ (N - 1)) • red v N (y p) = red v N (x p)
  rw [e p, red_mul (pp_mem _) (hy p), nsmul_eq_mul, ← red_natCast, Nat.cast_pow]

/-- **Lemma 23** in a representation. -/
theorem le_rank [FiniteDimensional F Y] (hp : (v.prime : F) ≠ 0) (hv : 5 ≤ v.prime)
    (hN : 2 ≤ N) (hU : ∀ x, Dp2 0 x → Pres ρ Y (Λ.u x))
    (hL : ∀ g ∈ LeviG v, Pres ρ Y (Λ.s g)) {H : Subgroup A}
    (hH : ∀ x, Dp2 1 x → Λ.u x ∈ H) (hHY : ∀ h ∈ H, Pres ρ Y h)
    (hHg : ∀ g ∈ Cg v 0, ∀ h ∈ H, Λ.s g * h * (Λ.s g)⁻¹ ∈ H)
    {w : V} (hw : w ∈ Λ.base ρ Y N) {x₀ : Vc v} (hx₀ : Dp2 (N - 1) x₀) (hmove : ρ (Λ.u x₀) w ≠ w)
    {t s c : A} {τ σ : Tor v} {κ : Ix → OU v} (hκ : ∀ p, xv (kapR N κ) p * xv (kapR N κ) (swP p) = 1)
    (ht : Λ.Norm ρ (aug ρ H Y) N t) (ht' : Λ.Acts t (mulH (Tor.rr N τ)⁻¹))
    (hs : Λ.Norm ρ (aug ρ H Y) N s) (hs' : Λ.Acts s (mulH (Tor.rr N σ)⁻¹))
    (hc : Λ.Norm ρ (aug ρ H Y) N c) (hc' : Λ.Acts c (swH (kapR N κ)))
    (hfix : ∀ z ∈ Λ.base ρ (aug ρ H Y) N, ρ (t ^ orderOf (Tor.rr N τ)) z = z)
    (hσ : ∀ x y, cyc (Tor.rr N τ) x = cyc (Tor.rr N τ) y →
      cyc (Tor.rr N τ) (swp (kapR N κ) x) = cyc (Tor.rr N τ) (swp (kapR N κ) y))
    {K : ℕ} (hfam : ∀ x : Xi v N, ∃ (d : Fin 3 → RU v N) (T : Finset (Xi v N)), K ≤ T.card ∧
      IsQuadFamily (Tor.rr N τ) (Tor.rr N σ) (swp (kapR N κ)) T ∧
      ∀ y ∈ T, ∃ z : RU v N, y = scl (z ^ 3) * (tor d * x)) :
    K ≤ finrank F ((aug ρ H Y ⊓ fixedBy (ρ t)).map ((ρ c - 1) * (ρ s - 1) : End F V)) := by
  have hAY : aug ρ H Y ≤ Y := aug_le_self hHY
  have : FiniteDimensional F (aug ρ H Y) := Submodule.finiteDimensional_of_le hAY
  set Zs := Λ.base ρ (aug ρ H Y) N
  have hle : Zs ≤ Λ.base ρ (aug ρ H Y) N := le_rfl
  have hle' : Zs ≤ aug ρ H Y := base_le
  have : FiniteDimensional F Zs := Submodule.finiteDimensional_of_le hle'
  have hst (x) (hx : Dp2 0 x) : Pres ρ Zs (Λ.u x) :=
    pres_base_u (fun x hx z hz => aug_stable (by rw [Λ.u_eq x hx]; exact hHg _ (un_mem_Cg.2 hx)) (hU x hx) hz) hx
  have hmv : ∀ g ∈ LeviG v, ∀ β : UV v N →+ UV v N, Λ.Acts (Λ.s g) β →
      Moves (Λ.urep ρ Zs hle hst) β := fun g hg β ha =>
    ha.moves hle hst ((norm_s hg fun z hz => aug_stable (hHg g hg.1) (hL g hg) hz).base ha)
  have hM : HasMoves (Λ.urep ρ Zs hle hst) :=
    ⟨fun d => hmv _ (tor_mem_LeviG d) _ (acts_tor d),
     fun i j hij l => hmv _ (tvc_mem_LeviG hij (natCast_mem _ l.val)) _
      (acts_s (tvc_mem_LeviG hij (natCast_mem _ _)).1 _ (fun _ => dp2_colS i j (natCast_mem _ _))
        (un_mul_tvc' hij _) fun x hx => by rw [redV_colS i j (natCast_mem _ _) hx, red_val]; rfl),
     fun a l => hmv _ (tvr_mem_LeviG a (natCast_mem _ (-l).val)) _
      (acts_s (tvr_mem_LeviG a (natCast_mem _ _)).1 _ (fun _ => dp2_rowS a (neg_mem (natCast_mem _ _)))
        (un_mul_tvr a _) fun x hx => by
          rw [redV_rowS a (neg_mem (natCast_mem _ _)) hx, red_neg (natCast_mem _ _), red_val,
            neg_neg]; rfl)⟩
  have hx1 : Dp2 1 x₀ := hx₀.mono (by omega)
  have hx00 : Dp2 0 x₀ := dp2_zero_of hx₀
  have hpow : (ρ (Λ.u x₀) ^ v.prime) w = w := by
    rw [← map_pow, ← u_nsmul]
    refine fix_u hw fun p => ?_
    have := (Dp.self (v := v) 1).mul (hx₀ p)
    rwa [show 1 + (N - 1) = N by omega, show pp v 1 = v.prime from pow_one _,
      ← nsmul_eq_mul] at this
  have hz : ρ (Λ.u x₀) w - w ∈ Zs :=
    ⟨⟨sub_mem_aug (hH _ hx1) (base_le hw), sub_mem (pres_base_u hU hx00 w hw).1.2 hw.1.2⟩,
      sub_mem (pres_base_u hU hx00 w hw).2 hw.2⟩
  refine (le_rk2 hp hv (by omega) (Λ.urep ρ Zs hle hst) hM ⟨_, exists_deep (by omega) hx₀,
    fun h => sub_ne_of_pow hp hpow hmove ?_⟩ hκ (ht'.twists hle hst (ht.base ht'))
    (hs'.twists hle hst (hs.base hs')) (hc'.twists hle hst (hc.base hc')) ?_ hσ hfam).trans
    (rk2_rsub_le hle' (ht.base ht') (hs.base hs') (hc.base hc'))
  · exact (coe_urep hle hst hx00 ⟨_, hz⟩).symm.trans (congrArg Subtype.val congr($h ⟨_, hz⟩))
  · exact LinearMap.ext fun z => Subtype.ext ((rsub_pow (ht.base ht') _ z).trans (hfix z z.2))

end LocL

end

end LayerExclusion.AB
end
