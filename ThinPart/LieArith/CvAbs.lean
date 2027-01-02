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

public import ThinPart.LieArith.CvRed
public import ThinPart.LevelTheory.ShellAbs
public import ThinPart.GapTheory.FiltLoc

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Absorption at good primes -/

open NumberField
open WeightModel.HW (Vld nn tm)
open Shared (Plc chr IsLattice SelfDualAt)
open Shared.Tor (Pm Dp Dm Dv Ig Cg rc rc_prime upv)
open Shared.Exp (und dp_alg_zero dp_alg rc_und exists_over)
open LevelTheory.Place (ofPrime ds_ofPrime ds_zero_iff)
open LevelTheory.Loc (Res rq rq_zero rm rs rb lb cjm Large ev_all)
open LevelTheory.Loc.Site (cb cr cm red co)
open LevelTheory.Sh (base cg redX Fills)
open GapTheory.Lift (Loc osm')

/-! ### The kernel in large characteristic -/

section Ker
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D}

/-- Recognized matrices determine their adjoint image, and those with the same adjoint image
have the same `e`-th power. -/
def Ker (hv : Vld h) (E : Type) [Field E] (e : ℕ) : Prop :=
  ∀ (A : Mat (nn S) E) B A' B', Rec hv A B → Rec hv A' B' → (B = B' → A' ^ e = A ^ e) ∧ (A = A' → B = B')

theorem Rec.unique {F : Type} [Field F] [CharZero F] {hv : Vld h} {A : Mat (nn S) F}
    {B B' : Mat D F} (r : Rec hv A B) (r' : Rec hv A B') : B = B' :=
  Matrix.ext fun l i => by
    simpa using congrFun (WeightModel.HW.tm_inj h hv.tg
      (r.ua.mul_left_inj.1 ((r.act i).symm.trans (r'.act i)))) l

open LevelTheory.Loc.UP in
theorem large_ker (hv : Vld h) : Large fun K _ p => Finite K → p.Prime →
    Ker hv (AlgebraicClosure K) (zk S) :=
  large_of_up2 (P := fun _ _ E _ _ _ => Ker hv E (zk S)) fun T => (UP2.ev_iff (T := T)).1
    (ev_all fun A => ev_all fun B => ev_all fun A' => ev_all fun B' =>
      ev_imp.1 fun r => ev_imp.1 fun r' => by
        have r1 := rec_up (W := T.V) r
        have r2 := rec_up (W := T.V) r'
        exact (ev_imp.1 fun e => m_eq.1 (by
          rw [m_pow, m_pow]; rw [m_eq.2 e] at r1; exact r1.pow_eq r2)).and
          (ev_imp.1 fun e => m_eq.1 (by rw [m_eq.2 e] at r1; exact r1.unique r2)))

/-- Uniform constants for absorption at good primes. -/
theorem exists_absK (D : ℕ) : ∃ e p₀ : ℕ, 0 < e ∧ D ≤ p₀ ∧
    ∀ (S : RSys) (h : S.r + S.m = D) (hv : Vld h), WeightModel.HW.Sm S →
    ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p],
      p₀ < p → Abs hv K e ∧ Ker hv (AlgebraicClosure K) e ∧ ¬ p ∣ den h := by
  classical
  obtain ⟨e, p₀, he, H⟩ := exists_abs D
  obtain ⟨N, hN⟩ := WeightModel.HW.exists_boundS D zk
  let P : RSys → Prop := fun S => ∃ h : S.r + S.m = D, Vld h
  let t : RSys → ℕ := fun S => if hS : P S then max (large_ker hS.2).choose (den hS.1) else 0
  obtain ⟨p₁, hp₁⟩ := WeightModel.HW.exists_boundS D t
  refine ⟨e * N.factorial, max (max p₀ p₁) D, Nat.mul_pos he N.factorial_pos, le_max_right _ _,
    fun S h hv hsm K _ _ p hp _ hlt => ?_⟩
  have hS : P S := ⟨h, hv⟩
  have ht : max (large_ker hS.2).choose (den h) < p :=
    (show t S = _ from dif_pos hS) ▸ (hp₁ S h.le hsm).trans_lt (by omega)
  refine ⟨fun c hc C hC M hM A a r => ?_, fun A B A' B' r r' => ?_, fun d => ?_⟩
  · rw [pow_mul]; exact pow_mem (H S h hv hsm K p (by omega) c hc C hC M hM A a r) _
  · obtain ⟨m, hm⟩ := Nat.dvd_factorial (zk_pos S) (hN S h.le hsm)
    obtain ⟨k1, k2⟩ := (large_ker hS.2).choose_spec K p (by omega) inferInstance hp.out A B A' B' r r'
    refine ⟨fun e' => ?_, k2⟩
    rw [mul_comm, hm, _root_.mul_assoc, pow_mul A', pow_mul A, k1 e']
  · have := Nat.le_of_dvd (den_pos h) d; omega

end Ker

/-! ### Extending the reduction -/

section Ext
variable {k : Type} [Field k] [NumberField k] {L : Type} [Field L] [NumberField L] [Algebra k L]

theorem dp_ds {w : Pm L} {i : ℤ} {x : L} : Dp w i x ↔ (ofPrime w).Ds i x := (ds_ofPrime w).symm

/-- The residue field at `v`. -/
abbrev Rv (v : Pm k) : Type := Res (ofPrime v)

/-- Its algebraic closure. -/
abbrev Ev' (v : Pm k) : Type := AlgebraicClosure (Rv v)

/-- The embedding of the residue field. -/
abbrev ιv (v : Pm k) : Rv v →+* Ev' v := algebraMap _ _

/-- A reduction at `w` extending the reduction at `v`. -/
structure RdE (w : Pm L) (v : Pm k) extends Rd w (Ev' v) where
  ext : ∀ (x : Ow w) (a : k), (x : L) = algebraMap k L a → ρ x = ιv v (rs (ofPrime v) a)

theorem nonempty_rdE (w : Pm L) : Nonempty (RdE w (und k w)) := by
  let o : Ow w →+* (ofPrime w).O :=
    { toFun := fun x => ⟨x, ds_zero_iff.1 (dp_ds.1 x.2)⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let i : (ofPrime (und k w)).O →+* Ow w :=
    ((algebraMap k L).comp (ofPrime (und k w)).O.subtype).codRestrict (Ow w) fun a =>
      (dp_alg_zero w _).2 (dp_ds.2 (ds_zero_iff.2 a.2))
  let j : Rv (und k w) →+* Rv w := Ideal.Quotient.lift _ ((rq _).comp (o.comp i)) fun a ha =>
    rq_zero.2 (dp_ds.1 (dp_alg (i := 1) (dp_ds.2 ha)))
  letI := j.toAlgebra
  have : Module.Finite (Rv (und k w)) (Rv w) := Module.Finite.of_finite
  let g : Rv w →ₐ[Rv (und k w)] Ev' (und k w) := IsAlgClosed.lift
  refine ⟨⟨⟨g.toRingHom.comp ((rq _).comp o), fun x => ?_⟩, fun x a e => ?_⟩⟩
  · rw [dp_ds]; exact (map_eq_zero g).trans (rq_zero (a := o x))
  · let a' : (ofPrime (und k w)).O := ⟨a, ds_zero_iff.1 (dp_ds.1 ((dp_alg_zero w a).1 (e ▸ x.2)))⟩
    rw [show x = i a' from Subtype.ext e]
    exact (g.commutes (rq _ _)).trans (congrArg _ (LevelTheory.Loc.rs_coe a').symm)

variable {w : Pm L} {v : Pm k}

theorem RdE.m_map (r : RdE w v) (hv : und k w = v) {m : ℕ} {A : Mat m k}
    (hA : (ofPrime v).Dm 0 A) : r.m (A.map (algebraMap k L)) = (rm _ A).map (ιv v) := by
  subst hv
  rw [r.m_eq (A := A.map (algebraMap k L)) fun i j => (dp_alg_zero w _).2 (dp_ds.2 (hA i j))]
  exact Matrix.ext fun i j => r.ext _ _ rfl

theorem RdE.b_map (r : RdE w v) {D : ℕ} {c : Bracket D k} (hc : ∀ i j l, c i j l ∈ (ofPrime v).O)
    {c' : Bracket D (Ow w)} (e : c'.map (Ow w).subtype = c.map (algebraMap k L)) :
    c'.map r.ρ = (rb _ c).map (ιv v) := by
  funext i j l
  exact r.ext _ _ (congrFun (congrFun (congrFun e i) j) l)

/-! ### Reduction of isomorphisms -/

theorem iso_red {E : Type} [Field E] (r : Rd w E) {D : ℕ} {c c' : Bracket D (Ow w)}
    {C : Mat D (Ow w)} (hC : Iso (c.map (Ow w).subtype) (c'.map (Ow w).subtype)
      (C.map (Ow w).subtype)) : Iso (c.map r.ρ) (c'.map r.ρ) (C.map r.ρ) := iso_of_single fun i j => by
  have := hC (Pi.single i 1) (Pi.single j 1)
  simp only [← comp_single (Ow w).subtype, br_map, Cst.mv] at this
  simp only [← comp_single r.ρ, br_map, Cst.mv]
  exact congrArg _ (funext fun l => Subtype.ext (congrFun this l))

theorem dm_of_cols {D : ℕ} {A : Mat D L} (hA : ∀ j, Dv w 0 (A *ᵥ Pi.single j 1)) : Dm w 0 A :=
  fun i j => by simpa using hA j i

theorem dv_single {D : ℕ} (j : Fin D) : Dv w 0 (Pi.single j 1 : Vec D L) := fun i => by
  rw [Pi.single_apply]; split_ifs
  exacts [Shared.Tor.dp_one w, Shared.Tor.dp_zero w 0]

/-! ### The lattice in the local basis -/

variable {D : ℕ} {M : Submodule (𝓞 k) (Vec D k)} (hM : IsLattice M)

/-- The local basis of `M` at `v`. -/
abbrev Bv (v : Pm k) : (Mat D k)ˣ := (base M hM).B v

theorem dv_co_ext (hv : und k w = v) {z : Vec D L} (hz : Loc w (GapTheory.Flt.extL L M) z) :
    Dv w 0 ((((Bv hM v)⁻¹ : (Mat D k)ˣ) : Mat D k).map (algebraMap k L) *ᵥ z) := by
  subst hv
  obtain ⟨d, hd, hz⟩ := hz
  have key : ∀ z ∈ GapTheory.Flt.extL L M, Dv w 0 ((((Bv hM (und k w))⁻¹ : (Mat D k)ˣ) : Mat D k).map (algebraMap k L) *ᵥ z) :=
    fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      change Dv w 0 (_ *ᵥ (algebraMap k L ∘ y))
      rw [map_mv]
      exact fun l => (dp_alg_zero w _).2 (dp_ds.2 (LevelTheory.Loc.Site.dv_co' hy l))
    | zero => rw [mulVec_zero]; exact Shared.Tor.dv_zero
    | add z z' _ _ h h' => rw [mulVec_add]; exact h.add h'
    | smul c z _ h =>
      rw [osm', mulVec_smul]; exact Dv.smul' (Shared.Tor.dp_coe w c) h le_rfl
  have := key _ hz
  rwa [osm', mulVec_smul, Shared.Tor.dv_smul_iff (GapTheory.Lift.ne_zero_of_notMem hd),
    Shared.Tor.ord_coe_eq_zero hd, sub_zero] at this

theorem dm_col {n : ℕ} (hv : und k w = v) (τ : Vec D L →ₗ[L] Mat n L)
    (hint : ∀ y ∈ M, Dm w 0 (τ (upv L y))) (j : Fin D) :
    Dm w 0 (τ (upv L ((Bv hM v : Mat D k) *ᵥ Pi.single j 1))) := by
  subst hv
  obtain ⟨d, hd, hx⟩ := LevelTheory.exists_den_of_mem_loc (und k w) (L := M)
    (x := (Bv hM (und k w) : Mat D k) *ᵥ Pi.single j 1)
    (((base M hM).mem _ _).2 (LevelTheory.Place.mem_colLat.2 ⟨_, LevelTheory.Place.Dv.single j, rfl⟩))
  have := hint _ hx
  rwa [osm', show upv L ((d : k) • ((Bv hM (und k w) : Mat D k) *ᵥ Pi.single j 1)) =
    algebraMap k L d • upv L ((Bv hM (und k w) : Mat D k) *ᵥ Pi.single j 1) from
      funext fun _ => map_mul (algebraMap k L) _ _, map_smul,
    Shared.Tor.dm_smul_iff ((map_ne_zero _).2 (Shared.Exp.ne_zero_of_nmem hd)),
    Shared.Exp.ord_alg_unit hd, sub_zero] at this

end Ext

/-! ### Absorption -/

section Abs
variable {S : RSys} {D : ℕ} {h : S.r + S.m = D} {k : Type} [Field k] [NumberField k]
  {L : Type} [Field L] [NumberField L] [Algebra k L]

variable (h) in
/-- The representation in the coordinates of `c`, for `B` from model coordinates to `c`. -/
def τB (B : (Mat D L)ˣ) : Vec D L →ₗ[L] Mat (nn S) L :=
  tm h L ∘ₗ toLin' ((B⁻¹ : (Mat D L)ˣ) : Mat D L)

theorem τB_apply (B : (Mat D L)ˣ) (z : Vec D L) :
    τB h B z = tm h L (((B⁻¹ : (Mat D L)ˣ) : Mat D L) *ᵥ z) := rfl

variable (hv : Vld h) {M : Submodule (𝓞 k) (Vec D k)} (hM : IsLattice M) (c : Bracket D k)
  (B : (Mat D L)ˣ) {X : Type} [Group X] (ρ : X →* (Mat D k)ˣ) (u : X →* (Mat (nn S) L)ˣ)

/-- The hypotheses for absorption at `v`. -/
structure At (v : Pm k) : Prop where
  site : LevelTheory.Loc.Site (base M hM) c v
  iso : Iso (cf h L) (c.map (algebraMap k L)) B
  hs : ∀ x, ∀ y ∈ M, (ρ x : Mat D k) *ᵥ y ∈ M
  rec' : ∀ x, Rec hv (u x : Mat (nn S) L) (cju B⁻¹ ((ρ x : Mat D k).map (algebraMap k L)))
  int : ∀ w, und k w = v → ∀ y ∈ M, Dm w 0 (τB h B (upv L y))
  back : ∀ w, und k w = v → ∀ z, Dm w 0 (τB h B z) → Loc w (GapTheory.Flt.extL L M) z
  dm : ∀ w, und k w = v → ∀ x, Dm w 0 (u x : Mat (nn S) L)

variable {hv hM c B ρ u} {v : Pm k} (T : At hv hM c B ρ u v) {w : Pm L}
include T

theorem At.ig (hw : und k w = v) (x : X) : Ig w (u x) :=
  ⟨T.dm w hw x, by rw [← map_inv]; exact T.dm w hw _⟩

theorem At.igC (hw : und k w = v) (hd : ¬ rc w ∣ den h) :
    Ig w (B⁻¹ * mu (algebraMap k L) (Bv hM v)) := by
  constructor
  · refine dm_of_cols fun j => dv_of_tm hv hd ?_
    rw [Units.val_mul, ← mulVec_mulVec, coe_mu, ← comp_single (algebraMap k L), map_mv]
    exact dm_col hM hw (τB h B) (T.int w hw) j
  · refine dm_of_cols fun j => ?_
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, ← mulVec_mulVec, ← map_inv]
    refine dv_co_ext hM hw (T.back w hw _ ?_)
    rw [τB_apply, mv_inv_mv]; exact dm_tm hd (dv_single j)

/-- The reduction of the cover at `w`. -/
def At.π (hw : und k w = v) (r : RdE w v) : X →* Mat (nn S) (Ev' v) where
  toFun x := r.m (u x)
  map_one' := by rw [map_one]; exact r.m_one
  map_mul' x y := by rw [map_mul]; exact r.m_mul (T.dm w hw x) (T.dm w hw y)

theorem At.cg_iff (hw : und k w = v) (r : RdE w v) (x : X) : T.π hw r x = 1 ↔ Cg w 1 (u x) := by
  change r.m _ = 1 ↔ _
  rw [← r.m_one (m := nn S)]; exact r.m_eq_iff (T.dm w hw x) Shared.Tor.dm_one

theorem At.rec_red (hw : und k w = v) (hd : ¬ rc w ∣ den h) (r : RdE w v) (x : X) :
    Rec hv (T.π hw r x) (cju (r.u (T.igC hw hd))
      ((redX M hM ρ T.hs v x : Mat D (Rv v)).map (ιv v))) := by
  let g : (Mat D L)ˣ := mu (algebraMap k L) ((Bv hM v)⁻¹ * ρ x * Bv hM v)
  have g1 : ∀ y, Dm w 0 ((mu (algebraMap k L) ((Bv hM v)⁻¹ * ρ y * Bv hM v) : (Mat D L)ˣ) :
      Mat D L) := fun y => by
    subst hw; exact fun i j => (dp_alg_zero w _).2 (dp_ds.2 (LevelTheory.Sh.dm_stab (hL := hM) T.hs _ y i j))
  have g2 : Ig w g := ⟨g1 x, by
    have := g1 x⁻¹
    rwa [map_inv, show (Bv hM v)⁻¹ * (ρ x)⁻¹ * Bv hM v = ((Bv hM v)⁻¹ * ρ x * Bv hM v)⁻¹ by group,
      map_inv] at this⟩
  have g3 : Ig w ((B⁻¹ * mu (algebraMap k L) (Bv hM v)) * g *
      (B⁻¹ * mu (algebraMap k L) (Bv hM v))⁻¹) := ((T.igC hw hd).mul g2).mul (T.igC hw hd).inv
  have g4 : cju (B⁻¹ * mu (algebraMap k L) (Bv hM v)) g =
      cju B⁻¹ ((ρ x : Mat D k).map (algebraMap k L)) := by
    rw [cju_mul_left, show (g : Mat D L) = (cju (Bv hM v)⁻¹ (ρ x)).map (algebraMap k L) by
      rw [cju, inv_inv]; rfl, map_cju, map_inv, cju_cju_inv]
  have := Rec.red r.toRd hd (T.ig hw x) g3 (show Rec hv _ (cju (B⁻¹ * mu (algebraMap k L) (Bv hM v)) g)
    by rw [g4]; exact T.rec' x)
  change Rec hv _ (r.m (cju _ (g : Mat D L))) at this
  rw [r.m_cju (T.igC hw hd) g2.1, show r.m (g : Mat D L) = _ from r.m_map hw
    (LevelTheory.Sh.dm_stab (hL := hM) T.hs v x)] at this
  exact this

theorem At.iso_red (hw : und k w = v) (hd : ¬ rc w ∣ den h) (r : RdE w v) :
    Iso ((cr (base M hM) c v).map (ιv v)) (cf h _) (r.u (T.igC hw hd)) := by
  subst hw
  let c' : Bracket D (Ow w) := fun i j l =>
    ⟨_, (dp_alg_zero w _).2 (dp_ds.2 (ds_zero_iff.2 (T.site.cint i j l)))⟩
  have e : c'.map (Ow w).subtype = (cb (base M hM) c (und k w)).map (algebraMap k L) := rfl
  have h1 : Iso (cb (base M hM) c (und k w)) c (Bv hM (und k w)) := fun x y => by
    rw [LevelTheory.Ad.br_rebase, mv_mv_inv]
  have h2 : Iso (c'.map (Ow w).subtype) ((cstO hd).c.map (Ow w).subtype)
      ((lu (T.igC rfl hd) : Mat D (Ow w)).map (Ow w).subtype) :=
    Iso.mul (C := ((B⁻¹ : (Mat D L)ˣ) : Mat D L)) T.iso.inv (h1.map (algebraMap k L))
  have h3 := iso_red r.toRd h2
  rwa [r.b_map T.site.cint e, show (cstO hd).c.map r.ρ = cf h _ from (cstO_rd r.toRd hd).2.1] at h3

/-- **Absorption at a good prime.** -/
theorem At.absorb {e : ℕ} (hD : D ≤ chr v) (hd : ¬ chr v ∣ den h) (hA : Abs hv (Rv v) e)
    (hK : Ker hv (Ev' v) e) {Z N : Subgroup X}
    (hN : ∀ x, (∀ w, und k w = v → Cg w 1 (u x)) → x ∈ N) (hZ : Fills M ρ c v Z) (x : X) :
    x ^ (e * e) ∈ Z ⊔ N := by
  have hd' : ∀ w : Pm L, und k w = v → ¬ rc w ∣ den h := by rintro w rfl; rwa [← rc_und (k := k)]
  obtain ⟨w, hw⟩ := exists_over (L := L) v
  obtain ⟨r⟩ : Nonempty (RdE w v) := hw ▸ nonempty_rdE w
  obtain ⟨y, hy, ey⟩ : ∃ y ∈ Z, T.π hw r y = T.π hw r x ^ e :=
    hA _ T.site.semi _ (T.iso_red hw (hd' w hw) r) (Z.toSubmonoid.map (T.π hw r))
      (fun a ha => by
        obtain ⟨y, hy, ea⟩ := (LevelTheory.Sh.fills_iff_red T.site hD).1 hZ a ha
        rw [← ea]; exact ⟨_, ⟨y, hy, rfl⟩, T.rec_red hw (hd' w hw) r y⟩) _ _ (T.rec_red hw (hd' w hw) r x)
  have e1 : redX M hM ρ T.hs v y = redX M hM ρ T.hs v (x ^ e) := by
    have r1 := T.rec_red hw (hd' w hw) r y
    rw [ey, ← map_pow] at r1
    exact Units.ext (map_injective (ιv v).injective
      (cju_inj _ ((hK _ _ _ _ r1 (T.rec_red hw (hd' w hw) r (x ^ e))).2 rfl)))
  have e2 : x ^ (e * e) * (y ^ e)⁻¹ ∈ N := hN _ fun w hw => by
    obtain ⟨r⟩ : Nonempty (RdE w v) := hw ▸ nonempty_rdE w
    rw [← T.cg_iff hw r, pow_mul, map_mul, map_pow,
      (hK _ _ _ _ (T.rec_red hw (hd' w hw) r y) (T.rec_red hw (hd' w hw) r (x ^ e))).1
        (by rw [e1]), ← map_pow (T.π hw r) y, ← map_mul, mul_inv_cancel, map_one]
  rw [← inv_mul_cancel_right (x ^ (e * e)) (y ^ e)]
  exact mul_mem (Subgroup.mem_sup_right e2) (Subgroup.mem_sup_left (pow_mem hy e))

end Abs

end

end LieArith.Cv
