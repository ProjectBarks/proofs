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
public import DegreeSixKernel.LayerExclusion.L.Ctx
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The involution `c = Int(s)` on `G(ℚ)`, `G_v`, `G(𝔸_f)` and `Ghat` -/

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

variable {Z : Setup}

/-! ## Conjugation on a kernel -/

/-- Conjugation by a unit on the kernel of a monoid homomorphism. -/
def conjKer {R M : Type*} [Monoid R] [CommMonoid M] (N : R →* M) (u : Rˣ) :
    (N.comp (Units.coeHom R)).ker →* (N.comp (Units.coeHom R)).ker where
  toFun g := ⟨u * g.1 * u⁻¹, by
    have h : N (g.1 : R) = 1 := g.2
    change N ((u * g.1 * u⁻¹ : Rˣ) : R) = 1
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, h, mul_one, ← map_mul,
      Units.mul_inv, map_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [mul_assoc])

/-! ## The local lattice -/

section Lat

variable {v : Place}

theorem inOv_gen {n : ℕ} {r : Kv v} (hr : VDeep v n r) {y : Z.D} (hy : y ∈ Z.O) :
    Z.InOv v n (r • Z.loc v y) := AddSubgroup.subset_closure ⟨r, hr, y, hy, rfl⟩

theorem inOv_loc {y : Z.D} (hy : y ∈ Z.O) : Z.InOv v 0 (Z.loc v y) := by
  simpa using inOv_gen (v := v) (n := 0) vdeep_one hy

theorem inOv_ind {n : ℕ} {x : Z.Dv v} (hx : Z.InOv v n x) (P : Z.Dv v → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hneg : ∀ x, P x → P (-x))
    (hgen : ∀ r : Kv v, VDeep v n r → ∀ y ∈ Z.O, P (r • Z.loc v y)) : P x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨r, hr, y, hy, rfl⟩ := hx; exact hgen r hr y hy
  | zero => exact h0
  | add x y _ _ h1 h2 => exact hadd _ _ h1 h2
  | neg x _ h => exact hneg _ h

theorem inOv_mul {m n : ℕ} {x y : Z.Dv v} (hx : Z.InOv v m x) (hy : Z.InOv v n y) :
    Z.InOv v (m + n) (x * y) := by
  refine inOv_ind hx (fun x => Z.InOv v (m + n) (x * y)) (by simp only [zero_mul, mul_zero, smul_zero]; exact zero_mem _)
    (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
    (fun a ha => by rw [neg_mul]; exact neg_mem ha) fun r hr a ha => ?_
  refine inOv_ind hy (fun y => Z.InOv v (m + n) (r • Z.loc v a * y)) (by simp only [zero_mul, mul_zero, smul_zero]; exact zero_mem _)
    (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
    (fun a ha => by rw [mul_neg]; exact neg_mem ha) fun r' hr' b hb => ?_
  rw [smul_mul_smul_comm, ← map_mul]
  exact inOv_gen (by simpa using vd_mul hr hr') (Z.maxO.1.mul_mem _ ha _ hb)

theorem inOv_smul_iff {k n : ℕ} {c : Kv v} (hc : Valued.v c = WithZero.exp (-(k : ℤ)))
    {x : Z.Dv v} : Z.InOv v (k + n) (c • x) ↔ Z.InOv v n x := by
  have hc0 := ne_zero_of_valued hc
  have hv : ∀ r : Kv v, VDeep v ((k + n : ℕ) : ℤ) (c * r) ↔ VDeep v n r := fun r => by
    rw [Nat.cast_add, vdeep_mul_of_eq hc]
  constructor
  · intro h
    have := inOv_ind h (fun y => Z.InOv v n (c⁻¹ • y)) (by simp only [zero_mul, mul_zero, smul_zero]; exact zero_mem _)
      (fun a b ha hb => by rw [smul_add]; exact add_mem ha hb)
      (fun a ha => by rw [smul_neg]; exact neg_mem ha) fun r hr a ha => by
        rw [smul_smul]
        refine inOv_gen ((hv _).1 ?_) ha
        rwa [mul_inv_cancel_left₀ hc0]
    rwa [inv_smul_smul₀ hc0] at this
  · intro h
    exact inOv_ind h (fun y => Z.InOv v (k + n) (c • y)) (by simp only [zero_mul, mul_zero, smul_zero]; exact zero_mem _)
      (fun a b ha hb => by rw [smul_add]; exact add_mem ha hb)
      (fun a ha => by rw [smul_neg]; exact neg_mem ha) fun r hr a ha => by
        rw [smul_smul]; exact inOv_gen ((hv _).2 hr) ha

theorem inOv_mono {m n : ℕ} (h : m ≤ n) {x : Z.Dv v} (hx : Z.InOv v n x) : Z.InOv v m x :=
  inOv_ind hx (Z.InOv v m) (zero_mem _) (fun _ _ => add_mem) (fun _ => neg_mem)
    fun _ hr _ hy => inOv_gen (vd_mono hr (by exact_mod_cast h)) hy

end Lat

/-! ## The involution -/

namespace Inv

variable (I : Invol Z)

/-- `|r|`. -/
def den : ℕ := I.r.natAbs

theorem den_ne : den I ≠ 0 := Int.natAbs_ne_zero.2 I.neg.ne

theorem den_eq : ((den I : ℕ) : ℤ) = -I.r := Int.ofNat_natAbs_of_nonpos I.neg.le

theorem sq' : I.s * -I.s = ((den I : ℕ) : Z.D) := by
  rw [mul_neg, I.sq, ← Int.cast_neg, ← den_eq, Int.cast_natCast]

theorem den_ne' : ((den I : ℕ) : Z.D) ≠ 0 := by
  have : CharZero Z.D := charZero_of_injective_algebraMap (algebraMap ℚ Z.D).injective
  exact Nat.cast_ne_zero.2 (den_ne I)

theorem s_ne : I.s ≠ 0 := fun h => den_ne' I (by rw [← sq', h, zero_mul])

theorem inv_s : I.s⁻¹ = ((den I : ℕ) : ℚ)⁻¹ • -I.s := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_smul_comm, sq', ← map_natCast (algebraMap ℚ Z.D), Algebra.smul_def,
    ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (den_ne I)), map_one]

/-- `s` as a unit. -/
def u : Z.Dˣ := Units.mk0 I.s (s_ne I)

theorem u_sq (x : Z.Dˣ) : u I * (u I * x * (u I)⁻¹) * (u I)⁻¹ = x := by
  have h : u I * u I * x = x * (u I * u I) := Units.ext (by
    simp only [Units.val_mul, u, Units.val_mk0, I.sq]; exact (Int.cast_commute _ _).eq)
  calc _ = u I * u I * x * (u I * u I)⁻¹ := by group
    _ = x := by rw [h, mul_inv_cancel_right]

/-- `c` on `G(ℚ)`. -/
def cG : Z.G →* Z.G := conjKer (nrd Z.φ) (u I)

theorem val_cG (g : Z.G) : val (cG I g) = I.s * val g * I.s⁻¹ := rfl

theorem cG_cG (g : Z.G) : cG I (cG I g) = g := Subtype.ext (u_sq I _)

theorem val_t (g : Z.G) : val (g * (cG I g)⁻¹) = I.tOf g := by
  rw [← map_inv]
  change val g * (I.s * val g⁻¹ * I.s⁻¹) = _
  simp only [Invol.tOf, mul_assoc]

theorem cG_of_commute {g : Z.G} (h : Commute (val g) I.s) : cG I g = g :=
  Subtype.ext (Units.ext (by
    change I.s * val g * I.s⁻¹ = val g
    rw [← h.eq, mul_inv_cancel_right₀ (s_ne I)]))

/-- `s` as a unit of `D_v`. -/
def uv (v : Place) : (Z.Dv v)ˣ := Units.map (Z.loc v).toMonoidHom (u I)

/-- `c` on `G_v`. -/
def cV (v : Place) : Z.Gv v →* Z.Gv v := conjKer (nrdBase Z.φ (Kv v)) (uv I v)

theorem lval_cV {v : Place} (g : Z.Gv v) :
    Z.lval (cV I v g) = Z.loc v I.s * Z.lval g * Z.loc v I.s⁻¹ := rfl

theorem cV_cV {v : Place} (g : Z.Gv v) : cV I v (cV I v g) = g := by
  refine Subtype.ext ?_
  have h : uv I v * uv I v * g.1 = g.1 * (uv I v * uv I v) := Units.ext (by
    simp only [Units.val_mul]
    change Z.loc v I.s * Z.loc v I.s * _ = _ * (Z.loc v I.s * Z.loc v I.s)
    rw [← map_mul, I.sq, map_intCast]; exact (Int.cast_commute _ _).eq)
  change uv I v * (uv I v * g.1 * (uv I v)⁻¹) * (uv I v)⁻¹ = g.1
  calc _ = uv I v * uv I v * g.1 * (uv I v * uv I v)⁻¹ := by group
    _ = g.1 := by rw [h, mul_inv_cancel_right]

theorem cV_toLoc (v : Place) (g : Z.G) : cV I v (Z.toLoc v g) = Z.toLoc v (cG I g) :=
  Subtype.ext (Units.ext (by
    change Z.loc v I.s * Z.loc v (val g) * Z.loc v I.s⁻¹ = Z.loc v (I.s * val g * I.s⁻¹)
    rw [map_mul, map_mul]))

/-- `ord_v r`. -/
def loss (v : Place) : ℕ := (den I).factorization v.prime

theorem loss_eq_zero {v : Place} (h : ¬ (v.prime : ℤ) ∣ I.r) : loss I v = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h' => h (Int.ofNat_dvd_left.2 h')

theorem inOv_conj {v : Place} {n : ℕ} {x : Z.Dv v} (hx : Z.InOv v (loss I v + n) x) :
    Z.InOv v n (Z.loc v I.s * x * Z.loc v I.s⁻¹) := by
  rw [← inOv_smul_iff (k := loss I v) (valued_natCast (den_ne I))]
  have h1 := inOv_mul (inOv_mul (inOv_loc (v := v) I.mem) hx)
    (inOv_loc (v := v) (neg_mem I.mem))
  rw [zero_add, add_zero] at h1
  convert h1 using 1
  have e : -I.s = den I • I.s⁻¹ := by
    rw [inv_s, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (den_ne I))]
  rw [e, map_nsmul, mul_smul_comm, Nat.cast_smul_eq_nsmul]

theorem inK_cV {v : Place} {n : ℕ} {g : Z.Gv v} (h : Z.InK v (loss I v + n) g) :
    Z.InK v n (cV I v g) := by
  have e : Z.lval (cV I v g) - 1 = Z.loc v I.s * (Z.lval g - 1) * Z.loc v I.s⁻¹ := by
    rw [lval_cV, mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel₀ (s_ne I), map_one]
  rw [Setup.InK, e]; exact inOv_conj I h

/-- The level `|r|`. -/
def lev : Lev := ⟨den I, den_ne I⟩

theorem inKn_cV {v : Place} {n : ℕ} (hn : n ≠ 0) {g : Z.Gv v} (h : Z.InKn v (den I * n) g) :
    Z.InKn v n (cV I v g) := inK_cV I ((inKn_mul (den_ne I) hn).1 h)

end Inv

/-! ## On the adeles and the completion -/

namespace Ctx

variable (W : Ctx Z)

theorem finite_cV (x : W.X.A) : {v : Place | ¬ Z.InK v 0 (Inv.cV W.I v (W.X.comp v x))}.Finite :=
  (((W.X.range _).1 ⟨x, fun _ => rfl⟩).union (finite_dvd (Inv.den_ne W.I))).subset fun v hv => by
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    refine hv (Inv.inK_cV W.I ?_)
    rw [Inv.loss, Nat.factorization_eq_zero_of_not_dvd h.2]; exact h.1

/-- `c` on `G(𝔸_f)`. -/
def cA : W.X.A →* W.X.A where
  toFun x := ((W.X.range _).2 (W.finite_cV x)).choose
  map_one' := W.X.ext _ _ fun v => by rw [((W.X.range _).2 (W.finite_cV 1)).choose_spec]; simp
  map_mul' x y := W.X.ext _ _ fun v => by
    rw [map_mul, ((W.X.range _).2 (W.finite_cV x)).choose_spec,
      ((W.X.range _).2 (W.finite_cV y)).choose_spec,
      ((W.X.range _).2 (W.finite_cV (x * y))).choose_spec]; simp

theorem comp_cA (v : Place) (x : W.X.A) :
    W.X.comp v (W.cA x) = Inv.cV W.I v (W.X.comp v x) :=
  ((W.X.range _).2 (W.finite_cV x)).choose_spec v

theorem cA_cA (x : W.X.A) : W.cA (W.cA x) = x :=
  W.X.ext _ _ fun v => by rw [comp_cA, comp_cA, Inv.cV_cV]

theorem cA_incl (v : Place) (g : Z.Gv v) : W.cA (W.X.incl v g) = W.X.incl v (Inv.cV W.I v g) :=
  W.X.ext _ _ fun w => by
    rw [comp_cA]
    by_cases h : w = v
    · subst h; simp [W.X.comp_incl]
    · simp [W.X.comp_incl_ne v w h]

theorem cA_out (v : Place) (x : W.X.A) : W.cA (W.out v x) = W.out v (W.cA x) :=
  W.X.ext _ _ fun w => by
    by_cases h : w = v
    · subst h; simp [comp_cA, comp_out]
    · rw [comp_cA, W.comp_out_ne h, W.comp_out_ne h, comp_cA]

theorem cA_mem_K {n : Lev} {x : W.X.A} (hx : x ∈ W.K ((Inv.lev W.I).mul n)) : W.cA x ∈ W.K n :=
  W.mem_K.2 fun v => by rw [comp_cA]; exact Inv.inKn_cV W.I n.2 (W.mem_K.1 hx v)

theorem cA_ι (g : Z.G) : W.cA (W.X.θ (W.X.ι g)) = W.X.θ (W.X.ι (Inv.cG W.I g)) :=
  W.X.ext _ _ fun v => by rw [comp_cA, W.X.θ_ι, W.X.θ_ι, Inv.cV_toLoc]

theorem exists_cE : ∃ F : W.X.E →* W.X.E, Continuous F ∧
    ∀ g, F (W.X.ι g) = (W.X.ι.comp (Inv.cG W.I)) g := by
  let L0 : Lev := (Inv.lev W.I).mul lev1
  have hopen : ∀ n : Lev, IsOpen (((W.K n).comap W.X.θ : Subgroup W.X.E) : Set W.X.E) :=
    fun n => (W.isOpen_K n).preimage W.X.continuous_θ
  have hmem : ∀ g, W.X.θ (W.X.ι g) ∈ W.K L0 → W.X.θ (W.X.ι (Inv.cG W.I g)) ∈ W.K1 :=
    fun g hg => by rw [← cA_ι]; exact W.cA_mem_K hg
  refine exists_extension W.X.basisE W.X.dense_ι _ (fun V hV => ?_) (hopen L0) W.isCompact_Δ hmem
  let f : Z.Gamma →* W.X.E := (W.X.ι.comp (Inv.cG W.I)).comp (Subgroup.subtype _)
  let H : Subgroup Z.Gamma := ((W.K L0).comap W.X.θ).comap (W.X.ι.comp (Subgroup.subtype _))
  have hH : H.FiniteIndex := finiteIndex_comap (W.X.ι.comp (Subgroup.subtype _)) W.isCompact_Δ
    (fun g => (W.gam g).2) (hopen L0)
  have hH' : (V.comap (f.comp H.subtype)).FiniteIndex :=
    finiteIndex_comap _ W.isCompact_Δ (fun g => hmem _ g.2) hV
  have hidx : ((V.comap (f.comp H.subtype)).map H.subtype).FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨U, hU, hU'⟩ := W.X.universal _ hidx
  refine ⟨U ⊓ W.Δ, hU.inter W.isOpen_Δ, fun g hg => ?_⟩
  have hgam : g ∈ arith Z.φ Z.maxO.1 ∅ := (W.api.mem_gamma g).2 ((W.mem_Kn_iff (n := lev1)).2 hg.2)
  obtain ⟨h, hh, e⟩ := (hU' ⟨g, hgam⟩).1 hg.1
  have : (h : Z.Gamma).1 = g := congrArg Subtype.val e
  rw [← this]; exact hh

/-- `c` on `Ghat`. -/
def cE : W.X.E →* W.X.E := W.exists_cE.choose

theorem continuous_cE : Continuous W.cE := W.exists_cE.choose_spec.1

theorem cE_ι (g : Z.G) : W.cE (W.X.ι g) = W.X.ι (Inv.cG W.I g) := W.exists_cE.choose_spec.2 g

theorem cE_cE (e : W.X.E) : W.cE (W.cE e) = e :=
  ext_dense W.X.dense_ι (a := fun e => W.cE (W.cE e)) (b := id)
    (W.continuous_cE.comp W.continuous_cE) continuous_id
    (fun g => by simp [cE_ι, Inv.cG_cG]) e

theorem cE_mem {n : Lev} {e : W.X.E} (he : W.X.θ e ∈ W.K ((Inv.lev W.I).mul n)) :
    W.X.θ (W.cE e) ∈ W.K n := by
  have hopen : ∀ n : Lev, IsOpen (((W.K n).comap W.X.θ : Subgroup W.X.E) : Set W.X.E) :=
    fun n => (W.isOpen_K n).preimage W.X.continuous_θ
  let U : Subgroup W.X.E := ((W.K n).comap W.X.θ).comap W.cE ⊓ (W.K ((Inv.lev W.I).mul n)).comap W.X.θ
  obtain ⟨g, hg⟩ := exists_near W.X.dense_ι (U := U) ((hopen n).preimage W.continuous_cE |>.inter (hopen _)) e
  have h1 : W.X.θ (W.X.ι g) ∈ W.K ((Inv.lev W.I).mul n) := by
    simpa using mul_mem he hg.2
  have h2 : W.X.θ (W.cE (W.X.ι g)) ∈ W.K n := by
    rw [cE_ι, ← cA_ι]; exact W.cA_mem_K h1
  simpa using mul_mem h2 (inv_mem hg.1)

/-- `c` on `Ghat` lies over `c` on `G(𝔸_f)`, up to every congruence subgroup. -/
theorem θ_cE (n : Lev) (e : W.X.E) : (W.X.θ (W.cE e))⁻¹ * W.cA (W.X.θ e) ∈ W.K n := by
  let m : Lev := (Inv.lev W.I).mul n
  have hopen : IsOpen (((W.K m).comap W.X.θ : Subgroup W.X.E) : Set W.X.E) :=
    (W.isOpen_K m).preimage W.X.continuous_θ
  obtain ⟨g, hg⟩ := exists_near W.X.dense_ι hopen e
  have h1 := W.cE_mem hg
  have h2 := W.cA_mem_K hg
  rw [map_mul, map_inv, map_mul, map_inv, cE_ι, ← cA_ι] at h1
  rw [map_mul, map_inv, map_mul, map_inv] at h2
  simpa [mul_assoc] using mul_mem h1 (inv_mem h2)

end Ctx

end

end LayerExclusion.L
end
