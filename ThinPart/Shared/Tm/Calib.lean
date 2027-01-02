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

public import ThinPart.Shared.Tm.Unit
public import ThinPart.Shared.Tm.Mass
public import ThinPart.OrbitGeom.TFull
public import ThinPart.LieArith.Geom

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open OrbitGeom.Tor (pure)
open scoped Classical

noncomputable section

open IntermediateField (subgroupEquivAlgEquiv)
open NumberField NumberField.Units NumberField.InfinitePlace AddSubgroup

section gen
variable {G M A κ : Type} [Group G] [Fintype G] [AddCommGroup M] [AddCommGroup A]
  [Module.Free ℤ A] [Module.Finite ℤ A] [Module.Free ℤ M] [Module.Finite ℤ M] [Fintype κ]

/-- `ext0` as a homomorphism. -/
def ext0H (H : Subgroup G) (a : Act G M) : M →+ ((G ⧸ H) → M) :=
  AddMonoidHom.mk' (ext0 H a) fun _ _ => funext fun _ => map_add _ _ _

/-- The covolume of the range of a parametrized lattice. -/
theorem vol_range {φ : (κ → ℤ) →+ A} {f : A →+ (κ → ℝ)} {B : κ → κ → ℝ}
    (h : ∀ c, f (φ c) = rowE B c) (hB : adet B ≠ 0) : vol f φ.range = adet B := by
  rw [AddMonoidHom.range_eq_map, vol_map φ f fun c _ e => (emb_rowE hB).inj (by
    rw [← h, e, map_zero, map_zero]), vol_congr (g := rowE B) fun c _ => h c, vol_rowE]

theorem hom_ext_single {C : Type} [AddCommGroup C] {φ ψ : (κ → ℤ) →+ C} (h : ∀ i, φ (Pi.single i 1) = ψ (Pi.single i 1)) :
    φ = ψ :=
  AddMonoidHom.toIntLinearMap_injective ((Pi.basisFun ℤ κ).ext fun i => by simpa using h i)

theorem adet_scale (r : κ → ℝ) (B : κ → κ → ℝ) :
    adet (fun i j => r j * B i j) = |∏ j, r j| * adet B := by
  rw [adet, adet, ← abs_mul]; exact congrArg abs (Matrix.det_mul_row r (Matrix.of B))

theorem finrank_tinv_perm_le (H : Subgroup G) (a : Act G M) :
    finrank ℤ (tinv a (perm H)) ≤ finrank ℤ M :=
  LinearMap.finrank_le_finrank_of_injective
    (f := ((ev0 H M).comp (tinv a (perm H)).subtype).toIntLinearMap)
    ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (ev0_inj H a x.2.2 hx))

theorem map_nsmul_of_fix {C : Type} [AddCommGroup C] {H : Subgroup G} {a : Act G M} {b : Act G C}
    {f : M →+ C} (hf : Hom a b f) {c : M} (hc : c ∈ a.fix H) :
    f (Nat.card H • c) = ∑ g : H, b g (f c) := by
  rw [← a.nrm_of_mem hc, Act.nrm_app, map_sum]
  exact sum_congr rfl fun g _ => hf g c

end gen

section fld
variable {K : Type} [Field K] [NumberField K]

/-- The weighted logarithms. -/
def wlH : Fld K →+ (InfinitePlace K → ℝ) :=
  AddMonoidHom.mk' (fun x => wlog x 0) fun x y => by simpa using wlog_add x y 0 0

theorem wlog_eq (x : Fld K) (t : ℤ) : wlog x t = wlH x + t • fun w => (w.mult : ℝ) := by
  ext w; change _ = wlog x 0 w + _; simp [wlog]; ring

theorem wlog_sum {κ : Type} (s : Finset κ) (x : κ → Fld K) (t : ℤ) :
    wlog (∑ i ∈ s, x i) (s.card * t) = ∑ i ∈ s, wlog (x i) t := by
  simp only [wlog_eq, map_sum, sum_add_distrib, sum_const, mul_smul, natCast_zsmul]

theorem mult_le_two (w : InfinitePlace K) : (w.mult : ℝ) ≤ 2 := by
  unfold mult; split_ifs <;> norm_num

end fld

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L] (H : Subgroup (L ≃ₐ[k] L))

/-- The place below. -/
abbrev dn (w : InfinitePlace L) : InfinitePlace (FF H) := w.comap (algebraMap (FF H) L)

/-- A place above. -/
def abv' (v : InfinitePlace (FF H)) : InfinitePlace L :=
  (comap_surjective (k := FF H) (K := L) v).choose

theorem dn_abv' (v : InfinitePlace (FF H)) : dn H (abv' H v) = v :=
  (comap_surjective (k := FF H) (K := L) v).choose_spec

theorem dn_eq_iff (w w' : InfinitePlace L) : dn H w = dn H w' ↔ ∃ g ∈ H, g • w = w' := by
  have key : ∀ (g : H) (w : InfinitePlace L),
      subgroupEquivAlgEquiv H g • w = (g : L ≃ₐ[k] L) • w := fun g w => by
    ext x; rw [InfinitePlace.smul_apply, InfinitePlace.smul_apply, ← AlgEquiv.aut_inv, ← map_inv]; rfl
  rw [← mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    obtain ⟨g, rfl⟩ := (subgroupEquivAlgEquiv H).surjective σ
    exact ⟨g, g.2, (key g w).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨subgroupEquivAlgEquiv H ⟨g, hg⟩, key _ w⟩

theorem mem_ofU_incF {x : Fld (FF H)} : incF H x ∈ ofU.range ↔ x ∈ ofU.range := by
  rw [mem_ofU, mem_ofU]
  refine ⟨fun h v => ?_, fun h w => (ordH_incF_eq_zero H w x).2 (h _)⟩
  rw [← und_abv H v]; exact (ordH_incF_eq_zero H _ x).1 (h _)

/-- The ratio of multiplicities. -/
def mrat (v : InfinitePlace (FF H)) : ℝ := (abv' H v).mult / v.mult

theorem mrat_bounds (v : InfinitePlace (FF H)) : 1 ≤ mrat H v ∧ mrat H v ≤ 2 := by
  have h := mult_comap_le (algebraMap (FF H) L) (abv' H v)
  change (dn H _).mult ≤ _ at h
  rw [dn_abv'] at h
  have h0 : (0 : ℝ) < v.mult := Nat.cast_pos.2 mult_pos
  exact ⟨(one_le_div h0).2 (Nat.cast_le.2 h),
    (div_le_self (Nat.cast_nonneg _) one_le_mult).trans (mult_le_two _)⟩

theorem wlog_incF (x : Fld (FF H)) (t : ℤ) (v : InfinitePlace (FF H)) :
    wlog (incF H x) t (abv' H v) = mrat H v * wlog x t v := by
  have : lgH (abv' H v) (incF H x) = lgH v x := by
    conv_rhs => rw [← dn_abv' H v]
    rfl
  rw [wlog, wlog, this, mrat]; field_simp [mult_coe_ne_zero (w := v)]

/-- The chart at the chosen places. -/
def chF : (((L ≃ₐ[k] L) ⧸ H) → InfinitePlace L → ℝ) →ₗ[ℝ] (InfinitePlace (FF H) → ℝ) :=
  LinearMap.funLeft ℝ ℝ (abv' H) ∘ₗ LinearMap.proj ((1 : L ≃ₐ[k] L) : (L ≃ₐ[k] L) ⧸ H)

/-- Pullback of integer functions. -/
def pbF : (InfinitePlace (FF H) → ℤ) →+ (InfinitePlace L → ℤ) :=
  AddMonoidHom.mk' (fun c w => c (dn H w)) fun _ _ => rfl

theorem pbF_mem (c : InfinitePlace (FF H) → ℤ) :
    pbF H c ∈ (pact (L ≃ₐ[k] L) (InfinitePlace L) ℤ).fix H := fun g hg => funext fun w =>
  congrArg c ((dn_eq_iff H _ _).2 ⟨g, hg, smul_inv_smul g w⟩)

theorem vol_ref : vol ((chF H).toAddMonoidHom.comp (tmap (cst _)))
    (tinv (pact (L ≃ₐ[k] L) (InfinitePlace L) ℤ) (perm H)) = 1 := by
  set a := pact (L ≃ₐ[k] L) (InfinitePlace L) ℤ
  have e : tinv a (perm H) = ((ext0H H a).comp (pbF H)).range := by
    ext f
    refine ⟨fun hf => ⟨fun v => ev0 H _ f (abv' H v), ?_⟩, ?_⟩
    · change ext0 H a (pbF H fun v => ev0 H _ f (abv' H v)) = f
      refine sub_eq_zero.1 (ev0_inj H a (sub_mem (ext0_mem H a (pbF_mem H _)).2 hf.2) ?_)
      rw [map_sub, sub_eq_zero, ev0_ext0 H a (pbF_mem H _)]
      refine funext fun w => ?_
      obtain ⟨g, hg, e⟩ := (dn_eq_iff H w (abv' H (dn H w))).1 (dn_abv' H _).symm
      have := congrFun (ev0_mem H a hf.2 g hg) (g • w)
      rw [pact_app, inv_smul_smul, e] at this
      exact this.symm
    · rintro ⟨c, rfl⟩; exact ext0_mem H a (pbF_mem H c)
  rw [e, vol_range (B := std _) (fun c => funext fun v => ?_) (by rw [adet_one]; exact one_ne_zero),
    adet_one]
  rw [rowE_app, cmb_id]
  change ((ev0 H _ (ext0 H a (pbF H c)) (abv' H v) : ℤ) : ℝ) = _
  rw [ev0_ext0 H a (pbF_mem H c)]
  exact congrArg (fun v => (c v : ℝ)) (dn_abv' H v)

theorem urz_fix {c : InfinitePlace L → ℤ} {x : Fld (FF H)} {t : ℤ}
    (h : (urz k L).e c = wlog (incF H x) t) : c ∈ (urz k L).a.fix H := fun g hg =>
  (urz k L).emb.inj (by
    rw [(urz k L).hom, h, ← wlog_gact, (mem_incF H _).1 ⟨x, rfl⟩ g hg])

theorem wlog_incF_congr {x y : Fld (FF H)} {t : ℤ} (h : wlog x t = wlog y t) :
    wlog (incF H x) t = wlog (incF H y) t := funext fun w => by
  have key : ∀ y : Fld (FF H), wlog (incF H y) t w = (w.mult : ℝ) / (dn H w).mult * wlog y t (dn H w) :=
    fun y => by
      change _ = _ * ((dn H w).mult * (lgH w (incF H y) + _))
      rw [wlog]; field_simp [mult_coe_ne_zero (w := dn H w)]
  rw [key, key, h]

theorem exists_nrm {c : InfinitePlace L → ℤ} (hc : c ∈ (urz k L).a.fix H) :
    ∃ d, wlog (incF H (uval (FF H) d)) (uext d) = (urz k L).e (Nat.card H • c) := by
  have hn : (gact k L).nrm H (uval L c) ∈ ofU.range :=
    sum_mem fun (g : H) _ => gact_stable_ofU (k := k) g _ (uval_mem c)
  obtain ⟨x, hx⟩ := (mem_incF H _).2 ((gact k L).nrm_mem H (uval L c))
  rw [← hx] at hn
  obtain ⟨d, hd, hd'⟩ := exists_uval ((mem_ofU_incF H).1 hn) (Fintype.card H * uext c)
  refine ⟨d, ?_⟩
  rw [uemb_eq, hd] at hd'
  rw [hd, wlog_incF_congr H hd', hx, map_nsmul_of_fix (urz k L).hom hc, Act.nrm_app, ← card_univ,
    wlog_sum]
  exact sum_congr rfl fun g _ => by rw [wlog_gact, urz_e]

/-- **Calibration of the regulator.** -/
theorem reg_perm_cmp :
    |log (reg (urz k L) (perm H)) - log (regulator (FF H))| ≤
      finrank ℚ L * (3 + log (Fintype.card (L ≃ₐ[k] L))) := by
  set R := urz k L
  set a := R.a
  set T := tinv a (perm H)
  choose b hb using fun i : InfinitePlace (FF H) =>
    exists_uval ((mem_ofU_incF H).2 (uval_mem (Pi.single i 1))) (uext (Pi.single i 1 : _ → ℤ))
  let ψ : (InfinitePlace (FF H) → ℤ) →+ (InfinitePlace L → ℤ) :=
    (Fintype.linearCombination ℤ b).toAddMonoidHom
  let r : (InfinitePlace (FF H) → ℤ) →+ (InfinitePlace L → ℝ) :=
    AddMonoidHom.mk' (fun c => wlog (incF H (uval _ c)) (uext c)) fun c d => by
      rw [map_add, map_add, ← wlog_add]; rfl
  have hψ : ∀ c, R.e (ψ c) = wlog (incF H (uval _ c)) (uext c) := fun c =>
    DFunLike.congr_fun (hom_ext_single (φ := R.e.comp ψ) (ψ := r) fun i => by
      simpa [ψ, r, R, urz, rzOf] using (hb i).2) c
  have hfix : ∀ c, ψ c ∈ a.fix H := fun c => urz_fix H (hψ c)
  set φ := (ext0H H a).comp ψ
  have hle : φ.range ≤ T := by rintro _ ⟨c, rfl⟩; exact ext0_mem H a (hfix c)
  have hcard : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hidx : IdxLe φ.range T (Nat.card H ^ Fintype.card (InfinitePlace L)) := by
    refine (idxLe_of_nsmul hcard fun f hf => ?_).mono (Nat.pow_le_pow_right hcard.bot_lt ?_)
    · obtain ⟨d, hd⟩ := exists_nrm H (ev0_mem H a hf.2)
      refine ⟨d, sub_eq_zero.1 (ev0_inj H a (sub_mem (hle ⟨d, rfl⟩).2 (nsmul_mem hf.2 _)) ?_)⟩
      rw [map_sub, sub_eq_zero, map_nsmul]
      exact (ev0_ext0 H a (hfix d)).trans (R.emb.inj ((hψ d).trans hd))
    · exact (finrank_tinv_perm_le H a).trans_eq (finrank_fintype_fun_eq_card ℤ)
  set B : InfinitePlace (FF H) → InfinitePlace (FF H) → ℝ := fun i j => mrat H j * umat _ i j
  have hr1 : 1 ≤ ∏ v, mrat H v := one_le_prod₀ fun v _ => (mrat_bounds H v).1
  have hB : adet B = (∏ v, mrat H v) * (finrank ℚ (FF H) * regulator (FF H)) := by
    rw [adet_scale, abs_of_pos (by linarith), adet_umat]
  have hF : (1 : ℝ) ≤ finrank ℚ (FF H) := Nat.one_le_cast.2 finrank_pos
  have hR := regulator_pos (FF H)
  have hB0 : 0 < adet B := by rw [hB]; positivity
  have hv : vol ((chF H).toAddMonoidHom.comp (tmap R.e)) φ.range = adet B := by
    refine vol_range (fun c => funext fun v => ?_) hB0.ne'
    change R.e (ev0 H _ (ext0 H a (ψ c))) (abv' H v) = _
    rw [ev0_ext0 H a (hfix c), hψ, wlog_incF, ← uemb_eq]
    simp [rowE, B, Fintype.linearCombination_apply, mul_sum, mul_left_comm]
  have key := (R.cmp (stable_top (G := L ≃ₐ[k] L) (X := _ ⧸ H))).vol_eq' (chF H)
  rw [vol_ref, mul_one] at key
  rw [vol_idx _ hle hidx.1, key] at hv
  change _ * reg R (perm H) = _ at hv
  have hreg := R.reg_pos (stable_top (G := L ≃ₐ[k] L) (X := _ ⧸ H))
  have hi0 : (1 : ℝ) ≤ φ.range.relIndex T := Nat.one_le_cast.2 hidx.1.bot_lt
  have l1 := congrArg log hv
  rw [hB, log_mul (by positivity) hreg.ne', log_mul (by positivity) (by positivity),
    log_mul (by positivity) hR.ne'] at l1
  have hΩ : (Fintype.card (InfinitePlace L) : ℝ) ≤ finrank ℚ L :=
    Nat.cast_le.2 LieArith.card_place_le
  have hΩ' : (Fintype.card (InfinitePlace (FF H)) : ℝ) ≤ finrank ℚ L :=
    (Nat.cast_le.2 (card_mono (FF H) L)).trans hΩ
  have l2 := log_le_mul_log hidx
  have l3 : log (Nat.card H) ≤ log (Fintype.card (L ≃ₐ[k] L)) :=
    log_le_log (Nat.cast_pos.2 hcard.bot_lt) (Nat.cast_le.2 (OrbitGeom.Tor.Fam.card_le_gal H))
  have l4 : (Fintype.card (InfinitePlace L) : ℝ) * log (Nat.card H) ≤
      finrank ℚ L * log (Fintype.card (L ≃ₐ[k] L)) :=
    mul_le_mul hΩ l3 (log_natCast_nonneg _) (Nat.cast_nonneg _)
  have l5 : log (∏ v, mrat H v) ≤ 2 * finrank ℚ L := by
    have : ∏ v, mrat H v ≤ 2 ^ Fintype.card (InfinitePlace (FF H)) := by
      simpa using prod_le_prod₀ (s := univ) (fun v _ => zero_le_one.trans (mrat_bounds H v).1)
        fun v _ => (mrat_bounds H v).2
    have := log_le_log (by linarith) this
    rw [log_pow] at this
    have := log_le_self (zero_le_two (α := ℝ))
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (InfinitePlace (FF H)))]
  have l6 : log (finrank ℚ (FF H)) ≤ finrank ℚ L :=
    (log_le_self (by linarith)).trans (Nat.cast_le.2
      (finrank_mul_finrank ℚ (FF H) L ▸ Nat.le_mul_of_pos_right _ finrank_pos))
  have := log_nonneg hi0
  have := log_nonneg hr1
  have := log_nonneg hF
  have := log_natCast_nonneg (Fintype.card (L ≃ₐ[k] L))
  have : (0 : ℝ) ≤ finrank ℚ L * log (Fintype.card (L ≃ₐ[k] L)) := by positivity
  rw [abs_le]; constructor <;> linarith

end

end Shared.Tm
