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

public import ThinPart.GapTheory.FiltDef

@[expose] public section

set_option linter.all false

/-!
# Local tools for the matrix constructor

Primes of `L` above a prime of `k`, normal congruence subgroups of a group of matrices with
bounded denominators, powers of almost scalar matrices, propagation of trivial conjugation
through generated algebras, and the continuity of polynomial functions.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Flt

open Matrix Finset Real NumberField ThinPart IsDedekindDomain
open Shared.Tor Shared.Torus
open Shared.Exp (und ram ram_pos ord_alg dp_alg_iff dp_alg_zero dp_alg mem_und ord_alg_unit
  rc_und exists_over)
open GapTheory.Lift (cj cj_add cj_smul cj_prod cj_unit LB Loc osm' mulVec_eq_sum IM)
open LieArith (intMat mem_intMat Den exists_den_fintype exists_nat_common)
open LevelTheory (logq logN logq_nonneg)
open LevelTheory.Place (ofPrime ds_ofPrime sum_mul_log_le sum_ord_le)
open scoped Classical

noncomputable section

/-! ### Primes above a prime -/

section Over
variable {k : Type} [Field k] [NumberField k] {L : Type} [Field L] [NumberField L] [Algebra k L]

variable (L) in
/-- The primes of `L` above `v`. -/
def abv (v : Pm k) : Finset (Pm L) := (pms L (rc_prime v).pos).filter (und k · = v)

theorem mem_abv {v : Pm k} {w : Pm L} : w ∈ abv L v ↔ und k w = v := by
  rw [abv, mem_filter, mem_pms]
  exact ⟨And.right, fun h => ⟨by rw [← h, rc_und], h⟩⟩

theorem absNorm_map (I : Ideal (𝓞 k)) :
    (I.map (algebraMap (𝓞 k) (𝓞 L))).absNorm = I.absNorm ^ Module.finrank k L := by
  rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 k) k (𝓞 L) L]

theorem sum_abv_le (v : Pm k) : ∑ w ∈ abv L v, logq w ≤ Module.finrank k L * logq v := by
  have hI : v.asIdeal.map (algebraMap (𝓞 k) (𝓞 L)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot v.ne_bot
  have := sum_mul_log_le hI (abv L v) (fun _ => 1) fun w hw => by
    obtain rfl := mem_abv.1 hw
    rw [pow_one, Ideal.dvd_iff_le]; exact Ideal.map_comap_le
  simp only [Nat.cast_one, one_mul] at this
  rwa [absNorm_map, Nat.cast_pow, log_pow] at this

theorem logq_pos (v : Pm k) : 0 < logq v :=
  log_pos (by exact_mod_cast LevelTheory.Place.two_le_absNorm v)

theorem card_abv_le (v : Pm k) : (abv L v).card ≤ Module.finrank k L := by
  have h : ∀ w ∈ abv L v, logq v ≤ logq w := fun w hw => by
    obtain rfl := mem_abv.1 hw
    have : w.asIdeal.LiesOver (und k w).asIdeal := ⟨rfl⟩
    have e := Ideal.absNorm_pow_inertiaDeg (und k w).asIdeal w.asIdeal
    have h2 := LevelTheory.Place.two_le_absNorm w
    refine log_le_log (by have := LevelTheory.Place.two_le_absNorm (und k w); positivity) ?_
    exact_mod_cast Nat.le_of_dvd (by omega) (e ▸ dvd_pow_self _ fun h0 => by
      rw [h0, pow_zero] at e; omega)
  have h3 := (sum_le_sum h).trans (sum_abv_le v)
  rw [sum_const, nsmul_eq_mul] at h3
  exact_mod_cast le_of_mul_le_mul_right h3 (logq_pos v)

theorem sum_ord_alg_le {a : 𝓞 k} (ha : a ≠ 0) (s : Finset (Pm L)) :
    ∑ w ∈ s, (ord w (algebraMap k L a) : ℝ) * logq w ≤ Module.finrank k L * logN a := by
  have ha' : algebraMap (𝓞 k) (𝓞 L) a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 ha
  have := sum_ord_le ha' s
  rwa [← Ideal.absNorm_span_singleton, show Ideal.span {algebraMap (𝓞 k) (𝓞 L) a} =
    (Ideal.span {a}).map (algebraMap (𝓞 k) (𝓞 L)) by rw [Ideal.map_span, Set.image_singleton],
    absNorm_map, Nat.cast_pow, log_pow, Ideal.absNorm_span_singleton] at this

theorem sum_ord_nat_le {m : ℕ} (hm : m ≠ 0) (s : Finset (Pm L)) :
    ∑ w ∈ s, (ord w (m : L) : ℝ) * logq w ≤ Module.finrank ℚ L * log m := by
  have := sum_ord_le (Nat.cast_ne_zero.2 hm : (m : 𝓞 L) ≠ 0) s
  rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    Nat.cast_pow, log_pow] at this
  simp only [map_natCast] at this
  exact this

/-- Depth one above `v` gives depth one at `v`. -/
theorem dp_one_of_alg {w : Pm L} {x : k} (h : Dp w 1 (algebraMap k L x)) : Dp (und k w) 1 x := by
  rw [dp_iff', ord_alg] at h
  rw [dp_iff']
  refine h.imp_left (map_eq_zero _).1 |>.imp_right fun h => ?_
  by_contra! h'
  have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (ram k w)) (show ord (und k w) x ≤ 0 by omega)
  omega

end Over

/-! ### Lattices in a local basis -/

section Bas
variable {k : Type} [Field k] [NumberField k] {D : ℕ} {M : Submodule (𝓞 k) (Vec D k)} {v : Pm k}

theorem inPow_iff (T : LB M v) {j : ℕ} {y : Vec D k} :
    Shared.InPow M v j y ↔ Dv v j (T.C *ᵥ y) := by
  have h0 : ∀ y, Loc v M y ↔ Dv v 0 (T.C *ᵥ y) := fun y =>
    T.loc_iff.trans (forall_congr' fun _ => dp_zero_iff.symm)
  constructor
  · rintro ⟨d, hd, hy⟩
    have key : ∀ z ∈ (v.asIdeal ^ j) • M, Dv v j (T.C *ᵥ z) := fun z hz => by
      refine Submodule.smul_induction_on hz (fun a ha z hz => ?_) fun _ _ h h' => ?_
      · rw [osm', mulVec_smul]; exact Dv.smul' (dp_coe_pow.2 ha) ((h0 z).1 (Loc.of_mem hz)) (by omega)
      · rw [mulVec_add]; exact h.add h'
    have := key _ hy
    rwa [osm', mulVec_smul, dv_smul_iff (Shared.Exp.ne_zero_of_nmem hd), ord_coe_eq_zero hd,
      sub_zero] at this
  · intro hy
    obtain ⟨a, ha, ha0, hai⟩ := LevelTheory.exists_unif_pow v j
    obtain ⟨d, hd, hdy⟩ := (h0 _).2 (show Dv v 0 (T.C *ᵥ ((a : k)⁻¹ • y)) by
      rw [mulVec_smul]; exact Dv.smul' ((ds_ofPrime v).1 hai) hy (by omega))
    refine ⟨d, hd, ?_⟩
    have := Submodule.smul_mem_smul ha hdy
    rwa [smul_comm a d, osm' a, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this

variable {L : Type} [Field L] [NumberField L] [Algebra k L]

theorem upv_mulVec (B : Mat D k) (y : Vec D k) :
    upv L (B *ᵥ y) = B.map (algebraMap k L) *ᵥ upv L y :=
  funext fun i => RingHom.map_mulVec _ _ _ _



/-- Coordinates over `L` in a local basis. -/
def co (T : LB M v) (z : Vec D L) : Vec D L := T.C.map (algebraMap k L) *ᵥ z

theorem co_upv (T : LB M v) (y : Vec D k) : co T (upv L y) = upv L (T.C *ᵥ y) :=
  (upv_mulVec _ _).symm

theorem co_add (T : LB M v) (z z' : Vec D L) : co T (z + z') = co T z + co T z' := mulVec_add ..

theorem co_smul (T : LB M v) (c : L) (z : Vec D L) : co T (c • z) = c • co T z := mulVec_smul ..

theorem eq_sum_co (T : LB M v) (z : Vec D L) :
    z = ∑ l, co T z l • upv L (T.B *ᵥ Pi.single l 1) := by
  have e : (T.B.map (algebraMap k L)) * T.C.map (algebraMap k L) = 1 := by
    rw [← Matrix.map_mul, T.bc, Matrix.map_one _ (map_zero _) (map_one _)]
  conv_lhs => rw [← one_mulVec z, ← e, ← mulVec_mulVec, GapTheory.Lift.mulVec_eq_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mulVec_single_one, mulVec_single_one]
  rfl

theorem dv_co {w : Pm L} (T : LB M (und k w)) {z : Vec D L} (hz : Loc w (extL L M) z) :
    Dv w 0 (co T z) := by
  obtain ⟨d, hd, hz⟩ := hz
  have key : ∀ z ∈ extL L M, Dv w 0 (co T z) := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      rw [co_upv]; exact fun l => (dp_alg_zero w _).2 (dp_zero_iff.2 (T.int y hy l))
    | zero => rw [co, mulVec_zero]; exact dv_zero
    | add z z' _ _ h h' => rw [co_add]; exact h.add h'
    | smul c z _ h => rw [osm', co_smul]; exact Dv.smul' (dp_coe w c) h le_rfl
  have := key _ hz
  rwa [osm', co_smul, dv_smul_iff (GapTheory.Lift.ne_zero_of_notMem hd), ord_coe_eq_zero hd,
    sub_zero] at this

/-- A linear image of a vector in terms of its coordinates. -/
theorem dm_map {n : ℕ} {w : Pm L} (T : LB M (und k w)) (τ : Vec D L →ₗ[L] Mat n L) {i c : ℤ}
    (h : ∀ l, Dm w c (τ (upv L (T.B *ᵥ Pi.single l 1)))) {z : Vec D L} (hz : Dv w i (co T z)) :
    Dm w (i + c) (τ z) := by
  rw [eq_sum_co T z, map_sum]
  exact dm_sum _ fun l _ => by rw [map_smul]; exact (h l).smul (hz l)

end Bas

/-! ### Normal congruence subgroups -/

section Kw
variable {L : Type} [Field L] [NumberField L] {n : ℕ} {X : Type} [Group X]
  {u : X →* (Mat n L)ˣ} {w : Pm L} {β : ℕ}

/-- The largest normal subgroup of elements congruent to `1` modulo `w ^ j`. -/
def kw (u : X →* (Mat n L)ˣ) (w : Pm L) (j : ℕ) : Subgroup X := ((cgG w j).comap u).normalCore

instance (j : ℕ) : (kw u w j).Normal := Subgroup.normalCore_normal _

theorem cg_of_kw {j : ℕ} {x : X} (h : x ∈ kw u w j) : Cg w j (u x) :=
  (mem_cgG.1 (Subgroup.mem_comap.1 (Subgroup.normalCore_le _ h))).1



theorem mem_kw (hu : ∀ x, Dm w (-β) (u x : Mat n L)) {j : ℕ} (hj : 1 ≤ j) {x : X}
    (h : Cg w (j + 2 * β) (u x)) : x ∈ kw u w j := fun y => by
  refine cgG_of_cg ?_ hj
  have e : ((u (y * x * y⁻¹) : (Mat n L)ˣ) : Mat n L) - 1 =
      (u y : Mat n L) * ((u x : Mat n L) - 1) * (u y⁻¹ : (Mat n L)ˣ) := by
    rw [mul_sub, sub_mul, mul_one, map_inv, Units.mul_inv, map_mul, map_mul, map_inv,
      Units.val_mul, Units.val_mul]
  change Dm w j _
  rw [e]; exact ((hu y).mul h).mul' (hu y⁻¹) (by omega)

theorem dm_iff_mlat {i : ℤ} {Z : Mat n L} : Z ∈ (ofPrime w).mlat n i ↔ Dm w i Z :=
  forall₂_congr fun _ _ => ds_ofPrime w

/-- The index of `kw`. -/
theorem index_kw_le (hu : ∀ x, Dm w (-β) (u x : Mat n L)) {j : ℕ} (hj : 1 ≤ j) :
    (kw u w j).index ≠ 0 ∧
      (kw u w j).index ≤ Ideal.absNorm w.asIdeal ^ (n * n * (j + 4 * β)) := by
  set Q := (ofPrime w).mlat n (-β)
  set Q' := (ofPrime w).mlat n (-β + (j + 4 * β : ℕ))
  obtain ⟨h0, h1⟩ := LevelTheory.Place.mlat_index_add (P := ofPrime w) (n := n) (-β) (j + 4 * β)
  have : Finite (Q ⧸ Q'.addSubgroupOf Q) := Nat.finite_of_card_ne_zero h0
  let f : X → Q := fun x => ⟨u x, dm_iff_mlat.2 (hu x)⟩
  obtain ⟨h2, h3⟩ := GapTheory.Sel.index_le_of_label (kw u w j)
    (fun x => (QuotientAddGroup.mk (f x) : Q ⧸ Q'.addSubgroupOf Q)) fun x y e => by
      have h4 : (u y : Mat n L) - u x ∈ Q' := by
        have := AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 e)
        rwa [← sub_eq_neg_add] at this
      refine mem_kw hu hj ?_
      have e' : ((u (x⁻¹ * y) : (Mat n L)ˣ) : Mat n L) - 1 =
          (u x⁻¹ : (Mat n L)ˣ) * ((u y : Mat n L) - u x) := by
        rw [mul_sub, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel,
          map_one, Units.val_one]
      change Dm w _ _
      rw [e']; exact (hu _).mul' (dm_iff_mlat.1 h4) (by push_cast; omega)
  exact ⟨h2, h3.trans h1⟩

end Kw

/-! ### Powers of almost scalar matrices -/

section Pow
variable {L : Type} [Field L] [NumberField L] {n : ℕ} {w : Pm L} {i : ℤ}

theorem dm_smul_one {c : L} (hc : Dp w 0 c) : Dm w 0 (c • (1 : Mat n L)) :=
  dm_one.smul' hc le_rfl

theorem dm_pow_sub {A B : Mat n L} (hA : Dm w 0 A) (hB : Dm w 0 B) (h : Dm w i (A - B)) (m : ℕ) :
    Dm w i (A ^ m - B ^ m) := by
  induction m with
  | zero => simpa using dm_zero
  | succ m ih =>
    rw [pow_succ, pow_succ, show A ^ m * A - B ^ m * B = A ^ m * (A - B) + (A ^ m - B ^ m) * B by
      noncomm_ring]
    exact ((hA.pow m).mul' h (by omega)).add (ih.mul' hB (by omega))

theorem dp_pow_sub {a b : L} (ha : Dp w 0 a) (hb : Dp w 0 b) (h : Dp w i (a - b)) (m : ℕ) :
    Dp w i (a ^ m - b ^ m) := by
  have h' : Dm w i (a • (1 : Mat 1 L) - b • 1) := by
    rw [← sub_smul]; exact dm_one.smul' h (by omega)
  have := dm_pow_sub (dm_smul_one ha) (dm_smul_one hb) h' m 0 0
  rwa [_root_.smul_pow, _root_.smul_pow, one_pow, ← sub_smul, Matrix.smul_apply, one_apply_eq,
    smul_eq_mul, mul_one] at this

/-- If `Z` has determinant one, `δ Z` is integral and `Z` almost commutes with all matrices,
then `Z ^ f` is almost `1` when `n ∣ f`. -/
theorem dm_pow_sub_one (hn : 0 < n) {Z : Mat n L} (hd : Z.det = 1) {δ : L} (hδ : δ ≠ 0)
    (hδ0 : Dp w 0 δ) (hZ : Dm w 0 (δ • Z)) {f : ℕ} (hf : n ∣ f)
    (h : ∀ b c, Dm w i (Z * Matrix.single b c (1 : L) - Matrix.single b c (1 : L) * Z)) :
    Dm w (i - f * ord w δ) (Z ^ f - 1) := by
  obtain ⟨t, rfl⟩ := hf
  let b0 : Fin n := ⟨0, hn⟩
  set γ := (δ • Z) b0 b0
  have hγ : Dp w 0 γ := hZ b0 b0
  have h1 : Dm w (i + ord w δ) (δ • Z - γ • (1 : Mat n L)) :=
    GapTheory.Lift.dm_sub_smul fun b c => by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact (h b c).smul' (dp_self w δ) (by omega)
  have h2 : Dp w (i + ord w δ) (γ ^ n - δ ^ n) := by
    have := GapTheory.Lift.dv_det_sub (GapTheory.Lift.Dm.im (dm_smul_one hγ))
      (GapTheory.Lift.Dm.im hZ) h1.comm
    rwa [det_smul, det_smul, det_one, mul_one, hd, mul_one, Fintype.card_fin] at this
  have h3 : Dp w (i + ord w δ) (γ ^ (n * t) - δ ^ (n * t)) := by
    rw [pow_mul, pow_mul]
    exact dp_pow_sub ((hγ.pow n).mono (by simp)) ((hδ0.pow n).mono (by simp)) h2 t
  have h4 : Dm w (i + ord w δ) ((γ ^ (n * t) - δ ^ (n * t)) • (1 : Mat n L)) :=
    dm_one.smul' h3 (by omega)
  have h5 := dm_pow_sub hZ (dm_smul_one hγ) h1 (n * t)
  rw [_root_.smul_pow, _root_.smul_pow, one_pow] at h5
  rw [sub_smul] at h4
  have h6 := h5.trans h4
  rw [← smul_sub, dm_smul_iff (pow_ne_zero _ hδ), ord_pow hδ] at h6
  have : 0 ≤ ord w δ := (dp_iff hδ).1 hδ0
  exact h6.mono (by omega)

end Pow

/-! ### Propagation of trivial conjugation -/

section Qc
variable {L : Type} [Field L] [NumberField L] {n : ℕ} {X : Type} [Group X]
  (u : X →* (Mat n L)ˣ) (w : Pm L) (H : X → ℤ → Prop)

/-- Conjugation moves `Z` by at most the amount measured by `H`, up to a fixed loss. -/
def Qc (Z : Mat n L) : Prop := ∃ c : ℕ, Dm w (-c) Z ∧ (∀ x, Dm w (-c) (cj (u x) Z)) ∧
  ∀ x i, H x i → Dm w (i - c) (cj (u x) Z - Z)

variable {u w H} {β : ℕ}

theorem Qc.of (hu : ∀ x, Dm w (-β) (u x : Mat n L)) {Z : Mat n L}
    (h : ∃ c : ℕ, ∀ x i, H x i → Dm w (i - c) (cj (u x) Z - Z)) : Qc u w H Z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨l, hl⟩ := exists_dm w Z
  refine ⟨c + (-l).toNat + 2 * β, hl.mono (by omega), fun x => ?_, fun x i hi =>
    (hc x i hi).mono (by omega)⟩
  have := hu x⁻¹
  rw [map_inv] at this
  exact ((hu x).mul hl).mul' this (by omega)

theorem Qc.smul {Z : Mat n L} (h : Qc u w H Z) (r : L) : Qc u w H (r • Z) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  have hr := dp_self w r
  refine ⟨c + (-ord w r).toNat, h1.smul' hr (by omega), fun x => ?_, fun x i hi => ?_⟩
  · rw [cj_smul]; exact (h2 x).smul' hr (by omega)
  · rw [cj_smul, ← smul_sub]; exact (h3 x i hi).smul' hr (by omega)

theorem Qc.add {Z Z' : Mat n L} (h : Qc u w H Z) (h' : Qc u w H Z') : Qc u w H (Z + Z') := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨c', h1', h2', h3'⟩ := h'
  refine ⟨c + c', (h1.mono (by omega)).add (h1'.mono (by omega)), fun x => ?_, fun x i hi => ?_⟩
  · rw [cj_add]; exact ((h2 x).mono (by omega)).add ((h2' x).mono (by omega))
  · rw [cj_add, add_sub_add_comm]
    exact ((h3 x i hi).mono (by omega)).add ((h3' x i hi).mono (by omega))

theorem Qc.mul {Z Z' : Mat n L} (h : Qc u w H Z) (h' : Qc u w H Z') : Qc u w H (Z * Z') := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨c', h1', h2', h3'⟩ := h'
  refine ⟨c + c', h1.mul' h1' (by omega), fun x => ?_, fun x i hi => ?_⟩
  · rw [cj_prod]; exact (h2 x).mul' (h2' x) (by omega)
  · rw [cj_prod, show cj (u x) Z * cj (u x) Z' - Z * Z' =
      (cj (u x) Z - Z) * cj (u x) Z' + Z * (cj (u x) Z' - Z') by noncomm_ring]
    exact ((h3 x i hi).mul' (h2' x) (by omega)).add (h1.mul' (h3' x i hi) (by omega))

theorem Qc.one : Qc u w H 1 := ⟨0, by simpa using dm_one, fun x => by rw [cj_unit]; simpa using dm_one,
  fun x i _ => by rw [cj_unit, sub_self]; exact dm_zero⟩

theorem Qc.zero : Qc u w H 0 := ⟨0, dm_zero, fun x => by simpa [cj] using dm_zero,
  fun x i _ => by simpa [cj] using dm_zero⟩

theorem Qc.sum {ι : Type*} (s : Finset ι) {f : ι → Mat n L} (h : ∀ l ∈ s, Qc u w H (f l)) :
    Qc u w H (∑ l ∈ s, f l) := sum_induction f _ (fun _ _ => Qc.add) Qc.zero h

theorem Qc.adjoin {s : Set (Mat n L)} (h : ∀ Z ∈ s, Qc u w H Z) {Z : Mat n L}
    (hZ : Z ∈ Algebra.adjoin L s) : Qc u w H Z := by
  induction hZ using Algebra.adjoin_induction with
  | mem Z hZ => exact h Z hZ
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact Qc.one.smul r
  | add _ _ _ _ h h' => exact h.add h'
  | mul _ _ _ _ h h' => exact h.mul h'

/-- A common bound for finitely many conditions. -/
theorem exists_common {ι : Type*} [Finite ι] {P : ι → ℕ → Prop}
    (hm : ∀ l c c', c ≤ c' → P l c → P l c') (h : ∀ l, ∃ c, P l c) : ∃ c, ∀ l, P l c := by
  have := Fintype.ofFinite ι
  choose c hc using h
  exact ⟨univ.sup c, fun l => hm l _ _ (le_sup (mem_univ l)) (hc l)⟩

end Qc

/-! ### Polynomial functions -/

section Lip
variable {L : Type} [Field L] [NumberField L] {n : ℕ} {X : Type} [Group X]
  (u : X →* (Mat n L)ˣ)

/-- The order of a natural number. -/
abbrev on (w : Pm L) (c : ℕ) : ℤ := ord w (c : L)

theorem on_mul (w : Pm L) {c d : ℕ} (hc : 0 < c) (hd : 0 < d) : on w (c * d) = on w c + on w d := by
  rw [on, Nat.cast_mul, ord_mul (Nat.cast_ne_zero.2 hc.ne') (Nat.cast_ne_zero.2 hd.ne')]

theorem on_nonneg (w : Pm L) {c : ℕ} (hc : 0 < c) : 0 ≤ on w c := ord_nat_nonneg w hc.ne'

/-- `f` has denominator dividing `c` and is continuous at `1` with loss `c`. -/
def LipAt (c : ℕ) (f : X → L) : Prop := ∀ w x, Dp w (-on w c) (f x) ∧
  ∀ i : ℕ, Cg w i (u x) → Dp w (i - on w c) (f x - f 1)

/-- `f` is controlled by some natural number. -/
def Lip (f : X → L) : Prop := ∃ c : ℕ, 0 < c ∧ LipAt u c f

variable {u} {f g : X → L}

theorem LipAt.mono {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (h : LipAt u c f) : LipAt u (c * d) f :=
  fun w x => by
    have := on_nonneg w hd
    rw [on_mul w hc hd]
    exact ⟨(h w x).1.mono (by omega), fun i hi => ((h w x).2 i hi).mono (by omega)⟩

theorem Lip.const (r : L) : Lip u fun _ => r := by
  obtain ⟨c, hc, h⟩ := exists_den_fintype fun _ : Unit => r
  exact ⟨c, hc, fun w x => ⟨dp_of_den hc (h ()), fun i _ => by rw [sub_self]; exact dp_zero w _⟩⟩

theorem Lip.add (hf : Lip u f) (hg : Lip u g) : Lip u fun x => f x + g x := by
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨d, hd, hg⟩ := hg
  have hg' := hg.mono hd hc
  rw [mul_comm] at hg'
  have hf' := hf.mono hc hd
  refine ⟨c * d, by positivity, fun w x => ⟨(hf' w x).1.add (hg' w x).1, fun i hi => ?_⟩⟩
  rw [add_sub_add_comm]; exact ((hf' w x).2 i hi).add ((hg' w x).2 i hi)

theorem Lip.mul (hf : Lip u f) (hg : Lip u g) : Lip u fun x => f x * g x := by
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨d, hd, hg⟩ := hg
  refine ⟨c * d, by positivity, fun w x => ?_⟩
  rw [on_mul w hc hd]
  refine ⟨(hf w x).1.mul' (hg w x).1 (by omega), fun i hi => ?_⟩
  rw [show f x * g x - f 1 * g 1 = (f x - f 1) * g x + f 1 * (g x - g 1) by ring]
  exact (((hf w x).2 i hi).mul' (hg w x).1 (by omega)).add
    ((hf w 1).1.mul' ((hg w x).2 i hi) (by omega))

theorem Lip.pow (hf : Lip u f) (m : ℕ) : Lip u fun x => f x ^ m := by
  induction m with
  | zero => simpa using Lip.const (u := u) 1
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem Lip.sum {ι : Type*} (s : Finset ι) {f : ι → X → L} (h : ∀ l ∈ s, Lip u (f l)) :
    Lip u fun x => ∑ l ∈ s, f l x := by
  induction s using Finset.induction_on with
  | empty => simpa using Lip.const (u := u) 0
  | insert l s hl ih =>
    simpa only [sum_insert hl] using (h l (mem_insert_self _ _)).add
      (ih fun l hl => h l (mem_insert_of_mem hl))

theorem Lip.prod {ι : Type*} (s : Finset ι) {f : ι → X → L} (h : ∀ l ∈ s, Lip u (f l)) :
    Lip u fun x => ∏ l ∈ s, f l x := by
  induction s using Finset.induction_on with
  | empty => simpa using Lip.const (u := u) 1
  | insert l s hl ih =>
    simpa only [prod_insert hl] using (h l (mem_insert_self _ _)).mul
      (ih fun l hl => h l (mem_insert_of_mem hl))

/-- A function with values in `L` given by a polynomial over an extension. -/
theorem lip_of_poly {F : Type} [Field F] (ι : L →+* F) {c : ℕ} (hc : 0 < c)
    (hu : ∀ w x, Dm w (-on w c) (u x : Mat n L)) (q : MvPolynomial (Fin n × Fin n) F)
    (h : ∀ x, ι (f x) = MvPolynomial.eval (fun p => ι ((u x : Mat n L) p.1 p.2)) q) : Lip u f := by
  letI := ι.toAlgebra
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap L F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ι.injective)
  have hρ' : ∀ (a : F) (r : L), ρ (a * ι r) = ρ a * r := fun a r => by
    rw [mul_comm, mul_comm (ρ a)]; exact ρ.map_smul r a
  have e : f = fun x => ∑ s ∈ q.support, ρ (q.coeff s) * ∏ p, (u x : Mat n L) p.1 p.2 ^ s p := by
    funext x
    have := congrArg ρ (h x)
    rw [show ρ (ι (f x)) = f x from LinearMap.congr_fun hρ (f x), MvPolynomial.eval_eq',
      map_sum] at this
    rw [this]
    exact sum_congr rfl fun s _ => by rw [← hρ']; simp
  rw [e]
  refine Lip.sum _ fun s _ => (Lip.const _).mul (Lip.prod _ fun p _ => Lip.pow ⟨c, hc, fun w x =>
    ⟨hu w x p.1 p.2, fun i hi => ?_⟩⟩ _)
  have := on_nonneg w hc
  have := (hi p.1 p.2).mono (show (i : ℤ) - on w c ≤ i by omega)
  simpa using this

end Lip

end

end GapTheory.Flt
