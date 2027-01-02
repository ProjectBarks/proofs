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

public import ThinPart.LevelTheory.Resid
public import ThinPart.LevelTheory.LocChar
public import ThinPart.Shared.Core

@[expose] public section

set_option linter.all false

/-!
# The reduction of a group acting on a Lie lattice
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Finset Matrix ThinPart Place NumberField Shared
open LieArith (regTest regTest_map)
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {G : Type} [Group G]

instance (v : Plc K) : Fact (chr v).Prime := ⟨resChar_prime v⟩

instance (v : Plc K) : CharP (Res (ofPrime v)) (chr v) :=
  (CharP.charP_iff_prime_eq_zero (resChar_prime v)).2 (by
    rw [← map_natCast (rq (ofPrime v)), rq_zero]
    have := (ds_coe_ofPrime v (a := (chr v : 𝓞 K)) (m := 1)).2
      (by rw [pow_one]; exact (natCast_mem_iff v _).2 dvd_rfl)
    exact_mod_cast this)

theorem chr_le (v : Plc K) : chr v ≤ Ideal.absNorm v.asIdeal :=
  Nat.le_of_dvd (by have := two_le_absNorm v; omega)
    ((natCast_mem_iff v _).1 (Ideal.absNorm_mem _))

theorem not_ds_of_notMem {v : Plc K} {a : 𝓞 K} (h : a ∉ v.asIdeal) : ¬ (ofPrime v).Ds 1 a :=
  fun h' => h (by simpa using (ds_coe_ofPrime v (m := 1)).1 h')

theorem ds_of_mem {v : Plc K} {a : 𝓞 K} (h : a ∈ v.asIdeal) : (ofPrime v).Ds 1 a :=
  (ds_coe_ofPrime v (m := 1)).2 (by simpa using h)

/-- A Lie lattice at a prime, in a local basis. -/
structure Site (Y : LatRep K D G) (c : Bracket D K) (v : Plc K) : Prop where
  hc : IsSemisimple c
  fg : Y.L.FG
  sp : Submodule.span K (Y.L : Set (Vec D K)) = ⊤
  br_mem : ∀ x ∈ Y.L, ∀ y ∈ Y.L, br c x y ∈ Y.L
  aut : ∀ g, PreservesBracket c (Y.ρ g)
  dual : SelfDualAt Y.L v c

namespace Site

variable (Y : LatRep K D G) (c : Bracket D K) (v : Plc K)

/-- The bracket in the local basis. -/
abbrev cb : Bracket D K := Ad.rebase c (Y.B v)

/-- The reduced bracket. -/
abbrev cr : Bracket D (Res (ofPrime v)) := rb (ofPrime v) (cb Y c v)

/-- Coordinates in the local basis. -/
abbrev co (x : Vec D K) : Vec D K := ((Y.B v)⁻¹ : (Mat D K)ˣ) *ᵥ x

/-- The matrix in the local basis. -/
abbrev cm (M : Mat D K) : Mat D K := cjm (Y.B v) M

/-- The reduction of a matrix. -/
abbrev red (M : Mat D K) : Mat D (Res (ofPrime v)) := rm (ofPrime v) (cm Y v M)

/-- The reduced representation. -/
def rrep : G →* Mat D (Res (ofPrime v)) where
  toFun g := red Y v (Y.ρ g)
  map_one' := by rw [map_one, red, cm, map_one, rm_one]
  map_mul' g h := by
    rw [map_mul, red, cm, map_mul]; exact rm_mul (Y.int v g) (Y.int v h)

/-- The image of the reduced representation. -/
abbrev Grp : Type := (rrep Y v).toHomUnits.range

/-- The projection onto the image. -/
abbrev φ : G →* Grp Y v := (rrep Y v).toHomUnits.rangeRestrict

/-- The image acting on the reduced lattice. -/
def ρ : Grp Y v →* Mat D (Res (ofPrime v)) := (Units.coeHom _).comp (Subgroup.subtype _)

variable {Y c v}

theorem ρ_φ (g : G) : ρ Y v (φ Y v g) = red Y v (Y.ρ g) := rfl

theorem ρ_inj : Function.Injective (ρ Y v) := fun _ _ h => Subtype.ext (Units.ext h)

theorem int' (g : G) : (ofPrime v).Dm 0 (cm Y v (Y.ρ g)) := Y.int v g

theorem dv_co {i : ℤ} {x : Vec D K} : (ofPrime v).Dv i (co Y v x) ↔ x ∈ Y.pw v i := by
  rw [LatRep.pw, mem_colLat_iff (Ad.isUnit_det_units _), co, coe_units_inv]

theorem dv_co' {x : Vec D K} (hx : x ∈ Y.L) : (ofPrime v).Dv 0 (co Y v x) :=
  dv_co.2 (LatRep.pw_zero.2 (mem_loc v hx))

theorem inPow_co {j : ℕ} {x : Vec D K} : InPow Y.L v j x ↔ (ofPrime v).Dv j (co Y v x) :=
  (LatRep.locPow_iff (Y := Y)).trans dv_co.symm

theorem dm_cm {j : ℕ} {M : Mat D K} :
    (ofPrime v).Dm j (cm Y v M) ↔ ∀ x ∈ Y.L, InPow Y.L v j (M *ᵥ x) :=
  LatRep.dm_cjv_iff (Y := Y)

theorem co_mulVec (M : Mat D K) (x : Vec D K) : co Y v (M *ᵥ x) = cm Y v M *ᵥ co Y v x := by
  rw [cjm_mulVec, Ad.mulVec_inv_mulVec]

theorem co_sub (x y : Vec D K) : co Y v (x - y) = co Y v x - co Y v y := mulVec_sub _ _ _

theorem co_br (x y : Vec D K) : co Y v (br c x y) = br (cb Y c v) (co Y v x) (co Y v y) := by
  rw [Ad.br_rebase, Ad.mulVec_inv_mulVec, Ad.mulVec_inv_mulVec]

theorem co_up (x : Vec D K) : co Y v ((Y.B v : Mat D K) *ᵥ x) = x := Ad.inv_mulVec_mulVec _ _

/-- Every vector of the reduced lattice comes from `L`. -/
theorem exists_rep (z : Vec D (Res (ofPrime v))) :
    ∃ x ∈ Y.L, rv (ofPrime v) (co Y v x) = z := by
  obtain ⟨w, hw, rfl⟩ := exists_rv z
  obtain ⟨d, hd, hx⟩ := exists_den_of_mem_loc v
    ((Y.mem v _).2 (mem_colLat.2 ⟨w, hw, rfl⟩))
  obtain ⟨b, i, hi, hbi⟩ := v.isMaximal.exists_inv hd
  have hd0 : (ofPrime v).Ds 0 (d : K) := ds_zero_iff.2 (coe_mem_ofPrime v d)
  have hb0 : (ofPrime v).Ds 0 (b : K) := ds_zero_iff.2 (coe_mem_ofPrime v b)
  have h2 : (ofPrime v).Ds 1 ((b : K) * d - 1) := by
    have := (ds_of_mem hi).neg
    rwa [show (i : K) = 1 - b * d by
      rw [eq_sub_of_add_eq' hbi]; push_cast; rfl, neg_sub] at this
  refine ⟨_, Y.L.smul_mem b hx, ?_⟩
  have e : co Y v (b • d • ((Y.B v : Mat D K) *ᵥ w)) = ((b : K) * d) • w := by
    rw [← algebraMap_smul K b, ← algebraMap_smul K d, smul_smul, co, mulVec_smul, ← co, co_up]
  rw [e, rv_eq_iff ((Dv.smul (hb0.mul hd0) hw).mono le_rfl) hw]
  have := (Dv.smul h2 hw).mono (le_refl 1)
  rwa [sub_smul, one_smul] at this

theorem red_eq {M N : Mat D K} (hM : (ofPrime v).Dm 0 (cm Y v M))
    (hN : (ofPrime v).Dm 0 (cm Y v N)) : red Y v M = red Y v N ↔ AgreeAt Y.L v 1 M N := by
  rw [red, red, rm_eq_iff hM hN, ← map_sub]; exact dm_cm (j := 1)

theorem dm_one' : (ofPrime v).Dm 0 (cm Y v 1) := by rw [cm, map_one]; exact Dm.one
theorem red_one : red Y v 1 = 1 := by rw [red, cm, map_one, rm_one]

theorem ker_φ : (φ Y v).ker = Y.congAt v 1 := by
  ext g
  rw [MonoidHom.mem_ker, LatRep.mem_congAt_iff, ← (ρ_inj (Y := Y) (v := v)).eq_iff, map_one,
    ρ_φ, ← red_one (Y := Y) (v := v)]
  exact red_eq (int' g) dm_one'

theorem card_grp_le : Fintype.card (Grp Y v) ≤ (ofPrime v).q ^ (D * D) := by
  have := Fintype.card_le_of_injective _ (ρ_inj (Y := Y) (v := v))
  refine this.trans_eq ?_
  change Fintype.card (Fin D → Fin D → Res (ofPrime v)) = _
  simp [card_res, pow_mul]

variable (S : Site Y c v)
include S

theorem cint : ∀ i j l, cb Y c v i j l ∈ (ofPrime v).O := fun i j l => ds_zero_iff.1 (by
  have hcol : ∀ i, (Y.B v : Mat D K) *ᵥ Ad.bas i ∈ loc v Y.L := fun i =>
    (Y.mem v _).2 (mem_colLat.2 ⟨_, Dv.single i, rfl⟩)
  exact dv_co.2 ((Y.mem v _).1 (br_mem_loc v S.br_mem (hcol i) (hcol j))) l)

omit S in
theorem kil_co (x y : Vec D K) : killing (cb Y c v) (co Y v x) (co Y v y) = killing c x y := by
  rw [Ad.killing_rebase, Ad.mulVec_inv_mulVec, Ad.mulVec_inv_mulVec]

theorem det_ne : IsUnit (killingMat (cr Y c v)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨z, hz, hz0⟩ := exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨x, hx, rfl⟩ := exists_rep (Y := Y) z
  have hK := Ad.killingMat_mem S.cint
  have h1 : (ofPrime v).Dv 1 (killingMat (cb Y c v) *ᵥ co Y v x) := by
    rw [← rv_zero_iff ((hK.app (dv_co' hx)).mono le_rfl), rv_mulVec hK (dv_co' hx),
      rm_killingMat S.cint, hz0]
  have h2 : ∀ y ∈ Y.L, ∃ a ∈ v.asIdeal, (a : K) = killing c x y := fun y hy => by
    have hi : IsIntegral ℤ (killing c x y) :=
      LieArith.isIntegral_int_trace_of_preserves S.fg S.sp (M := ad c x * ad c y) fun w hw => by
        rw [← mulVec_mulVec, Ad.ad_mulVec, Ad.ad_mulVec]
        exact S.br_mem _ hx _ (S.br_mem _ hy _ hw)
    have h3 : (ofPrime v).Ds 1 (killing c x y) := by
      rw [Ad.kil_comm, ← kil_co (Y := Y) (v := v), Ad.kil_eq]
      exact Ds.sum fun i _ => ((dv_co' hy i).mul (h1 i)).mono (by omega)
    exact ⟨⟨_, hi⟩, by_contra fun hn => not_ds_of_notMem hn h3, rfl⟩
  exact hz ((rv_zero_iff (dv_co' hx)).2 ((inPow_co (j := 1)).1 (S.dual x hx h2)))

theorem semi : IsSemisimple (cr Y c v) :=
  isSemisimple_rb (Ad.isSemisimple_rebase S.hc _) S.cint S.det_ne

theorem rv_co_br {x y : Vec D K} (hx : (ofPrime v).Dv 0 (co Y v x))
    (hy : (ofPrime v).Dv 0 (co Y v y)) :
    rv (ofPrime v) (co Y v (br c x y)) = br (cr Y c v) (rv _ (co Y v x)) (rv _ (co Y v y)) := by
  rw [co_br, rv_br S.cint hx hy]

omit S in
theorem rv_co_mulVec {M : Mat D K} {x : Vec D K} (hM : (ofPrime v).Dm 0 (cm Y v M))
    (hx : (ofPrime v).Dv 0 (co Y v x)) :
    rv (ofPrime v) (co Y v (M *ᵥ x)) = red Y v M *ᵥ rv _ (co Y v x) := by
  rw [co_mulVec, rv_mulVec hM hx]

omit S in
theorem dv_co_mulVec {M : Mat D K} {x : Vec D K} (hM : (ofPrime v).Dm 0 (cm Y v M))
    (hx : (ofPrime v).Dv 0 (co Y v x)) : (ofPrime v).Dv 0 (co Y v (M *ᵥ x)) := by
  rw [co_mulVec]; exact (hM.app hx).mono le_rfl

theorem pres_iff {M : Mat D K} (hM : (ofPrime v).Dm 0 (cm Y v M)) :
    (∀ y ∈ Y.L, ∀ z ∈ Y.L, InPow Y.L v 1 (M *ᵥ br c y z - br c (M *ᵥ y) (M *ᵥ z))) ↔
      PreservesBracket (cr Y c v) (red Y v M) := by
  have key : ∀ y ∈ Y.L, ∀ z ∈ Y.L, InPow Y.L v 1 (M *ᵥ br c y z - br c (M *ᵥ y) (M *ᵥ z)) ↔
      red Y v M *ᵥ br (cr Y c v) (rv _ (co Y v y)) (rv _ (co Y v z)) =
        br (cr Y c v) (red Y v M *ᵥ rv _ (co Y v y)) (red Y v M *ᵥ rv _ (co Y v z)) :=
    fun y hy z hz => by
      have h1 := dv_co' (v := v) (S.br_mem y hy z hz)
      have h2 := dv_co_mulVec hM (dv_co' (v := v) hy)
      have h3 := dv_co_mulVec hM (dv_co' (v := v) hz)
      rw [← S.rv_co_br (dv_co' hy) (dv_co' hz), ← rv_co_mulVec hM h1,
        ← rv_co_mulVec hM (dv_co' hy), ← rv_co_mulVec hM (dv_co' hz), ← S.rv_co_br h2 h3,
        rv_eq_iff (dv_co_mulVec hM h1) (by rw [co_br]; exact dv_br S.cint h2 h3), ← co_sub,
        inPow_co]; rfl
  refine ⟨fun h a b => ?_, fun h y hy z hz => (key y hy z hz).2 (h _ _)⟩
  obtain ⟨y, hy, rfl⟩ := exists_rep (Y := Y) a
  obtain ⟨z, hz, rfl⟩ := exists_rep (Y := Y) b
  exact (key y hy z hz).1 (h y hy z hz)

theorem unip_iff {u : Mat D K} (hD : D ≤ chr v) :
    UnipAt Y.L v c u ↔ (ofPrime v).Dm 0 (cm Y v u) ∧ Unip (cr Y c v) (red Y v u) := by
  have key : ∀ hM : (ofPrime v).Dm 0 (cm Y v u),
      AgreeAt Y.L v 1 (u ^ chr v) 1 ↔ red Y v u ^ chr v = 1 := fun hM => by
    rw [← red_one (Y := Y) (v := v), red, red, ← rm_pow hM, ← map_pow, ← red, ← red]
    exact (red_eq (by rw [cm, map_pow]; exact dm_pow hM _) dm_one').symm
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hM : (ofPrime v).Dm 0 (cm Y v u) := (dm_cm (j := 0)).2 h1
    exact ⟨hM, (S.pres_iff hM).1 h2, nil_of_pow_p ((key hM).1 h3)⟩
  · rintro ⟨hM, h2, h3⟩
    exact ⟨(dm_cm (j := 0)).1 hM, (S.pres_iff hM).2 h2, (key hM).2 (pow_p_of_nil hD h3)⟩

theorem aut' (g : Grp Y v) : PreservesBracket (cr Y c v) (ρ Y v g) := by
  obtain ⟨g, rfl⟩ := MonoidHom.rangeRestrict_surjective _ g
  exact (S.pres_iff (int' g)).1 fun y _ z _ => by
    rw [S.aut g, sub_self, inPow_co, co, mulVec_zero]; exact Dv.zero _

theorem exists_unip (hD : D ≤ chr v) {H : Subgroup G}
    (hH : ∀ u, UnipAt Y.L v c u → ∃ x ∈ H, AgreeAt Y.L v 1 (Y.ρ x) u)
    (u : Mat D (Res (ofPrime v))) (hu : Unip (cr Y c v) u) : ∃ x ∈ H, ρ Y v (φ Y v x) = u := by
  obtain ⟨M, hM, rfl⟩ := exists_rm u
  obtain ⟨M, rfl⟩ := (cjm (Y.B v)).surjective M
  obtain ⟨x, hx, e⟩ := hH M ((S.unip_iff hD).2 ⟨hM, hu⟩)
  exact ⟨x, hx, (red_eq (int' x) hM).2 e⟩

theorem gen' (hD : D ≤ chr v) (hplus : ∀ g, PlusAt Y.L v c (Y.ρ g))
    (hfull : ∀ u, UnipAt Y.L v c u → ∃ x, AgreeAt Y.L v 1 (Y.ρ x) u) (H : Subgroup (Grp Y v))
    (hH : ∀ g, Unip (cr Y c v) (ρ Y v g) → g ∈ H) : H = ⊤ := by
  have key : ∀ l : List (Mat D K), (∀ u ∈ l, UnipAt Y.L v c u) →
      (ofPrime v).Dm 0 (cm Y v l.prod) ∧ ∃ g ∈ H, ρ Y v g = red Y v l.prod := fun l hl => by
    induction l with
    | nil => exact ⟨dm_one', 1, one_mem _, by rw [map_one, List.prod_nil, red_one]⟩
    | cons u l ih =>
      obtain ⟨h1, h2⟩ := (S.unip_iff hD).1 (hl u List.mem_cons_self)
      obtain ⟨h3, g, hg, e⟩ := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
      obtain ⟨x, ex⟩ := hfull u (hl u List.mem_cons_self)
      have ex' : ρ Y v (φ Y v x) = red Y v u := (red_eq (int' x) h1).2 ex
      refine ⟨?_, φ Y v x * g, mul_mem (hH _ (ex' ▸ h2)) hg, ?_⟩
      · rw [List.prod_cons, cm, map_mul]; exact (h1.mul h3).mono le_rfl
      · rw [map_mul, ex', e, List.prod_cons]
        exact ((congrArg (rm _) (map_mul (cjm (Y.B v)) u l.prod)).trans (rm_mul h1 h3)).symm
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨x, rfl⟩ := MonoidHom.rangeRestrict_surjective _ g
  obtain ⟨l, hl, e⟩ := hplus x
  obtain ⟨h1, g, hg, e'⟩ := key l hl
  have : g = φ Y v x := ρ_inj (e'.trans ((red_eq (int' x) h1).2 e).symm)
  rwa [this] at hg

theorem agree_of_map (hD : D ≤ chr v) {H : Subgroup G} (h : H.map (φ Y v) = ⊤)
    (hfull : ∀ u, UnipAt Y.L v c u → ∃ x, AgreeAt Y.L v 1 (Y.ρ x) u) :
    ∀ u, UnipAt Y.L v c u → ∃ y ∈ H, AgreeAt Y.L v 1 (Y.ρ y) u := fun u hu => by
  obtain ⟨x, hx⟩ := hfull u hu
  obtain ⟨y, hy, e⟩ := (h ▸ Subgroup.mem_top _ : φ Y v x ∈ H.map (φ Y v))
  have h1 := ((S.unip_iff hD).1 hu).1
  exact ⟨y, hy, (red_eq (int' y) h1).1 ((congrArg (ρ Y v) e).trans ((red_eq (int' x) h1).2 hx))⟩

/-- The properties of the residue field used at good primes. -/
def GoodF (D : ℕ) (F : Type) [Field F] (p : ℕ) : Prop :=
  0 < D → D < p ∧ 8 < p ∧ (∀ c : Bracket D F, IsSemisimple c → ∀ u, Unip c u → u ≠ 1 → RootAt c u) ∧
    ∀ (c : Bracket D F) (m : Fin (D + 1)), IsSemisimple c → NoMoreP c m →
      ∀ g, Aut c g → regTest c m g ≠ 0 →
        Walls (c.map (algebraMap F (AlgebraicClosure F)))
          (g.map (algebraMap F (AlgebraicClosure F)))

omit S in
theorem large_goodF (D : ℕ) : Large (GoodF D) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨0, fun _ _ _ _ _ h => absurd h (lt_irrefl _)⟩
  obtain ⟨a, ha⟩ := large_walls hD
  obtain ⟨b, hb⟩ := large_rootAt D
  refine ⟨max (max a b) (max D 8), fun F _ p _ hp _ => ⟨by omega, by omega, hb F p (by omega),
    fun c m hc hm g hg ht => ?_⟩⟩
  let f := algebraMap F (AlgebraicClosure F)
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap f.injective p
  exact ha _ p (by omega) inferInstance _ m (LieArith.isSemisimple_map f hc) (hm.map f).noMore
    _ ⟨LieArith.preserves_map f hg.1, hg.2.map f.mapMatrix⟩
    (by rw [regTest_map hc]; exact (map_ne_zero f).2 ht)

/-- **Character bounds on the reduction.** -/
theorem charB (hF : GoodF D (Res (ofPrime v)) (chr v)) (hD : 0 < D)
    (hplus : ∀ g, PlusAt Y.L v c (Y.ρ g))
    (hfull : ∀ u, UnipAt Y.L v c u → ∃ x, AgreeAt Y.L v 1 (Y.ρ x) u) {m : ℕ} (hm : m ≤ D)
    (hnm : NoMoreP c m) {γ : G} (hγ : ¬ (ofPrime v).Ds 1 (regTest c m (Y.ρ γ))) :
    CharB (φ Y v γ) (4 ^ (D * D) * D.factorial) (((Ideal.absNorm v.asIdeal : ℝ) - 1) / 2) := by
  obtain ⟨hp, -, hroot, hwall⟩ := hF hD
  have hsurj : ∀ u, Unip (cr Y c v) u → ∃ g, ρ Y v g = u := fun u hu =>
    let ⟨x, _, e⟩ := S.exists_unip (H := ⊤) hp.le
      (fun u hu => let ⟨x, e⟩ := hfull u hu; ⟨x, Subgroup.mem_top _, e⟩) u hu
    ⟨_, e⟩
  have ht := regTest_rb (Ad.isSemisimple_rebase S.hc _) S.cint S.det_ne m (int' γ)
    (by rwa [cm, regTest_reb S.hc])
  have := charB_of _ ρ_inj S.aut' hsurj (S.gen' hp.le hplus hfull) (hroot _ S.semi) (γ := φ Y v γ)
    (hwall _ ⟨m, Nat.lt_succ_of_le hm⟩ S.semi (noMore_rb S.cint (NoMore.reb _ hnm)) _
      ⟨S.aut' (φ Y v γ), (Group.isUnit _).map _⟩ ht)
  rwa [card_res] at this

end Site

end

end LevelTheory.Loc
