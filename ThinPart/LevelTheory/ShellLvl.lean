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

public import ThinPart.LevelTheory.Shell
public import ThinPart.LevelTheory.Save
public import ThinPart.LevelTheory.Spread

@[expose] public section

set_option linter.all false

/-!
# The level system of an abstract cover

The chain runs in the subgroup `Z` of elements of `X0` of determinant one. At good primes
every unipotent automorphism of `L / v L` is the reduction of the `e`-th power of a
commutator of deep elements, hence is reached inside `Z`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Sh

open Matrix Finset Real NumberField Place ThinPart Shared Loc
open LieArith (regTest)
open GapTheory.Lat (lieLat isLattice_lieLat br_mem_lieLat stab_lieLat)
open scoped Classical commutatorElement

noncomputable section

/-! ### Unipotents as powers of commutators -/

theorem natCast_ne {F : Type} [Field F] {p : ℕ} [CharP F p] {n : ℕ} (h0 : 0 < n) (h : n < p) :
    (n : F) ≠ 0 := fun h' => absurd (Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff F p n).1 h'))
      (by omega)

/-- Every unipotent is the `e`-th power of a commutator of elements of a group filling all
unipotents. -/
theorem exists_comm_pow {D p e : ℕ} {F : Type} [Field F] [Fintype F] [CharP F p]
    (hp : 8 < p) (he : 0 < e) (hep : e < p) {c : Bracket D F}
    (hroot : ∀ u, Unip c u → u ≠ 1 → RootAt c u) {G : Type} [Group G]
    (ψ : G →* (Mat D F)ˣ) (W : Subgroup G)
    (hW : ∀ u, Unip c u → ∃ x ∈ W, (ψ x : Mat D F) = u) {u : Mat D F} (hu : Unip c u) :
    ∃ x ∈ W, ∃ y ∈ W, (ψ (⁅x, y⁆ ^ e) : Mat D F) = u := by
  by_cases h1 : u = 1
  · exact ⟨1, one_mem _, 1, one_mem _, by simp [h1]⟩
  let M := W.map ψ
  let ρ : M →* Mat D F := (Units.coeHom _).comp M.subtype
  have hinj : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  have hsurj : ∀ u, Unip c u → ∃ g, ρ g = u := fun u hu =>
    let ⟨x, hx, ex⟩ := hW u hu; ⟨⟨ψ x, x, hx, rfl⟩, ex⟩
  obtain ⟨g, rfl⟩ := hsurj u hu
  obtain ⟨R, hR⟩ := exists_rootTorus hinj hsurj (hroot _ hu h1)
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast natCast_ne (F := F) (n := 2) two_pos (by omega)
  have h3 : (3 : F) ≠ 0 := by exact_mod_cast natCast_ne (F := F) (n := 3) three_pos (by omega)
  have he' : (e : F) ≠ 0 := natCast_ne he hep
  let t : Fˣ := Units.mk0 2 h2
  let s : F := (3 * e)⁻¹
  have key : ⁅R.t t, (R.u s).toMul⁆ ^ e = g := by
    rw [commutatorElement_def, R.conj, ← hR, ← toMul_neg, ← map_neg, ← toMul_add, ← map_add,
      ← toMul_nsmul, ← map_nsmul]
    congr 2
    simp only [t, s, Units.val_mk0, nsmul_eq_mul]
    field_simp; ring
  obtain ⟨x, hx, ex⟩ := (R.t t).2
  obtain ⟨y, hy, ey⟩ := (R.u s).toMul.2
  refine ⟨x, hx, y, hy, ?_⟩
  rw [← key, map_pow, map_commutatorElement, ex, ey]; rfl

/-! ### The counted subgroup -/

variable {A : Amb} {P : Arith A} {r : Rat P} {e p₀ : ℕ} {E : ℝ}

/-- The determinant. -/
def detH (D : ℕ) (k : Type) [Field k] : (Mat D k)ˣ →* kˣ :=
  Units.map (detMonoidHom : Mat D k →* k)

theorem mem_ker_detH {D : ℕ} {k : Type} [Field k] {g : (Mat D k)ˣ} :
    g ∈ (detH D k).ker ↔ (g : Mat D k).det = 1 := Units.ext_iff

/-- The determinant has at most two values on automorphisms. -/
theorem relIndex_detH_le (r : Rat P) (H : Subgroup (Mat P.D P.k)ˣ) (hH : H ≤ dl r) :
    (detH P.D P.k).ker.relIndex H ≠ 0 ∧ (detH P.D P.k).ker.relIndex H ≤ 2 := by
  have hsq : ∀ x : H, ((x : (Mat P.D P.k)ˣ) : Mat P.D P.k).det = 1 ∨
      ((x : (Mat P.D P.k)ˣ) : Mat P.D P.k).det = -1 := fun x =>
    sq_eq_one_iff.1 (det_sq_of_aut P.simple.2.1 (hH x.2).1.1 (Units.mul_inv _))
  let K := (detH P.D P.k).ker.subgroupOf H
  let f : H → Bool := fun x => decide (x ∈ K)
  have hf : ∀ x y, f x = f y → x⁻¹ * y ∈ K := fun x y hxy => by
    have hxy' : x ∈ K ↔ y ∈ K := decide_eq_decide.1 hxy
    by_cases hx : x ∈ K
    · exact mul_mem (inv_mem hx) (hxy'.1 hx)
    have e : detH P.D P.k x = detH P.D P.k y := Units.ext
      (((hsq x).resolve_left fun h => hx (mem_ker_detH.2 h)).trans
        ((hsq y).resolve_left fun h => hx (hxy'.2 (mem_ker_detH.2 h))).symm)
    change detH P.D P.k ((x : (Mat P.D P.k)ˣ)⁻¹ * y) = 1
    rw [map_mul, map_inv, e, inv_mul_cancel]
  have hinj : Function.Injective fun q : H ⧸ K => f q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (hf _ _ e)
  have := Finite.of_injective _ hinj
  change K.index ≠ 0 ∧ K.index ≤ 2
  rw [Subgroup.index_eq_card]
  exact ⟨Nat.card_pos.ne', by simpa using Nat.card_le_card_of_injective _ hinj⟩

/-- The cost of the bad primes. -/
theorem sum_bad_le {K : Type} [Field K] [NumberField K] (p₀ : ℕ) {a : 𝓞 K} (ha : a ≠ 0)
    (t : Finset (Plc K)) :
    ∑ v ∈ t.filter (¬ Good a p₀ ·), logq v ≤
      Module.finrank ℚ K * log p₀.factorial + logN a + log |(discr K : ℝ)| := by
  have h1 : ∑ v ∈ t.filter (fun v => ¬ (p₀ < chr v ∧ a ∉ v.asIdeal)), logq v ≤ _ :=
    sum_excl_le p₀ ha t fun _ h => h
  have h2 := sum_ram_le t
  rw [Nat.cast_natAbs, Int.cast_abs] at h2
  refine le_trans ?_ (add_le_add h1 h2)
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have h0 : 0 ≤ ((ofPrime v).e - 1 : ℕ) * log (Ideal.absNorm v.asIdeal) :=
    mul_nonneg (Nat.cast_nonneg _) (logq_nonneg v)
  by_cases h : p₀ < chr v ∧ a ∉ v.asIdeal
  · rw [ite_eq_right (not_not.2 h), zero_add]
    split_ifs with hg
    · exact h0
    have hr : (chr v : 𝓞 K) ∈ v.asIdeal ^ 2 := by_contra fun hr => hg ⟨h.2, h.1, hr⟩
    have h3 := ((ofVal_ofPrime v).ds_ord (a := ((resChar v : 𝓞 K) : K))
      (by exact_mod_cast (resChar_prime v).ne_zero)).1 ((ds_coe_ofPrime v).2 hr)
    rw [ord_coe v (Nat.cast_ne_zero.2 (resChar_prime v).ne_zero), ← ofPrime_e] at h3
    exact le_mul_of_one_le_left (logq_nonneg v)
      (by exact_mod_cast (by omega : 1 ≤ (ofPrime v).e - 1))
  · rw [ite_eq_left h, ite_eq_left (show ¬ Good a p₀ v from fun hg => h ⟨hg.2.1, hg.1⟩)]
    linarith

namespace Shell

variable (C : Shell r e p₀ E)

/-- The counted subgroup. -/
def Z : Subgroup C.X := C.X0 ⊓ (detH P.D P.k).ker.comap C.rep

theorem comm_mem_Z (x y : C.X) : ⁅x, y⁆ ^ e ∈ C.Z :=
  ⟨C.comm_mem x y, Subgroup.pow_mem _ (show ⁅x, y⁆ ∈ (detH P.D P.k).ker.comap C.rep by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, map_commutatorElement, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _) e⟩

/-- The action on the lattice. -/
def lat : LatRep P.k P.D C.Z :=
  ⟨(Units.coeHom _).comp (C.rep.comp C.Z.subtype), lieLat r,
    fun g _ => stab_lieLat (C.mem g).1, fun g => mem_ker_detH.1 g.2.2,
    (base (lieLat r) (isLattice_lieLat r)).B, (base (lieLat r) (isLattice_lieLat r)).mem⟩

theorem congAt_eq (v : Plc P.k) (j : ℕ) :
    C.lat.congAt v j = (cgL r C.rep C.mem v j).subgroupOf C.Z := by
  ext x; rw [LatRep.mem_congAt_iff, Subgroup.mem_subgroupOf, mem_cg]; rfl

/-- Restriction to `Z` on `S`. -/
def cut (K : Plc P.k → Subgroup C.X) (v : Plc P.k) : Subgroup C.Z :=
  if v ∈ C.F.S then (K v).subgroupOf C.Z else ⊤

theorem cut_mem (K : Plc P.k → Subgroup C.X) {v : Plc P.k} (hv : v ∈ C.F.S) :
    C.cut K v = (K v).subgroupOf C.Z := ite_eq_left hv

theorem mem_cut {K : Plc P.k → Subgroup C.X} {v : Plc P.k} {x : C.Z} :
    x ∈ C.cut K v ↔ v ∈ C.F.S → (x : C.X) ∈ K v := by
  unfold cut; split_ifs with hv <;> simp [hv, Subgroup.mem_subgroupOf]

theorem cut_normal {K : Plc P.k → Subgroup C.X} (h : ∀ v ∈ C.F.S, (K v).Normal)
    (v : Plc P.k) : (C.cut K v).Normal := by
  unfold cut; split_ifs with hv
  · have := h v hv; infer_instance
  · infer_instance

theorem dp_normal {v : Plc P.k} (hv : v ∈ C.F.S) : (C.F.dp v).Normal :=
  have := C.F.normal v hv (C.F.s v); have := C.F.normal v hv (C.F.m v)
  Subgroup.normal_inf_normal _ _

theorem idx_ne' {v : Plc P.k} (hv : v ∈ C.F.S) : C.F.idx v ≠ 0 :=
  relIndex_ne_zero_of_le (C := ⊤) (by simpa using C.F.fin v hv (C.F.s v)) le_top

/-- The level system. -/
def sys : LvlSys C.lat where
  S := C.F.S
  N v := if h : v ∈ C.F.S then (C.F.deep v h).choose else 0
  sh := C.cut C.F.sh
  dp := C.cut C.F.dp
  shN := C.cut_normal fun v hv => C.F.normal v hv _
  dpN := C.cut_normal fun _ hv => C.dp_normal hv
  fin v := by
    unfold cut; split_ifs with hv
    · exact Subgroup.relIndex_inf_ne_zero
        (relIndex_ne_zero_of_le (C := ⊤) (by simpa using C.F.fin v hv _) le_top)
        (relIndex_ne_zero_of_le (C := ⊤) (by simpa using C.F.fin v hv _) le_top)
    · simp
  sh_le v hv := by
    rw [C.cut_mem _ hv, congAt_eq]; exact Subgroup.comap_mono (C.F.le v hv)
  dp_le v hv := by
    rw [C.cut_mem _ hv, C.cut_mem _ hv]; exact Subgroup.comap_mono inf_le_left
  deep v hv := by
    rw [C.cut_mem _ hv, C.cut_mem _ hv, congAt_eq, dite_eq_left hv]
    exact fun x hx => ⟨hx.1, (C.F.deep v hv).choose_spec ⟨hx.1, hx.2⟩⟩

theorem relIndex_sys_le {v : Plc P.k} (hv : v ∈ C.F.S) :
    (C.sys.sh v).relIndex (C.lat.congAt v 1) ≤ C.F.idx v := by
  change (C.cut _ v).relIndex _ ≤ _
  rw [C.cut_mem _ hv, congAt_eq, Subgroup.subgroupOf, Subgroup.relIndex_comap,
    Subgroup.subgroupOf_map_subtype]
  exact Subgroup.relIndex_le_of_le_right inf_le_left (C.idx_ne' hv)

/-! ### Transfer to `G` -/

/-- The realization of the counted subgroup. -/
def pr : C.Z →* A.G :=
  (proj r).comp ((C.rep.comp C.Z.subtype).codRestrict (dl r) fun x => C.mem x)

/-- The preimage of `Γ`. -/
def pre : Subgroup C.Z := P.Γ.comap C.pr

theorem mem_pre {x : C.Z} : x ∈ C.pre ↔ C.pr x ∈ P.Γ := Iff.rfl

theorem rep_eq {x : C.X} {g : P.Γ} (h : C.rep x = r.σ.toHomUnits g) :
    (C.rep x : Mat P.D P.k) = r.σ g := congrArg Units.val h

theorem mem_pre_of_dp (x : C.Z) (h : ∀ v ∈ C.sys.S, x ∈ C.sys.dp v) : x ∈ C.pre := by
  obtain ⟨γ, hγ⟩ := C.mem_Γ x fun v hv => (C.mem_cut.1 (h v hv) hv).2
  rw [mem_pre, show C.pr x = γ from Subtype.ext (Units.ext
    ((congrArg P.pr.real (C.rep_eq hγ.symm)).trans (r.real_eq γ)))]
  exact γ.2

theorem index_pre_le (h : r.idx ≠ 0) : C.pre.index ≠ 0 ∧ C.pre.index ≤ r.idx := by
  have hle : C.pr.range ≤ r.over := by rintro _ ⟨x, rfl⟩; exact proj_mem _
  rw [pre, Subgroup.index_comap]
  exact ⟨relIndex_ne_zero_of_le h hle, Subgroup.relIndex_le_of_le_right hle h⟩

theorem exists_wit (g : P.Γ) : ∃ x : C.Z, C.rep x = r.σ.toHomUnits (g ^ e) := by
  obtain ⟨x, hx, ex⟩ := C.pow_mem g
  rw [← map_pow] at ex
  exact ⟨⟨x, hx, mem_ker_detH.2 ((C.rep_eq ex).symm ▸ det_rat r _)⟩, ex⟩

/-- A lift of the `e`-th power. -/
def wit (g : P.Γ) : C.Z := (C.exists_wit g).choose

theorem rep_wit (g : P.Γ) : C.rep (C.wit g) = r.σ.toHomUnits (g ^ e) :=
  (C.exists_wit g).choose_spec

theorem pr_wit (g : P.Γ) : C.pr (C.wit g) = (g : A.G) ^ e :=
  Subtype.ext (Units.ext ((congrArg P.pr.real (C.rep_eq (C.rep_wit g))).trans
    (r.real_eq (g ^ e))))

theorem wit_mem (g : P.Γ) : C.wit g ∈ C.pre := by
  rw [mem_pre, pr_wit]; exact Subgroup.pow_mem _ g.2 e

theorem lapDet_wit {ι : Type*} [Fintype ι] (t : ι → P.Γ) :
    lapDet C.lat.ρ (fun i => C.wit (t i)) = lapDet r.σ fun i => t i ^ e := by
  have h : ∀ g, lap1Mat C.lat.ρ (C.wit g) = lap1Mat r.σ (g ^ e) := fun g => by
    rw [lap1Mat, lap1Mat, show C.lat.ρ (C.wit g) = _ from C.rep_eq (C.rep_wit g),
      show C.lat.ρ (C.wit g)⁻¹ = r.σ (g ^ e)⁻¹ from C.rep_eq (x := (C.wit g : C.X)⁻¹)
        (by rw [map_inv, map_inv, rep_wit])]
  simp only [lapDet, lapMat, h]

/-- Transfer of the bound to the image. -/
theorem sepLe {ι κ : Type} {t : κ → P.Γ} {u : ι → P.Γ} (hu : ∀ i, ∃ j, t j = u i) {a : ℝ}
    (h : FixB ⊤ C.pre (gen fun i => C.wit (u i)) a) :
    OrbitGeom.SepLe (OrbitGeom.fixIn C.pr.range e t) (P.Γ ⊓ C.pr.range) (exp a) := by
  intro H hH hsep
  let f : A.G → C.Z := fun δ => if h : δ ∈ C.pr.range then h.choose else 1
  have hf : ∀ δ ∈ H, C.pr (f δ) = δ := fun δ hδ => by
    simp only [f, dite_eq_left (hH δ hδ).1]; exact (hH δ hδ).1.choose_spec
  have hS : gen (fun i => C.wit (u i)) ≤ C.pre :=
    (Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun i => C.wit_mem _)
  rw [← card_image_of_injOn (f := f) fun δ hδ ε hε e' => by rw [← hf δ hδ, e', hf ε hε]]
  refine h _ ⟨forall_mem_image.2 fun δ hδ => (mem_fixSet_iff hS).2 ⟨trivial, fun s hs => ?_⟩,
    forall_mem_image.2 fun δ hδ => forall_mem_image.2 fun ε hε e' => congrArg f ?_⟩
  · have : gen (fun i => C.wit (u i)) ≤ conjS (f δ) C.pre :=
      (Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun i => by
        obtain ⟨j, hj⟩ := hu i
        rw [SetLike.mem_coe, mem_conjS, mem_pre, map_mul, map_mul, map_inv, hf δ hδ, pr_wit,
          ← hj]
        exact ((hH δ hδ).2 j).1)
    exact mem_conjS.1 (this hs)
  · rw [SetLike.mem_coe, mem_pre, map_mul, map_inv, hf δ hδ, hf ε hε] at e'
    exact hsep δ hδ ε hε ⟨e', C.pr.range.mul_mem (C.pr.range.inv_mem (hH δ hδ).1) (hH ε hε).1⟩

/-- The index bound in `G`. -/
theorem sepLe_idx : OrbitGeom.SepLe (OrbitGeom.normz r) C.pr.range (exp (1 + E)) := by
  intro H hH hsep
  let f : A.G → (Mat P.D P.k)ˣ := fun δ => if h : δ ∈ r.over then LieArith.overK r ⟨δ, h⟩ else 1
  have hf : ∀ δ (h : δ ∈ r.over), f δ = LieArith.overK r ⟨δ, h⟩ := fun δ h => dite_eq_left h
  have hle : C.X0.map C.rep ≤ dl r := by rintro _ ⟨x, -, rfl⟩; exact C.mem x
  obtain ⟨h0, h2⟩ := relIndex_detH_le r _ hle
  have hmul := Subgroup.relIndex_inf_mul_relIndex (detH P.D P.k).ker (C.X0.map C.rep) (dl r)
  rw [inf_eq_left.2 hle] at hmul
  have hne : ((detH P.D P.k).ker ⊓ C.X0.map C.rep).relIndex (dl r) ≠ 0 :=
    hmul ▸ mul_ne_zero h0 C.idx_ne
  have hc := cntLe_relIndex (X := (dl r : Set (Mat P.D P.k)ˣ)) le_rfl hne
  have hsep' : ∀ δ ∈ H, ∀ ε ∈ H, (f δ)⁻¹ * f ε ∈ (detH P.D P.k).ker ⊓ C.X0.map C.rep →
      δ = ε := fun δ hδ ε hε ⟨hd, x, hx, ex⟩ => by
    refine hsep δ hδ ε hε ⟨⟨x, hx, (ex ▸ hd : C.rep x ∈ (detH P.D P.k).ker)⟩,
      Subtype.ext (Units.ext ?_)⟩
    change P.pr.real (C.rep x) = _
    rw [ex, hf δ (hH δ hδ), hf ε (hH ε hε)]
    let g : dl r →* A.G := proj r
    have hg : ∀ γ : r.over, g ⟨_, overK_mem_dl γ⟩ = γ := fun γ =>
      Subtype.ext (Units.ext (LieArith.real_overK r γ))
    have := congrArg mat (map_mul g (⟨_, overK_mem_dl ⟨δ, hH δ hδ⟩⟩)⁻¹
      ⟨_, overK_mem_dl ⟨ε, hH ε hε⟩⟩)
    rwa [map_inv, hg, hg] at this
  rw [← card_image_of_injOn (f := f) fun δ hδ ε hε e' =>
    hsep' δ hδ ε hε (by rw [e', inv_mul_cancel]; exact one_mem _)]
  refine (Nat.cast_le.2 (hc _ ⟨forall_mem_image.2 fun δ hδ => ?_,
    forall_mem_image.2 fun δ hδ => forall_mem_image.2 fun ε hε e' =>
      congrArg f (hsep' δ hδ ε hε e')⟩)).trans ?_
  · rw [hf δ (hH δ hδ)]; exact overK_mem_dl _
  rw [← hmul, Nat.cast_mul]
  rw [exp_add]
  exact mul_le_mul ((Nat.cast_le.2 h2).trans (by
      push_cast; linarith [add_one_le_exp (1 : ℝ)])) ((log_le_iff_le_exp
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero C.idx_ne))).1 C.idx_le) (Nat.cast_nonneg _)
    (exp_pos _).le

end Shell

end

end LevelTheory.Sh
