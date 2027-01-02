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

public import ThinPart.LevelTheory.LocRed
public import ThinPart.LevelTheory.SpreadFin
public import ThinPart.Shared.Seed
public import ThinPart.LieArith.Overgroup

@[expose] public section

set_option linter.all false

/-!
# From one line of unipotents to all unipotents

Conjugating sufficiently deep automorphisms by finitely many elements of `Γ` gives deep
automorphisms whose reductions fill the lines through a spanning set of nilpotents; these
generate all unipotent automorphisms of `L / v L`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Finset Matrix ThinPart Place NumberField Shared IsDedekindDomain
open LieArith (cju repLat)

noncomputable section

/-! ### Reduction of exponentials -/

section Ex
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {v : Plc K}

/-- Reduction of integers. -/
def ro (v : Plc K) : 𝓞 K →+* Res (ofPrime v) :=
  (rq (ofPrime v)).comp ((algebraMap (𝓞 K) K).codRestrict _ (coe_mem_ofPrime v))

theorem ro_surj (v : Plc K) : Function.Surjective (ro v) := fun z =>
  ⟨resRep v ((resE (ofPrime v)).symm z), (resE (ofPrime v)).apply_symm_apply z⟩

theorem ds_inv_fact {i : ℕ} (hi : i < chr v) : (ofPrime v).Ds 0 (i.factorial : K)⁻¹ := by
  have := ds_inv_of_notMem (v := v) (d := (i.factorial : 𝓞 K)) fun h =>
    absurd ((resChar_prime v).dvd_factorial.1 ((natCast_mem_iff v _).1 h)) (by
      change ¬ chr v ≤ i; omega)
  simpa using this

theorem rm_ex (hD : D ≤ chr v) {M : Mat D K} (hM : (ofPrime v).Dm 0 M) (t : 𝓞 K) :
    (ofPrime v).Dm 0 (ex ((t : K) • M)) ∧
      rm (ofPrime v) (ex ((t : K) • M)) = ex (ro v t • rm (ofPrime v) M) := by
  let P := ofPrime v
  let c : ℕ → P.O := fun i => if h : i < chr v then ⟨_, ds_zero_iff.1 (ds_inv_fact h)⟩ else 0
  let s : P.O := ⟨t, coe_mem_ofPrime v t⟩
  let E : Mat D P.O := ∑ i ∈ range D, c i • (s • hM.lift) ^ i
  have hmap : ∀ {R : Type} [CommRing R] (f : P.O →+* R), f.mapMatrix E =
      ∑ i ∈ range D, f (c i) • (f s • f.mapMatrix hM.lift) ^ i := fun f => by
    have hs : ∀ (a : P.O) (N : Mat D P.O), f.mapMatrix (a • N) = f a • f.mapMatrix N :=
      fun a N => Matrix.ext fun _ _ => map_mul f _ _
    simp only [E, map_sum, hs, map_pow]
  have h1 : P.O.subtype.mapMatrix E = ex ((t : K) • M) := by
    rw [hmap]; refine sum_congr rfl fun i hi => ?_
    rw [show P.O.subtype (c i) = (i.factorial : K)⁻¹ by
      simp only [c, dif_pos ((mem_range.1 hi).trans_le hD)]; rfl]
    rfl
  have h2 : (rq P).mapMatrix E = ex (ro v t • rm P M) := by
    rw [hmap, ← rm_up]; refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_range.1 hi).trans_le hD
    rw [show rq P (c i) = (i.factorial : Res P)⁻¹ from eq_inv_of_mul_eq_one_left (by
      rw [← map_natCast (rq P), ← map_mul, show c i * (i.factorial : P.O) = 1 from
        Subtype.ext (by
          simp only [c, dif_pos hi']
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.factorial_ne_zero)), map_one])]
    rfl
  rw [← h1, ← h2]; exact ⟨dm_map _, rm_up _⟩

theorem rm_add {M N : Mat D K} (hM : (ofPrime v).Dm 0 M) (hN : (ofPrime v).Dm 0 N) :
    rm (ofPrime v) (M + N) = rm (ofPrime v) M + rm (ofPrime v) N := by
  change rm _ ((ofPrime v).O.subtype.mapMatrix hM.lift + (ofPrime v).O.subtype.mapMatrix hN.lift) =
    rm _ ((ofPrime v).O.subtype.mapMatrix hM.lift) + rm _ ((ofPrime v).O.subtype.mapMatrix hN.lift)
  rw [← map_add, rm_up, rm_up, rm_up, map_add]

theorem rm_smul {M : Mat D K} (hM : (ofPrime v).Dm 0 M) (a : 𝓞 K) :
    rm (ofPrime v) ((a : K) • M) = ro v a • rm (ofPrime v) M := by
  change rm _ ((ofPrime v).O.subtype.mapMatrix
    ((⟨a, coe_mem_ofPrime v a⟩ : (ofPrime v).O) • hM.lift)) =
    _ • rm _ ((ofPrime v).O.subtype.mapMatrix hM.lift)
  rw [rm_up, rm_up]; exact Matrix.ext fun _ _ => map_mul (rq _) _ _

theorem rm_ad {c : Bracket D K} (h : ∀ i j l, c i j l ∈ (ofPrime v).O) {x : Vec D K}
    (hx : (ofPrime v).Dv 0 x) : (ofPrime v).Dm 0 (ad c x) ∧
      rm (ofPrime v) (ad c x) = ad (rb (ofPrime v) c) (rv (ofPrime v) x) := by
  have e : ad c x = (ad (lb h) (lv hx)).map (ofPrime v).O.subtype :=
    LieArith.ad_map (ofPrime v).O.subtype (c := lb h) (lv hx)
  have e' : rv (ofPrime v) x = rq (ofPrime v) ∘ lv hx := rv_up (lv hx)
  rw [e, e', rb_eq h, LieArith.ad_map]
  exact ⟨dm_map _, rm_up _⟩

theorem ex_conj {F : Type} [Field F] {g x y : Mat D F} (h : g * x = y * g) :
    g * ex x = ex y * g := by
  have hp : ∀ i : ℕ, g * x ^ i = y ^ i * g := fun i => SemiconjBy.pow_right h i
  simp only [ex, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, hp]

end Ex

/-! ### Depths of matrices -/

section Depth
variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- A lattice with local bases. -/
def latOf (L : Submodule (𝓞 K) (Vec D K)) (hL : IsLattice L) : LatRep K D Unit :=
  LatRep.mk' 1 L hL.1 hL.2 (fun _ _ h => by simpa using h) fun _ => det_one

variable {G : Type} [Group G] (Y : LatRep K D G)

/-- `M` maps `L` into `w ^ j L` at `w`. -/
abbrev Dp (w : Plc K) (j : ℤ) (M : Mat D K) : Prop := (ofPrime w).Dm j (cjm (Y.B w) M)

variable {Y}

theorem dp_iff {w : Plc K} {j : ℕ} {M : Mat D K} :
    Dp Y w j M ↔ ∀ x ∈ Y.L, InPow Y.L w j (M *ᵥ x) := LatRep.dm_cjv_iff (Y := Y)

theorem dp_of_stab {M : Mat D K} (h : ∀ x ∈ Y.L, M *ᵥ x ∈ Y.L) (w : Plc K) : Dp Y w 0 M :=
  (Y.dm_ρv_iff w).2 fun _ hx => (Y.mem w _).1 (mulVec_mem_loc w h hx)

theorem stab_of_dp {M : Mat D K} (h : ∀ w, Dp Y w 0 M) {x : Vec D K} (hx : x ∈ Y.L) :
    M *ᵥ x ∈ Y.L :=
  mem_of_forall_mem_loc fun w => LatRep.pw_zero.1 ((Y.dm_ρv_iff w).1 (h w) x (mem_loc w hx))

theorem dp_sub_one {w : Plc K} {j : ℤ} {M : Mat D K} :
    Dp Y w j (M - 1) ↔ (ofPrime w).Dm j (cjm (Y.B w) M - 1) := by rw [Dp, map_sub, map_one]

theorem dp_mul {w : Plc K} {i j k : ℤ} {M N : Mat D K} (h : Dp Y w i M) (h' : Dp Y w j N)
    (hk : k ≤ i + j) : Dp Y w k (M * N) := by rw [Dp, map_mul]; exact h.mul' h' hk

theorem dp_add_one {w : Plc K} {M : Mat D K} (h : Dp Y w 0 (M - 1)) : Dp Y w 0 M := by
  simpa using (dp_sub_one.1 h).add Dm.one

theorem dp_mul_sub {w : Plc K} {j : ℕ} {M N : Mat D K} (h : Dp Y w j (M - 1))
    (h' : Dp Y w j (N - 1)) : Dp Y w j (M * N - 1) := by
  rw [dp_sub_one] at h h' ⊢
  rw [map_mul, show ∀ a b : Mat D K, a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) from
    fun a b => by noncomm_ring]
  exact ((h.mul' h' (by omega)).add h).add h'

theorem dp_inv_sub {w : Plc K} {j : ℕ} {g : (Mat D K)ˣ}
    (hi : Dp Y w 0 ((g⁻¹ : (Mat D K)ˣ) : Mat D K)) (h : Dp Y w j ((g : Mat D K) - 1)) :
    Dp Y w j (((g⁻¹ : (Mat D K)ˣ) : Mat D K) - 1) := by
  have := dp_mul hi h (k := j) (by omega)
  rw [mul_sub, Units.inv_mul, mul_one] at this
  rw [← neg_sub, Dp, map_neg]; exact this.neg

theorem dp_conj_sub {w : Plc K} {i j k : ℤ} {f g : (Mat D K)ˣ} (h1 : Dp Y w i f)
    (h2 : Dp Y w i ((f⁻¹ : (Mat D K)ˣ) : Mat D K)) (h : Dp Y w j ((g : Mat D K) - 1))
    (hk : k ≤ i + j + i) : Dp Y w k (((f * g * f⁻¹ : (Mat D K)ˣ) : Mat D K) - 1) := by
  have := dp_mul (dp_mul h1 h le_rfl) h2 hk
  rwa [mul_sub, sub_mul, mul_one, Units.mul_inv] at this


theorem cjm_smul {F : Type} [Field F] (B : (Mat D F)ˣ) (a : F) (M : Mat D F) :
    cjm B (a • M) = a • cjm B M := by
  simp [cjm]

/-- A common denominator for finitely many matrices acting on the lattice. -/
theorem exists_den (hL : IsLattice Y.L) (S : Finset (Mat D K)) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ M ∈ S, ∀ w, Dp Y w (-(ordv w a : ℤ)) M := by
  classical
  obtain ⟨s, hs⟩ := hL.1
  choose t ht using fun p : S × s => multiple_mem_span_of_mem_localization_span
    (nonZeroDivisors (𝓞 K)) K (Y.L : Set (Vec D K)) ((p.1 : Mat D K) *ᵥ p.2)
    (hL.2 ▸ Submodule.mem_top)
  let a : 𝓞 K := ∏ p, (t p : 𝓞 K)
  have ha : a ≠ 0 := prod_ne_zero_iff.2 fun p _ => nonZeroDivisors.ne_zero (t p).2
  have ha0 : (a : K) ≠ 0 := by simpa using ha
  refine ⟨a, ha, fun M hM w => ?_⟩
  have key : ∀ x ∈ Y.L, ((a : K) • M) *ᵥ x ∈ Y.L := fun x hx => by
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb⟩ : (t (⟨M, hM⟩, ⟨x, hx⟩) : 𝓞 K) ∣ a := dvd_prod_of_mem _ (mem_univ _)
      have := Y.L.smul_mem b (Submodule.span_le.2 subset_rfl (ht (⟨M, hM⟩, ⟨x, hx⟩)))
      rwa [Submonoid.smul_def, smul_smul, mul_comm, ← hb, ← algebraMap_smul K,
        ← smul_mulVec] at this
    | zero => simp
    | add x y _ _ h h' => rw [mulVec_add]; exact add_mem h h'
    | smul b x _ h =>
      rw [← algebraMap_smul K, mulVec_smul, algebraMap_smul]; exact Y.L.smul_mem b h
  have := Dm.smul (ds_inv_ordv w ha) (dp_of_stab key w)
  rwa [cjm_smul, smul_smul,
    inv_mul_cancel₀ ha0, one_smul, add_zero] at this

/-- Conjugates of deep elements by finitely many elements integral at `v` are deep. -/
theorem exists_deeper (hL : IsLattice Y.L) {v : Plc K} (S : Finset (Mat D K)ˣ)
    (hS : ∀ f ∈ S, Dp Y v 0 f ∧ Dp Y v 0 ((f⁻¹ : (Mat D K)ˣ) : Mat D K))
    {T : Finset (Plc K)} (hv : v ∉ T) (n : ℕ) :
    ∃ (T' : Finset (Plc K)) (n' : ℕ), v ∉ T' ∧ ∀ f ∈ S, ∀ g : (Mat D K)ˣ,
      (∀ w, Dp Y w 0 ((g : Mat D K) - 1)) → (∀ w ∈ T', Dp Y w n' ((g : Mat D K) - 1)) →
      (∀ w, Dp Y w 0 (((f * g * f⁻¹ : (Mat D K)ˣ) : Mat D K) - 1)) ∧
        ∀ w ∈ T, Dp Y w n (((f * g * f⁻¹ : (Mat D K)ˣ) : Mat D K) - 1) := by
  classical
  obtain ⟨a, ha, h⟩ := exists_den hL (S.image (·.1) ∪ S.image fun f => (f⁻¹ : (Mat D K)ˣ).1)
  let T' := T ∪ (Ideal.finite_factors (I := Ideal.span {a}) (by simpa using ha)).toFinset.erase v
  let m := T'.sup fun w => ordv w a
  have key : ∀ f ∈ S, ∀ w ∈ T', Dp Y w (-(m : ℤ)) f ∧
      Dp Y w (-(m : ℤ)) ((f⁻¹ : (Mat D K)ˣ) : Mat D K) := fun f hf w hw => by
    have : -(m : ℤ) ≤ -(ordv w a : ℤ) :=
      neg_le_neg (by exact_mod_cast le_sup (f := fun w => ordv w a) hw)
    exact ⟨(h _ (mem_union_left _ (mem_image_of_mem _ hf)) w).mono this,
      (h _ (mem_union_right _ (mem_image_of_mem _ hf)) w).mono this⟩
  refine ⟨T', n + 2 * m, by simp [T', hv], fun f hf g h0 h1 => ?_⟩
  have hin : ∀ w ∈ T', Dp Y w n (((f * g * f⁻¹ : (Mat D K)ˣ) : Mat D K) - 1) := fun w hw =>
    dp_conj_sub (key f hf w hw).1 (key f hf w hw).2 (h1 w hw) (by push_cast; omega)
  refine ⟨fun w => ?_, fun w hw => hin w (mem_union_left _ hw)⟩
  by_cases hw : w ∈ T'
  · exact (hin w hw).mono (by omega)
  by_cases hwv : w = v
  · subst hwv; exact dp_conj_sub (hS f hf).1 (hS f hf).2 (h0 w) le_rfl
  have h0' : ordv w a = 0 := multiplicity_eq_zero_of_not_dvd fun hd =>
    hw (mem_union_right _ (mem_erase.2 ⟨hwv, (Set.Finite.mem_toFinset _).2 hd⟩))
  have e1 := h _ (mem_union_left _ (mem_image_of_mem (f := (·.1)) hf)) w
  have e2 := h _ (mem_union_right _ (mem_image_of_mem (f := fun f => (f⁻¹ : (Mat D K)ˣ).1) hf)) w
  rw [h0'] at e1 e2
  exact dp_conj_sub e1 e2 (h0 w) (by simp)

end Depth

/-! ### The group of deep automorphisms -/

section Main
variable {A : Amb} {P : Arith A} (r : Rat P) (Y : LatRep P.k P.D Unit)

/-- The automorphisms normalizing the order and preserving the lattice. -/
def stabG : Subgroup (Mat P.D P.k)ˣ where
  carrier := {g | PreservesBracket P.ck (g : Mat P.D P.k) ∧
    (∀ M, cju g M ∈ repLat r.σ ↔ M ∈ repLat r.σ) ∧
    ∀ y, (g : Mat P.D P.k) *ᵥ y ∈ Y.L ↔ y ∈ Y.L}
  one_mem' := ⟨LieArith.preserves_one, fun M => by simp [cju], fun y => by simp⟩
  mul_mem' ha hb := ⟨LieArith.preserves_mul ha.1 hb.1,
    fun M => by rw [LieArith.cju_mul_left, ha.2.1, hb.2.1],
    fun y => by rw [Units.val_mul, ← mulVec_mulVec, ha.2.2, hb.2.2]⟩
  inv_mem' {g} ha := ⟨LieArith.preserves_inv ha.1, fun M => by rw [← ha.2.1, LieArith.cju_cju_inv],
    fun y => by rw [← ha.2.2, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩

variable {r Y}

theorem stab_dp {g : (Mat P.D P.k)ˣ} (hg : g ∈ stabG r Y) (w : Plc P.k) :
    Dp Y w 0 (g : Mat P.D P.k) := dp_of_stab (fun x => (hg.2.2 x).2) w

theorem stab_dp' {g : (Mat P.D P.k)ˣ} (hg : g ∈ stabG r Y) (w : Plc P.k) :
    Dp Y w 0 ((g : Mat P.D P.k) - 1) := dp_sub_one.2 ((stab_dp hg w).sub Dm.one)

variable (r Y) in
/-- `Rat.DeepOff` as a group. -/
def deepG (T : Finset (Plc P.k)) (n : ℕ) : Subgroup (Mat P.D P.k)ˣ where
  carrier := {g | g ∈ stabG r Y ∧ ∀ w ∈ T, Dp Y w n ((g : Mat P.D P.k) - 1)}
  one_mem' := ⟨one_mem _, fun w _ => dp_sub_one.2 (by
    rw [Units.val_one, map_one, sub_self]; exact Dm.zero _)⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun w hw => dp_mul_sub (ha.2 w hw) (hb.2 w hw)⟩
  inv_mem' ha := ⟨inv_mem ha.1, fun w hw =>
    dp_inv_sub (stab_dp (inv_mem ha.1) w) (ha.2 w hw)⟩

theorem mem_deepG {T : Finset (Plc P.k)} {n : ℕ} {g : (Mat P.D P.k)ˣ} :
    g ∈ deepG r Y T n ↔ r.DeepOff Y.L T n g :=
  ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, fun w hw => dp_iff.1 (h.2 w hw)⟩,
    fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, fun w hw => dp_iff.2 (h.2.2.2 w hw)⟩⟩

variable (Y) in
/-- Reduction of a group of matrices integral at `v`. -/
def redH {H : Type} [Group H] (v : Plc P.k) (σ : H →* Mat P.D P.k)
    (hσ : ∀ g, Dp Y v 0 (σ g)) : H →* (Mat P.D (Res (ofPrime v)))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => Site.red Y v (σ g)
      map_one' := by rw [map_one]; exact Site.red_one
      map_mul' := fun g h => by
        rw [map_mul, Site.red, Site.cm, map_mul]; exact rm_mul (hσ g) (hσ h) }

theorem red_mul {v : Plc P.k} {M N : Mat P.D P.k} (hM : Dp Y v 0 M) (hN : Dp Y v 0 N) :
    Site.red Y v (M * N) = Site.red Y v M * Site.red Y v N := by
  rw [Site.red, Site.cm, map_mul]; exact rm_mul hM hN

theorem red_pow {v : Plc P.k} {M : Mat P.D P.k} (hM : Dp Y v 0 M) (k : ℕ) :
    Site.red Y v (M ^ k) = Site.red Y v M ^ k := by
  rw [Site.red, Site.cm, map_pow]; exact rm_pow hM k

theorem one_notMem (v : Plc P.k) : (1 : 𝓞 P.k) ∉ v.asIdeal :=
  (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top

theorem dp_rep {v : Plc P.k} (hE : r.EndAt Y.L v) {M : Mat P.D P.k} (hM : M ∈ repLat r.σ) :
    Dp Y v 0 M := (dp_iff (j := 0)).2 ((hE M).1 ⟨1, one_notMem v, by rwa [one_smul]⟩)

theorem red_smul {v : Plc P.k} {M : Mat P.D P.k} (hM : Dp Y v 0 M) (a : 𝓞 P.k) :
    Site.red Y v (a • M) = ro v a • Site.red Y v M := by
  rw [← algebraMap_smul P.k a, Site.red, Site.cm, cjm_smul]; exact rm_smul hM a

/-- The reductions of the elements of `Γ` span all matrices. -/
theorem span_red {v : Plc P.k} (hE : r.EndAt Y.L v) :
    Submodule.span (Res (ofPrime v)) (Set.range fun γ => Site.red Y v (r.σ γ)) = ⊤ := by
  set W := Submodule.span (Res (ofPrime v)) (Set.range fun γ => Site.red Y v (r.σ γ))
  have key : ∀ M ∈ repLat r.σ, Site.red Y v M ∈ W := fun M hM => by
    induction hM using Submodule.span_induction with
    | mem _ h => obtain ⟨γ, rfl⟩ := h; exact Submodule.subset_span ⟨γ, rfl⟩
    | zero =>
      have := red_smul (Y := Y) (v := v) (M := 1) Site.dm_one' 0
      rw [zero_smul, map_zero, zero_smul] at this
      rw [this]; exact zero_mem _
    | add M N hM hN h h' =>
      rw [Site.red, Site.cm, map_add, rm_add (dp_rep hE hM) (dp_rep hE hN)]; exact add_mem h h'
    | smul a M hM h => rw [red_smul (dp_rep hE hM)]; exact W.smul_mem _ h
  refine eq_top_iff.2 fun Z _ => ?_
  obtain ⟨M, hM, rfl⟩ := exists_rm Z
  obtain ⟨M, rfl⟩ := (cjm (Y.B v)).surjective M
  obtain ⟨d, hd, hdM⟩ := (hE M).2 ((dp_iff (j := 0)).1 hM)
  have := key _ hdM
  rw [red_smul hM] at this
  exact (W.smul_mem_iff fun h0 => not_ds_of_notMem hd (rq_zero.1 h0)).1 this

theorem pres_red {v : Plc P.k} (S : Site Y P.ck v) {M : Mat P.D P.k} (hM : Dp Y v 0 M)
    (h : PreservesBracket P.ck M) : PreservesBracket (Site.cr Y P.ck v) (Site.red Y v M) :=
  (S.pres_iff hM).1 fun y _ z _ => by
    rw [h, sub_self, Site.inPow_co, Site.co, mulVec_zero]; exact Dv.zero _

theorem cju_rep (γ : P.Γ) (M : Mat P.D P.k) :
    cju (r.σ.toHomUnits γ) M ∈ repLat r.σ ↔ M ∈ repLat r.σ := by
  have key : ∀ (γ : P.Γ) M, M ∈ repLat r.σ → cju (r.σ.toHomUnits γ) M ∈ repLat r.σ :=
    fun γ M h => LieArith.repLat_mul_mem r.σ
      (LieArith.repLat_mul_mem r.σ (LieArith.mem_repLat r.σ γ) h) (LieArith.mem_repLat r.σ γ⁻¹)
  refine ⟨fun h => ?_, key γ M⟩
  have := key γ⁻¹ _ h
  rwa [map_inv, LieArith.cju_inv_cju] at this

theorem cm_ex {v : Plc P.k} (M : Mat P.D P.k) : cjm (Y.B v) (ex M) = ex (cjm (Y.B v) M) := by
  simp only [ex, map_sum, cjm_smul, map_pow]

/-- The main step at one prime. -/
theorem spread_at {v : Plc P.k} (S : Site Y P.ck v) (hE : r.EndAt Y.L v) {e : ℕ} (he : 0 < e)
    (hep : e < chr v) (hD : P.D ≤ chr v) (hF : SpreadAt P.D (Res (ofPrime v)))
    {T : Finset (Plc P.k)} {n : ℕ} (hv : v ∉ T)
    (hseed : ∀ (T : Finset (Plc P.k)) (n : ℕ), v ∉ T →
      ∃ x ∈ Y.L, ¬ InPow Y.L v 1 x ∧ AgreeAt Y.L v 1 (ad P.ck x ^ P.D) 0 ∧
        ∀ t : 𝓞 P.k, ∃ g : (Mat P.D P.k)ˣ, r.DeepOff Y.L T n g ∧
          AgreeAt Y.L v 1 (g : Mat P.D P.k) (expT ((t : P.k) • ad P.ck x)))
    (Z : Subgroup (Mat P.D P.k)ˣ) (hZ : ∀ g, r.DeepOff Y.L T n g → g ^ e ∈ Z)
    {u : Mat P.D P.k} (hu : UnipAt Y.L v P.ck u) :
    ∃ y ∈ Z, r.DeepOff Y.L T n y ∧ AgreeAt Y.L v 1 (y : Mat P.D P.k) u := by
  classical
  have hγ : ∀ γ, Dp Y v 0 (r.σ γ) := fun γ => dp_rep hE (LieArith.mem_repLat _ γ)
  let ρ := redH Y v r.σ hγ
  let f := r.σ.toHomUnits
  let F : Finset (Mat P.D P.k)ˣ := univ.image fun z : Set.range ρ => f z.2.choose
  obtain ⟨T', n', hv', hT'⟩ := exists_deeper (Y := Y) ⟨S.fg, S.sp⟩ F (fun _ h => by
    obtain ⟨z, -, rfl⟩ := mem_image.1 h; exact ⟨hγ _, hγ _⟩) hv n
  obtain ⟨x, hx, hx0, hxn, hline⟩ := hseed T' n' hv'
  have hxv := Site.dv_co' (Y := Y) (v := v) hx
  obtain ⟨had, hred⟩ := rm_ad S.cint hxv
  have hcm : cjm (Y.B v) (ad P.ck x) = ad (Site.cb Y P.ck v) (Site.co Y v x) := by
    rw [ad_reb, Ad.mulVec_inv_mulVec]
  rw [← hcm] at had hred
  set x' := rv (ofPrime v) (Site.co Y v x)
  have hnil : ad (Site.cr Y P.ck v) x' ^ P.D = 0 := by
    have h1 := (dp_iff (Y := Y)).2 hxn
    rw [sub_zero, Dp, map_pow] at h1
    change ad (rb _ _) x' ^ P.D = 0
    rw [← hred, ← rm_pow had]
    exact Matrix.ext fun i j => (rs_zero_iff (dm_pow had _ i j)).2 (h1 i j)
  obtain ⟨hpow, hgen⟩ := hF inferInstance _ S.semi (Set.range ρ)
    (by rintro _ ⟨γ, rfl⟩; exact pres_red S (hγ γ) (r.aut γ))
    (by rw [← Set.range_comp]; exact span_red hE) x'
    (fun h => hx0 ((Site.inPow_co (j := 1)).2 ((rv_zero_iff hxv).1 h))) hnil
  let H := deepG r Y T n
  let σ := redH Y v (H := H) ((Units.coeHom _).comp H.subtype) fun g => stab_dp g.2.1 v
  have he0 : (e : Res (ofPrime v)) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd he ((CharP.cast_eq_zero_iff _ (chr v) e).1 h)) (by omega)
  obtain ⟨hu1, hu2⟩ := (S.unip_iff hD).1 hu
  obtain ⟨_, ⟨y, hy, rfl⟩, ey⟩ := hgen ((Z.subgroupOf H).map σ) (by
    rintro _ ⟨γ₀, rfl⟩ t
    let γ := (⟨γ₀, rfl⟩ : ρ γ₀ ∈ Set.range ρ).choose
    have hγe : ρ γ = ρ γ₀ := (⟨γ₀, rfl⟩ : ρ γ₀ ∈ Set.range ρ).choose_spec
    have hfF : f γ ∈ F := mem_image_of_mem _ (mem_univ (⟨ρ γ₀, γ₀, rfl⟩ : Set.range ρ))
    obtain ⟨s, hs⟩ := ro_surj v (t / e)
    obtain ⟨g, hg, hgs⟩ := hline s
    have hg' := mem_deepG.2 hg
    have hgi := inv_mem hg'
    obtain ⟨c0, c1⟩ := hT' _ hfF g (stab_dp' hg'.1) hg'.2
    obtain ⟨d0, -⟩ := hT' _ hfF g⁻¹ (stab_dp' hgi.1) hgi.2
    rw [show f γ * g⁻¹ * (f γ)⁻¹ = (f γ * g * (f γ)⁻¹)⁻¹ by group] at d0
    set k := f γ * g * (f γ)⁻¹ with hk
    have hkH : k ∈ H := ⟨⟨LieArith.preserves_mul (LieArith.preserves_mul (r.aut γ) hg.1)
      (r.aut γ⁻¹), fun M => by
        rw [hk, LieArith.cju_mul_left, LieArith.cju_mul_left, cju_rep, hg.2.1, ← map_inv, cju_rep],
      fun y => ⟨fun h => by
        simpa [mulVec_mulVec] using stab_of_dp (fun w => dp_add_one (d0 w)) h,
        stab_of_dp fun w => dp_add_one (c0 w)⟩⟩, c1⟩
    refine ⟨σ (⟨k, hkH⟩ ^ e), ⟨_, ?_, rfl⟩, ?_⟩
    · change k ^ e ∈ Z; exact hZ k (mem_deepG.1 hkH)
    obtain ⟨hex, hrex⟩ := rm_ex hD had s
    rw [← cjm_smul, ← cm_ex] at hex
    rw [← cjm_smul, ← cm_ex, hred] at hrex
    have hgd := stab_dp hg'.1 v
    have hgr : Site.red Y v g = ex (ro v s • ad (Site.cr Y P.ck v) x') :=
      ((Site.red_eq hgd hex).2 hgs).trans hrex
    have hint : ∀ t : Res (ofPrime v), SemiconjBy (Site.red Y v (r.σ γ))
        (ex (t • ad (Site.cr Y P.ck v) x'))
        (ex (t • ad (Site.cr Y P.ck v) (Site.red Y v (r.σ γ) *ᵥ x'))) := fun t =>
      ex_conj (by rw [mul_smul_comm, smul_mul_assoc,
        LieArith.mul_ad_of_preserves (pres_red S (hγ γ) (r.aut γ))])
    have hkd := stab_dp hkH.1 v
    have hkr := (ρ γ).isUnit.mul_right_cancel (Eq.trans (by
      change Site.red Y v k * Site.red Y v (r.σ γ) = _
      rw [← red_mul hkd (hγ γ), show (k : Mat P.D P.k) * r.σ γ = r.σ γ * g from
        congrArg Units.val (inv_mul_cancel_right (f γ * g) (f γ)), red_mul (hγ γ) hgd, hgr])
      (hint _).eq)
    change Site.red Y v ((k ^ e : (Mat P.D P.k)ˣ) : Mat P.D P.k) = _
    rw [Units.val_pow_eq_pow_val, red_pow hkd, hkr, ← hγe]
    refine (ρ γ).isUnit.mul_right_cancel ?_
    change _ * Site.red Y v (r.σ γ) =
      ex (t • ad _ (Site.red Y v (r.σ γ) *ᵥ x')) * Site.red Y v (r.σ γ)
    rw [← ((hint _).pow_right e).eq, ← (hint t).eq, hpow, hs, mul_div_cancel₀ _ he0]) _ hu2
  exact ⟨y, hy, mem_deepG.1 y.2, (Site.red_eq (stab_dp y.2.1 v) hu1).1 ey⟩

end Main

end

end LevelTheory.Loc

namespace LevelTheory

open Loc Shared in
/-- **Spread.** One full one-parameter group modulo `v` suffices for all unipotents. -/
theorem spread (A : Amb) : SpreadC A := by
  rintro ⟨p₁, h₁⟩ e he
  obtain ⟨p₂, h₂⟩ := Large.all (ι := Fin (A.n + 1)) fun d => large_spreadAt d
  refine ⟨max (max p₁ p₂) (max e A.n), fun P r L v hL hbr hp hun hd hE T n hv Z hZ u hu => ?_⟩
  have hD := GapTheory.dim_le_n P
  let Y := latOf L hL
  let S : Site Y P.ck v := ⟨P.simple.2.1, hL.1, hL.2, hbr, fun _ => LieArith.preserves_one, hd⟩
  exact spread_at (r := r) S hE he (by omega) (by omega)
    (h₂ _ (chr v) (by omega) ⟨P.D, Nat.lt_succ_of_le hD⟩) hv
    (h₁ P r L v hL hbr (by omega) hun hd hE) Z hZ hu

end LevelTheory
