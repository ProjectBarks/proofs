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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Embed.Lattice
public import ThinPart.Quaternion.Embed.LocSq
public import ThinPart.Quaternion.Squares.Selmer
public import ThinPart.Quaternion.Squares.Units

@[expose] public section

set_option linter.all false

/-!
# The size of the 2-Selmer group

If `S` generates the class group, the 2-Selmer group has `2 ^ (|S| + |Inf|)` classes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Embed

open Subgroup NumberField GapTheory.QF.Squares

variable {K : Type} [Field K] [NumberField K]

theorem ord_umul (v : Pl K) (x y : Kˣ) : ord v ((x * y : Kˣ) : K) = ord v x + ord v y :=
  ord_mul v x.ne_zero y.ne_zero

theorem ord_uinv (v : Pl K) (x : Kˣ) : ord v ((x⁻¹ : Kˣ) : K) = -ord v x := by simp

theorem ord_upow (v : Pl K) (x : Kˣ) (n : ℕ) : ord v ((x ^ n : Kˣ) : K) = n * ord v x := by
  simp [ord_pow]

/-- The valuation on `Kˣ`. -/
def ordU (v : Pl K) : Kˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (ord v x)
  map_one' := by simp
  map_mul' x y := by rw [ord_umul]; rfl

theorem mem_ordU_ker {v : Pl K} {x : Kˣ} : x ∈ (ordU v).ker ↔ ord v x = 0 :=
  ⟨fun h => congrArg Multiplicative.toAdd h, fun h => congrArg Multiplicative.ofAdd h⟩

/-- Elements of even valuation at `v`. -/
def evn (v : Pl K) : Subgroup Kˣ where
  carrier := {x | Even (ord v x)}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    show Even (ord v _)
    rw [ord_umul]; exact Even.add hx hy
  inv_mem' {x} hx := by
    show Even (ord v _)
    rw [ord_uinv]; exact Even.neg hx

theorem mem_evn {v : Pl K} {x : Kˣ} : x ∈ evn v ↔ Even (ord v x) := Iff.rfl

/-- The 2-Selmer group, as a subgroup of `Kˣ`. -/
def sel (S : Finset (Pl K)) : Subgroup Kˣ where
  carrier := {x | ∀ v ∉ S, Even (ord v x)}
  one_mem' _ _ := (evn _).one_mem
  mul_mem' hx hy v hv := (evn v).mul_mem (hx v hv) (hy v hv)
  inv_mem' hx v hv := (evn v).inv_mem (hx v hv)

theorem inB_iff {S : Finset (Pl K)} {x : Kˣ} : InB S (x : K) ↔ x ∈ sel S :=
  ⟨And.right, fun h => ⟨x.ne_zero, h⟩⟩

theorem sel_mono {S T : Finset (Pl K)} (h : S ⊆ T) : sel S ≤ sel T :=
  fun _ hx v hv => hx v fun h' => hv (h h')

theorem sqs_le_evn (v : Pl K) : sqs Kˣ ≤ evn v := by
  rintro _ ⟨x, rfl⟩
  rw [mem_evn, powMonoidHom_apply, ord_upow]; exact ⟨ord v x, by push_cast; ring⟩

theorem sqs_le_sel (S : Finset (Pl K)) : sqs Kˣ ≤ sel S := fun _ hx v _ => sqs_le_evn v hx

/-- `S`-units. -/
def sun (S : Finset (Pl K)) : Subgroup Kˣ where
  carrier := {x | ∀ v ∉ S, ord v x = 0}
  one_mem' _ _ := by simp
  mul_mem' hx hy v hv := by rw [ord_umul, hx v hv, hy v hv, add_zero]
  inv_mem' hx v hv := by rw [ord_uinv, hx v hv, neg_zero]

theorem mem_sun {S : Finset (Pl K)} {x : Kˣ} : x ∈ sun S ↔ ∀ v ∉ S, ord v x = 0 := Iff.rfl

theorem sun_le_sel (S : Finset (Pl K)) : sun S ≤ sel S := fun _ hx v hv => by
  rw [hx v hv]; exact ⟨0, rfl⟩

theorem inv_mul_mem_sqs {x y : Kˣ} (h : IsSquare ((x : K) * y)) : x⁻¹ * y ∈ sqs Kˣ := by
  have := mul_mem (mem_sqs_units (g := x * y) |>.2 h) (sq_mem_sqs x⁻¹)
  rwa [sq, mul_comm x y, mul_assoc, mul_inv_cancel_left, mul_comm] at this

theorem sel_eq_sup {S : Finset (Pl K)} (hS : GenCl S) : sel S = sun S ⊔ sqs Kˣ := by
  refine le_antisymm (fun x hx => ?_) (sup_le (sun_le_sel S) (sqs_le_sel S))
  obtain ⟨a, ha, hxa⟩ := exists_int_rep x.ne_zero
  let a' : Kˣ := Units.mk0 _ (coe_ne_zero' ha)
  have h1 : x⁻¹ * a' ∈ sqs Kˣ := inv_mul_mem_sqs hxa
  have ha' : a' ∈ sel S := by simpa using mul_mem hx (sqs_le_sel S h1)
  obtain ⟨c, hc, hac, hco⟩ := exists_unit_outside hS ha (inB_iff.2 ha')
  let c' : Kˣ := Units.mk0 c hc
  have h2 : c'⁻¹ * a' ∈ sqs Kˣ := inv_mul_mem_sqs (by rwa [mul_comm])
  refine mem_sup.2 ⟨c', hco, c'⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
  have := mul_mem h2 (inv_mem h1)
  rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this

theorem sqs_relIndex_sun (S : Finset (Pl K)) :
    (sqs Kˣ).relIndex (sun S) = (dbl (sun S)).relIndex (sun S) := by
  rw [← inf_relIndex_right (sqs Kˣ) (sun S), ← inf_relIndex_right (dbl (sun S)) (sun S)]
  congr 1
  refine le_antisymm ?_ fun g hg => ⟨map_le_range _ _ hg.1, hg.2⟩
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  refine ⟨⟨y, fun v hv => ?_, rfl⟩, hy⟩
  have := hy v hv
  rw [powMonoidHom_apply, ord_upow] at this
  push_cast at this; omega

/-! ### Units -/

open NumberField.Units NumberField.Units.dirichletUnitTheorem

variable (K) in
/-- Units of the ring of integers inside `Kˣ`. -/
def ofU : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)

theorem sun_empty : sun (∅ : Finset (Pl K)) = (⊤ : Subgroup (𝓞 K)ˣ).map (ofU K) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := exists_coe_of_intAt (x := (x : K)) fun v =>
      intAt_of_nonneg v (hx v (by simp)).ge
    obtain ⟨b, hb⟩ := exists_coe_of_intAt (x := ((x⁻¹ : Kˣ) : K)) fun v =>
      intAt_of_nonneg v (inv_mem hx v (by simp)).ge
    have hab : a * b = 1 := RingOfIntegers.coe_injective (by
      change up a * up b = 1
      rw [ha, hb, Units.mul_inv])
    exact ⟨Units.mkOfMulEqOne a b hab, trivial, Units.ext ha⟩
  · rintro ⟨u, -, rfl⟩ v _
    exact (ord_coe_eq_zero v u.ne_zero).2 fun h => v.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)

theorem card_ker_sq {F : Type*} [Field F] [CharZero F] (Z : Subgroup Fˣ) (hZ : -1 ∈ Z) :
    Nat.card (Z ⊓ (powMonoidHom 2 : Fˣ →* Fˣ).ker : Subgroup Fˣ) = 2 := by
  have : ((Z ⊓ (powMonoidHom 2 : Fˣ →* Fˣ).ker : Subgroup Fˣ) : Set Fˣ) = {1, -1} := by
    ext g
    constructor
    · rintro ⟨-, h⟩
      have : (g : F) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, show g ^ 2 = 1 from h]; rfl
      rcases sq_eq_one_iff.1 this with h | h
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Units.ext h)
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact ⟨hZ, by simp⟩
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, this, Set.ncard_pair]
  intro h
  have := congrArg Units.val h
  norm_num at this

variable (K) in
/-- The logarithmic embedding on `Kˣ`. -/
def logU : Kˣ →* Multiplicative ({w : InfinitePlace K // w ≠ w₀} → ℝ) where
  toFun x := Multiplicative.ofAdd fun w => wlog w.1 x
  map_one' := by apply Multiplicative.toAdd.injective; ext; simp [wlog]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective; ext w; exact wlog_mul w.1 x.ne_zero y.ne_zero

theorem img_logU : ((img (logU K) (sun ∅) : AddSubgroup _) : Set _) =
    (unitLattice K : Set (logSpace K)) := by
  ext l
  rw [SetLike.mem_coe, mem_img, sun_empty]
  constructor
  · rintro ⟨_, ⟨u, -, rfl⟩, rfl⟩
    exact ⟨Additive.ofMul u, trivial, rfl⟩
  · rintro ⟨u, -, rfl⟩
    exact ⟨_, ⟨u.toMul, trivial, rfl⟩, rfl⟩

open scoped Classical in
theorem relIndex_dbl_empty :
    (dbl (sun (∅ : Finset (Pl K)))).relIndex (sun ∅) = 2 ^ Fintype.card (InfinitePlace K) := by
  have hmem : ∀ u : (𝓞 K)ˣ, ofU K u ∈ (logU K).ker ↔ u ∈ torsion K := fun u => by
    rw [← logEmbedding_eq_zero_iff]; rfl
  have hker : sun ∅ ⊓ (logU K).ker = (torsion K).map (ofU K) := by
    rw [sun_empty]
    ext x
    constructor
    · rintro ⟨⟨u, -, rfl⟩, h⟩; exact ⟨u, (hmem u).1 h, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, trivial, rfl⟩, (hmem u).2 hu⟩
  have : Finite (sun ∅ ⊓ (logU K).ker : Subgroup Kˣ) := by
    rw [hker]; exact Finite.of_surjective _ ((ofU K).subgroupMap_surjective _)
  have hd : Disc (img (logU K) (sun ∅)) := fun C => by
    refine (unitLattice_inter_ball_finite K (max C 0)).subset ?_
    rintro l ⟨hl, hC⟩
    refine ⟨img_logU (K := K) ▸ hl, ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun i => (hC i).trans (le_max_left _ _)
  have hneg : (-1 : Kˣ) ∈ sun ∅ ⊓ (logU K).ker := by
    rw [hker, show (-1 : Kˣ) = ofU K (-1) by ext; simp [ofU]]
    exact ⟨_, neg_one_mem_torsion, rfl⟩
  rw [relIndex_dbl_eq (logU K) hd (by rw [img_logU]; exact unitLattice_span_eq_top K),
    card_ker_sq _ hneg, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    ← pow_succ]
  simp [Nat.sub_add_cancel (Fintype.card_pos (α := InfinitePlace K))]

/-! ### `S`-units -/

theorem relIndex_dbl_sun (S : Finset (Pl K)) :
    (dbl (sun S)).relIndex (sun S) = 2 ^ (S.card + Fintype.card (InfinitePlace K)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [relIndex_dbl_empty, Finset.card_empty, zero_add]
  | insert v S hv ih =>
    have hk : sun (insert v S) ⊓ (ordU v).ker = sun S := by
      ext x
      rw [mem_inf, mem_ordU_ker, mem_sun, mem_sun]
      constructor
      · rintro ⟨h, h'⟩ w hw
        by_cases hwv : w = v
        · rw [hwv]; exact h'
        · exact h w (by simp [hwv, hw])
      · intro h
        exact ⟨fun w hw => h w fun h' => hw (Finset.mem_insert_of_mem h'), h v hv⟩
    have hne : (sun (insert v S)).map (ordU v) ≠ ⊥ := fun h => by
      obtain ⟨a, ha, hav, hs⟩ := exists_supp v
      have hmem : Units.mk0 _ (coe_ne_zero' ha) ∈ sun (insert v S) := fun w hw =>
        (ord_coe_eq_zero w ha).2 fun hm => hw (by rw [hs w hm]; exact Finset.mem_insert_self _ _)
      have := mem_map_of_mem (ordU v) hmem
      rw [h, mem_bot] at this
      exact ((ord_coe_pos v ha).2 hav).ne' (mem_ordU_ker.1 this)
    have h2 : (dbl (sun (insert v S))).relIndex (sun S) = (dbl (sun S)).relIndex (sun S) := by
      rw [← inf_relIndex_right (dbl (sun (insert v S))) (sun S),
        ← inf_relIndex_right (dbl (sun S)) (sun S)]
      congr 1
      refine le_antisymm ?_ fun g hg => ⟨dbl_mono (hk ▸ inf_le_left) hg.1, hg.2⟩
      rintro _ ⟨⟨y, hy, rfl⟩, hyS⟩
      refine ⟨⟨y, fun w hw => ?_, rfl⟩, hyS⟩
      have := hyS w hw
      rw [powMonoidHom_apply, ord_upow] at this
      push_cast at this; omega
    rw [← relIndex_map_mul (ordU v) (dbl_le _), map_dbl, hk, h2, ih, dbl,
      relIndex_double _ hne, Finset.card_insert_of_notMem hv, ← pow_succ']
    ring_nf

/-- The number of places in `S` and at infinity. -/
def npl (S : Finset (Pl K)) : ℕ := S.card + Fintype.card (InfinitePlace K)

/-- **The size of the 2-Selmer group.** -/
theorem relIndex_sel {S : Finset (Pl K)} (hS : GenCl S) :
    (sqs Kˣ).relIndex (sel S) = 2 ^ npl S := by
  rw [sel_eq_sup hS, relIndex_sup_right, sqs_relIndex_sun, relIndex_dbl_sun, npl]

theorem relIndex_sel_ne {S : Finset (Pl K)} (hS : GenCl S) : (sqs Kˣ).relIndex (sel S) ≠ 0 := by
  rw [relIndex_sel hS]; positivity

end GapTheory.QF.Embed

end
