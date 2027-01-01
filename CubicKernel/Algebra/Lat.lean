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

public import CubicKernel.Base
public import CubicKernel.Algebra.Place
public import CubicKernel.Algebra.Subfield

@[expose] public section

/-! # Coordinates in a basis of the order; the local lattices -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

instance (Z : Setup) : IsCubic Z.D := ⟨Z.central, Z.rank⟩

/-- The `ℚ`-module structure of `D` coming from its algebra structure. -/
instance (priority := high) modD (Z : Setup) : Module ℚ Z.D := Algebra.toModule

instance (priority := high) smulD (Z : Setup) : SMul ℚ Z.D := Algebra.toSMul

instance (priority := high) dsmulD (Z : Setup) : DistribSMul ℚ Z.D := (Algebra.toModule : Module ℚ Z.D).toDistribSMul

theorem ord (Z : Setup) : IsOrder Z.O := Z.maxO.1

theorem exists_obasis (Z : Setup) : ∃ b : Basis (Fin 9) ℚ Z.D,
    ∀ x, x ∈ Z.O ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = b.repr x i := by
  have : Z.O.IsFullLattice ℚ :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ (ord Z).fg, span_eq_top := (ord Z).span }
  have := Submodule.IsLattice.finite ℚ Z.O
  have := Submodule.IsLattice.free ℚ Z.O
  let b := finBasisOfFinrankEq ℤ Z.O ((Submodule.IsFullLattice.finrank_eq ℚ Z.O).trans Z.rank)
  let B := b.extendOfIsFullLattice ℚ
  have hB : ∀ (y : Z.O) i, B.repr y i = b.repr y i := by
    intro y i
    conv_lhs => rw [← b.sum_repr y]
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ]
    have : ∀ j, ((b j : Z.O) : Z.D) = B j := fun j ↦ (Basis.extendOfIsFullLattice_apply ℚ b j).symm
    simp only [this, Basis.repr_sum_self]
  refine ⟨B, fun x ↦ ⟨fun hx i ↦ ⟨_, (hB ⟨x, hx⟩ i).symm⟩, fun h ↦ ?_⟩⟩
  choose z hz using h
  rw [← B.sum_repr x]
  refine Z.O.sum_mem fun i _ ↦ ?_
  rw [← hz, Int.cast_smul_eq_zsmul, Basis.extendOfIsFullLattice_apply]
  exact Z.O.smul_mem _ (b i).2

/-- A `ℤ`-basis of the order. -/
def ob (Z : Setup) : Basis (Fin 9) ℚ Z.D := (exists_obasis Z).choose

variable {Z : Setup} {v : Place}

theorem mem_O_iff {x : Z.D} : x ∈ Z.O ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = (ob Z).repr x i :=
  (exists_obasis Z).choose_spec x

theorem ob_mem (i : Fin 9) : ob Z i ∈ Z.O := mem_O_iff.2 fun j ↦
  ⟨if i = j then 1 else 0, by rw [Basis.repr_self, Finsupp.single_apply]; split_ifs <;> simp⟩

theorem repr_zsmul (z : ℤ) (x : Z.D) (i : Fin 9) : (ob Z).repr (z • x) i = z * (ob Z).repr x i := by
  rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]

theorem inNO_iff_repr {n : ℕ} {x : Z.D} :
    Z.InNO n x ↔ ∀ i, ∃ z : ℤ, (n : ℚ) * z = (ob Z).repr x i := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    obtain ⟨z, hz⟩ := mem_O_iff.1 hy i
    exact ⟨z, by rw [repr_zsmul, hz]; simp⟩
  · intro h
    choose z hz using h
    refine ⟨∑ i, z i • ob Z i, Z.O.sum_mem fun i _ ↦ Z.O.smul_mem _ (ob_mem i), ?_⟩
    conv_lhs => rw [← (ob Z).sum_repr x]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hz, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]; simp

theorem inNO_one {x : Z.D} : Z.InNO 1 x ↔ x ∈ Z.O := by
  rw [inNO_iff_repr, mem_O_iff]; simp

/-- Every element has a multiple in the order. -/
theorem exists_nsmul_mem (x : Z.D) : ∃ n : ℕ, n ≠ 0 ∧ (n : ℤ) • x ∈ Z.O := by
  refine ⟨∏ i, ((ob Z).repr x i).den, Finset.prod_ne_zero_iff.2 fun i _ ↦ Rat.den_nz _,
    mem_O_iff.2 fun i ↦ ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun i ↦ ((ob Z).repr x i).den) (Finset.mem_univ i)
  refine ⟨m * ((ob Z).repr x i).num, ?_⟩
  rw [repr_zsmul, hm]; push_cast
  rw [← Rat.mul_den_eq_num]; ring

theorem exists_nsmul_mem_all {ι : Type} [Fintype ι] (f : ι → Z.D) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, (n : ℤ) • f i ∈ Z.O := by
  choose n hn h using fun i ↦ exists_nsmul_mem (f i)
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.2 fun i _ ↦ hn i, fun i ↦ ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  rw [hm, mul_comm, Nat.cast_mul, mul_smul]
  exact Z.O.smul_mem _ (h i)

/-! ## Local coordinates -/

theorem loc_apply (x : Z.D) : Z.loc v x = (1 : Kv v) ⊗ₜ x := rfl

/-- Coordinates of `D_v` in the basis of the order. -/
def co (v : Place) : Z.Dv v ≃ₗ[Kv v] (Fin 9 → Kv v) := ((ob Z).baseChange (Kv v)).equivFun

theorem co_tmul (r : Kv v) (x : Z.D) (i : Fin 9) : co v (r ⊗ₜ x) i = r * (ob Z).repr x i := by
  simp [co, Algebra.smul_def, mul_comm]

@[simp] theorem co_loc (x : Z.D) (i : Fin 9) : co v (Z.loc v x) i = (ob Z).repr x i := by
  rw [loc_apply, co_tmul, one_mul]

theorem co_ob (i j : Fin 9) : co v (Z.loc v (ob Z i)) j = if i = j then 1 else 0 := by
  rw [co_loc, Basis.repr_self, Finsupp.single_apply]; split_ifs <;> simp

theorem sum_co (x : Z.Dv v) : ∑ i, co v x i • Z.loc v (ob Z i) = x := by
  simpa [co, loc_apply] using ((ob Z).baseChange (Kv v)).sum_repr x

/-- `x ∈ p^n (O ⊗ ℤ_v)`, for any integer `n`. -/
def Dp (v : Place) (n : ℤ) (x : Z.Dv v) : Prop := ∀ i, VDeep v n (co v x i)

theorem dp_zero (n : ℤ) : Dp v n (0 : Z.Dv v) := fun i ↦ by simpa using vdeep_zero n

theorem Dp.add {n : ℤ} {x y : Z.Dv v} (hx : Dp v n x) (hy : Dp v n y) : Dp v n (x + y) :=
  fun i ↦ by simpa using VDeep.add (hx i) (hy i)

theorem Dp.neg {n : ℤ} {x : Z.Dv v} (hx : Dp v n x) : Dp v n (-x) :=
  fun i ↦ by simpa using VDeep.neg (hx i)

theorem Dp.sub {n : ℤ} {x y : Z.Dv v} (hx : Dp v n x) (hy : Dp v n y) : Dp v n (x - y) :=
  fun i ↦ by simpa using VDeep.sub (hx i) (hy i)

theorem Dp.mono {m n : ℤ} {x : Z.Dv v} (hx : Dp v n x) (h : m ≤ n) : Dp v m x :=
  fun i ↦ VDeep.mono (hx i) h

theorem Dp.smul {m n : ℤ} {r : Kv v} {x : Z.Dv v} (hr : VDeep v m r) (hx : Dp v n x) :
    Dp v (m + n) (r • x) := fun i ↦ by simpa using VDeep.mul hr (hx i)

theorem Dp.smul0 {n : ℤ} {r : Kv v} {x : Z.Dv v} (hr : VDeep v 0 r) (hx : Dp v n x) :
    Dp v n (r • x) := by simpa using Dp.smul hr hx

theorem Dp.smul0' {n : ℤ} {r : Kv v} {x : Z.Dv v} (hr : VDeep v n r) (hx : Dp v 0 x) :
    Dp v n (r • x) := by simpa using Dp.smul hr hx

theorem dp_sum {ι : Type} (s : Finset ι) {n : ℤ} {f : ι → Z.Dv v}
    (h : ∀ i ∈ s, Dp v n (f i)) : Dp v n (∑ i ∈ s, f i) := fun j ↦ by
  simpa using vdeep_sum s fun i hi ↦ h i hi j

theorem dp_loc {x : Z.D} (hx : x ∈ Z.O) : Dp v 0 (Z.loc v x) := fun i ↦ by
  obtain ⟨z, hz⟩ := mem_O_iff.1 hx i
  rw [co_loc, ← hz, Rat.cast_intCast]; exact vdeep_intCast z

theorem dp_one : Dp v 0 (1 : Z.Dv v) := by simpa using dp_loc (v := v) (ord Z).one_mem

theorem dp_algebraMap {n : ℤ} {r : Kv v} (hr : VDeep v n r) : Dp v n (algebraMap (Kv v) _ r : Z.Dv v) := by
  rw [Algebra.algebraMap_eq_smul_one]; exact Dp.smul0' hr dp_one

theorem dp_zpow_smul {m n : ℤ} {x : Z.Dv v} :
    Dp v (m + n) ((v.prime : Kv v) ^ m • x) ↔ Dp v n x :=
  forall_congr' fun i ↦ by simp [vdeep_zpow_mul]

theorem dp_pow_smul {m : ℕ} {n : ℤ} {x : Z.Dv v} :
    Dp v (m + n) ((v.prime : Kv v) ^ m • x) ↔ Dp v n x := by
  rw [← zpow_natCast, dp_zpow_smul]

theorem exists_dp (x : Z.Dv v) : ∃ n : ℕ, Dp v (-n) x := exists_vdeep_all _

theorem Dp.mul {m n : ℤ} {x y : Z.Dv v} (hx : Dp v m x) (hy : Dp v n y) : Dp v (m + n) (x * y) := by
  rw [← sum_co x, ← sum_co y, Finset.sum_mul]
  refine dp_sum _ fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine dp_sum _ fun j _ ↦ ?_
  rw [smul_mul_smul_comm, ← map_mul, ← add_zero (m + n)]
  exact Dp.smul (VDeep.mul (hx i) (hy j)) (dp_loc ((ord Z).mul_mem _ (ob_mem i) _ (ob_mem j)))

theorem Dp.mul' {x y : Z.Dv v} (hx : Dp v 0 x) (hy : Dp v 0 y) : Dp v 0 (x * y) := by
  simpa using hx.mul hy

theorem Dp.mul0 {n : ℤ} {x y : Z.Dv v} (hx : Dp v 0 x) (hy : Dp v n y) : Dp v n (x * y) := by
  simpa using hx.mul hy

theorem Dp.mul0' {n : ℤ} {x y : Z.Dv v} (hx : Dp v n x) (hy : Dp v 0 y) : Dp v n (x * y) := by
  simpa using hx.mul hy

theorem Dp.pow {x : Z.Dv v} (hx : Dp v 0 x) (n : ℕ) : Dp v 0 (x ^ n) := by
  induction n with
  | zero => simpa using dp_one
  | succ n ih => rw [pow_succ]; exact ih.mul' hx

theorem inOv_iff {n : ℕ} {x : Z.Dv v} : Z.InOv v n x ↔ Dp v n x := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨r, hr, y, hy, rfl⟩ := hx; exact Dp.smul0' hr (dp_loc hy)
    | zero => exact dp_zero _
    | add _ _ _ _ a b => exact a.add b
    | neg _ _ a => exact a.neg
  · intro h
    rw [← sum_co x]
    exact AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.subset_closure ⟨_, h i, _, ob_mem i, rfl⟩

theorem inK_iff {n : ℕ} {g : Z.Gv v} : Z.InK v n g ↔ Dp v n (Z.lval g - 1) := inOv_iff

theorem inNO_iff' {n : ℕ} (hn : n ≠ 0) (x : Z.D) :
    Z.InNO n x ↔ ∀ v, Dp v (n.factorization v.prime) (Z.loc v x) := by
  rw [inNO_iff_repr]
  constructor
  · intro h v i
    obtain ⟨z, hz⟩ := h i
    rw [co_loc, ← hz, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast]
    exact VDeep.mul0' ((vdeep_natCast_iff _ _).2 (Nat.ordProj_dvd _ _)) (vdeep_intCast z)
  · exact fun h i ↦ exists_int_of_vdeep_fact hn fun v ↦ by simpa using h v i

theorem mem_O_iff_dp {x : Z.D} : x ∈ Z.O ↔ ∀ v, Dp v 0 (Z.loc v x) := by
  rw [← inNO_one, inNO_iff' one_ne_zero]; simp

theorem finite_not_dp (x : Z.D) : {v : Place | ¬ Dp v 0 (Z.loc v x)}.Finite := by
  obtain ⟨n, hn, h⟩ := exists_nsmul_mem x
  refine (finite_dvd hn).subset fun v hv ↦ ?_
  by_contra hd
  apply hv
  intro i
  have := dp_loc (v := v) h i
  rw [co_loc, repr_zsmul] at this
  rw [co_loc]
  push_cast at this
  have h2 := VDeep.mul' (vdeep_inv (valued_natCast_of_not_dvd hd)) this
  rwa [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)] at h2

/-! ## Approximation in the lattice -/

/-- Simultaneous approximation of local integral elements by an element of the order. -/
theorem exists_approx (s : Finset Place) (x : ∀ v : Place, Z.Dv v)
    (hx : ∀ v ∈ s, Dp v 0 (x v)) (n : Place → ℕ) :
    ∃ y ∈ Z.O, ∀ v ∈ s, Dp v (n v) (x v - Z.loc v y) := by
  choose z hz using fun i ↦ exists_int_approx s (fun v ↦ co v (x v) i) (fun v hv ↦ hx v hv i) n
  refine ⟨∑ i, z i • ob Z i, Z.O.sum_mem fun i _ ↦ Z.O.smul_mem _ (ob_mem i), fun v hv i ↦ ?_⟩
  have : (ob Z).repr (∑ i, z i • ob Z i) i = z i := by
    simp only [← Int.cast_smul_eq_zsmul ℚ, Basis.repr_sum_self]
  rw [map_sub, Pi.sub_apply, co_loc, this, Rat.cast_intCast]
  exact hz i v hv

theorem exists_near {x : Z.Dv v} (hx : Dp v 0 x) (n : ℕ) :
    ∃ y ∈ Z.O, Dp v n (x - Z.loc v y) := by
  choose z hz using fun i ↦ exists_int_near (hx i) n
  refine ⟨∑ i, z i • ob Z i, Z.O.sum_mem fun i _ ↦ Z.O.smul_mem _ (ob_mem i), fun i ↦ ?_⟩
  have : (ob Z).repr (∑ i, z i • ob Z i) i = z i := by
    simp only [← Int.cast_smul_eq_zsmul ℚ, Basis.repr_sum_self]
  rw [map_sub, Pi.sub_apply, co_loc, this, Rat.cast_intCast]
  exact hz i

theorem exists_near_rat (x : Z.Dv v) (n : ℤ) : ∃ y : Z.D, Dp v n (x - Z.loc v y) := by
  choose q hq using fun i ↦ exists_rat_near (co v x i) n
  refine ⟨∑ i, q i • ob Z i, fun i ↦ ?_⟩
  rw [map_sub, Pi.sub_apply, co_loc, Basis.repr_sum_self]
  exact hq i

theorem loc_smul (q : ℚ) (x : Z.D) : Z.loc v (q • x) = (q : Kv v) • Z.loc v x := by
  rw [map_smul, ← algebraMap_smul (Kv v) q, eq_ratCast]

theorem loc_zsmul (z : ℤ) (x : Z.D) : Z.loc v (z • x) = (z : Kv v) • Z.loc v x := by
  rw [← Int.cast_smul_eq_zsmul ℚ, loc_smul, Rat.cast_intCast]

/-! ## Linear maps are bounded -/

theorem exists_dp_linear (f : Z.Dv v →ₗ[Kv v] Kv v) :
    ∃ k : ℕ, ∀ n x, Dp v n x → VDeep v (n - k) (f x) := by
  obtain ⟨k, hk⟩ := exists_vdeep_all fun i ↦ f (Z.loc v (ob Z i))
  refine ⟨k, fun n x hx ↦ ?_⟩
  rw [← sum_co x, map_sum]
  exact vdeep_sum _ fun i _ ↦ by rw [map_smul, sub_eq_add_neg]; exact VDeep.mul (hx i) (hk i)

theorem exists_dp_linear' (f : Z.Dv v →ₗ[Kv v] Z.Dv v) :
    ∃ k : ℕ, ∀ n x, Dp v n x → Dp v (n - k) (f x) := by
  choose m hm using fun i ↦ exists_dp (f (Z.loc v (ob Z i)))
  refine ⟨Finset.univ.sup m, fun n x hx ↦ ?_⟩
  rw [← sum_co x, map_sum]
  refine dp_sum _ fun i _ ↦ ?_
  rw [map_smul, sub_eq_add_neg]
  exact Dp.smul (hx i) ((hm i).mono (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup (Finset.mem_univ i)))))

/-! ## Local maximality -/

/-- A bounded overorder of `O ⊗ ℤ_v` equals it. -/
theorem dp_of_overorder (Λ : Z.Dv v → Prop) (k : ℕ) (hadd : ∀ x y, Λ x → Λ y → Λ (x + y))
    (hneg : ∀ x, Λ x → Λ (-x)) (hmul : ∀ x y, Λ x → Λ y → Λ (x * y))
    (hle : ∀ x, Dp v 0 x → Λ x) (hbd : ∀ x, Λ x → Dp v (-k) x) {x : Z.Dv v} (hx : Λ x) :
    Dp v 0 x := by
  have hp : (v.prime : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (prime_prime v).ne_zero)
  let c : ℚ := (v.prime : ℚ) ^ k
  have hc : ∀ (w : Place) y, Z.loc w (c • y) = (v.prime : Kv w) ^ k • Z.loc w y := fun w y ↦ by
    rw [loc_smul]; simp [c]
  let O' : Submodule ℤ Z.D :=
    { carrier := {y | Λ (Z.loc v y) ∧ ∀ w, w ≠ v → Dp w 0 (Z.loc w y)}
      add_mem' := fun ha hb ↦ ⟨by rw [map_add]; exact hadd _ _ ha.1 hb.1,
        fun w hw ↦ by rw [map_add]; exact (ha.2 w hw).add (hb.2 w hw)⟩
      zero_mem' := ⟨by rw [map_zero]; exact hle _ (dp_zero _), fun w _ ↦ by
        rw [map_zero]; exact dp_zero _⟩
      smul_mem' := fun z y hy ↦ by
        have h1 : ∀ m : ℕ, Λ (Z.loc v (m • y)) ∧ ∀ w, w ≠ v → Dp w 0 (Z.loc w (m • y)) := by
          intro m
          induction m with
          | zero => exact ⟨by rw [zero_smul, map_zero]; exact hle _ (dp_zero _), fun w _ ↦ by
              rw [zero_smul, map_zero]; exact dp_zero _⟩
          | succ m ih =>
            rw [succ_nsmul]
            exact ⟨by rw [map_add]; exact hadd _ _ ih.1 hy.1,
              fun w hw ↦ by rw [map_add]; exact (ih.2 w hw).add (hy.2 w hw)⟩
        rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
        · rw [natCast_zsmul]; exact h1 m
        · rw [neg_smul, natCast_zsmul]
          exact ⟨by rw [map_neg]; exact hneg _ (h1 m).1,
            fun w hw ↦ by rw [map_neg]; exact ((h1 m).2 w hw).neg⟩ }
  have hO' : ∀ y, y ∈ O' ↔ Λ (Z.loc v y) ∧ ∀ w, w ≠ v → Dp w 0 (Z.loc w y) := fun _ ↦ Iff.rfl
  have hsub : Z.O ≤ O' := fun y hy ↦ ⟨hle _ (dp_loc hy), fun w _ ↦ dp_loc hy⟩
  have hfg : O'.FG := by
    let f : Z.D →ₗ[ℤ] Z.D := (c⁻¹ • (LinearMap.id : Z.D →ₗ[ℚ] Z.D)).restrictScalars ℤ
    refine Submodule.FG.of_le ((ord Z).fg.map f) fun y hy ↦ ⟨c • y, mem_O_iff_dp.2 fun w ↦ ?_, ?_⟩
    · rw [hc]
      by_cases hw : w = v
      · subst hw; simpa using (dp_pow_smul (m := k)).2 (hbd _ hy.1)
      · exact Dp.smul0 (VDeep.pow (vdeep_natCast _) _) (hy.2 w hw)
    · exact inv_smul_smul₀ hp y
  have hord : IsOrder O' := ⟨hfg, hsub (ord Z).one_mem, fun a ha b hb ↦
    ⟨by rw [map_mul]; exact hmul _ _ ha.1 hb.1,
      fun w hw ↦ by rw [map_mul]; exact (ha.2 w hw).mul' (hb.2 w hw)⟩,
    eq_top_iff.2 ((ord Z).span ▸ Submodule.span_mono hsub)⟩
  have hback := Z.maxO.2 hord hsub
  obtain ⟨y, hy, hd⟩ := exists_near (x := (v.prime : Kv v) ^ k • x)
    (by simpa using (dp_pow_smul (m := k)).2 (hbd _ hx)) k
  have hp' : (v.prime : Kv v) ^ k ≠ 0 := pow_ne_zero _ prime_ne_zero'
  have hdiff : Dp v 0 (x - Z.loc v (c⁻¹ • y)) := by
    rw [← dp_pow_smul (m := k), smul_sub, ← hc, smul_inv_smul₀ hp]
    simpa using hd
  have hy' : c⁻¹ • y ∈ O' := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · have := hadd _ _ hx (hneg _ (hle _ hdiff))
      rwa [← sub_eq_add_neg, sub_sub_cancel] at this
    · rw [loc_smul]
      refine Dp.smul0 ?_ (dp_loc hy)
      have : ¬ w.prime ∣ v.prime ^ k := fun h ↦ hw (prime_injective
        ((Nat.prime_dvd_prime_iff_eq (prime_prime w) (prime_prime v)).1
          ((prime_prime w).dvd_of_dvd_pow h)))
      simpa [c] using vdeep_inv (valued_natCast_of_not_dvd this)
  simpa using hdiff.add (dp_loc (hback hy'))

end

end CubicKernel.Arith
