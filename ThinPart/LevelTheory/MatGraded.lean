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

public import ThinPart.LevelTheory.Graded
public import ThinPart.LevelTheory.LapOp
public import ThinPart.LevelTheory.LocalBasis

@[expose] public section

set_option linter.all false

/-!
# The graded bound for groups of integral matrices

Let `ρ : G →* M_n(F)` and let `U` be a subgroup on which `ρ` takes values in `SL_n(O)`. For a
family `t` in `U` with `π ^ c ∈ lapDet ρ t • O` and any subgroup `H` normalized by the `t i`
and containing a congruence subgroup of `U`, the number of cosets of `H` in the first
congruence subgroup of `U` fixed by the `t i` is at most `q ^ (2 c n²)`.
-/

set_option autoImplicit false

namespace LevelTheory

open Matrix Finset Place

noncomputable section

namespace Place

variable {F : Type} [Field F] {P : Place F} {n : ℕ} {i j : ℤ}
  {M N : Matrix (Fin n) (Fin n) F}

/-- The trace of `x - 1` for `x` of determinant one close to `1`. -/
theorem ds_trace_of_det {j : ℕ} (h : P.Dm j M) (hd : (1 + M).det = 1) : P.Ds (2 * j) M.trace := by
  have h' : P.Dm 0 (P.π ^ (-(j : ℤ)) • M) := by
    rw [← Dm.zpow_smul (j : ℤ), smul_smul, ← zpow_add₀ P.π_ne]; simpa using h
  set M' := P.π ^ (-(j : ℤ)) • M
  have e : M = P.π ^ j • M' := by
    rw [smul_smul, ← zpow_natCast, ← zpow_add₀ P.π_ne]; simp
  let r : P.O := ⟨P.π, P.π_mem⟩ ^ j
  have key := congrArg P.O.subtype (det_one_add_smul r h'.lift)
  have hm : P.O.subtype (1 + r • h'.lift).det = (1 + P.π ^ j • M').det := by
    rw [RingHom.map_det]; congr 1; ext a b
    simp only [r, RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, map_pow, Matrix.one_apply]
    congr 1; split_ifs <;> simp
  have htr : P.O.subtype h'.lift.trace = M'.trace := AddMonoidHom.map_trace P.O.subtype h'.lift
  rw [hm, ← e, hd] at key
  simp only [map_add, map_mul, map_one, map_pow, htr] at key
  set w := (det (1 + (Polynomial.X : Polynomial P.O) • h'.lift.map Polynomial.C)).divX.divX.eval r
  have hr : P.O.subtype r = P.π ^ j := by simp [r]
  rw [hr] at key
  have : M.trace = -(P.O.subtype w * P.π ^ (2 * j : ℤ)) := by
    rw [e, trace_smul, smul_eq_mul, show (2 * j : ℤ) = ((j * 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul]
    linear_combination -key
  rw [this]
  exact (Ds.mul' (ds_zero_iff.2 w.2) (ds_zpow _) (by omega)).neg

/-! ### Integral operators on matrices -/

/-- Every entry is divisible by `π ^ i`. -/
def Dop (P : Place F) (i : ℤ) (T : Matrix (Fin n × Fin n) (Fin n × Fin n) F) : Prop :=
  ∀ a b, P.Ds i (T a b)

theorem Dop.app {T : Matrix (Fin n × Fin n) (Fin n × Fin n) F} (hT : P.Dop i T) (h : P.Dm j M) :
    P.Dm (i + j) (unvec (T *ᵥ mvec M)) := fun a b =>
  Ds.sum fun c _ => (hT (a, b) c).mul (h c.1 c.2)

theorem dop_sand (h : P.Dm 0 M) (h' : P.Dm 0 N) : P.Dop 0 (sand M N) := fun a b =>
  (h a.1 b.1).mul' (h' b.2 a.2) le_rfl

theorem dop_ite (p : Prop) [Decidable p] : P.Ds 0 (if p then 1 else 0) := by
  split_ifs; exacts [Ds.one, Ds.zero 0]

theorem Dop.det_mem {T : Matrix (Fin n × Fin n) (Fin n × Fin n) F} (hT : P.Dop 0 T) :
    T.det ∈ P.O := by
  let T' : Matrix (Fin n × Fin n) (Fin n × Fin n) P.O := Matrix.of fun a b => ⟨T a b, ds_zero_iff.1 (hT a b)⟩
  change (P.O.subtype.mapMatrix T').det ∈ _
  rw [← RingHom.map_det]; exact T'.det.2

theorem Dop.adjugate {T : Matrix (Fin n × Fin n) (Fin n × Fin n) F} (hT : P.Dop 0 T) :
    P.Dop 0 T.adjugate := by
  let T' : Matrix (Fin n × Fin n) (Fin n × Fin n) P.O := Matrix.of fun a b => ⟨T a b, ds_zero_iff.1 (hT a b)⟩
  change P.Dop 0 (P.O.subtype.mapMatrix T').adjugate
  rw [← RingHom.map_adjugate]; exact fun a b => ds_zero_iff.2 (T'.adjugate a b).2

end Place

variable {F : Type} [Field F] {n : ℕ} {G : Type*} [Group G] (P : Place F)
  (ρ : G →* Matrix (Fin n) (Fin n) F)

theorem ρ_mul_inv (g : G) : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem ρ_inv_mul (g : G) : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

/-- The congruence subgroup `{u ∈ U | ρ u ≡ 1 mod π ^ j}`. -/
def cong (U : Subgroup G) (hU : ∀ u ∈ U, P.Dm 0 (ρ u)) (j : ℕ) : Subgroup G where
  carrier := {u | u ∈ U ∧ P.Dm j (ρ u - 1)}
  one_mem' := ⟨one_mem _, by simpa using Dm.zero (P := P) (n := n) j⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨mul_mem hx hy, ?_⟩
    have : ρ (x * y) - 1 = ρ x * (ρ y - 1) + (ρ x - 1) := by rw [map_mul]; noncomm_ring
    rw [this]; exact ((hU x hx).mul' hy' (by omega)).add hx'
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨inv_mem hx, ?_⟩
    have : ρ x⁻¹ - 1 = -(ρ x⁻¹ * (ρ x - 1)) := by rw [mul_sub, ρ_inv_mul]; noncomm_ring
    rw [this]; exact ((hU _ (inv_mem hx)).mul' hx' (by omega)).neg

variable {P ρ} {U : Subgroup G} {hU : ∀ u ∈ U, P.Dm 0 (ρ u)}

theorem cong_anti (j i : ℕ) (h : j ≤ i) : cong P ρ U hU i ≤ cong P ρ U hU j :=
  fun _ hx => ⟨hx.1, Dm.mono hx.2 (by exact_mod_cast h)⟩

theorem cong_zero : cong P ρ U hU 0 = U :=
  le_antisymm (fun _ hx => hx.1) fun u hu => ⟨hu, (hU u hu).sub Dm.one⟩

theorem ρ_conj_sub_one (g x : G) : ρ (g * x * g⁻¹) - 1 = cj ρ g (ρ x - 1) := by
  rw [cj, mul_sub, sub_mul, mul_one, ρ_mul_inv, map_mul, map_mul]

theorem dm_cj {g : G} (hg : g ∈ U) (hU : ∀ u ∈ U, P.Dm 0 (ρ u)) {i : ℤ}
    {X : Matrix (Fin n) (Fin n) F} (h : P.Dm i X) : P.Dm i (cj ρ g X) :=
  ((hU g hg).mul' h (k := i) (by omega)).mul' (hU _ (inv_mem hg)) (by omega)

theorem stable_cong (j : ℕ) : Stable U (cong P ρ U hU j) := fun g hg x hx =>
  ⟨mul_mem (mul_mem hg hx.1) (inv_mem hg), by rw [ρ_conj_sub_one]; exact dm_cj hg hU hx.2⟩

theorem relIndex_cong (j : ℕ) : (cong P ρ U hU (j + 1)).relIndex (cong P ρ U hU j) ≠ 0 ∧
    (cong P ρ U hU (j + 1)).relIndex (cong P ρ U hU j) ≤ P.q ^ (n * n) := by
  let f : cong P ρ U hU j → Fin n → Fin n → Fin P.q := fun x a b => P.res j ((ρ x - 1) a b)
  have hf : ∀ x y, f x = f y → (x : G)⁻¹ * y ∈ cong P ρ U hU (j + 1) := fun x y e => by
    refine ⟨mul_mem (inv_mem x.2.1) y.2.1, ?_⟩
    have h : P.Dm (j + 1) (ρ y - ρ x) := fun a b => by
      simpa using ds_sub_of_res (x.2.2 a b) (y.2.2 a b) (congrFun (congrFun e a) b)
    have : ρ ((x : G)⁻¹ * y) - 1 = ρ (x : G)⁻¹ * (ρ y - ρ x) := by
      rw [mul_sub, ρ_inv_mul, map_mul]
    rw [this]; exact_mod_cast (hU _ (inv_mem x.2.1)).mul' h (by omega)
  have hinj : Function.Injective fun q : cong P ρ U hU j ⧸
      (cong P ρ U hU (j + 1)).subgroupOf (cong P ρ U hU j) => f q.out := fun q q' e => by
    rw [← q.out_eq, ← q'.out_eq]; exact QuotientGroup.eq.2 (hf _ _ e)
  have := Finite.of_injective _ hinj
  refine ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ hinj).trans ?_⟩
  simp [pow_mul]

theorem dm_mul_sub (j : ℕ) {x y : G} (hx : P.Dm j (ρ x - 1)) (hy : P.Dm j (ρ y - 1)) :
    P.Dm (2 * j : ℕ) (ρ (x * y) - 1 - (ρ x - 1 + (ρ y - 1))) := by
  have : ρ (x * y) - 1 - (ρ x - 1 + (ρ y - 1)) = (ρ x - 1) * (ρ y - 1) := by
    rw [map_mul]; noncomm_ring
  rw [this]; exact hx.mul' hy (by push_cast; omega)

theorem dm_inv_add (j : ℕ) {x : G} (hx : P.Dm j (ρ x - 1)) (hx' : P.Dm j (ρ x⁻¹ - 1)) :
    P.Dm (2 * j : ℕ) (ρ x⁻¹ - 1 + (ρ x - 1)) := by
  simpa using (dm_mul_sub j hx' hx).neg

/-- The commutator is, to first order, the difference of the conjugate. -/
theorem dm_dsp (j : ℕ) {x s : G} (hx : x ∈ cong P ρ U hU j)
    (hs : s ∈ U) : P.Dm (2 * j : ℕ) (ρ (dsp x s) - 1 - (cj ρ s (ρ x - 1) - (ρ x - 1))) := by
  have h1 := (inv_mem hx).2
  have h2 : P.Dm j (ρ (s * x * s⁻¹) - 1) := (stable_cong j s hs x hx).2
  have h3 := dm_mul_sub j h1 h2
  rw [ρ_conj_sub_one] at h3
  rw [show dsp x s = x⁻¹ * (s * x * s⁻¹) by simp [dsp, mul_assoc]]
  convert h3.add (dm_inv_add j hx.2 h1) using 1; abel

variable {ι : Type*} [Fintype ι]

/-- The list of elements of the family and their inverses. -/
def witList (t : ι → G) : List G := (univ : Finset ι).toList.flatMap fun i => [t i, (t i)⁻¹]

/-- The witness word. -/
def wit (t : ι → G) (x : G) : G := ((witList t).map (dsp x)).prod

theorem lap_eq_list (t : ι → G) (X : Matrix (Fin n) (Fin n) F) :
    lap ρ t X = ((witList t).map fun s => cj ρ s X - X).sum := by
  rw [lap, ← sum_map_toList, witList]
  induction (univ : Finset ι).toList with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.cons_append,
      List.nil_append, ← ih, lap1, add_assoc]

theorem mem_witList {t : ι → G} {s : G} (hs : s ∈ witList t) :
    s ∈ Subgroup.closure (Set.range t) := by
  simp only [witList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
  obtain ⟨i, -, rfl | rfl⟩ := hs
  · exact Subgroup.subset_closure ⟨i, rfl⟩
  · exact inv_mem (Subgroup.subset_closure ⟨i, rfl⟩)

theorem wit_mem (t : ι → G) {H : Subgroup G} {x : G}
    (h : ∀ s ∈ Subgroup.closure (Set.range t), dsp x s ∈ H) : wit t x ∈ H :=
  list_prod_mem fun y hy => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy; exact h s (mem_witList hs)

theorem dm_wit_list (j : ℕ) {x : G} (hx : x ∈ cong P ρ U hU j)
    (l : List G) (hl : ∀ s ∈ l, s ∈ U) :
    (l.map (dsp x)).prod ∈ cong P ρ U hU j ∧ P.Dm (2 * j : ℕ)
      (ρ (l.map (dsp x)).prod - 1 - (l.map fun s => cj ρ s (ρ x - 1) - (ρ x - 1)).sum) := by
  induction l with
  | nil => exact ⟨one_mem _, by simpa using Dm.zero (P := P) (n := n) _⟩
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
    have hs := hl s List.mem_cons_self
    have h3 : dsp x s ∈ cong P ρ U hU j := by
      rw [show dsp x s = x⁻¹ * (s * x * s⁻¹) by simp [dsp, mul_assoc]]
      exact mul_mem (inv_mem hx) (stable_cong j s hs x hx)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨mul_mem h3 h1, ?_⟩
    convert ((dm_mul_sub j h3.2 h1.2).add (dm_dsp j hx hs)).add h2 using 1; abel

theorem dop_lapMat (hU : ∀ u ∈ U, P.Dm 0 (ρ u)) {t : ι → G} (ht : ∀ i, t i ∈ U) :
    P.Dop 0 (lapMat ρ t) := fun a b => by
  simp only [lapMat, Matrix.add_apply, Matrix.sum_apply]
  refine Ds.add (Ds.sum fun i _ => ?_) ((dop_ite _).mul' (dop_ite _) le_rfl)
  have h1 := hU _ (ht i)
  have h2 := hU _ (inv_mem (ht i))
  have h3 : P.Ds 0 ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) F) a b) := by
    rw [Matrix.one_apply]; exact dop_ite _
  exact ((dop_sand h1 h2 a b).sub h3).add ((dop_sand h2 h1 a b).sub h3)

/-- The operator `X ↦ lap ρ t X + trace X • 1`. -/
def lapOp (ρ : G →* Matrix (Fin n) (Fin n) F) (t : ι → G) :
    Matrix (Fin n) (Fin n) F →+ Matrix (Fin n) (Fin n) F where
  toFun X := lap ρ t X + X.trace • 1
  map_zero' := by simp [lap, lap1, cj]
  map_add' X Y := by rw [lap_add, trace_add, add_smul]; abel

theorem lapOp_eq (t : ι → G) (X : Matrix (Fin n) (Fin n) F) :
    lapOp ρ t X = unvec (lapMat ρ t *ᵥ mvec X) := by rw [lapMat_mulVec]; rfl

/-- The graded structure on the congruence filtration. -/
def matGraded (hU : ∀ u ∈ U, P.Dm 0 (ρ u)) (hdet : ∀ u ∈ U, (ρ u).det = 1) (t : ι → G)
    (ht : ∀ i, t i ∈ U) (c : ℕ) (h0 : lapDet ρ t ≠ 0) (hc : P.Ds (-c) (lapDet ρ t)⁻¹) :
    Graded G (Matrix (Fin n) (Fin n) F) where
  W := cong P ρ U hU
  L j := P.mlat n j
  ℓ x := ρ x - 1
  θ := lapOp ρ t
  Φ := wit t
  S := Subgroup.closure (Set.range t)
  c := c
  anti := cong_anti
  antiL _ _ h _ hM := Dm.mono hM (by exact_mod_cast h)
  norm j g hg := stable_cong j g hg.1
  fin j := (relIndex_cong j).1
  mem _ _ _ hx := hx.2
  mul j _ _ _ hx hy := dm_mul_sub j hx.2 hy.2
  of_mem _ _ _ _ hx h := ⟨hx.1, h⟩
  conj j i x y _ _ hx hy := by
    change P.Dm _ _
    rw [ρ_conj_sub_one]
    have hxi := (inv_mem hx).2
    have : cj ρ x (ρ y - 1) - (ρ y - 1) =
        (ρ x - 1) * (ρ y - 1) * ρ x⁻¹ + (ρ y - 1) * (ρ x⁻¹ - 1) := by
      simp only [cj]; noncomm_ring
    rw [this]
    exact ((hx.2.mul hy.2).mul' (hU _ (inv_mem hx.1)) (by push_cast; omega)).add
      (hy.2.mul' hxi (by push_cast; omega))
  θ_inj X Y e := by
    rw [lapOp_eq, lapOp_eq] at e
    have := congrArg (fun Z => (lapMat ρ t).adjugate *ᵥ mvec Z) e
    simp only [mvec_unvec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at this
    exact congrArg unvec (smul_right_injective _ h0 this)
  surj j a ha := by
    refine ⟨unvec ((lapDet ρ t)⁻¹ • ((lapMat ρ t).adjugate *ᵥ mvec a)), fun l m => ?_, ?_⟩
    · exact hc.mul' ((dop_lapMat hU ht).adjugate.app ha l m) (by push_cast; omega)
    · rw [lapOp_eq, mvec_unvec, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec,
        one_mulVec, smul_smul]
      rw [← lapDet, inv_mul_cancel₀ h0, one_smul]; rfl
  Φ_mem j x _ hx := by
    obtain ⟨h1, h2⟩ := dm_wit_list j hx (witList t) fun s hs =>
      (Subgroup.closure_le U).2 (Set.range_subset_iff.2 ht) (mem_witList hs)
    refine ⟨h1, ?_⟩
    have htr := ds_trace_of_det hx.2 (by rw [add_sub_cancel]; exact hdet x hx.1)
    rw [← lap_eq_list] at h2
    change P.Dm _ (ρ (wit t x) - 1 - (lap ρ t (ρ x - 1) + (ρ x - 1).trace • 1))
    rw [← sub_sub]
    exact h2.sub ((Dm.smul htr Dm.one).mono (by push_cast; omega))
  Φ_sub _ _ h := wit_mem t h

/-- **The graded bound for matrices.** -/
theorem cntLe_cong (hU : ∀ u ∈ U, P.Dm 0 (ρ u)) (hdet : ∀ u ∈ U, (ρ u).det = 1) (t : ι → G)
    (ht : ∀ i, t i ∈ U) (c : ℕ) (h0 : lapDet ρ t ≠ 0) (hc : P.Ds (-c) (lapDet ρ t)⁻¹)
    {H : Subgroup G} (hS : Stable (Subgroup.closure (Set.range t)) H) {N : ℕ}
    (hH : cong P ρ U hU N ≤ H) :
    CntLe (fixSet (cong P ρ U hU 1) H (Subgroup.closure (Set.range t))) H
      (P.q ^ (n * n * (2 * c))) := by
  rw [pow_mul]
  exact (matGraded hU hdet t ht c h0 hc).bound (fun j => (relIndex_cong (hU := hU) j).2) hS hH

end

end LevelTheory
