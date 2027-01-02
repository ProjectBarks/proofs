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

public import SuperApproximation.Local.Dirs

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open SuperApproximation (gen InSInt)
open Shared (QMat QVec PMat toP IntM IntV LieModel Model pexp plog DvdS moduli ball gens)
open Calculus.LieLat (Gen GenMod brSum adSum Spreads Fam)
open scoped NumberField
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Calculus.Ad.Comp
open Shared (mlEval)

/-! # The central polynomial -/

section ML
variable {R : Type*} [Ring R] {s : ℕ} (c : Equiv.Perm (Fin s) → ℤ)

/-- The word of a permutation. -/
def wd {G : Type*} [Monoid G] (σ : Equiv.Perm (Fin s)) (X : Fin s → G) : G :=
  (List.ofFn fun l => X (σ l)).prod

theorem mlEval_eq (X : Fin s → R) : mlEval c X = ∑ σ, c σ • wd σ X := rfl

/-- One slot of a word. -/
theorem exists_wd_split (σ : Equiv.Perm (Fin s)) (X : Fin s → R) (l : Fin s) :
    ∃ A B : R, (∀ y, wd σ (Function.update X l y) = A * y * B) ∧
      ∀ P : Submonoid R, (∀ k, X k ∈ P) → A ∈ P ∧ B ∈ P := by
  have key : ∀ L : List (Fin s), L.Nodup → l ∈ L → ∃ A B : R,
      (∀ y, (L.map (Function.update X l y)).prod = A * y * B) ∧
      ∀ P : Submonoid R, (∀ k, X k ∈ P) → A ∈ P ∧ B ∈ P := by
    intro L
    induction L with
    | nil => simp
    | cons k L ih =>
      intro hL hl
      rw [List.nodup_cons] at hL
      by_cases hk : k = l
      · subst hk
        refine ⟨1, (L.map X).prod, fun y => ?_, fun P hP => ⟨one_mem _, ?_⟩⟩
        · rw [List.map_cons, Function.update_self, List.prod_cons, one_mul,
            List.map_congr_left fun k hk => Function.update_of_ne (ne_of_mem_of_not_mem hk hL.1) y X]
        · exact P.list_prod_mem fun x hx => by
            obtain ⟨k', -, rfl⟩ := List.mem_map.1 hx; exact hP k'
      · obtain ⟨A, B, h1, h2⟩ := ih hL.2 ((List.mem_cons.1 hl).resolve_left (Ne.symm hk))
        refine ⟨X k * A, B, fun y => ?_, fun P hP => ⟨mul_mem (hP k) (h2 P hP).1, (h2 P hP).2⟩⟩
        rw [List.map_cons, Function.update_of_ne hk, List.prod_cons, h1]; simp only [mul_assoc]
  have e : ∀ Y : Fin s → R, wd σ Y = ((List.ofFn σ).map Y).prod := fun Y => by
    rw [wd, List.map_ofFn]; rfl
  simp only [e]
  exact key _ (List.nodup_ofFn.2 σ.injective) (List.mem_ofFn.2 ⟨σ.symm l, by simp⟩)

theorem mlEval_add (X : Fin s → R) (l : Fin s) (y z : R) :
    mlEval c (Function.update X l (y + z)) =
      mlEval c (Function.update X l y) + mlEval c (Function.update X l z) := by
  simp only [mlEval_eq, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  obtain ⟨A, B, h, -⟩ := exists_wd_split σ X l
  simp only [h, mul_add, add_mul, smul_add]

theorem mlEval_zero (X : Fin s → R) (l : Fin s) : mlEval c (Function.update X l 0) = 0 := by
  refine sum_eq_zero fun σ _ => ?_
  obtain ⟨A, B, h, -⟩ := exists_wd_split σ X l
  change c σ • wd σ _ = 0
  simp [h]

theorem mlEval_sum {ι : Type*} (X : Fin s → R) (l : Fin s) (t : Finset ι) (f : ι → R) :
    mlEval c (Function.update X l (∑ k ∈ t, f k)) = ∑ k ∈ t, mlEval c (Function.update X l (f k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mlEval_zero]
  | insert k t hk ih => rw [sum_insert hk, sum_insert hk, mlEval_add, ih]

/-- The centralizer of `z` as a monoid. -/
def cenM (z : R) : Submonoid R := Submonoid.centralizer {z}

theorem mem_cenM {z x : R} : x ∈ cenM z ↔ z * x = x * z := by
  simp [cenM, Submonoid.mem_centralizer_iff]

theorem wd_mem {P : Submonoid R} (σ : Equiv.Perm (Fin s)) {X : Fin s → R} (h : ∀ k, X k ∈ P) :
    wd σ X ∈ P := P.list_prod_mem fun x hx => by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx; exact h _

/-- Pulling out a central factor from one slot. -/
theorem mlEval_mul_cen {z : R} {X : Fin s → R} (hX : ∀ k, z * X k = X k * z) (l : Fin s) (y : R) :
    mlEval c (Function.update X l (z * y)) = z * mlEval c (Function.update X l y) := by
  simp only [mlEval_eq, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  obtain ⟨A, B, h, h'⟩ := exists_wd_split σ X l
  have hA := mem_cenM.1 (h' (cenM z) fun k => mem_cenM.2 (hX k)).1
  rw [h, h, mul_smul_comm, ← mul_assoc A, ← hA]; simp only [mul_assoc]

/-- A central idempotent passes through. -/
theorem mul_mlEval (hs : 0 < s) {z : R} (hz : z * z = z) {X : Fin s → R}
    (hX : ∀ k, z * X k = X k * z) : z * mlEval c X = mlEval c fun k => z * X k := by
  simp only [mlEval_eq, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, wd, wd]
  congr 1
  have key : ∀ L : List R, (∀ x ∈ L, z * x = x * z) → (L.map (z * ·)).prod = z * L.prod ∨ L = [] := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      intro hL
      left
      rw [List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc]
      rcases ih fun y hy => hL y (List.mem_cons_of_mem _ hy) with h | rfl
      · rw [h, ← mul_assoc, mul_assoc z, ← hL x (by simp), ← mul_assoc, hz]
      · simp
  have e : (List.ofFn fun l => z * X (σ l)) = (List.ofFn fun l => X (σ l)).map (z * ·) := by
    rw [List.map_ofFn]; rfl
  rw [e]
  refine ((key _ fun x hx => ?_).resolve_right (by simp; omega)).symm
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx; exact hX _

theorem map_mlEval {S : Type*} [Ring S] (f : R →+* S) (X : Fin s → R) :
    f (mlEval c X) = mlEval c fun k => f (X k) := by
  simp [mlEval, map_list_prod, List.map_ofFn, Function.comp_def]

theorem mlEval_smul {K : Type*} [CommRing K] [Algebra K R] (X : Fin s → R) (l : Fin s) (r : K)
    (y : R) : mlEval c (Function.update X l (r • y)) = r • mlEval c (Function.update X l y) := by
  simp only [mlEval_eq, smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  obtain ⟨A, B, h, -⟩ := exists_wd_split σ X l
  rw [h, h, mul_smul_comm, smul_mul_assoc, smul_comm]

/-- `mlEval` in one slot as a linear map. -/
def mlL {K : Type*} [CommRing K] [Algebra K R] (X : Fin s → R) (l : Fin s) : R →ₗ[K] R where
  toFun y := mlEval c (Function.update X l y)
  map_add' := mlEval_add c X l
  map_smul' r y := mlEval_smul c X l r y

/-- If a multilinear polynomial vanishes on tuples from `T`, it vanishes on their span. -/
theorem mlEval_eq_zero_of {K : Type*} [CommRing K] [Algebra K R] {T : Set R}
    (h : ∀ X : Fin s → R, (∀ k, X k ∈ T) → mlEval c X = 0) (X : Fin s → R)
    (hX : ∀ k, X k ∈ Submodule.span K T) : mlEval c X = 0 := by
  have key : ∀ S : Finset (Fin s), ∀ X : Fin s → R, (∀ k ∈ S, X k ∈ Submodule.span K T) →
      (∀ k ∉ S, X k ∈ T) → mlEval c X = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun X _ h' => h X fun k => h' k (by simp)
    | insert l S hl ih =>
      intro X h1 h2
      have : Submodule.span K T ≤ LinearMap.ker (mlL (K := K) c X l) :=
        Submodule.span_le.2 fun y hy => ih _ (fun k hk => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hl)]; exact h1 k (mem_insert_of_mem hk))
          fun k hk => by
            by_cases e : k = l
            · subst e; rwa [Function.update_self]
            · rw [Function.update_of_ne e]; exact h2 k (by simp [e, hk])
      have := this (h1 l (mem_insert_self _ _))
      simpa [mlL] using this
  exact key univ X (fun k _ => hX k) (by simp)

end ML

section ML2
variable {R : Type*} [Ring R] {s : ℕ} (c : Equiv.Perm (Fin s) → ℤ)

theorem map_wd {G H : Type*} [Monoid G] [Monoid H] {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (σ : Equiv.Perm (Fin s)) (X : Fin s → G) : f (wd σ X) = wd σ fun k => f (X k) := by
  simp [wd, map_list_prod, List.map_ofFn, Function.comp_def]

/-- Scaling all slots. -/
theorem mlEval_smul_all {K : Type*} [CommRing K] [Algebra K R] (r : K) (X : Fin s → R) :
    mlEval c (fun k => r • X k) = r ^ s • mlEval c X := by
  simp only [mlEval_eq, smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [smul_comm]
  congr 1
  have key : ∀ L : List R, (L.map (r • ·)).prod = r ^ L.length • L.prod := fun L => by
    induction L with
    | nil => simp
    | cons x L ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, smul_mul_smul_comm,
        List.length_cons, pow_succ']
  have := key (List.ofFn fun l => X (σ l))
  rwa [List.length_ofFn, List.map_ofFn] at this

/-- Transport by a multiplicative additive map. -/
theorem map_mlEval' {S : Type*} [Ring S] (hs : 0 < s) (f : R →+ S)
    (hf : ∀ x y, f (x * y) = f x * f y) (X : Fin s → R) :
    f (mlEval c X) = mlEval c fun k => f (X k) := by
  simp only [mlEval_eq, map_sum, map_zsmul, wd]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  have key : ∀ L : List R, L ≠ [] → f L.prod = (L.map f).prod := fun L => by
    induction L with
    | nil => simp
    | cons x L ih =>
      intro _
      rcases L with _ | ⟨y, L⟩
      · simp
      · rw [List.prod_cons, hf, ih (by simp)]; simp
  rw [key _ (by simp; omega), List.map_ofFn]; rfl

/-- Slot-by-slot extension of a property of the values. -/
theorem mlEval_extend {P : R → Prop} {T U : Set R}
    (hU : ∀ (X : Fin s → R) (l : Fin s), (∀ k, X k ∈ U) →
      (∀ y ∈ T, P (mlEval c (Function.update X l y))) →
      ∀ y ∈ U, P (mlEval c (Function.update X l y)))
    (hTU : T ⊆ U) (h : ∀ X : Fin s → R, (∀ k, X k ∈ T) → P (mlEval c X))
    (X : Fin s → R) (hX : ∀ k, X k ∈ U) : P (mlEval c X) := by
  have key : ∀ S : Finset (Fin s), ∀ X : Fin s → R, (∀ k, X k ∈ U) →
      (∀ k ∉ S, X k ∈ T) → P (mlEval c X) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun X _ h' => h X fun k => h' k (by simp)
    | insert l S hl ih =>
      intro X h1 h2
      have := hU X l h1 (fun y hy => ih _ (fun k => by
          by_cases e : k = l
          · subst e; rw [Function.update_self]; exact hTU hy
          · rw [Function.update_of_ne e]; exact h1 k)
          fun k hk => by
            by_cases e : k = l
            · subst e; rwa [Function.update_self]
            · rw [Function.update_of_ne e]; exact h2 k (by simp [e, hk])) _ (h1 l)
      rwa [Function.update_eq_self] at this
  exact key univ X hX (by simp)

end ML2

section FrameEmb
variable {𝔤 : LieModel} {i : Fin 𝔤.r} (F : Frame i)

/-- Rational matrices acting on the factor. -/
def embF : Matrix (Fin F.n) (Fin F.n) ℚ →ₗ[ℚ] QMat 𝔤.D where
  toFun A := ∑ a, ∑ b, A a b • F.u a b
  map_add' A B := by simp [add_smul, sum_add_distrib]
  map_smul' r A := by simp [smul_sum, mul_smul]

theorem embF_apply (A : Matrix (Fin F.n) (Fin F.n) ℚ) :
    embF F A = ∑ a, ∑ b, A a b • F.u a b := rfl

theorem embF_single (a b : Fin F.n) : embF F (single a b 1) = F.u a b := by
  rw [embF_apply, sum_eq_single a, sum_eq_single b]
  · simp
  · intro b' _ h; simp [single_apply, Ne.symm h]
  · simp
  · intro a' _ h; simp [single_apply, Ne.symm h]
  · simp

theorem embF_one : embF F 1 = idem 𝔤 i := by
  rw [embF_apply, ← F.sum_u]; simp [Matrix.one_apply]

theorem embF_mul (A B : Matrix (Fin F.n) (Fin F.n) ℚ) : embF F (A * B) = embF F A * embF F B := by
  rw [embF_apply, embF_apply, embF_apply, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have : ∀ b, (A a b • F.u a b) * ∑ a', ∑ b', B a' b' • F.u a' b' =
      ∑ b', (A a b * B b b') • F.u a b' := fun b => by
    rw [mul_sum, sum_eq_single b (fun a' _ h => by simp [mul_sum, F.u_mul_u, Ne.symm h]) (by simp)]
    simp [mul_sum, F.u_mul_u, smul_smul, mul_comm]
  rw [sum_mul]
  simp only [this, Matrix.mul_apply, sum_smul]
  rw [sum_comm]

theorem embF_mem (A : Matrix (Fin F.n) (Fin F.n) ℚ) : embF F A ∈ 𝔤.E :=
  𝔤.mem_Ealg.1 (sum_mem (t := univ) (f := fun a => ∑ b, A a b • F.u a b) fun a _ =>
    sum_mem fun b _ => Subalgebra.smul_mem _ (𝔤.mem_Ealg.2 (F.u_mem a b)) _)

theorem idem_mul_embF (A : Matrix (Fin F.n) (Fin F.n) ℚ) : idem 𝔤 i * embF F A = embF F A := by
  rw [← embF_one, ← embF_mul, one_mul]

/-- A central polynomial on a factor, in `s + 1` variables. -/
structure CPoly {𝔤 : LieModel} (i : Fin 𝔤.r) where
  s : ℕ
  c : Equiv.Perm (Fin (s + 1)) → ℤ
  cen : ∀ X : Fin (s + 1) → QMat 𝔤.D, (∀ k, X k ∈ 𝔤.E) →
    ∃ a, idem 𝔤 i * mlEval c X = 𝔤.sc i a
  /-- A fixed integral tuple. -/
  W : Fin (s + 1) → QMat 𝔤.D
  W_mem : ∀ k, W k ∈ 𝔤.E
  W_int : ∀ k, IntM (W k)
  /-- The loss. -/
  loss : ℕ
  wit : ∀ (p : ℕ) [Fact p.Prime] (κ : Comp p 𝔤), κ.i = i →
    ¬ Dp loss (κ.e * tp p (mlEval c W))

theorem nonempty_cpoly (H : Shared.CentralC) (i : Fin 𝔤.r) : Nonempty (CPoly i) := by
  generalize frame i = F
  obtain ⟨_ | s, c, hs, hc, X₀, hX₀⟩ := H F.n F.n_pos
  · omega
  have hmap : ∀ X, embF F (mlEval c X) = mlEval c fun k => embF F (X k) :=
    map_mlEval' c s.succ_pos (embF F).toAddMonoidHom (embF_mul F)
  have hidem : idem 𝔤 i * idem 𝔤 i = idem 𝔤 i := idem_mul_sc 1
  have hcen : ∀ X : Fin (s + 1) → QMat 𝔤.D, (∀ k, X k ∈ 𝔤.E) →
      ∃ a, idem 𝔤 i * mlEval c X = 𝔤.sc i a := by
    intro X hX
    rw [mul_mlEval c s.succ_pos hidem fun k => (hX k i 1).symm]
    refine (exists_congr fun _ => eq_comm).1 (?_ : _ ∈ LinearMap.range (𝔤.sc i))
    refine mlEval_extend c (P := fun y => y ∈ LinearMap.range (𝔤.sc i))
      (T := Set.range (embF F)) (U := {y | ∃ x ∈ 𝔤.E, idem 𝔤 i * x = y}) ?_ ?_ ?_ _
      fun k => ⟨X k, hX k, rfl⟩
    · rintro Y l hY hT _ ⟨x, hx, rfl⟩
      rw [F.expand hx, mlEval_sum]
      refine sum_mem fun a _ => ?_
      rw [mlEval_sum]
      refine sum_mem fun b _ => ?_
      rw [F.cf_apply, mlEval_mul_cen c (fun k => ?_)]
      · obtain ⟨r, hr⟩ := hT _ ⟨_, embF_single F a b⟩
        exact ⟨F.co a (x *ᵥ F.b b) * r, by rw [𝔤.sc_mul, hr]⟩
      · obtain ⟨x', hx', e⟩ := hY k
        rw [← e]; exact (𝔤.mul_mem_E (sc_mem_E 1) hx' i _).symm
    · rintro _ ⟨A, rfl⟩; exact ⟨_, embF_mem F A, idem_mul_embF F A⟩
    · intro Y hY
      choose Z hZ using hY
      obtain ⟨a, ha⟩ := hc Z
      obtain rfl : Y = fun k => embF F (Z k) := funext fun k => (hZ k).symm
      refine ⟨a • 1, ?_⟩
      rw [← hmap, ha, map_smul, map_smul, embF_one]
  obtain ⟨a, ha⟩ := hc X₀
  have ha0 : a ≠ 0 := fun e => hX₀ (by rw [ha, e, zero_smul])
  obtain ⟨N, hN, hN'⟩ := Shared.exists_common_den
    fun t : Fin (s + 1) × Fin 𝔤.D × Fin 𝔤.D => embF F (X₀ t.1) t.2.1 t.2.2
  let r : ℚ := (N : ℚ) ^ (s + 1) * a
  have hr : r ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hN.ne')) ha0
  have hW : mlEval c (fun k => (N : ℚ) • embF F (X₀ k)) = r • idem 𝔤 i := by
    rw [mlEval_smul_all, ← hmap, ha, map_smul, embF_one, smul_smul]
  obtain ⟨loss, hloss⟩ := (unif_rat r⁻¹).get
  refine ⟨⟨s, c, hcen, fun k => (N : ℚ) • embF F (X₀ k),
    fun k => 𝔤.mem_Ealg.1 (Subalgebra.smul_mem _ (𝔤.mem_Ealg.2 (embF_mem F _)) _),
    fun k x y => hN' (k, x, y), loss + 1, fun p _ κ hκ h => ?_⟩⟩
  subst hκ
  rw [hW, tp_smul, mul_smul_comm, κ.e_mul_idem] at h
  have := ds_smul_dp (hloss p) h
  rw [smul_smul, ← Rat.cast_mul, inv_mul_cancel₀ hr, Rat.cast_one, one_smul] at this
  exact not_dp_e (κ := κ) (this.mono (by push_cast; omega))

end FrameEmb


section Aux
variable {p D s : ℕ} [hp : Fact p.Prime]

/-- Integral matrices as a monoid. -/
def intMon (p D : ℕ) [Fact p.Prime] : Submonoid (PMat p D) where
  carrier := {x | Dp 0 x}
  one_mem' := Dp.one
  mul_mem' hx hy := Dp.mul' hx hy le_rfl

theorem dp_mlEval (c : Equiv.Perm (Fin s) → ℤ) {X : Fin s → PMat p D} (h : ∀ k, Dp 0 (X k)) :
    Dp 0 (mlEval c X) := Dp.sum fun σ _ => Dp.zsmul (wd_mem (P := intMon p D) σ h) _

theorem ball_zpow {G : Type*} [Group G] {A : Set G} {B : ℕ} {g : G} (hg : g ∈ ball A B) (z : ℤ) :
    g ^ z ∈ ball A (z.natAbs * B) := by
  have : ∀ n : ℕ, g ^ n ∈ ball A (n * B) := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact ball_one
    | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ball_mul ih hg
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using this n
  · simpa using ball_inv (this n)

end Aux

namespace CPoly
variable {𝔤 : LieModel} {f : Fin 𝔤.r} (P : CPoly f)

/-- The number of words. -/
abbrev nw : ℕ := Fintype.card (Equiv.Perm (Fin (P.s + 1)))
/-- A bound on the coefficients. -/
def mx : ℕ := ∑ σ, (P.c σ).natAbs

/-- The value on a component. -/
def val {p : ℕ} [Fact p.Prime] (κ : Comp p 𝔤) (X : Fin (P.s + 1) → PMat p 𝔤.D) : PMat p 𝔤.D :=
  κ.e * mlEval P.c X

/-- The value on a component as a linear map in one slot. -/
def valL {p : ℕ} [Fact p.Prime] (κ : Comp p 𝔤) (X : Fin (P.s + 1) → PMat p 𝔤.D)
    (l : Fin (P.s + 1)) : PMat p 𝔤.D →ₗ[ℚ_[p]] PMat p 𝔤.D :=
  LinearMap.mulLeft _ κ.e ∘ₗ mlL P.c X l

theorem valL_apply {p : ℕ} [Fact p.Prime] (κ : Comp p 𝔤) (X : Fin (P.s + 1) → PMat p 𝔤.D)
    (l : Fin (P.s + 1)) (y : PMat p 𝔤.D) : P.valL κ X l y = P.val κ (Function.update X l y) := rfl

theorem loc_val {p : ℕ} [Fact p.Prime] {κ : Comp p 𝔤} (hκ : κ.i = f)
    {X : Fin (P.s + 1) → QMat 𝔤.D} (hX : ∀ k, X k ∈ 𝔤.E) :
    κ.Loc (P.val κ fun k => tp p (X k)) := by
  subst hκ
  obtain ⟨a, ha⟩ := P.cen X hX
  rw [val, ← map_mlEval, ← κ.e_mul_idem, mul_assoc, ← map_mul, ha]
  exact κ.loc_sc a

end CPoly

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

namespace Cfg
variable {M : Model q₀ d Ω} {X : Cfg M} {f : Fin M.𝔤.r} (P : CPoly f)

theorem lg_inv' {y : gen Ω} (hy : y ∈ X.S.H) (i : X.I) : lg i y⁻¹ = -lg i y := Sys.lg_inv hy

theorem lg_zpow {y : gen Ω} (hy : y ∈ X.S.H) (z : ℤ) (i : X.I) : lg i (y ^ z) = z • lg i y := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast, lg_pow hy, natCast_zsmul, Nat.cast_smul_eq_nsmul]
  · rw [_root_.zpow_neg, zpow_natCast, lg_inv' (pow_mem hy n), lg_pow hy, neg_smul, natCast_zsmul,
      Nat.cast_smul_eq_nsmul]

/-- The exact sum of a family indexed by any finite type. -/
def sumF {N : ℕ} (W : X.S.Summer N) {ι : Type*} [Fintype ι] (y : ι → gen Ω) : gen Ω :=
  W.sum' fun j => y ((Fintype.equivFin ι).symm j)

section SumF
variable {N : ℕ} (W : X.S.Summer N) {ι : Type*} [Fintype ι] {y : ι → gen Ω}

theorem sumF_mem {H : Subgroup (gen Ω)} (hy : ∀ j, y j ∈ H) : sumF W y ∈ H :=
  W.sum'_mem fun _ => hy _

theorem sumF_ball {A : Set (gen Ω)} {B : ℕ} (hy : ∀ j, y j ∈ ball A B) :
    sumF W y ∈ ball A (W.len * B) := W.sum'_mem_ball fun _ => hy _

/-- The error of an exact sum of approximations. -/
theorem lg_sumF (hn : Fintype.card ι ≤ N) (hy : ∀ j, y j ∈ X.S.H) {i : X.I} {e : ℤ}
    (he : e ≤ mf i) (x : ι → Vc i) (hx : ∀ j, lg i (y j) - x j ∈ (cp i).lat.F e) :
    lg i (sumF W y) - W.D • ∑ j, x j ∈ (cp i).lat.F e := by
  have h1 := LieLat.F_le (W.lg_sum' (i := i) hn (y := fun j => y ((Fintype.equivFin ι).symm j))
    fun _ => hy _) he
  rw [(Fintype.equivFin ι).symm.sum_comp fun j => X.S.lg i (y j)] at h1
  refine LieLat.F_trans h1 ?_
  rw [← smul_sub, ← sum_sub_distrib]
  exact zsmul_mem (sum_mem fun j _ => hx j) _

end SumF

/-- The tuple with `g` in the free slot. -/
def slot (h : Fin (P.s + 1) → gen Ω) (g : gen Ω) : Fin (P.s + 1) → gen Ω := Function.update h 0 g

/-- The value of the contracted polynomial. -/
def xi (h : Fin (P.s + 1) → gen Ω) (i : X.I) (g : gen Ω) : Vc i :=
  P.val (cp i) fun k => gP (pr i) M (slot P h g k)

/-- The contracted polynomial as a linear map. -/
def xiL (h : Fin (P.s + 1) → gen Ω) (i : X.I) : Vc i →ₗ[ℚ_[pr i]] Vc i :=
  P.valL (cp i) (fun k => gP (pr i) M (h k)) 0

theorem xiL_apply (h : Fin (P.s + 1) → gen Ω) (i : X.I) (g : gen Ω) :
    xiL P h i (gP (pr i) M g) = xi P h i g := by
  rw [xiL, CPoly.valL_apply, xi]
  congr 1; funext k
  exact (Function.apply_update (fun _ => gP (pr i) M) h 0 g k).symm

theorem loc_xi (h : Fin (P.s + 1) → gen Ω) {i : X.I} (hi : (cp i).i = f) (g : gen Ω) :
    (cp i).Loc (xi P h i g) := P.loc_val hi fun k => M.A_mem _

theorem dp_xi (h : Fin (P.s + 1) → gen Ω) (i : X.I) (g : gen Ω) : Dp (-X.c) (xi P h i g) :=
  ((gd i).e _).mul' (dp_mlEval _ fun k => dp_gP (ndvd i) _) (by omega)

/-- Contraction of all slots but the first. -/
theorem exists_contract {A : Set (gen Ω)} {θ : ℝ} (hA : Picks (X := X) A 1 θ)
    (C : Finset X.I) (hC : ∀ i ∈ C, (cp i).i = f) :
    ∃ (h : Fin (P.s + 1) → gen Ω) (C' : Finset X.I), (∀ k, k ≠ 0 → h k ∈ A) ∧ C' ⊆ C ∧
      wt C ≤ wt C' + P.s * θ ∧ ∀ i ∈ C', ∃ x ∈ Env (pr i) M.𝔤, Dp 0 x ∧
        ¬ Dp (P.loss + dp P.s i) (xiL P h i x) := by
  have key : ∀ S : Finset (Fin (P.s + 1)), ∃ (h : Fin (P.s + 1) → gen Ω) (C' : Finset X.I),
      (∀ k ∈ S, h k ∈ A) ∧ C' ⊆ C ∧ wt C ≤ wt C' + #S * θ ∧ ∀ i ∈ C',
        ∃ w : Fin (P.s + 1) → Vc i, (∀ k, w k ∈ Env (pr i) M.𝔤 ∧ Dp 0 (w k)) ∧
          (∀ k ∈ S, w k = gP (pr i) M (h k)) ∧ ¬ Dp (P.loss + #S * dp 1 i) (P.val (cp i) w) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, C, by simp, subset_rfl, by simp, fun i hi =>
        ⟨fun k => tp _ (P.W k), fun k => ⟨tp_mem_Env (P.W_mem k), dp_tp_int (P.W_int k)⟩,
          by simp, ?_⟩⟩
      simpa [CPoly.val, ← map_mlEval] using P.wit (pr i) (cp i) (hC i hi)
    | insert l S hl ih =>
      obtain ⟨h, C', hh, hC', hw, hwit⟩ := ih
      obtain ⟨w, hwit⟩ := choose_if (Q := (· ∈ C')) hwit
      let τ : ∀ i : X.I, Test i := fun i => if hi : i ∈ C' then
        ⟨P.valL (cp i) (w i) l, 0, P.loss + #S * dp 1 i, ⟨w i l, ((hwit i hi).1 l).1,
          ((hwit i hi).1 l).2, by
            rw [CPoly.valL_apply, Function.update_eq_self]; exact (hwit i hi).2.2⟩, false⟩
        else Test.skip i
      obtain ⟨g, hg, C'', hC'', hw', hok⟩ := hA C' τ
      refine ⟨Function.update h l g, C'', fun k hk => ?_, hC''.trans hC', ?_, fun i hi => ?_⟩
      · by_cases e : k = l
        · subst e; rwa [Function.update_self]
        · rw [Function.update_of_ne e]; exact hh k ((mem_insert.1 hk).resolve_left e)
      · rw [card_insert_of_notMem hl]; push_cast; linarith
      · have hi' := hC'' hi
        obtain ⟨h1, h2, -⟩ := hwit i hi'
        have h3 := hok i hi
        simp only [τ, dite_eq_left hi'] at h3
        have h4 := Test.ok_of rfl h3
        dsimp only at h4
        rw [sub_zero, CPoly.valL_apply] at h4
        refine ⟨Function.update (w i) l (gP (pr i) M g), fun k => ?_, fun k hk => ?_, ?_⟩
        · by_cases e : k = l
          · subst e; rw [Function.update_self]; exact ⟨gP_mem_Env g, dp_gP (ndvd i) g⟩
          · rw [Function.update_of_ne e]; exact h1 k
        · by_cases e : k = l
          · subst e; simp
          · rw [Function.update_of_ne e, Function.update_of_ne e]
            exact h2 k ((mem_insert.1 hk).resolve_left e)
        · rwa [card_insert_of_notMem hl, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
  obtain ⟨h, C', hh, hC', hw, hwit⟩ := key (univ.erase 0)
  have hcard : #(univ.erase (0 : Fin (P.s + 1))) = P.s := by simp
  rw [hcard] at hw hwit
  refine ⟨h, C', fun k hk => hh k (by simp [hk]), hC', hw, fun i hi => ?_⟩
  obtain ⟨w, h1, h2, h3⟩ := hwit i hi
  refine ⟨w 0, (h1 0).1, (h1 0).2, ?_⟩
  have : Function.update (fun k => gP (pr i) M (h k)) 0 (w 0) = w := funext fun k => by
    by_cases e : k = 0
    · subst e; simp
    · rw [Function.update_of_ne e, h2 k (by simp [e])]
  rwa [xiL, CPoly.valL_apply, this, show dp P.s i = P.s * dp 1 i by rw [← dp_mul, mul_one]]

/-! ### Realization -/

/-- `𝔉_g(y)`. -/
def real {N : ℕ} (W : X.S.Summer N) (h : Fin (P.s + 1) → gen Ω) (g y : gen Ω) : gen Ω :=
  sumF W fun σ => wd σ (slot P h g) * y ^ P.c σ * (wd σ (slot P h g))⁻¹

variable {N : ℕ} (W : X.S.Summer N) (h : Fin (P.s + 1) → gen Ω)

theorem real_mem (g : gen Ω) {y : gen Ω} (hy : y ∈ X.S.H) : real P W h g y ∈ X.S.H :=
  sumF_mem W fun _ => conj_mem _ (zpow_mem hy _)

/-- The length of `𝔉_g(y)`. -/
def realLen (B : ℕ) : ℕ := W.len * (P.s + 1 + P.mx * B + (P.s + 1))

theorem real_ball {A : Set (gen Ω)} {B : ℕ} (hh : ∀ k, k ≠ 0 → h k ∈ A) {g y : gen Ω}
    (hg : g ∈ A) (hy : y ∈ ball A B) : real P W h g y ∈ ball A (realLen P W B) := by
  refine sumF_ball W fun σ => ?_
  have h1 : wd σ (slot P h g) ∈ ball A (P.s + 1) := by
    have := ball_prod (C := 1) (A := A) (fun l => slot P h g (σ l)) fun l => ball_of_mem (by
      unfold slot
      by_cases e : σ l = 0
      · rwa [e, Function.update_self]
      · rw [Function.update_of_ne e]; exact hh _ e)
    rwa [mul_one] at this
  have h2 : (P.c σ).natAbs ≤ P.mx :=
    single_le_sum (f := fun σ => (P.c σ).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ σ)
  exact ball_conj h1 (ball_le (ball_zpow hy _) (Nat.mul_le_mul_right _ h2))

theorem lg_real (hn : P.nw ≤ N) {i : X.I} (hi : (cp i).i = f) (g : gen Ω) {y : gen Ω}
    (hy : y ∈ X.S.H) {e : ℤ} (he : e ≤ mf i) {x : Vc i} (hx : x ∈ (cp i).lat.F (dp X.na i))
    (hxy : lg i y - x ∈ (cp i).lat.F e) :
    lg i (real P W h g y) - W.D • (xi P h i g * x) ∈ (cp i).lat.F e := by
  have hxV := F_Vq hx
  have e1 : xi P h i g * x = ∑ σ, P.c σ • act i (wd σ (slot P h g)) x := by
    rw [← (loc_xi P h hi g).apq hxV, xi, CPoly.val, apq_mul, apq_e (apq_mem _ _)]
    simp only [mlEval_eq, apq_sum, mul_sum, mul_smul_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [act, ← map_wd, ← Int.cast_smul_eq_zsmul ℚ_[pr i], apq_smul, Int.cast_smul_eq_zsmul,
      mul_smul_comm, proj_apq _ (gP_mem_Env _) hxV, e_fix (F_V hx)]
  rw [e1]
  refine lg_sumF W hn (fun _ => conj_mem _ (zpow_mem hy _)) he _ fun σ => ?_
  rw [lg_conj _ (zpow_mem hy _), lg_zpow hy, ← Int.cast_smul_eq_zsmul ℚ_[pr i], apq_smul',
    Int.cast_smul_eq_zsmul, ← smul_sub, act, ← apq_sub']
  exact zsmul_mem (conj_F _ i hxy) _

end Cfg

end

end Calculus.Ad
