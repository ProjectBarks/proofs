/-
Copyright 2026 Brandon Barker.
This file contains material derived from https://github.com/constantterm/gln,
AnabelianGeometry/CoveringTowers/Exact/Image/Razmyslov.lean, licensed under the Apache License, Version 2.0.
Modifications: the trace identity for alternating maps is restated in the
setting and notation of this development; the rest of the file is new.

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

public import SuperApproximation.Affine.Algebra

/-!
# A multilinear central polynomial for matrices

A multilinear central polynomial for matrices (Razmyslov's construction from the Capelli
polynomial). The trace identity for alternating maps follows constantterm/gln,
AnabelianGeometry/CoveringTowers/Exact/Image/Razmyslov.lean (Apache License 2.0).
-/

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false

namespace Shared.Central

open SuperApproximation Module Equiv

variable {n : ℕ}

/-! ### Words -/

section Words

variable {ι : Type}

def ev (l : List ι) (x : ι → QMat n) : QMat n := (l.map x).prod

@[simp] theorem ev_nil (x : ι → QMat n) : ev [] x = 1 := rfl
@[simp] theorem ev_cons (i : ι) (l : List ι) (x : ι → QMat n) : ev (i :: l) x = x i * ev l x := rfl
@[simp] theorem ev_append (l l' : List ι) (x : ι → QMat n) : ev (l ++ l') x = ev l x * ev l' x := by
  simp [ev]

/-- Functions given by a multilinear polynomial in the variables `ι`. -/
def ML [Fintype ι] (f : (ι → QMat n) → QMat n) : Prop :=
  ∃ c : Perm (Fin (Fintype.card ι)) → ℤ,
    ∀ x, mlEval c (fun i => x ((Fintype.equivFin ι).symm i)) = f x

variable [Fintype ι]

theorem ML.zero : ML (fun _ : ι → QMat n => (0 : QMat n)) := ⟨0, fun x => by simp [mlEval]⟩

theorem ML.add {f g : (ι → QMat n) → QMat n} (hf : ML f) (hg : ML g) : ML (fun x => f x + g x) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨c + d, fun x => by simp [← hc, ← hd, mlEval, add_smul, Finset.sum_add_distrib]⟩

theorem ML.zsmul {f : (ι → QMat n) → QMat n} (hf : ML f) (a : ℤ) : ML (fun x => a • f x) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨a • c, fun x => by simp [← hc, mlEval, mul_smul, Finset.smul_sum]⟩

theorem ML.sum {κ : Type} (s : Finset κ) {f : κ → (ι → QMat n) → QMat n} (hf : ∀ k, ML (f k)) :
    ML (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ML.zero
  | insert k s hk ih => simpa [Finset.sum_insert hk] using (hf k).add ih

theorem ML.congr {f g : (ι → QMat n) → QMat n} (hf : ML f) (h : ∀ x, f x = g x) : ML g := by
  rwa [← funext h]

theorem ML.word [DecidableEq ι] (l : List ι) (hl : l.Nodup) (hm : ∀ i, i ∈ l) :
    ML (ev (n := n) l) := by
  classical
  have hlen : Fintype.card ι = l.length :=
    (Fintype.card_congr (hl.getEquivOfForallMemList l hm)).symm.trans (Fintype.card_fin _)
  let σ : Perm (Fin (Fintype.card ι)) :=
    ((finCongr hlen).trans (hl.getEquivOfForallMemList l hm)).trans (Fintype.equivFin ι)
  refine ⟨Pi.single σ 1, fun x => ?_⟩
  rw [mlEval, Fintype.sum_eq_single σ (fun τ hτ => by simp [hτ])]
  simp only [Pi.single_eq_same, one_smul, ev]
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp [σ]

theorem ML.exists {f : (ι → QMat n) → QMat n} (hf : ML f) :
    ∃ (s : ℕ) (c : Perm (Fin s) → ℤ) (e : ι ≃ Fin s), ∀ x : Fin s → QMat n, mlEval c x = f (x ∘ e) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨_, c, Fintype.equivFin ι, fun x => ?_⟩
  rw [← hc]
  simp

end Words

/-! ### Splitting a product of blocks -/

section Split

variable {κ : Type} [DecidableEq κ]

/-- Variables: `(i, 0)` before, `(i, 1)` inside, `(i, 2)` after the `i`-th block. -/
abbrev V (κ : Type) := κ × Fin 3

def blk (σ : κ → κ) (i : κ) : List (V κ) := [(i, 0), (σ i, 1), (i, 2)]

def lft (σ : κ → κ) (k : κ) : List κ → List (V κ)
  | [] => []
  | i :: l => if i = k then [(i, 0)] else blk σ i ++ lft σ k l

def rgt (σ : κ → κ) (k : κ) : List κ → List (V κ)
  | [] => []
  | i :: l => if i = k then [(σ i, 1), (i, 2)] ++ l.flatMap (blk σ) else rgt σ k l

theorem lft_rgt (σ : κ → κ) (k : κ) (l : List κ) (hk : k ∈ l) :
    lft σ k l ++ rgt σ k l = l.flatMap (blk σ) := by
  induction l with
  | nil => simp at hk
  | cons i l ih =>
    by_cases h : i = k
    · simp [lft, rgt, h, blk]
    · have : k ∈ l := (List.mem_cons.1 hk).resolve_left (Ne.symm h)
      simp [lft, rgt, h, ih this]

theorem ev_flatMap (σ : κ → κ) (l : List κ) (x : V κ → QMat n) :
    ev (l.flatMap (blk σ)) x = (l.map fun i => x (i, 0) * x (σ i, 1) * x (i, 2)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih, blk, mul_assoc]

theorem ev_split (σ : κ → κ) (k : κ) (l : List κ) (hk : k ∈ l) (hl : l.Nodup)
    (x : V κ → QMat n) (a : QMat n) :
    ev (lft σ k l) x * a * ev (rgt σ k l) x =
      (l.map fun i => x (i, 0) * (if i = k then a * x (σ i, 1) else x (σ i, 1)) * x (i, 2)).prod := by
  induction l with
  | nil => simp at hk
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    by_cases h : i = k
    · subst h
      have : (l.map fun j => x (j, 0) * (if j = i then a * x (σ j, 1) else x (σ j, 1)) * x (j, 2)) =
          l.map fun j => x (j, 0) * x (σ j, 1) * x (j, 2) :=
        List.map_congr_left fun j hj => by rw [ite_eq_right (fun e : j = i => hl.1 (e ▸ hj))]
      simp only [lft, rgt, ↓reduceIte, List.map_cons, this, List.prod_cons, ev_append, ev_flatMap,
        ev_cons, ev_nil]
      simp [mul_assoc]
    · have : k ∈ l := (List.mem_cons.1 hk).resolve_left (Ne.symm h)
      simp only [lft, rgt, h, ↓reduceIte, List.map_cons, List.prod_cons, ev_append, ← ih this hl.2]
      simp [blk, mul_assoc]

theorem blk_nodup (σ : Perm κ) {l : List κ} (hl : l.Nodup) : (l.flatMap (blk σ)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => by simp [blk], hl.imp fun {i j} hij => ?_⟩
  simp [Function.onFun, List.Disjoint, blk, hij]

theorem mem_blk (σ : Perm κ) {l : List κ} (hl : ∀ i, i ∈ l) (v : V κ) : v ∈ l.flatMap (blk σ) := by
  obtain ⟨i, t⟩ := v
  rw [List.mem_flatMap]
  fin_cases t
  · exact ⟨i, hl i, by simp [blk]⟩
  · exact ⟨σ.symm i, hl _, by simp [blk]⟩
  · exact ⟨i, hl i, by simp [blk]⟩

/-- The Razmyslov transform of the split word. -/
def word (σ : κ → κ) (k : κ) (l : List κ) : List (Option (V κ)) :=
  (rgt σ k l).map some ++ none :: (lft σ k l).map some

theorem ev_word (σ : κ → κ) (k : κ) (l : List κ) (x : Option (V κ) → QMat n) :
    ev (word σ k l) x = ev (rgt σ k l) (x ∘ some) * (x none * ev (lft σ k l) (x ∘ some)) := by
  simp [word, ev, Function.comp_def]

theorem ML_word (σ : Perm κ) (k : κ) {l : List κ} (hl : l.Nodup) (hm : ∀ i, i ∈ l) [Fintype κ] :
    ML (ev (n := n) (word σ k l)) := by
  have hp : (word σ k l).Perm (none :: (l.flatMap (blk σ)).map some) := by
    rw [word, ← lft_rgt σ k l (hm k), List.map_append]
    exact List.perm_middle.trans (List.perm_append_comm.cons _)
  refine ML.word _ (hp.nodup_iff.2 ?_) fun v => hp.mem_iff.2 ?_
  · simp [(blk_nodup σ hl).map (Option.some_injective _)]
  · cases v with
    | none => simp
    | some v => simpa using mem_blk σ hm v

end Split

/-! ### The trace identity -/

section Trace

variable {m : ℕ}

def mono (y z : Fin m → QMat n) : ((Fin m → QMat n) →ₘₗ[ℚ] QMat n) :=
  (MultilinearMap.mkPiAlgebraFin ℚ m (QMat n)).compLinearMap fun i =>
    LinearMap.mulLeftRight ℚ (y i, z i)

def der (y z : Fin m → QMat n) (a : QMat n) : ((Fin m → QMat n) →ₘₗ[ℚ] QMat n) :=
  ∑ k : Fin m, (mono y z).compLinearMap fun i => if i = k then LinearMap.mulLeft ℚ a else LinearMap.id

def sg (σ : Perm (Fin m)) : ℤ := (Perm.sign σ : ℤ)

theorem alt_apply (f : ((Fin m → QMat n) →ₘₗ[ℚ] QMat n)) (x : Fin m → QMat n) :
    f.alternatization x = ∑ σ : Perm (Fin m), sg σ • f fun i => x (σ i) := by
  rw [MultilinearMap.alternatization_apply]
  rfl

theorem mono_apply (y z x : Fin m → QMat n) :
    mono y z x = (List.ofFn fun i => y i * x i * z i).prod := rfl

theorem der_apply (y z : Fin m → QMat n) (a : QMat n) (x : Fin m → QMat n) :
    der y z a x = ∑ k : Fin m,
      (List.ofFn fun i => y i * (if i = k then a * x i else x i) * z i).prod := by
  rw [der, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MultilinearMap.compLinearMap_apply, mono_apply]
  congr 2
  funext i
  split_ifs <;> rfl

theorem alt_der (y z : Fin m → QMat n) (a : QMat n) (x : Fin m → QMat n) :
    (der y z a).alternatization x =
      ∑ j : Fin m, (mono y z).alternatization (Function.update x j (a * x j)) := by
  simp only [alt_apply, der_apply, mono_apply, Finset.smul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 3
  funext i
  by_cases h : σ i = k
  · subst h; simp
  · have h' : i ≠ σ.symm k := fun e => h (by simp [e])
    simp [h, h']

theorem trace_smul_basis {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W]
    [Module ℚ W] (c : W [⋀^ι]→ₗ[ℚ] W) (b : Basis ι ℚ W) (f : W →ₗ[ℚ] W) :
    ∑ i, c (Function.update b i (f (b i))) = (∑ i, b.repr (f (b i)) i) • c b := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← b.sum_repr (f (b i))]
  rw [c.map_update_sum, Fintype.sum_eq_single i fun j hj => by
    rw [c.map_update_smul, c.map_update_self _ hj.symm, smul_zero]]
  simp

theorem alt_eq_smul {W : Type} [AddCommGroup W] [Module ℚ W] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ W) (c d : W [⋀^ι]→ₗ[ℚ] W) (t : ℚ) (h : d b = t • c b) (x : ι → W) :
    d x = t • c x := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  have h1 := congrArg (fun g => g x) ((φ.compAlternatingMap d).eq_smul_basis_det b)
  have h2 := congrArg (fun g => g x) ((φ.compAlternatingMap c).eq_smul_basis_det b)
  simp only [LinearMap.coe_compAlternatingMap, Function.comp_apply, smul_apply,
    smul_eq_mul] at h1 h2
  rw [map_sub, map_smul, h1, h2, h, map_smul, smul_eq_mul, smul_eq_mul]
  ring

noncomputable def bas (n : ℕ) : Basis (Fin (n * n)) ℚ (QMat n) :=
  (Matrix.stdBasis ℚ (Fin n) (Fin n)).reindex finProdFinEquiv

def pos (i : Fin (n * n)) : Fin n × Fin n := finProdFinEquiv.symm i

theorem bas_apply (i : Fin (n * n)) : bas n i = Matrix.single (pos i).1 (pos i).2 1 := by
  rw [bas, Basis.reindex_apply]
  exact Matrix.stdBasis_eq_single ℚ _ _

theorem bas_repr (x : QMat n) (i : Fin (n * n)) : (bas n).repr x i = x (pos i).1 (pos i).2 := rfl

theorem sum_diag (a : QMat n) : ∑ i, (bas n).repr (a * bas n i) i = n * a.trace := by
  simp only [bas_repr, bas_apply, pos]
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin n × Fin n => (a * Matrix.single p.1 p.2 (1 : ℚ)) p.1 p.2)]
  simp [Fintype.sum_prod_type, Matrix.trace, Finset.mul_sum]

theorem alt_der_eq (y z : Fin (n * n) → QMat n) (a : QMat n) (x : Fin (n * n) → QMat n) :
    (der y z a).alternatization x = ((n : ℚ) * a.trace) • (mono y z).alternatization x := by
  refine alt_eq_smul (bas n) _ _ _ ?_ x
  rw [alt_der, ← sum_diag]
  exact trace_smul_basis _ (bas n) (LinearMap.mulLeft ℚ a)

end Trace

/-! ### Assembly -/

def X (x : Option (V (Fin (n * n))) → QMat n) (t : Fin 3) : Fin (n * n) → QMat n :=
  fun i => x (some (i, t))

def poly (x : Option (V (Fin (n * n))) → QMat n) : QMat n :=
  ∑ σ : Perm (Fin (n * n)), sg σ • ∑ k : Fin (n * n), ev (word σ k (List.finRange _)) x

theorem ML_poly : ML (poly (n := n)) :=
  ML.sum _ fun σ => (ML.sum _ fun k =>
    ML_word σ k (List.nodup_finRange _) List.mem_finRange).zsmul _

theorem poly_eq (x : Option (V (Fin (n * n))) → QMat n) :
    poly x = ((n : ℚ) * ((mono (X x 0) (X x 2)).alternatization (X x 1) * x none).trace) • 1 := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro a
  have h : (poly x * a).trace = ((der (X x 0) (X x 2) a).alternatization (X x 1) * x none).trace := by
    simp only [poly, alt_apply, der_apply, Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum,
      Matrix.trace_smul]
    refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    have := ev_split σ k (List.finRange _) (List.mem_finRange k) (List.nodup_finRange _)
      (x ∘ some) a
    simp only [Function.comp_apply] at this
    rw [List.ofFn_eq_map]
    simp only [X]
    rw [← this, ev_word, Matrix.trace_mul_comm (ev _ _ * _), ← mul_assoc, ← mul_assoc,
      Matrix.trace_mul_cycle]
    simp [mul_assoc]
  rw [h, alt_der_eq, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, one_mul]
  simp only [smul_eq_mul]
  ring

theorem capelli_ne (i0 : Fin n) :
    ∃ y z : Fin (n * n) → QMat n,
      (mono y z).alternatization (bas n) = Matrix.single i0 i0 1 := by
  refine ⟨fun i => Matrix.single i0 (pos i).1 1, fun i => Matrix.single (pos i).2 i0 1, ?_⟩
  rw [alt_apply, Fintype.sum_eq_single 1]
  · simp only [sg, map_one, Units.val_one, one_smul, mono_apply, Perm.coe_one, id, bas_apply,
      Matrix.single_mul_mul_single, Matrix.single_apply_same, mul_one]
    rw [List.ofFn_const, List.prod_replicate]
    obtain ⟨m, hm⟩ : ∃ m, n * n = m + 1 := Nat.exists_eq_succ_of_ne_zero
      (Nat.mul_ne_zero i0.pos.ne' i0.pos.ne')
    rw [hm]
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Matrix.single_mul_single_same, mul_one]
  · intro σ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    have : pos (σ i) ≠ pos i := fun e => hi (finProdFinEquiv.symm.injective e)
    rw [mono_apply, List.prod_eq_zero, smul_zero]
    refine List.mem_ofFn.2 ⟨i, ?_⟩
    rw [bas_apply, Matrix.single_mul_mul_single, Matrix.single_apply_of_ne, mul_zero, zero_mul,
      Matrix.single_zero]
    exact fun e => this (Prod.ext e.1 e.2)

end Shared.Central

namespace Shared

open SuperApproximation Central

theorem central : CentralC := by
  intro n hn
  obtain ⟨s, c, e, hc⟩ := (ML_poly (n := n)).exists
  have hs : 1 ≤ s := (e none).pos
  refine ⟨s, c, hs, fun x => ⟨_, (hc x).trans (poly_eq _)⟩, ?_⟩
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨y, z, hyz⟩ := capelli_ne i0
  let x : Option (V (Fin (n * n))) → QMat n := fun v => match v with
    | none => Matrix.single i0 i0 1
    | some (i, t) => ![y i, bas n i, z i] t
  refine ⟨x ∘ e.symm, ?_⟩
  have : (x ∘ e.symm) ∘ e = x := by funext v; simp
  rw [hc, this, poly_eq]
  have h0 : X x 0 = y := rfl
  have h1 : X x 1 = bas n := rfl
  have h2 : X x 2 = z := rfl
  rw [h0, h1, h2, hyz]
  intro h
  have := congrFun (congrFun h i0) i0
  simp [x] at this
  omega

end Shared
