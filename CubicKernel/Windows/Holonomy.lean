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
public import CubicKernel.Windows.InvSet

@[expose] public section

/-!
# Lemma 20: holonomies along cycles

A `Mono Q Φ Y` is an action of `Q` on `Φ^Y` by monomial automorphisms: `x` carries the
factor `i` to the factor `perm x i` through `α x i`. The kernel of `q : Q →* P` is the image
of an embedding `ι : Φ^Y →* Q` acting by inner automorphisms.
-/

namespace CubicKernel.Layers

open Finset MulAut

/-! ## Equal orders and matchings

Adapted from the Lean development for quaternion division algebras cited in README.md. -/

section Order

variable (Φ : Type*) [Group Φ] [Fintype Φ]

/-- The number of ordered pairs of elements of equal order. -/
noncomputable def equalOrderPairs : ℕ :=
  (univ.filter fun p : Φ × Φ => orderOf p.1 = orderOf p.2).card

/-- `ρ`: the probability that two uniform elements of `Φ` have equal order. -/
noncomputable def rho : ℝ := equalOrderPairs Φ / (Fintype.card Φ : ℝ) ^ 2

theorem rho_pos : 0 < rho Φ := by
  unfold rho
  have : 0 < equalOrderPairs Φ := card_pos.2 ⟨(1, 1), by simp⟩
  have : (0 : ℝ) < Fintype.card Φ := by exact_mod_cast Fintype.card_pos
  positivity

theorem rho_lt_one [Nontrivial Φ] : rho Φ < 1 := by
  obtain ⟨a, ha⟩ := exists_ne (1 : Φ)
  have hlt : equalOrderPairs Φ < Fintype.card Φ ^ 2 := by
    rw [sq, ← Fintype.card_prod, ← card_univ]
    refine card_lt_card (filter_ssubset.2 ⟨(a, 1), mem_univ _, ?_⟩)
    simpa using ha
  unfold rho
  rw [div_lt_one (by positivity)]
  exact_mod_cast hlt

variable {Φ}

/-- The number of tuples with equal orders in each pair. -/
theorem card_equalOrder {K : Type*} [Fintype K] [DecidableEq K] :
    ((univ.filter fun y : K → Φ × Φ => ∀ k, orderOf (y k).1 = orderOf (y k).2).card : ℝ) =
      rho Φ ^ Fintype.card K * (Fintype.card Φ : ℝ) ^ (2 * Fintype.card K) := by
  have h : (univ.filter fun y : K → Φ × Φ => ∀ k, orderOf (y k).1 = orderOf (y k).2) =
      Fintype.piFinset fun _ => univ.filter fun p : Φ × Φ => orderOf p.1 = orderOf p.2 := by
    ext y; simp
  rw [h, Fintype.card_piFinset, prod_const, card_univ, rho, pow_mul, ← mul_pow,
    div_mul_cancel₀ _ (by positivity)]
  push_cast; rfl

end Order

section Matching

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- `M` indexes pairwise disjoint pairs `(i, σ i)` of moved points. -/
def IsMatching (σ : Equiv.Perm Y) (M : Finset Y) : Prop := ∀ i ∈ M, σ i ≠ i ∧ σ i ∉ M

/-- A permutation moving `m` points has at least `m / 3` disjoint pairs `(i, σ i)`. -/
theorem exists_matching (σ : Equiv.Perm Y) :
    ∃ M : Finset Y, IsMatching σ M ∧ (univ.filter fun i => σ i ≠ i).card ≤ 3 * M.card := by
  classical
  obtain ⟨M, hM, hmax⟩ := exists_max_image (univ.filter (IsMatching σ)) card
    ⟨∅, by simp [IsMatching]⟩
  rw [mem_filter] at hM
  have hM := hM.2
  refine ⟨M, hM, ?_⟩
  have hsub : (univ.filter fun i => σ i ≠ i) ⊆ M ∪ M.image σ ∪ M.image σ.symm := by
    intro j hj
    rw [mem_filter] at hj
    by_contra hno
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at hno
    obtain ⟨⟨hj1, hj2⟩, hj3⟩ := hno
    have hins : IsMatching σ (insert j M) := by
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · refine ⟨hj.2, ?_⟩
        rw [mem_insert, not_or]
        exact ⟨hj.2, fun h => hj3 _ h (σ.symm_apply_apply i)⟩
      · refine ⟨(hM i hi).1, ?_⟩
        rw [mem_insert, not_or]
        exact ⟨hj2 i hi, (hM i hi).2⟩
    have := hmax _ (mem_filter.2 ⟨mem_univ _, hins⟩)
    rw [card_insert_of_notMem hj1] at this
    omega
  have h1 := card_le_card hsub
  have h2 := card_union_le (M ∪ M.image σ) (M.image σ.symm)
  have h3 := card_union_le M (M.image σ)
  have h4 : (M.image σ).card ≤ M.card := card_image_le
  have h5 : (M.image σ.symm).card ≤ M.card := card_image_le
  omega

end Matching

/-! ## Counting with a triangular change of variables -/

/-- If the coordinates in the image of `e` are changed by right translations depending only
on the other coordinates, the number of tuples whose changed coordinates have equal orders
in pairs is `ρ^|K|` times the total. -/
theorem card_twisted {Φ Y K : Type*} [Group Φ] [Fintype Φ] [Fintype Y] [DecidableEq Y]
    [Fintype K] [DecidableEq K] (e : K × Bool ↪ Y) (w : (Y → Φ) → Y → Φ)
    (hw : ∀ β γ : Y → Φ, (∀ i, i ∉ Set.range e → β i = γ i) → w β = w γ) :
    ((univ.filter fun β : Y → Φ => ∀ k,
      orderOf (β (e (k, false)) * w β (e (k, false))) =
        orderOf (β (e (k, true)) * w β (e (k, true)))).card : ℝ) =
      rho Φ ^ Fintype.card K * Fintype.card (Y → Φ) := by
  classical
  -- split coordinates
  let R := {i : Y // i ∉ Set.range e}
  let sp : (Y → Φ) ≃ (K → Φ × Φ) × (R → Φ) :=
    { toFun := fun β => (fun k => (β (e (k, false)), β (e (k, true))), fun i => β i)
      invFun := fun z i => if h : i ∈ Set.range e then
          (if h.choose.2 then (z.1 h.choose.1).2 else (z.1 h.choose.1).1) else z.2 ⟨i, h⟩
      left_inv := fun β => by
        funext i
        by_cases h : i ∈ Set.range e
        · simp only [h, dite_true]
          conv_rhs => rw [← h.choose_spec]
          generalize h.choose = p
          obtain ⟨k, b⟩ := p
          cases b <;> simp
        · simp [h]
      right_inv := fun z => by
        have hc : ∀ p, (⟨p, rfl⟩ : e p ∈ Set.range e).choose = p := fun p =>
          e.injective (Exists.choose_spec (⟨p, rfl⟩ : e p ∈ Set.range e))
        ext k
        · simp [hc]
        · simp [hc]
        · simp [k.2] }
  let base : (R → Φ) → Y → Φ := fun γ => w (sp.symm (1, γ))
  have hbase : ∀ β, w β = base (sp β).2 := fun β => hw _ _ fun i hi => by
    simp only [sp, Equiv.coe_fn_symm_mk, dite_eq_right hi]; rfl
  let tw : (Y → Φ) ≃ (K → Φ × Φ) × (R → Φ) := sp.trans
    { toFun := fun z => (fun k => ((z.1 k).1 * base z.2 (e (k, false)),
        (z.1 k).2 * base z.2 (e (k, true))), z.2)
      invFun := fun z => (fun k => ((z.1 k).1 / base z.2 (e (k, false)),
        (z.1 k).2 / base z.2 (e (k, true))), z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have hcard : (univ.filter fun β : Y → Φ => ∀ k,
      orderOf (β (e (k, false)) * w β (e (k, false))) =
        orderOf (β (e (k, true)) * w β (e (k, true)))).card =
      (univ.filter fun y : K → Φ × Φ => ∀ k, orderOf (y k).1 = orderOf (y k).2).card *
        Fintype.card (R → Φ) := by
    rw [← card_univ (α := R → Φ), ← card_product]
    refine card_equiv tw fun β => ?_
    simp only [mem_filter, mem_product, mem_univ, true_and, and_true]
    rw [hbase β]
    rfl
  have hc2 : Fintype.card (Y → Φ) = (Fintype.card Φ * Fintype.card Φ) ^ Fintype.card K *
      Fintype.card (R → Φ) := by
    rw [Fintype.card_congr tw, Fintype.card_prod, Fintype.card_fun, Fintype.card_prod]
  rw [hcard, Nat.cast_mul, card_equalOrder, hc2]

  push_cast
  rw [pow_mul, sq]; ring

/-! ## Monomial actions -/

/-- An action of `Q` on `Φ^Y` by monomial automorphisms, with the inner ones coming from
`ι`. -/
structure Mono (Q Φ Y : Type*) [Group Q] [Group Φ] where
  perm : Q →* Equiv.Perm Y
  α : Q → Y → MulAut Φ
  α_mul : ∀ x y i, α (x * y) i = α x (perm y i) * α y i
  ι : (Y → Φ) →* Q
  ι_inj : Function.Injective ι
  perm_ι : ∀ β, perm (ι β) = 1
  α_ι : ∀ β i, α (ι β) i = conj (β i)

theorem mul_conj_eq {Φ : Type*} [Group Φ] (a : MulAut Φ) (b : Φ) :
    a * conj b = conj (a b) * a := by ext x; simp

theorem orderOf_aut {Φ : Type*} [Group Φ] (a : MulAut Φ) (b : Φ) : orderOf (a b) = orderOf b :=
  MulEquiv.orderOf_eq a b

namespace Mono

variable {Q P Φ Y : Type*} [Group Q] [Group P] [Group Φ] (M : Mono Q Φ Y)

theorem α_one (i : Y) : M.α 1 i = 1 := by
  have := M.α_mul 1 1 i
  rw [one_mul, map_one] at this
  exact (mul_eq_left.1 this.symm)

theorem perm_mul_pow (β : Y → Φ) (x : Q) (m : ℕ) :
    M.perm ((M.ι β * x) ^ m) = M.perm (x ^ m) := by simp [M.perm_ι]

/-- The inner correction in the component of `(ι β * x)^m` at `i`. -/
def corr (β : Y → Φ) (x : Q) (i : Y) : ℕ → Φ
  | 0 => 1
  | m + 1 => β (M.perm x (M.perm (x ^ m) i)) * M.α x (M.perm (x ^ m) i) (corr β x i m)

theorem α_pow_mul (β : Y → Φ) (x : Q) (i : Y) (m : ℕ) :
    M.α ((M.ι β * x) ^ m) i = conj (M.corr β x i m) * M.α (x ^ m) i := by
  induction m with
  | zero => simp [corr]
  | succ m ih =>
    rw [pow_succ', pow_succ', M.α_mul, M.α_mul x, perm_mul_pow, ih, M.α_mul, M.α_ι, corr,
      map_mul, mul_assoc, ← mul_assoc (M.α x _), mul_conj_eq]
    simp only [mul_assoc]

/-- `corr β x i m` depends only on the coordinates `x^j i`, `1 ≤ j ≤ m`. -/
theorem corr_congr {β γ : Y → Φ} (x : Q) (i : Y) (m : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ m → β (M.perm (x ^ j) i) = γ (M.perm (x ^ j) i)) :
    M.corr β x i m = M.corr γ x i m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have := h (m + 1) (by omega) le_rfl
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply] at this
    rw [corr, corr, this, ih fun j h1 h2 => h j h1 (by omega)]

/-- If `y` commutes with `z` and `z` fixes `i`, the components of `z` at `i` and `y i` are
conjugate. -/
theorem α_conj {y z : Q} (hc : Commute z y) {i : Y} (hi : M.perm z i = i) :
    M.α z (M.perm y i) * M.α y i = M.α y i * M.α z i := by
  rw [← M.α_mul, hc.eq, M.α_mul, hi]

theorem α_conj_inner {y z : Q} (hc : Commute z y) {i : Y} (hi : M.perm z i = i) {c : Φ}
    (h : M.α z i = conj c) : M.α z (M.perm y i) = conj (M.α y i c) := by
  have := M.α_conj hc hi
  rw [h, mul_conj_eq] at this
  exact mul_right_cancel this

variable [Fintype Φ] [Fintype Y] [DecidableEq Y]

/-- **Lemma 20**, for a chosen family of pairs of cycles. The points `e (k, b)` lie in
pairwise distinct cycles of length `m + 1` of `x₀` and have inner holonomy, and `y₀` carries
the cycle of `e (k, false)` to that of `e (k, true)`. -/
theorem card_commSet_le_rho {q : Q →* P} (hr : M.ι.range = q.ker)
    (hinj : Function.Injective (conj : Φ →* MulAut Φ)) {K : Type*} [Fintype K] [DecidableEq K]
    (x₀ y₀ : Q) (m : ℕ) (e : K × Bool ↪ Y)
    (hfix : ∀ p, M.perm (x₀ ^ (m + 1)) (e p) = e p)
    (hdisj : ∀ p p' j, 1 ≤ j → j ≤ m → M.perm (x₀ ^ j) (e p) ≠ e p')
    (hinn : ∀ p, ∃ c, M.α (x₀ ^ (m + 1)) (e p) = conj c)
    (hmove : ∀ k, ∃ j : ℕ, M.perm y₀ (e (k, false)) = M.perm (x₀ ^ j) (e (k, true))) :
    (Nat.card (commSet q (q x₀) (q y₀)) : ℝ) ≤ rho Φ ^ Fintype.card K * Nat.card (Y → Φ) := by
  classical
  let c₀ : Y → Φ := fun i => Function.invFun (conj : Φ →* MulAut Φ) (M.α (x₀ ^ (m + 1)) i)
  have hc₀ : ∀ p, M.α (x₀ ^ (m + 1)) (e p) = conj (c₀ (e p)) := fun p =>
    (Function.invFun_eq (f := (conj : Φ →* MulAut Φ)) ((hinn p).imp fun _ h => h.symm)).symm

  let hol : (Y → Φ) → Y → Φ := fun β i => M.corr β x₀ i (m + 1) * c₀ i
  have hhol : ∀ β p, M.α ((M.ι β * x₀) ^ (m + 1)) (e p) = conj (hol β (e p)) := fun β p => by
    rw [α_pow_mul, hc₀, ← map_mul]
  let w : (Y → Φ) → Y → Φ := fun β i =>
    M.α x₀ (M.perm (x₀ ^ m) i)
      (M.corr (fun j => if j ∈ Set.range e then 1 else β j) x₀ i m) * c₀ i
  have hw : ∀ β γ : Y → Φ, (∀ i, i ∉ Set.range e → β i = γ i) → w β = w γ := by
    intro β γ h
    have : (fun j => if j ∈ Set.range e then 1 else β j) =
        fun j => if j ∈ Set.range e then 1 else γ j := by
      funext j; split_ifs with hj
      · rfl
      · exact h j hj
    simp only [w, this]
  have hsplit : ∀ β p, hol β (e p) = β (e p) * w β (e p) := by
    intro β p
    have hf := hfix p
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply] at hf
    simp only [hol, w, corr, hf, mul_assoc]
    rw [M.corr_congr (β := β) x₀ (e p) m fun j h1 h2 => ?_]
    have : M.perm (x₀ ^ j) (e p) ∉ Set.range e := fun ⟨p', hp'⟩ => hdisj p p' j h1 h2 hp'.symm
    rw [ite_eq_right this]
  have hperm
 : ∀ {z x : Q}, q x = q z → ∃ a, M.ι a * z = x := fun {z x} h => by
    have : x * z⁻¹ ∈ M.ι.range := by
      rw [hr, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩
  have heq : ∀ β y, q y = q y₀ → Commute (M.ι β * x₀) y → ∀ k,
      orderOf (hol β (e (k, false))) = orderOf (hol β (e (k, true))) := by
    intro β y hy hc k
    obtain ⟨j, hj⟩ := hmove k
    obtain ⟨a, rfl⟩ := hperm hy
    have hfx : ∀ p, M.perm ((M.ι β * x₀) ^ (m + 1)) (e p) = e p := fun p => by
      rw [perm_mul_pow, hfix]
    have h1 := M.α_conj_inner (hc.pow_left (m + 1)) (hfx _) (hhol β (k, false))
    have h2 := M.α_conj_inner ((Commute.refl (M.ι β * x₀)).pow_pow (m + 1) j) (hfx _)
      (hhol β (k, true))
    have hy' : M.perm (M.ι a * y₀) = M.perm y₀ := by simp [M.perm_ι]
    rw [hy', hj] at h1
    rw [perm_mul_pow, h1] at h2
    rw [← orderOf_aut (M.α (M.ι a * y₀) _), hinj h2, orderOf_aut]
  rw [Nat.card_eq_fintype_card (α := Y → Φ), ← card_twisted e w hw]
  norm_cast
  rw [← Nat.card_eq_finsetCard]
  choose A hA using fun x : commSet q (q x₀) (q y₀) => hperm x.2.1
  refine Nat.card_le_card_of_injective (fun x => ⟨A x, ?_⟩) fun x y h => Subtype.ext ?_
  · obtain ⟨y, hy, hc⟩ := x.2.2
    rw [← hA x] at hc
    simp only [mem_filter, mem_univ, true_and, ← hsplit]
    exact heq _ y hy hc
  · have : A x = A y := congrArg Subtype.val h
    rw [← hA x, ← hA y, this]

end Mono

end CubicKernel.Layers
