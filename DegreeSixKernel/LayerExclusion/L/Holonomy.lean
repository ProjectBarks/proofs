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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.L.InvSet
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Lemma 25: holonomies along cycles

A `Mono Q Φ Y` is an action of `Q` on `Φ^Y` by monomial automorphisms: `x` carries the factor `i` to the factor `perm x i` through `α x i`. The kernel of `q : Q →* P` is the image of an embedding `ι : Φ^Y →* Q` acting by inner automorphisms.
-/

namespace LayerExclusion.L

open Finset MulAut

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Equal orders and matchings -/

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

theorem rho_le_one (Φ : Type*) [Group Φ] [Fintype Φ] : rho Φ ≤ 1 := by
  rw [rho, div_le_one (by have : (0 : ℝ) < Fintype.card Φ := by exact_mod_cast Fintype.card_pos
                          positivity)]
  have : equalOrderPairs Φ ≤ Fintype.card Φ ^ 2 := by
    rw [sq, ← Fintype.card_prod]; exact card_le_univ _
  exact_mod_cast this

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

/-- The second coordinate of `β` on which the coordinate `j` of the inner part of
`[ι β * x₀, c]` depends. -/
def src (x₀ c : Q) (j : Y) : Y := M.perm (cm x₀ c * c)⁻¹ j

/-- The inner part of `[ι β * x₀, c]`. -/
def twist (x₀ c : Q) (β : Y → Φ) (j : Y) : Φ :=
  β j * M.α (cm x₀ c * c) (M.src x₀ c j) (β (M.src x₀ c j))⁻¹

theorem twist_congr {x₀ c : Q} {β γ : Y → Φ} {j : Y} (h1 : β j = γ j)
    (h2 : β (M.src x₀ c j) = γ (M.src x₀ c j)) : M.twist x₀ c β j = M.twist x₀ c γ j := by
  rw [twist, twist, h1, h2]

/-- `[ι β * x₀, c] = ι (twist β) * [x₀, c]`, provided the conjugate of `ι β⁻¹` by
`[x₀, c] c` lies in the image of `ι`. -/
theorem cm_mul_eq (hinj : Function.Injective (conj : Φ →* MulAut Φ)) (x₀ c : Q) (β : Y → Φ)
    (hn : ∃ γ, M.ι γ = cm x₀ c * c * M.ι β⁻¹ * (cm x₀ c * c)⁻¹) :
    cm (M.ι β * x₀) c = M.ι (M.twist x₀ c β) * cm x₀ c := by
  obtain ⟨γ, hγ⟩ := hn
  set w := cm x₀ c * c with hw
  have hγ' : ∀ j, γ j = M.α w (M.src x₀ c j) (β (M.src x₀ c j))⁻¹ := by
    intro j
    have hs : M.perm w (M.src x₀ c j) = j := by
      change M.perm w (M.perm w⁻¹ j) = j
      rw [map_inv]; simp
    apply hinj
    have h2 : M.ι γ * w = w * M.ι β⁻¹ := by rw [hγ, inv_mul_cancel_right]
    have h3 := congrArg (fun z => M.α z (M.src x₀ c j)) h2
    simp only [M.α_mul, M.α_ι, M.perm_ι, hs, mul_conj_eq] at h3
    exact mul_right_cancel h3
  have : M.twist x₀ c β = β * γ := funext fun j => by rw [twist, Pi.mul_apply, hγ']
  rw [this, map_mul, mul_assoc, hγ, hw, map_inv]
  simp only [cm]; group

variable [Fintype Φ] [Fintype Y] [DecidableEq Y]

/-- **Lemma 25**, for a chosen family of pairs of cycles. The points `e (k, b)` lie in
pairwise distinct cycles of length `m + 1` of `[x₀, c]` and have inner holonomy, no point
`src j` for `j` on these cycles is among the `e p`, and `y₀` carries the cycle of
`e (k, false)` to that of `e (k, true)`. -/
theorem card_commSet_le_rho {q : Q →* P} (hr : M.ι.range = q.ker)
    (hinj : Function.Injective (conj : Φ →* MulAut Φ)) {K : Type*} [Fintype K] [DecidableEq K]
    (x₀ c y₀ : Q) (m : ℕ) (e : K × Bool ↪ Y)
    (hfix : ∀ p, M.perm (cm x₀ c ^ (m + 1)) (e p) = e p)
    (hdisj : ∀ p p' j, 1 ≤ j → j ≤ m → M.perm (cm x₀ c ^ j) (e p) ≠ e p')
    (hsrc : ∀ p p' j, j ≤ m → M.src x₀ c (M.perm (cm x₀ c ^ j) (e p)) ≠ e p')
    (hinn : ∀ p, ∃ d, M.α (cm x₀ c ^ (m + 1)) (e p) = conj d)
    (hmove : ∀ k, ∃ j : ℕ, M.perm y₀ (e (k, false)) = M.perm (cm x₀ c ^ j) (e (k, true))) :
    (Nat.card (commSet q c (q x₀) (q y₀)) : ℝ) ≤
      rho Φ ^ Fintype.card K * Nat.card (Y → Φ) := by
  classical
  have hker : ∀ β, q (M.ι β) = 1 := fun β => by
    rw [← MonoidHom.mem_ker, ← hr]; exact ⟨β, rfl⟩
  have hcm : ∀ β, cm (M.ι β * x₀) c = M.ι (M.twist x₀ c β) * cm x₀ c := fun β =>
    M.cm_mul_eq hinj x₀ c β (by
      change _ ∈ M.ι.range
      rw [hr, MonoidHom.mem_ker, map_mul, map_mul, hker, map_inv, mul_one, mul_inv_cancel])
  set t₀ := cm x₀ c with ht₀
  let c₀ : Y → Φ := fun i => Function.invFun (conj : Φ →* MulAut Φ) (M.α (t₀ ^ (m + 1)) i)
  have hc₀ : ∀ p, M.α (t₀ ^ (m + 1)) (e p) = conj (c₀ (e p)) := fun p =>
    (Function.invFun_eq (f := (conj : Φ →* MulAut Φ)) ((hinn p).imp fun _ h => h.symm)).symm
  let hol : (Y → Φ) → Y → Φ := fun β i => M.corr (M.twist x₀ c β) t₀ i (m + 1) * c₀ i
  have hhol : ∀ β p, M.α ((M.ι (M.twist x₀ c β) * t₀) ^ (m + 1)) (e p) =
      conj (hol β (e p)) := fun β p => by
    rw [α_pow_mul, hc₀, ← map_mul]
  let cut : (Y → Φ) → Y → Φ := fun β j => if j ∈ Set.range e then 1 else β j
  let w : (Y → Φ) → Y → Φ := fun β i => M.twist x₀ c (cut β) i *
    M.α t₀ (M.perm (t₀ ^ m) i) (M.corr (M.twist x₀ c (cut β)) t₀ i m) * c₀ i
  have hw : ∀ β γ : Y → Φ, (∀ i, i ∉ Set.range e → β i = γ i) → w β = w γ := by
    intro β γ h
    have : cut β = cut γ := by
      funext j; simp only [cut]; split_ifs with hj
      · rfl
      · exact h j hj
    simp only [w, this]
  have hcut : ∀ β j, (∀ p', j ≠ e p') → β j = cut β j := fun β j h => by
    have : j ∉ Set.range e := fun ⟨p', hp'⟩ => h p' hp'.symm
    simp only [cut, ite_eq_right this]
  have hsplit : ∀ β p, hol β (e p) = β (e p) * w β (e p) := by
    intro β p
    have hf := hfix p
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply] at hf
    have hs0 := hcut β _ fun p' => by simpa using hsrc p p' 0 (Nat.zero_le _)
    have hc1 : cut β (e p) = 1 := ite_eq_left ⟨p, rfl⟩
    simp only [hol, w, corr, hf, mul_assoc]
    rw [M.corr_congr (β := M.twist x₀ c β) (γ := M.twist x₀ c (cut β)) t₀ (e p) m
      fun j h1 h2 => M.twist_congr (hcut β _ fun p' => hdisj p p' j h1 h2)
        (hcut β _ fun p' => hsrc p p' j h2)]
    simp only [twist, hc1, one_mul, ← hs0, mul_assoc]
  have hperm : ∀ {z x : Q}, q x = q z → ∃ a, M.ι a * z = x := fun {z x} h => by
    have : x * z⁻¹ ∈ M.ι.range := by
      rw [hr, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩
  have heq : ∀ β y, q y = q y₀ → Commute (cm (M.ι β * x₀) c) y → ∀ k,
      orderOf (hol β (e (k, false))) = orderOf (hol β (e (k, true))) := by
    intro β y hy hc k
    rw [hcm] at hc
    obtain ⟨j, hj⟩ := hmove k
    obtain ⟨a, rfl⟩ := hperm hy
    have hfx : ∀ p, M.perm ((M.ι (M.twist x₀ c β) * t₀) ^ (m + 1)) (e p) = e p := fun p => by
      rw [perm_mul_pow, hfix]
    have h1 := M.α_conj_inner (hc.pow_left (m + 1)) (hfx _) (hhol β (k, false))
    have h2 := M.α_conj_inner ((Commute.refl (M.ι (M.twist x₀ c β) * t₀)).pow_pow (m + 1) j)
      (hfx _) (hhol β (k, true))
    have hy' : M.perm (M.ι a * y₀) = M.perm y₀ := by simp [M.perm_ι]
    rw [hy', hj] at h1
    rw [perm_mul_pow, h1] at h2
    rw [← orderOf_aut (M.α (M.ι a * y₀) _), hinj h2, orderOf_aut]
  rw [Nat.card_eq_fintype_card (α := Y → Φ), ← card_twisted e w hw]
  norm_cast
  rw [← Nat.card_eq_finsetCard]
  choose A hA using fun x : commSet q c (q x₀) (q y₀) => hperm x.2.1
  refine Nat.card_le_card_of_injective (fun x => ⟨A x, ?_⟩) fun x y h => Subtype.ext ?_
  · obtain ⟨y, hy, hc⟩ := x.2.2
    rw [← hA x] at hc
    simp only [mem_filter, mem_univ, true_and, ← hsplit]
    exact heq _ y hy hc
  · have : A x = A y := congrArg Subtype.val h
    rw [← hA x, ← hA y, this]

end Mono

end LayerExclusion.L
end
