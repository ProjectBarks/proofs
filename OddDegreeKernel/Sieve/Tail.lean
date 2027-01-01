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

public import OddDegreeKernel.Sieve.Emb
import all OddDegreeKernel.Sieve.Emb

/-! The number of members coming from fields of small discriminant. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Polynomial Finset Inputs Module NumberField

noncomputable section

variable {n N : ℕ} {X : ℝ}

/-- The mesh near the `i`-th root. -/
def mesh (X : ℝ) (i : Fin n) : ℝ := (if i.1 = 2 then (X ^ (n - 1))⁻¹ else X) / 2

/-- The offset of the scaled coordinates. -/
def off (n : ℕ) : ℕ := 2 * (2 ^ n + n) + 1

/-- The scaled coordinate. -/
def scl (X : ℝ) (i : Fin n) (x : ℝ) : ℝ := x / mesh X i + off n

theorem mesh_pos (hX : 0 < X) (i : Fin n) : 0 < mesh X i := by
  unfold mesh; split_ifs <;> positivity

theorem prod_mesh_lt (hn : 3 ≤ n) (hX : 0 < X) : ∏ i : Fin n, mesh X i < 1 := by
  let i₀ : Fin n := ⟨2, by omega⟩
  rw [← mul_prod_erase _ _ (mem_univ i₀), prod_congr rfl (g := fun _ => X / 2) fun j hj => by
    rw [mesh, ite_eq_right fun e => ne_of_mem_erase hj (Fin.ext e)], prod_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, mesh, ite_eq_left rfl]
  have : (X ^ (n - 1))⁻¹ / 2 * (X / 2) ^ (n - 1) = 1 / 2 * (1 / 2) ^ (n - 1) := by
    have : X ^ (n - 1) ≠ 0 := by positivity
    rw [div_pow, div_pow, one_pow]; field_simp
  rw [this]
  have : (1 / 2 : ℝ) ^ (n - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem abs_div_mesh_le {g : ℤ[X]} (A : Loc n N X g) (hn : 3 ≤ n) (hX : 0 < X) (i : Fin n) :
    |A.r i / mesh X i| ≤ 2 * (2 ^ n + n) := by
  rw [abs_div, abs_of_pos (mesh_pos hX i), div_le_iff₀ (mesh_pos hX i), mesh]
  have h1 : (0 : ℝ) ≤ 2 ^ n := by positivity
  have h2 : (0 : ℝ) ≤ n := by positivity
  split_ifs with hi
  · have := A.roots.small hX (by norm_num) A.prod hi
    have h3 : (2 : ℝ) ^ (n - 1) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
    have hp : 0 < X ^ (n - 1) := by positivity
    rw [show 2 * ((2 : ℝ) ^ n + n) * ((X ^ (n - 1))⁻¹ / 2) = (2 ^ n + n) / X ^ (n - 1) by ring,
      le_div_iff₀ hp]
    linarith
  · have := A.roots.le hX.le (by norm_num) hn i
    nlinarith

theorem scl_mem {g : ℤ[X]} (A : Loc n N X g) (hn : 3 ≤ n) (hX : 0 < X) (i : Fin n) :
    0 ≤ scl X i (A.r i) ∧ scl X i (A.r i) < (2 * off n : ℕ) := by
  have := abs_le.1 (abs_div_mesh_le A hn hX i)
  unfold scl off; push_cast; constructor <;> linarith

theorem close_of_floor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) : |x - y| < 1 := by
  have a1 := Nat.floor_le hx
  have a2 := Nat.lt_floor_add_one x
  have b1 := Nat.floor_le hy
  have b2 := Nat.lt_floor_add_one y
  rw [h] at a1 a2
  rw [abs_lt]; constructor <;> linarith

/-- `g` is an admissible polynomial with roots near the model roots. -/
def Adm (n N : ℕ) (X : ℝ) (g : ℤ[X]) : Prop :=
  g.Monic ∧ g.natDegree = n ∧ Irreducible (castP ℚ g) ∧ Nonempty (Loc n N X g)

/-- The number of members one field can carry. -/
def perField (n : ℕ) : ℕ := (n * (2 * off n)) ^ n

/-- One field carries boundedly many members. -/
theorem card_le_of_field {L : Type} [Field L] [NumberField L] (hn : 3 ≤ n) (hN : N ≠ 0)
    (hX : 0 < X) (hdeg : finrank ℚ L = n) (T : Finset ℤ[X])
    (hT : ∀ g ∈ T, Adm n N X g ∧ ∃ u : 𝓞 L, IsField L n g u) : T.card ≤ perField n := by
  classical
  let e : Fin n ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, hdeg]; simp)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have key : ∀ g ∈ T, ∃ (u : 𝓞 L) (k : Fin n → Fin n) (x : Fin n → ℝ),
      g = minpoly ℤ u ∧ Function.Injective k ∧ (∀ j, e j (1 + N * u) = x j) ∧
      ∀ j, 0 ≤ scl X (k j) (x j) ∧ scl X (k j) (x j) < (2 * off n : ℕ) := fun g hg => by
    obtain ⟨⟨hm, hd, hi, ⟨A⟩⟩, u, hL⟩ := hT g hg
    choose k hk using fun j => exists_root hm hd hi hL A hN hX (e j)
    refine ⟨u, k, fun j => A.r (k j), (minpolyZ hm hd hi hL).symm, fun j j' h => ?_, hk,
      fun j => scl_mem A hn hX _⟩
    apply e.injective
    apply emb_inj hm hd hi hL
    have := (hk j).trans ((congrArg (fun i => (A.r i : ℂ)) h).trans (hk j').symm)
    simpa [hN] using this
  choose! u k x hu hk hx hs using key
  have := card_le_card_of_injOn (s := T)
    (t := Fintype.piFinset fun _ : Fin n => (univ : Finset (Fin n)) ×ˢ range (2 * off n))
    (fun g j => (k g j, ⌊scl X (k g j) (x g j)⌋₊)) (fun g hg => Fintype.mem_piFinset.2 fun j =>
      mem_product.2 ⟨mem_univ _, mem_range.2 ((Nat.floor_lt (hs g hg j).1).2 (hs g hg j).2)⟩) ?_
  · simpa [perField] using this
  intro g hg g' hg' heq
  have hkk : k g = k g' := funext fun j => congrArg Prod.fst (congrFun heq j)
  have hcl : ∀ j, |x g j - x g' j| ≤ mesh X (k g j) := fun j => by
    have := close_of_floor (hs g hg j).1 (hs g' hg' j).1 (congrArg Prod.snd (congrFun heq j))
    rw [← hkk, scl, scl, add_sub_add_right_eq_sub, ← sub_div, abs_div,
      abs_of_pos (mesh_pos hX _), div_lt_one (mesh_pos hX _)] at this
    exact this.le
  have h0 : (1 + N * u g - (1 + N * u g') : 𝓞 L) = 0 := by
    refine eq_zero_of_prod_lt ?_
    rw [← e.prod_comp]
    have hb : Function.Bijective (k g) := Finite.injective_iff_bijective.1 (hk g hg)
    refine lt_of_le_of_lt ?_ (prod_mesh_lt hn hX)
    rw [← hb.prod_comp (mesh X)]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    have : e j (((1 + N * u g - (1 + N * u g') : 𝓞 L)) : L) = ((x g j - x g' j : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, ← hx g hg, ← hx g' hg']; simp
    rw [this, Complex.norm_real]
    exact hcl j
  have huu : u g = u g' := by
    have := sub_eq_zero.1 h0
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hN) (add_left_cancel this)
  rw [hu g hg, hu g' hg', huu]

/-- `g` cuts out the subfield `L` of `ℂ`, of discriminant at most `Y`. -/
def InF (n : ℕ) (Y : ℝ) (L : IntermediateField ℚ ℂ) (g : ℤ[X]) : Prop :=
  ∃ (_ : NumberField L) (u : 𝓞 L), IsField L n g u ∧ IsTotallyReal L ∧ (discr L : ℝ) ≤ Y

/-- `g` comes from a subfield of `ℂ` of discriminant at most `Y`. -/
def Small (n N : ℕ) (X Y : ℝ) (g : ℤ[X]) : Prop :=
  Adm n N X g ∧ ∃ L, InF n Y L g

/-- The tail bound. -/
theorem card_small_le {Y K : ℝ} (hn : 3 ≤ n) (hN : N ≠ 0) (hX : 0 < X)
    (hK : ∀ S : Finset (IntermediateField ℚ ℂ),
      (∀ L ∈ S, finrank ℚ L = n ∧ ∃ _ : NumberField L, IsTotallyReal L ∧ (discr L : ℝ) ≤ Y) →
      S.card ≤ K) (T : Finset ℤ[X]) (hT : ∀ g ∈ T, Small n N X Y g) :
    (T.card : ℝ) ≤ perField n * K := by
  classical
  have : Inhabited (IntermediateField ℚ ℂ) := ⟨⊥⟩
  choose! L hL using fun g hg => (hT g hg).2
  have h1 : T.card ≤ perField n * (T.image L).card := by
    refine card_le_mul_card_image T _ fun F hF => ?_
    obtain ⟨g₀, h₀, rfl⟩ := mem_image.1 hF
    obtain ⟨_, _, h0, -⟩ := hL g₀ h₀
    refine card_le_of_field (L := L g₀) hn hN hX h0.1 _ fun g hg => ?_
    obtain ⟨hg, e⟩ := mem_filter.1 hg
    obtain ⟨_, u, h, -⟩ := e ▸ hL g hg
    exact ⟨(hT g hg).1, u, h⟩
  have h2 := hK (T.image L) fun F hF => by
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hF
    obtain ⟨_, _, h, hr, hD⟩ := hL g hg
    exact ⟨h.1, _, hr, hD⟩
  calc (T.card : ℝ) ≤ perField n * (T.image L).card := by exact_mod_cast h1
    _ ≤ _ := by gcongr

end

end CountPart.Sv
