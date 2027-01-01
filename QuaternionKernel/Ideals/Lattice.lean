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

public import QuaternionKernel.Ideals.Basic

/-!
# Counting lattice points in cubes of coordinates
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped Finset Classical

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- The degree of `K`. -/
abbrev deg : ℕ := Module.finrank ℤ (𝓞 K)

/-- A fixed integral basis. -/
def bas : Module.Basis (Fin (deg K)) ℤ (𝓞 K) := Module.finBasis ℤ (𝓞 K)

lemma deg_pos : 0 < deg K := Module.finrank_pos

variable {K}

/-- The element with given coordinates. -/
def vec (x : Fin (deg K) → ℤ) : 𝓞 K := (bas K).equivFun.symm x

lemma vec_add (x y : Fin (deg K) → ℤ) : vec (x + y) = vec x + vec y := map_add _ _ _

lemma vec_sub (x y : Fin (deg K) → ℤ) : vec (x - y) = vec x - vec y := map_sub _ _ _

lemma vec_injective : Function.Injective (vec (K := K)) := (bas K).equivFun.symm.injective

lemma vec_smul (m : ℤ) (x : Fin (deg K) → ℤ) : vec (m • x) = m * vec x := by
  rw [vec, map_smul, zsmul_eq_mul]; rfl

/-- The point of the cube with corner `o` at offset `x`. -/
def pt (o : Fin (deg K) → ℤ) (x : Fin (deg K) → ℕ) : 𝓞 K := vec (o + fun i => (x i : ℤ))

variable (K) in
/-- The cube `[0, L)^d`. -/
def cube (L : ℕ) : Finset (Fin (deg K) → ℕ) := Fintype.piFinset fun _ => range L

lemma mem_cube {L : ℕ} {x : Fin (deg K) → ℕ} : x ∈ cube K L ↔ ∀ i, x i < L := by
  simp [cube]

lemma card_cube (L : ℕ) : #(cube K L) = L ^ deg K := by simp [cube]

lemma cube_mono {L M : ℕ} (h : L ≤ M) : cube K L ⊆ cube K M := fun _ hx =>
  mem_cube.2 fun i => (mem_cube.1 hx i).trans_le h

lemma pt_injective (o : Fin (deg K) → ℤ) : Function.Injective (pt o) := fun x y h => by
  have := add_left_cancel (vec_injective h)
  funext i; exact_mod_cast congrFun this i

/-- `p` depends only on the class modulo `I`. -/
def Per (I : Ideal (𝓞 K)) (p : 𝓞 K → Prop) : Prop := ∀ a b, a - b ∈ I → (p a ↔ p b)

lemma sub_mem_of_dvd {I : Ideal (𝓞 K)} {x y : Fin (deg K) → ℤ}
    (h : ∀ i, (absNorm I : ℤ) ∣ x i - y i) : vec x - vec y ∈ I := by
  choose z hz using h
  rw [← vec_sub, show x - y = (absNorm I : ℤ) • z from funext hz, vec_smul]
  exact I.mul_mem_right _ (by exact_mod_cast absNorm_mem I)

lemma absNorm_pos {I : Ideal (𝓞 K)} (hI : I ≠ 0) : 0 < absNorm I :=
  Nat.pos_of_ne_zero fun h => hI (absNorm_eq_zero_iff.1 h)

/-- Reduction of a point modulo the period. -/
lemma pt_mod {I : Ideal (𝓞 K)} (o : Fin (deg K) → ℤ) (x : Fin (deg K) → ℕ) :
    pt o x - pt o (fun i => x i % absNorm I) ∈ I :=
  sub_mem_of_dvd fun i => ⟨((x i / absNorm I : ℕ) : ℤ), by
    simp only [Pi.add_apply, add_sub_add_left_eq_sub]
    have := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (x i) (absNorm I))
    simp only [Nat.cast_add, Nat.cast_mul] at this; linarith⟩

/-- Every element is congruent to a point of the period cube. -/
lemma exists_pt {I : Ideal (𝓞 K)} (hI : I ≠ 0) (o : Fin (deg K) → ℤ) (a : 𝓞 K) :
    ∃ x ∈ cube K (absNorm I), pt o x - a ∈ I := by
  have hm : (0 : ℤ) < absNorm I := by exact_mod_cast absNorm_pos hI
  set y := (bas K).equivFun a
  refine ⟨fun i => ((y i - o i) % absNorm I).toNat, mem_cube.2 fun i => ?_, ?_⟩
  · have := Int.emod_lt_of_pos (y i - o i) hm
    have := Int.emod_nonneg (y i - o i) hm.ne'
    omega
  · rw [show a = vec y from ((bas K).equivFun.symm_apply_apply a).symm]
    refine sub_mem_of_dvd fun i => ⟨-((y i - o i) / absNorm I), ?_⟩
    simp only [Pi.add_apply, Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')]
    have := Int.emod_add_mul_ediv (y i - o i) (absNorm I)
    linarith

/-- Exact count in a cube whose side is a multiple of the period. -/
lemma card_cube_mul {I : Ideal (𝓞 K)} (hI : I ≠ 0) {p : 𝓞 K → Prop} (hp : Per I p)
    (o : Fin (deg K) → ℤ) (T : ℕ) :
    #{x ∈ cube K (absNorm I * T) | p (pt o x)} = T ^ deg K * #{x ∈ cube K (absNorm I) | p (pt o x)} := by
  set m := absNorm I with hmdef
  have hm : 0 < m := absNorm_pos hI
  rw [← card_cube (K := K), ← card_product]
  refine card_nbij' (fun x => (fun i => x i / m, fun i => x i % m))
    (fun z i => m * z.1 i + z.2 i) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_cube, coe_product, Set.mem_prod, mem_coe] at hx ⊢
    exact ⟨fun i => Nat.div_lt_of_lt_mul (hx.1 i), fun i => Nat.mod_lt _ hm,
      (hp _ _ (pt_mod o x)).1 hx.2⟩
  · rintro ⟨u, v⟩ hz
    simp only [coe_filter, Set.mem_ofPred_eq, mem_cube, coe_product, Set.mem_prod, mem_coe] at hz ⊢
    refine ⟨fun i => ?_, (hp _ _ (sub_mem_of_dvd fun i => ⟨u i, ?_⟩)).2 hz.2.2⟩
    · have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (hz.1 i))
      have := hz.2.1 i
      rw [Nat.mul_succ] at *; omega
    · simp only [Pi.add_apply, hmdef]; push_cast; ring
  · intro x _; funext i; exact Nat.div_add_mod _ _
  · rintro ⟨u, v⟩ hz
    simp only [coe_filter, Set.mem_ofPred_eq, mem_cube, coe_product, Set.mem_prod, mem_coe] at hz
    ext i
    · simp [Nat.mul_add_div hm, Nat.div_eq_of_lt (hz.2.1 i)]
    · simp [Nat.mod_eq_of_lt (hz.2.1 i)]

/-- All residue classes modulo `I` have the same number of points in the period cube. -/
lemma card_coset_eq {I : Ideal (𝓞 K)} (hI : I ≠ 0) (o : Fin (deg K) → ℤ) (a : 𝓞 K) :
    #{x ∈ cube K (absNorm I) | pt o x - a ∈ I} =
      #{x ∈ cube K (absNorm I) | pt o x - pt o 0 ∈ I} := by
  obtain ⟨t, ht, hta⟩ := exists_pt hI o a
  set m := absNorm I with hmdef
  have hm : 0 < m := absNorm_pos hI
  rw [mem_cube] at ht
  -- translation by `t` modulo `m`
  have key : ∀ x : Fin (deg K) → ℕ, (pt o (fun i => (x i + t i) % m) - a ∈ I) ↔
      pt o x - pt o 0 ∈ I := fun x => by
    have h1 := pt_mod (I := I) o fun i => x i + t i
    have h2 : pt o (fun i => x i + t i) = pt o x + pt o t - pt o 0 := by
      simp only [pt, ← vec_add, ← vec_sub]; congr 1; funext i; simp; ring
    rw [h2] at h1
    rw [show pt o x - pt o 0 = (pt o (fun i => (x i + t i) % m) - a) +
      ((pt o x + pt o t - pt o 0 - pt o (fun i => (x i + t i) % absNorm I)) - (pt o t - a)) by
        simp only [hmdef]; ring, I.add_mem_iff_left (I.sub_mem h1 hta)]
  have inv1 : ∀ x ∈ cube K m, (fun i => ((x i + t i) % m + (m - t i)) % m) = x := fun x hx => by
    funext i
    have := mem_cube.1 hx i; have := ht i
    rw [Nat.mod_add_mod, show x i + t i + (m - t i) = x i + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (mem_cube.1 hx i)]
  have inv2 : ∀ x ∈ cube K m, (fun i => ((x i + (m - t i)) % m + t i) % m) = x := fun x hx => by
    funext i
    have := ht i
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (ht i).le, Nat.add_mod_right,
      Nat.mod_eq_of_lt (mem_cube.1 hx i)]
  refine (card_nbij' (fun x i => (x i + t i) % m) (fun x i => (x i + (m - t i)) % m)
    ?_ ?_ ?_ ?_).symm
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    exact ⟨mem_cube.2 fun i => Nat.mod_lt _ hm, (key x).2 hx.2⟩
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    refine ⟨mem_cube.2 fun i => Nat.mod_lt _ hm, (key _).1 ?_⟩
    rw [inv2 x hx.1]; exact hx.2
  · exact fun x hx => inv1 x (mem_filter.1 (mem_coe.1 hx)).1
  · exact fun x hx => inv2 x (mem_filter.1 (mem_coe.1 hx)).1

/-- Each residue class modulo `I` has `m^d / m` points in the period cube. -/
lemma card_coset {I : Ideal (𝓞 K)} (hI : I ≠ 0) (o : Fin (deg K) → ℤ) (a : 𝓞 K) :
    #{x ∈ cube K (absNorm I) | pt o x - a ∈ I} * absNorm I = absNorm I ^ deg K := by
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  have := Fintype.ofFinite (𝓞 K ⧸ I)
  have h := card_eq_sum_card_fiberwise (s := cube K (absNorm I)) (t := univ)
    (f := fun x => Ideal.Quotient.mk I (pt o x)) fun _ _ => mem_coe.2 (mem_univ _)
  rw [card_cube] at h
  rw [h, sum_const_nat (m := #{x ∈ cube K (absNorm I) | pt o x - a ∈ I}), mul_comm, card_univ,
    absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  intro c _
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [card_coset_eq hI o a, ← card_coset_eq hI o b]
  congr 1; ext x; simp only [mem_filter, Ideal.Quotient.eq]

/-- `a` lies in one of the classes modulo `I` of the elements of `R`. -/
def InCos (I : Ideal (𝓞 K)) (R : Finset (𝓞 K)) (a : 𝓞 K) : Prop := ∃ r ∈ R, a - r ∈ I

/-- The elements of `R` are pairwise incongruent modulo `I`. -/
def Sep (I : Ideal (𝓞 K)) (R : Finset (𝓞 K)) : Prop := ∀ r ∈ R, ∀ r' ∈ R, r - r' ∈ I → r = r'

lemma per_inCos (I : Ideal (𝓞 K)) (R : Finset (𝓞 K)) : Per I (InCos I R) := fun a b h =>
  exists_congr fun r => and_congr_right fun _ => by
    rw [show a - r = a - b + (b - r) by ring, I.add_mem_iff_right h]

lemma card_inCos {I : Ideal (𝓞 K)} (hI : I ≠ 0) {R : Finset (𝓞 K)} (hR : Sep I R)
    (o : Fin (deg K) → ℤ) :
    #{x ∈ cube K (absNorm I) | InCos I R (pt o x)} * absNorm I = #R * absNorm I ^ deg K := by
  have : {x ∈ cube K (absNorm I) | InCos I R (pt o x)} =
      R.biUnion fun r => {x ∈ cube K (absNorm I) | pt o x - r ∈ I} := by
    ext x
    simp only [mem_biUnion]
    rw [mem_filter]
    simp only [mem_filter, InCos]
    exact ⟨fun ⟨h, r, hr, h'⟩ => ⟨r, hr, h, h'⟩, fun ⟨r, hr, h, h'⟩ => ⟨h, r, hr, h'⟩⟩
  rw [this, card_biUnion, sum_mul, sum_congr rfl fun r _ => card_coset hI o r, sum_const,
    smul_eq_mul]
  intro r hr r' hr' hne
  refine disjoint_filter.2 fun x _ h1 h2 => hne (hR r hr r' hr' ?_)
  have := I.sub_mem h2 h1
  rwa [sub_sub_sub_cancel_left] at this

/-- Numerical core of the sandwich argument. -/
lemma sandwich {m d L T : ℕ} (hm : 0 < m) (hd : 1 ≤ d) (hL : 1 ≤ L) (hlo : m * T ≤ L)
    (hhi : L ≤ m * (T + 1)) {ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (c1 : ((T : ℝ) ^ d) * (ρ * (m : ℝ) ^ d) ≤ c)
    (c2 : c ≤ ((T : ℝ) + 1) ^ d * (ρ * (m : ℝ) ^ d)) :
    |c - ρ * (L : ℝ) ^ d| ≤ d * (2 * m) ^ d * (L : ℝ) ^ (d - 1) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have haL : (m : ℝ) * T ≤ L := by exact_mod_cast hlo
  have hLb : (L : ℝ) ≤ m * (T + 1) := by exact_mod_cast hhi
  have e1 : (T : ℝ) ^ d * (ρ * (m : ℝ) ^ d) = ρ * ((m : ℝ) * T) ^ d := by rw [mul_pow]; ring
  have e2 : ((T : ℝ) + 1) ^ d * (ρ * (m : ℝ) ^ d) = ρ * ((m : ℝ) * (T + 1)) ^ d := by
    rw [mul_pow]; ring
  rw [e1] at c1; rw [e2] at c2
  have ha : (0 : ℝ) ≤ m * T := by positivity
  have hba : (m : ℝ) * (T + 1) - m * T = m := by ring
  generalize (m : ℝ) * T = a at *
  generalize (m : ℝ) * (T + 1) = b at *
  have p1 : a ^ d ≤ (L : ℝ) ^ d := by gcongr
  have p2 : (L : ℝ) ^ d ≤ b ^ d := by gcongr
  have hdiff : b ^ d - a ^ d ≤ d * (2 * m) ^ d * (L : ℝ) ^ (d - 1) := by
    have := abs_pow_sub_pow_le b a d
    have hb : 0 ≤ b := by linarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hb, abs_of_nonneg ha,
      max_eq_left (by linarith), hba, abs_of_nonneg (by linarith)] at this
    refine this.trans ?_
    have hb2 : b ≤ 2 * m * L := by nlinarith
    have h3 : (m : ℝ) * (2 * m) ^ (d - 1) ≤ (2 * m) ^ d := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ']
      gcongr; linarith
    calc (m : ℝ) * d * b ^ (d - 1) ≤ m * d * (2 * m * L) ^ (d - 1) := by gcongr
      _ = d * (m * (2 * m) ^ (d - 1)) * (L : ℝ) ^ (d - 1) := by rw [mul_pow (2 * (m : ℝ))]; ring
      _ ≤ _ := by gcongr
  have q1 := mul_le_mul_of_nonneg_left p1 hρ0
  have q2 := mul_le_mul_of_nonneg_left p2 hρ0
  have q3 : ρ * (b ^ d - a ^ d) ≤ b ^ d - a ^ d := mul_le_of_le_one_left (by linarith) hρ1
  rw [mul_sub] at q3
  rw [abs_le]; constructor <;> linarith

/-- Counting a periodic set in a cube of any side. -/
lemma card_cube_approx {I : Ideal (𝓞 K)} (hI : I ≠ 0) {p : 𝓞 K → Prop} (hp : Per I p)
    (o : Fin (deg K) → ℤ) {ρ : ℝ}
    (hρ : (#{x ∈ cube K (absNorm I) | p (pt o x)} : ℝ) = ρ * (absNorm I : ℝ) ^ deg K)
    (L : ℕ) (hL : 1 ≤ L) :
    |(#{x ∈ cube K L | p (pt o x)} : ℝ) - ρ * (L : ℝ) ^ deg K| ≤
      deg K * (2 * absNorm I) ^ deg K * (L : ℝ) ^ (deg K - 1) := by
  have hm : 0 < absNorm I := absNorm_pos hI
  have hpos : (0 : ℝ) < (absNorm I : ℝ) ^ deg K := by positivity
  have hρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_left (hρ ▸ Nat.cast_nonneg _) hpos
  have hρ1 : ρ ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← hρ, one_mul]; exact_mod_cast (card_filter_le _ _).trans (card_cube _).le
  refine sandwich (T := L / absNorm I) hm (deg_pos K) hL (Nat.mul_div_le L _)
    (Nat.lt_mul_div_succ L hm).le hρ0 hρ1 ?_ ?_
  · rw [← hρ]; exact_mod_cast (card_cube_mul hI hp o _).symm.le.trans
      (card_le_card (filter_subset_filter _ (cube_mono (Nat.mul_div_le L _))))
  · rw [← hρ]; exact_mod_cast (card_le_card (filter_subset_filter _
      (cube_mono (Nat.lt_mul_div_succ L hm).le))).trans (card_cube_mul hI hp o _).le

end

end QuaternionKernel.Ideals
