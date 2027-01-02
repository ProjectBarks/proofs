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

public import SuperApproximation.Expansion.Tower
public import SuperApproximation.Expansion.Expectation

/-!
# Tools for families of kernels

Counting cosets, monotonicity of `Heavy` and `ball`, the mass of `A² ∩ K`, and divisors
built prime by prime.
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset
open Expansion (wex pr bit wprod walkSupp)
open scoped commutatorElement

noncomputable section

section Ball

variable {Γ : Type*} [Group Γ] {A B : Set Γ} {C D : ℕ} {g h : Γ}

theorem one_mem_ball : (1 : Γ) ∈ ball A C := Calculus.one_mem_wordBall

theorem mem_ball (hg : g ∈ A) (hC : 1 ≤ C) : g ∈ ball A C := Calculus.mem_wordBall_of_mem hg hC

theorem ball_mono (hAB : A ⊆ B) (hCD : C ≤ D) : ball A C ⊆ ball B D :=
  Calculus.wordBall_mono hAB hCD

theorem ball_le (hCD : C ≤ D) : ball A C ⊆ ball A D := Calculus.wordBall_mono subset_rfl hCD

theorem mul_mem_ball (hg : g ∈ ball A C) (hh : h ∈ ball A D) : g * h ∈ ball A (C + D) :=
  Calculus.mul_mem_wordBall hg hh

theorem inv_mem_ball (hg : g ∈ ball A C) : g⁻¹ ∈ ball A C := Calculus.inv_mem_wordBall hg

theorem ball_ball : ball (ball A C) D ⊆ ball A (D * C) := Calculus.wordBall_wordBall_subset

theorem prod_mem_ball (l : List Γ) (h : ∀ a ∈ l, a ∈ ball A C) :
    l.prod ∈ ball A (l.length * C) := Calculus.list_prod_mem_wordBall l h

theorem comm_mem_ball (hg : g ∈ ball A C) (hh : h ∈ ball A C) : ⁅g, h⁆ ∈ ball A (4 * C) := by
  have := mul_mem_ball (mul_mem_ball (mul_mem_ball hg hh) (inv_mem_ball hg)) (inv_mem_ball hh)
  rw [show 4 * C = C + C + C + C by ring]
  exact this

theorem walk_nonneg (Ω : Finset Γ) (n : ℕ) (P : Γ → Prop) : 0 ≤ walk Ω n P := by
  unfold walk; positivity

theorem walk_mono {Ω : Finset Γ} {n : ℕ} {P Q : Γ → Prop} (h : ∀ g, P g → Q g) :
    walk Ω n P ≤ walk Ω n Q := by
  rw [Expansion.walk_eq_pr, Expansion.walk_eq_pr]
  exact Expansion.pr_mono fun g _ => h g

end Ball

theorem rpow_exp {q : ℕ} (hq : 0 < q) (e : ℝ) : (q : ℝ) ^ e = Real.exp (e * Real.log q) :=
  Expansion.rpow_eq_exp hq e

section Count

variable {Γ : Type} [Group Γ] {K K' K'' : Subgroup Γ} {A B : Set Γ}

theorem Heavy.mono {Ω : Finset Γ} {q C C' : ℕ} {ε ε' : ℝ} {A : Finset Γ} (hq : 0 < q)
    (h : Heavy Ω q ε C A) (hε : ε ≤ ε') (hC : C' ≤ C) : Heavy Ω q ε' C' A := by
  obtain ⟨hs, n, hn, hm⟩ := h
  refine ⟨hs, n, le_trans ?_ hn, le_trans ?_ hm⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (Real.log_natCast_nonneg q)
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)

theorem mk_eq_mk {g h : Γ} :
    (QuotientGroup.mk g : Γ ⧸ K) = QuotientGroup.mk h ↔ g⁻¹ * h ∈ K := QuotientGroup.eq

theorem kcard_nonneg : 0 ≤ kcard K A := Nat.cast_nonneg _

theorem kcard_mono [K.FiniteIndex] (h : A ⊆ B) : kcard K A ≤ kcard K B :=
  Nat.cast_le.2 (Set.ncard_le_ncard (Set.image_mono h))

theorem kcard_univ : kcard K (Set.univ : Set Γ) = K.index := by
  unfold kcard
  rw [Set.image_univ_of_surjective QuotientGroup.mk_surjective, Set.ncard_univ]; rfl

theorem kcard_le_index [K.FiniteIndex] : kcard K A ≤ K.index :=
  kcard_univ (K := K) ▸ kcard_mono (Set.subset_univ A)

theorem one_le_kcard [K.FiniteIndex] (h : A.Nonempty) : 1 ≤ kcard K A := by
  unfold kcard
  exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 (h.image _)

/-- A representative in `A` of a coset met by `A`. -/
def krep (K : Subgroup Γ) (A : Set Γ) (x : Γ ⧸ K) : Γ :=
  Classical.epsilon fun a => a ∈ A ∧ (QuotientGroup.mk a : Γ ⧸ K) = x

theorem krep_spec {x : Γ ⧸ K} (hx : x ∈ (QuotientGroup.mk : Γ → Γ ⧸ K) '' A) :
    krep K A x ∈ A ∧ (QuotientGroup.mk (krep K A x) : Γ ⧸ K) = x :=
  Classical.epsilon_spec (p := fun a => a ∈ A ∧ (QuotientGroup.mk a : Γ ⧸ K) = x) hx

/-- A comparison of counts induced by a map. -/
theorem kcard_le_of_map [K'.FiniteIndex] (f : Γ → Γ) (hf : ∀ a ∈ A, f a ∈ B)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, (f a)⁻¹ * f b ∈ K' → a⁻¹ * b ∈ K) : kcard K A ≤ kcard K' B := by
  unfold kcard
  refine Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn
    (fun x => QuotientGroup.mk (f (krep K A x))) ?_ ?_)
  · exact fun x hx => ⟨_, hf _ (krep_spec hx).1, rfl⟩
  · intro x hx y hy hxy
    rw [← (krep_spec hx).2, ← (krep_spec hy).2]
    exact mk_eq_mk.2 (hinj _ (krep_spec hx).1 _ (krep_spec hy).1 (mk_eq_mk.1 hxy))

theorem kcard_le_kcard_of_le [K.FiniteIndex] (h : K ≤ K') : kcard K' A ≤ kcard K A :=
  kcard_le_of_map id (fun _ => id) fun _ _ _ _ => @h _

/-- The number of cosets of `K` met by `A` is at most the product of those for `K'` and
`K''` when `K' ⊓ K'' ≤ K`. -/
theorem kcard_le_mul [K'.FiniteIndex] [K''.FiniteIndex] (h : K' ⊓ K'' ≤ K) :
    kcard K A ≤ kcard K' A * kcard K'' A := by
  unfold kcard
  rw [← Nat.cast_mul, ← Set.ncard_prod]
  refine Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn
    (fun x => ((QuotientGroup.mk (krep K A x) : Γ ⧸ K'),
      (QuotientGroup.mk (krep K A x) : Γ ⧸ K''))) ?_ ?_ ((Set.toFinite _).prod (Set.toFinite _)))
  · exact fun x hx => ⟨⟨_, (krep_spec hx).1, rfl⟩, ⟨_, (krep_spec hx).1, rfl⟩⟩
  · intro x hx y hy hxy
    rw [← (krep_spec hx).2, ← (krep_spec hy).2]
    exact mk_eq_mk.2 (h ⟨mk_eq_mk.1 (congrArg Prod.fst hxy), mk_eq_mk.1 (congrArg Prod.snd hxy)⟩)

theorem index_le_mul [K'.FiniteIndex] [K''.FiniteIndex] (h : K' ⊓ K'' ≤ K) :
    (K.index : ℝ) ≤ K'.index * K''.index := by
  simpa only [kcard_univ] using kcard_le_mul (A := Set.univ) h

theorem index_anti [K.FiniteIndex] (h : K ≤ K') : (K'.index : ℝ) ≤ K.index := by
  simpa only [kcard_univ] using kcard_le_kcard_of_le (A := Set.univ) h

/-- If `Y ⊆ K''` covers the cosets of `K'` and `K ≤ K' ⊓ K''`, the products `b * y` meet at
least `[Γ : K']` times as many cosets of `K` as `B` meets of `K''`. -/
theorem mul_le_kcard [K.FiniteIndex] {Y Z : Set Γ} (h1 : K ≤ K') (h2 : K ≤ K'')
    (hY : KCovers K' Y) (hY' : Y ⊆ K'') (hZ : ∀ b ∈ B, ∀ y ∈ Y, b * y ∈ Z) :
    K'.index * kcard K'' B ≤ kcard K Z := by
  rw [← kcard_univ (K := K')]; unfold kcard
  rw [← Nat.cast_mul, ← Set.ncard_prod]
  let y : Γ ⧸ K' → Γ := fun x => Classical.choose (hY x.out)
  have hy : ∀ x, y x ∈ Y := fun x => (Classical.choose_spec (hY x.out)).1
  have hyx : ∀ x, (QuotientGroup.mk (y x) : Γ ⧸ K') = x := fun x =>
    (mk_eq_mk.2 (Classical.choose_spec (hY x.out)).2).trans (QuotientGroup.out_eq' x)
  refine Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn
    (fun x => QuotientGroup.mk (krep K'' B x.2 * y x.1)) ?_ ?_)
  · rintro ⟨u, v⟩ ⟨-, hv⟩
    exact ⟨_, hZ _ (krep_spec hv).1 _ (hy u), rfl⟩
  · rintro ⟨u, v⟩ ⟨-, hv⟩ ⟨u', v'⟩ ⟨-, hv'⟩ he
    have he := mk_eq_mk.1 he
    dsimp only at he hv hv'
    have hvv : v = v' := by
      rw [← (krep_spec hv).2, ← (krep_spec hv').2, mk_eq_mk]
      have := K''.mul_mem (K''.mul_mem (hY' (hy u)) (h2 he)) (K''.inv_mem (hY' (hy u')))
      convert this using 1; group
    subst hvv
    have huu : u = u' := by
      rw [← hyx u, ← hyx u', mk_eq_mk]
      have := h1 he
      convert this using 1; group
    rw [huu]

/-! ### Mass of `A² ∩ K` -/

open Classical in
/-- The set `A² ∩ K`. -/
def sqIn (A : Finset Γ) (K : Subgroup Γ) : Finset Γ :=
  ((A ×ˢ A).image fun x => x.1 * x.2).filter (· ∈ K)

theorem mem_sqIn {A : Finset Γ} {g : Γ} :
    g ∈ sqIn A K ↔ (∃ a ∈ A, ∃ b ∈ A, a * b = g) ∧ g ∈ K := by
  classical
  simp [sqIn, and_assoc]

theorem sqIn_symm {A : Finset Γ} (hA : ∀ a ∈ A, a⁻¹ ∈ A) : ∀ a ∈ sqIn A K, a⁻¹ ∈ sqIn A K := by
  intro g hg
  obtain ⟨⟨a, ha, b, hb, rfl⟩, hK⟩ := mem_sqIn.1 hg
  exact mem_sqIn.2 ⟨⟨b⁻¹, hA b hb, a⁻¹, hA a ha, (mul_inv_rev a b).symm⟩, K.inv_mem hK⟩

theorem sqIn_subset {A : Finset Γ} : (sqIn A K : Set Γ) ⊆ ball (A : Set Γ) 2 := by
  intro g hg
  obtain ⟨⟨a, ha, b, hb, rfl⟩, -⟩ := mem_sqIn.1 hg
  exact mul_mem_ball (mem_ball ha le_rfl) (mem_ball hb le_rfl)

theorem sqIn_le {A : Finset Γ} : (sqIn A K : Set Γ) ⊆ K := fun _ hg => (mem_sqIn.1 hg).2

/-- Cauchy–Schwarz over cosets: `μ_n(A)² ≤ [Γ : K] μ_{2n}(A² ∩ K)`. -/
theorem sq_walk_le [K.FiniteIndex] {Ω : Finset Γ} (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) {A : Finset Γ}
    (hA : ∀ a ∈ A, a⁻¹ ∈ A) (n : ℕ) :
    walk Ω n (· ∈ A) ^ 2 ≤ K.index * walk Ω (n + n) (· ∈ sqIn A K) := by
  classical
  rw [Expansion.walk_eq_pr, Expansion.walk_eq_pr, Expansion.pr_add]
  let _ : Fintype (Γ ⧸ K) := Fintype.ofFinite _
  let m : Γ ⧸ K → ℝ := fun c => pr Ω n fun g => g ∈ A ∧ (QuotientGroup.mk g : Γ ⧸ K) = c
  have hsum : ∑ c, m c = pr Ω n (· ∈ A) := by
    simp only [m, pr, ← Expansion.wex_sum]
    refine Expansion.wex_congr fun g _ => ?_
    rw [Finset.sum_eq_single (QuotientGroup.mk g : Γ ⧸ K)]
    · simp
    · intro c _ hc; exact Expansion.bit_neg fun h => hc h.2.symm
    · simp
  have hcs : (∑ c, m c) ^ 2 ≤ (Fintype.card (Γ ⧸ K) : ℝ) * ∑ c, m c ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Γ ⧸ K))) (f := m)
  have hcard : Fintype.card (Γ ⧸ K) = K.index := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have hsq : ∑ c, m c ^ 2 = wex Ω n fun x => pr Ω n fun y => x ∈ A ∧ y ∈ A ∧ x⁻¹ * y ∈ K := by
    have : ∀ c, m c ^ 2 = wex Ω n fun x =>
        bit (x ∈ A ∧ (QuotientGroup.mk x : Γ ⧸ K) = c) * m c := fun c => by
      rw [Expansion.wex_mul_right, sq]; rfl
    simp only [this, ← Expansion.wex_sum]
    refine Expansion.wex_congr fun x _ => ?_
    rw [Finset.sum_eq_single (QuotientGroup.mk x : Γ ⧸ K)]
    · simp only [m, pr, ← Expansion.wex_mul_left, Expansion.bit_mul]
      refine Expansion.wex_congr fun y _ => Expansion.bit_congr ?_
      rw [eq_comm (a := (QuotientGroup.mk y : Γ ⧸ K)), mk_eq_mk]; tauto
    · intro c _ hc; rw [Expansion.bit_neg fun h => hc h.2.symm, zero_mul]
    · simp
  rw [← hsum, ← hcard]
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [hsq, ← Expansion.wex_inv hs]
  refine Expansion.wex_mono fun x _ => Expansion.pr_mono fun y _ h => ?_
  simp only [inv_inv] at h
  exact mem_sqIn.2 ⟨⟨x, by simpa using hA _ h.1, y, h.2.1, rfl⟩, h.2.2⟩

end Count

end

end Shared
