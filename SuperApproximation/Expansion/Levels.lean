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

public import SuperApproximation.Expansion.Machine
public import SuperApproximation.Expansion.Mixing

/-!
# Walks on infinite groups and averaging over normal subgroups

`walkMass Ω n A` is the probability that the product of `n` independent uniform elements of `Ω`
lies in `A`. `haar N` is the uniform probability on a subgroup `N`; for normal `N` averaging by
it is a central projection. `gap_of_quotients` deduces a gap on `G` from gaps on quotients of
`G` and a bound on the functions that average to zero on the cosets of every kernel.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### The walk on an arbitrary group -/

section Walk

variable {Γ : Type*} [Group Γ]

/-- The product of the letters of a word. -/
def wprod {Ω : Finset Γ} {n : ℕ} (v : Fin n → Ω) : Γ := (List.ofFn fun i => (v i : Γ)).prod

/-- The probability that the walk with steps uniform in `Ω` lies in `A` after `n` steps. -/
def walkMass (Ω : Finset Γ) (n : ℕ) (A : Set Γ) : ℝ :=
  Nat.card {v : Fin n → Ω // wprod v ∈ A} / (#Ω : ℝ) ^ n

/-- The endpoints of walks of length `n`. -/
def walkSupp (Ω : Finset Γ) (n : ℕ) : Finset Γ := @image _ _ (Classical.decEq Γ) (fun v : Fin n → Ω => wprod v) univ

theorem wprod_cons {Ω : Finset Γ} {n : ℕ} (a : Ω) (v : Fin n → Ω) :
    wprod (Fin.cons a v : Fin (n + 1) → Ω) = a * wprod v := by
  simp [wprod, List.ofFn_succ]

theorem mem_walkSupp_iff {Ω : Finset Γ} {n : ℕ} {g : Γ} :
    g ∈ walkSupp Ω n ↔ ∃ v : Fin n → Ω, wprod v = g := by
  simp [walkSupp]

theorem mem_walkSupp {Ω : Finset Γ} {n : ℕ} (v : Fin n → Ω) : wprod v ∈ walkSupp Ω n :=
  mem_walkSupp_iff.2 ⟨v, rfl⟩

theorem inv_mem_walkSupp {Ω : Finset Γ} (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) {n : ℕ} {g : Γ}
    (hg : g ∈ walkSupp Ω n) : g⁻¹ ∈ walkSupp Ω n := by
  obtain ⟨v, rfl⟩ := mem_walkSupp_iff.1 hg
  refine mem_walkSupp_iff.2 ⟨fun i => ⟨(v i.rev : Γ)⁻¹, hs _ (v i.rev).2⟩, ?_⟩
  rw [wprod, wprod, List.prod_inv_reverse, List.map_ofFn]
  congr 1
  refine List.ext_get (by simp) fun i h1 h2 => ?_
  simp [Fin.rev, Nat.sub_sub, add_comm]

theorem walkMass_congr (Ω : Finset Γ) (n : ℕ) {A B : Set Γ}
    (h : ∀ g ∈ walkSupp Ω n, g ∈ A ↔ g ∈ B) : walkMass Ω n A = walkMass Ω n B := by
  unfold walkMass
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun v => h _ (mem_walkSupp v))]

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

theorem cpow_push (Ω : Finset Γ) (φ : Γ →* G) (n : ℕ) (x : G) :
    cpow (push Ω φ) n x = #{v : Fin n → Ω | φ (wprod v) = x} / (#Ω : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    have : ∀ v : Fin 0 → Ω, wprod v = 1 := fun v => by simp [wprod]
    simp only [this, map_one, cpow_zero, dirac, pow_zero, div_one]
    by_cases hx : x = 1
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  | succ n ih =>
    rw [cpow_succ, avg_push]
    simp only [ih, ← sum_div, div_div, ← pow_succ]
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    simp only [card_filter]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => (Ω : Type _)).sum_comp, Fintype.sum_prod_type,
      ← sum_coe_sort Ω]
    refine sum_congr rfl fun a _ => sum_congr rfl fun v _ => ?_
    simp [Fin.consEquiv, wprod_cons, eq_inv_mul_iff_mul_eq]

theorem sum_cpow_push (Ω : Finset Γ) (φ : Γ →* G) (n : ℕ) (A : Finset G) :
    ∑ x ∈ A, cpow (push Ω φ) n x = walkMass Ω n (φ ⁻¹' A) := by
  simp only [cpow_push, walkMass, ← sum_div, ← Nat.cast_sum]
  congr 2
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun v : Fin n → Ω => φ (wprod v)) (t := A)
    fun v hv => by simpa using hv]
  refine sum_congr rfl fun x hx => congrArg card ?_
  ext v
  simp only [mem_filter, mem_univ, true_and, Set.mem_preimage, mem_coe]
  exact ⟨fun h => ⟨h ▸ hx, h⟩, fun h => h.2⟩

theorem wordBall_image {H : Type*} [Group H] (φ : Γ →* H) (A : Set Γ) (C : ℕ) :
    φ '' Calculus.wordBall A C ⊆ Calculus.wordBall (φ '' A) C := by
  rintro _ ⟨_, ⟨l, hl, hmem, rfl⟩, rfl⟩
  refine ⟨l.map φ, by simpa using hl, fun b hb => ?_, (map_list_prod φ l).symm⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact (hmem a ha).imp (fun h => ⟨a, h, rfl⟩) fun h => ⟨a⁻¹, h, map_inv φ a⟩

/-- A growth statement for sets in `Γ` gives one for sets in a finite quotient. -/
theorem grows_of_lift {Ω : Finset Γ} (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) (φ : Γ →* G) {C n₀ : ℕ} {a b : ℝ}
    (H : ∀ (A : Finset Γ) (n : ℕ), (∀ g ∈ A, g⁻¹ ∈ A) → n₀ ≤ n → a ≤ walkMass Ω n A →
      b ≤ (φ '' Calculus.wordBall (A : Set Γ) C).ncard) :
    Grows (push Ω φ) C n₀ a b := by
  intro S n _ hS hn hmass
  classical
  set A := {g ∈ walkSupp Ω n | φ g ∈ S} with hA
  have hAs : ∀ g ∈ A, g⁻¹ ∈ A := fun g hg => by
    rw [hA, mem_filter] at hg ⊢
    exact ⟨inv_mem_walkSupp hs hg.1, by rw [map_inv]; exact hS _ hg.2⟩
  rw [sum_cpow_push, walkMass_congr Ω n (B := A) fun g hg => by simp [hA, hg]] at hmass
  refine (H A n hAs hn hmass).trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_))
  refine (wordBall_image φ _ C).trans (Calculus.wordBall_mono ?_ le_rfl)
  rintro _ ⟨g, hg, rfl⟩
  exact (mem_filter.1 hg).2

end Walk

/-! ### Averaging over subgroups -/

section Haar

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

/-- The elements of a subgroup as a finset. -/
def elts (N : Subgroup G) : Finset G := @filter _ (· ∈ N) (fun _ => Classical.propDecidable _) univ

theorem mem_elts {N : Subgroup G} {s : G} : s ∈ elts N ↔ s ∈ N := by
  unfold elts; simp only [mem_filter, mem_univ, true_and]

theorem elts_nonempty (N : Subgroup G) : (elts N).Nonempty := ⟨1, mem_elts.2 N.one_mem⟩

theorem card_elts_pos (N : Subgroup G) : (0 : ℝ) < #(elts N) :=
  Nat.cast_pos.2 (elts_nonempty N).card_pos

/-- The uniform probability on a subgroup. -/
def haar (N : Subgroup G) : G → ℝ := unif (elts N)

/-- `f` sums to zero on every coset `N x`. -/
def CosetNull (N : Subgroup G) (f : G → ℝ) : Prop := ∀ x, ∑ s ∈ elts N, f (s * x) = 0

theorem sum_elts_inv (N : Subgroup G) (f : G → ℝ) :
    ∑ s ∈ elts N, f s⁻¹ = ∑ s ∈ elts N, f s :=
  sum_nbij' (·⁻¹) (·⁻¹) (fun s hs => mem_elts.2 (N.inv_mem (mem_elts.1 hs)))
    (fun s hs => mem_elts.2 (N.inv_mem (mem_elts.1 hs))) (by simp) (by simp) fun _ _ => rfl

theorem sum_elts_mul (N : Subgroup G) {t : G} (ht : t ∈ N) (f : G → ℝ) :
    ∑ s ∈ elts N, f (s * t) = ∑ s ∈ elts N, f s :=
  sum_nbij' (· * t) (· * t⁻¹)
    (fun s hs => mem_elts.2 (N.mul_mem (mem_elts.1 hs) ht))
    (fun s hs => mem_elts.2 (N.mul_mem (mem_elts.1 hs) (N.inv_mem ht)))
    (by simp) (by simp) fun _ _ => rfl

theorem avg_haar (N : Subgroup G) (f : G → ℝ) (x : G) :
    avg (haar N) f x = (∑ s ∈ elts N, f (s * x)) / #(elts N) := by
  rw [avg, haar, sum_unif_mul, sum_elts_inv N fun s => f (s * x)]

theorem avg_haar_eq_zero_iff (N : Subgroup G) (f : G → ℝ) :
    avg (haar N) f = 0 ↔ CosetNull N f := by
  simp [funext_iff, avg_haar, CosetNull, (elts_nonempty N).ne_empty]

theorem avg_haar_mul (N : Subgroup G) (f : G → ℝ) {t : G} (ht : t ∈ N) (x : G) :
    avg (haar N) f (t * x) = avg (haar N) f x := by
  rw [avg_haar, avg_haar, ← sum_elts_mul N ht fun s => f (s * x)]
  simp [mul_assoc]

theorem avg_haar_of_inv {N : Subgroup G} {f : G → ℝ} (h : ∀ s ∈ N, ∀ x, f (s * x) = f x) :
    avg (haar N) f = f := by
  funext x
  rw [avg_haar, sum_congr rfl fun s hs => h s (mem_elts.1 hs) x, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (card_elts_pos N).ne']

theorem isSymm_haar (N : Subgroup G) : IsSymm (haar N) :=
  isSymm_unif fun s hs => mem_elts.2 (N.inv_mem (mem_elts.1 hs))

theorem haar_congr {N : Subgroup G} {s t : G} (h : s ∈ N ↔ t ∈ N) : haar N s = haar N t := by
  unfold haar unif
  by_cases hs : s ∈ N
  · rw [ite_eq_left (mem_elts.2 hs), ite_eq_left (mem_elts.2 (h.1 hs))]
  · rw [ite_eq_right (mt mem_elts.1 hs), ite_eq_right (mt (h.2 ∘ mem_elts.1) hs)]

theorem haar_conj (N : Subgroup G) [hN : N.Normal] (g s : G) : haar N (g * s * g⁻¹) = haar N s := by
  have : g * s * g⁻¹ ∈ N ↔ s ∈ N :=
    ⟨fun h => by simpa [mul_assoc] using hN.conj_mem _ h g⁻¹, fun h => hN.conj_mem _ h g⟩
  exact haar_congr this

/-- A class function is central for convolution. -/
theorem avg_comm_of_conj {u : G → ℝ} (hu : ∀ g s, u (g * s * g⁻¹) = u s) (w : G → ℝ) :
    avg u w = avg w u := by
  funext x
  rw [avg_eq_ip]
  unfold ip avg
  refine sum_congr rfl fun t _ => ?_
  rw [mul_comm, ← hu t (t⁻¹ * x)]
  congr 2; group

theorem isProj_haar (N : Subgroup G) [N.Normal] (w : G → ℝ) : IsProj w (haar N) where
  symm := isSymm_haar N
  idem := avg_haar_of_inv fun s hs x => by
    exact haar_congr (N.mul_mem_cancel_left hs)
  comm := avg_comm_of_conj (haar_conj N) w
  sum_eq := (isProb_unif (elts_nonempty N)).sum_eq

theorem cosetNull_top (f : G → ℝ) : CosetNull ⊤ f ↔ ∑ x, f x = 0 := by
  have : elts (⊤ : Subgroup G) = univ := by ext; simp [mem_elts]
  simp [CosetNull, this, sum_mul_right']

end Haar

/-! ### Transfer from a quotient -/

section Transfer

variable {Γ G H : Type*} [Group Γ] [Fintype G] [Group G] [DecidableEq G]
  [Fintype H] [Group H] [DecidableEq H]

theorem sum_comp_hom (φ : G →* H) (hφ : Function.Surjective φ) (g : H → ℝ) :
    ∑ x, g (φ x) = #(elts φ.ker) * ∑ y, g y := by
  rw [← sum_fiberwise univ φ fun x => g (φ x), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  congr 2
  obtain ⟨x, rfl⟩ := hφ y
  refine card_nbij' (· * x⁻¹) (· * x) ?_ ?_ (by simp [Set.LeftInvOn]) (by simp [Set.LeftInvOn])
  · intro z hz; simpa [mem_elts, mul_inv_eq_one] using hz
  · intro z hz
    have : φ z = 1 := mem_elts.1 hz
    simp [this]

/-- A gap on a quotient bounds the operator on functions pulled back from it. -/
theorem bound_of_quot {Ω : Finset Γ} (hΩ : Ω.Nonempty) (π : Γ →* G) (φ : G →* H)
    (hφ : Function.Surjective φ) {c : ℝ} (hH : Gap (push Ω (φ.comp π)) c) (f : G → ℝ)
    (hf : avg (haar φ.ker) f = f) (hf0 : ∑ x, f x = 0) :
    ip (avg (push Ω π) f) f ≤ (1 - c) * nsq f := by
  choose r hr using id hφ
  set g : H → ℝ := fun y => f (r y) with hg
  have hfg : f = fun x => g (φ x) := by
    funext x
    have hk : r (φ x) * x⁻¹ ∈ φ.ker := by simp [hr]
    have := avg_haar_mul φ.ker f hk x
    rw [hf, inv_mul_cancel_right] at this
    exact this.symm
  have hk := card_elts_pos φ.ker
  rw [hfg, sum_comp_hom φ hφ] at hf0
  have hg0 : ∑ y, g y = 0 := (mul_eq_zero.1 hf0).resolve_left hk.ne'
  have := hH g hg0
  rw [(isProb_push hΩ _).sum_eq] at this
  have e1 : ip (avg (push Ω π) f) f = #(elts φ.ker) * ip (avg (push Ω (φ.comp π)) g) g := by
    rw [hfg, ip, ip, ← sum_comp_hom φ hφ]
    simp [avg_push]
  have e2 : nsq f = #(elts φ.ker) * nsq g := by
    rw [hfg]; exact sum_comp_hom φ hφ fun y => g y ^ 2
  rw [e1, e2, mul_left_comm]
  exact mul_le_mul_of_nonneg_left this hk.le

/-- Functions of mean zero that sum to zero on the cosets of every subgroup in `L`. -/
def newFns (L : List (Subgroup G)) : Submodule ℝ (G → ℝ) := newSpace ((⊤ :: L).map haar)

theorem mem_newFns {L : List (Subgroup G)} {f : G → ℝ} :
    f ∈ newFns L ↔ ∑ x, f x = 0 ∧ ∀ N ∈ L, CosetNull N f := by
  simp [newFns, mem_newSpace, avg_haar_eq_zero_iff, cosetNull_top]

theorem isProj_of_mem {L : List (Subgroup G)} (hL : ∀ N ∈ L, N.Normal) (w : G → ℝ) :
    ∀ π ∈ (⊤ :: L).map haar, IsProj w π := by
  intro π hπ
  obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hπ
  rcases List.mem_cons.1 hN with rfl | hN
  · exact isProj_haar _ w
  · have := hL N hN
    exact isProj_haar _ w

theorem avg_mem_newFns {L : List (Subgroup G)} (hL : ∀ N ∈ L, N.Normal) (w : G → ℝ)
    {f : G → ℝ} (hf : f ∈ newFns L) : avg w f ∈ newFns L :=
  avg_mem_newSpace (isProj_of_mem hL w) hf

/-- A gap on `G` from bounds on functions constant on cosets of the subgroups in `L` and on
functions summing to zero on all those cosets. -/
theorem gap_of_levels {w : G → ℝ} (hw : IsProb w) {c : ℝ} (L : List (Subgroup G))
    (hL : ∀ N ∈ L, N.Normal)
    (hold : ∀ N ∈ L, ∀ f : G → ℝ, avg (haar N) f = f → ∑ x, f x = 0 →
      ip (avg w f) f ≤ (1 - c) * nsq f)
    (hnew : BoundOn w (newFns L) (1 - c)) : Gap w c := by
  have := gap_of_projections hw ((⊤ :: L).map haar) (isProj_of_mem hL w) ?_ ?_ hnew
  · rwa [sub_sub_cancel] at this
  · intro π hπ σ _
    obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hπ
    exact (isProj_of_mem hL σ _ hπ).comm
  · intro π hπ f hf hf0
    obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hπ
    rcases List.mem_cons.1 hN with rfl | hN
    · rw [(avg_haar_eq_zero_iff _ _).2 ((cosetNull_top f).2 hf0)] at hf
      subst hf
      simp [avg_zero, ip, nsq]
    · exact hold N hN f hf hf0

/-- The Cayley graph of a generating set is connected. -/
theorem cayleyExpands_of_closure {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    CayleyExpands S (1 / Fintype.card G) := by
  intro A hA
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h
    push Not at h
    rw [eq_univ_of_forall h, card_univ] at hA
    have := Fintype.card_pos (α := G)
    omega
  have hb : 1 ≤ boundary S A := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hcl : ∀ s ∈ S, ∀ z ∈ A, s * z ∈ A := fun s hs z hz => by
      have := card_eq_zero.1 ((sum_eq_zero_iff.1 h0) s hs)
      by_contra h
      exact (filter_eq_empty_iff.1 this) hz h
    have hall : ∀ g : G, ∀ z ∈ A, g * z ∈ A := fun g => by
      have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem s hs => exact hcl s hs
      | one => simp
      | mul a b _ _ ha hb => exact fun z hz => by rw [mul_assoc]; exact ha _ (hb z hz)
      | inv a _ ha =>
        intro z hz
        have himg : A.image (a * ·) = A :=
          eq_of_subset_of_card_le (image_subset_iff.2 ha)
            (card_image_of_injective _ (mul_right_injective a)).ge
        rw [← himg] at hz
        obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
        simpa using hz'
    exact hy (by simpa using hall (y * x⁻¹) x hx)
  calc 1 / (Fintype.card G : ℝ) * #A ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one hN]; exact_mod_cast card_le_univ A
    _ ≤ _ := by exact_mod_cast hb

/-- Every walk whose steps generate `G` has some positive gap. -/
theorem exists_gap_push {Ω : Finset Γ} (hΩ : Ω.Nonempty)
    (hgen : Subgroup.closure (Ω : Set Γ) = ⊤) (π : Γ →* G) (hπ : Function.Surjective π) :
    ∃ c : ℝ, 0 < c ∧ Gap (push Ω π) c := by
  have hS : Subgroup.closure ((Ω.image π : Finset G) : Set G) = ⊤ := by
    rw [coe_image, ← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 hπ]
  have : (0 : ℝ) < #Ω := Nat.cast_pos.2 hΩ.card_pos
  have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  exact ⟨_, by positivity, gap_push_of_expands hΩ π (by positivity)
    (cayleyExpands_of_closure hS)⟩

end Transfer

end

end Expansion
