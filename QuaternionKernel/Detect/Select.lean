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

public import QuaternionKernel.Detect.Cheb

/-!
# Frobenius classes over `K(i)` and the choice of a detecting set
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace QuaternionKernel.Detect

open NumberField Ideal IsDedekindDomain

noncomputable section

open Classical

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (b : Fin r → 𝓞 K)

/-- The product over `T` is trivial modulo squares and `-1`. -/
def Triv (T : Finset (Fin r)) : Prop :=
  IsSquare ((∏ i ∈ T, b i : 𝓞 K) : K) ∨ IsSquare (-((∏ i ∈ T, b i : 𝓞 K) : K))

/-- The signs `ε` are consistent over `K(i)`. -/
def Cons (ε : Fin r → Bool) : Prop :=
  ∀ T : Finset (Fin r), Triv b T → Even (T.filter fun i => ε i = false).card

/-- The class of `ε` over `K(i)`. -/
def Cls (ε : Fin r → Bool) : Set (Prime' K) :=
  {v | (2 : 𝓞 K) ∉ v.asIdeal ∧ ResSq v (-1) ∧
    ∀ i, b i ∉ v.asIdeal ∧ (ResSq v (b i) ↔ ε i = true)}

/-- The parity of the number of `false` signs in `T`. -/
def par (ε : Fin r → Bool) (T : Finset (Fin r)) : ZMod 2 :=
  ∑ i ∈ T, if ε i = false then 1 else 0

theorem par_eq_zero_iff (ε : Fin r → Bool) (T : Finset (Fin r)) :
    par ε T = 0 ↔ Even (T.filter fun i => ε i = false).card := by
  rw [par, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ZMod.natCast_eq_zero_iff_even]

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

variable {b}

/-- Every consistent class over `K(i)` contains infinitely many primes of degree one. -/
theorem cls_deg_one_infinite (hb : ∀ i, b i ≠ 0) {ε : Fin r → Bool} (hε : Cons b ε) :
    {v ∈ Cls b ε | (absNorm v.asIdeal).Prime}.Infinite := by
  let b' : Option (Fin r) → 𝓞 K := fun o => o.elim (-1) b
  let ε' : Option (Fin r) → Bool := fun o => o.elim true ε
  have hc : Consistent b' ε' := by
    refine ⟨fun o => ?_, fun T hT => ?_⟩
    · cases o
      · exact neg_ne_zero.2 one_ne_zero
      · exact hb _
    have hsplit : ∏ o ∈ T, b' o = (if none ∈ T then -1 else 1) * ∏ i ∈ T.eraseNone, b i := by
      rw [show ∏ i ∈ T.eraseNone, b i = ∏ o ∈ T.erase none, b' o by
        rw [← Finset.map_some_eraseNone, Finset.prod_map]; rfl]
      split_ifs with h
      · exact (Finset.mul_prod_erase T b' h).symm
      · rw [Finset.erase_eq_of_notMem h, one_mul]
    have hcard : (T.filter fun o => ε' o = false).card =
        (T.eraseNone.filter fun i => ε i = false).card := by
      rw [← Finset.card_map (s := T.eraseNone.filter _) Function.Embedding.some]
      apply congrArg; ext o; cases o <;> simp [ε']
    rw [hcard]
    refine hε _ ?_
    rw [hsplit] at hT
    split_ifs at hT
    · right; simpa using hT
    · left; simpa using hT
  refine Set.Infinite.mono ?_ (frobClass_deg_one_infinite hc)
  rintro v ⟨⟨h2, h⟩, hp⟩
  exact ⟨⟨h2, (h none).2.2 rfl, fun i => h (some i)⟩, hp⟩

theorem cls_infinite (hb : ∀ i, b i ≠ 0) {ε : Fin r → Bool} (hε : Cons b ε) :
    (Cls b ε).Infinite :=
  Set.Infinite.mono (fun _ h => (h : _ ∈ Cls b ε ∧ _).1) (cls_deg_one_infinite hb hε)

/-- On the class of `ε`, the product over `T` is a square exactly when the parity is even. -/
theorem resSq_prod_iff {ε : Fin r → Bool} {v : Prime' K} (hv : v ∈ Cls b ε)
    (T : Finset (Fin r)) : ResSq v (∏ i ∈ T, b i) ↔ par ε T = 0 := by
  rw [par_eq_zero_iff]
  have h := (chi_prod T b fun i _ => (hv.2.2 i).1).2
  rw [Finset.prod_congr rfl (g := fun i => sgn (ε i)) fun i _ => by
    simp only [chi, sgn, (hv.2.2 i).2], prod_sgn] at h
  unfold chi at h
  constructor <;> intro h' <;> by_contra h'' <;> simp [h', h''] at h <;> norm_num at h

/-! ### Relations -/

theorem isSquare_of_mul {x y : K} (hy0 : y ≠ 0) (hy : IsSquare y) (h : IsSquare (x * y)) :
    IsSquare x := by
  obtain ⟨s, rfl⟩ := hy
  obtain ⟨t, ht⟩ := h
  have hs : s ≠ 0 := left_ne_zero_of_mul hy0
  exact ⟨t / s, by field_simp; linear_combination ht⟩

theorem triv_empty : Triv b ∅ := Or.inl ⟨1, by simp⟩

theorem triv_symmDiff (hb : ∀ i, b i ≠ 0) {T U : Finset (Fin r)} (hT : Triv b T)
    (hU : Triv b U) : Triv b (symmDiff T U) := by
  have e : ((∏ i ∈ T, b i : 𝓞 K) : K) * ((∏ i ∈ U, b i : 𝓞 K) : K) =
      ((∏ i ∈ symmDiff T U, b i : 𝓞 K) : K) *
        (((∏ i ∈ T ∩ U, b i : 𝓞 K) : K) * ((∏ i ∈ T ∩ U, b i : 𝓞 K) : K)) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    rw [← Finset.prod_inter_mul_prod_sdiff T U, ← Finset.prod_inter_mul_prod_sdiff U T,
      Finset.inter_comm U, Finset.symmDiff_def, 
      Finset.prod_union disjoint_sdiff_sdiff]
    ring
  have h0 : ((∏ i ∈ T ∩ U, b i : 𝓞 K) : K) ≠ 0 := by
    rw [Ne, RingOfIntegers.coe_eq_zero_iff]; exact Finset.prod_ne_zero_iff.2 fun i _ => hb i
  have h0' := mul_ne_zero h0 h0
  have hsq := IsSquare.mul_self ((∏ i ∈ T ∩ U, b i : 𝓞 K) : K)
  rcases hT with hT | hT <;> rcases hU with hU | hU <;> have h := hT.mul hU
  · exact Or.inl (isSquare_of_mul h0' hsq (e ▸ h))
  · rw [mul_neg, e, ← neg_mul] at h; exact Or.inr (isSquare_of_mul h0' hsq h)
  · rw [neg_mul, e, ← neg_mul] at h; exact Or.inr (isSquare_of_mul h0' hsq h)
  · rw [neg_mul_neg, e] at h; exact Or.inl (isSquare_of_mul h0' hsq h)

theorem par_symmDiff (ε : Fin r → Bool) (T U : Finset (Fin r)) :
    par ε (symmDiff T U) = par ε T + par ε U := by
  unfold par
  rw [← Finset.sum_inter_add_sum_sdiff T U, ← Finset.sum_inter_add_sum_sdiff U T,
    Finset.inter_comm U, Finset.symmDiff_def, 
    Finset.sum_union disjoint_sdiff_sdiff]
  generalize ∑ i ∈ T ∩ U, (if ε i = false then (1 : ZMod 2) else 0) = x
  generalize ∑ i ∈ T \ U, (if ε i = false then (1 : ZMod 2) else 0) = y
  generalize ∑ i ∈ U \ T, (if ε i = false then (1 : ZMod 2) else 0) = z
  revert x y z; decide

/-! ### Existence of detecting sign patterns -/

/-- The support of a vector. -/
def supp (x : Fin r → ZMod 2) : Finset (Fin r) := Finset.univ.filter fun i => x i = 1

/-- The indicator vector of a set. -/
def ind (T : Finset (Fin r)) : Fin r → ZMod 2 := fun i => if i ∈ T then 1 else 0

theorem supp_ind (T : Finset (Fin r)) : supp (ind T) = T := by ext i; simp [supp, ind]

theorem supp_add (x y : Fin r → ZMod 2) : supp (x + y) = symmDiff (supp x) (supp y) := by
  ext i
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff,
    Pi.add_apply]
  generalize x i = a; generalize y i = c; revert a c; decide

theorem supp_zero : supp (0 : Fin r → ZMod 2) = ∅ := by simp [supp]

/-- Every nontrivial product is detected by a consistent sign pattern. -/
theorem exists_cons (hb : ∀ i, b i ≠ 0) {T : Finset (Fin r)} (hT : ¬ Triv b T) :
    ∃ ε, Cons b ε ∧ par ε T = 1 := by
  let R : Submodule (ZMod 2) (Fin r → ZMod 2) :=
    { carrier := {x | Triv b (supp x)}
      add_mem' := fun {x y} hx hy => by
        change Triv b (supp (x + y)); rw [supp_add]; exact triv_symmDiff hb hx hy
      zero_mem' := by change Triv b (supp 0); rw [supp_zero]; exact triv_empty
      smul_mem' := fun c x hx => by
        rcases zmod2_cases c with rfl | rfl
        · change Triv b (supp _); rw [zero_smul, supp_zero]; exact triv_empty
        · rwa [one_smul] }
  obtain ⟨f, hf, hR⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := R) (x := ind T)
    (fun h => hT (by have : Triv b (supp (ind T)) := h; rwa [supp_ind] at this)) inferInstance
  let ε : Fin r → Bool := fun i => decide (f (Pi.single i 1) = 0)
  have hpar : ∀ U, par ε U = f (ind U) := fun U => by
    have : ind U = ∑ i ∈ U, Pi.single i 1 := by
      ext j; simp [ind, Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum, par]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases zmod2_cases (f (Pi.single i 1)) with h | h <;> simp [ε, h]
  refine ⟨ε, fun U hU => ?_, (zmod2_cases _).resolve_left (hpar T ▸ hf)⟩
  rw [← par_eq_zero_iff, hpar, ← Submodule.mem_bot (ZMod 2), ← hR]
  exact Submodule.mem_map_of_mem (show Triv b (supp (ind U)) by rwa [supp_ind])

/-! ### A small detecting family -/

/-- The subsets undetected by every pattern in `P`. -/
def undet (P : Finset (Fin r → Bool)) : Finset (Finset (Fin r)) :=
  Finset.univ.filter fun T => ∀ ε ∈ P, par ε T = 0

theorem card_undet_insert {P : Finset (Fin r → Bool)} {ε : Fin r → Bool} {T : Finset (Fin r)}
    (hT : T ∈ undet P) (hε : par ε T = 1) : 2 * (undet (insert ε P)).card = (undet P).card := by
  have e1 : undet (insert ε P) = (undet P).filter fun U => par ε U = 0 := by
    ext U; simp [undet, and_comm]
  have hbij : ((undet P).filter fun U => ¬ par ε U = 0).card =
      ((undet P).filter fun U => par ε U = 0).card := by
    refine Finset.card_nbij' (fun U => symmDiff U T) (fun U => symmDiff U T) ?_ ?_
      (fun U _ => symmDiff_symmDiff_cancel_right T U)
      (fun U _ => symmDiff_symmDiff_cancel_right T U)
    all_goals
      intro U hU
      simp only [undet, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_univ, true_and] at hU hT ⊢
      refine ⟨fun δ hδ => by rw [par_symmDiff, hU.1 δ hδ, hT δ hδ, add_zero], ?_⟩
      rw [par_symmDiff, hε]
    · rw [(zmod2_cases _).resolve_left hU.2]; decide
    · rw [hU.2]; decide
  rw [e1, two_mul]
  nth_rw 2 [← hbij]
  exact Finset.card_filter_add_card_filter_not _

variable (b) in
/-- A family of consistent sign patterns detecting every nontrivial product, whose size is
at most the dimension of the span of the `b i` modulo squares and `-1`. -/
theorem exists_detecting (hb : ∀ i, b i ≠ 0) : ∃ P : Finset (Fin r → Bool),
    (∀ ε ∈ P, Cons b ε) ∧ (∀ T, ¬ Triv b T → ∃ ε ∈ P, par ε T = 1) ∧
      2 ^ P.card * (Finset.univ.filter (Triv b)).card ≤ 2 ^ r := by
  suffices ∀ (n : ℕ) (P : Finset (Fin r → Bool)), (undet P).card ≤ n → (∀ ε ∈ P, Cons b ε) →
      2 ^ P.card * (undet P).card = 2 ^ r → ∃ P : Finset (Fin r → Bool),
      (∀ ε ∈ P, Cons b ε) ∧ (∀ T, ¬ Triv b T → ∃ ε ∈ P, par ε T = 1) ∧
        2 ^ P.card * (Finset.univ.filter (Triv b)).card ≤ 2 ^ r from
    this _ ∅ le_rfl (by simp) (by simp [undet])
  intro n
  induction n with
  | zero =>
    intro P hn _ hc
    rw [Nat.le_zero.1 hn, mul_zero] at hc
    exact absurd hc.symm (by positivity)
  | succ n ih =>
    intro P hn hP hc
    by_cases h : ∀ T ∈ undet P, Triv b T
    · refine ⟨P, hP, fun T hT => ?_, ?_⟩
      · by_contra hne
        exact hT (h T (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun ε hε =>
          (zmod2_cases _).resolve_right fun h1 => hne ⟨ε, hε, h1⟩⟩))
      · rw [← hc]
        exact Nat.mul_le_mul_left _ (Finset.card_le_card fun T hT => Finset.mem_filter.2
          ⟨Finset.mem_univ _, fun ε hε => (par_eq_zero_iff _ _).2
            (hP ε hε T (Finset.mem_filter.1 hT).2)⟩)
    · push Not at h
      obtain ⟨T, hTP, hT⟩ := h
      obtain ⟨ε, hε, h1⟩ := exists_cons hb hT
      have hnot : ε ∉ P := fun hm => by
        rw [(Finset.mem_filter.1 hTP).2 ε hm] at h1; exact absurd h1 (by decide)
      have hcard := card_undet_insert hTP h1
      have hpos : 0 < (undet P).card := Finset.card_pos.2 ⟨T, hTP⟩
      refine ih (insert ε P) (by omega) (fun δ hδ => ?_) ?_
      · rcases Finset.mem_insert.1 hδ with rfl | hδ
        · exact hε
        · exact hP δ hδ
      · rw [Finset.card_insert_of_notMem hnot, ← hc, ← hcard]; ring

/-! ### Choosing places -/

/-- A set of `m` elements of `A` meeting each of at most `m` infinite subsets of `A`. -/
theorem exists_transversal {α β : Type} {A : Set α} (hA : A.Infinite) (P : Finset β)
    (S : β → Set α) (hS : ∀ p ∈ P, (S p).Infinite ∧ S p ⊆ A) {m : ℕ} (hm : P.card ≤ m) :
    ∃ Q : Finset α, Q.card = m ∧ (∀ v ∈ Q, v ∈ A) ∧ ∀ p ∈ P, ∃ v ∈ Q, v ∈ S p := by
  have : Nonempty α := ⟨hA.nonempty.some⟩
  choose! f hf using fun p hp => (hS p hp).1.nonempty
  have hle : (P.image f).card ≤ m := Finset.card_image_le.trans hm
  obtain ⟨T, hT, hcard⟩ := (hA.sdiff (P.image f).finite_toSet).exists_subset_card_eq
    (m - (P.image f).card)
  refine ⟨P.image f ∪ T, ?_, fun v hv => ?_, fun p hp =>
    ⟨f p, Finset.mem_union_left _ (Finset.mem_image_of_mem f hp), hf p hp⟩⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_right.2 fun v hv => (hT hv).2), hcard]
    omega
  · rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      exact (hS p hp).2 (hf p hp)
    · exact (hT hv).1

/-- If `A` meets every consistent class infinitely often, then for every `m` at least the
dimension of the span of the `b i`, some `m` elements of `A` detect every nontrivial
product. -/
theorem exists_detecting_set (hb : ∀ i, b i ≠ 0) {A : Set (Prime' K)}
    (hA : ∀ ε, Cons b ε → (Cls b ε ∩ A).Infinite) {m : ℕ}
    (hm : 2 ^ r ≤ 2 ^ m * (Finset.univ.filter (Triv b)).card) :
    ∃ Q : Finset (Prime' K), Q.card = m ∧ (∀ v ∈ Q, v ∈ A ∧ ∃ ε, Cons b ε ∧ v ∈ Cls b ε) ∧
      ∀ T, ¬ Triv b T → ∃ v ∈ Q, ¬ ResSq v (∏ i ∈ T, b i) := by
  obtain ⟨P, hP, hdet, hcard⟩ := exists_detecting b hb
  have hpos : 0 < (Finset.univ.filter (Triv b)).card :=
    Finset.card_pos.2 ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, triv_empty⟩⟩
  have hPm : P.card ≤ m := (Nat.pow_le_pow_iff_right one_lt_two).1
    (Nat.le_of_mul_le_mul_right (hcard.trans hm) hpos)
  have hall : Cons b fun _ => true := fun T _ => by simp
  let A' : Set (Prime' K) := {v | v ∈ A ∧ ∃ ε, Cons b ε ∧ v ∈ Cls b ε}
  obtain ⟨Q, h1, h2, h3⟩ := exists_transversal (A := A')
    (Set.Infinite.mono (fun v (hv : v ∈ Cls b _ ∩ A) => ⟨hv.2, _, hall, hv.1⟩) (hA _ hall)) P
    (fun ε => Cls b ε ∩ A) (fun ε hε => ⟨hA ε (hP ε hε), fun v hv => ⟨hv.2, ε, hP ε hε, hv.1⟩⟩)
    hPm
  refine ⟨Q, h1, h2, fun T hT => ?_⟩
  obtain ⟨ε, hε, h⟩ := hdet T hT
  obtain ⟨v, hv, hvε⟩ := h3 ε hε
  exact ⟨v, hv, fun hs => absurd (h ▸ (resSq_prod_iff hvε.1 T).1 hs) (by decide)⟩

end

end QuaternionKernel.Detect
