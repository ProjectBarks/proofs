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

public import ThinPart.LevelTheory.LevelBound
public import ThinPart.LevelTheory.Descend

@[expose] public section

set_option linter.all false

/-!
# Filtered groups and the local representation zeta bounds

`FiltGroup` records the data (F1)–(F3) of Section 6.1 on a finite quotient `G` of the compact
group. The main result bounds the representation zeta function of `G` at bad places
(`FiltGroup.zeta_le_bad`).
-/

namespace LevelTheory

open Finset Real

noncomputable section

/-- A finite group with a decreasing filtration by normal subgroups `Q j`, `j ≥ j₀`,
parametrized by an exponential map from the filtered Lie lattice `S`. -/
structure FiltGroup {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (S : FiltLie F V)
    (G : Type*) [Group G] where
  j₀ : ℕ
  Q : ℤ → Subgroup G
  normal : ∀ j, (Q j).Normal
  anti : Antitone Q
  exp : V → G
  exp_mem : ∀ {j : ℤ} {x : V}, j₀ ≤ j → x ∈ S.L j → exp x ∈ Q j
  surj : ∀ {j : ℤ} {g : G}, j₀ ≤ j → g ∈ Q j → ∃ x ∈ S.L j, exp x = g
  /-- The loss in (F1). -/
  κ₁ : ℕ
  κ₁_le : κ₁ ≤ S.κ
  /-- (F1). -/
  exp_add : ∀ {i j : ℤ} {x y : V}, j₀ ≤ i → i ≤ j → j ≤ 2 * i - κ₁ → x ∈ S.L i → y ∈ S.L i →
    (exp (x + y))⁻¹ * (exp x * exp y) ∈ Q j
  /-- (F2). -/
  exp_sub : ∀ {i : ℤ} {x y : V}, j₀ ≤ i → x ∈ S.L i → y ∈ S.L i →
    ∃ z, z - (x - y) ∈ S.L (2 * i - S.κ) ∧ (exp y)⁻¹ * exp x = exp z
  /-- (F3). -/
  exp_ad : ∀ {i j : ℤ} {z x : V}, j₀ ≤ i → j₀ ≤ j → z ∈ S.L i → x ∈ S.L j →
    ∃ x', x' - x - S.br z x ∈ S.L (2 * i + j - S.κ) ∧ exp z * exp x * (exp z)⁻¹ = exp x'
  /-- The filtration is eventually trivial. -/
  bot : ∃ j : ℕ, Q j = ⊥

namespace FiltGroup

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {S : FiltLie F V}
  {G : Type*} [Group G] (Φ : FiltGroup S G)

instance (j : ℤ) : (Φ.Q j).Normal := Φ.normal j

theorem mk_exp_add {t n : ℤ} (ht : Φ.j₀ ≤ t) (htn : t ≤ n) (hn : n ≤ 2 * t - Φ.κ₁) {x y : V}
    (hx : x ∈ S.L t) (hy : y ∈ S.L t) :
    (Φ.exp (x + y) : G ⧸ Φ.Q n) = (Φ.exp x : G ⧸ Φ.Q n) * Φ.exp y :=
  QuotientGroup.eq.2 (Φ.exp_add ht htn hn hx hy)

/-- The image of `Q t` in `G ⧸ Q n`. -/
def img (t n : ℤ) : Subgroup (G ⧸ Φ.Q n) := (Φ.Q t).map (QuotientGroup.mk' (Φ.Q n))

instance (t n : ℤ) : (Φ.img t n).Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)

theorem exists_img {t n : ℤ} (ht : Φ.j₀ ≤ t) {q : G ⧸ Φ.Q n} (hq : q ∈ Φ.img t n) :
    ∃ x ∈ S.L t, (Φ.exp x : G ⧸ Φ.Q n) = q := by
  obtain ⟨g, hg, rfl⟩ := hq
  obtain ⟨x, hx, rfl⟩ := Φ.surj ht hg
  exact ⟨x, hx, rfl⟩

theorem img_comm {t n : ℤ} (ht : Φ.j₀ ≤ t) (htn : t ≤ n) (hn : n ≤ 2 * t - Φ.κ₁) :
    ∀ x ∈ Φ.img t n, ∀ y ∈ Φ.img t n, x * y = y * x := by
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Φ.exists_img ht ha
  obtain ⟨y, hy, rfl⟩ := Φ.exists_img ht hb
  rw [← Φ.mk_exp_add ht htn hn hx hy, ← Φ.mk_exp_add ht htn hn hy hx, add_comm]

/-- The abelian group `Q t / Q n`. -/
abbrev Ab {t n : ℤ} (ht : Φ.j₀ ≤ t) (htn : t ≤ n) (hn : n ≤ 2 * t - Φ.κ₁) : Type _ :=
  AbSub (Φ.img t n) (Φ.img_comm ht htn hn)

variable {t n : ℤ} (ht : Φ.j₀ ≤ t) (htn : t ≤ n) (hn : n ≤ 2 * t - Φ.κ₁)

open scoped Classical in
/-- The exponential read in `Q t / Q n`. -/
def ex (x : V) : Φ.Ab ht htn hn :=
  if hx : x ∈ S.L t then AbSub.mk _ _ ⟨Φ.exp x, Φ.exp_mem ht hx, rfl⟩ else 1

theorem val_ex {x : V} (hx : x ∈ S.L t) :
    AbSub.val _ (Φ.ex ht htn hn x) = (Φ.exp x : G ⧸ Φ.Q n) := by
  rw [ex, dite_eq_left hx]; rfl

theorem ex_surj (a : Φ.Ab ht htn hn) : ∃ x ∈ S.L t, Φ.ex ht htn hn x = a := by
  obtain ⟨x, hx, e⟩ := Φ.exists_img ht (show Φ.img t n from a).2
  exact ⟨x, hx, AbSub.ext _ ((Φ.val_ex ht htn hn hx).trans e)⟩

theorem ex_add {x y : V} (hx : x ∈ S.L t) (hy : y ∈ S.L t) :
    Φ.ex ht htn hn (x + y) = Φ.ex ht htn hn x * Φ.ex ht htn hn y := by
  refine AbSub.ext _ ?_
  change _ = AbSub.val _ (Φ.ex ht htn hn x) * AbSub.val _ (Φ.ex ht htn hn y)
  rw [Φ.val_ex ht htn hn hx, Φ.val_ex ht htn hn hy, Φ.val_ex ht htn hn (add_mem hx hy),
    Φ.mk_exp_add ht htn hn hx hy]

theorem ex_triv {x : V} (hx : x ∈ S.L n) : Φ.ex ht htn hn x = 1 :=
  AbSub.ext _ ((Φ.val_ex ht htn hn (S.anti htn hx)).trans
    ((QuotientGroup.eq_one_iff _).2 (Φ.exp_mem (ht.trans htn) hx)))

/-- `Q t / Q n` as an abelian normal subgroup of `G ⧸ Q n`. -/
def abN : AbNormal (G ⧸ Φ.Q n) (Φ.Ab ht htn hn) := abNormalOf _

theorem abN_ex {x : V} (hx : x ∈ S.L t) :
    (Φ.abN ht htn hn).φ (Φ.ex ht htn hn x) = (Φ.exp x : G ⧸ Φ.Q n) := Φ.val_ex ht htn hn hx

theorem act_ex {g : G} {x y : V} (hx : x ∈ S.L t) (hy : y ∈ S.L t)
    (h : g * Φ.exp x * g⁻¹ = Φ.exp y) :
    (Φ.abN ht htn hn).act g (Φ.ex ht htn hn x) = Φ.ex ht htn hn y := by
  refine (Φ.abN ht htn hn).inj ?_
  rw [AbNormal.compat, Φ.abN_ex ht htn hn hx, Φ.abN_ex ht htn hn hy, ← h]; rfl

/-- The layer `Q t / Q n` inside `G ⧸ Q n`. -/
def layer {s : ℤ} (hs : Φ.j₀ ≤ s) (hκ : S.κ ≤ s) (htn' : t ≤ n - 1) :
    Layer S (G ⧸ Φ.Q n) (Φ.Ab ht htn hn) s t n where
  N := Φ.abN ht htn hn
  ex := Φ.ex ht htn hn
  ex_add := Φ.ex_add ht htn hn
  ex_triv := Φ.ex_triv ht htn hn
  stable q x hx := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have h1 : (Φ.j₀ : ℤ) ≤ n - 1 := ht.trans htn'
    obtain ⟨y, hy, e⟩ := Φ.surj h1 ((Φ.normal _).conj_mem _ (Φ.exp_mem h1 hx) g)
    exact ⟨y, hy, Φ.act_ex ht htn hn (S.anti htn' hx) (S.anti htn' hy) e.symm⟩
  g x := Φ.exp x
  g_sub hx hy := by
    obtain ⟨z, hz, e⟩ := Φ.exp_sub hs hx hy
    exact ⟨z, hz, by rw [← e]; rfl⟩
  ad {z x j} hz hj hx := by
    obtain ⟨x', hx', e⟩ := Φ.exp_ad hs (ht.trans hj) hz hx
    have hm : x' ∈ S.L t := by
      have := add_mem (add_mem (S.anti (show t ≤ 2 * s + j - S.κ by omega) hx') (S.anti hj hx))
        (S.br_mem' hz hx (show t ≤ s + j by omega))
      convert this using 1; abel
    exact ⟨x', hx', Φ.act_ex ht htn hn (S.anti hj hx) hm e⟩

variable [Fintype G]

/-- Lemma 6.1 for a filtered group. -/
theorem le_deg (ht : Φ.j₀ ≤ t) (hn : n ≤ 2 * t - Φ.κ₁) {a : ℕ} (ha : 1 ≤ a) {s : ℤ} (hs0 : Φ.j₀ ≤ s) (hs : (a : ℤ) + 2 * S.κ ≤ s)
    (ht' : t ≤ n - s - a - S.κ) {C : Type*} [Fintype C] (hC : S.Scalars a C) {i : Irr G}
    (hi : TrivOn i (Φ.Q n)) (hi' : ¬ TrivOn i (Φ.Q (n - 1))) : Fintype.card C ≤ deg i := by
  have := Fintype.ofFinite (G ⧸ Φ.Q n)
  have htn : t ≤ n := by omega
  have := Fintype.ofFinite (Φ.Ab ht htn hn)
  obtain ⟨i', e⟩ := exists_descend _ hi
  have hd : deg i' = deg i := deg_eq_of_chi_one (by rw [← QuotientGroup.mk_one, e, chi_one])
  rw [← hd]
  refine le_deg_of_layer (Φ.layer ht htn hn hs0 (by omega) (by omega)) ha hs ht' hC ?_
  unfold TrivOn at hi'
  push Not at hi'
  obtain ⟨g, hg, hne⟩ := hi'
  obtain ⟨x, hx, rfl⟩ := Φ.surj (show (Φ.j₀ : ℤ) ≤ n - 1 by omega) hg
  refine ⟨x, hx, ?_⟩
  change chi i' ((Φ.abN ht htn hn).φ (Φ.ex ht htn hn x)) ≠ _
  rwa [Φ.abN_ex ht htn hn (S.anti (by omega) hx), e, hd]

theorem exists_level (i : Irr G) : ∃ n : ℕ, Φ.j₀ ≤ n ∧ TrivOn i (Φ.Q n) := by
  obtain ⟨j, hj⟩ := Φ.bot
  exact ⟨max j Φ.j₀, le_max_right _ _, (hj ▸ trivOn_bot i : TrivOn i (Φ.Q j)).mono
    (Φ.anti (by exact_mod_cast le_max_left j Φ.j₀))⟩

open scoped Classical in
/-- The level of `chi i`: the least `n ≥ j₀` such that `chi i` is trivial on `Q n`. -/
def level (i : Irr G) : ℕ := Nat.find (Φ.exists_level i)

open scoped Classical in
theorem level_spec (i : Irr G) : Φ.j₀ ≤ Φ.level i ∧ TrivOn i (Φ.Q (Φ.level i)) :=
  Nat.find_spec (Φ.exists_level i)

open scoped Classical in
theorem not_trivOn_pred {i : Irr G} (h : Φ.j₀ < Φ.level i) :
    ¬ TrivOn i (Φ.Q ((Φ.level i : ℤ) - 1)) := fun ht => by
  have := Nat.find_min (Φ.exists_level i) (m := Φ.level i - 1) (by change _ < Φ.level i; omega)
  refine this ⟨by omega, ?_⟩
  rwa [Nat.cast_sub (by omega), Nat.cast_one]

/-- The threshold above which Lemma 6.1 applies. -/
def thresh : ℕ := 16 * (S.κ + Φ.j₀ + 1)

/-- Lemma 6.1 in the form `deg i ≥ q ^ (n / 16)`. -/
theorem pow_le_deg {q : ℕ} (hq : ∀ a : ℕ, S.Scalars a (Fin (q ^ a))) {i : Irr G}
    (hi : Φ.thresh ≤ Φ.level i) : q ^ (Φ.level i / 8) ≤ deg i := by
  obtain ⟨h0, h1⟩ := Φ.level_spec i
  unfold thresh at hi
  have h2 := Φ.not_trivOn_pred (i := i) (by omega)
  set n := Φ.level i
  have := Φ.le_deg (n := n) (t := n - (2 * (n / 8 : ℕ) + 3 * S.κ)) (by omega) (by have := Φ.κ₁_le; omega)
    (a := n / 8) (by omega) (s := (n / 8 : ℕ) + 2 * S.κ) (by omega) le_rfl (by omega)
    (hq _) h1 h2
  simpa using this

open scoped Classical in
theorem card_level_le {n : ℕ} (s : Finset (Irr G)) (hs : ∀ i ∈ s, Φ.level i ≤ n) :
    s.card ≤ (Φ.Q n).index :=
  card_trivOn_le _ s fun i hi => (Φ.level_spec i).2.mono (Φ.anti (by exact_mod_cast hs i hi))

open scoped Classical in
theorem card_fiber_le {q : ℕ} {C K : ℝ}
    (hidx : ∀ n : ℕ, Φ.j₀ ≤ n → ((Φ.Q n).index : ℝ) ≤ (q : ℝ) ^ (C * (n + K)))
    (s : Finset (Irr G)) (n : ℕ) :
    ((s.filter fun i => Φ.level i = n).card : ℝ) ≤ (q : ℝ) ^ (C * (n + K)) := by
  by_cases hn : Φ.j₀ ≤ n
  · refine le_trans (Nat.cast_le.2 (Φ.card_level_le (n := n) _ fun i hi => ?_)) (hidx n hn)
    exact (mem_filter.1 hi).2.le
  · rw [filter_eq_empty_iff.2 fun i _ (e : Φ.level i = n) => hn (e ▸ (Φ.level_spec i).1)]
    simp only [card_empty, CharP.cast_eq_zero]; positivity

theorem rpow_le_deg {q : ℕ} (hq2 : 2 ≤ q) (hq : ∀ a : ℕ, S.Scalars a (Fin (q ^ a))) {i : Irr G}
    (h : Φ.thresh ≤ Φ.level i) : (q : ℝ) ^ ((Φ.level i : ℝ) / 16) ≤ deg i := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  refine le_trans ?_ (Nat.cast_le.2 (Φ.pow_le_deg hq h))
  rw [Nat.cast_pow, ← rpow_natCast]
  refine rpow_le_rpow_of_exponent_le (by linarith) ?_
  unfold thresh at h
  have : Φ.level i ≤ 16 * (Φ.level i / 8) := by omega
  rw [div_le_iff₀ (by norm_num), mul_comm]
  exact_mod_cast this

/-- Contribution of the levels at least `thresh`. -/
theorem tail_le {q : ℕ} (hq2 : 2 ≤ q) (hq : ∀ a : ℕ, S.Scalars a (Fin (q ^ a))) {C K σ : ℝ}
    (hσ : 0 ≤ σ) (hCσ : C + 1 ≤ σ / 16)
    (hidx : ∀ n : ℕ, Φ.j₀ ≤ n → ((Φ.Q n).index : ℝ) ≤ (q : ℝ) ^ (C * (n + K)))
    (s : Finset (Irr G)) (hs : ∀ i ∈ s, Φ.thresh ≤ Φ.level i) :
    ∑ i ∈ s, (deg i : ℝ) ^ (-σ) ≤ 2 * (q : ℝ) ^ (C * K) :=
  zeta_tail_le s Φ.level (fun i => deg i) (by exact_mod_cast hq2) hσ hCσ
    (Φ.card_fiber_le hidx s) fun _ hi => Φ.rpow_le_deg hq2 hq (hs _ hi)

open scoped Classical in
/-- Lemma 6.3 for a filtered group: `ζ_G(σ) ≤ q ^ (C (thresh + K)) + 2 q ^ (C K)`. -/
theorem zeta_le_bad {q : ℕ} (hq2 : 2 ≤ q) (hq : ∀ a : ℕ, S.Scalars a (Fin (q ^ a))) {C K σ : ℝ}
    (hσ : 0 ≤ σ) (hCσ : C + 1 ≤ σ / 16)
    (hidx : ∀ n : ℕ, Φ.j₀ ≤ n → ((Φ.Q n).index : ℝ) ≤ (q : ℝ) ^ (C * (n + K))) :
    zeta G σ ≤ (q : ℝ) ^ (C * (Φ.thresh + K)) + 2 * (q : ℝ) ^ (C * K) := by
  rw [zeta, ← sum_filter_add_sum_filter_not univ fun i => Φ.level i < Φ.thresh]
  refine add_le_add ?_ (Φ.tail_le hq2 hq hσ hCσ hidx _ fun i hi => not_lt.1 (mem_filter.1 hi).2)
  calc _ ≤ ∑ _i ∈ univ.filter fun i => Φ.level i < Φ.thresh, (1 : ℝ) :=
        sum_le_sum fun i _ => rpow_le_one_of_one_le_of_nonpos (one_le_deg i) (by linarith)
    _ ≤ (Φ.Q Φ.thresh).index := by
        rw [sum_const, nsmul_one]
        exact Nat.cast_le.2 (Φ.card_level_le (n := Φ.thresh) _ fun i hi => (mem_filter.1 hi).2.le)
    _ ≤ _ := hidx _ (by unfold thresh; omega)

end FiltGroup

end

end LevelTheory
