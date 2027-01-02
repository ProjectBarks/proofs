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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Approx.Base

@[expose] public section

set_option linter.all false

/-!
# The system of local groups attached to the standard order
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Approx

open NumberField IsDedekindDomain
open GapTheory.QF.Algebra (Q sc coord ofCoord coord_add coord_sub coord_neg coord_smul coord_zero
  coord_ofCoord ofCoord_coord coord_qmap ext_coord forall_coord Bd bd_iff bd_zero bd_smul_iff
  exists_bd nadd_le nsub_le nadd_le_of nsub_le_of nmul_le emb qemb pi norm_int_le
  norm_int_lt_iff norm_int_eq_one finite_norm_gt_one finite_norm_ne_one finite_mem
  exists_int_near norm_pi_lt norm_pi_pos pi_ne_zero norm_int_le_pi_pow_iff qinv Splits)

/-- A quaternion division algebra with integral structure constants. -/
structure Ctx (k : Type) [Field k] [NumberField k] where
  a : k
  b : k
  ia : Itg a
  ib : Itg b
  div : ∀ x : Q k a b, x ≠ 0 → nrd x ≠ 0

theorem finite_cover_of {α β : Type} [Finite β] (P : α → Prop) (R : α → α → Prop) (f : α → β)
    (h : ∀ x y, P x → P y → f x = f y → R x y) :
    ∃ C : Finset α, ∀ g, P g → ∃ c ∈ C, R c g := by
  classical
  have := Fintype.ofFinite {q : β // ∃ x, P x ∧ f x = q}
  refine ⟨Finset.univ.image fun q : {q : β // ∃ x, P x ∧ f x = q} => q.2.choose,
    fun g hg => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨f g, g, hg, rfl⟩), ?_⟩⟩
  have hs := (⟨g, hg, rfl⟩ : ∃ x, P x ∧ f x = f g).choose_spec
  exact h _ _ hs.1 hg hs.2

variable {k : Type} [Field k] [NumberField k]

/-- Finitely many classes of local integers modulo `π ^ n`. -/
theorem exists_classes (v : Place k) (n : ℕ) :
    ∃ (β : Type) (_ : Finite β) (f : Kv v → β),
      ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → f x = f y → ‖x - y‖ ≤ ‖pi v‖ ^ n := by
  classical
  have hp : 0 < ‖pi v‖ ^ n := pow_pos (norm_pi_pos v) n
  have : Finite (𝓞 k ⧸ v.asIdeal ^ n) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n v.ne_bot)
  let r : Kv v → 𝓞 k := fun x => if h : ‖x‖ ≤ 1 then (exists_int_near h hp).choose else 0
  have hr : ∀ x, ‖x‖ ≤ 1 → ‖emb v (r x) - x‖ ≤ ‖pi v‖ ^ n := fun x hx => by
    simp only [r, dite_eq_left hx]; exact (exists_int_near hx hp).choose_spec
  refine ⟨𝓞 k ⧸ v.asIdeal ^ n, inferInstance, fun x => Ideal.Quotient.mk _ (r x),
    fun x y hx hy e => ?_⟩
  have h1 := norm_int_le_pi_pow_iff.2 (Ideal.Quotient.eq.1 e)
  simp only [map_sub] at h1
  have h2 := nadd_le_of (nadd_le_of (nsub_le_of (show ‖(0 : Kv v)‖ ≤ _ by rw [norm_zero]; exact hp.le) (hr x hx))
    h1) (hr y hy)
  convert h2 using 2
  ring

namespace Ctx

variable (X : Ctx k)

abbrev D : Type := Q k X.a X.b
abbrev G : Type := SL1 X.a X.b
abbrev Dv (v : Place k) : Type := Q (Kv v) (emb v X.a) (emb v X.b)
abbrev Gv (v : Place k) : Type := SL1 (emb v X.a) (emb v X.b)

def loc (v : Place k) : X.D →+* X.Dv v := qemb v
def toLoc (v : Place k) : X.G →* X.Gv v := SL1.map (emb v)

theorem a_ne : X.a ≠ 0 := fun h =>
  X.div ⟨0, 1, 0, 0⟩ (fun e => one_ne_zero (congrArg (·.imI) e)) (by simp [nrd, h])
theorem b_ne : X.b ≠ 0 := fun h =>
  X.div ⟨0, 0, 1, 0⟩ (fun e => one_ne_zero (congrArg (·.imJ) e)) (by simp [nrd, h])

variable {X}

@[simp] theorem val_toLoc (v : Place k) (g : X.G) : (X.toLoc v g).val = X.loc v g.val := rfl
@[simp] theorem loc_re (v : Place k) (x : X.D) : (X.loc v x).re = emb v x.re := rfl
@[simp] theorem coord_loc (v : Place k) (x : X.D) (i : Fin 4) :
    coord (X.loc v x) i = emb v (coord x i) := coord_qmap _ _ _
@[simp] theorem nrd_loc (v : Place k) (x : X.D) : nrd (X.loc v x) = emb v (nrd x) :=
  GapTheory.QF.nrd_qmap _ _
@[simp] theorem loc_smul (v : Place k) (r : k) (x : X.D) : X.loc v (r • x) = emb v r • X.loc v x :=
  GapTheory.QF.Algebra.qmap_smul _ _ _
@[simp] theorem loc_star (v : Place k) (x : X.D) : X.loc v (star x) = star (X.loc v x) :=
  GapTheory.QF.Algebra.qmap_star _ _
@[simp] theorem loc_sc (v : Place k) (r : k) : X.loc v (sc r) = sc (emb v r) :=
  GapTheory.QF.Algebra.qmap_sc _ _
@[simp] theorem loc_pure (v : Place k) (x : X.D) : X.loc v (pure x) = pure (X.loc v x) := by
  change (⟨emb v 0, _, _, _⟩ : X.Dv v) = _; rw [map_zero]; rfl

/-- `x ∈ t O_v`. -/
def At (v : Place k) (t : ℝ) (x : X.D) : Prop := Bd t (X.loc v x)

theorem at_iff {v : Place k} {t : ℝ} {x : X.D} : At v t x ↔ ∀ i, nv v (coord x i) ≤ t := by
  simp only [At, Bd, coord_loc]

theorem At.mul {v : Place k} {s t : ℝ} {x y : X.D} (hx : At v s x) (hy : At v t y) :
    At v (s * t) (x * y) := by
  unfold At; rw [map_mul]; exact bd_mul (X.ia v) (X.ib v) hx hy
theorem At.mul1 {v : Place k} {x y : X.D} (hx : At v 1 x) (hy : At v 1 y) : At v 1 (x * y) := by
  simpa using hx.mul hy
theorem At.add {v : Place k} {t : ℝ} {x y : X.D} (hx : At v t x) (hy : At v t y) :
    At v t (x + y) := by unfold At; rw [map_add]; exact Bd.add hx hy
theorem At.sub {v : Place k} {t : ℝ} {x y : X.D} (hx : At v t x) (hy : At v t y) :
    At v t (x - y) := by unfold At; rw [map_sub]; exact Bd.sub hx hy
theorem At.neg {v : Place k} {t : ℝ} {x : X.D} (hx : At v t x) : At v t (-x) := by
  unfold At; rw [map_neg]; exact Bd.neg hx
theorem At.mono {v : Place k} {s t : ℝ} {x : X.D} (hx : At v s x) (h : s ≤ t) : At v t x :=
  Bd.mono hx h
theorem At.star {v : Place k} {t : ℝ} {x : X.D} (hx : At v t x) : At v t (star x) := by
  unfold At; rw [loc_star]; exact bd_star hx
theorem At.pure {v : Place k} {t : ℝ} {x : X.D} (hx : At v t x) : At v t (pure x) := by
  unfold At; rw [loc_pure]; exact bd_pure hx
theorem At.nrd {v : Place k} {t : ℝ} {x : X.D} (hx : At v t x) : nv v (nrd x) ≤ t * t := by
  have := bd_nrd (X.ia v) (X.ib v) hx
  rwa [nrd_loc] at this
theorem At.re {v : Place k} {t : ℝ} {x : X.D} (hx : At v t x) : nv v x.re ≤ t := bd_re hx
theorem at_zero {v : Place k} {t : ℝ} (ht : 0 ≤ t) : At v t (0 : X.D) := by
  unfold At; rw [map_zero]; exact bd_zero ht
theorem at_one (v : Place k) : At v 1 (1 : X.D) := by unfold At; rw [map_one]; exact bd_one
theorem at_sc {v : Place k} {t : ℝ} {r : k} (h : nv v r ≤ t) : At v t (sc r : X.D) := by
  unfold At; rw [loc_sc]; exact bd_sc h
theorem At.smul {v : Place k} {t : ℝ} {x : X.D} (hx : At v t x) (r : k) :
    At v (nv v r * t) (r • x) := by unfold At; rw [loc_smul]; exact Bd.smul hx _
theorem at_smul_iff {v : Place k} {t : ℝ} {x : X.D} {r : k} (hr : r ≠ 0) :
    At v (nv v r * t) (r • x) ↔ At v t x := by
  unfold At; rw [loc_smul]; exact bd_smul_iff ((map_ne_zero _).2 hr)
theorem At.smul_le {v : Place k} {t : ℝ} {x : X.D} (hx : At v t x) {r : k} (hr : nv v r ≤ 1) :
    At v t (r • x) :=
  (hx.smul r).mono (mul_le_of_le_one_left ((norm_nonneg _).trans (hx 0)) hr)

theorem finite_not_at (x : X.D) : {v : Place k | ¬ At v 1 x}.Finite :=
  (Set.finite_iUnion fun i => finite_norm_gt_one (coord x i)).subset fun v hv => by
    simp only [Set.mem_ofPred_eq, at_iff, not_forall, not_le] at hv
    exact Set.mem_iUnion.2 hv

/-- Membership in the global standard order. -/
def InO (x : X.D) : Prop := ∀ v, At v 1 x

theorem exists_den_D (x : X.D) : ∃ n : ℕ, 0 < n ∧ InO ((n : k) • x) := by
  obtain ⟨n, hn, h⟩ := exists_den_fin Finset.univ (coord x)
  exact ⟨n, hn, fun v => at_iff.2 fun i => by rw [coord_smul]; exact h i (Finset.mem_univ _) v⟩

/-! ### Local congruence subgroups -/

variable (X) in
/-- The congruence subgroup of depth `n`. -/
def K (v : Place k) (n : ℕ) : Subgroup (X.Gv v) :=
  cong (X.ia v) (X.ib v) (‖pi v‖ ^ n) (pow_nonneg (norm_nonneg _) _)

theorem mem_K {v : Place k} {n : ℕ} {g : X.Gv v} :
    g ∈ X.K v n ↔ Bd 1 g.val ∧ Bd (‖pi v‖ ^ n) (g.val - 1) := Iff.rfl

theorem mem_K_zero {v : Place k} {g : X.Gv v} : g ∈ X.K v 0 ↔ Bd 1 g.val :=
  ⟨And.left, fun h => ⟨h, by rw [pow_zero]; exact h.sub bd_one⟩⟩

theorem toLoc_mem_K_zero {v : Place k} {g : X.G} : X.toLoc v g ∈ X.K v 0 ↔ At v 1 g.val :=
  mem_K_zero

theorem toLoc_mem_K {v : Place k} {n : ℕ} {g : X.G} :
    X.toLoc v g ∈ X.K v n ↔ At v 1 g.val ∧ At v (‖pi v‖ ^ n) (g.val - 1) := by
  rw [mem_K, At, At, map_sub, map_one]; rfl

theorem K_anti (v : Place k) : Antitone (X.K v) := fun _ _ h => cong_mono (pow_pi_anti v h)

theorem pow_pi_le_one (v : Place k) (n : ℕ) : ‖pi v‖ ^ n ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (norm_pi_lt v).le

/-- Conjugating a deep element. -/
theorem exists_conj_bd {v : Place k} (c d : X.Dv v) {t : ℝ} (ht : 0 < t) :
    ∃ s > 0, ∀ y : X.Dv v, Bd s y → Bd t (c * y * d) := by
  obtain ⟨C, hC, hc⟩ := exists_bd c
  obtain ⟨E, hE, hd⟩ := exists_bd d
  have hc' := hc.mono (le_add_of_nonneg_right zero_le_one : C ≤ C + 1)
  have hd' := hd.mono (le_add_of_nonneg_right zero_le_one : E ≤ E + 1)
  refine ⟨t / ((C + 1) * (E + 1)), by positivity, fun y hy => ?_⟩
  refine (bd_mul (X.ia v) (X.ib v) (bd_mul (X.ia v) (X.ib v) hc' hy) hd').mono (le_of_eq ?_)
  field_simp

theorem K_conj (v : Place k) (g : X.Gv v) (n : ℕ) :
    ∃ n', ∀ u ∈ X.K v n', g⁻¹ * u * g ∈ X.K v n := by
  obtain ⟨s, hs, h⟩ := exists_conj_bd (g⁻¹).val g.val (pow_pos (norm_pi_pos v) n)
  obtain ⟨n', hn'⟩ := exists_pow_pi_le v hs
  refine ⟨n', fun u hu => mem_cong_of_le (pow_pi_le_one v n) ?_⟩
  have e : (g⁻¹ * u * g).val - 1 = (g⁻¹).val * (u.val - 1) * g.val := by
    rw [mul_sub, sub_mul, mul_one, ← SL1.val_mul, ← SL1.val_mul, ← SL1.val_mul, inv_mul_cancel,
      SL1.val_one]
  rw [e]; exact h _ (hu.2.mono hn')

theorem K_cover (v : Place k) (n : ℕ) :
    ∃ C : Finset (X.Gv v), ∀ g ∈ X.K v 0, ∃ c ∈ C, c⁻¹ * g ∈ X.K v n := by
  obtain ⟨β, _, f, hf⟩ := exists_classes v n
  exact finite_cover_of (· ∈ X.K v 0) (fun c g => c⁻¹ * g ∈ X.K v n)
    (fun g i => f (coord g.val i)) fun c g hc hg e =>
      (inv_mul_mem_cong hc.1 hg.1).2 fun i => by
        rw [coord_sub]; exact hf _ _ (hg.1 i) (hc.1 i) (congrFun e i).symm

/-- Some fixed power of every integral element is deep. -/
theorem exists_pow_mem_K (v : Place k) (n : ℕ) :
    ∃ N, 0 < N ∧ ∀ g ∈ X.K v 0, g ^ N ∈ X.K v n := by
  obtain ⟨C, hC⟩ := K_cover (X := X) v n
  let H := (X.K v n).subgroupOf (X.K v 0)
  have : H.FiniteIndex := finiteIndex_of_cover (X.K v 0).subtype (X.K v n)
    (T := (fun c => c⁻¹) '' C) (C.finite_toSet.image _) fun g => by
      obtain ⟨c, hc, h⟩ := hC _ (inv_mem g.2)
      exact ⟨c⁻¹, ⟨c, hc, rfl⟩, by simpa using inv_mem h⟩
  refine ⟨H.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    fun g hg => ?_⟩
  have := H.normalCore_le (H.normalCore.pow_index_mem ⟨g, hg⟩)
  rwa [Subgroup.mem_subgroupOf, Subgroup.coe_pow] at this

variable (X) in
/-- The system of local groups outside `S`. -/
def sys (S : Finset (Place k)) : Sys {v // v ∉ S} X.G fun v => X.Gv v.1 where
  f v := X.toLoc v.1
  K v := X.K v.1
  anti v := K_anti v.1
  conj v := K_conj v.1
  ae x := ((finite_not_at x.val).preimage Subtype.val_injective.injOn).subset fun _ h h' =>
    h (toLoc_mem_K_zero.2 h')

/-- `g` is integral at every finite place outside `W`. -/
def Gam (W : Set (Place k)) (g : X.G) : Prop := ∀ v ∉ W, At v 1 g.val

/-- A fixed power of every element integral on `V` is deep on `V`. -/
theorem exists_pow_deep (V : Finset (Place k)) {t : ℝ} (ht : 0 < t) :
    ∃ N, 0 < N ∧ ∀ g : X.G, (∀ v ∈ V, At v 1 g.val) → ∀ v ∈ V, At v t ((g ^ N).val - 1) := by
  classical
  choose n hn using fun v : Place k => exists_pow_pi_le v ht
  choose N hN hNv using fun v : Place k => exists_pow_mem_K (X := X) v (n v)
  refine ⟨∏ v ∈ V, N v, Finset.prod_pos fun v _ => hN v, fun g hg v hv => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem N hv
  have := pow_mem (hNv v _ (toLoc_mem_K_zero.2 (hg v hv))) e
  rw [← pow_mul, ← he, ← map_pow] at this
  exact (toLoc_mem_K.1 this).2.mono (hn v)

end Ctx

end GapTheory.QF.Approx

end
