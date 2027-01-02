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

public import HomologyGrowth.FormTheory.Isom

@[expose] public section

/-!
# Signatures of an anisotropic form at a real place

A `Sign F` records the real value `q x` of `h x x` at a real place, for an anisotropic form
whose values `h x x` lie in the fixed field and whose norms `c σ(c)` are positive there.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace FormTheory

open Module Submodule

/-- The values `x ↦ h(x, x)` at a real place. -/
structure Sign {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] (F : Form D V) where
  q : V → ℝ
  q_add : ∀ x y, F.h x y = 0 → q (x + y) = q x + q y
  q_smul : ∀ (c : D) x, c ≠ 0 → ∃ r : ℝ, 0 < r ∧ q (c • x) = r * q x
  q_zero : q 0 = 0
  ne_zero : ∀ x, x ≠ 0 → q x ≠ 0
  congr : ∀ x y, F.h x x = F.h y y → q x = q y

namespace Sign

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] {F : Form D V}
  (s : Sign F)

include s in
theorem aniso : F.Aniso := fun x hx ↦ by
  by_contra h
  exact s.ne_zero x h ((s.congr x 0 (by rw [hx, F.zero_left])).trans s.q_zero)

/-- The opposite sign. -/
def neg : Sign F where
  q x := -s.q x
  q_add x y h := by rw [s.q_add x y h, neg_add]
  q_smul c x hc := let ⟨r, hr, e⟩ := s.q_smul c x hc; ⟨r, hr, by rw [e, mul_neg]⟩
  q_zero := by rw [s.q_zero, neg_zero]
  ne_zero x hx := neg_ne_zero.mpr (s.ne_zero x hx)
  congr x y h := by rw [s.congr x y h]

@[simp] theorem neg_q (x : V) : s.neg.q x = -s.q x := rfl

/-- `A` is positive definite. -/
def PosDef (A : Submodule D V) : Prop := ∀ x ∈ A, x ≠ 0 → 0 < s.q x

variable {s}

theorem posDef_bot : s.PosDef ⊥ := fun _ hx h ↦ absurd ((mem_bot D).mp hx) h

theorem PosDef.mono {A B : Submodule D V} (h : s.PosDef B) (hle : A ≤ B) : s.PosDef A :=
  fun x hx ↦ h x (hle hx)

theorem posDef_span {x : V} (hx : 0 < s.q x) : s.PosDef (D ∙ x) := by
  intro y hy hy0
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
  have hc : c ≠ 0 := fun h ↦ hy0 (by rw [h, zero_smul])
  obtain ⟨r, hr, e⟩ := s.q_smul c x hc
  rw [e]; exact mul_pos hr hx

theorem PosDef.sup {A B : Submodule D V} (hA : s.PosDef A) (hB : s.PosDef B)
    (hAB : B ≤ F.perp A) : s.PosDef (A ⊔ B) := by
  intro x hx hx0
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hx
  rw [s.q_add a b (F.comm_zero.mp (hAB hb a ha))]
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_add] at hx0
    rw [s.q_zero, zero_add]; exact hB b hb hx0
  by_cases hb0 : b = 0
  · subst hb0
    rw [s.q_zero, add_zero]; exact hA a ha ha0
  exact add_pos (hA a ha ha0) (hB b hb hb0)

theorem PosDef.disjoint_neg {A B : Submodule D V} (hA : s.PosDef A) (hB : s.neg.PosDef B) :
    Disjoint A B := by
  rw [Submodule.disjoint_def]
  intro x ha hb
  by_contra h
  have h1 := hA x ha h
  have h2 : 0 < -s.q x := hB x hb h
  linarith

variable (s)

/-- Every subspace is an orthogonal sum of a positive and a negative definite subspace. -/
theorem exists_decomp [Module.Finite D V] (W : Submodule D V) :
    ∃ A B : Submodule D V, A ⊔ B = W ∧ B ≤ F.perp A ∧ s.PosDef A ∧ s.neg.PosDef B := by
  induction hn : finrank D W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  subst hn
  by_cases hW : W = ⊥
  · exact ⟨⊥, ⊥, by simp [hW], bot_le, posDef_bot, posDef_bot⟩
  obtain ⟨x, hx, hxx⟩ := s.aniso.exists_mem hW
  have hx0 : x ≠ 0 := fun h ↦ hxx (by simp [h])
  have hle : D ∙ x ≤ W := (span_singleton_le_iff_mem x W).mpr hx
  have hnd := F.nondeg_span_singleton hxx
  have hdim := hnd.finrank_add hle
  rw [finrank_span_singleton hx0] at hdim
  obtain ⟨A, B, hAB, hBA, hA, hB⟩ := ih _ (by omega) (W ⊓ F.perp (D ∙ x)) rfl
  have hA' : A ≤ F.perp (D ∙ x) := (le_sup_left.trans hAB.le).trans inf_le_right
  have hB' : B ≤ F.perp (D ∙ x) := (le_sup_right.trans hAB.le).trans inf_le_right
  have hsup : D ∙ x ⊔ (A ⊔ B) = W := by rw [hAB, hnd.sup_inf_perp hle]
  rcases lt_or_gt_of_ne (s.ne_zero x hx0) with hneg | hpos
  · refine ⟨A, D ∙ x ⊔ B, ?_, sup_le (F.le_perp_comm.mp hA') hBA, hA,
      (posDef_span (s := s.neg) (neg_pos.mpr hneg)).sup hB hB'⟩
    rw [sup_left_comm, hsup]
  · exact ⟨D ∙ x ⊔ A, B, by rw [sup_assoc, hsup], by rw [F.perp_sup]; exact le_inf hB' hBA,
      (posDef_span hpos).sup hA hA', hB⟩

/-- The positive index of inertia of `W`: the largest dimension of a positive definite
subspace of `W`. -/
noncomputable def pos (W : Submodule D V) : ℕ :=
  sSup {n | ∃ A : Submodule D V, A ≤ W ∧ s.PosDef A ∧ finrank D A = n}

/-- The negative index of inertia of `W`. -/
noncomputable def negIdx (W : Submodule D V) : ℕ := s.neg.pos W

/-- `ρ(W) = min(p(W), q(W))`. -/
noncomputable def rho (W : Submodule D V) : ℕ := min (s.pos W) (s.negIdx W)

/-- The sign attached to a real embedding `φ` of a central subfield `K` of `D`, when the values
`h x x` lie in `K` and the norms `c σ(c)` are elements of `K` that are positive at `φ`. -/
noncomputable def ofEmb {K : Type*} [Field K] [Algebra K D] (φ : K →+* ℝ) (hF : F.Aniso)
    (hval : ∀ x, ∃ k : K, algebraMap K D k = F.h x x)
    (hnorm : ∀ c : D, c ≠ 0 → ∃ k : K, algebraMap K D k = c * F.σ c ∧ 0 < φ k) : Sign F where
  q x := φ (hval x).choose
  q_add x y h := by
    rw [← map_add]
    congr 1
    apply (algebraMap K D).injective
    rw [map_add, (hval _).choose_spec, (hval x).choose_spec, (hval y).choose_spec, F.add_left,
      F.add_right, F.add_right, h, F.comm_zero.mp h]
    simp
  q_smul c x hc := by
    obtain ⟨k, hk, hk0⟩ := hnorm c hc
    refine ⟨φ k, hk0, ?_⟩
    rw [← map_mul]
    congr 1
    apply (algebraMap K D).injective
    rw [map_mul, (hval _).choose_spec, hk, F.smul_left, F.smul_right, ← Algebra.commutes]
    have hm := (hval x).choose_spec
    generalize (hval x).choose = m at *
    rw [← hm, ← mul_assoc, ← Algebra.commutes, mul_assoc]
  q_zero := by
    rw [← map_zero φ]
    congr 1
    apply (algebraMap K D).injective
    rw [(hval _).choose_spec, map_zero, F.zero_left]
  ne_zero x hx h := by
    apply hx (hF x _)
    rw [← (hval x).choose_spec, (map_eq_zero φ).mp h, map_zero]
  congr x y h := by
    congr 1
    apply (algebraMap K D).injective
    rw [(hval x).choose_spec, (hval y).choose_spec, h]

theorem ofEmb_q {K : Type*} [Field K] [Algebra K D] (φ : K →+* ℝ) (hF : F.Aniso)
    (hval : ∀ x, ∃ k : K, algebraMap K D k = F.h x x)
    (hnorm : ∀ c : D, c ≠ 0 → ∃ k : K, algebraMap K D k = c * F.σ c ∧ 0 < φ k)
    {x : V} {k : K} (hk : algebraMap K D k = F.h x x) : (ofEmb φ hF hval hnorm).q x = φ k :=
  congrArg φ ((algebraMap K D).injective ((hval x).choose_spec.trans hk.symm))

variable [Module.Finite D V]

theorem le_pos {A W : Submodule D V} (hle : A ≤ W) (hA : s.PosDef A) : finrank D A ≤ s.pos W :=
  le_csSup ⟨finrank D W, by rintro _ ⟨B, hB, -, rfl⟩; exact finrank_mono hB⟩ ⟨A, hle, hA, rfl⟩

theorem exists_pos (W : Submodule D V) :
    ∃ A : Submodule D V, A ≤ W ∧ s.PosDef A ∧ finrank D A = s.pos W :=
  Nat.sSup_mem (s := {n | ∃ A : Submodule D V, A ≤ W ∧ s.PosDef A ∧ finrank D A = n})
    ⟨_, ⊥, bot_le, posDef_bot, rfl⟩
    ⟨finrank D W, by rintro _ ⟨B, hB, -, rfl⟩; exact finrank_mono hB⟩

theorem pos_le (W : Submodule D V) : s.pos W ≤ finrank D W :=
  let ⟨_, h1, _, h3⟩ := s.exists_pos W; h3 ▸ finrank_mono h1

theorem pos_mono {U W : Submodule D V} (h : U ≤ W) : s.pos U ≤ s.pos W :=
  let ⟨_, h1, h2, h3⟩ := s.exists_pos U; h3 ▸ s.le_pos (h1.trans h) h2

include s in
theorem finrank_sup_orth {A B : Submodule D V} (hAB : B ≤ F.perp A) :
    finrank D ↥(A ⊔ B) = finrank D A + finrank D B := by
  have hd : Disjoint A B := Disjoint.mono_right hAB (s.aniso.nondeg A)
  have := finrank_sup_add_finrank_inf_eq A B
  rwa [hd.eq_bot, finrank_bot, add_zero] at this

/-- Sylvester's law of inertia. -/
theorem pos_eq_of_decomp {A B W : Submodule D V} (hAB : A ⊔ B = W) (horth : B ≤ F.perp A)
    (hA : s.PosDef A) (hB : s.neg.PosDef B) : s.pos W = finrank D A := by
  subst hAB
  refine le_antisymm ?_ (s.le_pos le_sup_left hA)
  obtain ⟨C, hC, hCp, e⟩ := s.exists_pos (A ⊔ B)
  rw [← e]
  have h1 := finrank_sup_add_finrank_inf_eq C B
  rw [(hCp.disjoint_neg hB).eq_bot, finrank_bot, add_zero] at h1
  have h2 := finrank_mono (sup_le hC (le_sup_right : B ≤ A ⊔ B))
  have h3 := s.finrank_sup_orth horth
  omega

theorem pos_add_negIdx (W : Submodule D V) : s.pos W + s.negIdx W = finrank D W := by
  obtain ⟨A, B, hAB, horth, hA, hB⟩ := s.exists_decomp W
  have hA' : s.neg.neg.PosDef A := fun x hx h ↦ by simpa using hA x hx h
  rw [negIdx, s.pos_eq_of_decomp hAB horth hA hB,
    s.neg.pos_eq_of_decomp (by rw [sup_comm, hAB]) (F.le_perp_comm.mp horth) hB hA',
    ← s.finrank_sup_orth horth, hAB]

theorem pos_sup {U W : Submodule D V} (h : W ≤ F.perp U) : s.pos (U ⊔ W) = s.pos U + s.pos W := by
  obtain ⟨A, B, rfl, h1, hA, hB⟩ := s.exists_decomp U
  obtain ⟨C, E, rfl, h2, hC, hE⟩ := s.exists_decomp W
  simp only [F.perp_sup, sup_le_iff, le_inf_iff] at h
  obtain ⟨⟨hCA, hEA⟩, ⟨hCB, hEB⟩⟩ := h
  rw [s.pos_eq_of_decomp rfl h1 hA hB, s.pos_eq_of_decomp rfl h2 hC hE,
    s.pos_eq_of_decomp (A := A ⊔ C) (B := B ⊔ E) (by ac_rfl)
      (by rw [F.perp_sup]; exact sup_le (le_inf h1 (F.le_perp_comm.mp hCB)) (le_inf hEA h2))
      (hA.sup hC hCA) (hB.sup hE hEB), s.finrank_sup_orth hCA]

theorem negIdx_sup {U W : Submodule D V} (h : W ≤ F.perp U) :
    s.negIdx (U ⊔ W) = s.negIdx U + s.negIdx W := s.neg.pos_sup h

theorem pos_block {A B : Submodule D V} (h : A ≤ B) : s.pos A + s.pos (F.block A B) = s.pos B := by
  rw [← s.pos_sup (W := F.block A B) inf_le_right, Form.block, (s.aniso.nondeg A).sup_inf_perp h]

theorem negIdx_block {A B : Submodule D V} (h : A ≤ B) :
    s.negIdx A + s.negIdx (F.block A B) = s.negIdx B := s.neg.pos_block h

theorem pos_span {x : V} (hx : 0 < s.q x) : s.pos (D ∙ x) = 1 := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, s.q_zero] at hx; exact lt_irrefl _ hx
  rw [s.pos_eq_of_decomp (B := ⊥) (sup_bot_eq _) bot_le (posDef_span hx) posDef_bot,
    finrank_span_singleton hx0]

theorem exists_pos_vec {W : Submodule D V} (h : 0 < s.pos W) : ∃ x ∈ W, 0 < s.q x := by
  obtain ⟨A, hA, hAp, e⟩ := s.exists_pos W
  have : A ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at e; omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff A).mp this
  exact ⟨x, hA hx, hAp x hx hx0⟩

theorem one_le_pos {W : Submodule D V} {x : V} (hx : x ∈ W) (hq : 0 < s.q x) : 1 ≤ s.pos W :=
  (s.pos_span hq).symm.le.trans (s.pos_mono ((span_singleton_le_iff_mem x W).mpr hx))

theorem pos_eq_zero_iff {W : Submodule D V} : s.pos W = 0 ↔ s.neg.PosDef W := by
  constructor
  · intro h x hx hx0
    have : ¬ 0 < s.q x := fun hq ↦ by have := s.one_le_pos hx hq; omega
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp this) (s.ne_zero x hx0))
  · intro h
    rw [s.pos_eq_of_decomp (A := ⊥) (bot_sup_eq _) (by simp) posDef_bot h, finrank_bot]

theorem pos_act {g : V ≃ₗ[D] V} (hg : g ∈ F.isom) (W : Submodule D V) :
    s.pos (Form.act g W) = s.pos W := by
  have key : ∀ {g : V ≃ₗ[D] V}, g ∈ F.isom → ∀ W, s.pos W ≤ s.pos (Form.act g W) := by
    intro g hg W
    obtain ⟨A, hA, hAp, e⟩ := s.exists_pos W
    rw [← e, ← g.finrank_map_eq A]
    refine s.le_pos (map_mono hA) ?_
    rintro _ ⟨x, hx, rfl⟩ hx0
    change 0 < s.q (g x)
    rw [s.congr _ _ (hg x x)]
    exact hAp x hx fun h ↦ hx0 (by simp [h])
  refine le_antisymm ?_ (key hg W)
  simpa [Form.act_inv_act] using key (inv_mem hg) (Form.act g W)

theorem negIdx_act {g : V ≃ₗ[D] V} (hg : g ∈ F.isom) (W : Submodule D V) :
    s.negIdx (Form.act g W) = s.negIdx W := s.neg.pos_act hg W

/-- Every pair of indices bounded by those of `W` occurs for a subspace of `W`. -/
theorem exists_le_sig (W : Submodule D V) {a b : ℕ} (ha : a ≤ s.pos W) (hb : b ≤ s.negIdx W) :
    ∃ U ≤ W, s.pos U = a ∧ s.negIdx U = b := by
  have sub : ∀ (t : Sign F) (A : Submodule D V), t.PosDef A → ∀ k ≤ finrank D A,
      ∃ U ≤ A, t.pos U = k ∧ t.negIdx U = 0 := by
    intro t A hA k
    induction k with
    | zero =>
      intro _
      have := t.pos_add_negIdx ⊥
      rw [finrank_bot] at this
      exact ⟨⊥, bot_le, by omega, by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨U, hU, h1, h2⟩ := ih (by omega)
      have hdim := t.pos_add_negIdx A
      have hbl := t.pos_block hU
      have hbl2 := t.negIdx_block hU
      have hA0 : t.negIdx A = 0 :=
        t.neg.pos_eq_zero_iff.mpr fun x hx h ↦ by simpa using hA x hx h
      obtain ⟨x, hx, hq⟩ := t.exists_pos_vec (W := F.block U A) (by omega)
      have hx0 : x ≠ 0 := fun h ↦ by rw [h, t.q_zero] at hq; exact lt_irrefl _ hq
      have hxo : D ∙ x ≤ F.perp U := ((span_singleton_le_iff_mem x _).mpr hx).trans inf_le_right
      have hxA : D ∙ x ≤ A := (span_singleton_le_iff_mem x _).mpr hx.1
      refine ⟨U ⊔ D ∙ x, sup_le hU hxA, by rw [t.pos_sup hxo, h1, t.pos_span hq], ?_⟩
      have := t.pos_add_negIdx (D ∙ x)
      rw [t.pos_span hq, finrank_span_singleton hx0] at this
      rw [t.negIdx_sup hxo, h2, Nat.add_eq_left.mp this]
  obtain ⟨A, B, hAB, horth, hA, hB⟩ := s.exists_decomp W
  have hA' : s.neg.neg.PosDef A := fun x hx h ↦ by simpa using hA x hx h
  have e1 := s.pos_eq_of_decomp hAB horth hA hB
  have e2 : s.negIdx W = finrank D B :=
    s.neg.pos_eq_of_decomp (by rw [sup_comm, hAB]) (F.le_perp_comm.mp horth) hB hA'
  obtain ⟨U, hU, u1, u2⟩ := sub s A hA a (e1 ▸ ha)
  obtain ⟨U', hU', v1, v2⟩ := sub s.neg B hB b (e2 ▸ hb)
  have ho : U' ≤ F.perp U := hU'.trans (horth.trans (F.perp_anti hU))
  have v2' : s.pos U' = 0 := by
    have := s.pos_add_negIdx U'
    have := s.neg.pos_add_negIdx U'
    change s.neg.pos U' + _ = _ at *
    unfold negIdx at *; omega
  refine ⟨U ⊔ U', sup_le (hU.trans (le_sup_left.trans hAB.le)) (hU'.trans (le_sup_right.trans hAB.le)),
    by rw [s.pos_sup ho]; omega, by rw [s.negIdx_sup ho]; unfold negIdx at *; omega⟩

end Sign

end FormTheory
