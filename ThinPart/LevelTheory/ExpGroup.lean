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

public import ThinPart.LevelTheory.EC.Res
public import ThinPart.LevelTheory.GoodPlace

@[expose] public section

set_option linter.all false

/-!
# The filtered group attached to a Lie lattice in a filtered algebra

`Embed S V` compares a filtered Lie lattice `S`, whose bracket is the commutator of an
associative algebra `A`, with a filtration `V` of `A` controlling denominators. The
exponentials of `S.L j` modulo `V.F K` form a group `E.Q K j`, and every group `Γ` between
`E.Q K j₀` and the common normalizer of the `E.Q K j` carries a `FiltGroup` structure.
-/

namespace LevelTheory

open EC EC.Filt

noncomputable section

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [Algebra ℚ A]

/-- An `F`-subspace of `A` as a `ℚ`-subspace. -/
def ratSub (g : Submodule F A) : Submodule ℚ A where
  carrier := g
  add_mem' := g.add_mem
  zero_mem' := g.zero_mem
  smul_mem' q x hx := by
    rcases subsingleton_or_nontrivial A with _ | _
    · rw [Subsingleton.elim (q • x) 0]; exact g.zero_mem
    have := algebraRat.charZero A; have := (algebraMap F A).charZero
    have : q • x = (q : F) • x := by
      rw [Algebra.smul_def q x, Algebra.smul_def (q : F) x,
        RingHom.ext_rat (algebraMap ℚ A) ((algebraMap F A).comp (Rat.castHom F))]; rfl
    rw [this]; exact g.smul_mem _ hx

/-- Comparison of a Lie lattice with an ambient filtration. -/
structure Embed (S : FiltLie F A) (V : Filt A) where
  /-- The Lie algebra spanned by the lattice. -/
  g : Submodule F A
  lie : ∀ x ∈ g, ∀ y ∈ g, x * y - y * x ∈ g
  le_g : ∀ i, ∀ x ∈ S.L i, x ∈ g
  br_eq : ∀ x y, S.br x y = x * y - y * x
  j₀ : ℕ
  κ₁ : ℕ
  κ₁_le : κ₁ ≤ S.κ
  κ₁_le_j₀ : κ₁ ≤ j₀
  /-- `S.L i ⊆ V.F (up i)`. -/
  up : ℤ → ℤ
  up_ge : ∀ {i}, (j₀ : ℤ) ≤ i → 2 ≤ up i
  up_mem : ∀ {i x}, (j₀ : ℤ) ≤ i → x ∈ S.L i → x ∈ V.F (up i)
  down₂ : ∀ {i j z}, (j₀ : ℤ) ≤ i → (j₀ : ℤ) ≤ j → z ∈ g → z ∈ V.F (up i + up j - 2) →
    z ∈ S.L (i + j - κ₁)
  down₃ : ∀ {i j z}, (j₀ : ℤ) ≤ i → (j₀ : ℤ) ≤ j → z ∈ g → z ∈ V.F (up i + up i + up j - 4) →
    z ∈ S.L (2 * i + j - S.κ)
  /-- The depth of the quotient. -/
  K : ℕ
  hK : 3 ≤ K
  cofinal : ∃ j : ℕ, j₀ ≤ j ∧ (K : ℤ) ≤ up j

namespace Embed

variable {S : FiltLie F A} {V : Filt A} (E : Embed S V) {i j : ℤ} {x y z : A}

theorem hK2 : 2 ≤ E.K := le_trans (by decide) E.hK

theorem mem2 (hi : E.j₀ ≤ i) (hx : x ∈ S.L i) : x ∈ V.F 2 := V.le (E.up_mem hi hx) (E.up_ge hi)

theorem lmul_g (hx : x ∈ E.g) (hy : y ∈ E.g) : lmul E.K x y ∈ E.g :=
  lmul_mem_lie (L := ratSub E.g) E.lie E.K hx hy

theorem lad_g (hx : x ∈ E.g) (hy : y ∈ E.g) : lad E.K x y ∈ E.g :=
  lad_mem_lie (L := ratSub E.g) E.lie E.K hx hy

theorem lmul_sub (hi : E.j₀ ≤ i) (hj : E.j₀ ≤ j) (hx : x ∈ S.L i)
    (hy : y ∈ S.L j) : lmul E.K x y - (x + y) ∈ S.L (i + j - E.κ₁) :=
  E.down₂ hi hj (sub_mem (E.lmul_g (E.le_g _ _ hx) (E.le_g _ _ hy))
    (add_mem (E.le_g _ _ hx) (E.le_g _ _ hy)))
    (Filt.lmul_sub E.hK2 (E.up_ge hi) (E.up_ge hj) (E.up_mem hi hx) (E.up_mem hj hy))

theorem lmul_mem (hi : E.j₀ ≤ i) (hx : x ∈ S.L i) (hy : y ∈ S.L i) :
    lmul E.K x y ∈ S.L i := by
  have := E.κ₁_le_j₀
  simpa using add_mem (S.anti (show i ≤ i + i - E.κ₁ by omega) (E.lmul_sub hi hi hx hy))
    (add_mem hx hy)

theorem lad_sub (hi : E.j₀ ≤ i) (hj : E.j₀ ≤ j) (hx : x ∈ S.L i)
    (hy : y ∈ S.L j) : lad E.K x y - y ∈ S.L (i + j - E.κ₁) :=
  E.down₂ hi hj (sub_mem (E.lad_g (E.le_g _ _ hx) (E.le_g _ _ hy)) (E.le_g _ _ hy))
    (Filt.lad_sub E.hK2 (E.up_ge hi) (E.up_mem hi hx) (E.up_mem hj hy))

theorem lad_rem (hi : E.j₀ ≤ i) (hj : E.j₀ ≤ j) (hx : x ∈ S.L i)
    (hy : y ∈ S.L j) : lad E.K x y - y - S.br x y ∈ S.L (2 * i + j - S.κ) := by
  rw [E.br_eq]
  have hx' := E.le_g _ _ hx
  have hy' := E.le_g _ _ hy
  exact E.down₃ hi hj (sub_mem (sub_mem (E.lad_g hx' hy') hy') (E.lie _ hx' _ hy'))
    (Filt.lad_rem E.hK (E.up_ge hi) (E.up_mem hi hx) (E.up_mem hj hy))


/-- The exponential, read in `V.Res E.K`. -/
abbrev ex (x : A) : V.Res E.K := Res.exp E.hK2 x

theorem ex_zero : E.ex 0 = 1 := Res.exp_zero E.hK2

theorem ex_neg (hi : E.j₀ ≤ i) (hx : x ∈ S.L i) : E.ex (-x) = (E.ex x)⁻¹ :=
  Res.exp_neg E.hK2 (E.mem2 hi hx)

theorem ex_lmul (hi : E.j₀ ≤ i) (hj : E.j₀ ≤ j) (hx : x ∈ S.L i) (hy : y ∈ S.L j) :
    E.ex (lmul E.K x y) = E.ex x * E.ex y :=
  Res.exp_lmul E.hK2 (E.mem2 hi hx) (E.mem2 hj hy)

theorem ex_lad (hi : E.j₀ ≤ i) (hj : E.j₀ ≤ j) (hx : x ∈ S.L i) (hy : y ∈ S.L j) :
    E.ex (lad E.K x y) = E.ex x * E.ex y * (E.ex x)⁻¹ :=
  Res.exp_lad E.hK2 (E.mem2 hi hx) (E.mem2 hj hy)

/-- The group of exponentials of `S.L (max j j₀)` modulo `V.F E.K`. -/
def Q (j : ℤ) : Subgroup (V.Res E.K) where
  carrier := {r | ∃ x ∈ S.L (max j E.j₀), E.ex x = r}
  one_mem' := ⟨0, zero_mem _, E.ex_zero⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, E.lmul_mem (le_max_right _ _) hx hy,
      E.ex_lmul (le_max_right _ _) (le_max_right _ _) hx hy⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, neg_mem hx, E.ex_neg (le_max_right _ _) hx⟩

theorem mem_Q (hj : E.j₀ ≤ j) {r : V.Res E.K} : r ∈ E.Q j ↔ ∃ x ∈ S.L j, E.ex x = r := by
  change (∃ x ∈ S.L (max j E.j₀), _) ↔ _
  rw [max_eq_left hj]

theorem ex_mem (hj : E.j₀ ≤ j) (hx : x ∈ S.L j) : E.ex x ∈ E.Q j :=
  (E.mem_Q hj).2 ⟨x, hx, rfl⟩

theorem Q_anti : Antitone (E.Q) := fun _ _ h _ ⟨x, hx, e⟩ =>
  ⟨x, S.anti (max_le_max h le_rfl) hx, e⟩

/-- `(exp y)⁻¹ exp x` lies in `Q j` when `x - y ∈ L j` and `j ≤ 2i - κ₁`. -/
theorem ex_sub_mem (hi : E.j₀ ≤ i) (hij : i ≤ j) (hj : j ≤ 2 * i - E.κ₁) (hx : x ∈ S.L i)
    (hy : y ∈ S.L i) (h : x - y ∈ S.L j) : (E.ex y)⁻¹ * E.ex x ∈ E.Q j := by
  rw [← E.ex_neg hi hy, ← E.ex_lmul hi hi (neg_mem hy) hx]
  refine E.ex_mem (hi.trans hij) ?_
  have := add_mem (S.anti (show j ≤ i + i - E.κ₁ by omega)
    (E.lmul_sub hi hi (neg_mem hy) hx)) h
  convert this using 1; abel

/-- The common normalizer of the groups `Q j`. -/
def nrm : Subgroup (V.Res E.K) := ⨅ j : ℤ, Subgroup.normalizer (E.Q j : Set (V.Res E.K))

theorem mem_nrm {r : V.Res E.K} : r ∈ E.nrm ↔ ∀ j q, q ∈ E.Q j ↔ r * q * r⁻¹ ∈ E.Q j := by
  simp only [nrm, Subgroup.mem_iInf, Subgroup.mem_normalizer_iff]

theorem Q_le_nrm : E.Q E.j₀ ≤ E.nrm := by
  have key : ∀ r ∈ E.Q E.j₀, ∀ j q, q ∈ E.Q j → r * q * r⁻¹ ∈ E.Q j := by
    intro r hr j q hq
    obtain ⟨z, hz, rfl⟩ := (E.mem_Q le_rfl).1 hr
    obtain ⟨x, hx, rfl⟩ := hq
    have hj : (E.j₀ : ℤ) ≤ max j E.j₀ := le_max_right _ _
    have := E.κ₁_le_j₀
    refine ⟨lad E.K z x, ?_, E.ex_lad le_rfl hj hz hx⟩
    simpa using add_mem (S.anti (show max j E.j₀ ≤ E.j₀ + max j E.j₀ - E.κ₁ by omega)
      (E.lad_sub le_rfl hj hz hx)) hx
  intro r hr
  refine (E.mem_nrm).2 fun j q => ⟨key r hr j q, fun h => ?_⟩
  simpa [mul_assoc] using key r⁻¹ (inv_mem hr) j _ h

/-- An element of `Res E.K` whose conjugation preserves every `L j` modulo `V.F E.K` normalizes
every `Q j`. -/
theorem mem_nrm_of_stab {r : V.Res E.K}
    (h : ∀ s ∈ ({r, r⁻¹} : Set (V.Res E.K)), ∀ j : ℤ, E.j₀ ≤ j → ∀ x ∈ S.L j,
      ∃ y ∈ S.L j, s.val * x - y * s.val ∈ V.F E.K) : r ∈ E.nrm := by
  have key : ∀ s ∈ ({r, r⁻¹} : Set (V.Res E.K)), ∀ j q, q ∈ E.Q j →
      s * q * s⁻¹ ∈ E.Q j := by
    rintro s hs j _ ⟨x, hx, rfl⟩
    have hj : (E.j₀ : ℤ) ≤ max j E.j₀ := le_max_right _ _
    obtain ⟨y, hy, e⟩ := h s hs _ hj x hx
    exact ⟨y, hy, (Res.exp_intertwine E.hK2 (E.mem2 hj hx) (E.mem2 hj hy) e).symm⟩
  refine (E.mem_nrm).2 fun j q => ⟨key r (by simp) j q, fun h => ?_⟩
  simpa [mul_assoc] using key r⁻¹ (by simp) j _ h

variable {Γ : Subgroup (V.Res E.K)} (hΓ : E.Q E.j₀ ≤ Γ) (hΓ' : Γ ≤ E.nrm)

open scoped Classical in
/-- The exponential with values in `Γ`. -/
def exΓ (x : A) : Γ := if hx : x ∈ S.L E.j₀ then ⟨E.ex x, hΓ (E.ex_mem le_rfl hx)⟩ else 1

theorem coe_exΓ (hi : E.j₀ ≤ i) (hx : x ∈ S.L i) : (E.exΓ hΓ x : V.Res E.K) = E.ex x := by
  rw [exΓ, dite_eq_left (S.anti hi hx)]

/-- **The filtered group of a Lie lattice.** -/
def filtGroup : FiltGroup S Γ where
  j₀ := E.j₀
  Q j := (E.Q j).subgroupOf Γ
  normal j := ⟨fun q hq r => (E.mem_nrm).1 (hΓ' r.2) j q |>.1 hq⟩
  anti _ _ h := Subgroup.comap_mono (E.Q_anti h)
  exp := E.exΓ hΓ
  exp_mem hj hx := by
    rw [Subgroup.mem_subgroupOf, E.coe_exΓ hΓ hj hx]; exact E.ex_mem hj hx
  surj {j r} hj hr := by
    obtain ⟨x, hx, e⟩ := (E.mem_Q hj).1 hr
    exact ⟨x, hx, Subtype.ext ((E.coe_exΓ hΓ hj hx).trans e)⟩
  κ₁ := E.κ₁
  κ₁_le := E.κ₁_le
  exp_add {i j x y} hi hij hj hx hy := by
    rw [Subgroup.mem_subgroupOf]
    push_cast
    rw [E.coe_exΓ hΓ hi hx, E.coe_exΓ hΓ hi hy, E.coe_exΓ hΓ hi (add_mem hx hy),
      ← E.ex_lmul hi hi hx hy]
    exact E.ex_sub_mem hi hij hj (E.lmul_mem hi hx hy) (add_mem hx hy)
      (S.anti (by omega) (E.lmul_sub hi hi hx hy))
  exp_sub {i x y} hi hx hy := by
    have := E.κ₁_le
    refine ⟨lmul E.K (-y) x, ?_, Subtype.ext ?_⟩
    · convert S.anti (show 2 * i - S.κ ≤ i + i - E.κ₁ by omega)
        (E.lmul_sub hi hi (neg_mem hy) hx) using 2
      abel
    · push_cast
      rw [E.coe_exΓ hΓ hi hx, E.coe_exΓ hΓ hi hy,
        E.coe_exΓ hΓ hi (E.lmul_mem hi (neg_mem hy) hx),
        E.ex_lmul hi hi (neg_mem hy) hx, E.ex_neg hi hy]
  exp_ad {i j z x} hi hj hz hx := by
    have := E.κ₁_le_j₀
    have hm : lad E.K z x ∈ S.L j := by
      simpa using add_mem (S.anti (show j ≤ i + j - E.κ₁ by omega) (E.lad_sub hi hj hz hx)) hx
    refine ⟨lad E.K z x, E.lad_rem hi hj hz hx, Subtype.ext ?_⟩
    push_cast
    rw [E.coe_exΓ hΓ hi hz, E.coe_exΓ hΓ hj hx, E.coe_exΓ hΓ hj hm,
      E.ex_lad hi hj hz hx]
  bot := by
    obtain ⟨j, h0, hj⟩ := E.cofinal
    refine ⟨j, eq_bot_iff.2 fun r hr => ?_⟩
    have h0 : (E.j₀ : ℤ) ≤ j := by exact_mod_cast h0
    obtain ⟨x, hx, e⟩ := (E.mem_Q h0).1 hr
    rw [Subgroup.mem_bot]
    refine Subtype.ext ?_
    change (r : V.Res E.K) = 1
    rw [← show E.ex x = r from e, ← E.ex_zero]
    refine (Res.exp_eq_iff E.hK2 (E.mem2 h0 hx) (zero_mem _)).2 ?_
    rw [sub_zero]
    exact V.le (E.up_mem h0 hx) hj

end Embed

end

end LevelTheory
