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

public import ThinPart.GapTheory.SelfAdj
public import ThinPart.GapTheory.Density
public import ThinPart.GapTheory.Effective

@[expose] public section

set_option linter.all false

/-!
# The gap for envelopes (substitute for Lemma 2.1(4) and Lemma 2.7)

Let `τ` be a representation of `G` derived from `ρ`, with derivative `D` on a Lie algebra
`L = lieSpan C.A`.  Envelopes of subsets of `Γ` are taken in an algebra `B` over a field `F`
and mapped to real matrices by a ring homomorphism `φ`.  To an envelope we attach the real span
of its image, on which `G` acts by conjugation.

If this real span `W` is stable under `D(L)`, the set `I = {X ∈ L | D X ∈ W}` is an ideal of
`L` containing `g X g⁻¹ - X` for every `g` in the generating set.  When every nontrivial
element of `Γ` acts nontrivially on each simple factor of `L`, this forces `I = L`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Submodule MeasureTheory Set
open scoped ENNReal

variable {G n m ι : Type*} [Group G] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype ι]

/-! ### Real spans of images -/

section RSpan

variable {F B : Type*} [Field F] [Ring B] [Algebra F B] (φ : B →+* Matrix m m ℝ)

/-- The real span of the image of a subspace. -/
def rspan (W : Submodule F B) : Submodule ℝ (Matrix m m ℝ) := span ℝ (φ '' W)

variable {φ}

theorem mem_rspan {W : Submodule F B} {b : B} (h : b ∈ W) : φ b ∈ rspan φ W :=
  subset_span ⟨b, h, rfl⟩

theorem rspan_le {W : Submodule F B} {V : Submodule ℝ (Matrix m m ℝ)}
    (h : ∀ b ∈ W, φ b ∈ V) : rspan φ W ≤ V := by
  rw [rspan, span_le]; rintro _ ⟨b, hb, rfl⟩; exact h b hb

theorem mul_mem_rspan {W : Submodule F B} (hmul : ∀ a ∈ W, ∀ b ∈ W, a * b ∈ W)
    {x y : Matrix m m ℝ} (hx : x ∈ rspan φ W) (hy : y ∈ rspan φ W) : x * y ∈ rspan φ W := by
  have : rspan φ W * rspan φ W ≤ rspan φ W := by
    rw [rspan, span_mul_span, span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    change φ a * φ b ∈ rspan φ W
    rw [← map_mul]; exact mem_rspan (hmul a ha b hb)
  exact this (mul_mem_mul hx hy)

/-- A criterion for descent of membership: every `F`-linear form vanishing on `W` is detected
by a real subspace containing `φ(W)`. -/
theorem mem_of_mem_rspan {W : Submodule F B} {b : B}
    (h : ∀ ℓ : B →ₗ[F] F, (∀ a ∈ W, ℓ a = 0) → ℓ b ≠ 0 →
      ∃ V : Submodule ℝ (Matrix m m ℝ), (∀ a ∈ W, φ a ∈ V) ∧ φ b ∉ V)
    (hb : φ b ∈ rspan φ W) : b ∈ W := by
  by_contra hn
  obtain ⟨ℓ, hℓ, hW⟩ := exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨V, hV, hV'⟩ := h ℓ (fun a ha => by
    have : ℓ a ∈ W.map ℓ := ⟨a, ha, rfl⟩
    rwa [hW, mem_bot] at this) hℓ
  exact hV' (rspan_le hV hb)

end RSpan

/-! ### Descent along a field embedding -/

section Descent

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ E]

/-- Expansion of a linear form on matrices. -/
theorem form_eq_sum (ℓ : Matrix n n F →ₗ[F] F) :
    ∀ X : Matrix n n F, ℓ X = ∑ i, ∑ k, ℓ (Matrix.single i k 1) * X i k := by
  intro X
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

/-- Descent along an embedding `e : F → E` into a real algebra `E` (typically `ℝ` or `ℂ`),
followed by an injective real-linear realization `ψ` of matrices over `E`. -/
theorem mem_of_mem_rspan_map (e : F →+* E) (ψ : Matrix n n E →ₗ[ℝ] Matrix m m ℝ)
    (hψ : Function.Injective ψ) {φ : Matrix n n F →+* Matrix m m ℝ}
    (hφ : ∀ X, φ X = ψ (X.map e)) {W : Submodule F (Matrix n n F)} {b : Matrix n n F}
    (hb : φ b ∈ rspan φ W) : b ∈ W := by
  refine mem_of_mem_rspan (fun ℓ hℓ hb0 => ?_) hb
  let ℓ' : Matrix n n E →ₗ[ℝ] E :=
    { toFun := fun X => ∑ i, ∑ k, e (ℓ (Matrix.single i k 1)) * X i k
      map_add' := fun X Y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c X => by simp [Finset.smul_sum] }
  have hℓ' : ∀ X, ℓ' (X.map e) = e (ℓ X) := fun X => by
    rw [form_eq_sum ℓ X]; simp [ℓ']
  refine ⟨(LinearMap.ker ℓ').map ψ, fun a ha => ⟨a.map e, ?_, (hφ a).symm⟩, ?_⟩
  · change ℓ' _ = 0; rw [hℓ', hℓ a ha, map_zero]
  · rintro ⟨X, hX, hXe⟩
    rw [hφ] at hXe
    obtain rfl := hψ hXe
    have : ℓ' (b.map e) = 0 := hX
    rw [hℓ'] at this
    exact hb0 ((map_eq_zero e).1 this)

end Descent

/-! ### Irreducibility -/

/-- Every ideal of `L` modulo which a nontrivial element of `Γ` acts trivially is all of `L`. -/
def IrredAct {Γ : Type*} [Group Γ] (ρ : G →* Matrix n n ℝ) (L : Submodule ℝ (Matrix n n ℝ))
    (j : Γ →* G) : Prop :=
  ∀ g : Γ, g ≠ 1 → ∀ I, IsIdeal L I → (∀ X ∈ L, conjLin ρ (j g) X - X ∈ I) → L ≤ I

/-- A simple Lie algebra of matrices. -/
def IsSimpleL (L : Submodule ℝ (Matrix n n ℝ)) : Prop :=
  ∀ I, IsIdeal L I → I = ⊥ ∨ I = L

theorem irredAct_of_simple {Γ : Type*} [Group Γ] {ρ : G →* Matrix n n ℝ}
    {L : Submodule ℝ (Matrix n n ℝ)} {j : Γ →* G} (hs : IsSimpleL L)
    (hfaith : ∀ g, g ≠ 1 → ∃ X ∈ L, conjLin ρ (j g) X ≠ X) : IrredAct ρ L j := by
  intro g hg I hI hmov
  rcases hs I hI with rfl | rfl
  · obtain ⟨X, hX, hne⟩ := hfaith g hg
    exact absurd (sub_eq_zero.1 ((mem_bot ℝ).1 (hmov X hX))) hne
  · exact le_rfl

/-- The case of a sum of simple ideals, each preserved and moved by every nontrivial element
of `Γ`. -/
theorem irredAct_of_factors {Γ α : Type*} [Group Γ] {ρ : G →* Matrix n n ℝ}
    {L : Submodule ℝ (Matrix n n ℝ)} {j : Γ →* G} (P : α → Submodule ℝ (Matrix n n ℝ))
    (hsup : ⨆ a, P a = L) (hP : ∀ a, IsIdeal L (P a)) (hs : ∀ a, IsSimpleL (P a))
    (hstab : ∀ g a, ∀ X ∈ P a, conjLin ρ (j g) X ∈ P a)
    (hfaith : ∀ g, g ≠ 1 → ∀ a, ∃ X ∈ P a, conjLin ρ (j g) X ≠ X) : IrredAct ρ L j := by
  intro g hg I hI hmov
  rw [← hsup]
  refine iSup_le fun a => ?_
  have hid : IsIdeal (P a) (I ⊓ P a) :=
    ⟨inf_le_right, fun X hX Y hY => ⟨hI.2 X ((hP a).1 hX) Y hY.1, (hP a).2 X ((hP a).1 hX) Y hY.2⟩⟩
  rcases hs a _ hid with h0 | h1
  · obtain ⟨X, hX, hne⟩ := hfaith g hg a
    have : conjLin ρ (j g) X - X ∈ I ⊓ P a :=
      ⟨hmov X ((hP a).1 hX), sub_mem (hstab g a X hX) hX⟩
    rw [h0, mem_bot, sub_eq_zero] at this
    exact absurd this hne
  · exact inf_le_left.trans' h1.ge

/-! ### The core argument -/

variable {ρ : G →* Matrix n n ℝ} {τ : G →* Matrix m m ℝ}

/-- The associative algebra generated by `D(L)`. -/
def genAlg (T : Transport ρ τ) (L : Submodule ℝ (Matrix n n ℝ)) : Subalgebra ℝ (Matrix m m ℝ) :=
  Algebra.adjoin ℝ (T.D '' L)

/-- `genAlg` contains the closure of the monoid generated by exponentials of `D(L)`. -/
theorem mem_genAlg_of_generated (T : Transport ρ τ) {L : Submodule ℝ (Matrix n n ℝ)} {g : G}
    (h : τ g ∈ closure (Submonoid.closure (NormedSpace.exp '' (T.D '' L)) : Set (Matrix m m ℝ))) :
    τ g ∈ genAlg T L := by
  refine closure_minimal (t := (genAlg T L : Set (Matrix m m ℝ))) ?_
    (genAlg T L).toSubmodule.isClosed_of_finiteDimensional h
  intro M hM
  induction hM using Submonoid.closure_induction with
  | mem M hM =>
    obtain ⟨_, ⟨X, hX, rfl⟩, rfl⟩ := hM
    exact mexp_mem LinearMap.id (genAlg T L).toSubmodule fun k =>
      pow_mem (Algebra.subset_adjoin ⟨X, hX, rfl⟩ : T.D X ∈ genAlg T L) k
  | one => exact one_mem (genAlg T L)
  | mul a b _ _ ha hb => exact mul_mem (show a ∈ genAlg T L from ha) hb

/-- If a unital subalgebra `W` is stable under `D(L)` and contains `τ g` and its inverse for
some `g ≠ 1`, then `W` contains `D(L)`. -/
theorem image_le_of_stable {Γ : Type*} [Group Γ] (T : Transport ρ τ)
    {L : Submodule ℝ (Matrix n n ℝ)} {j : Γ →* G} (hirr : IrredAct ρ L j)
    (hL : ∀ X ∈ L, ∀ Y ∈ L, brk X Y ∈ L)
    (hconj : ∀ g, ∀ X ∈ L, conjLin ρ g X ∈ L) {W : Submodule ℝ (Matrix m m ℝ)}
    (hmul : ∀ a ∈ W, ∀ b ∈ W, a * b ∈ W) (hst : ∀ X ∈ L, ∀ Y ∈ W, brk (T.D X) Y ∈ W)
    {g : Γ} (hg : g ≠ 1) (hgW : τ (j g) ∈ W) (hgW' : τ (j g)⁻¹ ∈ W) :
    ∀ X ∈ L, T.D X ∈ W := by
  have hid : IsIdeal L (L ⊓ W.comap T.D) := by
    refine ⟨inf_le_left, fun X hX Y hY => ⟨hL X hX Y hY.1, ?_⟩⟩
    change T.D _ ∈ W
    rw [T.map_brk]; exact hst X hX _ hY.2
  refine fun X hX => (hirr g hg _ hid (fun X hX => ⟨sub_mem (hconj _ X hX) hX, ?_⟩) hX).2
  change T.D _ ∈ W
  rw [map_sub, ← T.conjLin_eq', conjLin_apply]
  have e : τ (j g) * T.D X * τ (j g)⁻¹ - T.D X = -(brk (T.D X) (τ (j g)) * τ (j g)⁻¹) := by
    rw [brk, sub_mul, mul_assoc (T.D X), rep_mul_inv, mul_one, neg_sub]
  rw [e]; exact neg_mem (hmul _ (hst X hX _ hgW) _ hgW')

theorem stable_of_not_moves (C : CartanFam ι ρ) (T : Transport ρ τ)
    {W : Submodule ℝ (Matrix m m ℝ)} (h : ¬ (C.map ((Transport.conj τ).comp T)).Moves (flatSub W))
    {X : Matrix n n ℝ} (hX : X ∈ lieSpan C.A) : ∀ Y ∈ W, brk (T.D X) Y ∈ W :=
  pres_adMat_iff.1 ((C.map ((Transport.conj τ).comp T)).pres_of_not_moves h
    (map_mem_lieSpan _ ((Transport.conj τ).comp T).map_brk hX))

/-! ### The bridge -/

variable {F Γ B : Type*} [Field F] [Group Γ] [Ring B] [Algebra F B]

/-- Data relating envelopes over `F` to a derived real representation. -/
structure EnvBridge (C : CartanFam ι ρ) (T : Transport ρ τ) (j : Γ →* G) (σ : Γ →* B)
    (F : Type*) [Field F] [Algebra F B] where
  φ : B →+* Matrix m m ℝ
  compat : ∀ g, φ (σ g) = τ (j g)
  brk_mem : ∀ X ∈ lieSpan C.A, ∀ Y ∈ lieSpan C.A, brk X Y ∈ lieSpan C.A
  conj_mem : ∀ g, ∀ X ∈ lieSpan C.A, conjLin ρ g X ∈ lieSpan C.A
  irred : IrredAct ρ (lieSpan C.A) j
  gen : ∀ g, τ (j g) ∈ genAlg T (lieSpan C.A)
  /-- Descent: an envelope whose real span contains `τ(Γ)` is full. -/
  descend : ∀ S : Set Γ, (∀ g, τ (j g) ∈ rspan φ (env F σ S)) → env F σ S = envTop F σ

/-- The Cartan family acting by conjugation on matrices of the derived representation. -/
noncomputable def CartanFam.adj (C : CartanFam ι ρ) (T : Transport ρ τ) : CartanFam ι (conjRep τ) :=
  C.map ((Transport.conj τ).comp T)

namespace EnvBridge

variable {C : CartanFam ι ρ} {T : Transport ρ τ} {j : Γ →* G} {σ : Γ →* B}
  (E : EnvBridge C T j σ F)

/-- The subspace attached to a label. -/
def sub (z : Label F σ) : Submodule ℝ (m × m → ℝ) := flatSub (rspan E.φ z.val)

theorem conj_mem_rspan (g : Γ) {z : Label F σ} {X : Matrix m m ℝ} (hX : X ∈ rspan E.φ z.val) :
    conjLin τ (j g) X ∈ rspan E.φ (g • z).val := by
  refine (rspan_le (V := (rspan E.φ (g • z).val).comap (conjLin τ (j g))) fun b hb => ?_) hX
  change conjLin τ (j g) (E.φ b) ∈ rspan E.φ (g • z).val
  rw [conjLin_apply, ← map_inv, ← E.compat, ← E.compat, ← map_mul, ← map_mul]
  refine mem_rspan (Label.mem_smul.2 ?_)
  rwa [conj_conj]

theorem carries (g : Γ) (z : Label F σ) : Carries (conjRep τ) (j g) (E.sub z) (E.sub (g • z)) := by
  refine carries_conjRep_iff.2 fun Y => ⟨fun h => ?_, E.conj_mem_rspan g⟩
  have := E.conj_mem_rspan g⁻¹ h
  rwa [inv_smul_smul, map_inv, conjLin_apply, conjLin_apply, inv_inv, conj_conj] at this

theorem moves {J : ℕ} {hJ : Module.finrank F (envTop F σ) ≤ J} [FiniteDimensional F B]
    {z : Label F σ} (hz : (envelopes σ J hJ).Proper z) : (C.adj T).Moves (E.sub z) := by
  obtain ⟨hne, S, -, -, hinv, ⟨g, hgS, hg⟩, rfl⟩ := hz
  by_contra hm
  refine hne (envelopes_env_eq_top.2 (E.descend S fun h => ?_))
  set W := rspan E.φ (env F σ S)
  have hmul : ∀ a ∈ W, ∀ b ∈ W, a * b ∈ W := fun a ha b hb =>
    mul_mem_rspan (fun _ ha _ hb => mul_mem_env ha hb) ha hb
  have hmem : ∀ x ∈ S, τ (j x) ∈ W := fun x hx => E.compat x ▸ mem_rspan (mem_env_of_mem hx)
  have himg := image_le_of_stable T E.irred E.brk_mem E.conj_mem hmul
    (fun X hX => stable_of_not_moves C T hm hX) hg (hmem g hgS)
    (by rw [← map_inv]; exact hmem _ (hinv g hgS))
  let A : Subalgebra ℝ (Matrix m m ℝ) :=
    { carrier := W
      mul_mem' := fun ha hb => hmul _ ha _ hb
      add_mem' := add_mem
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact smul_mem _ r (by simpa using mem_rspan (φ := E.φ) (one_mem_env (F := F) (ρ := σ) (S := S))) }
  have : genAlg T (lieSpan C.A) ≤ A := Algebra.adjoin_le (by rintro _ ⟨X, hX, rfl⟩; exact himg X hX)
  exact this (E.gen h)

end EnvBridge

/-- Descent holds when `φ` reflects membership in envelopes. -/
theorem descend_of_reflect {j : Γ →* G} {σ : Γ →* B} {φ : B →+* Matrix m m ℝ}
    (hc : ∀ g, φ (σ g) = τ (j g))
    (hr : ∀ (S : Set Γ) g, φ (σ g) ∈ rspan φ (env F σ S) → σ g ∈ env F σ S) :
    ∀ S : Set Γ, (∀ g, τ (j g) ∈ rspan φ (env F σ S)) → env F σ S = envTop F σ := by
  intro S h
  refine le_antisymm env_le_envTop (span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  exact hr S g (by rw [hc]; exact h g)

end GapTheory
