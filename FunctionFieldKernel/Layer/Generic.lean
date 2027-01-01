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

public import FunctionFieldKernel.Layer.Topology

/-!
# The nonabelian layer over an abstract adelic group

`A` is a group with direct factors `G v` indexed by a type `V` of places, and `θ : E →* A`
is an open continuous surjection with compact kernel. From a nontrivial topologically
perfect kernel we build a nonabelian layer and a set `Q` of places at which the stabilizer
of the base factor splits.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace NonabelianLayer

open scoped Topology

/-- The factors of an adelic group. -/
structure AdelicFactors (A V : Type) (G : V → Type) [Group A] [∀ v, Group (G v)] where
  comp : ∀ v, A →* G v
  incl : ∀ v, G v →* A
  comp_incl : ∀ v g, comp v (incl v g) = g
  comp_incl_ne : ∀ v w, w ≠ v → ∀ g, comp w (incl v g) = 1
  ext : ∀ x y : A, (∀ v, comp v x = comp v y) → x = y

namespace AdelicFactors

variable {A V : Type} {G : V → Type} [Group A] [∀ v, Group (G v)] (F : AdelicFactors A V G)

theorem conj_incl (v : V) (x : A) (g : G v) :
    x * F.incl v g * x⁻¹ = F.incl v (F.comp v x * g * (F.comp v x)⁻¹) := by
  refine F.ext _ _ fun w => ?_
  by_cases h : w = v
  · subst h; simp [F.comp_incl]
  · simp [F.comp_incl_ne v w h]

theorem normal_range (v : V) : (F.incl v).range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨g, rfl⟩ x
  exact ⟨_, (F.conj_incl v x g).symm⟩

theorem incl_injective (v : V) : Function.Injective (F.incl v) :=
  Function.LeftInverse.injective (F.comp_incl v)

theorem range_le_iff {v : V} {St : Subgroup A} :
    (F.incl v).range ≤ St ↔ ∀ g, F.incl v g ∈ St :=
  ⟨fun h g => h ⟨g, rfl⟩, by rintro h _ ⟨g, rfl⟩; exact h g⟩

/-- The splitting of a subgroup of `A` at one place. -/
theorem mem_iff_split {v : V} {K : Subgroup (G v)} {St : Subgroup A}
    (hmax : ∀ H : Subgroup (G v), K ≤ H → H = K ∨ H = ⊤)
    (hnorm : ∀ N : Subgroup (G v), N.Normal → K ≤ N → N = ⊤)
    (hK : ∀ g ∈ K, F.incl v g ∈ St) (hmov : ¬ (F.incl v).range ≤ St) (x : A) :
    x ∈ St ↔ F.comp v x ∈ K ∧ x * (F.incl v (F.comp v x))⁻¹ ∈ St := by
  have hKp : K ≤ St.map (F.comp v) := fun k hk => ⟨_, hK k hk, F.comp_incl v k⟩
  have hp : x ∈ St → F.comp v x ∈ K := by
    intro hx
    rcases hmax _ hKp with h | h
    · rw [← h]; exact ⟨x, hx, rfl⟩
    · exfalso
      have hN : (St.comap (F.incl v)).Normal := ⟨fun n hn q => by
        obtain ⟨z, hz, rfl⟩ : q ∈ St.map (F.comp v) := h ▸ Subgroup.mem_top q
        rw [Subgroup.mem_comap, ← F.conj_incl]
        exact mul_mem (mul_mem hz hn) (inv_mem hz)⟩
      have htop := hnorm _ hN hK
      exact hmov (F.range_le_iff.2 fun g =>
        (show g ∈ St.comap (F.incl v) from htop ▸ Subgroup.mem_top g))
  constructor
  · intro hx
    exact ⟨hp hx, mul_mem hx (inv_mem (hK _ (hp hx)))⟩
  · rintro ⟨h₁, h₂⟩
    simpa using mul_mem h₂ (hK _ h₁)

theorem range_no_finiteIndex {v : V} (hfin : ∀ H : Subgroup (G v), H.FiniteIndex → H = ⊤)
    (H : Subgroup (F.incl v).range) (hH : H.FiniteIndex) : H = ⊤ := by
  have htop := hfin (H.comap (F.incl v).rangeRestrict) inferInstance
  rw [eq_top_iff]
  rintro ⟨_, g, rfl⟩ -
  exact (show g ∈ H.comap (F.incl v).rangeRestrict from htop ▸ Subgroup.mem_top _)

end AdelicFactors

variable {E A V : Type} {G : V → Type} [Group E] [Group A] [∀ v, Group (G v)]
  [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace A]

/-- The topological hypotheses on the extension `θ : E →* A`. -/
structure Ext (θ : E →* A) : Prop where
  surj : Function.Surjective θ
  isOpenMap : IsOpenMap θ
  compact : IsCompact (θ.ker : Set E)
  /-- A nontrivial kernel has a proper open subgroup. -/
  sep : θ.ker ≠ ⊥ → ∃ H : Subgroup θ.ker, IsOpen (H : Set θ.ker) ∧ H ≠ ⊤

omit [IsTopologicalGroup E] [TopologicalSpace A] in
/-- In a Hausdorff group with a basis of open subgroups, a nontrivial subgroup has a proper
open subgroup. -/
theorem sep_of_basis [T1Space E] {θ : E →* A}
    (hb : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U)
    (hC : θ.ker ≠ ⊥) : ∃ H : Subgroup θ.ker, IsOpen (H : Set θ.ker) ∧ H ≠ ⊤ := by
  obtain ⟨c, hc⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hC
  have hc' : (1 : E) ∈ ({(c : E)}ᶜ : Set E) := fun h => hc (Subtype.ext h.symm)
  obtain ⟨H, hH, hsub⟩ := hb _ (isOpen_compl_singleton.mem_nhds hc')
  refine ⟨H.subgroupOf θ.ker, Subgroup.subgroupOf_isOpen _ _ hH, fun h => ?_⟩
  exact hsub (show c ∈ H.subgroupOf θ.ker from h ▸ Subgroup.mem_top c) rfl

/-- `v ∈ Z(C/N)`: every element of `G v` has a lift centralizing `C/N`. -/
def LiftCentralizes (θ : E →* A) (F : AdelicFactors A V G) (N : Subgroup E) (v : V) : Prop :=
  ∀ g : G v, ∃ e : E, θ e = F.incl v g ∧ CentralizesMod θ N e

/-- The local inputs and the choice of places (Lemma 6). -/
structure LocalInput (θ : E →* A) (F : AdelicFactors A V G) (adm : Finset V → Prop) where
  /-- The compact subgroup `K_v`. -/
  K : ∀ v, Subgroup (G v)
  /-- Places at which Lemma 6 asks for `v ∈ Z(C/N)`. -/
  good : V → Prop
  no_finiteIndex : ∀ v, good v → ∀ H : Subgroup (G v), H.FiniteIndex → H = ⊤
  maximal : ∀ v, good v → ∀ H : Subgroup (G v), K v ≤ H → H = K v ∨ H = ⊤
  normal_eq_top : ∀ v, good v →
    ∀ N : Subgroup (G v), N.Normal → K v ≤ N → N = ⊤
  tail : ∀ U ∈ 𝓝 (1 : A), ∃ V₀ : Finset V, ∀ v ∉ V₀, ∀ g ∈ K v, F.incl v g ∈ U
  /-- Lemma 6. -/
  moving : ∀ N : Subgroup E, N ≤ θ.ker → N.Normal → IsClosed (N : Set E) →
    ¬ (∀ e, CentralizesMod θ N e) → ∀ Mov : Set V, (∀ v, good v → v ∉ Mov → LiftCentralizes θ F N v) →
    ∀ V₀ : Finset V, ∃ Q : Finset V, adm Q ∧ ∀ v ∈ Q, v ∈ Mov ∧ v ∉ V₀

/-- A nonabelian layer, in the shape of `LayerData`. -/
structure Data (θ : E →* A) (F : AdelicFactors A V G) (K : ∀ v, Subgroup (G v))
    (adm : Finset V → Prop) where
  Φ : Type
  [grp : Group Φ]
  [fin : Fintype Φ]
  [simple : IsSimpleGroup Φ]
  nonab : ∃ a b : Φ, a * b ≠ b * a
  Q : Finset V
  admQ : adm Q
  I : Type
  [act : MulAction A I]
  i₀ : I
  open_stab : IsOpen (MulAction.stabilizer A i₀ : Set A)
  split : ∀ v ∈ Q, ∀ x : A,
    x • i₀ = i₀ ↔ F.comp v x ∈ K v ∧ (x * (F.incl v (F.comp v x))⁻¹) • i₀ = i₀
  f : I → θ.ker →* Φ
  f_open : ∀ i, IsOpen ((f i).ker : Set θ.ker)
  joint : ∀ J : Finset I, Function.Surjective fun (c : θ.ker) (i : J) => f i c
  α : E → I → MulAut Φ
  α_spec : ∀ e i c, f (θ e • i) (MulAut.conjNormal e c) = α e i (f i c)
  open_inner : ∀ᶠ e in 𝓝 (1 : E), θ e • i₀ = i₀ ∧ α e i₀ ∈ (MulAut.conj : Φ →* MulAut Φ).range

attribute [instance] Data.grp Data.fin Data.simple Data.act

variable {θ : E →* A} {F : AdelicFactors A V G} {adm : Finset V → Prop}

/-- The layer data attached to a continuous nonabelian simple quotient of the kernel. -/
theorem nonempty_data_of_socle [T2Space E] (hX : Ext θ) (D : LocalInput θ F adm)
    {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ] (L : Socle θ Φ)
    (hL : IsOpen (L.base.ker : Set θ.ker)) : Nonempty (Data θ F D.K adm) := by
  have : CompactSpace θ.ker := isCompact_iff_compactSpace.1 hX.compact
  have hopen := L.isOpen_stab hL hX.isOpenMap
  obtain ⟨V₀, hV₀⟩ := D.tail _ (hopen.mem_nhds (one_mem _))
  let Mov : Set V := {v | D.good v ∧ ¬ (F.incl v).range ≤ L.stab}
  have hZ : ∀ v, D.good v → v ∉ Mov → LiftCentralizes θ F L.core v := by
    intro v hv hn g
    have := F.normal_range v
    exact L.exists_centralizing_lift _ (not_not.1 fun h => hn ⟨hv, h⟩)
      (F.range_no_finiteIndex (D.no_finiteIndex v hv)) (isCompact_fiber hX.surj hX.compact)
      (fun i => Subgroup.isClosed_of_isOpen _ (isOpen_trivialSub (L.isOpen_ker_fac hL i)))
      ⟨g, rfl⟩
  obtain ⟨Q, hadm, hQ⟩ := D.moving L.core L.core_le inferInstance
    (L.isClosed_core hL hX.compact) L.not_central Mov hZ V₀
  exact ⟨{
    Φ := Φ
    nonab := L.nonabelian
    Q := Q
    admQ := hadm
    I := L.Idx
    i₀ := L.i₀
    open_stab := by rwa [L.stabilizer_i₀]
    split := fun v hv x => by
      obtain ⟨⟨hg, hmv⟩, hv₀⟩ := hQ v hv
      rw [L.smul_i₀_eq_iff, L.smul_i₀_eq_iff]
      exact F.mem_iff_split (D.maximal v hg) (D.normal_eq_top v hg)
        (hV₀ v hv₀) hmv x
    f := L.fac
    f_open := L.isOpen_ker_fac hL
    joint := fun J => L.joint_surjective (Function.Embedding.subtype (· ∈ J))
    α := L.aut
    α_spec := L.carries_aut
    open_inner := L.eventually_inner hL }⟩

/-- **The nonabelian layer over an abstract adelic group.** -/
theorem nonempty_data [T2Space E] (hX : Ext θ) (D : LocalInput θ F adm) (hC : θ.ker ≠ ⊥)
    (hperf : (commutator θ.ker).topologicalClosure = ⊤) : Nonempty (Data θ F D.K adm) := by
  have : CompactSpace θ.ker := isCompact_iff_compactSpace.1 hX.compact
  obtain ⟨H, hH, hne⟩ := hX.sep hC
  obtain ⟨Φ, _, _, _, f, hf, hΦ, hopen⟩ := exists_open_simple_quotient H hH hne hperf
  exact nonempty_data_of_socle hX D ⟨hX.surj, f, hf, hΦ⟩ hopen

end NonabelianLayer
