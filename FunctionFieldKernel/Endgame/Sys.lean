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

public import FunctionFieldKernel.Abelian.Main
public import FunctionFieldKernel.Local.Gen
public import FunctionFieldKernel.Local.Deep
public import FunctionFieldKernel.Layer.Generic
public import FunctionFieldKernel.Layer.Transfer

/-!
# The inputs of Sections 9 and 10

An extension of an adelic group with local congruence subgroups, levels, an identification
of the local groups at admissible places with `SL₂`, the choice of places (Lemmas 3 and 6)
and the criterion (Proposition 17).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Layers

open Real
open scoped Topology

noncomputable section

/-- An identification of a local group with `SL₂` over a local field of odd residue
characteristic, respecting congruence subgroups. -/
structure Model (G : Type) [Group G] (K : ℕ → Subgroup G) where
  F : Type
  [fld : Field F]
  [lfld : LocalGroup.LField F]
  odd : LocalGroup.vl (2 : F) = 1
  e : G ≃* LocalGroup.G F
  mem_K : ∀ n g, e g ∈ LocalGroup.cong F n ↔ g ∈ K n

attribute [instance] Model.fld Model.lfld

theorem Model.symm_mem {G : Type} [Group G] {K : ℕ → Subgroup G} (m : Model G K) {n : ℕ}
    {g : LocalGroup.G m.F} : m.e.symm g ∈ K n ↔ g ∈ LocalGroup.cong m.F n := by
  rw [← m.mem_K, MulEquiv.apply_symm_apply]

/-- The data and inputs of the endgame. -/
structure Sys where
  X : AbelianLayer.Ext
  [topA : TopologicalSpace X.A]
  cont : Continuous X.θ
  isOpenMap : IsOpenMap X.θ
  /-- Places outside `S` and their local groups. -/
  V : Type
  Gv : V → Type
  [grpV : ∀ v, Group (Gv v)]
  P : LayerWindow.Comps X.A V Gv
  /-- Local congruence subgroups. -/
  K : ∀ v, ℕ → Subgroup (Gv v)
  K_anti : ∀ v, Antitone (K v)
  K_conj : ∀ v n, ∀ c ∈ K v 0, ∀ g ∈ K v n, c * g * c⁻¹ ∈ K v n
  /-- Levels, their exponents and `log Nm`. -/
  Lev : Type
  ex : Lev → V → ℕ
  supp : ∀ l, ∃ T : Finset V, ∀ v ∉ T, ex l v = 0
  logSize : Lev → ℝ
  c₀ : ℝ
  c₀_nonneg : 0 ≤ c₀
  /-- The index of `K(l)` in `K`. -/
  idx : ∀ l, (⨅ v, (K v (ex l v)).comap (P.comp v)).relIndex (⨅ v, (K v 0).comap (P.comp v)) ≠ 0 ∧
    (((⨅ v, (K v (ex l v)).comap (P.comp v)).relIndex (⨅ v, (K v 0).comap (P.comp v)) : ℕ) : ℝ) ≤
      exp (c₀ * logSize l)
  /-- Deepening a level at the places of `Q`. -/
  raise : ∀ l (Q : Finset V), ∃ a d : ℝ, ∀ n : ℕ, ∃ l', (∀ v, ex l v ≤ ex l' v) ∧
    (∀ v ∈ Q, n ≤ ex l' v) ∧ logSize l' ≤ a + d * n
  basis : ∀ U ∈ 𝓝 (1 : X.A), ∃ l, ∀ x, (∀ v, P.comp v x ∈ K v (ex l v)) → x ∈ U
  isOpen : ∀ l, IsOpen {x : X.A | ∀ v, P.comp v x ∈ K v (ex l v)}
  /-- The arithmetic group. -/
  Γ : Type
  [grpΓ : Group Γ]
  j : Γ →* X.E
  j_mem : ∀ g v, P.comp v (X.θ (j g)) ∈ K v 0
  dense : (X.C : Set X.E) ⊆ closure (Set.range j)
  /-- Admissible places. -/
  adm : V → Prop
  md : ∀ v, adm v → Model (Gv v) (K v)
  /-- Admissible sets of places. -/
  admSet : Finset V → Prop
  admSet_spec : ∀ Q, admSet Q → Q.Nonempty ∧ ∀ v ∈ Q, adm v
  /-- **Lemma 3.** -/
  noCentral : ∀ N : Subgroup X.E, N ≤ X.C → N.Normal → IsClosed (N : Set X.E) →
    (∀ e, NonabelianLayer.CentralizesMod X.θ N e) → N = X.C
  /-- **Lemma 6.** -/
  moving : ∀ N : Subgroup X.E, N ≤ X.C → N.Normal → IsClosed (N : Set X.E) →
    ¬ (∀ e, NonabelianLayer.CentralizesMod X.θ N e) → ∀ Mov : Set V,
    (∀ v, adm v → v ∉ Mov → ∀ g, ∃ e, X.θ e = P.incl v g ∧ NonabelianLayer.CentralizesMod X.θ N e) →
    ∀ V₀ : Finset V, ∃ Q, admSet Q ∧ ∀ v ∈ Q, v ∈ Mov ∧ v ∉ V₀
  /-- Good elements. -/
  good : Finset V → Lev → Set Γ
  good_spec : ∀ Q (hQ : admSet Q) l, ∀ t ∈ good Q l,
    (∀ v, P.comp v (X.θ (j t)) ∈ K v (ex l v)) ∧ ∃ s, Commute s t ∧
      ∃ v, ∃ hv : v ∈ Q, LocalGroup.Shal ((md v ((admSet_spec Q hQ).2 v hv)).e (P.comp v (X.θ (j s))))
  /-- **Proposition 17.** -/
  W : Type
  [act : MulAction Γ W]
  M : Crit.Model Γ W
  crit : ∀ Q, admSet Q → AbelianLayer.NoCover M logSize (good Q)

attribute [instance] Sys.topA Sys.grpV Sys.grpΓ Sys.act

namespace Sys

variable (S : Sys)

/-- `K`. -/
def Kc : Subgroup S.X.A := ⨅ v, (S.K v 0).comap (S.P.comp v)

/-- `K(l)`. -/
def Km (l : S.Lev) : Subgroup S.X.A := ⨅ v, (S.K v (S.ex l v)).comap (S.P.comp v)

variable {S}

theorem mem_Kc {x : S.X.A} : x ∈ S.Kc ↔ ∀ v, S.P.comp v x ∈ S.K v 0 := Subgroup.mem_iInf

theorem mem_Km {l : S.Lev} {x : S.X.A} : x ∈ S.Km l ↔ ∀ v, S.P.comp v x ∈ S.K v (S.ex l v) :=
  Subgroup.mem_iInf

theorem forall_incl {v : S.V} (Q : ∀ w, S.Gv w → Prop) (h1 : ∀ w, Q w 1) {g : S.Gv v}
    (hg : Q v g) (w : S.V) : Q w (S.P.comp w (S.P.incl v g)) := by
  by_cases h : w = v
  · subst h; rwa [S.P.comp_incl]
  · rw [S.P.comp_incl_ne v w h]; exact h1 w

theorem incl_mem_Kc {v : S.V} {g : S.Gv v} (hg : g ∈ S.K v 0) : S.P.incl v g ∈ S.Kc :=
  mem_Kc.2 (forall_incl (fun w g => g ∈ S.K w 0) (fun _ => one_mem _) hg)

theorem incl_mem_Km {l : S.Lev} {v : S.V} {g : S.Gv v} (hg : g ∈ S.K v (S.ex l v)) :
    S.P.incl v g ∈ S.Km l :=
  mem_Km.2 (forall_incl (fun w g => g ∈ S.K w (S.ex l w)) (fun _ => one_mem _) hg)

theorem exists_Km_le {U : Set S.X.A} (hU : U ∈ 𝓝 (1 : S.X.A)) : ∃ l, (S.Km l : Set S.X.A) ⊆ U :=
  let ⟨l, hl⟩ := S.basis U hU; ⟨l, fun x hx => hl x (mem_Km.1 hx)⟩

theorem exists_Km_le_map {O : Subgroup S.X.E} (hO : IsOpen (O : Set S.X.E)) :
    ∃ l, S.Km l ≤ O.map S.X.θ :=
  exists_Km_le ((S.isOpenMap _ hO).mem_nhds ⟨1, one_mem _, map_one _⟩)

theorem level (l : S.Lev) : AbelianLayer.Level S.X S.Kc (S.Km l) where
  le _ hx := mem_Kc.2 fun v => S.K_anti v (Nat.zero_le _) (mem_Km.1 hx v)
  isOpen := by
    have : ((S.Km l).comap S.X.θ : Set S.X.E) =
        S.X.θ ⁻¹' {x : S.X.A | ∀ v, S.P.comp v x ∈ S.K v (S.ex l v)} := by
      ext x; exact mem_Km
    rw [this]; exact (S.isOpen l).preimage S.cont
  norm k hk b hb := mem_Km.2 fun v => by
    rw [map_mul, map_mul, map_inv]; exact S.K_conj v _ _ (mem_Kc.1 hk v) _ (mem_Km.1 hb v)
  fin := (S.idx l).1

theorem dense' : AbelianLayer.Dense S.X S.Kc S.j := ⟨fun g => mem_Kc.2 (S.j_mem g), S.dense⟩

variable {v : S.V} (m : Model (S.Gv v) (S.K v))

/-- The inclusion of `SL₂(F)`. -/
def ι : LocalGroup.G m.F →* S.X.A := (S.P.incl v).comp m.e.symm.toMonoidHom

theorem ι_mem_Km {l : S.Lev} {n : ℕ} (hn : S.ex l v ≤ n) {g : LocalGroup.G m.F}
    (hg : g ∈ LocalGroup.cong m.F n) : ι m g ∈ S.Km l :=
  incl_mem_Km (m.symm_mem.2 (LocalGroup.cong_anti hn hg))

variable (v) in
/-- The part of `K` outside `v`. -/
def R : Subgroup S.X.A := S.Kc ⊓ (S.P.comp v).ker

theorem commute_incl {x : S.X.A} (hx : S.P.comp v x = 1) (g : S.Gv v) :
    Commute (S.P.incl v g) x := by
  refine S.P.ext _ _ fun w => ?_
  rw [map_mul, map_mul]
  by_cases h : w = v
  · subst h; rw [hx, mul_one, one_mul]
  · rw [S.P.comp_incl_ne v w h, mul_one, one_mul]

variable (v) in
theorem comp_rest (x : S.X.A) : S.P.comp v ((S.P.incl v (S.P.comp v x))⁻¹ * x) = 1 := by
  rw [map_mul, map_inv, S.P.comp_incl, inv_mul_cancel]

theorem forall_rest (Q : ∀ w, S.Gv w → Prop) (h1 : Q v 1) {x : S.X.A}
    (hx : ∀ w, Q w (S.P.comp w x)) (w : S.V) :
    Q w (S.P.comp w ((S.P.incl v (S.P.comp v x))⁻¹ * x)) := by
  by_cases h : w = v
  · subst h; rwa [comp_rest]
  · rw [map_mul, map_inv, S.P.comp_incl_ne v w h, inv_one, one_mul]; exact hx w

theorem rest_mem {x : S.X.A} (hx : x ∈ S.Kc) :
    (S.P.incl v (S.P.comp v x))⁻¹ * x ∈ R v :=
  ⟨mem_Kc.2 (forall_rest (fun w g => g ∈ S.K w 0) (one_mem _) (mem_Kc.1 hx)), comp_rest v x⟩

theorem eq_ι_mul (x : S.X.A) :
    x = ι m (m.e (S.P.comp v x)) * ((S.P.incl v (S.P.comp v x))⁻¹ * x) := by
  simp [ι]

theorem amb : AbelianLayer.Amb (LocalGroup.loc m.F m.odd) (ι m) S.Kc (R v) where
  le := inf_le_left
  lift _ hg := incl_mem_Kc (m.symm_mem.2 hg)
  split k hk := ⟨_, (m.mem_K 0 _).2 (mem_Kc.1 hk v), _, rest_mem hk, eq_ι_mul m k⟩
  comm _ hr _ := commute_incl hr.2 _

end Sys

end

end Layers
