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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Gr.Abs.Topo
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Abstract adelic systems

A family of local groups `Gv v` with a filtration by congruence subgroups `K v m` indexed by
levels `m : L`, and a global group `G` mapping to each of them. The restricted product of the
`Gv v` with respect to `K v one` carries the topology in which the boxes `∏ v, K v m` form a
basis of neighbourhoods of `1`.
-/

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace KernelCore.Gr.Abs

open Filter Topology

/-- A system of local groups with congruence subgroups. -/
structure Sys (V L G : Type) (Gv : V → Type) [Group G] [∀ v, Group (Gv v)] where
  /-- The congruence subgroup of level `m` at `v`. -/
  K : ∀ v, L → Subgroup (Gv v)
  /-- The trivial level. -/
  one : L
  le_one : ∀ v m, K v m ≤ K v one
  inter : ∀ m n, ∃ k, ∀ v, K v k ≤ K v m ⊓ K v n
  /-- The places at which a level is nontrivial. -/
  supp : L → Finset V
  supp_spec : ∀ m v, v ∉ supp m → K v m = K v one
  /-- `K v m` is normal in `K v one`. -/
  normal : ∀ v m, ∀ k ∈ K v one, ∀ h ∈ K v m, k * h * k⁻¹ ∈ K v m
  /-- Every element commensurates the filtration. -/
  conj : ∀ v (g : Gv v) m, ∃ n, ∀ h ∈ K v n, g * h * g⁻¹ ∈ K v m
  sep : ∀ v g, (∀ m, g ∈ K v m) → g = 1
  loc : ∀ v, G →* Gv v
  fin : ∀ g, {v | loc v g ∉ K v one}.Finite

namespace Sys

variable {V L G : Type} {Gv : V → Type} [Group G] [∀ v, Group (Gv v)] (S : Sys V L G Gv)

/-- One level refines any finite choice of levels. -/
theorem refine (T : Finset V) (n : V → L) : ∃ m, ∀ v ∈ T, S.K v m ≤ S.K v (n v) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨S.one, by simp⟩
  | insert v T _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨k, hk⟩ := S.inter (n v) m
    refine ⟨k, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact (hk w).trans inf_le_left
    · exact ((hk w).trans inf_le_right).trans (hm w hw)

/-! ### Boxes in any group with components -/

section Box

variable {A : Type} [Group A] (c : ∀ v, A →* Gv v)

/-- The subgroup cut out by local congruence conditions. -/
def box (m : L) : Subgroup A := ⨅ v, (S.K v m).comap (c v)

variable {S c}

theorem mem_box {m : L} {x : A} : x ∈ S.box c m ↔ ∀ v, c v x ∈ S.K v m := by
  simp [box, Subgroup.mem_iInf]

theorem coe_box (m : L) : (S.box c m : Set A) = {x | ∀ v, c v x ∈ S.K v m} :=
  Set.ext fun _ => mem_box

theorem box_le_one (m : L) : S.box c m ≤ S.box c S.one := fun _ hx =>
  mem_box.2 fun v => S.le_one v m (mem_box.1 hx v)

theorem box_inter (m n : L) : ∃ k, S.box c k ≤ S.box c m ⊓ S.box c n :=
  let ⟨k, hk⟩ := S.inter m n
  ⟨k, fun _ hx => ⟨mem_box.2 fun v => (hk v (mem_box.1 hx v)).1,
    mem_box.2 fun v => (hk v (mem_box.1 hx v)).2⟩⟩

theorem conj_mem_box {m : L} {k h : A} (hk : k ∈ S.box c S.one) (hh : h ∈ S.box c m) :
    k * h * k⁻¹ ∈ S.box c m :=
  mem_box.2 fun v => by
    rw [map_mul, map_mul, map_inv]
    exact S.normal v m _ (mem_box.1 hk v) _ (mem_box.1 hh v)

theorem eq_one_of_forall_box (hext : ∀ x y : A, (∀ v, c v x = c v y) → x = y) {x : A}
    (h : ∀ m, x ∈ S.box c m) : x = 1 :=
  hext x 1 fun v => by
    rw [map_one]
    exact S.sep v _ fun m => mem_box.1 (h m) v

theorem box_conj (x : A) (hx : {v | c v x ∉ S.K v S.one}.Finite) (m : L) :
    ∃ n, ∀ h ∈ S.box c n, x * h * x⁻¹ ∈ S.box c m := by
  choose k hk using fun v => S.conj v (c v x) m
  obtain ⟨n, hn⟩ := S.refine hx.toFinset k
  obtain ⟨l, hl⟩ := S.inter m n
  refine ⟨l, fun h hh => mem_box.2 fun v => ?_⟩
  have hv := hl v (mem_box.1 hh v)
  rw [map_mul, map_mul, map_inv]
  by_cases hb : c v x ∈ S.K v S.one
  · exact S.normal v m _ hb _ hv.1
  · exact hk v _ (hn v (by simpa using hb) hv.2)

theorem mem_box_of_supp {m : L} {x : A} (h1 : ∀ v ∈ S.supp m, c v x ∈ S.K v m)
    (h2 : ∀ v, v ∉ S.supp m → c v x ∈ S.K v S.one) : x ∈ S.box c m :=
  mem_box.2 fun v => by
    by_cases hv : v ∈ S.supp m
    · exact h1 v hv
    · rw [S.supp_spec m v hv]; exact h2 v hv

end Box

/-! ### The global groups -/

/-- The global congruence subgroup of level `m`, with the places of `W` ignored. -/
def gamW (W : Set V) (m : L) : Subgroup G where
  carrier := {g | ∀ v, v ∉ W → S.loc v g ∈ S.K v m}
  one_mem' v _ := by rw [map_one]; exact one_mem _
  mul_mem' ha hb v hv := by rw [map_mul]; exact mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv := by rw [map_inv]; exact inv_mem (ha v hv)

/-- The global congruence subgroup of level `m`. -/
def gam (m : L) : Subgroup G := S.box S.loc m

theorem mem_gam {m : L} {g : G} : g ∈ S.gam m ↔ ∀ v, S.loc v g ∈ S.K v m := mem_box

theorem mem_gamW {W : Set V} {m : L} {g : G} :
    g ∈ S.gamW W m ↔ ∀ v, v ∉ W → S.loc v g ∈ S.K v m := Iff.rfl

theorem gam_le_gamW (W : Set V) (m : L) : S.gam m ≤ S.gamW W m := fun _ h v _ => S.mem_gam.1 h v

/-- Strong approximation: the image of `G` meets every coset of every box. -/
def Approx : Prop :=
  ∀ (T : Finset V) (g : ∀ v, Gv v) (m : L),
    ∃ x : G, (∀ v ∈ T, (g v)⁻¹ * S.loc v x ∈ S.K v m) ∧
      ∀ v, v ∉ T → S.loc v x ∈ S.K v S.one

/-- The congruence subgroup property: every finite-index subgroup of `gam one` contains a
congruence subgroup. -/
def CSP : Prop :=
  ∀ H : Subgroup (S.gam S.one), H.FiniteIndex → ∃ m, ∀ g : S.gam S.one, (g : G) ∈ S.gam m → g ∈ H

/-- The congruence subgroup property after inverting the places of `W`. -/
def CSPW (W : Set V) : Prop :=
  ∀ H : Subgroup (S.gamW W S.one), H.FiniteIndex →
    ∃ m, ∀ g : S.gamW W S.one, (g : G) ∈ S.gamW W m → g ∈ H

/-! ### The restricted product -/

/-- The restricted product as a subgroup of the full product. -/
def adelicSub : Subgroup (∀ v, Gv v) where
  carrier := {f | {v | f v ∉ S.K v S.one}.Finite}
  one_mem' := by simp
  mul_mem' {f g} hf hg := (Set.Finite.union hf hg).subset fun v hv => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hv (mul_mem h.1 h.2)
  inv_mem' {f} hf := Set.Finite.subset hf fun v hv h => hv (inv_mem h)

/-- The adelic group. -/
def GA : Type := S.adelicSub

instance : Group S.GA := inferInstanceAs (Group S.adelicSub)

def mkGA (f : ∀ v, Gv v) (h : {v | f v ∉ S.K v S.one}.Finite) : S.GA := ⟨f, h⟩

def comp (v : V) : S.GA →* Gv v := (Pi.evalMonoidHom Gv v).comp S.adelicSub.subtype

variable {S}

theorem comp_mk (f : ∀ v, Gv v) (h) (v : V) : S.comp v (S.mkGA f h) = f v := rfl

theorem extGA {x y : S.GA} (h : ∀ v, S.comp v x = S.comp v y) : x = y :=
  Subtype.ext (funext h)

theorem finite_bad (x : S.GA) : {v | S.comp v x ∉ S.K v S.one}.Finite := (x : S.adelicSub).2

variable (S)

theorem rangeGA (f : ∀ v, Gv v) :
    (∃ x : S.GA, ∀ v, S.comp v x = f v) ↔ {v | f v ∉ S.K v S.one}.Finite := by
  refine ⟨?_, fun h => ⟨S.mkGA f h, fun _ => rfl⟩⟩
  rintro ⟨x, hx⟩
  simpa only [hx] using finite_bad x

noncomputable section

open Classical in
def single (v : V) (g : Gv v) : S.GA :=
  S.mkGA (Function.update 1 v g) ((Set.finite_singleton v).subset fun w hw => by
    by_contra h
    exact hw (by rw [Function.update_of_ne h]; exact one_mem _))

open Classical in
theorem comp_single (v : V) (g : Gv v) : S.comp v (S.single v g) = g :=
  Function.update_self v g _

open Classical in
theorem comp_single_ne {v w : V} (h : w ≠ v) (g : Gv v) : S.comp w (S.single v g) = 1 :=
  Function.update_of_ne h g _

def incl (v : V) : Gv v →* S.GA where
  toFun := S.single v
  map_one' := extGA fun w => by
    by_cases h : w = v
    · subst h; rw [comp_single, map_one]
    · rw [S.comp_single_ne h, map_one]
  map_mul' g h := extGA fun w => by
    rw [map_mul]
    by_cases hw : w = v
    · subst hw; simp only [comp_single]
    · simp only [S.comp_single_ne hw, mul_one]

theorem comp_incl (v : V) (g : Gv v) : S.comp v (S.incl v g) = g := S.comp_single v g

theorem comp_incl_ne {v w : V} (h : w ≠ v) (g : Gv v) : S.comp w (S.incl v g) = 1 :=
  S.comp_single_ne h g

/-- Keep the components in `W` and set the others to `1`. -/
def proj (W : Set V) : S.GA →* S.GA :=
  open Classical in
  { toFun x := S.mkGA (fun v => if v ∈ W then S.comp v x else 1)
      ((finite_bad x).subset fun v hv => by
        by_cases h : v ∈ W
        · simpa [h] using hv
        · simp [h] at hv)
    map_one' := extGA fun v => by simp [comp_mk]
    map_mul' x y := extGA fun v => by
      simp only [comp_mk, map_mul]; split_ifs <;> simp }

open Classical in
theorem comp_proj (W : Set V) (x : S.GA) (v : V) :
    S.comp v (S.proj W x) = if v ∈ W then S.comp v x else 1 := rfl

theorem comp_proj_of_mem {W : Set V} (x : S.GA) {v : V} (h : v ∈ W) :
    S.comp v (S.proj W x) = S.comp v x := by rw [comp_proj, ite_eq_left h]

theorem comp_proj_of_notMem {W : Set V} (x : S.GA) {v : V} (h : v ∉ W) :
    S.comp v (S.proj W x) = 1 := by rw [comp_proj, ite_eq_right h]

theorem proj_mul_proj_compl (W : Set V) (x : S.GA) : S.proj W x * S.proj Wᶜ x = x :=
  extGA fun v => by
    rw [map_mul]
    by_cases h : v ∈ W
    · rw [S.comp_proj_of_mem x h, S.comp_proj_of_notMem x (not_not.2 h), mul_one]
    · rw [S.comp_proj_of_notMem x h, S.comp_proj_of_mem (W := Wᶜ) x h, one_mul]

/-- A subgroup containing the factors at the places of a finite set `T` contains every
element supported in `T`. -/
theorem mem_of_supported {H : Subgroup S.GA} (T : Finset V)
    (hT : ∀ v ∈ T, ∀ g, S.incl v g ∈ H) {x : S.GA} (hx : ∀ v, v ∉ T → S.comp v x = 1) :
    x ∈ H := by
  classical
  induction T using Finset.induction_on generalizing x with
  | empty =>
    rw [extGA (x := x) (y := 1) fun v => by rw [hx v (Finset.notMem_empty v), map_one]]
    exact one_mem _
  | insert v T hv ih =>
    have h1 := hT v (Finset.mem_insert_self v T) (S.comp v x)
    have h2 : (S.incl v (S.comp v x))⁻¹ * x ∈ H := by
      refine ih (fun w hw => hT w (Finset.mem_insert_of_mem hw)) fun w hw => ?_
      rw [map_mul, map_inv]
      by_cases e : w = v
      · subst e; rw [comp_incl, inv_mul_cancel]
      · rw [S.comp_incl_ne e, inv_one, one_mul]
        exact hx w (by simp [e, hw])
    simpa using mul_mem h1 h2

end

def toGA : G →* S.GA where
  toFun g := S.mkGA (fun v => S.loc v g) (S.fin g)
  map_one' := extGA fun v => map_one (S.loc v)
  map_mul' g h := extGA fun v => map_mul (S.loc v) g h

theorem comp_toGA (v : V) (g : G) : S.comp v (S.toGA g) = S.loc v g := rfl

/-- The box of level `m` in the adelic group. -/
abbrev B (m : L) : Subgroup S.GA := S.box S.comp m

theorem toGA_mem_B {m : L} {g : G} : S.toGA g ∈ S.B m ↔ g ∈ S.gam m := by
  rw [mem_gam, mem_box]; rfl

theorem B_conj (x : S.GA) (m : L) : ∃ n, ∀ h ∈ S.B n, x * h * x⁻¹ ∈ S.B m :=
  box_conj x (finite_bad x) m

@[instance_reducible]
def basisGA : GroupFilterBasis S.GA :=
  have : Nonempty L := ⟨S.one⟩
  subgroupBasis S.B box_inter S.B_conj

instance : TopologicalSpace S.GA := S.basisGA.topology
instance : IsTopologicalGroup S.GA := S.basisGA.isTopologicalGroup

theorem mem_nhds_GA (U : Set S.GA) : U ∈ 𝓝 (1 : S.GA) ↔ ∃ m, (S.B m : Set S.GA) ⊆ U :=
  have : Nonempty L := ⟨S.one⟩
  mem_nhds_subgroupBasis S.B box_inter S.B_conj U

theorem B_mem_nhds (m : L) : (S.B m : Set S.GA) ∈ 𝓝 (1 : S.GA) :=
  (S.mem_nhds_GA _).2 ⟨m, subset_rfl⟩

theorem isOpen_B (m : L) : IsOpen (S.B m : Set S.GA) :=
  Subgroup.isOpen_of_mem_nhds _ (S.B_mem_nhds m)

theorem exists_coset {x : S.GA} {U : Set S.GA} (hU : U ∈ 𝓝 x) : ∃ m, coset (S.B m) x ⊆ U :=
  exists_coset_subset S.B (fun U hU => (S.mem_nhds_GA U).1 hU) hU

instance : T2Space S.GA :=
  IsTopologicalGroup.t2Space_of_one_sep fun x hx => by
    by_contra h
    push Not at h
    exact hx (eq_one_of_forall_box (fun _ _ => extGA) fun m => h _ (S.B_mem_nhds m))

theorem exists_toGA_near (hs : S.Approx) (x : S.GA) (m : L) :
    ∃ g : G, x⁻¹ * S.toGA g ∈ S.B m := by
  classical
  obtain ⟨g, h1, h2⟩ := hs ((finite_bad x).toFinset ∪ S.supp m) (fun v => S.comp v x) m
  refine ⟨g, mem_box.2 fun v => ?_⟩
  rw [map_mul, map_inv, comp_toGA]
  by_cases hv : v ∈ (finite_bad x).toFinset ∪ S.supp m
  · exact h1 v hv
  · rw [Finset.mem_union, not_or] at hv
    rw [S.supp_spec m v hv.2]
    exact mul_mem (inv_mem (by simpa using hv.1)) (h2 v (by simpa using hv))

theorem denseRange_toGA (hs : S.Approx) : DenseRange S.toGA := by
  intro x
  rw [_root_.mem_closure_iff_nhds]
  intro U hU
  obtain ⟨m, hm⟩ := S.exists_coset hU
  obtain ⟨g, hg⟩ := S.exists_toGA_near hs x m
  exact ⟨_, hm hg, g, rfl⟩

/-! ### Compactness of the box of trivial level -/

/-- A certificate that each `K v one` is compact for the topology of the filtration: an
embedding into a compact space that induces the filtration topology. -/
structure Cpt where
  W : V → Type
  [top : ∀ v, TopologicalSpace (W v)]
  emb : ∀ v, Gv v → W v
  C : ∀ v, Set (W v)
  compact : ∀ v, IsCompact (C v)
  mem : ∀ v, ∀ g ∈ S.K v S.one, emb v g ∈ C v
  lift : ∀ v, ∀ w ∈ closure (emb v '' S.K v S.one), ∃ g ∈ S.K v S.one, emb v g = w
  ind : ∀ v m, ∀ g ∈ S.K v S.one, ∃ U ∈ 𝓝 (emb v g),
    ∀ h ∈ S.K v S.one, emb v h ∈ U → g⁻¹ * h ∈ S.K v m

attribute [instance] Cpt.top

/-- Compactness from a topology on the local groups. -/
def Cpt.ofTop [∀ v, TopologicalSpace (Gv v)] [∀ v, IsTopologicalGroup (Gv v)]
    (hc : ∀ v, IsCompact (S.K v S.one : Set (Gv v)))
    (hcl : ∀ v, IsClosed (S.K v S.one : Set (Gv v)))
    (ho : ∀ v m, (S.K v m : Set (Gv v)) ∈ 𝓝 1) : S.Cpt where
  W := Gv
  emb _ := id
  C v := S.K v S.one
  compact := hc
  mem _ _ h := h
  lift v w hw := by
    rw [Set.image_id, (hcl v).closure_eq] at hw
    exact ⟨w, hw, rfl⟩
  ind v m g _ := ⟨_, coset_mem_nhds (Subgroup.isOpen_of_mem_nhds _ (ho v m)) g, fun _ _ h => h⟩

theorem isCompact_B (P : S.Cpt) : IsCompact (S.B S.one : Set S.GA) := by
  classical
  let f : S.GA → ∀ v, P.W v := fun x v => P.emb v (S.comp v x)
  have hC : IsCompact (Set.univ.pi P.C) := isCompact_univ_pi P.compact
  refine isCompact_of_lift f hC (fun x hx v _ => P.mem v _ (mem_box.1 hx v))
    (fun w hw => ?_) fun x hx U hU => ?_
  · have : ∀ v, ∃ g ∈ S.K v S.one, P.emb v g = w v := fun v =>
      P.lift v _ (map_mem_closure (continuous_apply v) hw (by
        rintro _ ⟨x, hx, rfl⟩; exact ⟨_, mem_box.1 hx v, rfl⟩))
    choose g hg hgw using this
    exact ⟨S.mkGA g (by simp [hg]), mem_box.2 hg, funext hgw⟩
  · obtain ⟨m, hm⟩ := S.exists_coset hU
    choose U hU hUm using fun v => P.ind v m _ (mem_box.1 hx v)
    refine ⟨(S.supp m : Set V).pi U, set_pi_mem_nhds (S.supp m).finite_toSet fun v _ => hU v,
      fun y hy hyU => hm (mem_box_of_supp (fun v hv => ?_) fun v _ => ?_)⟩
    · rw [map_mul, map_inv]; exact hUm v _ (mem_box.1 hy v) (hyU v hv)
    · rw [map_mul, map_inv]; exact mul_mem (inv_mem (mem_box.1 hx v)) (mem_box.1 hy v)

end Sys

end KernelCore.Gr.Abs
end
