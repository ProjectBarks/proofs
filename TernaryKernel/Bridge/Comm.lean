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

public import TernaryKernel.Bridge.Compl
public import TernaryKernel.Completion.Reduce

/-!
# Comparison of commensurable arithmetic groups
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.Br

open LayerLib.Abs LayerLib.Abs.Sys Filter Topology

noncomputable section

variable {V L G G₀ A : Type} {Gv : V → Type} [Group G] [Group G₀] [Group A]
  [∀ v, Group (Gv v)]

/-- A subgroup `Γ` of `G₀ ≅ G` commensurable with `gamW W one`. -/
structure Cmp (S : Sys V L G Gv) (W : Set V) (Γ : Subgroup G₀) where
  e : G₀ ≃* G
  m₀ : L
  le : ∀ g, e g ∈ S.gamW W m₀ → g ∈ Γ
  fin : ((S.gamW W m₀).comap (e.toMonoidHom.comp Γ.subtype)).FiniteIndex

variable {S : Sys V L G Gv} {W : Set V} {Γ : Subgroup G₀}

/-- The map to the adelic group outside `W`. -/
def toW (S : Sys V L G Gv) (W : Set V) : G →* S.GA := (S.proj Wᶜ).comp S.toGA

theorem toW_mem_B {m : L} {g : G} : toW S W g ∈ S.B m ↔ g ∈ S.gamW W m := by
  rw [mem_box, S.mem_gamW]
  refine forall_congr' fun v => ?_
  change S.comp v (S.proj Wᶜ (S.toGA g)) ∈ _ ↔ _
  by_cases hv : v ∈ W
  · rw [S.comp_proj_of_notMem _ (not_not.2 hv)]
    exact ⟨fun _ h => absurd hv h, fun _ => one_mem _⟩
  · rw [S.comp_proj_of_mem (W := Wᶜ) _ hv]
    exact ⟨fun h _ => h, fun h => h hv⟩

theorem gamW_le_one (m : L) : S.gamW W m ≤ S.gamW W S.one := fun _ h v hv =>
  S.le_one v m (h v hv)

theorem gamW_inter (m n : L) : ∃ k, S.gamW W k ≤ S.gamW W m ⊓ S.gamW W n :=
  let ⟨k, hk⟩ := S.inter m n
  ⟨k, fun _ h => ⟨fun v hv => (hk v (h v hv)).1, fun v hv => (hk v (h v hv)).2⟩⟩

theorem finiteIndex_of_sub {X : Type} [Group X] (f : X →* S.GA) (P : S.Cpt) {m₀ : L}
    (h₀ : ((S.B m₀).comap f).FiniteIndex) (m : L) : ((S.B m).comap f).FiniteIndex := by
  obtain ⟨T, hT⟩ := exists_cover_of_finiteIndex ((S.B m₀).comap f)
  classical
  have hc : IsCompact (⋃ t ∈ T, Abs.coset (S.B S.one) (f t)) :=
    T.isCompact_biUnion fun t _ => isCompact_coset (S.isCompact_B P) _
  refine finiteIndex_comap_of_compact f hc (fun g => ?_) (S.isOpen_B m)
  obtain ⟨t, ht, h⟩ := hT g
  refine Set.mem_iUnion₂.2 ⟨t, ht, box_le_one m₀ ?_⟩
  rw [Subgroup.mem_comap, map_mul, map_inv] at h
  exact h

namespace Cmp

variable (C : Cmp S W Γ)

/-- The map `G₀ → G(A_W)`. -/
def ψ : G₀ →* S.GA := (toW S W).comp C.e.toMonoidHom

theorem ψ_mem {m : L} {g : G₀} : C.ψ g ∈ S.B m ↔ C.e g ∈ S.gamW W m := toW_mem_B

/-- The congruence subgroup of level `m` in `Γ`. -/
def cong (m : L) : Subgroup Γ := (S.B m).comap (C.ψ.comp Γ.subtype)

theorem mem_cong {m : L} {g : Γ} : g ∈ C.cong m ↔ C.e g ∈ S.gamW W m := C.ψ_mem

theorem fin₀ : ((S.B C.m₀).comap (C.ψ.comp Γ.subtype)).FiniteIndex := by
  have : (S.B C.m₀).comap (C.ψ.comp Γ.subtype) =
      (S.gamW W C.m₀).comap (C.e.toMonoidHom.comp Γ.subtype) := by
    ext g; exact C.ψ_mem
  rw [this]; exact C.fin

theorem fin_cong (P : S.Cpt) (m : L) : (C.cong m).FiniteIndex :=
  finiteIndex_of_sub _ P C.fin₀ m

/-- Every finite-index subgroup of `Γ` contains a congruence subgroup. -/
theorem csp (P : S.Cpt) (hc : S.CSPW W) (H : Subgroup Γ) (hH : H.FiniteIndex) :
    ∃ m, ∀ g : G₀, C.e g ∈ S.gamW W m → ∃ y ∈ H, (y : G₀) = g := by
  let Δ := S.gamW W S.one
  let f : Δ →* S.GA := (toW S W).comp Δ.subtype
  have h0 : ((S.B S.one).comap f).FiniteIndex := by
    have : (S.B S.one).comap f = ⊤ := eq_top_iff.2 fun g _ => toW_mem_B.2 g.2
    rw [this]; infer_instance
  have h1 := finiteIndex_of_sub f P h0 C.m₀
  let T := (S.B C.m₀).comap f
  have hT : ∀ x : T, C.e.symm ((x : Δ) : G) ∈ Γ := fun x =>
    C.le _ (by rw [MulEquiv.apply_symm_apply]; exact toW_mem_B.1 x.2)
  let j : T →* Γ :=
    { toFun := fun x => ⟨_, hT x⟩
      map_one' := Subtype.ext (map_one C.e.symm)
      map_mul' := fun x y => Subtype.ext (map_mul C.e.symm _ _) }
  let H₁ : Subgroup Δ := (H.comap j).map T.subtype
  have hH₁ : H₁.FiniteIndex := by
    have : H₁.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
      exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
    exact this
  obtain ⟨m, hm⟩ := hc H₁ hH₁
  obtain ⟨k, hk⟩ := gamW_inter (S := S) (W := W) m C.m₀
  refine ⟨k, fun g hg => ?_⟩
  have hg' := hk hg
  obtain ⟨x, hx, e⟩ := hm ⟨C.e g, gamW_le_one _ hg⟩ hg'.1
  refine ⟨j x, hx, ?_⟩
  change C.e.symm ((x : Δ) : G) = g
  rw [show (x : Δ) = ⟨C.e g, gamW_le_one _ hg⟩ from e, MulEquiv.symm_apply_apply]

theorem comm (C : Cmp S W Γ) (P : S.Cpt) : Commensurated Γ := fun g => by
  obtain ⟨n, hn⟩ := S.B_conj (C.ψ g)⁻¹ C.m₀
  have := C.fin_cong P n
  refine Subgroup.finiteIndex_of_le (H := C.cong n) fun x hx =>
    (smul_coset_eq_iff ⊤).2 ⟨⟨g⁻¹ * x * g, C.le _ (C.ψ_mem.1 ?_)⟩, trivial, rfl⟩
  rw [map_mul, map_mul, map_inv]
  simpa using hn _ hx

end Cmp

/-! ## An external adelic group -/

/-- An external realization `A` of the adelic group outside `W`. -/
structure Real (C : Cmp S W Γ) [TopologicalSpace A] (f : G₀ →* A) where
  c : ∀ v, A →* Gv v
  c_in : ∀ v, v ∈ W → ∀ a, c v a = 1
  c_f : ∀ v, v ∉ W → ∀ g, c v (f g) = S.loc v (C.e g)
  ext : ∀ a b, (∀ v, c v a = c v b) → a = b
  fin : ∀ a, {v | c v a ∉ S.K v S.one}.Finite
  surj : ∀ x : S.GA, ∃ a, ∀ v, v ∉ W → c v a = S.comp v x
  nhds : ∀ m, (S.box c m : Set A) ∈ 𝓝 (1 : A)
  basis : ∀ U ∈ 𝓝 (1 : A), ∃ m, (S.box c m : Set A) ⊆ U

namespace Real

variable [TopologicalSpace A] [IsTopologicalGroup A] {C : Cmp S W Γ} {f : G₀ →* A}
  (R : Real C f)

/-- The embedding into the abstract adelic group. -/
def up : A →* S.GA where
  toFun a := S.mkGA (fun v => R.c v a) (R.fin a)
  map_one' := extGA fun v => map_one (R.c v)
  map_mul' a b := extGA fun v => map_mul (R.c v) a b

/-- The projection from the abstract adelic group. -/
def down : S.GA →* A where
  toFun x := (R.surj x).choose
  map_one' := R.ext _ _ fun v => by
    rw [map_one]
    by_cases hv : v ∈ W
    · exact R.c_in v hv _
    · rw [(R.surj 1).choose_spec v hv, map_one]
  map_mul' x y := R.ext _ _ fun v => by
    rw [map_mul]
    by_cases hv : v ∈ W
    · rw [R.c_in v hv, R.c_in v hv, R.c_in v hv, mul_one]
    · rw [(R.surj _).choose_spec v hv, (R.surj _).choose_spec v hv,
        (R.surj _).choose_spec v hv, map_mul]

theorem c_down (x : S.GA) (v : V) : R.c v (R.down x) = S.comp v (S.proj Wᶜ x) := by
  by_cases hv : v ∈ W
  · rw [R.c_in v hv, S.comp_proj_of_notMem _ (not_not.2 hv)]
  · rw [S.comp_proj_of_mem (W := Wᶜ) _ hv]; exact (R.surj x).choose_spec v hv

theorem down_up (a : A) : R.down (R.up a) = a := R.ext _ _ fun v => by
  rw [c_down]
  by_cases hv : v ∈ W
  · rw [R.c_in v hv, S.comp_proj_of_notMem _ (not_not.2 hv)]
  · rw [S.comp_proj_of_mem (W := Wᶜ) _ hv]; rfl

theorem up_f (g : G₀) : R.up (f g) = C.ψ g := extGA fun v => by
  change R.c v (f g) = S.comp v (S.proj Wᶜ (S.toGA (C.e g)))
  by_cases hv : v ∈ W
  · rw [R.c_in v hv, S.comp_proj_of_notMem _ (not_not.2 hv)]
  · rw [S.comp_proj_of_mem (W := Wᶜ) _ hv]; exact R.c_f v hv g

include R in
theorem down_ψ (g : G₀) : R.down (C.ψ g) = f g := by rw [← R.up_f, R.down_up]

theorem down_mem {m : L} {x : S.GA} (hx : x ∈ S.B m) : R.down x ∈ S.box R.c m :=
  mem_box.2 fun v => by
    rw [c_down]
    by_cases hv : v ∈ W
    · rw [S.comp_proj_of_notMem _ (not_not.2 hv)]; exact one_mem _
    · rw [S.comp_proj_of_mem (W := Wᶜ) _ hv]; exact mem_box.1 hx v

include R in
theorem f_mem {m : L} {g : G₀} : f g ∈ S.box R.c m ↔ C.e g ∈ S.gamW W m := by
  rw [← C.ψ_mem, ← R.up_f, mem_box, mem_box]; rfl

theorem continuous_down : Continuous R.down :=
  continuous_of_continuousAt_one R.down (by
    rw [ContinuousAt, map_one]
    intro U hU
    obtain ⟨m, hm⟩ := R.basis U hU
    refine mem_map.2 (mem_of_superset (S.B_mem_nhds m) fun (x : S.GA) (hx : x ∈ S.B m) => hm (R.down_mem hx)))

theorem isOpen_box (m : L) : IsOpen (S.box R.c m : Set A) :=
  Subgroup.isOpen_of_mem_nhds _ (R.nhds m)

theorem isCompact_box (P : S.Cpt) (m : L) : IsCompact (S.box R.c m : Set A) := by
  have e : (S.box R.c m : Set A) = R.down '' S.B m := by
    refine Set.Subset.antisymm (fun a ha => ⟨R.up a, ?_, R.down_up a⟩) ?_
    · exact mem_box.2 fun v => mem_box.1 (show a ∈ S.box R.c m from ha) v
    · rintro _ ⟨x, hx, rfl⟩; exact R.down_mem hx
  rw [e]
  exact ((S.isCompact_B P).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (S.isOpen_B m)) (box_le_one m)).image R.continuous_down

theorem t2 (R : Real C f) : T2Space A :=
  IsTopologicalGroup.t2Space_of_one_sep fun x hx => by
    by_contra h
    push Not at h
    exact hx (eq_one_of_forall_box R.ext fun m => h _ (R.nhds m))

include R in
theorem dense (hs : S.Approx) : DenseRange f := by
  intro a
  rw [_root_.mem_closure_iff_nhds]
  intro U hU
  obtain ⟨m, hm⟩ := exists_coset_subset (S.box R.c) R.basis hU
  obtain ⟨g, hg⟩ := S.exists_toGA_near hs (R.up a) m
  have := R.down_mem hg
  rw [map_mul, map_inv, R.down_up] at this
  have e : R.down (S.toGA g) = f (C.e.symm g) := by
    rw [← R.down_ψ]
    refine R.ext _ _ fun v => ?_
    rw [c_down, c_down]
    change _ = S.comp v (S.proj Wᶜ (S.proj Wᶜ (S.toGA (C.e (C.e.symm g)))))
    rw [MulEquiv.apply_symm_apply]
    by_cases hv : v ∈ W
    · rw [S.comp_proj_of_notMem _ (not_not.2 hv), S.comp_proj_of_notMem _ (not_not.2 hv)]
    · rw [S.comp_proj_of_mem (W := Wᶜ) _ hv, S.comp_proj_of_mem (W := Wᶜ) _ hv,
        S.comp_proj_of_mem (W := Wᶜ) _ hv]
  rw [e] at this
  exact ⟨_, hm this, _, rfl⟩

include R in
theorem good (P : S.Cpt) : Good Γ f where
  comm := C.comm P
  coarse U hU :=
    let ⟨m, hm⟩ := R.basis U hU
    ⟨C.cong m, C.fin_cong P m, fun _ hx => hm (R.f_mem.2 (C.mem_cong.1 hx))⟩

include R in
theorem exists_compl (P : S.Cpt) (hs : S.Approx) (a : A) : ∃ p ∈ Compl Γ f, p.1 = a := by
  have := R.t2
  have := C.fin_cong P C.m₀
  obtain ⟨T, hT⟩ := exists_cover_of_finiteIndex (C.cong C.m₀)
  have hK := R.isCompact_box P C.m₀
  have hC : IsCompact (⋃ t ∈ T, Abs.coset (S.box R.c C.m₀) (f t)) :=
    T.isCompact_biUnion fun t _ => isCompact_coset hK _
  have hfC : ∀ g ∈ Γ, f g ∈ ⋃ t ∈ T, Abs.coset (S.box R.c C.m₀) (f t) := fun g hg => by
    obtain ⟨t, ht, h⟩ := hT ⟨g, hg⟩
    refine Set.mem_iUnion₂.2 ⟨t, ht, ?_⟩
    have h2 : f ((t : G₀)⁻¹ * g) ∈ S.box R.c C.m₀ := R.f_mem.2 (C.mem_cong.1 h)
    rw [map_mul, map_inv] at h2
    exact h2
  exact (R.good P).exists_compl hK (R.nhds C.m₀) (fun g hg => C.le g (R.f_mem.1 hg)) hC hfC
    (R.dense hs) a

include R in
theorem eq_one (P : S.Cpt) (hc : S.CSPW W) {p : A × TernaryKernel.Cosets.Perm Γ}
    (hp : p ∈ Compl Γ f) (h1 : p.1 = 1) : p = 1 :=
  (R.good P).eq_one_of_openIn (fun H hH =>
    let ⟨m, hm⟩ := C.csp P hc H hH
    ⟨_, R.nhds m, fun g hg => hm g (R.f_mem.1 hg)⟩) hp h1

end Real

end

end LayerLib.Br
