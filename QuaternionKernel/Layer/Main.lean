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

public import QuaternionKernel.Layer.Generic
public import QuaternionKernel.Layer.Transfer
public import QuaternionKernel.Contracts

/-!
# The nonabelian layer of Section 10

If the congruence kernel `C` is nontrivial and topologically perfect, it has a continuous
finite nonabelian simple quotient. Its conjugates under `Ghat` form a layer, and Lemma 6
provides an admissible set of places at which the stabilizer of the base factor splits.
-/

@[expose] public section

open NumberField
open scoped Topology

namespace QuaternionKernel.Layer

noncomputable section

variable {Z : Setup}

/-! ### Admissible places -/

theorem notMem_S_of_adm {B : Fixed Z} {v : Place Z.k} (h : B.Adm v) : v ∉ Z.S :=
  fun hv => h.1 (B.S_sub hv)

theorem not_ram_of_adm {B : Fixed Z} {v : Place Z.k} (h : B.Adm v) : ¬ Z.Ram v :=
  fun hv => h.1 (B.q₀_sub v (B.ram_sub v hv)).1

theorem oddRes_of_adm {B : Fixed Z} {v : Place Z.k} (h : B.Adm v) : OddRes v := fun hv =>
  h.1 (B.small v (by
    rw [show (6 : 𝓞 Z.k) = 3 * 2 by norm_num]
    exact Ideal.mul_mem_left _ _ hv))

/-- The local structure theory at an admissible place. -/
def splitLoc (hloc : LocalTheory Z) {B : Fixed Z} {v : Place Z.k} (h : B.Adm v) :
    SplitLoc Z v :=
  (hloc.2 v (notMem_S_of_adm h) (not_ram_of_adm h) (oddRes_of_adm h)).some

/-- A normal subgroup of `SL₂(k_v)` containing `SL₂(O_v)` is everything. -/
theorem eq_top_of_normal {v : Place Z.k} (S : SplitLoc Z v) (N : Subgroup (SL2v v))
    (hN : N.Normal) (hK : S.K 0 ≤ N) : N = ⊤ := by
  refine (S.normal_le N hN).resolve_right fun h => ?_
  have hmem : upperUnip 1 ∈ S.K 0 := (S.mem_K 0 _).2 fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [VDeep, ent, upperUnip, Matrix.SpecialLinearGroup.transvection_coe]
  have h01 : ent (upperUnip 1 : SL2v v) 0 1 = 1 := by
    simp [ent, upperUnip, Matrix.SpecialLinearGroup.transvection_coe]
  rcases h _ (hK hmem) with h1 | h1 <;> rw [h1] at h01 <;> simp [ent] at h01

/-! ### The inputs of the generic construction -/

/-- `K_v` as a subgroup. -/
def Ksub (hc : CongApi Z) (v : Place Z.k) : Subgroup (Z.Gv v) := (hc.subgroup v 0).choose

theorem mem_Ksub (hc : CongApi Z) {v : Place Z.k} {g : Z.Gv v} :
    g ∈ Ksub hc v ↔ Z.InK v 0 g := (hc.subgroup v 0).choose_spec.1 g

theorem Ksub_eq (hc : CongApi Z) {v : Place Z.k} (S : SplitLoc Z v) :
    Ksub hc v = (S.K 0).comap S.e.toMonoidHom := by
  ext g
  exact (mem_Ksub hc).trans (S.mem_K_iff 0 g).symm

/-- The factors of `G(A_S)`. -/
def factors (X : Completion Z) : AdelicFactors X.A Z.Out fun v => Z.Gv v.1 :=
  ⟨X.comp, X.incl, X.comp_incl, X.comp_incl_ne, X.ext⟩

theorem ext_of_api {X : Completion Z} (hA : X.Api) : Ext X.θ :=
  ⟨X.surjective_θ, X.isOpenMap_θ, hA.compact_C, sep_of_basis X.basisE⟩

open Classical in
/-- The places of a finite set lying outside `S`. -/
def toOut (T : Finset (Place Z.k)) : Finset Z.Out := T.subtype (· ∉ Z.S)

/-- Forgetting that places lie outside `S`. -/
def ofOut (T : Finset Z.Out) : Finset (Place Z.k) := T.map (Function.Embedding.subtype _)

open Classical in
theorem mem_toOut {T : Finset (Place Z.k)} {v : Z.Out} : v ∈ toOut T ↔ v.1 ∈ T :=
  Finset.mem_subtype

theorem mem_ofOut {T : Finset Z.Out} {v : Z.Out} : v.1 ∈ ofOut T ↔ v ∈ T :=
  Finset.mem_map' _

open Classical in
theorem ofOut_toOut {T : Finset (Place Z.k)} (h : ∀ v ∈ T, v ∉ Z.S) : ofOut (toOut T) = T :=
  Finset.subtype_map_of_mem h

/-- The local inputs and Lemma 6 for a completion. -/
def localInput (hc : CongApi Z) (hloc : LocalTheory Z) {B : Fixed Z} (hmov : MovingSet B)
    {X : Completion Z} (hA : X.Api) {m : ℕ} (hm : B.r < m) :
    LocalInput X.θ (factors X) fun Q => B.AdmSet m (ofOut Q) where
  K v := Ksub hc v.1
  good v := B.Adm v.1
  no_finiteIndex _ hv := no_finiteIndex_of_equiv (splitLoc hloc hv).e (splitLoc hloc hv).no_finiteIndex
  maximal _ hv := by
    rw [Ksub_eq hc (splitLoc hloc hv)]
    exact maximal_of_equiv (splitLoc hloc hv).e (splitLoc hloc hv).maximal
  normal_eq_top _ hv := by
    rw [Ksub_eq hc (splitLoc hloc hv)]
    exact normal_eq_top_of_equiv (splitLoc hloc hv).e (eq_top_of_normal (splitLoc hloc hv))
  tail U hU := by
    obtain ⟨V₀, hV₀⟩ := hA.tail U hU
    refine ⟨toOut V₀, fun v hv g hg => hV₀ (X.incl v g) fun w => ?_⟩
    by_cases h : w = v
    · subst h
      rw [X.comp_incl]
      exact ⟨(mem_Ksub hc).1 hg, fun h' => absurd (mem_toOut.2 h') hv⟩
    · rw [X.comp_incl_ne v w h]
      exact ⟨(mem_Ksub hc).1 (one_mem _), fun _ => rfl⟩
  moving N hle hN hcl hnc Mov hMov V₀ := by
    obtain ⟨Qv, hadm, hQv⟩ := hmov X N ⟨hle, hN, hcl⟩
      (fun h => hnc fun e c hc => h c hc e) {w | ∃ hw : w ∉ Z.S, (⟨w, hw⟩ : Z.Out) ∈ Mov}
      (fun w hw hn => ⟨notMem_S_of_adm hw, not_ram_of_adm hw,
        hMov ⟨w, notMem_S_of_adm hw⟩ hw fun h => hn ⟨_, h⟩⟩)
      m hm.le (ofOut V₀)
    refine ⟨toOut Qv, ?_, fun v hv => ?_⟩
    · rwa [ofOut_toOut fun w hw => notMem_S_of_adm (hadm.2.1 w hw)]
    · obtain ⟨⟨_, h₁⟩, h₂⟩ := hQv v.1 (mem_toOut.1 hv)
      exact ⟨h₁, fun h => h₂ (mem_ofOut.2 h)⟩

/-- **The nonabelian layer.** -/
theorem layer : QuaternionKernel.Contract.Layer := by
  intro Z _ hG hloc hD B X m hm hC hperf
  obtain ⟨-, -, -, hc, hA⟩ := hG
  obtain ⟨L⟩ := nonempty_data (ext_of_api (hA X)) (localInput hc hloc (hD.2 B) (hA X) hm)
    hC hperf
  exact ⟨{
    Φ := L.Φ
    nonab := L.nonab
    Qv := ofOut L.Q
    adm := L.admQ
    I := L.I
    i₀ := L.i₀
    open_stab := L.open_stab
    split := fun v hv x => (L.split v (mem_ofOut.1 hv) x).trans
      (and_congr_left' (mem_Ksub hc))
    f := L.f
    f_open := L.f_open
    joint := L.joint
    α := L.α
    α_spec := fun e i c => L.α_spec e i c
    open_inner := L.open_inner }⟩

end

end QuaternionKernel.Layer
