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
public import DegreeSixKernel.LayerExclusion.AB.Site
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Exclusion of abelian layers. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open LayerExclusion.L
open scoped commutatorElement

namespace AB

section Gen
variable {X : Ext} {l : ℕ} [Fact l.Prime]

theorem exists_char' {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (e : G ≃* X.C) (he : Continuous e.symm) (h : (commutator G).topologicalClosure ≠ ⊤) :
    ∃ l : ℕ, l.Prime ∧ ∃ (y : W X l) (c : X.C), y.1 c ≠ 0 :=
  exists_char fun h' => h (closure_eq_top_of_equiv e he h')

theorem not_mem_layer {y : W X l} {c : X.C} (hc : y.1 c ≠ 0) : (c : X.E) ∉ layer X l :=
  fun h => hc (mem_layer.1 h y)

theorem not_mem_oLay {y : W X l} {a : X.A} (h : repA X l a y ≠ y) :
    ∃ c ∈ X.C, c ∉ oLay y := by
  by_contra hne
  push Not at hne
  have h0 : y = 0 := W.ext' fun c => by
    have := mem_oLay.1 (hne c c.2) 1
    rwa [map_one] at this
  exact h (by rw [h0, map_zero])

theorem layer_normal : (layer X l).Normal := inferInstance
theorem oLay_normal (y : W X l) : (oLay y).Normal := inferInstance

theorem exists_lift_oLay' {y : W X l} {D : Subgroup X.A} [D.Normal] (h : D ≤ stab (repA X l) y)
    {d : X.A} (hd : d ∈ D) : ∃ e : X.E, X.θ e = d ∧ ∀ c ∈ X.C, cm e c ∈ oLay y :=
  exists_lift_oLay (mem_orbitKer_of_le h hd)

theorem cast_ne_zero {p : ℕ} (hp : p.Prime) (h : p ≠ l) : (p : ZMod l) ≠ 0 := fun h0 =>
  h ((Nat.prime_dvd_prime_iff_eq Fact.out hp).1 ((ZMod.natCast_eq_zero_iff _ _).1 h0)).symm

theorem inv_pos' : (0 : ℝ) < 1 / l := one_div_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)

theorem inv_lt_one' : (1 / l : ℝ) < 1 :=
  (div_lt_one (by exact_mod_cast (Fact.out : l.Prime).pos)).2
    (by exact_mod_cast (Fact.out : l.Prime).one_lt)

end Gen

theorem exists_of_abundant {M : Set ℕ} (h : Abundant M) : ∃ p, p ∈ M := by
  obtain ⟨Y, ⟨S, hS, hM⟩, hY⟩ := ((h 1 0 one_ne_zero (Nat.coprime_one_right _) 1).and
    (eventually_ge_atTop (3 : ℝ))).exists
  have hpos : 0 < Real.log Y := Real.log_pos (by linarith)
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by linarith) hS))
  exact ⟨p, (hM p hp).1⟩

variable {Z : Setup}

/-- If `C₀` is not topologically perfect, `(commutator C₀)` is not dense. -/
theorem not_topPerfect (Cx : Ctx Z) (h : ¬ Cx.X.C0Perfect) :
    (commutator Cx.X.C0).topologicalClosure ≠ ⊤ := fun h' => h (by
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_self _)
    Cx.isClosed_C0) fun c hc => ?_
  have hle : commutator Cx.X.C0 ≤ ⁅Cx.X.C0, Cx.X.C0⁆.comap Cx.X.C0.subtype :=
    Subgroup.commutator_le.2 fun a _ b _ => Subgroup.commutator_mem_commutator a.2 b.2
  have h2 : (⟨c, hc⟩ : Cx.X.C0) ∈ (commutator Cx.X.C0).topologicalClosure :=
    h' ▸ Subgroup.mem_top _
  exact Subgroup.topologicalClosure_minimal _
    (hle.trans (Subgroup.comap_mono (Subgroup.le_topologicalClosure _)))
    ((Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val) h2)

variable {Cx : Ctx Z}

theorem not_central_ofT {N : Subgroup Cx.TE} (hle : N ≤ Cx.θT.ker) (hcl : IsClosed (N : Set Cx.TE))
    {c : Cx.TE} (hc : c ∈ Cx.θT.ker) (hcN : c ∉ N) : ¬ Cx.X.Central (Cx.ofT N) := fun h =>
  hcN ((Cx.mem_ofT_iff hle hc).2 (Cx.C0_le_of_central (hcl.preimage Tw.continuous_inl) h
    (Cx.mem_ker_θT.1 hc).1))

variable {l : ℕ} [Fact l.Prime]

/-- Some `E_v'` moves some character. -/
theorem exists_seed {y : Ch Cx l} {c : Cx.θT.ker} (hc : y.1 c ≠ 0) :
    ∃ (y : Ch Cx l) (a : Cx.TB), ρA Cx l a y ≠ y := by
  by_contra hne
  push Not at hne
  have : (layer (extOf Cx) l : Subgroup Cx.TE).Normal := layer_normal
  obtain ⟨hle, -, hcl⟩ := isLayer (X := extOf Cx) (l := l)
  have hN := Cx.isLayer_ofT (N := layer (extOf Cx) l) hle hcl
  obtain ⟨_, v, -, hr, hz⟩ := exists_of_abundant (Cx.dens Cx.X _ hN
    (not_central_ofT hle hcl c.2 (not_mem_layer hc)))
  exact hz ⟨hr, Cx.fixes_ofT (not_an Cx.hO hr) fun b _ =>
    exists_lift_centralizing (X := extOf Cx) (l := l) (fun y => hne y (Tw.inl b))⟩

theorem exists_mov {y : Ch Cx l} {v : Place} (hv : ¬ Z.An v)
    (hZ : ¬ Cx.X.Fixes (Cx.ofT (oLay y)) v) :
    ∃ g, ∀ b ∈ stE y, Cx.π b ≠ Cx.X.incl v g := by
  by_contra h
  push Not at h
  have : (oLay y : Subgroup Cx.TE).Normal := oLay_normal y
  have hle : Cx.DT v ≤ stab (ρA Cx l) y := by
    rintro _ ⟨b, hb, rfl⟩
    exact (Cx.Dv'_le_commutator h).trans (Subgroup.commutator_le_self _) hb
  exact hZ (Cx.fixes_ofT hv fun b hb => exists_lift_oLay' (X := extOf Cx) (D := Cx.DT v) hle
    (mem_inT hb))

theorem exists_lev_T {U : Subgroup Cx.TB} (hU : IsOpen (U : Set Cx.TB)) :
    ∃ m : Lev, ∀ x ∈ Cx.K (Cx.spl.n.mul m), (Tw.inl (Cx.spl.sg x) : Cx.TB) ∈ U := by
  obtain ⟨m, hm⟩ := Cx.exists_lev_sg (U := (U.comap Tw.inl : Subgroup Cx.Ec))
    ((isOpen_comap_inl hU).mem_nhds (one_mem _))
  exact ⟨m, fun x hx => (hm x hx).1⟩

theorem false_of_seed {y : Ch Cx l} {a : Cx.TB} (ha : ρA Cx l a y ≠ y) : False := by
  have : (oLay y : Subgroup Cx.TE).Normal := oLay_normal y
  obtain ⟨c, hc, hcN⟩ := not_mem_oLay ha
  have hcl := isClosed_oLay y
  have hN := Cx.isLayer_ofT (oLay_le y) hcl
  obtain ⟨U, ⟨O, hO, rfl⟩, hfix, hext⟩ := exists_open_ext1 y
  obtain ⟨m, hin⟩ := exists_lev_T (U := O.map Cx.θT) (Cx.isOpenMap_θT _ hO)
  refine Cx.false_of_sites' hN (not_central_ofT (oLay_le y) hcl hc hcN) m {l} (l ^ 2)
    (inv_pos' (l := l)) (inv_lt_one' (l := l)) fun v hv c₀ hcov n hn => ?_
  let A : ASite (Cx.site hN (not_central_ofT (oLay_le y) hcl hc hcN) m {l} hv) l :=
    ⟨y, fun x hx => hfix (hin x hx), hext _ (by
      rintro _ ⟨b, hb, rfl⟩
      rw [Cx.eq_sg_of_mem hb]; exact hin _ (Site.Os_mem_K _ (vout_le_Os hb))),
      exists_mov (not_an Cx.hO hv.2.2.2.2.2) (Cx.exists_moving hv.1).2,
      cast_ne_zero (prime_prime v) fun e => hv.2.2.2.1 (Finset.mem_singleton.2 e)⟩
  obtain ⟨T, hT, hT'⟩ := hcov (1 + 3 * (2 * n))
  exact A.window hn hT hT'

theorem false_of_not_perfect (Cx : Ctx Z) (h : ¬ Cx.X.C0Perfect) : False := by
  obtain ⟨l, hl, y, c, hc⟩ := exists_char' (X := extOf Cx) Cx.kT Cx.continuous_kT_symm
    (not_topPerfect Cx h)
  have := Fact.mk hl
  obtain ⟨y, a, ha⟩ := exists_seed (Cx := Cx) hc
  exact false_of_seed ha

end AB

/-- **Exclusion of abelian layers.** -/
theorem abelian : Contract.Abelian := fun _ h X => by
  by_contra hC
  exact AB.false_of_not_perfect (Ctx.mk' h X) hC

end

end LayerExclusion
end
