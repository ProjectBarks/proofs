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

public import FunctionFieldKernel.Abelian.Window
public import FunctionFieldKernel.Abelian.Chars

/-!
# Extending characters, and joint surjectivity
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace AbelianLayer

open Module Submodule
open scoped Topology

noncomputable section

section

variable {X : Ext} {l : ℕ}

/-! ## Extensions -/

/-- `φ` is a continuous character of `θ⁻¹(B)` extending `y`. -/
structure IsExt (B : Subgroup X.A) (y : X.C → ZMod l) (φ : X.E → ZMod l) : Prop where
  mul : ∀ a b, X.θ a ∈ B → X.θ b ∈ B → φ (a * b) = φ a + φ b
  cont : ∃ O : Subgroup X.E, IsOpen (O : Set X.E) ∧ ∀ e ∈ O, X.θ e ∈ B → φ e = 0
  eq : ∀ c : X.C, φ c = y c

theorem θ_C_mem (B : Subgroup X.A) (c : X.C) : X.θ c ∈ B := by
  rw [MonoidHom.mem_ker.mp c.2]; exact B.one_mem

theorem IsExt.extends {B : Subgroup X.A} {y : X.C → ZMod l} {φ : X.E → ZMod l}
    (h : IsExt B y φ) : X.Extends (B : Set X.A) y := by
  obtain ⟨O, hO, hφ⟩ := h.cont
  refine ⟨φ, ⟨fun a ha b hb => h.mul a b ha hb, ?_⟩, h.eq⟩
  let P : Subgroup X.E := B.comap X.θ
  have h1 : φ 1 = 0 := by simpa using h.mul 1 1 (by simp) (by simp)
  let Z : Subgroup P :=
    { carrier := {e | φ e = 0}
      one_mem' := h1
      mul_mem' := fun {a b} ha hb => by
        change φ (a * b) = 0
        rw [h.mul _ _ a.2 b.2, show φ a = 0 from ha, show φ b = 0 from hb, add_zero]
      inv_mem' := fun {a} ha => by
        change φ (a : X.E)⁻¹ = 0
        have := h.mul a (a : X.E)⁻¹ a.2 (P.inv_mem a.2)
        rw [mul_inv_cancel, h1, show φ a = 0 from ha, zero_add] at this
        exact this.symm }
  exact Subgroup.isOpen_mono (H₁ := O.subgroupOf P) (H₂ := Z) (fun e he => hφ e he e.2)
    (hO.preimage continuous_subtype_val)

variable [Fact l.Prime]

/-- The characters extending to `θ⁻¹(B)`. -/
def extSub (l : ℕ) [Fact l.Prime] (B : Subgroup X.A) : Submodule (ZMod l) (W X l) where
  carrier := {y | ∃ φ, IsExt B y.1 φ}
  zero_mem' := ⟨0, fun _ _ _ _ => by simp, ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    obtain ⟨O, hO, h1⟩ := hφ.cont
    obtain ⟨O', hO', h2⟩ := hψ.cont
    exact ⟨φ + ψ, fun a b ha hb => by simp only [Pi.add_apply, hφ.mul a b ha hb, hψ.mul a b ha hb]; ring,
      ⟨O ⊓ O', hO.inter hO', fun e he hB => by simp [h1 e he.1 hB, h2 e he.2 hB]⟩,
      fun c => by simp [hφ.eq, hψ.eq]⟩
  smul_mem' := by
    rintro t _ ⟨φ, hφ⟩
    obtain ⟨O, hO, h1⟩ := hφ.cont
    exact ⟨t • φ, fun a b ha hb => by simp [hφ.mul a b ha hb, mul_add],
      ⟨O, hO, fun e he hB => by simp [h1 e he hB]⟩, fun c => by simp [hφ.eq]⟩

theorem extends_of_mem {B : Subgroup X.A} {y : W X l} (h : y ∈ extSub l B) :
    X.Extends (B : Set X.A) y.1 :=
  let ⟨_, hφ⟩ := h; hφ.extends

/-- Translating by an element normalizing `B` preserves extendability. -/
theorem repA_mem_extSub {B : Subgroup X.A} {a : X.A} (ha : ∀ b ∈ B, a⁻¹ * b * a ∈ B)
    {y : W X l} (hy : y ∈ extSub l B) : repA X l a y ∈ extSub l B := by
  obtain ⟨φ, hφ⟩ := hy
  obtain ⟨O, hO, h1⟩ := hφ.cont
  rw [repA_eq]
  set e := lift a
  have hB : ∀ x, X.θ x ∈ B → X.θ (e⁻¹ * x * e) ∈ B := fun x hx => by
    simpa [e, θ_lift] using ha _ hx
  refine ⟨fun x => φ (e⁻¹ * x * e), fun x z hx hz => ?_, ?_, fun c => ?_⟩
  · rw [show e⁻¹ * (x * z) * e = e⁻¹ * x * e * (e⁻¹ * z * e) by group]
    exact hφ.mul _ _ (hB x hx) (hB z hz)
  · refine ⟨O.comap (MulAut.conj e⁻¹).toMonoidHom, ?_, fun x hx hxB => h1 _ ?_ (hB x hxB)⟩
    · exact hO.preimage (show Continuous fun x : X.E => e⁻¹ * x * e⁻¹⁻¹ by fun_prop)
    · simpa using hx
  · rw [repE_apply, ← hφ.eq]
    simp [Ext.cj]

/-- **Lemma 22, core.** If `O` is an open subgroup fixing `y` and meeting `C` inside the
kernel of `y`, then `y` extends to `θ⁻¹(B)` for every subgroup `B ⊆ θ(O)`. -/
theorem mem_extSub_of_open {y : W X l} {O : Subgroup X.E} (hO : IsOpen (O : Set X.E))
    (hker : ∀ c : X.C, (c : X.E) ∈ O → y.1 c = 0) (hfix : ∀ e ∈ O, X.θ e ∈ stab (repA X l) y)
    {B : Subgroup X.A} (hm : ∀ a ∈ B, ∃ e ∈ O, X.θ e = a) : y ∈ extSub l B := by
  classical
  -- `φ (o c) = y c`
  let D : X.E → X.C → Prop := fun x c => x * (c : X.E)⁻¹ ∈ O
  have hD : ∀ x, X.θ x ∈ B → ∃ c, D x c := fun x hx => by
    obtain ⟨o, ho, hox⟩ := hm _ hx
    refine ⟨⟨o⁻¹ * x, by simp [hox]⟩, ?_⟩
    simpa [D] using ho
  have hwd : ∀ x (c d : X.C), D x c → D x d → y.1 c = y.1 d := fun x c d hc hd => by
    have : ((c * d⁻¹ : X.C) : X.E) ∈ O := by
      have := O.mul_mem (O.inv_mem hc) hd
      simpa [mul_assoc] using this
    have := hker _ this
    rwa [W.map_mul, W.map_inv, add_neg_eq_zero] at this
  let φ : X.E → ZMod l := fun x => if h : ∃ c, D x c then y.1 h.choose else 0
  have hφ : ∀ x c, D x c → φ x = y.1 c := fun x c hc => by
    have h : ∃ c, D x c := ⟨c, hc⟩
    simp only [φ, h, dite_true]
    exact hwd x _ c h.choose_spec hc
  refine ⟨φ, fun a b ha hb => ?_, ⟨O, hO, fun e he _ => ?_⟩, fun c => hφ c c (by simp [D])⟩
  · obtain ⟨c, hc⟩ := hD a ha
    obtain ⟨d, hd⟩ := hD b hb
    set o := b * (d : X.E)⁻¹ with ho
    have hcd : D (a * b) (X.cj o⁻¹ c * d) := by
      have := O.mul_mem hc hd
      convert this using 1
      simp only [Ext.cj, Subgroup.coe_mul, ho]; group
    have hinv : X.Fixes o⁻¹ y.1 := fixes_of_mem_stab (hfix _ (O.inv_mem hd))
    rw [hφ _ _ hcd, hφ _ _ hc, hφ _ _ hd, W.map_mul, hinv]
  · rw [hφ e 1 (by simpa [D] using he), W.map_one]

/-- A common open subgroup for finitely many characters. -/
theorem exists_open_ext {ι : Type*} [Finite ι] (y : ι → W X l) :
    ∃ U : Subgroup X.A, (∃ O : Subgroup X.E, IsOpen (O : Set X.E) ∧ O.map X.θ = U) ∧
      (∀ i, ∀ a ∈ U, a ∈ stab (repA X l) (y i)) ∧
      ∀ B : Subgroup X.A, B ≤ U → ∀ i, y i ∈ extSub l B := by
  choose O hO hker hfix using fun i => exists_open_fix (y i)
  have hU : IsOpen ((⨅ i, O i : Subgroup X.E) : Set X.E) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hO
  have hm' : ∀ i, ∀ a ∈ (⨅ i, O i : Subgroup X.E).map X.θ, ∃ e ∈ O i, X.θ e = a := by
    rintro i _ ⟨e, he, rfl⟩; exact ⟨e, Subgroup.mem_iInf.mp he i, rfl⟩
  exact ⟨_, ⟨_, hU, rfl⟩, fun i a ha => by obtain ⟨e, he, rfl⟩ := hm' i a ha; exact hfix i e he,
    fun B hB i => mem_extSub_of_open (hO i) (hker i) (hfix i) fun a ha => hm' i a (hB ha)⟩

/-- **Lemma 22, translation.** Translating by an element commuting with `B` preserves
extendability. -/
theorem repA_mem_extSub_of_commute {B : Subgroup X.A} {a : X.A}
    (ha : ∀ b ∈ B, Commute a b) {y : W X l} (hy : y ∈ extSub l B) :
    repA X l a y ∈ extSub l B :=
  repA_mem_extSub (fun b hb => by rwa [mul_assoc, ← (ha b hb).eq, inv_mul_cancel_left]) hy

/-- Translating by an element carrying `B` into `B₀` carries characters extending over
`B₀` to characters extending over `B`. -/
theorem repA_mem_extSub' {B B₀ : Subgroup X.A} {a : X.A} (ha : ∀ b ∈ B, a⁻¹ * b * a ∈ B₀)
    {y : W X l} (hy : y ∈ extSub l B₀) : repA X l a y ∈ extSub l B := by
  obtain ⟨φ, hφ⟩ := hy
  obtain ⟨O, hO, h1⟩ := hφ.cont
  rw [repA_eq]
  set e := lift a
  have hB : ∀ x, X.θ x ∈ B → X.θ (e⁻¹ * x * e) ∈ B₀ := fun x hx => by
    simpa [e, θ_lift] using ha _ hx
  refine ⟨fun x => φ (e⁻¹ * x * e), fun x z hx hz => ?_, ?_, fun c => ?_⟩
  · rw [show e⁻¹ * (x * z) * e = e⁻¹ * x * e * (e⁻¹ * z * e) by group]
    exact hφ.mul _ _ (hB x hx) (hB z hz)
  · refine ⟨O.comap (MulAut.conj e⁻¹).toMonoidHom, ?_, fun x hx hxB => h1 _ ?_ (hB x hxB)⟩
    · exact hO.preimage (show Continuous fun x : X.E => e⁻¹ * x * e⁻¹⁻¹ by fun_prop)
    · simpa using hx
  · rw [repE_apply, ← hφ.eq]
    simp [Ext.cj]

/-- **Lemma 20(a), extension form.** If the seed extends over `B₀` and every element
spanning the window carries `B` into `B₀`, the whole window extends over `B`. -/
theorem Seed.win_le_extSub {H : Type} [Group H] {L : Loc H} {ι : H →* X.A} {Kc R : Subgroup X.A}
    (S : Seed L (repA X l) ι R) {B B₀ : Subgroup X.A} (hw : S.w ∈ extSub l B₀) {n : ℕ}
    (h : ∀ k ∈ Kc, ∀ g ∈ L.ball n, ∀ b ∈ B, (k * ι g)⁻¹ * b * (k * ι g) ∈ B₀) :
    S.win Kc n ≤ extSub l B :=
  S.win_le fun k hk g hg => repA_mem_extSub' (h k hk g hg) hw

end

/-! ## From rank to jointly surjective characters -/

section Rank

variable {X : Ext} {l : ℕ} [Fact l.Prime]

theorem W.sum_apply {ι : Type*} (s : Finset ι) (f : ι → W X l) (c : X.C) :
    (∑ i ∈ s, f i).1 c = ∑ i ∈ s, (f i).1 c := by
  simp

/-- Linearly independent characters are jointly surjective. -/
theorem surjective_of_indep {k : ℕ} (f : Fin k → W X l)
    (hf : LinearIndependent (ZMod l) f) :
    Function.Surjective fun (c : X.C) i => (f i).1 c := by
  let S : Submodule (ZMod l) (Fin k → ZMod l) :=
    AddSubgroup.toZModSubmodule l
      { carrier := Set.range fun (c : X.C) i => (f i).1 c
        zero_mem' := ⟨1, funext fun i => W.map_one (f i)⟩
        add_mem' := by
          rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
          exact ⟨c * d, funext fun i => W.map_mul (f i) c d⟩
        neg_mem' := by
          rintro _ ⟨c, rfl⟩
          exact ⟨c⁻¹, funext fun i => W.map_inv (f i) c⟩ }
  by_contra hne
  have hS : S < ⊤ := lt_top_iff_ne_top.2 fun h => hne fun v => (h ▸ mem_top : v ∈ S)
  obtain ⟨φ, hφ, hle⟩ := exists_le_ker_of_lt_top S hS
  have hexp : ∀ v : Fin k → ZMod l, φ v = ∑ i, φ (Pi.single i 1) * v i := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [mul_comm]
  have h0 : ∑ i, φ (Pi.single i 1) • f i = 0 := W.ext' fun c => by
    rw [W.sum_apply]
    exact (hexp fun i => (f i).1 c).symm.trans (hle ⟨c, rfl⟩)
  have := Fintype.linearIndependent_iff.1 hf _ h0
  refine hφ (LinearMap.ext fun v => ?_)
  rw [hexp]
  simp [this]

/-- The rank bound in the form of jointly surjective differences. -/
theorem exists_surjective_of_le_dispRank {Y : Submodule (ZMod l) (W X l)} {e : X.E} {k : ℕ}
    (hk : k ≤ dispRank (repA X l) Y (X.θ e⁻¹)) :
    ∃ y : Fin k → W X l, (∀ i, y i ∈ Y) ∧
      Function.Surjective fun (c : X.C) i => (y i).1 (X.cj e c) - (y i).1 c := by
  obtain ⟨y, hy, hind⟩ := exists_indep_disp hk
  refine ⟨y, hy, ?_⟩
  have hT : ∀ z c, (repA X l (X.θ e⁻¹) z - z).1 c =
      z.1 (X.cj e c) - z.1 c := fun z c => by
    change (repA X l (X.θ e⁻¹) z).1 c - z.1 c = _
    rw [repA_θ, repE_apply, inv_inv]
  simpa only [hT] using surjective_of_indep _ hind

end Rank

end

end AbelianLayer
