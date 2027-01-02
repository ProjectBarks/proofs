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

public import HomologyGrowth.ReductionTheory.Coord
public import HomologyGrowth.Shared.Torus

@[expose] public section

/-!
# The full unitary block group and a single denominator for `S`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open NumberField IsDedekindDomain HomologyGrowth Module Shared FormTheory
open scoped Matrix

noncomputable section

section Supp
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinPlace F)}

/-- `s` is supported in `S` and every element supported in `S` divides a power of `s`. -/
def IsShift (S : Finset (FinPlace F)) (s : 𝓞 F) : Prop :=
  SuppIn S s ∧ ∀ a, SuppIn S a → ∃ k : ℕ, a ∣ s ^ k

theorem exists_isShift (S : Finset (FinPlace F)) : ∃ s, IsShift S s := by
  classical
  choose a ha0 ha using fun v : FinPlace F => exists_mem_unique_prime v
  have hs : SuppIn S (∏ v ∈ S, a v) := by
    induction S using Finset.induction_on with
    | empty => simpa using suppIn_one
    | insert v S hv ih =>
      rw [Finset.prod_insert hv]
      exact SuppIn.mul' ⟨ha0 v, fun w hw => by rw [(ha v w).1 hw]; simp⟩
        ⟨ih.1, fun w hw => Finset.mem_insert_of_mem (ih.2 w hw)⟩
  refine ⟨_, hs, fun c hc => ?_⟩
  have : ∏ v ∈ S, a v ∈ (Ideal.span {c}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP, hPp⟩
    have hcP : c ∈ P := hP (Ideal.mem_span_singleton_self c)
    let v : FinPlace F := ⟨P, hPp, fun e => hc.1 (by simpa [e] using hcP)⟩
    exact Ideal.mem_of_dvd P (Finset.dvd_prod_of_mem a (hc.2 v hcP)) ((ha v v).2 rfl)
  obtain ⟨k, hk⟩ := this
  exact ⟨k, Ideal.mem_span_singleton.1 hk⟩

end Supp

variable (X : Sp)

/-- The isometries of arbitrary determinant preserving the blocks `B`, fixing `Z` and
stabilizing `L_S`. -/
def grp (S : Finset (FinPlace X.F)) (L : X.Lat) (B : Set X.Sub) (Z : X.Sub) : Subgroup X.GLV :=
  X.pres (X.ugrp B) fun (i : Option Z) x => i.elim (InLS S L x) fun z => x = z.1

variable {X} {S : Finset (FinPlace X.F)} {L : X.Lat} {B : Set X.Sub} {Z : X.Sub}

theorem mem_grp {g : X.GLV} : g ∈ grp X S L B Z ↔ g ∈ X.h.isom ∧
    (∀ W ∈ B, ∀ x, X.act g x ∈ W ↔ x ∈ W) ∧ (∀ x, InLS S L (X.act g x) ↔ InLS S L x) ∧
    ∀ x ∈ Z, X.act g x = x :=
  ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun W hW => h2 ⟨W, hW⟩, h3 none,
      fun x hx => (h3 (some ⟨x, hx⟩) x).2 rfl⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, fun W => h2 W W.2⟩, fun i x => by
      rcases i with _ | ⟨z, hz⟩
      · exact h3 x
      · change X.act g x = z ↔ x = z
        refine ⟨fun e => ?_, fun e => e ▸ h4 z hz⟩
        exact (toAut g).injective (e.trans (h4 z hz).symm)⟩⟩

theorem glv_ext {g k : X.GLV} (h : ∀ x, X.act g x = X.act k x) : g = k :=
  toAut_injective (LinearEquiv.ext h)

theorem act_inv_act (g : X.GLV) (x : X.V) : X.act g⁻¹ (X.act g x) = x := by
  rw [← X.act_mul, inv_mul_cancel, X.act_one]

theorem act_ofAut (f : AutV X.D X.m) (x : X.V) : X.act (ofAut f) x = f x := ofEnd_mulVec _ x

/-- `toAut g` as an `F`-linear map. -/
def linF (g : X.GLV) : X.V →ₗ[X.F] X.V := (toAut g : EndV X.D X.m).restrictScalars X.F

/-- Membership in `grp` from one-sided conditions. -/
theorem mem_grp' {g : X.GLV} (h1 : g ∈ X.h.isom) (h2 : ∀ W ∈ B, ∀ x ∈ W, X.act g x ∈ W)
    (h3 : ∀ x ∈ L, InLS S L (X.act g x)) (h3' : ∀ x ∈ L, InLS S L (X.act g⁻¹ x))
    (h4 : ∀ x ∈ Z, X.act g x = x) : g ∈ grp X S L B Z := by
  refine mem_grp.2 ⟨h1, fun W hW x => ?_, fun x => ⟨fun hx => ?_, inLS_map (linF g) h3⟩, h4⟩
  · have := Form.act_eq_iff (g := toAut g) (W := W) |>.2 (h2 W hW)
    have e := Form.mem_act (g := toAut g) (W := W) (x := x)
    rwa [this] at e
  · have := inLS_map (linF g⁻¹) h3' hx
    change InLS S L (X.act g⁻¹ (X.act g x)) at this
    rwa [act_inv_act] at this

theorem inLS_act {g : X.GLV} (hg : g ∈ grp X S L B Z) {x : X.V} (hx : x ∈ L) :
    InLS S L (X.act g x) := ((mem_grp.1 hg).2.2.1 x).2 (inLS_of_mem hx)

/-- The block group of the stabilizer is the kernel part of `grp`. -/
theorem mem_bgrp_stab {g : X.Grp} :
    g ∈ X.bgrp (stab (G X.E X.d X.h) S L) B Z ↔ (g : X.GLV) ∈ grp X S L B Z := by
  rw [mem_grp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨G_le_isom X.h g.2, h2, fun x => ⟨fun hx => ?_, fun hx => (h1 x hx).1⟩, h3⟩
    have : InLS S L (X.act (g : X.GLV)⁻¹ (X.act g x)) := (h1 _ hx).2
    rwa [act_inv_act] at this
  · rintro ⟨-, h2, h3, h4⟩
    refine ⟨fun x hx => ⟨(h3 x).2 hx, (h3 _).1 ?_⟩, h2, h4⟩
    change InLS S L (X.act g (X.act (g : X.GLV)⁻¹ x))
    rwa [X.act_act_inv]

/-! ### Denominators -/

theorem inLS_iff {s : 𝓞 X.F} (hs : IsShift S s) {x : X.V} :
    InLS S L x ↔ ∃ k : ℕ, ((s ^ k : 𝓞 X.F) : X.F) • x ∈ L := by
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨k, c, hc⟩ := hs.2 a ha
    refine ⟨k, ?_⟩
    have := smul_int_mem L c hx
    rw [smul_smul, mul_comm] at this
    rw [hc]; push_cast; exact this
  · rintro ⟨k, hk⟩
    exact ⟨s ^ k, SuppIn.pow' hs.1 k, hk⟩

theorem shift_mono {s : 𝓞 X.F} {x : X.V} {k l : ℕ} (hkl : k ≤ l)
    (h : ((s ^ k : 𝓞 X.F) : X.F) • x ∈ L) : ((s ^ l : 𝓞 X.F) : X.F) • x ∈ L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hkl
  have := smul_int_mem L (s ^ d) h
  rw [smul_smul] at this
  rw [pow_add]; push_cast; push_cast at this; exact this

theorem exists_shift_all {s : 𝓞 X.F} (hs : IsShift S s) (hL : L.FG) (f : X.V →ₗ[X.F] X.V)
    (hf : ∀ x ∈ L, InLS S L (f x)) : ∃ k : ℕ, ∀ x ∈ L, ((s ^ k : 𝓞 X.F) : X.F) • f x ∈ L := by
  obtain ⟨t, rfl⟩ := hL
  obtain ⟨k, hk⟩ := exists_common_nat (ι := t) (fun x k => ((s ^ k : 𝓞 X.F) : X.F) • f x ∈ Submodule.span _ t)
    (fun _ _ _ => shift_mono) fun x => (inLS_iff hs).1 (hf x (Submodule.subset_span x.2))
  refine ⟨k, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact hk ⟨x, hx⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul X.F a x, map_smul, smul_comm]; exact smul_int_mem _ a hx


end

end ReductionTheory
