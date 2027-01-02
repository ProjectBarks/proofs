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

public import HomologyGrowth.Defs
public import HomologyGrowth.Shared.Base

@[expose] public section

/-!
# The intermediate statements of the proof

`Sp` bundles a form over a central division algebra `D` of degree `d` over `E`, with an
`F`-linear involution. In types (O), (C), (D) one has `E = F`; in types (O), (U), `D = E`.
-/

set_option autoImplicit false

open NumberField HomologyGrowth
open scoped Matrix

namespace Shared

noncomputable section

/-! ## Section 2 -/

/-- A cheap rebuilding theory whose weight `n + 1` gives vanishing in degrees `≤ n`. -/
def CheapC : Prop :=
  ∃ T : Theory, ∀ (Γ : Type) [Group Γ] (n : ℕ), T.Ch Γ (n + 1) → Vanishes Γ n

/-! ## Abstract acyclicity -/

/-- Solomon–Tits and Lemma 4.3. -/
def SelC : Prop :=
  ∀ (D V : Type) [DivisionRing D] [AddCommGroup V] [Module D V] [Module.Finite D V]
    (A B : Submodule D V) (R : Finset ℕ), A ≤ B →
    R ⊆ Finset.Ioo (Module.finrank D A) (Module.finrank D B) →
    Acyc (ordC {W | A < W ∧ W < B ∧ Module.finrank D W ∈ R}) R.card

/-- A modular lattice with an orthocomplement and additive signature indices `(p, q)`. -/
structure SigLat (α : Type) [CompleteLattice α] where
  perp : α → α
  p : α → ℕ
  q : α → ℕ
  perp_perp : ∀ a, perp (perp a) = a
  perp_anti : ∀ a b, a ≤ b → perp b ≤ perp a
  inf_perp : ∀ a, a ⊓ perp a = ⊥
  /-- The modular law. -/
  modular : ∀ a b c : α, a ≤ c → a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c
  dim_add : ∀ a b, p (a ⊔ b) + q (a ⊔ b) + (p (a ⊓ b) + q (a ⊓ b)) =
    p a + q a + (p b + q b)
  p_bot : p ⊥ = 0
  q_bot : q ⊥ = 0
  eq_bot : ∀ a, p a + q a = 0 → a = ⊥
  p_sup : ∀ a b, b ≤ perp a → p (a ⊔ b) = p a + p b
  q_sup : ∀ a b, b ≤ perp a → q (a ⊔ b) = q a + q b
  exists_pos : ∀ a, 0 < p a → ∃ l ≤ a, p l = 1 ∧ q l = 0
  exists_neg : ∀ a, 0 < q a → ∃ l ≤ a, p l = 0 ∧ q l = 1

/-- The nonempty finite sets of pairwise orthogonal `(1,1)`-planes inside `U`. -/
def SigLat.planes {α : Type} [CompleteLattice α] (L : SigLat α) (U : α) : Set (Finset α) :=
  {σ | σ.Nonempty ∧ (∀ e ∈ σ, e ≤ U ∧ L.p e = 1 ∧ L.q e = 1) ∧
    (σ : Set α).Pairwise fun e f ↦ f ≤ L.perp e}

/-- Lemma 4.6 in the range used by Proposition 4.7, for the face poset of `F(U)`. -/
def PlanesC : Prop :=
  ∀ (α : Type) [CompleteLattice α] (L : SigLat α) (U : α) (w : ℕ),
    2 ≤ w → 2 * w ≤ L.p U → 2 * w ≤ L.q U → Acyc (ordC (L.planes U)) w

/-! ## Bundled spaces -/

/-- A form over a central division algebra with involution. -/
structure Sp where
  F : Type
  [fF : Field F]
  [nF : NumberField F]
  E : Type
  [fE : Field E]
  [nE : NumberField E]
  [aFE : Algebra F E]
  D : Type
  [rD : DivisionRing D]
  [aFD : Algebra F D]
  [aED : Algebra E D]
  [tFED : IsScalarTower F E D]
  [cED : Algebra.IsCentral E D]
  d : ℕ
  m : ℕ
  ε : ℤ
  ι : Involution F D
  h : Form ι ε m

attribute [instance] Sp.fF Sp.nF Sp.fE Sp.nE Sp.aFE Sp.rD Sp.aFD Sp.aED Sp.tFED Sp.cED

namespace Sp

variable (X : Sp)

abbrev V : Type := Fin X.m → X.D
abbrev Sub : Type := Submodule X.Dᵐᵒᵖ X.V
abbrev Grp : Type := G X.E X.d X.h

def dim (W : X.Sub) : ℕ := Module.finrank X.Dᵐᵒᵖ W

/-- The involution moves the center. -/
def Moves : Prop := ∃ e : X.E, X.ι.toFun (algebraMap X.E X.D e) ≠ algebraMap X.E X.D e

/-- The hypotheses of Theorem A on the space. -/
def IsA : Prop :=
  Module.finrank X.F X.E = 2 ∧ 1 ≤ X.d ∧ Module.finrank X.E X.D = X.d ^ 2 ∧ X.Moves ∧
    X.ε = 1 ∧ 2 ≤ X.m ∧ X.h.Nondeg ∧ (X.h.Aniso ∨ X.d = 1)

def IsO : Prop :=
  Module.finrank X.F X.E = 1 ∧ X.d = 1 ∧ Module.finrank X.E X.D = 1 ∧ X.ε = 1

def IsU : Prop :=
  Module.finrank X.F X.E = 2 ∧ X.d = 1 ∧ Module.finrank X.E X.D = 1 ∧ X.Moves ∧ X.ε = 1

def IsQuat : Prop :=
  Module.finrank X.F X.E = 1 ∧ X.d = 2 ∧ Module.finrank X.E X.D = 4 ∧ IsCanonical X.ι

def IsC : Prop := X.IsQuat ∧ X.ε = 1
def IsD : Prop := X.IsQuat ∧ X.ε = -1

/-- The hypotheses of Theorem B on the space. -/
def IsB : Prop := (X.IsO ∨ X.IsU ∨ X.IsC ∨ X.IsD) ∧ X.h.Aniso

/-! ### Subspaces and groups -/

/-- `x` is orthogonal to `W`. -/
def Perp (W : X.Sub) (x : X.V) : Prop := ∀ y ∈ W, X.h.h x y = 0

def Orth (A B : X.Sub) : Prop := ∀ x ∈ A, X.Perp B x

def ND (W : X.Sub) : Prop := ∀ x ∈ W, X.Perp W x → x = 0

def mv (g : X.Grp) (x : X.V) : X.V :=
  ((g : GL (Fin X.m) X.D) : Matrix (Fin X.m) (Fin X.m) X.D) *ᵥ x

theorem mv_one (x : X.V) : X.mv 1 x = x := by simp [mv]

theorem mv_mul (g k : X.Grp) (x : X.V) : X.mv (g * k) x = X.mv g (X.mv k x) := by
  simp [mv, Matrix.mulVec_mulVec]

def Arith (S : Finset (FinPlace X.F)) (Γ : Subgroup X.Grp) : Prop :=
  IsSArith (G X.E X.d X.h) S Γ

/-- The elements of `Γ` that preserve each subspace in `B` and fix `Z` pointwise. -/
def bgrp (Γ : Subgroup X.Grp) (B : Set X.Sub) (Z : X.Sub) : Subgroup X.Grp where
  carrier := {g | g ∈ Γ ∧ (∀ W ∈ B, ∀ x, X.mv g x ∈ W ↔ x ∈ W) ∧ ∀ x ∈ Z, X.mv g x = x}
  one_mem' := ⟨Γ.one_mem, by simp [mv_one], by simp [mv_one]⟩
  mul_mem' := by
    rintro g k ⟨hg, hgB, hgZ⟩ ⟨hk, hkB, hkZ⟩
    exact ⟨Γ.mul_mem hg hk, fun W hW x ↦ by rw [mv_mul, hgB W hW, hkB W hW],
      fun x hx ↦ by rw [mv_mul, hkZ x hx, hgZ x hx]⟩
  inv_mem' := by
    rintro g ⟨hg, hgB, hgZ⟩
    have e : ∀ x, X.mv g (X.mv g⁻¹ x) = x := fun x ↦ by rw [← mv_mul, mul_inv_cancel, mv_one]
    refine ⟨Γ.inv_mem hg, fun W hW x ↦ by rw [← hgB W hW, e], fun x hx ↦ ?_⟩
    conv_lhs => rw [← hgZ x hx]
    rw [← mv_mul, inv_mul_cancel, mv_one]

/-- `B` is a family of pairwise orthogonal nondegenerate subspaces orthogonal to the
nondegenerate subspace `Z`. -/
def Blocks (B : Set X.Sub) (Z : X.Sub) : Prop :=
  X.ND Z ∧ (∀ W ∈ B, X.ND W ∧ X.Orth W Z) ∧ B.Pairwise X.Orth

/-- `Γ_U`: the elements of `Γ` acting trivially on `U^⊥`. -/
def InU (Γ : Subgroup X.Grp) (U : X.Sub) (g : X.Grp) : Prop :=
  g ∈ Γ ∧ ∀ x, X.Perp U x → X.mv g x = x

/-! ### Weights of subspaces -/

def posIn (U : X.Sub) (σ : X.F → ℝ) : ℕ :=
  sSup {k | ∃ W : X.Sub, W ≤ U ∧ X.dim W = k ∧
    ∀ x ∈ W, x ≠ 0 → ∃ a : X.F, algebraMap X.F X.D a = X.h.h x x ∧ 0 < σ a}

def rhoIn (U : X.Sub) {v : InfinitePlace X.F} (hv : v.IsReal) : ℕ :=
  min (X.posIn U (InfinitePlace.embedding_of_isReal hv))
    (X.posIn U fun a ↦ -InfinitePlace.embedding_of_isReal hv a)

open Classical in
def wRealIn (U : X.Sub) : Place X.F → ℕ
  | .inl v => if hv : v.IsReal then wSig (X.rhoIn U hv) else 0
  | .inr _ => 0

open Classical in
/-- The weight of the subspace `U` at `v`, by the rules of Theorem B. -/
def wt (v : Place X.F) (U : X.Sub) : ℕ :=
  if X.IsO then
    match v with
    | .inl v => if v.IsReal then X.wRealIn U (.inl v) else wUnif 2 (X.dim U)
    | .inr _ => wUnif 5 (X.dim U)
  else if X.IsU then
    match v with
    | .inl v => if Splits X.D (.inl v : Place X.F) then 0 else X.wRealIn U (.inl v)
    | .inr v => if Splits X.D (.inr v : Place X.F) then 0 else wUnif 3 (X.dim U)
  else if X.IsC then
    if Splits X.D v then wUnif 1 (X.dim U) else X.wRealIn U v
  else if X.IsD then
    match v with
    | .inl v => if v.IsReal ∧ ¬ Splits X.D (.inl v : Place X.F) then wUnif 2 (X.dim U) else 0
    | .inr _ => 0
  else 0

/-- `T.FP` holds for all block groups of `S`-arithmetic subgroups. -/
def FPBlocks (T : Theory) : Prop :=
  ∀ (S : Finset (FinPlace X.F)) (Γ : Subgroup X.Grp), X.Arith S Γ →
    ∀ (B : Set X.Sub) (Z : X.Sub), X.Blocks B Z → T.FP (X.bgrp Γ B Z)

end Sp

/-! ## Arithmetic -/

/-- Existence of splittings. -/
def SplitC : Prop := ∀ X : Sp, X.IsA ∨ X.IsB → Nonempty (Splitting X.E X.D X.d X.m)

/-- The central torus in the proof of Theorem A. -/
def TorusC : Prop :=
  ∀ X : Sp, X.IsA → ∀ S : Finset (FinPlace X.F), (∃ v : Place X.F, InS S v ∧ Splits X.E v) →
    ∀ Γ : Subgroup X.Grp, X.Arith S Γ → ∀ W : X.Sub, X.ND W → W ≠ ⊥ → W ≠ ⊤ →
    ∃ g ∈ Γ, ¬ IsOfFinOrder g ∧ ∃ a b : X.E,
      (∀ x ∈ W, X.mv g x = a • x) ∧ ∀ x, X.Perp W x → X.mv g x = b • x

/-- Lemma 4.1(2) for all weights of Theorem B. -/
def InfC : Prop :=
  ∀ X : Sp, X.IsB → ∀ (S : Finset (FinPlace X.F)) (v : Place X.F), InS S v →
    ∀ Γ : Subgroup X.Grp, X.Arith S Γ → ∀ U : X.Sub, 1 ≤ X.wt v U →
    ∃ g, X.InU Γ U g ∧ ¬ IsOfFinOrder g

/-- Finiteness properties in the anisotropic case. -/
def FPAnisoC (T : Theory) : Prop := ∀ X : Sp, X.IsA ∨ X.IsB → X.h.Aniso → X.FPBlocks T

/-- Finiteness properties in the isotropic case of Theorem A. -/
def FPIsoC (T : Theory) : Prop :=
  ∀ X : Sp, X.IsA → ¬ X.h.Aniso →
    ∀ S : Finset (FinPlace X.F), (∃ v : Place X.F, InS S v ∧ Splits X.E v) →
    ∀ Γ : Subgroup X.Grp, X.Arith S Γ →
    ∀ B : Set X.Sub, X.Blocks B ⊥ → T.FP (X.bgrp Γ B ⊥)

/-! ## Devillers–Gramlich–Mühlherr -/

def DGMC : Prop :=
  ∀ X : Sp, X.IsU → X.h.Nondeg →
    Acyc (ordC {W : X.Sub | W ≠ ⊥ ∧ W ≠ ⊤ ∧ X.ND W}) (X.m - 1)

/-! ## Assembly -/

def AsmA : Prop :=
  CheapC → SelC → DGMC → SplitC → TorusC →
    (∀ T : Theory, FPAnisoC T) → (∀ T : Theory, FPIsoC T) → ThmA

def AsmB : Prop :=
  CheapC → SelC → PlanesC → SplitC → InfC → (∀ T : Theory, FPAnisoC T) → ThmB

/-! ## The isotropic case: the archimedean model and the reduction to it -/

/-- Additional permanence properties of `T.FP`, used for `FPIsoC`. -/
structure RetrC (T : Theory) : Prop where
  /-- `FP_∞` passes to retracts. -/
  retract : ∀ (Γ Δ : Type) [Group Γ] [Group Δ] (i : Δ →* Γ) (r : Γ →* Δ),
    (∀ x, r (i x) = x) → T.FP Γ → T.FP Δ
  fg : ∀ (Γ : Type) [Group Γ], T.FP Γ → Group.FG Γ
  /-- Brown's criterion for a filtration of a complex of lists, with stabilizers of type
  `FP_∞`. -/
  filt : ∀ (Γ α : Type) [Group Γ] [MulAction Γ α] (C : ℕ → Set (List α)), Monotone C →
    [] ∈ C 0 → (∀ i, ∀ l ∈ C i, ∀ k < l.length, l.eraseIdx k ∈ C i) →
    (∀ i (g : Γ), ∀ l ∈ C i, l.map (g • ·) ∈ C i) →
    (∀ i r : ℕ, ∃ R : Finset (List α), ∀ l ∈ C i, l.length = r → ∃ g : Γ, l.map (g • ·) ∈ R) →
    (∀ i, ∀ l ∈ C i, l ≠ [] → T.FP (stabL Γ l)) →
    (∀ i r : ℕ, ∃ j, ∀ z ∈ chains (C i) r, bd α z = 0 →
      ∃ c ∈ chains (C j) (r + 1), bd α c = z) → T.FP Γ

/-- `CheapC` with the additional properties `RetrC`. -/
def CheapC' : Prop :=
  ∃ T : Theory, RetrC T ∧ ∀ (Γ : Type) [Group Γ] (n : ℕ), T.Ch Γ (n + 1) → Vanishes Γ n

namespace Sp

variable (X : Sp)

abbrev GLV : Type := GL (Fin X.m) X.D

/-- `O_F`-submodules of `V`. -/
abbrev Lat : Type := Submodule (𝓞 X.F) X.V

def act (g : X.GLV) (x : X.V) : X.V := (g : Matrix (Fin X.m) (Fin X.m) X.D) *ᵥ x

theorem act_one (x : X.V) : X.act 1 x = x := by simp [act]

theorem act_mul (g k : X.GLV) (x : X.V) : X.act (g * k) x = X.act g (X.act k x) := by
  simp [act, Matrix.mulVec_mulVec]

theorem act_act_inv (g : X.GLV) (x : X.V) : X.act g (X.act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- The elements of `H` preserving each set in the family `P`. -/
def pres {ι : Type} (H : Subgroup X.GLV) (P : ι → X.V → Prop) : Subgroup X.GLV where
  carrier := {g | g ∈ H ∧ ∀ i x, P i (X.act g x) ↔ P i x}
  one_mem' := ⟨H.one_mem, by simp [act_one]⟩
  mul_mem' := by
    rintro g k ⟨hg, hgP⟩ ⟨hk, hkP⟩
    exact ⟨H.mul_mem hg hk, fun i x ↦ by rw [act_mul, hgP, hkP]⟩
  inv_mem' := by
    rintro g ⟨hg, hgP⟩
    exact ⟨H.inv_mem hg, fun i x ↦ by rw [← hgP i, act_act_inv]⟩

/-- All isometries (of arbitrary determinant) preserving each subspace in `B`. -/
def ugrp (B : Set X.Sub) : Subgroup X.GLV := X.pres X.h.isom fun (W : B) x ↦ x ∈ W.1

/-- The stabilizer in `X.ugrp B` of the lattice `L`. -/
def ustab (B : Set X.Sub) (L : X.Lat) : Subgroup X.GLV :=
  X.pres (X.ugrp B) fun (_ : Unit) x ↦ x ∈ L

/-- `L` is a full `O_F`-lattice in `V`. -/
def IsLat (L : X.Lat) : Prop := L.FG ∧ Submodule.span X.F (L : Set X.V) = ⊤

/-- `n L ⊆ L♯` and `n L♯ ⊆ L`, where `L♯ = {x | h(x, L) ⊆ O_E}`. -/
def NearDual (n : ℕ) (L : X.Lat) : Prop :=
  (∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ ((n : X.D) * X.h.h x y)) ∧
    ∀ x, (∀ y ∈ L, IsIntegral ℤ (X.h.h x y)) → n • x ∈ L

/-- `n L ⊆ (L ∩ W) + (L ∩ W^⊥)` for every block `W ∈ B`. -/
def NearSplit (B : Set X.Sub) (n : ℕ) (L : X.Lat) : Prop :=
  ∀ W ∈ B, ∀ x ∈ L, ∃ y ∈ L, y ∈ W ∧ ∃ z ∈ L, X.Perp W z ∧ n • x = y + z

/-- The stabilizer in `X.ugrp B` of `L_S = O_{F,S} L`. -/
def sgrp (B : Set X.Sub) (S : Finset (FinPlace X.F)) (L : X.Lat) : Subgroup X.GLV :=
  X.pres (X.ugrp B) fun (_ : Unit) x ↦ InLS S L x

end Sp

/-- The archimedean part of `FPIsoC`: for every lattice `L` the arithmetic group `ustab B L`
is of type `FP_∞`, and the lattices at bounded distance from their dual fall into finitely
many orbits under `ugrp B`. -/
def IsoArchC (T : Theory) : Prop :=
  ∀ X : Sp, X.IsA → ¬ X.h.Aniso → ∀ B : Set X.Sub, X.Blocks B ⊥ →
    (∀ L : X.Lat, X.IsLat L → T.FP (X.ustab B L)) ∧
    ∀ n : ℕ, n ≠ 0 → ∃ R : Finset X.Lat, ∀ L : X.Lat, X.IsLat L → X.NearDual n L → X.NearSplit B n L →
      ∃ g ∈ X.ugrp B, ∃ L' ∈ R, ∀ x, X.act g x ∈ L ↔ x ∈ L'

/-- Passage from the full unitary group to `SU`: `FP_∞` for `sgrp B S L` gives `FP_∞` for
the block group of every subgroup commensurable with the stabilizer of `L_S` in `G(F)`. -/
def IsoDetC (T : Theory) : Prop :=
  ∀ X : Sp, X.IsA → ¬ X.h.Aniso → ∀ (S : Finset (FinPlace X.F)) (L : X.Lat), X.IsLat L →
    ∀ B : Set X.Sub, X.Blocks B ⊥ → T.FP (X.sgrp B S L) →
    ∀ Γ : Subgroup X.Grp, Γ.Commensurable (stab (G X.E X.d X.h) S L) → T.FP (X.bgrp Γ B ⊥)

end

end Shared
