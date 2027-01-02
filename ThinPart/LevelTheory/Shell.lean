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

public import ThinPart.LevelTheory.LatPow
public import ThinPart.GapTheory.CoreLat
public import ThinPart.GapTheory.CoreExp

@[expose] public section

set_option linter.all false

/-!
# An abstract cover

`Shell r e p₀ E` is the input from which `LevelTheory.save_of_shell` derives the saving on the
level. It replaces `Shared.Core`: the realization in `G`, the congruence subgroups of the
adjoint action, the set of bad primes and strong approximation are derived.

`X` is a group mapping to the rational model `dl r` of `Δ`, acting on the Lie lattice
`L = lieLat r`. Only the cosets meeting a
subgroup `X0` (by default all of `X`) are counted. `X0` must contain the `e`-th powers of
commutators, so it may be cut out by conditions of exponent `e` or contain `[X, X]`.

The level is described by a family `K v j` of congruence subgroups of the cover. A prime `v`
is good when it does not divide the modulus `a`, is unramified and has residue characteristic
above `p₀`. At good `v` every subgroup of `X` filling the unipotent automorphisms of
`L / v L` contains `X0` modulo `K v (s v)`. This single condition replaces `Core.plus` and
`Core.absorb`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Sh

open Matrix Finset Real NumberField Place ThinPart Shared
open LieArith (normK overK imgK congF)
open GapTheory.Lat (lieLat)
open OrbitGeom (famSet)
open scoped Classical commutatorElement

noncomputable section

/-! ### Congruence subgroups -/

section Cong

variable {k : Type} [Field k] [NumberField k] {D : ℕ} {X : Type} [Group X]

/-- A lattice with local bases. -/
def base (L : Submodule (𝓞 k) (Vec D k)) (hL : IsLattice L) : LatRep k D Unit :=
  LatRep.mk' 1 L hL.1 hL.2 (fun _ _ h => by simpa using h) fun _ => det_one

variable (L : Submodule (𝓞 k) (Vec D k)) (hL : IsLattice L) (ρ : X →* (Mat D k)ˣ)
  (hs : ∀ x, ∀ y ∈ L, (ρ x : Mat D k) *ᵥ y ∈ L)

include hs in
theorem dm_base (v : Plc k) (x : X) :
    (ofPrime v).Dm 0 (rebaseRep ((Units.coeHom _).comp ρ) ((base L hL).B v) x) :=
  ((base L hL).dm_ρv_iff v).2 fun _ hx =>
    ((base L hL).mem v _).1 (mulVec_mem_loc v (hs x) hx)

/-- The elements of `X` acting trivially on `L / v ^ j L`. -/
def cg (v : Plc k) (j : ℕ) : Subgroup X :=
  LevelTheory.cg (ofPrime v) (rebaseRep ((Units.coeHom _).comp ρ) ((base L hL).B v))
    (dm_base L hL ρ hs v) j

instance (v : Plc k) (j : ℕ) : (cg L hL ρ hs v j).Normal :=
  inferInstanceAs (LevelTheory.cg _ _ _ j).Normal

variable {L hL ρ hs}

theorem mem_cg {v : Plc k} {j : ℕ} {x : X} :
    x ∈ cg L hL ρ hs v j ↔ AgreeAt L v j (ρ x) 1 := by
  rw [cg, LevelTheory.mem_cg]
  have : rebaseRep ((Units.coeHom _).comp ρ) ((base L hL).B v) x - 1 =
      (base L hL).cjv v ((ρ x : Mat D k) - 1) := by
    simp [rebaseRep, LatRep.cjv, Matrix.mul_sub, Matrix.sub_mul]
  rw [this]; exact LatRep.dm_cjv_iff (Y := base L hL)

theorem cg_anti (v : Plc k) {i j : ℕ} (h : i ≤ j) : cg L hL ρ hs v j ≤ cg L hL ρ hs v i :=
  LevelTheory.cg_anti h

variable (L ρ) in
/-- The subgroup `Y` fills the unipotent automorphisms of `L / v L`. -/
def Fills (c : Bracket D k) (v : Plc k) (Y : Subgroup X) : Prop :=
  ∀ u, UnipAt L v c u → ∃ y ∈ Y, AgreeAt L v 1 (ρ y) u

/-- Good primes: off the modulus `a`, unramified, of residue characteristic above `p₀`. -/
def Good (a : 𝓞 k) (p₀ : ℕ) (v : Plc k) : Prop :=
  a ∉ v.asIdeal ∧ p₀ < chr v ∧ (chr v : 𝓞 k) ∉ v.asIdeal ^ 2

/-- The congruence subgroups `K v j` of a cover, compared with the congruence subgroups
`C v j` of its adjoint action. -/
structure Filt (C : Plc k → ℕ → Subgroup X) where
  K : Plc k → ℕ → Subgroup X
  /-- The primes supporting the level. -/
  S : Finset (Plc k)
  /-- The depth of the shallow subgroup. -/
  s : Plc k → ℕ
  /-- The depth cutting out `Γ`. -/
  m : Plc k → ℕ
  normal : ∀ v ∈ S, ∀ j, (K v j).Normal
  fin : ∀ v ∈ S, ∀ j, (K v j).index ≠ 0
  le : ∀ v ∈ S, K v (s v) ≤ C v 1
  deep : ∀ v ∈ S, ∃ n, K v (s v) ⊓ C v n ≤ K v (m v)

namespace Filt

variable {C : Plc k → ℕ → Subgroup X} (F : Filt C)

/-- The shallow subgroup. -/
abbrev sh (v : Plc k) : Subgroup X := F.K v (F.s v)

/-- The deep subgroup. -/
def dp (v : Plc k) : Subgroup X := F.K v (F.s v) ⊓ F.K v (F.m v)

/-- `[C v 1 : sh v]`. -/
abbrev idx (v : Plc k) : ℕ := (F.sh v).relIndex (C v 1)

end Filt

end Cong

/-! ### The rational overgroup -/

variable {A : Amb} {P : Arith A}

/-- The rational model of `Δ`. -/
abbrev dl (r : Rat P) : Subgroup (Mat P.D P.k)ˣ := normK r ⊓ Tor.rlz P

/-- The realization in `G`. -/
def proj (r : Rat P) : dl r →* A.G :=
  ((Units.map (P.pr.real : Mat P.D P.k →* Mat A.n ℝ)).comp (dl r).subtype).codRestrict _
    fun g => g.2.2.2

theorem real_proj {r : Rat P} (g : dl r) : P.pr.real (g : (Mat P.D P.k)ˣ) = mat (proj r g) :=
  rfl

theorem proj_mem {r : Rat P} (g : dl r) : proj r g ∈ r.over := ⟨g, ⟨g.2.1.1, rfl⟩, g.2.1.2⟩

theorem overK_mem_dl {r : Rat P} (g : r.over) : overK r g ∈ dl r :=
  ⟨LieArith.overK_mem r g, (LieArith.overK_mem r g).1, by
    change Units.map _ (overK r g) ∈ AdjointGroup A.c
    rw [show Units.map (P.pr.real : Mat P.D P.k →* Mat A.n ℝ) (overK r g) =
      ((g : A.G) : GL (Fin A.n) ℝ) from Units.ext (LieArith.real_overK r g)]
    exact (g : A.G).2⟩

/-- `g` is the matrix of an element of `Γ`. -/
def InΓ (r : Rat P) (g : (Mat P.D P.k)ˣ) : Prop := g ∈ r.σ.toHomUnits.range

theorem inΓ_of_imgK {r : Rat P} {g : (Mat P.D P.k)ˣ} (hg : g ∈ dl r)
    (h : g ∈ imgK P.ρ (congF P.ρ P.N)) : InΓ r g :=
  ⟨⟨proj r ⟨g, hg⟩, LieArith.mem_of_imgK h rfl⟩, Units.ext (P.pr.real_injective A.adm.1 (r.real_eq _))⟩

/-- The congruence subgroups of the action on `lieLat r`. -/
abbrev cgL (r : Rat P) {X : Type} [Group X] (rep : X →* (Mat P.D P.k)ˣ)
    (mem : ∀ x, rep x ∈ dl r) : Plc P.k → ℕ → Subgroup X :=
  cg (lieLat r) (GapTheory.Lat.isLattice_lieLat r) rep fun x _ => GapTheory.Lat.stab_lieLat (mem x).1

/-! ### The cover -/

/-- An abstract cover with exponent `e`, threshold `p₀` for the residue characteristic and
logarithmic budget `E`. -/
structure Shell (r : Rat P) (e p₀ : ℕ) (E : ℝ) where
  X : Type
  [grp : Group X]
  rep : X →* (Mat P.D P.k)ˣ
  mem : ∀ x, rep x ∈ dl r
  /-- Only cosets meeting `X0` are counted. -/
  X0 : Subgroup X := ⊤
  /-- `X0` contains the `e`-th powers of commutators. -/
  comm_mem : ∀ x y : X, ⁅x, y⁆ ^ e ∈ X0 := by exact fun _ _ => trivial
  idx_ne : (X0.map rep).relIndex (dl r) ≠ 0
  idx_le : log ((X0.map rep).relIndex (dl r)) ≤ E
  pow_mem : ∀ γ : P.Γ, r.σ.toHomUnits γ ^ e ∈ X0.map rep
  /-- The modulus. -/
  a : 𝓞 P.k
  a_ne : a ≠ 0
  a_le : logN a ≤ E
  off : ∀ v, a ∉ v.asIdeal → SelfDualAt (lieLat r) v P.ck ∧ r.EndAt (lieLat r) v
  F : Filt (cgL r rep mem)
  mem_Γ : ∀ x, (∀ v ∈ F.S, x ∈ F.K v (F.m v)) → InΓ r (rep x)
  /-- The cost of the bad primes of the level. -/
  bad_le : ∑ v ∈ F.S.filter (¬ Good a p₀ ·), log (F.idx v) ≤ E
  good_le : ∀ v ∈ F.S, Good a p₀ v → F.idx v ≤ e
  /-- Lifting of `e`-th powers of automorphisms deep off `v`. -/
  lift : ∀ v ∈ F.S, Good a p₀ v → ∃ (T : Finset (Plc P.k)) (n : ℕ), v ∉ T ∧
    ∀ g ∈ dl r, r.DeepOff (lieLat r) T n g → ∃ x, (∀ w ∈ F.S, w ≠ v → x ∈ F.dp w) ∧ rep x = g ^ e
  /-- Subgroups filling the unipotents modulo `v` absorb `X0`. -/
  absorb : ∀ v ∈ F.S, Good a p₀ v → ∀ Y : Subgroup X, Fills (lieLat r) rep P.ck v Y → X0 ≤ Y ⊔ F.sh v

attribute [instance] Shell.grp

/-- **Abstract cover.** The analogue of `CoreC` for `Shell`. -/
def ShellC (A : Amb) : Prop :=
  ∃ (T : ProbeR A fun _ => True) (e p₀ : ℕ) (C B : ℝ), 0 < e ∧ 0 ≤ C ∧ 0 ≤ B ∧
    ∀ (P : Arith A) (r : Rat P) (s : Fin T.M → P.Γ) (R : ℝ), 0 ≤ R → T.ok r s →
      (∃ x ∈ famSet s R, r.Seen R x) →
        Nonempty (Shell r e p₀ (C * (R + P.deg) + B * log P.dsc))

end

end LevelTheory.Sh
