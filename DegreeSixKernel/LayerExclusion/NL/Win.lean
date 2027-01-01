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
public import DegreeSixKernel.LayerExclusion.NL.Topology
public import DegreeSixKernel.LayerExclusion.L.Cycles
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Inner action at a factor, and the finite quotient attached to a finite set of factors -/

set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.NL

open MulAut LayerExclusion.L
open scoped Topology

noncomputable section
variable {E A Φ : Type} [Group E] [Group A] [Group Φ] {θ : E →* A}

theorem conj_inj [IsSimpleGroup Φ] (hΦ : ∃ a b : Φ, a * b ≠ b * a) :
    Function.Injective (conj : Φ →* MulAut Φ) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  refine eq_one_of_commute hΦ fun x => ?_
  have : z * x * z⁻¹ = x := DFunLike.congr_fun hz x
  exact (mul_inv_eq_iff_eq_mul.1 this).symm

theorem Carries.pow {g : E} {f : θ.ker →* Φ} {α : MulAut Φ} (h : Carries g f f α) (n : ℕ) :
    Carries (g ^ n) f f (α ^ n) := by
  induction n with
  | zero => simpa using Carries.one f
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- The elements acting innerly on the factor `f`. -/
def innerSub (f : θ.ker →* Φ) : Subgroup E where
  carrier := {g | ActsInner g f}
  one_mem' := ⟨1, by rw [map_one]; exact Carries.one f⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by rw [map_mul]; exact ha.mul hb⟩
  inv_mem' := by
    rintro g ⟨a, ha⟩
    exact ⟨a⁻¹, by rw [map_inv]; exact ha.inv⟩

namespace Socle

variable [IsSimpleGroup Φ] (L : Socle θ Φ)

/-- The elements of `A` acting innerly at `i`. -/
def innerAt (i : L.Idx) : Subgroup A := (innerSub (L.fac i)).map θ

variable {L}

theorem mem_innerAt {g : E} {i : L.Idx} : θ g ∈ L.innerAt i ↔ ActsInner g (L.fac i) := by
  refine ⟨?_, fun h => ⟨g, h, rfl⟩⟩
  rintro ⟨h, hh, he⟩
  have hk : h⁻¹ * g ∈ θ.ker := by simp [MonoidHom.mem_ker, he]
  have := mul_mem hh (show h⁻¹ * g ∈ innerSub (L.fac i) from ⟨_, Carries.of_mem ⟨_, hk⟩ _⟩)
  rwa [mul_inv_cancel_left] at this

theorem fix_of_innerAt {x : A} {i : L.Idx} (h : x ∈ L.innerAt i) : x • i = i := by
  obtain ⟨g, hg, rfl⟩ := h; exact L.smul_eq_of_actsInner hg

theorem exists_aut_of_innerAt {g : E} {i : L.Idx} (h : θ g ∈ L.innerAt i) :
    ∃ c, L.aut g i = conj c := by
  obtain ⟨c, hc⟩ := mem_innerAt.1 h
  exact ⟨c, L.aut_eq (L.smul_eq_of_actsInner ⟨c, hc⟩) hc⟩

theorem conj_mem_innerAt (y : A) {x : A} {i : L.Idx} (h : x ∈ L.innerAt i) :
    y * x * y⁻¹ ∈ L.innerAt (y • i) := by
  obtain ⟨g, ⟨a, ha⟩, rfl⟩ := h
  obtain ⟨k, rfl⟩ := L.surj y
  have hc := L.carries_aut k i
  have := (hc.mul ha).mul hc.inv
  rw [mul_conj_eq, mul_inv_cancel_right] at this
  exact ⟨_, ⟨_, this⟩, by simp⟩

theorem pow_mem_innerAt {x : A} {i : L.Idx} (h : x • i = i) :
    x ^ Nat.card (MulAut Φ) ∈ L.innerAt i := by
  obtain ⟨g, rfl⟩ := L.surj x
  have := (L.carries_aut_of_eq g h).pow (Nat.card (MulAut Φ))
  rw [pow_card_eq_one'] at this
  exact ⟨_, ⟨1, by rw [map_one]; exact this⟩, map_pow _ _ _⟩

theorem aut_mul (g h : E) (i : L.Idx) : L.aut (g * h) i = L.aut g (θ h • i) * L.aut h i :=
  L.aut_eq (by rw [map_mul, mul_smul]) ((L.carries_aut g _).mul (L.carries_aut h i))

theorem aut_one (i : L.Idx) : L.aut 1 i = 1 :=
  L.aut_eq (by rw [map_one, one_smul]) (Carries.one _)

variable (L) in
theorem innerAt_mem_nhds [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace θ.ker]
    [TopologicalSpace A] (hL : IsOpen (L.base.ker : Set θ.ker)) (hθ : IsOpenMap θ) :
    (L.innerAt L.i₀ : Set A) ∈ 𝓝 (1 : A) := by
  have h' : (innerSub (L.fac L.i₀) : Set E) ∈ 𝓝 (1 : E) := by
    filter_upwards [L.eventually_inner hL] with e ⟨he, a, ha⟩
    exact ⟨a, by rw [ha]; exact L.carries_aut_of_eq e he⟩
  have := hθ.image_mem_nhds h'
  rwa [map_one] at this

end Socle

/-! ## A finite set of factors -/

/-- A finite family of distinct factors permuted by `Δ`. -/
structure Fam [IsSimpleGroup Φ] (L : Socle θ Φ) (Δ : Subgroup E) (Y : Type) where
  pt : Y ↪ L.Idx
  perm : Δ →* Equiv.Perm Y
  equi : ∀ (g : Δ) y, θ g • pt y = pt (perm g y)
  le : θ.ker ≤ Δ

namespace Fam

variable [IsSimpleGroup Φ] {L : Socle θ Φ} {Δ : Subgroup E} {Y : Type} (F : Fam L Δ Y)

/-- The automorphism at `y`. -/
def al (g : Δ) (y : Y) : MulAut Φ := L.aut g (F.pt y)

theorem carries (g : Δ) (y : Y) : Carries (g : E) (L.fac (F.pt y)) (L.fac (F.pt (F.perm g y)))
    (F.al g y) := L.carries_aut_of_eq _ (F.equi g y)

theorem al_mul (g h : Δ) (y : Y) : F.al (g * h) y = F.al g (F.perm h y) * F.al h y := by
  rw [al, al, al, Subgroup.coe_mul, Socle.aut_mul, F.equi h]

theorem al_one (y : Y) : F.al 1 y = 1 := Socle.aut_one _

/-- The elements acting trivially everywhere. -/
def ker : Subgroup Δ := (⨅ y, trivialSub (L.fac (F.pt y))).subgroupOf Δ

theorem mem_ker {g : Δ} : g ∈ F.ker ↔ F.perm g = 1 ∧ ∀ y, F.al g y = 1 := by
  rw [ker, Subgroup.mem_subgroupOf, Subgroup.mem_iInf]
  constructor
  · intro h
    have hfix : ∀ y, θ g • F.pt y = F.pt y := fun y =>
      L.smul_eq_of_actsInner ⟨1, by rw [map_one]; exact h y⟩
    exact ⟨Equiv.ext fun y => F.pt.injective ((F.equi g y).symm.trans (hfix y)),
      fun y => L.aut_eq (hfix y) (h y)⟩
  · rintro ⟨h1, h2⟩ y
    have := F.carries g y
    rwa [h1, h2] at this

theorem perm_eq_of {g h : Δ} (H : g⁻¹ * h ∈ F.ker) : F.perm g = F.perm h := by
  have := (F.mem_ker.1 H).1
  rwa [map_mul, map_inv, inv_mul_eq_one] at this

theorem al_eq_of {g h : Δ} (H : g⁻¹ * h ∈ F.ker) : F.al g = F.al h := by
  funext y
  have := F.al_mul g (g⁻¹ * h) y
  obtain ⟨h1, h2⟩ := F.mem_ker.1 H
  rw [mul_inv_cancel_left, h1, h2, mul_one] at this
  exact this.symm

instance : F.ker.Normal := ⟨fun n hn g => by
  obtain ⟨h1, h2⟩ := F.mem_ker.1 hn
  refine F.mem_ker.2 ⟨by simp [h1], fun y => ?_⟩
  have e : F.perm n (F.perm g⁻¹ y) = F.perm g⁻¹ y := by rw [h1]; rfl
  rw [al_mul, al_mul, e, h2, mul_one, ← al_mul, mul_inv_cancel,
    al_one]⟩

/-- The elements acting innerly everywhere. -/
def inn : Subgroup Δ := (⨅ y, innerSub (L.fac (F.pt y))).subgroupOf Δ

theorem mem_inn {g : Δ} : g ∈ F.inn ↔ ∀ y, θ g ∈ L.innerAt (F.pt y) := by
  rw [inn, Subgroup.mem_subgroupOf, Subgroup.mem_iInf]
  exact forall_congr' fun y => Socle.mem_innerAt.symm

instance : F.inn.Normal := ⟨fun n hn g => F.mem_inn.2 fun y => by
  have := Socle.conj_mem_innerAt (θ g) (F.mem_inn.1 hn ((F.perm g)⁻¹ y))
  rw [F.equi] at this
  simpa using this⟩

theorem ker_le_inn : F.ker ≤ F.inn := fun g hg => by
  rw [inn, Subgroup.mem_subgroupOf, Subgroup.mem_iInf]
  exact fun y => ⟨1, by rw [map_one]; exact Subgroup.mem_iInf.1 hg y⟩

/-- The finite quotient. -/
abbrev Q : Type := Δ ⧸ F.ker

/-- The projection. -/
def pr : Δ →* F.Q := QuotientGroup.mk' F.ker

theorem pr_surj : Function.Surjective F.pr := QuotientGroup.mk'_surjective _

theorem pr_eq {g h : Δ} : F.pr g = F.pr h ↔ g⁻¹ * h ∈ F.ker := QuotientGroup.eq

theorem pr_eq_one {g : Δ} : F.pr g = 1 ↔ g ∈ F.ker := QuotientGroup.eq_one_iff g

/-- The inner part of the quotient. -/
def B : Subgroup F.Q := F.inn.map F.pr

instance : F.B.Normal := Subgroup.Normal.map inferInstance _ F.pr_surj

theorem pr_mem_B {g : Δ} : F.pr g ∈ F.B ↔ g ∈ F.inn := by
  rw [B, ← Subgroup.mem_comap, pr, QuotientGroup.comap_map_mk', sup_eq_right.2 F.ker_le_inn]

/-- The permutation action of the quotient. -/
def permQ : F.Q →* Equiv.Perm Y := QuotientGroup.lift F.ker F.perm fun _ h => (F.mem_ker.1 h).1

theorem permQ_pr (g : Δ) : F.permQ (F.pr g) = F.perm g := rfl

/-- The automorphisms of the quotient. -/
def alQ (q : F.Q) : Y → MulAut Φ :=
  Quotient.liftOn' q F.al fun _ _ h => F.al_eq_of (QuotientGroup.leftRel_apply.1 h)

theorem alQ_pr (g : Δ) : F.alQ (F.pr g) = F.al g := rfl

instance [Finite Φ] [Finite Y] : Finite F.Q := by
  have : Finite (MulAut Φ) := MulEquiv.finite_left
  refine Finite.of_injective (fun q => (F.permQ q, F.alQ q)) fun q q' h => ?_
  obtain ⟨g, rfl⟩ := F.pr_surj q
  obtain ⟨g', rfl⟩ := F.pr_surj q'
  simp only [permQ_pr, alQ_pr, Prod.mk.injEq] at h
  have hp : F.perm (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, h.1, inv_mul_cancel]
  refine F.pr_eq.2 (F.mem_ker.2 ⟨hp, fun y => ?_⟩)
  have := F.al_mul g (g⁻¹ * g') y
  rw [mul_inv_cancel_left, hp, ← h.2] at this
  exact (mul_eq_left.1 this.symm)

/-- A section of the joint map. -/
def sec [Finite Y] (β : Y → Φ) : θ.ker := Function.surjInv (L.joint_surjective F.pt) β

theorem fac_sec [Finite Y] (β : Y → Φ) (y : Y) : L.fac (F.pt y) (F.sec β) = β y :=
  congrFun (Function.surjInv_eq (L.joint_surjective F.pt) β) y

/-- The kernel inside `Δ`. -/
def inc : θ.ker →* Δ := Subgroup.inclusion F.le

theorem perm_inc (c : θ.ker) : F.perm (F.inc c) = 1 := Equiv.ext fun y => F.pt.injective (by
  rw [← F.equi]; change θ c • _ = _; rw [MonoidHom.mem_ker.1 c.2, one_smul]; rfl)

theorem al_inc (c : θ.ker) (y : Y) : F.al (F.inc c) y = conj (L.fac (F.pt y) c) :=
  L.aut_eq (by change θ c • _ = _; rw [MonoidHom.mem_ker.1 c.2, one_smul]) (Carries.of_mem c _)

theorem pr_eq_of {g h : Δ} (h1 : F.perm g = F.perm h) (h2 : ∀ y, F.al g y = F.al h y) :
    F.pr g = F.pr h := by
  have hp : F.perm (g⁻¹ * h) = 1 := by rw [map_mul, map_inv, h1, inv_mul_cancel]
  refine F.pr_eq.2 (F.mem_ker.2 ⟨hp, fun y => ?_⟩)
  have := F.al_mul g (g⁻¹ * h) y
  rw [mul_inv_cancel_left, hp, ← h2] at this
  exact (mul_eq_left.1 this.symm)

/-- The embedding of `Φ^Y`. -/
def emb [Finite Y] : (Y → Φ) →* F.Q where
  toFun β := F.pr (F.inc (F.sec β))
  map_one' := by
    rw [← map_one F.pr]
    exact F.pr_eq_of (by rw [perm_inc, map_one]) fun y => by rw [al_inc, fac_sec, al_one]; simp
  map_mul' β γ := by
    rw [← map_mul, ← map_mul F.inc]
    exact F.pr_eq_of (by rw [perm_inc, perm_inc]) fun y => by
      rw [al_inc, al_inc, fac_sec, map_mul, fac_sec, fac_sec]; rfl

theorem emb_apply [Finite Y] (β : Y → Φ) : F.emb β = F.pr (F.inc (F.sec β)) := rfl

/-- The monomial structure. -/
def mono [Finite Y] : Mono F.Q Φ Y where
  perm := F.permQ
  α := F.alQ
  α_mul x y i := by
    obtain ⟨g, rfl⟩ := F.pr_surj x
    obtain ⟨h, rfl⟩ := F.pr_surj y
    rw [← map_mul]; exact F.al_mul g h i
  ι := F.emb
  ι_inj β γ h := funext fun y => by
    have := congrFun (congrArg F.alQ h) y
    rw [emb_apply, emb_apply, alQ_pr, alQ_pr, al_inc, al_inc, fac_sec, fac_sec] at this
    exact conj_inj L.nonabelian this
  perm_ι β := F.perm_inc _
  α_ι β i := by rw [emb_apply, alQ_pr, al_inc, fac_sec]

theorem range_emb [Finite Y] : F.emb.range = F.B := by
  refine le_antisymm ?_ ?_

  · rintro _ ⟨β, rfl⟩
    exact ⟨_, F.mem_inn.2 fun y => Socle.mem_innerAt.2 ⟨_, Carries.of_mem (F.sec β) _⟩, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    choose β hβ using fun y => Socle.exists_aut_of_innerAt (F.mem_inn.1 hg y)
    refine ⟨β, F.pr_eq_of ?_ fun y => ?_⟩
    · rw [perm_inc]
      exact (Equiv.ext fun y => F.pt.injective ((F.equi g y).symm.trans
        (Socle.fix_of_innerAt (F.mem_inn.1 hg y)))).symm
    · rw [al_inc, fac_sec]; exact (hβ y).symm

theorem range_mono [Finite Y] : F.mono.ι.range = (QuotientGroup.mk' F.B).ker := by
  rw [QuotientGroup.ker_mk']; exact F.range_emb

theorem card_B [Finite Y] : Nat.card F.B = Nat.card (Y → Φ) := by
  rw [← F.range_emb]
  exact (Nat.card_congr (MonoidHom.ofInjective (f := F.emb) F.mono.ι_inj).toEquiv).symm

theorem isOpen_ker [Finite Y] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace θ.ker]
    (hL : IsOpen (L.base.ker : Set θ.ker)) :
    IsOpen ((⨅ y, trivialSub (L.fac (F.pt y)) : Subgroup E) : Set E) := by
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun y => isOpen_trivialSub (L.isOpen_ker_fac hL _)

end Fam

end

end LayerExclusion.NL
end
